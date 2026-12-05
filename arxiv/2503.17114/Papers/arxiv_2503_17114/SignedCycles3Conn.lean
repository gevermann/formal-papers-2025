module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Kuntewar, Jayalal Sarma, "Range
   Avoidance in Boolean Circuits via Turan-type Bounds", arXiv:2503.17114,
   https://arxiv.org/abs/2503.17114. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import Papers.arxiv_2503_17114.SignedCyclesMenger
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time `0 (mod 4)` Simple Cycle Finder in 3-Connected Signed Bipartite Graphs

This module implements and verifies Case 5 of the signed bipartite cycle-finding algorithm:
given a 3-connected `{1, 3}`-weighted simple bipartite graph `G` satisfying `3 |V| < 2 |E| + 4`,
`findCycle3Conn G` deterministically constructs a theta subgraph `(P₁, P₂, P₃)` and (when all
three theta cycles have weight `2 (mod 4)`) a bridge `Q` between two internal paths, yielding four
simple cycles of which at least one has total weight `≡ 0 (mod 4)`.
-/

public section

namespace Papers.arxiv_2503_17114

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Theta & Bridge Cycle Construction -/

/-- Combine two internally disjoint `a`-to-`b` paths into a cyclic vertex list. -/
@[expose]
def cycleOfPaths (p q : List ℕ) : List ℕ :=
  p.dropLast ++ q.reverse.dropLast

/-- Concatenation formula for `cycleOfPaths`. -/
theorem cycleOfPaths_eq_append (p q : List ℕ) :
    cycleOfPaths p q = p.dropLast ++ q.reverse.dropLast := rfl

/-- Check whether undirected edge `{u, v}` is used along cycle `c`. -/
@[expose]
def isCycleEdge (c : List ℕ) (u v : ℕ) : Bool :=
  if !c.contains u || !c.contains v then false
  else
    let c' := rotateTo u c
    c'.tail.head? == some v || c'.tail.getLast? == some v

/-- Pick the first cycle in `cands` whose total weight in `edges` is `0 (mod 4)`. -/
@[expose]
def pickZeroMod4 (edges : List WEdge) (cands : List (List ℕ)) : Option (List ℕ) :=
  cands.find? fun c => pathWeight edges (c ++ [c.headD 0]) % 4 == 0

/-- Search characterization of `pickZeroMod4`. -/
theorem pickZeroMod4_eq_find (edges : List WEdge) (cands : List (List ℕ)) :
    pickZeroMod4 edges cands =
      cands.find? fun c => pathWeight edges (c ++ [c.headD 0]) % 4 == 0 := rfl

/-- Given three internally disjoint `a`-to-`b` paths `(p1, p2, p3)` in a 3-connected graph `G`,
find a `0 (mod 4)` simple cycle either among the 3 theta cycles or from a bridge `Q` in
`G - {a, b}` between internal vertices. -/
@[expose]
def findCycleFromTheta (G : WGraph) (a b : ℕ) (p1 p2 p3 : List ℕ) : Option (List ℕ) :=
  let c12 := cycleOfPaths p1 p2
  let c13 := cycleOfPaths p1 p3
  let c23 := cycleOfPaths p2 p3
  match pickZeroMod4 G.2.2 [c12, c13, c23] with
  | some c => some c
  | none =>
    -- Order `(q1, q2, q3)` so `q1` and `q2` both have internal vertices (`3 ≤ length`).
    let ord :=
      if 3 ≤ p1.length && 3 ≤ p2.length then (p1, p2, p3)
      else if 3 ≤ p1.length && 3 ≤ p3.length then (p1, p3, p2)
      else (p2, p3, p1)
    let q1 := ord.1
    let q2 := ord.2.1
    let q3 := ord.2.2
    let i1 := q1.tail.dropLast
    let i2 := q2.tail.dropLast
    let i3 := q3.tail.dropLast
    let verts' := G.1.filter fun v => v != a && v != b
    match bfsPath verts' G.2.2 i1 (i2 ++ i3) with
    | none => none
    | some bridge =>
      let x := bridge.headD 0
      let y := bridge.getLast?.elim 0 id
      let pOne := q1
      let pTwo := if i2.contains y then q2 else q3
      let pThree := if i2.contains y then q3 else q2
      let r1 := takeUpTo pOne x
      let s1 := pOne.drop (indexOfNat pOne x)
      let r2 := takeUpTo pTwo y
      let s2 := pTwo.drop (indexOfNat pTwo y)
      let cyc1 := cycleOfPaths (r1 ++ bridge.tail) r2
      let cyc2 := cycleOfPaths s1 (bridge ++ s2.tail)
      let cyc3 := cycleOfPaths ((r1 ++ bridge.tail) ++ s2.tail) pThree
      let cyc4 := cycleOfPaths ((r2 ++ bridge.reverse.tail) ++ s1.tail) pThree
      pickZeroMod4 G.2.2 [cyc1, cyc2, cyc3, cyc4]

/-- Direct-hit branch of `findCycleFromTheta`: one of the three theta cycles already has weight
`0 (mod 4)`. -/
theorem findCycleFromTheta_of_pick {G : WGraph} {a b : ℕ} {p1 p2 p3 c : List ℕ}
    (h : pickZeroMod4 G.2.2
      [cycleOfPaths p1 p2, cycleOfPaths p1 p3, cycleOfPaths p2 p3] = some c) :
    findCycleFromTheta G a b p1 p2 p3 = some c := by
  simp [findCycleFromTheta, h]

/-- Bridge branch of `findCycleFromTheta`: none of the three theta cycles has weight `0 (mod 4)`,
so a bridge in `G - {a, b}` is searched. -/
theorem findCycleFromTheta_of_none {G : WGraph} {a b : ℕ} {p1 p2 p3 : List ℕ}
    (h : pickZeroMod4 G.2.2
      [cycleOfPaths p1 p2, cycleOfPaths p1 p3, cycleOfPaths p2 p3] = none) :
    findCycleFromTheta G a b p1 p2 p3 =
      let ord :=
        if 3 ≤ p1.length && 3 ≤ p2.length then (p1, p2, p3)
        else if 3 ≤ p1.length && 3 ≤ p3.length then (p1, p3, p2)
        else (p2, p3, p1)
      let i1 := ord.1.tail.dropLast
      let i2 := ord.2.1.tail.dropLast
      let i3 := ord.2.2.tail.dropLast
      match bfsPath (G.1.filter fun v => v != a && v != b) G.2.2 i1 (i2 ++ i3) with
      | none => none
      | some bridge =>
        let x := bridge.headD 0
        let y := bridge.getLast?.elim 0 id
        let pTwo := if i2.contains y then ord.2.1 else ord.2.2
        let pThree := if i2.contains y then ord.2.2 else ord.2.1
        let r1 := takeUpTo ord.1 x
        let s1 := ord.1.drop (indexOfNat ord.1 x)
        let r2 := takeUpTo pTwo y
        let s2 := pTwo.drop (indexOfNat pTwo y)
        pickZeroMod4 G.2.2
          [cycleOfPaths (r1 ++ bridge.tail) r2,
           cycleOfPaths s1 (bridge ++ s2.tail),
           cycleOfPaths ((r1 ++ bridge.tail) ++ s2.tail) pThree,
           cycleOfPaths ((r2 ++ bridge.reverse.tail) ++ s1.tail) pThree] := by
  simp [findCycleFromTheta, h]

/-- Find a `0 (mod 4)` simple cycle in any 3-connected `ValidDense` graph `G`. -/
@[expose]
def findCycle3Conn (G : WGraph) : Option (List ℕ) :=
  match G.2.2.head? with
  | none => none
  | some e0 =>
    let u := e0.1
    let v := e0.2.1
    let edges' := G.2.2.filter fun e => !edgeMatches u v e
    match bfsPath G.1 edges' [u] [v] with
    | none => none
    | some c0 =>
      if pathWeight G.2.2 (c0 ++ [c0.headD 0]) % 4 == 0 then some c0
      else
        match G.2.2.find? fun e => !isCycleEdge c0 e.1 e.2.1 with
        | none => none
        | some e1 =>
          let u1 := e1.1
          let v1 := e1.2.1
          let earOpt : Option (List ℕ) :=
            if c0.contains u1 && c0.contains v1 then some [u1, v1]
            else
              let w0 := if !c0.contains u1 then u1 else v1
              match bfsPath G.1 G.2.2 [w0] c0 with
              | none => none
              | some r1 =>
                let a := r1.getLast?.elim 0 id
                let vertsNoA := G.1.filter fun w => w != a
                let c0NoA := c0.filter fun w => w != a
                match bfsPath vertsNoA G.2.2 r1.dropLast c0NoA with
                | none => none
                | some r2 =>
                  let w1 := r2.headD 0
                  some (takeUpTo r1.reverse w1 ++ r2.tail)
          match earOpt with
          | none => none
          | some p3 =>
            let a := p3.headD 0
            let b := p3.getLast?.elim 0 id
            let crot := rotateTo a c0
            let idx := indexOfNat crot b
            let p1 := crot.take (idx + 1)
            let p2 := (crot.drop idx ++ [a]).reverse
            findCycleFromTheta G a b p1 p2 p3

/-- Empty-edge-list branch of `findCycle3Conn`. -/
theorem findCycle3Conn_of_head_none {G : WGraph} (h : G.2.2.head? = none) :
    findCycle3Conn G = none := by
  simp [findCycle3Conn, h]

/-- Nonempty-edge-list branch of `findCycle3Conn`. -/
theorem findCycle3Conn_of_head_some {G : WGraph} {e0 : WEdge} (h : G.2.2.head? = some e0) :
    findCycle3Conn G =
      let edges' := G.2.2.filter fun e => !edgeMatches e0.1 e0.2.1 e
      match bfsPath G.1 edges' [e0.1] [e0.2.1] with
      | none => none
      | some c0 =>
        if pathWeight G.2.2 (c0 ++ [c0.headD 0]) % 4 == 0 then some c0
        else
          match G.2.2.find? fun e => !isCycleEdge c0 e.1 e.2.1 with
          | none => none
          | some e1 =>
            let earOpt : Option (List ℕ) :=
              if c0.contains e1.1 && c0.contains e1.2.1 then some [e1.1, e1.2.1]
              else
                let w0 := if !c0.contains e1.1 then e1.1 else e1.2.1
                match bfsPath G.1 G.2.2 [w0] c0 with
                | none => none
                | some r1 =>
                  let a := r1.getLast?.elim 0 id
                  match bfsPath (G.1.filter fun w => w != a) G.2.2 r1.dropLast
                      (c0.filter fun w => w != a) with
                  | none => none
                  | some r2 => some (takeUpTo r1.reverse (r2.headD 0) ++ r2.tail)
            match earOpt with
            | none => none
            | some p3 =>
              let a := p3.headD 0
              let b := p3.getLast?.elim 0 id
              let crot := rotateTo a c0
              let idx := indexOfNat crot b
              findCycleFromTheta G a b (crot.take (idx + 1)) (crot.drop idx ++ [a]).reverse p3 := by
  simp [findCycle3Conn, h]

/-! ### 2. Correctness Proofs for 3-Connected Case -/

theorem cycleWeight_eq_pathWeight (edges : List WEdge) {c : List ℕ} (hc : c ≠ []) :
    cycleWeight edges c = pathWeight edges (c ++ [c.headD 0]) := by
  cases c with
  | nil => exact absurd rfl hc
  | cons a r => rfl

private theorem isCycleEdge_iff {G : WGraph} {c : List ℕ} (hc : IsSimpleCycle G c) (u v : ℕ) :
    isCycleEdge c u v = true ↔ (u, v) ∈ cycleAdjPairs c ∨ (v, u) ∈ cycleAdjPairs c := by
  have hadj_mem : ∀ (l : List ℕ) (ab : ℕ × ℕ), ab ∈ pathAdjPairs l → ab.1 ∈ l ∧ ab.2 ∈ l := by
    intro l
    induction l with
    | nil => intro ab h; simp at h
    | cons a r ih =>
      cases r with
      | nil => intro ab h; simp at h
      | cons b s =>
        intro ab h
        simp only [pathAdjPairs_cons_cons, List.mem_cons] at h
        rcases h with rfl | h
        · exact ⟨by simp, by simp⟩
        · obtain ⟨h1, h2⟩ := ih ab h
          exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2⟩
  have hperm : ∀ (l : List ℕ) (k : ℕ), k ≤ l.length →
      ∀ x, x ∈ cycleAdjPairs l ↔ x ∈ cycleAdjPairs (rotateLeft l k) := by
    intro l k hk
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [ih (by omega) x, rotateLeft_succ l k (by omega)]
      cases hd : rotateLeft l k with
      | nil => simp
      | cons a1 t1 =>
        cases t1 with
        | nil => rw [rotateLeft_one_cons]; simp
        | cons b1 r1 =>
          rw [rotateLeft_one_cons a1 (b1 :: r1),
            rotateLeft_one_cycleAdjPairs]
          have h1 : cycleAdjPairs (a1 :: b1 :: r1) =
              (a1, b1) :: (cycleAdjPairs (a1 :: b1 :: r1)).drop 1 := by
            simp
          conv_lhs => rw [h1]
          simp [or_comm]
  unfold isCycleEdge
  by_cases huv : u ∈ c ∧ v ∈ c
  · have hcond : (!c.contains u || !c.contains v) = false := by
      simp [huv.1, huv.2]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hhead : (rotateTo u c).head? = some u := rotateTo_head huv.1
    obtain ⟨hc', _⟩ := isSimpleCycle_rotateTo hc u
    have hiff_rot : ∀ x, x ∈ cycleAdjPairs c ↔ x ∈ cycleAdjPairs (rotateTo u c) :=
      hperm c (indexOfNat c u) (by rw [indexOfNat_eq_idxOf]; exact List.idxOf_le_length)
    rw [hiff_rot (u, v), hiff_rot (v, u)]
    cases hrot : rotateTo u c with
    | nil => rw [hrot] at hhead; simp at hhead
    | cons a rest =>
      rw [hrot] at hhead hc'
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst a
      have hu_not_rest : u ∉ rest := (List.nodup_cons.mp hc'.2.1).1
      cases hr : rest with
      | nil => have := hc'.1; rw [hr] at this; simp at this
      | cons b s =>
        rw [hr] at hu_not_rest
        have hlast_eq : (u :: b :: s).getLast? = some ((b :: s).getLast (by simp)) := by
          simp [List.getLast?_eq_some_getLast]
        have hcap : cycleAdjPairs (u :: b :: s) =
            (u, b) :: (pathAdjPairs (b :: s) ++ [((b :: s).getLast (by simp), u)]) := by
          simp only [cycleAdjPairs_cons]
          have h := pathAdjPairs_append (u :: b :: s) [(b :: s).getLast (by simp), u] _ hlast_eq rfl
          simpa using h
        rw [hcap]
        simp only [List.tail_cons, List.head?_cons,
          List.getLast?_eq_some_getLast (List.cons_ne_nil b s),
          Bool.or_eq_true, beq_iff_eq, Option.some.injEq, List.mem_cons, List.mem_append,
          List.not_mem_nil, or_false, Prod.mk.injEq, and_true, true_and]
        constructor
        · rintro (rfl | hlast)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr hlast.symm))
        · rintro ((rfl | hmid | ⟨h1, _⟩) | (⟨rfl, rfl⟩ | hmid | h1))
          · exact Or.inl rfl
          · exfalso; exact hu_not_rest (hadj_mem _ _ hmid).1
          · exfalso; exact hu_not_rest (h1 ▸ List.getLast_mem (by simp))
          · exfalso; exact hu_not_rest (by simp)
          · exfalso; exact hu_not_rest (hadj_mem _ _ hmid).2
          · exact Or.inr h1.symm
  · have hcond : (!c.contains u || !c.contains v) = true := by
      by_cases hu : u ∈ c
      · have hv : v ∉ c := fun h => huv ⟨hu, h⟩; simp [hv]
      · simp [hu]
    simp only [hcond, ↓reduceIte, Bool.false_eq_true, false_iff, not_or]
    have hmem_cap : ∀ ab ∈ cycleAdjPairs c, ab.1 ∈ c ∧ ab.2 ∈ c := by
      intro ab hab
      cases hc_eq : c with
      | nil => simp [hc_eq] at hab
      | cons a r =>
        rw [hc_eq] at hab
        obtain ⟨h1, h2⟩ := hadj_mem _ ab hab
        simp only [List.mem_append, List.mem_singleton] at h1 h2
        exact ⟨h1.elim id (fun h => h ▸ List.mem_cons_self),
          h2.elim id (fun h => h ▸ List.mem_cons_self)⟩
    exact ⟨fun h => huv (hmem_cap _ h), fun h => huv (hmem_cap _ h).symm⟩

private theorem exists_non_cycle_edge {G : WGraph} (hG : ValidDense G) {c : List ℕ}
    (hc : IsSimpleCycle G c) :
    ∃ e ∈ G.2.2, isCycleEdge c e.1 e.2.1 = false := by
  by_contra hall
  push Not at hall
  have h5 := five_le_verts_of_validDense hG
  have hc_len : c.length ≤ G.1.length := List.Nodup.length_le_of_subset hc.2.1 hc.2.2.1
  have hgt : c.length < G.2.2.length := by have := hG.2.2; omega
  -- Every edge `e ∈ G.2.2` maps into `cycleAdjPairs c` as either `(e.1, e.2.1)` or `(e.2.1, e.1)`.
  have hcap_len : (cycleAdjPairs c).length = c.length := by
    have haux : ∀ (l : List ℕ), (pathAdjPairs l).length = l.length - 1 := by
      intro l
      induction l with
      | nil => simp
      | cons a r ih =>
        cases r with
        | nil => simp
        | cons b s => simp only [pathAdjPairs_cons_cons, List.length_cons] at ih ⊢; omega
    cases c with
    | nil => simp
    | cons a r =>
      simp only [cycleAdjPairs_cons, haux, List.length_append, List.length_cons, List.length_nil]
      omega
  let toPair : WEdge → ℕ × ℕ := fun e =>
    if (e.1, e.2.1) ∈ cycleAdjPairs c then (e.1, e.2.1) else (e.2.1, e.1)
  have hsub : ∀ p ∈ G.2.2.map toPair, p ∈ cycleAdjPairs c := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    have hce : isCycleEdge c e.1 e.2.1 = true := Bool.eq_true_of_not_eq_false (hall e he)
    rcases (isCycleEdge_iff hc e.1 e.2.1).mp hce with h1 | h2
    · simp [toPair, h1]
    · by_cases h1 : (e.1, e.2.1) ∈ cycleAdjPairs c
      · simp [toPair, h1]
      · simp [toPair, h1, h2]
  have hnd : (G.2.2.map toPair).Nodup := by
    have hndE : G.2.2.Nodup := List.Nodup.of_map _ hG.1.2.2.1
    rw [List.nodup_map_iff_inj_on hndE]
    intro e₁ he1 e₂ he2 hEq
    have h1 := (hG.1.2.2.2 e₁ he1).1
    have h2 := (hG.1.2.2.2 e₂ he2).1
    dsimp only [toPair] at hEq
    have hp : (e₁.1, e₁.2.1) = (e₂.1, e₂.2.1) := by
      split_ifs at hEq
      · exact hEq
      · simp only [Prod.mk.injEq] at hEq; omega
      · simp only [Prod.mk.injEq] at hEq; omega
      · simp only [Prod.mk.injEq] at hEq; exact Prod.ext hEq.2 hEq.1
    exact edge_eq_of_endpoints_eq hG.1 he1 he2 hp
  have hle := List.Nodup.length_le_of_subset hnd hsub
  rw [List.length_map, hcap_len] at hle
  omega

private theorem path_decomp_mid {p : List ℕ} {a b : ℕ}
    (hh : p.head? = some a) (hl : p.getLast? = some b) (h3 : 3 ≤ p.length) :
    p = a :: (p.tail.dropLast ++ [b]) ∧ p.tail.dropLast ≠ [] := by
  cases p with
  | nil => simp at h3
  | cons x r =>
    simp only [List.head?_cons, Option.some.injEq] at hh; subst x
    cases r with
    | nil => simp at h3
    | cons y r' =>
      have hrl : (y :: r').getLast? = some b := by rwa [List.getLast?_cons_cons] at hl
      have hlast : (y :: r').getLast (List.cons_ne_nil y r') = b := by
        have h1 := List.getLast?_eq_some_getLast (List.cons_ne_nil y r')
        rw [hrl, Option.some.injEq] at h1; exact h1.symm
      refine ⟨by rw [List.tail_cons, ← hlast, List.dropLast_append_getLast (List.cons_ne_nil y r')],
        fun h => ?_⟩
      have := congrArg List.length h
      simp only [List.tail_cons, List.length_dropLast, List.length_cons, List.length_nil] at this
      simp only [List.length_cons] at h3; omega

/-- Correctness of `findCycleFromTheta`: given any theta subgraph `(p1, p2, p3)` between `a ≠ b`
in a 3-connected `ValidWGraph G`, returns a `0 (mod 4)` simple cycle. -/
theorem findCycleFromTheta_spec {G : WGraph} (hG : ValidWGraph G)
    (h3conn : ∀ u v : ℕ, ∀ x y : ℕ, x ∈ G.1 → y ∈ G.1 → x ≠ u → x ≠ v → y ≠ u → y ≠ v →
      ∃ q, IsSimplePath (G.1.filter fun w => w != u && w != v) G.2.2 q x y)
    {a b : ℕ} (hab : a ≠ b) {p1 p2 p3 : List ℕ}
    (hp1 : IsSimplePath G.1 G.2.2 p1 a b) (hp2 : IsSimplePath G.1 G.2.2 p2 a b)
    (hp3 : IsSimplePath G.1 G.2.2 p3 a b)
    (hd12 : ∀ v ∈ p1, v ∈ p2 → v = a ∨ v = b)
    (hd13 : ∀ v ∈ p1, v ∈ p3 → v = a ∨ v = b)
    (hd23 : ∀ v ∈ p2, v ∈ p3 → v = a ∨ v = b)
    (hl12 : 3 ≤ p1.length ∨ 3 ≤ p2.length)
    (hl13 : 3 ≤ p1.length ∨ 3 ≤ p3.length)
    (hl23 : 3 ≤ p2.length ∨ 3 ≤ p3.length) :
    ∃ c, findCycleFromTheta G a b p1 p2 p3 = some c ∧ IsZeroMod4Cycle G c := by
  have hpick_spec : ∀ (cands : List (List ℕ)),
      (∀ c ∈ cands, IsSimpleCycle G c) →
      (∃ c ∈ cands, cycleWeight G.2.2 c % 4 = 0) →
      ∃ c, pickZeroMod4 G.2.2 cands = some c ∧ IsZeroMod4Cycle G c := by
    intro cands hall ⟨c0, hc0_mem, hc0_w⟩
    unfold pickZeroMod4
    have hpred : ∀ c ∈ cands,
        (pathWeight G.2.2 (c ++ [c.headD 0]) % 4 == 0) = decide (cycleWeight G.2.2 c % 4 = 0) := by
      intro c hc
      have hne : c ≠ [] := by intro h; have := (hall c hc).1; simp [h] at this
      rw [← cycleWeight_eq_pathWeight G.2.2 hne]
      by_cases h0 : cycleWeight G.2.2 c % 4 = 0 <;> simp [h0]
    cases hf : cands.find? (fun c => pathWeight G.2.2 (c ++ [c.headD 0]) % 4 == 0) with
    | none =>
      have := List.find?_eq_none.mp hf c0 hc0_mem
      rw [hpred c0 hc0_mem, decide_eq_true hc0_w] at this
      exact absurd rfl this
    | some c =>
      have hc_mem := List.mem_of_find?_eq_some hf
      have hc_sc := hall c hc_mem
      have hc_ok := List.find?_some (p := fun c => pathWeight G.2.2 (c ++ [c.headD 0]) % 4 == 0) hf
      rw [hpred c hc_mem] at hc_ok
      have hc_w : cycleWeight G.2.2 c % 4 = 0 := of_decide_eq_true hc_ok
      exact ⟨c, rfl, hc_sc, (cycleWeight_even hG hc_sc).1, hc_w⟩
  obtain ⟨hc12, hw12⟩ := isSimpleCycle_of_two_paths hp1 hp2 hab hl12 hd12
  obtain ⟨hc13, hw13⟩ := isSimpleCycle_of_two_paths hp1 hp3 hab hl13 hd13
  obtain ⟨hc23, hw23⟩ := isSimpleCycle_of_two_paths hp2 hp3 hab hl23 hd23
  unfold findCycleFromTheta
  dsimp only
  cases hth : pickZeroMod4 G.2.2 [cycleOfPaths p1 p2, cycleOfPaths p1 p3, cycleOfPaths p2 p3] with
  | some c =>
    unfold pickZeroMod4 at hth
    have hmem : c ∈ [cycleOfPaths p1 p2, cycleOfPaths p1 p3, cycleOfPaths p2 p3] :=
      List.mem_of_find?_eq_some hth
    have hc_sc : IsSimpleCycle G c := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl <;> assumption
    have hne : c ≠ [] := by intro h; have := hc_sc.1; simp [h] at this
    have hc_ok := List.find?_some
      (p := fun c => pathWeight G.2.2 (c ++ [c.headD 0]) % 4 == 0) hth
    rw [← cycleWeight_eq_pathWeight G.2.2 hne] at hc_ok
    exact ⟨c, rfl, hc_sc, (cycleWeight_even hG hc_sc).1, beq_iff_eq.mp hc_ok⟩
  | none =>
    unfold pickZeroMod4 at hth
    -- None of the 3 theta cycles is `0 (mod 4)`, so all 3 paths share the same odd weight
    -- `w0 ∈ {1, 3}`.
    have hno_th : ∀ c ∈ [cycleOfPaths p1 p2, cycleOfPaths p1 p3, cycleOfPaths p2 p3],
        cycleWeight G.2.2 c % 4 ≠ 0 := by
      intro c hc hw
      have hsc : IsSimpleCycle G c := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> assumption
      have hne : c ≠ [] := by intro h; have := hsc.1; simp [h] at this
      have hnone := List.find?_eq_none.mp hth c hc
      rw [← cycleWeight_eq_pathWeight G.2.2 hne, hw] at hnone
      simp at hnone
    have h12_ne : (pathWeight G.2.2 p1 + pathWeight G.2.2 p2) % 4 ≠ 0 :=
      hw12 ▸ hno_th (cycleOfPaths p1 p2) List.mem_cons_self
    have h13_ne : (pathWeight G.2.2 p1 + pathWeight G.2.2 p3) % 4 ≠ 0 :=
      hw13 ▸ hno_th (cycleOfPaths p1 p3) (List.mem_cons_of_mem _ List.mem_cons_self)
    have h23_ne : (pathWeight G.2.2 p2 + pathWeight G.2.2 p3) % 4 ≠ 0 :=
      hw23 ▸ hno_th (cycleOfPaths p2 p3)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hpar12 : pathWeight G.2.2 p1 % 2 = pathWeight G.2.2 p2 % 2 := by
      have h1 := (cycleWeight_even hG hc12).2.2; rw [hw12] at h1; omega
    have hpar13 : pathWeight G.2.2 p1 % 2 = pathWeight G.2.2 p3 % 2 := by
      have h1 := (cycleWeight_even hG hc13).2.2; rw [hw13] at h1; omega
    have hodd_all : pathWeight G.2.2 p1 % 2 = 1 ∧
        pathWeight G.2.2 p1 % 4 = pathWeight G.2.2 p2 % 4 ∧
        pathWeight G.2.2 p1 % 4 = pathWeight G.2.2 p3 % 4 := by
      omega
    -- Relabel `(q1, q2, q3)` so `3 ≤ q1.length` and `3 ≤ q2.length`.
    set ord :=
      if 3 ≤ p1.length && 3 ≤ p2.length then (p1, p2, p3)
      else if 3 ≤ p1.length && 3 ≤ p3.length then (p1, p3, p2)
      else (p2, p3, p1)
    set q1 := ord.1
    set q2 := ord.2.1
    set q3 := ord.2.2
    have hord : IsSimplePath G.1 G.2.2 q1 a b ∧ IsSimplePath G.1 G.2.2 q2 a b ∧
        IsSimplePath G.1 G.2.2 q3 a b ∧
        3 ≤ q1.length ∧ 3 ≤ q2.length ∧
        (∀ v ∈ q1, v ∈ q2 → v = a ∨ v = b) ∧
        (∀ v ∈ q1, v ∈ q3 → v = a ∨ v = b) ∧
        (∀ v ∈ q2, v ∈ q3 → v = a ∨ v = b) ∧
        pathWeight G.2.2 q1 % 2 = 1 ∧
        pathWeight G.2.2 q1 % 4 = pathWeight G.2.2 q2 % 4 ∧
        pathWeight G.2.2 q1 % 4 = pathWeight G.2.2 q3 % 4 := by
      dsimp only [q1, q2, q3, ord]
      split_ifs with h1 h2
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        exact ⟨hp1, hp2, hp3, h1.1, h1.2, hd12, hd13, hd23, hodd_all⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        exact ⟨hp1, hp3, hp2, h2.1, h2.2, hd13, hd12, fun v hv1 hv2 => hd23 v hv2 hv1,
          hodd_all.1, hodd_all.2.2, hodd_all.2.1⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h1 h2
        have hl2 : 3 ≤ p2.length := by
          by_contra hlt; have hl1 := hl12.resolve_right hlt
          have hl3 := hl13.resolve_left (by omega)
          exact absurd hl1 (by omega)
        have hl3 : 3 ≤ p3.length := by
          by_contra hlt; have hl1 := hl13.resolve_right hlt; exact h1 hl1 hl2
        exact ⟨hp2, hp3, hp1, hl2, hl3, hd23, fun v hv1 hv2 => hd12 v hv2 hv1,
          fun v hv1 hv2 => hd13 v hv2 hv1, by dsimp only; omega, by dsimp only; omega,
          by dsimp only; omega⟩
    obtain ⟨hq1, hq2, hq3, hlq1, hlq2, hdq12, hdq13, hdq23, hqw_odd, hqw12, hqw13⟩ := hord
    set i1 := q1.tail.dropLast
    set i2 := q2.tail.dropLast
    set i3 := q3.tail.dropLast
    have hi_prop : ∀ (p : List ℕ), IsSimplePath G.1 G.2.2 p a b → 3 ≤ p.length →
        (p.tail.dropLast ≠ []) ∧
        (∀ v ∈ p.tail.dropLast, v ∈ p ∧ v ≠ a ∧ v ≠ b) ∧
        (∀ v ∈ p, v ≠ a → v ≠ b → v ∈ p.tail.dropLast) := by
      intro p hp hlp
      have hd := path_decomp_mid hp.2.1 hp.2.2.1 hlp
      have hne : p.tail.dropLast ≠ [] := by
        intro h; have := congrArg List.length h
        rw [List.length_dropLast, List.length_tail, List.length_nil] at this; omega
      refine ⟨hne, fun v hv => ?_, fun v hv hva hvb => ?_⟩
      · have hvp : v ∈ p := List.mem_of_mem_tail (List.mem_of_mem_dropLast hv)
        have hnd := hp.1
        rw [hd.1] at hnd
        have ha_not : a ∉ p.tail.dropLast ++ [b] := (List.nodup_cons.mp hnd).1
        have hb_not : b ∉ p.tail.dropLast := fun hb => by
          have := List.nodup_append.mp (List.nodup_cons.mp hnd).2
          exact this.2.2 b hb b (by simp) rfl
        exact ⟨hvp, fun h => ha_not (List.mem_append_left _ (h ▸ hv)), fun h => hb_not (h ▸ hv)⟩
      · rw [hd.1, List.mem_cons, List.mem_append, List.mem_singleton] at hv
        rcases hv with rfl | hv | rfl
        · exact absurd rfl hva
        · exact hv
        · exact absurd rfl hvb
    obtain ⟨hi1_ne, hi1_sub, hi1_cov⟩ := hi_prop q1 hq1 hlq1
    obtain ⟨hi2_ne, hi2_sub, hi2_cov⟩ := hi_prop q2 hq2 hlq2
    obtain ⟨x0, hx0⟩ := List.exists_mem_of_ne_nil i1 hi1_ne
    obtain ⟨y0, hy0⟩ := List.exists_mem_of_ne_nil i2 hi2_ne
    have hx0_p := hi1_sub x0 hx0
    have hy0_p := hi2_sub y0 hy0
    obtain ⟨br0, hbr0⟩ := h3conn a b x0 y0 (hq1.2.2.2.1 x0 hx0_p.1) (hq2.2.2.2.1 y0 hy0_p.1)
      hx0_p.2.1 hx0_p.2.2 hy0_p.2.1 hy0_p.2.2
    obtain ⟨bridge, hbr_eq⟩ := bfsPath_isSome_of_path (hG.1.filter _) hx0
      (List.mem_append_left i3 hy0) hbr0
    rw [hbr_eq]
    obtain ⟨x, hx_i1, y, hy_i23, hbr_sp, hbr_ns, hbr_nt⟩ := bfsPath_spec (hG.1.filter _) hbr_eq
    have hbr_ne : bridge ≠ [] := fun h => by have := hbr_sp.2.1; simp [h] at this
    have hx_head : bridge.headD 0 = x := by
      cases bridge with
      | nil => exact absurd rfl hbr_ne
      | cons u r =>
        have := hbr_sp.2.1; simp only [List.head?_cons, Option.some.injEq] at this; simpa using this
    have hy_last : bridge.getLast?.elim 0 id = y := by simp [hbr_sp.2.2.1]
    have hbr_G : IsSimplePath G.1 G.2.2 bridge x y :=
      ⟨hbr_sp.1, hbr_sp.2.1, hbr_sp.2.2.1,
        fun v hv => (List.mem_filter.mp (hbr_sp.2.2.2.1 v hv)).1, hbr_sp.2.2.2.2⟩
    have hbr_no_ab : ∀ v ∈ bridge, v ≠ a ∧ v ≠ b := fun v hv => by
      have := (List.mem_filter.mp (hbr_sp.2.2.2.1 v hv)).2
      simp only [Bool.and_eq_true, bne_iff_ne] at this
      exact this
    have hbr_int_disj : ∀ v ∈ bridge.tail.dropLast, v ∉ q1 ∧ v ∉ q2 ∧ v ∉ q3 := by
      intro v hv
      have hvm : v ∈ bridge := List.mem_of_mem_tail (List.mem_of_mem_dropLast hv)
      have hv_ne := hbr_no_ab v hvm
      have hv_ni1 : v ∉ i1 := hbr_ns v (List.mem_of_mem_dropLast hv)
      have hv_ni23 : v ∉ i2 ++ i3 := by
        have hv_dl : v ∈ bridge.dropLast := by
          cases hbr : bridge with
          | nil => exact absurd hbr hbr_ne
          | cons u r =>
            rw [hbr] at hv
            have hr_ne : r ≠ [] := by intro h; rw [h] at hv; simp at hv
            rw [List.dropLast_cons_of_ne_nil hr_ne]
            exact List.mem_cons_of_mem u hv
        exact hbr_nt v hv_dl
      refine ⟨fun h => hv_ni1 (hi1_cov v h hv_ne.1 hv_ne.2),
        fun h => hv_ni23 (List.mem_append_left _ (hi2_cov v h hv_ne.1 hv_ne.2)), fun h => ?_⟩
      by_cases hlq3 : 3 ≤ q3.length
      · exact hv_ni23 (List.mem_append_right _ ((hi_prop q3 hq3 hlq3).2.2 v h hv_ne.1 hv_ne.2))
      · have hq3_2 : q3 = [a, b] := by
          cases h3 : q3 with
          | nil => have := hq3.2.1; rw [h3] at this; simp at this
          | cons u r =>
            rw [h3] at hlq3
            cases r with
            | nil =>
              have hh := hq3.2.1; have hl := hq3.2.2.1; rw [h3] at hh hl
              simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
              exact absurd (hh.symm.trans hl) hab
            | cons w s =>
              cases s with
              | nil =>
                have hh := hq3.2.1; have hl := hq3.2.2.1; rw [h3] at hh hl
                simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
                  Option.some.injEq] at hh hl
                subst hh; subst hl; rfl
              | cons _ _ => simp at hlq3
        rw [hq3_2] at h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        exact h.elim hv_ne.1 hv_ne.2
    -- Relabel `(pOne, pTwo, pThree)` so `x ∈ I(pOne)` and `y ∈ I(pTwo)`.
    dsimp only
    rw [hx_head, hy_last]
    set pOne := q1
    set pTwo := if i2.contains y then q2 else q3
    set pThree := if i2.contains y then q3 else q2
    have hp_rel : IsSimplePath G.1 G.2.2 pOne a b ∧ IsSimplePath G.1 G.2.2 pTwo a b ∧
        IsSimplePath G.1 G.2.2 pThree a b ∧
        x ∈ pOne ∧ x ≠ a ∧ x ≠ b ∧
        y ∈ pTwo ∧ y ≠ a ∧ y ≠ b ∧
        (∀ v ∈ pOne, v ∈ pTwo → v = a ∨ v = b) ∧
        (∀ v ∈ pOne, v ∈ pThree → v = a ∨ v = b) ∧
        (∀ v ∈ pTwo, v ∈ pThree → v = a ∨ v = b) ∧
        (∀ v ∈ bridge.tail.dropLast, v ∉ pOne ∧ v ∉ pTwo ∧ v ∉ pThree) ∧
        pathWeight G.2.2 pOne % 2 = 1 ∧
        pathWeight G.2.2 pOne % 4 = pathWeight G.2.2 pTwo % 4 ∧
        pathWeight G.2.2 pOne % 4 = pathWeight G.2.2 pThree % 4 := by
      have hx_p := hi1_sub x hx_i1
      dsimp only [pOne, pTwo, pThree]
      split_ifs with hy2
      · have hy_p := hi2_sub y (List.contains_iff_mem.mp hy2)
        exact ⟨hq1, hq2, hq3, hx_p.1, hx_p.2.1, hx_p.2.2, hy_p.1, hy_p.2.1, hy_p.2.2,
          hdq12, hdq13, hdq23, hbr_int_disj, hqw_odd, hqw12, hqw13⟩
      · have hy3 : y ∈ i3 := (List.mem_append.mp hy_i23).resolve_left
          (fun h => hy2 (List.contains_iff_mem.mpr h))
        have hlq3 : 3 ≤ q3.length := by
          by_contra hlt; have : i3.length = 0 := by
            simp only [i3, List.length_dropLast, List.length_tail]; omega
          have : i3 = [] := List.eq_nil_of_length_eq_zero this
          rw [this] at hy3; cases hy3
        have hy_p := (hi_prop q3 hq3 hlq3).2.1 y hy3
        exact ⟨hq1, hq3, hq2, hx_p.1, hx_p.2.1, hx_p.2.2, hy_p.1, hy_p.2.1, hy_p.2.2,
          hdq13, hdq12, fun v hv1 hv2 => hdq23 v hv2 hv1,
          fun v hv => ⟨(hbr_int_disj v hv).1, (hbr_int_disj v hv).2.2, (hbr_int_disj v hv).2.1⟩,
          hqw_odd, hqw13, hqw12⟩
    obtain ⟨hpO, hpT, hpTh, hxO, hxa, hxb, hyT, hya, hyb, hdOT, hdOTh, hdTTh, hbr_disj,
      hwO_odd, hwOT, hwOTh⟩ := hp_rel
    have hxy : x ≠ y := fun heq => by
      subst heq
      rcases hdOT x hxO hyT with rfl | rfl
      · exact hxa rfl
      · exact hxb rfl
    have hbr_len2 : 2 ≤ bridge.length := by
      cases hbr : bridge with
      | nil => exact absurd hbr hbr_ne
      | cons u r =>
        cases r with
        | nil =>
          have hh := hbr_sp.2.1; have hl := hbr_sp.2.2.1; rw [hbr] at hh hl
          simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
          exact absurd (hh.symm.trans hl) hxy
        | cons _ _ => simp
    have hbr_mem : ∀ v ∈ bridge, v = x ∨ v = y ∨ v ∈ bridge.tail.dropLast := by
      intro v hv
      by_cases hl3 : 3 ≤ bridge.length
      · have hd := path_decomp_mid hbr_G.2.1 hbr_G.2.2.1 hl3
        rw [hd.1, List.mem_cons, List.mem_append, List.mem_singleton] at hv
        rcases hv with rfl | hv | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hv)
        · exact Or.inr (Or.inl rfl)
      · have hbr2 : bridge = [x, y] := by
          cases hbr : bridge with
          | nil => exact absurd hbr hbr_ne
          | cons u r =>
            rw [hbr] at hl3 hbr_len2
            cases r with
            | nil => simp at hbr_len2
            | cons w s =>
              cases s with
              | nil =>
                have hh := hbr_G.2.1; have hl := hbr_G.2.2.1; rw [hbr] at hh hl
                simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
                  Option.some.injEq] at hh hl
                subst hh; subst hl; rfl
              | cons _ _ => simp at hl3
        rw [hbr2] at hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        exact hv.imp id Or.inl
    -- Split `pOne` at `x` into `(r1, s1)` and `pTwo` at `y` into `(r2, s2)`.
    set r1 := takeUpTo pOne x
    set s1 := pOne.drop (indexOfNat pOne x)
    set r2 := takeUpTo pTwo y
    set s2 := pTwo.drop (indexOfNat pTwo y)
    have hsplit : ∀ (p : List ℕ) (z : ℕ), IsSimplePath G.1 G.2.2 p a b → z ∈ p → z ≠ a → z ≠ b →
        let r := takeUpTo p z
        let s := p.drop (indexOfNat p z)
        IsSimplePath G.1 G.2.2 r a z ∧ IsSimplePath G.1 G.2.2 s z b ∧
        (∀ v ∈ r, v ∈ p) ∧ (∀ v ∈ s, v ∈ p) ∧
        (∀ v ∈ r, v ∈ s → v = z) ∧
        2 ≤ r.length ∧ 2 ≤ s.length ∧
        pathWeight G.2.2 r + pathWeight G.2.2 s = pathWeight G.2.2 p := by
      intro p z hp hz hza hzb r s
      obtain ⟨hr_sp, hr_sub, _⟩ := takeUpTo_spec hp hz
      have hidx_lt : p.idxOf z < p.length := List.idxOf_lt_length_iff.mpr hz
      have hp_idx : p[p.idxOf z]'hidx_lt = z := List.getElem_idxOf hidx_lt
      have hs_sp : IsSimplePath G.1 G.2.2 s z b := by
        simpa only [s, indexOfNat_eq_idxOf, hp_idx] using drop_isSimplePath hp hidx_lt
      have hs_sub : ∀ v ∈ s, v ∈ p := fun v hv => List.mem_of_mem_drop hv
      have hdisj_rs : ∀ v ∈ r, v ∈ s → v = z := by
        intro v hvr hvs
        have hvr' : v ∈ p.take (indexOfNat p z + 1) := hvr
        obtain ⟨j1, hj1_lt, hj1_eq⟩ := List.mem_iff_getElem.mp hvr'
        rw [List.length_take] at hj1_lt; rw [List.getElem_take] at hj1_eq
        obtain ⟨j2, hj2_lt, hj2_eq⟩ := List.mem_iff_getElem.mp hvs
        rw [List.length_drop] at hj2_lt; rw [List.getElem_drop] at hj2_eq
        have hj1_p : j1 < p.length := by omega
        have hj2_p : indexOfNat p z + j2 < p.length := by omega
        have heq_idx : j1 = indexOfNat p z + j2 := congrArg Fin.val
          (List.nodup_iff_injective_getElem.mp hp.1 (a₁ := ⟨j1, hj1_p⟩)
            (a₂ := ⟨indexOfNat p z + j2, hj2_p⟩) (hj1_eq.trans hj2_eq.symm))
        have h1 : j1 = indexOfNat p z := by omega
        have hget : p[j1]'hj1_p = p[p.idxOf z]'hidx_lt := by
          simp [h1, indexOfNat_eq_idxOf]
        exact hj1_eq.symm.trans (hget.trans hp_idx)
      have hjoin : r ++ s.tail = p := by
        dsimp only [r, s]; rw [takeUpTo_eq_take]
        rw [indexOfNat_eq_idxOf, ← List.cons_getElem_drop_succ (h := hidx_lt), List.tail_cons,
          List.take_append_drop]
      have hwt : pathWeight G.2.2 r + pathWeight G.2.2 s = pathWeight G.2.2 p := by
        rw [← pathWeight_append G.2.2 r s z hr_sp.2.2.1 hs_sp.2.1, hjoin]
      have hr2 : 2 ≤ r.length := by
        cases h : r with
        | nil =>
          have hh : r.head? = some a := hr_sp.2.1; rw [h] at hh; simp at hh
        | cons u t =>
          cases t with
          | nil =>
            have hh : r.head? = some a := hr_sp.2.1
            have hl : r.getLast? = some z := hr_sp.2.2.1
            rw [h] at hh hl
            simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
            exact absurd (hl.symm.trans hh) hza
          | cons _ _ => simp
      have hs2 : 2 ≤ s.length := by
        cases h : s with
        | nil =>
          have hh : s.head? = some z := hs_sp.2.1; rw [h] at hh; simp at hh
        | cons u t =>
          cases t with
          | nil =>
            have hh : s.head? = some z := hs_sp.2.1
            have hl : s.getLast? = some b := hs_sp.2.2.1
            rw [h] at hh hl
            simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
            exact absurd (hh.symm.trans hl) hzb
          | cons _ _ => simp
      exact ⟨hr_sp, hs_sp, hr_sub, hs_sub, hdisj_rs, hr2, hs2, hwt⟩
    obtain ⟨hr1, hs1, hr1_sub, hs1_sub, hd_r1s1, hlr1, hls1, hwr1s1⟩ :=
      hsplit pOne x hpO hxO hxa hxb
    obtain ⟨hr2, hs2, hr2_sub, hs2_sub, hd_r2s2, hlr2, hls2, hwr2s2⟩ :=
      hsplit pTwo y hpT hyT hya hyb
    have hx_not_T : x ∉ pTwo := fun h => (hdOT x hxO h).elim hxa hxb
    have hx_not_Th : x ∉ pThree := fun h => (hdOTh x hxO h).elim hxa hxb
    have hy_not_O : y ∉ pOne := fun h => (hdOT y h hyT).elim hya hyb
    have hy_not_Th : y ∉ pThree := fun h => (hdTTh y hyT h).elim hya hyb
    have ha_r1 : a ∈ r1 := by
      cases h : r1 with
      | nil => have hh : r1.head? = some a := hr1.2.1; rw [h] at hh; simp at hh
      | cons u t =>
        have hh : r1.head? = some a := hr1.2.1; rw [h] at hh
        simp only [List.head?_cons, Option.some.injEq] at hh; rw [hh]; simp
    have ha_r2 : a ∈ r2 := by
      cases h : r2 with
      | nil => have hh : r2.head? = some a := hr2.2.1; rw [h] at hh; simp at hh
      | cons u t =>
        have hh : r2.head? = some a := hr2.2.1; rw [h] at hh
        simp only [List.head?_cons, Option.some.injEq] at hh; rw [hh]; simp
    have hmem_last : ∀ {l : List ℕ} {w : ℕ}, l.getLast? = some w → w ∈ l := by
      intro l w hl
      cases l with
      | nil => simp at hl
      | cons u t =>
        have h1 := List.getLast?_eq_some_getLast (List.cons_ne_nil u t)
        rw [hl, Option.some.injEq] at h1
        rw [h1]; exact List.getLast_mem (List.cons_ne_nil u t)
    have hb_s1 : b ∈ s1 := hmem_last hs1.2.2.1
    have hb_s2 : b ∈ s2 := hmem_last hs2.2.2.1
    -- Build the 4 simple cycles via `IsSimplePath.append` + `isSimpleCycle_of_two_paths`!
    have hr1q : IsSimplePath G.1 G.2.2 (r1 ++ bridge.tail) a y :=
      hr1.append hbr_G fun v hv1 hv2 => by
        rcases hbr_mem v hv2 with hv | hv | hv_int
        · exact hv
        · exact absurd (hr1_sub v hv1) (hv ▸ hy_not_O)
        · exact absurd (hr1_sub v hv1) (hbr_disj v hv_int).1
    have hq_s2 : IsSimplePath G.1 G.2.2 (bridge ++ s2.tail) x b :=
      hbr_G.append hs2 fun v hv1 hv2 => by
        rcases hbr_mem v hv1 with hv | hv | hv_int
        · exact absurd (hs2_sub v hv2) (hv ▸ hx_not_T)
        · exact hv
        · exact absurd (hs2_sub v hv2) (hbr_disj v hv_int).2.1
    have hr1qs2 : IsSimplePath G.1 G.2.2 ((r1 ++ bridge.tail) ++ s2.tail) a b :=
      hr1q.append hs2 fun v hv1 hv2 => by
        rcases List.mem_append.mp hv1 with hv1 | hv1
        · rcases hdOT v (hr1_sub v hv1) (hs2_sub v hv2) with hv | hv
          · exact absurd (hd_r2s2 a ha_r2 (hv ▸ hv2)).symm hya
          · exact absurd (hd_r1s1 b (hv ▸ hv1) hb_s1).symm hxb
        · rcases hbr_mem v (List.mem_of_mem_tail hv1) with hv | hv | hv_int
          · exact absurd (hs2_sub v hv2) (hv ▸ hx_not_T)
          · exact hv
          · exact absurd (hs2_sub v hv2) (hbr_disj v hv_int).2.1
    have hr2qr : IsSimplePath G.1 G.2.2 (r2 ++ bridge.reverse.tail) a x :=
      hr2.append hbr_G.reverse fun v hv1 hv2 => by
        rcases hbr_mem v (List.mem_reverse.mp hv2) with hv | hv | hv_int
        · exact absurd (hr2_sub v hv1) (hv ▸ hx_not_T)
        · exact hv
        · exact absurd (hr2_sub v hv1) (hbr_disj v hv_int).2.1
    have hr2qrs1 : IsSimplePath G.1 G.2.2 ((r2 ++ bridge.reverse.tail) ++ s1.tail) a b :=
      hr2qr.append hs1 fun v hv1 hv2 => by
        rcases List.mem_append.mp hv1 with hv1 | hv1
        · rcases hdOT v (hs1_sub v hv2) (hr2_sub v hv1) with hv | hv
          · exact absurd (hd_r1s1 a ha_r1 (hv ▸ hv2)).symm hxa
          · exact absurd (hd_r2s2 b (hv ▸ hv1) hb_s2).symm hyb
        · rcases hbr_mem v (List.mem_reverse.mp (List.mem_of_mem_tail hv1)) with hv | hv | hv_int
          · exact hv
          · exact absurd (hs1_sub v hv2) (hv ▸ hy_not_O)
          · exact absurd (hs1_sub v hv2) (hbr_disj v hv_int).1
    -- All 4 cycles are valid simple cycles with exact weight formulas:
    have hlen_app : ∀ (p q : List ℕ), 2 ≤ p.length → 2 ≤ q.length → 3 ≤ (p ++ q.tail).length := by
      intro p q hp hq; rw [List.length_append, List.length_tail]; omega
    obtain ⟨hcyc1, hwc1⟩ := isSimpleCycle_of_two_paths hr1q hr2 hya.symm
      (Or.inl (hlen_app r1 bridge hlr1 hbr_len2)) fun v hv1 hv2 => by
        rcases List.mem_append.mp hv1 with hv1 | hv1
        · rcases hdOT v (hr1_sub v hv1) (hr2_sub v hv2) with hv | hv
          · exact Or.inl hv
          · exact absurd (hd_r2s2 b (hv ▸ hv2) hb_s2).symm hyb
        · rcases hbr_mem v (List.mem_of_mem_tail hv1) with hv | hv | hv_int
          · exact absurd (hr2_sub v hv2) (hv ▸ hx_not_T)
          · exact Or.inr hv
          · exact absurd (hr2_sub v hv2) (hbr_disj v hv_int).2.1
    obtain ⟨hcyc2, hwc2⟩ := isSimpleCycle_of_two_paths hs1 hq_s2 hxb
      (Or.inr (hlen_app bridge s2 hbr_len2 hls2)) fun v hv1 hv2 => by
        rcases List.mem_append.mp hv2 with hv2 | hv2
        · rcases hbr_mem v hv2 with hv | hv | hv_int
          · exact Or.inl hv
          · exact absurd (hs1_sub v hv1) (hv ▸ hy_not_O)
          · exact absurd (hs1_sub v hv1) (hbr_disj v hv_int).1
        · rcases hdOT v (hs1_sub v hv1) (hs2_sub v (List.mem_of_mem_tail hv2)) with hv | hv
          · exact absurd (hd_r1s1 a ha_r1 (hv ▸ hv1)).symm hxa
          · exact Or.inr hv
    obtain ⟨hcyc3, hwc3⟩ := isSimpleCycle_of_two_paths hr1qs2 hpTh hab
      (Or.inl (by
        have h1 := hlen_app r1 bridge hlr1 hbr_len2
        have h2 := hlen_app (r1 ++ bridge.tail) s2 (by omega) hls2
        omega))
      fun v hv1 hv2 => by
        rcases List.mem_append.mp hv1 with hv1 | hv1
        · rcases List.mem_append.mp hv1 with hv1 | hv1
          · exact hdOTh v (hr1_sub v hv1) hv2
          · rcases hbr_mem v (List.mem_of_mem_tail hv1) with hv | hv | hv_int
            · exact absurd (hv ▸ hv2) hx_not_Th
            · exact absurd (hv ▸ hv2) hy_not_Th
            · exact absurd hv2 (hbr_disj v hv_int).2.2
        · exact hdTTh v (hs2_sub v (List.mem_of_mem_tail hv1)) hv2
    obtain ⟨hcyc4, hwc4⟩ := isSimpleCycle_of_two_paths hr2qrs1 hpTh hab
      (Or.inl (by
        have h1 := hlen_app r2 bridge.reverse hlr2 (by simpa using hbr_len2)
        have h2 := hlen_app (r2 ++ bridge.reverse.tail) s1 (by omega) hls1
        omega))
      fun v hv1 hv2 => by
        rcases List.mem_append.mp hv1 with hv1 | hv1
        · rcases List.mem_append.mp hv1 with hv1 | hv1
          · exact hdTTh v (hr2_sub v hv1) hv2
          · rcases hbr_mem v (List.mem_reverse.mp (List.mem_of_mem_tail hv1)) with hv | hv | hv_int
            · exact absurd (hv ▸ hv2) hx_not_Th
            · exact absurd (hv ▸ hv2) hy_not_Th
            · exact absurd hv2 (hbr_disj v hv_int).2.2
        · exact hdOTh v (hs1_sub v (List.mem_of_mem_tail hv1)) hv2
    -- Compute the 4 cycle weights and conclude one is `0 (mod 4)`!
    rw [pathWeight_append G.2.2 r1 bridge x hr1.2.2.1 hbr_G.2.1] at hwc1
    rw [pathWeight_append G.2.2 bridge s2 y hbr_G.2.2.1 hs2.2.1] at hwc2
    rw [pathWeight_append G.2.2 (r1 ++ bridge.tail) s2 y hr1q.2.2.1 hs2.2.1,
      pathWeight_append G.2.2 r1 bridge x hr1.2.2.1 hbr_G.2.1] at hwc3
    rw [pathWeight_append G.2.2 (r2 ++ bridge.reverse.tail) s1 x hr2qr.2.2.1 hs1.2.1,
      pathWeight_append G.2.2 r2 bridge.reverse y hr2.2.2.1 hbr_G.reverse.2.1,
      pathWeight_reverse] at hwc4
    have hev1 := (cycleWeight_even hG hcyc1).2.2
    have hev2 := (cycleWeight_even hG hcyc2).2.2
    have hev3 := (cycleWeight_even hG hcyc3).2.2
    have hev4 := (cycleWeight_even hG hcyc4).2.2
    have hwc1' : cycleWeight G.2.2 (cycleOfPaths (r1 ++ bridge.tail) r2) =
        pathWeight G.2.2 r1 + pathWeight G.2.2 bridge + pathWeight G.2.2 r2 := hwc1
    have hwc2' : cycleWeight G.2.2 (cycleOfPaths s1 (bridge ++ s2.tail)) =
        pathWeight G.2.2 s1 + (pathWeight G.2.2 bridge + pathWeight G.2.2 s2) := hwc2
    have hwc3' : cycleWeight G.2.2 (cycleOfPaths ((r1 ++ bridge.tail) ++ s2.tail) pThree) =
        pathWeight G.2.2 r1 + pathWeight G.2.2 bridge + pathWeight G.2.2 s2 +
          pathWeight G.2.2 pThree := hwc3
    have hwc4' : cycleWeight G.2.2 (cycleOfPaths ((r2 ++ bridge.reverse.tail) ++ s1.tail) pThree) =
        pathWeight G.2.2 r2 + pathWeight G.2.2 bridge + pathWeight G.2.2 s1 +
          pathWeight G.2.2 pThree := hwc4
    have hev1' : cycleWeight G.2.2 (cycleOfPaths (r1 ++ bridge.tail) r2) % 2 = 0 := hev1
    have hev2' : cycleWeight G.2.2 (cycleOfPaths s1 (bridge ++ s2.tail)) % 2 = 0 := hev2
    have hev3' : cycleWeight G.2.2 (cycleOfPaths ((r1 ++ bridge.tail) ++ s2.tail) pThree) % 2 = 0 :=
      hev3
    have hev4' :
        cycleWeight G.2.2 (cycleOfPaths ((r2 ++ bridge.reverse.tail) ++ s1.tail) pThree) % 2 = 0 :=
      hev4
    have hwr1s1' : pathWeight G.2.2 r1 + pathWeight G.2.2 s1 = pathWeight G.2.2 pOne := hwr1s1
    have hwr2s2' : pathWeight G.2.2 r2 + pathWeight G.2.2 s2 = pathWeight G.2.2 pTwo := hwr2s2
    have hex_zero : ∃ c ∈ [cycleOfPaths (r1 ++ bridge.tail) r2,
        cycleOfPaths s1 (bridge ++ s2.tail),
        cycleOfPaths ((r1 ++ bridge.tail) ++ s2.tail) pThree,
        cycleOfPaths ((r2 ++ bridge.reverse.tail) ++ s1.tail) pThree],
        cycleWeight G.2.2 c % 4 = 0 := by
      by_cases h1 : cycleWeight G.2.2 (cycleOfPaths (r1 ++ bridge.tail) r2) % 4 = 0
      · exact ⟨_, by simp, h1⟩
      by_cases h2 : cycleWeight G.2.2 (cycleOfPaths s1 (bridge ++ s2.tail)) % 4 = 0
      · exact ⟨_, by simp, h2⟩
      by_cases h3 : cycleWeight G.2.2 (cycleOfPaths ((r1 ++ bridge.tail) ++ s2.tail) pThree) % 4 = 0
      · exact ⟨_, by simp, h3⟩
      by_cases h4 :
        cycleWeight G.2.2 (cycleOfPaths ((r2 ++ bridge.reverse.tail) ++ s1.tail) pThree) % 4 = 0
      · exact ⟨_, by simp, h4⟩
      omega
    exact hpick_spec _ (fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> assumption) hex_zero

/-- Main correctness theorem for Case 5: in any 3-connected `ValidDense` graph `G`,
`findCycle3Conn G` returns a `0 (mod 4)` simple cycle. -/
theorem findCycle3Conn_spec {G : WGraph} (hG : ValidDense G)
    (h2conn : ∀ u : ℕ, ∀ x y : ℕ, x ∈ G.1 → y ∈ G.1 → x ≠ u → y ≠ u →
      ∃ q, IsSimplePath (G.1.filter fun w => w != u) G.2.2 q x y)
    (h3conn : ∀ u v : ℕ, ∀ x y : ℕ, x ∈ G.1 → y ∈ G.1 → x ≠ u → x ≠ v → y ≠ u → y ≠ v →
      ∃ q, IsSimplePath (G.1.filter fun w => w != u && w != v) G.2.2 q x y)
    (h2edge : ∀ e ∈ G.2.2, ∃ q, IsSimplePath G.1
      (G.2.2.filter fun e' => !edgeMatches e.1 e.2.1 e') q e.1 e.2.1) :
    ∃ c, findCycle3Conn G = some c ∧ IsZeroMod4Cycle G c := by
  have h5 := five_le_verts_of_validDense hG
  have hE_ne : G.2.2 ≠ [] := by
    intro h; have := hG.2.2; rw [h] at this; simp at this; omega
  cases hhd : G.2.2 with
  | nil => exact absurd hhd hE_ne
  | cons e0 es =>
    have he0_mem : e0 ∈ G.2.2 := by rw [hhd]; exact List.mem_cons_self
    have he0 := hG.1.2.2.2 e0 he0_mem
    obtain ⟨q0, hq0⟩ := h2edge e0 he0_mem
    obtain ⟨c0, hc0_eq⟩ := bfsPath_isSome_of_path hG.1.1 (sources := [e0.1]) (targets := [e0.2.1])
      (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) hq0
    obtain ⟨s0, hs0, t0, ht0, hc0_sp, _, _⟩ := bfsPath_spec hG.1.1 hc0_eq
    rw [List.mem_singleton] at hs0 ht0; subst s0; subst t0
    have hc0_sc : IsSimpleCycle G c0 := by
      have hc0_G : IsSimplePath G.1 G.2.2 c0 e0.1 e0.2.1 :=
        ⟨hc0_sp.1, hc0_sp.2.1, hc0_sp.2.2.1, hc0_sp.2.2.2.1, fun uv huv => by
          obtain ⟨e', he', hm⟩ := hasEdge_iff.mp (hc0_sp.2.2.2.2 uv huv)
          exact hasEdge_iff.mpr ⟨e', (List.mem_filter.mp he').1, hm⟩⟩
      have he0_edge : hasEdge G.2.2 e0.1 e0.2.1 = true :=
        hasEdge_iff.mpr ⟨e0, he0_mem, Or.inl ⟨rfl, rfl⟩⟩
      have hc0_len3 : 3 ≤ c0.length := by
        cases h0 : c0 with
        | nil => have := hc0_sp.2.1; rw [h0] at this; simp at this
        | cons x r =>
          cases r with
          | nil =>
            have hh := hc0_sp.2.1; have hl := hc0_sp.2.2.1; rw [h0] at hh hl
            simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
            have := he0.1; omega
          | cons y s =>
            cases s with
            | nil =>
              have hh := hc0_sp.2.1; have hl := hc0_sp.2.2.1; rw [h0] at hh hl
              simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
                Option.some.injEq] at hh hl
              subst hh; subst hl
              have hadj := hc0_sp.2.2.2.2 (e0.1, e0.2.1) (by rw [h0]; simp)
              obtain ⟨e', he', hm⟩ := hasEdge_iff.mp hadj
              have hnot := (List.mem_filter.mp he').2
              have hm' : edgeMatches e0.1 e0.2.1 e' = true := by
                rw [edgeMatches_eq_true_iff]; simp [hm]
              simp [hm'] at hnot
            | cons _ _ => simp
      have hclose : hasEdge G.2.2 e0.2.1 e0.1 = true := by rw [hasEdge_comm]; exact he0_edge
      have hcap : cycleAdjPairs c0 = pathAdjPairs c0 ++ [(e0.2.1, e0.1)] := by
        cases h0 : c0 with
        | nil => simp [h0] at hc0_len3
        | cons x r =>
          have hx : x = e0.1 := by
            have := hc0_sp.2.1; rw [h0] at this; simpa using this
          subst hx
          simp only [cycleAdjPairs_cons]
          rw [← h0]
          have h := pathAdjPairs_append c0 [e0.2.1, e0.1] e0.2.1 hc0_sp.2.2.1 rfl
          simpa using h
      refine ⟨hc0_len3, hc0_G.1, hc0_G.2.2.2.1, fun uv huv => ?_⟩
      rw [hcap, List.mem_append, List.mem_singleton] at huv
      rcases huv with huv | rfl
      · exact hc0_G.2.2.2.2 uv huv
      · exact hclose
    unfold findCycle3Conn
    simp only [hhd, List.head?_cons]
    rw [← hhd, hc0_eq]
    dsimp only
    have hc0_ne : c0 ≠ [] := by intro h; have := hc0_sc.1; simp [h] at this
    by_cases hcw0 : cycleWeight G.2.2 c0 % 4 = 0
    · rw [← cycleWeight_eq_pathWeight G.2.2 hc0_ne, hcw0]
      simp only [beq_self_eq_true, ↓reduceIte]
      exact ⟨c0, rfl, hc0_sc, (cycleWeight_even hG.1 hc0_sc).1, hcw0⟩
    · rw [← cycleWeight_eq_pathWeight G.2.2 hc0_ne]
      have hneq0 : (cycleWeight G.2.2 c0 % 4 == 0) = false := beq_eq_false_iff_ne.mpr hcw0
      simp only [hneq0, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨e_ex, he_ex, hnot_ce⟩ := exists_non_cycle_edge hG hc0_sc
      cases hf1 : G.2.2.find? (fun e => !isCycleEdge c0 e.1 e.2.1) with
      | none =>
        have := List.find?_eq_none.mp hf1 e_ex he_ex
        simp [hnot_ce] at this
      | some e1 =>
        have he1_mem := List.mem_of_find?_eq_some hf1
        have he1_nc : isCycleEdge c0 e1.1 e1.2.1 = false := by
          have := List.find?_some (p := fun e : WEdge => !isCycleEdge c0 e.1 e.2.1) hf1
          simpa using this
        have he1 := hG.1.2.2.2 e1 he1_mem
        -- Build the chord or ear `p3` between distinct vertices `a ≠ b ∈ c0`!
        have hear : ∃ (p3 : List ℕ) (a b : ℕ),
            (if c0.contains e1.1 && c0.contains e1.2.1 then some [e1.1, e1.2.1]
             else
               let w0 := if !c0.contains e1.1 then e1.1 else e1.2.1
               match bfsPath G.1 G.2.2 [w0] c0 with
               | none => none
               | some r1 =>
                 let a := r1.getLast?.elim 0 id
                 let vertsNoA := G.1.filter fun w => w != a
                 let c0NoA := c0.filter fun w => w != a
                 match bfsPath vertsNoA G.2.2 r1.dropLast c0NoA with
                 | none => none
                 | some r2 =>
                   let w1 := r2.headD 0
                   some (takeUpTo r1.reverse w1 ++ r2.tail)) = some p3 ∧
            a ≠ b ∧ a ∈ c0 ∧ b ∈ c0 ∧
            IsSimplePath G.1 G.2.2 p3 a b ∧
            (∀ v ∈ p3, v ∈ c0 → v = a ∨ v = b) ∧
            (p3.length = 2 → isCycleEdge c0 a b = false) := by
          by_cases hboth : e1.1 ∈ c0 ∧ e1.2.1 ∈ c0
          · have hc_both : (c0.contains e1.1 && c0.contains e1.2.1) = true := by
              simp [hboth.1, hboth.2]
            simp only [hc_both, ↓reduceIte]
            refine ⟨[e1.1, e1.2.1], e1.1, e1.2.1, rfl, he1.1.ne, hboth.1, hboth.2,
              ?_, ?_, fun _ => he1_nc⟩
            · refine ⟨by simp [he1.1.ne], rfl, rfl, fun v hv => ?_, fun uv huv => ?_⟩
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl
                · exact he1.2.1
                · exact he1.2.2.1
              · simp only [pathAdjPairs_cons_cons, pathAdjPairs_singleton,
                List.mem_singleton] at huv
                subst huv
                exact hasEdge_iff.mpr ⟨e1, he1_mem, Or.inl ⟨rfl, rfl⟩⟩
            · intro v hv _; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; exact hv
          · have hc_both : (c0.contains e1.1 && c0.contains e1.2.1) = false := by
              by_cases h1 : e1.1 ∈ c0
              · have h2 : e1.2.1 ∉ c0 := fun h => hboth ⟨h1, h⟩; simp [h2]
              · simp [h1]
            simp only [hc_both, Bool.false_eq_true, ↓reduceIte]
            set w0 := if !c0.contains e1.1 then e1.1 else e1.2.1
            have hw0_G : w0 ∈ G.1 := by
              dsimp only [w0]; split_ifs
              · exact he1.2.1
              · exact he1.2.2.1
            have hw0_not_c0 : w0 ∉ c0 := by
              dsimp only [w0]; split_ifs with h1
              · simpa using h1
              · intro h2; exact hboth ⟨by simpa using h1, h2⟩
            obtain ⟨z0, hz0_c0⟩ := List.exists_mem_of_ne_nil c0 hc0_ne
            have hz0_G : z0 ∈ G.1 := hc0_sc.2.2.1 z0 hz0_c0
            obtain ⟨q_r1, hq_r1⟩ := h2conn (G.1.length + G.2.1.length) w0 z0 hw0_G hz0_G
              (fun h => by have := hG.1.2.1 w0 hw0_G; omega)
              (fun h => by have := hG.1.2.1 z0 hz0_G; omega)
            have hq_r1_G : IsSimplePath G.1 G.2.2 q_r1 w0 z0 :=
              ⟨hq_r1.1, hq_r1.2.1, hq_r1.2.2.1,
                fun v hv => (List.mem_filter.mp (hq_r1.2.2.2.1 v hv)).1, hq_r1.2.2.2.2⟩
            obtain ⟨r1, hr1_eq⟩ := bfsPath_isSome_of_path hG.1.1 (List.mem_singleton_self w0)
              hz0_c0 hq_r1_G
            rw [hr1_eq]
            dsimp only
            obtain ⟨s1, hs1, a, ha_c0, hr1_sp, _, hr1_nt⟩ := bfsPath_spec hG.1.1 hr1_eq
            simp only [List.mem_singleton] at hs1; subst hs1
            have ha_last : r1.getLast?.elim 0 id = a := by simp [hr1_sp.2.2.1]
            rw [ha_last]
            have hw0_ne_a : w0 ≠ a := fun h => hw0_not_c0 (h ▸ ha_c0)
            have hw0_dl : w0 ∈ r1.dropLast := by
              have hr1_ne : r1 ≠ [] := fun h => by have := hr1_sp.2.1; simp [h] at this
              cases hr : r1 with
              | nil => exact absurd hr hr1_ne
              | cons u t =>
                have hu : u = w0 := by
                  have := hr1_sp.2.1; rw [hr] at this; simpa using this
                subst hu
                cases t with
                | nil =>
                  have := hr1_sp.2.2.1; rw [hr] at this
                  simp only [List.getLast?_singleton, Option.some.injEq] at this
                  exact absurd this hw0_ne_a
                | cons _ _ => simp
            -- Pick `b0 ∈ c0 \ {a}` (exists since `3 ≤ c0.length` and `c0.Nodup`).
            have hb0_ex : ∃ b0 ∈ c0.filter fun w => w != a, b0 ∈ G.1 := by
              cases hc_eq : c0 with
              | nil => exact absurd hc_eq hc0_ne
              | cons x1 t1 =>
                cases t1 with
                | nil => have := hc0_sc.1; rw [hc_eq] at this; simp at this
                | cons x2 t2 =>
                  have hnd := hc0_sc.2.1; rw [hc_eq] at hnd
                  have hne12 : x1 ≠ x2 :=
                    fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
                  by_cases hx1a : x1 = a
                  · refine ⟨x2, List.mem_filter.mpr ⟨by simp, by simp [hx1a ▸ hne12.symm]⟩,
                      hc0_sc.2.2.1 x2 (by simp [hc_eq])⟩
                  · refine ⟨x1, List.mem_filter.mpr ⟨by simp, by simp [hx1a]⟩,
                      hc0_sc.2.2.1 x1 (by simp [hc_eq])⟩
            obtain ⟨b0, hb0_f, hb0_G⟩ := hb0_ex
            have hb0_ne_a : b0 ≠ a := by have := (List.mem_filter.mp hb0_f).2; simpa using this
            obtain ⟨q_r2, hq_r2⟩ := h2conn a w0 b0 hw0_G hb0_G hw0_ne_a hb0_ne_a
            obtain ⟨r2, hr2_eq⟩ := bfsPath_isSome_of_path (hG.1.1.filter _) hw0_dl hb0_f hq_r2
            rw [hr2_eq]
            dsimp only
            obtain ⟨w1, hw1_dl, b, hb_f, hr2_sp, hr2_ns, hr2_nt⟩ :=
              bfsPath_spec (hG.1.1.filter _) hr2_eq
            have hb_c0 : b ∈ c0 := (List.mem_filter.mp hb_f).1
            have hb_ne_a : b ≠ a := by have := (List.mem_filter.mp hb_f).2; simpa using this
            have hw1_head : r2.headD 0 = w1 := by
              cases hr2 : r2 with
              | nil => have := hr2_sp.2.1; rw [hr2] at this; simp at this
              | cons u t =>
                have := hr2_sp.2.1; rw [hr2] at this; simpa using this
            rw [hw1_head]
            have hw1_not_c0 : w1 ∉ c0 := hr1_nt w1 hw1_dl
            have hw1_in_r1rev : w1 ∈ r1.reverse :=
              List.mem_reverse.mpr (List.mem_of_mem_dropLast hw1_dl)
            obtain ⟨htup_sp, htup_sub, _⟩ := takeUpTo_spec hr1_sp.reverse hw1_in_r1rev
            have hr2_G : IsSimplePath G.1 G.2.2 r2 w1 b :=
              ⟨hr2_sp.1, hr2_sp.2.1, hr2_sp.2.2.1,
                fun v hv => (List.mem_filter.mp (hr2_sp.2.2.2.1 v hv)).1, hr2_sp.2.2.2.2⟩
            have ha_not_r2 : a ∉ r2 := fun h => by
              have := (List.mem_filter.mp (hr2_sp.2.2.2.1 a h)).2; simp at this
            have hp3_sp : IsSimplePath G.1 G.2.2 (takeUpTo r1.reverse w1 ++ r2.tail) a b :=
              htup_sp.append hr2_G fun v hv1 hv2 => by
                have hvr1 : v ∈ r1 := List.mem_reverse.mp (htup_sub v hv1)
                have hv_ne_a : v ≠ a := fun h => ha_not_r2 (h ▸ hv2)
                have hv_dl : v ∈ r1.dropLast := by
                  have hr1_ne : r1 ≠ [] := fun h => by have := hr1_sp.2.1; simp [h] at this
                  have hsp := List.dropLast_append_getLast hr1_ne
                  have hlg : r1.getLast hr1_ne = a := by
                    have h1 := List.getLast?_eq_some_getLast hr1_ne
                    rw [hr1_sp.2.2.1, Option.some.injEq] at h1; exact h1.symm
                  rw [hlg] at hsp
                  rw [← hsp, List.mem_append, List.mem_singleton] at hvr1
                  exact hvr1.resolve_right hv_ne_a
                cases hr2_eq' : r2 with
                | nil => rw [hr2_eq'] at hv2; cases hv2
                | cons u t =>
                  have hu : u = w1 := by
                    have := hr2_sp.2.1; rw [hr2_eq'] at this; simpa using this
                  subst hu
                  rw [hr2_eq'] at hv2
                  rcases List.mem_cons.mp hv2 with rfl | hvt
                  · rfl
                  · exact absurd hv_dl (hr2_ns v (hr2_eq' ▸ hvt))
            have hp3_len3 : 3 ≤ (takeUpTo r1.reverse w1 ++ r2.tail).length := by
              have h1 : 2 ≤ (takeUpTo r1.reverse w1).length := by
                cases h : takeUpTo r1.reverse w1 with
                | nil => have := htup_sp.2.1; rw [h] at this; simp at this
                | cons u t =>
                  cases t with
                  | nil =>
                    have hh := htup_sp.2.1; have hl := htup_sp.2.2.1; rw [h] at hh hl
                    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
                    exact absurd (hh.symm.trans hl) (fun h' => hw1_not_c0 (h' ▸ ha_c0))
                  | cons _ _ => simp
              have h2 : 2 ≤ r2.length := by
                cases h : r2 with
                | nil => have := hr2_sp.2.1; rw [h] at this; simp at this
                | cons u t =>
                  cases t with
                  | nil =>
                    have hh := hr2_sp.2.1; have hl := hr2_sp.2.2.1; rw [h] at hh hl
                    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
                    exact absurd (hh.symm.trans hl) (fun h' => hw1_not_c0 (h' ▸ hb_c0))
                  | cons _ _ => simp
              rw [List.length_append, List.length_tail]; omega
            refine ⟨_, a, b, rfl, hb_ne_a.symm, ha_c0, hb_c0, hp3_sp,
              fun v hv hvc => ?_, fun h => by omega⟩
            rcases List.mem_append.mp hv with hv | hv
            · have hvr1 : v ∈ r1 := List.mem_reverse.mp (htup_sub v hv)
              by_cases hva : v = a
              · exact Or.inl hva
              · exfalso
                have hr1_ne : r1 ≠ [] := fun h => by have := hr1_sp.2.1; simp [h] at this
                have hsp := List.dropLast_append_getLast hr1_ne
                have hlg : r1.getLast hr1_ne = a := by
                  have h1 := List.getLast?_eq_some_getLast hr1_ne
                  rw [hr1_sp.2.2.1, Option.some.injEq] at h1; exact h1.symm
                rw [hlg] at hsp
                rw [← hsp, List.mem_append, List.mem_singleton] at hvr1
                exact hr1_nt v (hvr1.resolve_right hva) hvc
            · by_cases hvb : v = b
              · exact Or.inr hvb
              · exfalso
                have hr2_ne : r2 ≠ [] := fun h => by have := hr2_sp.2.1; simp [h] at this
                have hsp := List.dropLast_append_getLast hr2_ne
                have hlg : r2.getLast hr2_ne = b := by
                  have h1 := List.getLast?_eq_some_getLast hr2_ne
                  rw [hr2_sp.2.2.1, Option.some.injEq] at h1; exact h1.symm
                rw [hlg] at hsp
                have hvr2 : v ∈ r2 := List.mem_of_mem_tail hv
                rw [← hsp, List.mem_append, List.mem_singleton] at hvr2
                have hv_ne_a : v ≠ a := fun h => ha_not_r2 (h ▸ List.mem_of_mem_tail hv)
                exact hr2_nt v (hvr2.resolve_right hvb)
                  (List.mem_filter.mpr ⟨hvc, by simp [hv_ne_a]⟩)
        obtain ⟨p3, a, b, hear_eq, hab, ha_c0, hb_c0, hp3_sp, hp3_disj_c0, hp3_nc⟩ := hear
        dsimp only
        rw [hear_eq]
        dsimp only
        have ha_hd : p3.headD 0 = a := by
          cases h : p3 with
          | nil => have := hp3_sp.2.1; rw [h] at this; simp at this
          | cons u t => have := hp3_sp.2.1; rw [h] at this; simpa using this
        have hb_lt : p3.getLast?.elim 0 id = b := by simp [hp3_sp.2.2.1]
        rw [ha_hd, hb_lt]
        -- Split `crot = rotateTo a c0` at `b` into `p1` and `p2`.
        set crot := rotateTo a c0
        set idx := indexOfNat crot b
        set p1 := crot.take (idx + 1)
        set p2 := (crot.drop idx ++ [a]).reverse
        obtain ⟨hcrot_sc, _⟩ := isSimpleCycle_rotateTo hc0_sc a
        have hcrot_hd : crot.head? = some a := rotateTo_head ha_c0
        have hb_crot : b ∈ crot := mem_rotateTo_iff.mpr hb_c0
        have hidx_lt : idx < crot.length := by
          simp only [idx, indexOfNat_eq_idxOf]; exact List.idxOf_lt_length_iff.mpr hb_crot
        have hcrot_idx : crot[idx]'hidx_lt = b := by
          simp only [idx, indexOfNat_eq_idxOf]; exact List.getElem_idxOf hidx_lt
        -- Directly verify `p1` and `p2` are internally disjoint `a`-to-`b` simple paths in `c0`!
        have hcrot_mem_c0 : ∀ v ∈ crot, v ∈ c0 := fun _ hv => mem_rotateTo_iff.mp hv
        have hidx_pos : 0 < idx := by
          by_contra h0; have hz : idx = 0 := by omega
          have h0b : crot[0]'(by omega) = b := by simpa [hz] using hcrot_idx
          have h0a : crot[0]'(by omega) = a := by
            have hne : crot ≠ [] := by intro h; simp [h] at hidx_lt
            have : crot.head? = some (crot[0]'(by omega)) := by
              rcases List.exists_cons_of_ne_nil hne with ⟨u, t, h⟩
              simp [h]
            exact Option.some.inj (this.symm.trans hcrot_hd)
          exact hab (h0a.symm.trans h0b)
        have hcrot_cap : cycleAdjPairs crot = pathAdjPairs (crot ++ [a]) := by
          cases h : crot with
          | nil => simp [h] at hidx_lt
          | cons u t =>
            rw [h] at hcrot_hd; simp only [List.head?_cons, Option.some.injEq] at hcrot_hd
            subst hcrot_hd; rfl
        have hp1_sp : IsSimplePath G.1 G.2.2 p1 a b := by
          have hp1_eq : p1 = crot.take idx ++ [b] := by
            simp only [p1, List.take_succ_eq_append_getElem hidx_lt, hcrot_idx]
          have hp1_hd : p1.head? = some a := by
            cases h : crot with
            | nil => simp [h] at hidx_lt
            | cons u t => rw [h] at hcrot_hd; simpa [p1, h] using hcrot_hd
          have hp1_last : p1.getLast? = some b := by rw [hp1_eq]; simp
          refine ⟨hcrot_sc.2.1.sublist (List.take_sublist _ _), hp1_hd, hp1_last,
            fun v hv => hcrot_sc.2.2.1 v (List.mem_of_mem_take hv), fun uv huv => ?_⟩
          apply hcrot_sc.2.2.2 uv
          rw [hcrot_cap]
          have hsplit : crot ++ [a] = p1 ++ (crot.drop idx ++ [a]).tail := by
            have hd : crot.drop idx = b :: crot.drop (idx + 1) := by
              rw [← hcrot_idx]; exact (List.cons_getElem_drop_succ (h := hidx_lt)).symm
            rw [hd, List.cons_append, List.tail_cons, ← List.append_assoc, List.take_append_drop]
          have hdh : (crot.drop idx ++ [a]).head? = some b := by
            rw [← List.cons_getElem_drop_succ (h := hidx_lt), hcrot_idx]; rfl
          rw [hsplit, pathAdjPairs_append p1 (crot.drop idx ++ [a]) b hp1_last hdh]
          exact List.mem_append_left _ huv
        have hp2_rev_sp : IsSimplePath G.1 G.2.2 (crot.drop idx ++ [a]) b a := by
          have hdh : (crot.drop idx ++ [a]).head? = some b := by
            rw [← List.cons_getElem_drop_succ (h := hidx_lt), hcrot_idx]; rfl
          have hdl : (crot.drop idx ++ [a]).getLast? = some a := by
            rw [List.getLast?_append_of_ne_nil _ (by simp)]; rfl
          have ha_not_drop : a ∉ crot.drop idx := by
            have hnd : crot.Nodup := hcrot_sc.2.1
            cases h : crot with
            | nil => simp [h] at hidx_lt
            | cons u t =>
              rw [h] at hcrot_hd hnd
              simp only [List.head?_cons, Option.some.injEq] at hcrot_hd
              subst hcrot_hd
              have hsub : (u :: t).drop idx = t.drop (idx - 1) := by
                cases hidx : idx with
                | zero => rw [hidx] at hidx_pos; omega
                | succ k => simp
              rw [hsub]
              exact fun ha => (List.nodup_cons.mp hnd).1 (List.mem_of_mem_drop ha)
          have hnd2 : (crot.drop idx ++ [a]).Nodup :=
            List.nodup_append.mpr ⟨hcrot_sc.2.1.sublist (List.drop_sublist _ _),
              List.nodup_singleton a, fun x hx y hy hxy => by
                simp only [List.mem_singleton] at hy; subst hy; subst hxy; exact ha_not_drop hx⟩
          refine ⟨hnd2, hdh, hdl, fun v hv => ?_, fun uv huv => ?_⟩
          · rcases List.mem_append.mp hv with hv | hv
            · exact hcrot_sc.2.2.1 v (List.mem_of_mem_drop hv)
            · simp only [List.mem_singleton] at hv; subst hv; exact hc0_sc.2.2.1 v ha_c0
          · apply hcrot_sc.2.2.2 uv
            rw [hcrot_cap]
            have hsplit : crot ++ [a] = p1 ++ (crot.drop idx ++ [a]).tail := by
              have hd : crot.drop idx = b :: crot.drop (idx + 1) := by
                rw [← hcrot_idx]; exact (List.cons_getElem_drop_succ (h := hidx_lt)).symm
              rw [hd, List.cons_append, List.tail_cons, ← List.append_assoc, List.take_append_drop]
            rw [hsplit, pathAdjPairs_append p1 (crot.drop idx ++ [a]) b hp1_sp.2.2.1 hdh]
            exact List.mem_append_right _ huv
        have hp2_sp : IsSimplePath G.1 G.2.2 p2 a b := hp2_rev_sp.reverse
        have hd12 : ∀ v ∈ p1, v ∈ p2 → v = a ∨ v = b := by
          intro v hv1 hv2
          rw [List.mem_reverse] at hv2
          rcases List.mem_append.mp hv2 with hv2 | hv2
          · obtain ⟨j1, hj1_lt, hj1_eq⟩ := List.mem_iff_getElem.mp hv1
            rw [List.length_take] at hj1_lt; rw [List.getElem_take] at hj1_eq
            obtain ⟨j2, hj2_lt, hj2_eq⟩ := List.mem_iff_getElem.mp hv2
            rw [List.length_drop] at hj2_lt; rw [List.getElem_drop] at hj2_eq
            have hnd : crot.Nodup := hcrot_sc.2.1
            have hj1_c : j1 < crot.length := by omega
            have hj2_c : idx + j2 < crot.length := by omega
            have heq : j1 = idx + j2 := congrArg Fin.val
              (List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨j1, hj1_c⟩)
                (a₂ := ⟨idx + j2, hj2_c⟩) (hj1_eq.trans hj2_eq.symm))
            have h1 : j1 = idx := by omega
            right; rw [← hj1_eq]; simpa [h1] using hcrot_idx
          · left; exact List.mem_singleton.mp hv2
        have hd13 : ∀ v ∈ p1, v ∈ p3 → v = a ∨ v = b := fun v hv1 hv3 =>
          hp3_disj_c0 v hv3 (hcrot_mem_c0 v (List.mem_of_mem_take hv1))
        have hd23 : ∀ v ∈ p2, v ∈ p3 → v = a ∨ v = b := fun v hv2 hv3 => by
          rw [List.mem_reverse] at hv2
          rcases List.mem_append.mp hv2 with hv2 | hv2
          · exact hp3_disj_c0 v hv3 (hcrot_mem_c0 v (List.mem_of_mem_drop hv2))
          · left; exact List.mem_singleton.mp hv2
        have hl12 : 3 ≤ p1.length ∨ 3 ≤ p2.length := by
          have hc4 : 4 ≤ crot.length := (cycleWeight_even hG.1 hcrot_sc).1
          have h1 : p1.length = idx + 1 := by
            simp [p1, Nat.min_eq_left (by omega : idx + 1 ≤ crot.length)]
          have h2 : p2.length = crot.length - idx + 1 := by simp [p2]
          omega
        have hl13 : 3 ≤ p1.length ∨ 3 ≤ p3.length := by
          by_cases hp3_3 : 3 ≤ p3.length
          · exact Or.inr hp3_3
          · left
            have hp3_2 : p3.length = 2 := by
              cases h : p3 with
              | nil => have := hp3_sp.2.1; rw [h] at this; simp at this
              | cons u t =>
                cases t with
                | nil =>
                  have hh := hp3_sp.2.1; have hl := hp3_sp.2.2.1; rw [h] at hh hl
                  simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
                  exact absurd (hh.symm.trans hl) hab
                | cons _ s => rw [h] at hp3_3; cases s <;> simp at hp3_3 ⊢
            have hnc := hp3_nc hp3_2
            have h1 : p1.length = idx + 1 := by
              simp [p1, Nat.min_eq_left (by omega : idx + 1 ≤ crot.length)]
            by_contra hlt
            have hidx1 : idx = 1 := by omega
            have hce : isCycleEdge c0 a b = true := by
              have hcond : (!c0.contains a || !c0.contains b) = false := by
                simp [ha_c0, hb_c0]
              unfold isCycleEdge
              simp only [hcond, Bool.false_eq_true, ↓reduceIte]
              have hhead_t : crot.tail.head? = some b := by
                cases h : crot with
                | nil => simp [h] at hidx_lt
                | cons u t =>
                  cases t with
                  | nil => rw [h] at hidx_lt; simp at hidx_lt; omega
                  | cons v s =>
                    have h1b : (u :: v :: s)[1]'(by simp) = b := by
                      simpa [h, hidx1] using hcrot_idx
                    simpa using h1b
              simp [crot, hhead_t]
            rw [hnc] at hce; cases hce
        have hl23 : 3 ≤ p2.length ∨ 3 ≤ p3.length := by
          by_cases hp3_3 : 3 ≤ p3.length
          · exact Or.inr hp3_3
          · left
            have hp3_2 : p3.length = 2 := by
              cases h : p3 with
              | nil => have := hp3_sp.2.1; rw [h] at this; simp at this
              | cons u t =>
                cases t with
                | nil =>
                  have hh := hp3_sp.2.1; have hl := hp3_sp.2.2.1; rw [h] at hh hl
                  simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
                  exact absurd (hh.symm.trans hl) hab
                | cons _ s => rw [h] at hp3_3; cases s <;> simp at hp3_3 ⊢
            have hnc := hp3_nc hp3_2
            have h2 : p2.length = crot.length - idx + 1 := by simp [p2]
            by_contra hlt
            have hidx_last : idx = crot.length - 1 := by omega
            have hce : isCycleEdge c0 a b = true := by
              have hcond : (!c0.contains a || !c0.contains b) = false := by
                simp [ha_c0, hb_c0]
              unfold isCycleEdge
              simp only [hcond, Bool.false_eq_true, ↓reduceIte]
              have hlast_t : crot.tail.getLast? = some b := by
                cases h : crot with
                | nil => simp [h] at hidx_lt
                | cons u t =>
                  have ht_ne : t ≠ [] := by intro ht; rw [h, ht] at hidx_lt; simp at hidx_lt; omega
                  rw [List.tail_cons, List.getLast?_eq_some_getLast ht_ne,
                    List.getLast_eq_getElem ht_ne]
                  have hlt' : idx < (u :: t).length := h ▸ hidx_lt
                  have hget : (u :: t)[idx]'hlt' = b := by simpa [h] using hcrot_idx
                  rw [h] at hidx_last
                  simp only [List.length_cons] at hidx_last
                  have ht_pos : 0 < t.length := List.length_pos_of_ne_nil ht_ne
                  have hlen_t : idx = (t.length - 1) + 1 := by omega
                  have : t[t.length - 1]'(by omega) = b := by
                    simpa [hlen_t] using hget
                  rw [this]
              simp [crot, hlast_t]
            rw [hnc] at hce; cases hce
        exact findCycleFromTheta_spec hG.1 h3conn hab hp1_sp hp2_sp hp3_sp hd12 hd13 hd23
          hl12 hl13 hl23

end Papers.arxiv_2503_17114

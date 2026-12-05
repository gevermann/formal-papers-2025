module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Barré, Mikaël Pichot, "On the
   classification of CW complexes with prescribed links", arXiv:2502.16308,
   https://arxiv.org/abs/2502.16308v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16308.TwentySevenComplexes

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases

/-!
# Orbit-Reduced Exhaustive Classification Search for Single-Vertex MK Complexes

This module formalizes the orbit-reduced canonical exhaustive search over single-vertex
Möbius–Kantor wired complexes (`WiredMK`) in Lean with standard Lean axioms, proving completeness
of the $27$-complex list `mk27Complex` (`exists_iso_mk27Complex_of_wiredMK`).

## Source correspondence

Corresponds to the computer-assisted completeness claim in §0 and the recursive search algorithm
in §2 of `arXiv:2502.16308v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_16308

/-! ### 1. Compact Search State, Algorithm, and Fast Iso Checker -/

section SearchAlgorithm

private structure Rev4 where
  a0 : ℕ
  a1 : ℕ
  a2 : ℕ
  a3 : ℕ
  deriving DecidableEq

private structure Rev16 where
  q0 : Rev4
  q1 : Rev4
  q2 : Rev4
  q3 : Rev4
  deriving DecidableEq

private def Rev4.get (q : Rev4) (i : ℕ) : ℕ :=
  match i with | 0 => q.a0 | 1 => q.a1 | 2 => q.a2 | _ => q.a3

private def Rev4.set (q : Rev4) (i v : ℕ) : Rev4 :=
  match i with
  | 0 => { q with a0 := v }
  | 1 => { q with a1 := v }
  | 2 => { q with a2 := v }
  | _ => { q with a3 := v }

private def Rev16.get (r : Rev16) (x : ℕ) : ℕ :=
  if x < 8 then
    if x < 4 then r.q0.get x else r.q1.get (x - 4)
  else
    if x < 12 then r.q2.get (x - 8) else r.q3.get (x - 12)

private def Rev16.set (r : Rev16) (x v : ℕ) : Rev16 :=
  if x < 8 then
    if x < 4 then { r with q0 := r.q0.set x v }
    else { r with q1 := r.q1.set (x - 4) v }
  else
    if x < 12 then { r with q2 := r.q2.set (x - 8) v }
    else { r with q3 := r.q3.set (x - 12) v }

private def rev4All16 : Rev4 := ⟨16, 16, 16, 16⟩
private def rev16All16 : Rev16 := ⟨rev4All16, rev4All16, rev4All16, rev4All16⟩

private def mkInc (u : ℕ) : List (ℕ × ℕ) :=
  match u with
  | 0 => [(1, 0), (5, 1), (15, 2)]
  | 1 => [(0, 0), (2, 3), (12, 4)]
  | 2 => [(1, 3), (3, 5), (7, 6)]
  | 3 => [(2, 5), (4, 7), (14, 8)]
  | 4 => [(3, 7), (5, 9), (9, 10)]
  | 5 => [(0, 1), (4, 9), (6, 11)]
  | 6 => [(5, 11), (7, 12), (11, 13)]
  | 7 => [(2, 6), (6, 12), (8, 14)]
  | 8 => [(7, 14), (9, 15), (13, 16)]
  | 9 => [(4, 10), (8, 15), (10, 17)]
  | 10 => [(9, 17), (11, 18), (15, 19)]
  | 11 => [(6, 13), (10, 18), (12, 20)]
  | 12 => [(1, 4), (11, 20), (13, 21)]
  | 13 => [(8, 16), (12, 21), (14, 22)]
  | 14 => [(3, 8), (13, 22), (15, 23)]
  | 15 => [(0, 2), (10, 19), (14, 23)]
  | _ => []

private def mkEdgeEnds (e : ℕ) : ℕ × ℕ :=
  match e with
  | 0 => (0, 1) | 1 => (0, 5) | 2 => (0, 15) | 3 => (1, 2)
  | 4 => (1, 12) | 5 => (2, 3) | 6 => (2, 7) | 7 => (3, 4)
  | 8 => (3, 14) | 9 => (4, 5) | 10 => (4, 9) | 11 => (5, 6)
  | 12 => (6, 7) | 13 => (6, 11) | 14 => (7, 8) | 15 => (8, 9)
  | 16 => (8, 13) | 17 => (9, 10) | 18 => (10, 11) | 19 => (10, 15)
  | 20 => (11, 12) | 21 => (12, 13) | 22 => (13, 14) | _ => (14, 15)

private def eraseNat (e : ℕ) : List ℕ → Option (List ℕ)
  | [] => none
  | x :: xs =>
      if x == e then some xs
      else match eraseNat e xs with
        | none => none
        | some xs' => some (x :: xs')

private def findBoth (rev : Rev16) : List ℕ → Option (ℕ × ℕ × ℕ)
  | [] => none
  | e :: es =>
      let p := mkEdgeEnds e
      if rev.get p.1 < 16 && rev.get p.2 < 16 then some (p.1, p.2, e)
      else findBoth rev es

private def findOne (rev : Rev16) : List ℕ → Option (ℕ × ℕ × ℕ)
  | [] => none
  | e :: es =>
      let p := mkEdgeEnds e
      if rev.get p.1 < 16 then some (p.1, p.2, e)
      else if rev.get p.2 < 16 then some (p.2, p.1, e)
      else findOne rev es

private def pickEdge (rev : Rev16) (rest : List ℕ) : Option (ℕ × ℕ × List ℕ) :=
  match findBoth rev rest with
  | some (u, v, e) => match eraseNat e rest with | some r => some (u, v, r) | none => none
  | none => match findOne rev rest with
    | some (u, v, e) => match eraseNat e rest with | some r => some (u, v, r) | none => none
    | none => match rest with
      | [] => none
      | e :: r => let p := mkEdgeEnds e; some (p.1, p.2, r)

private structure SearchState where
  rev : Rev16
  rest : List ℕ
  faces : List (ℕ × ℕ × ℕ)

private def forUnassignedLoop (rev : Rev16) (x : ℕ) (f : ℕ → Rev16 → List SearchState) :
    ℕ → List SearchState
  | 0 => []
  | n + 1 =>
      let y := 15 - n
      if y != x && rev.get y == 16 then
        f y ((rev.set x y).set y x) ++ forUnassignedLoop rev x f n
      else forUnassignedLoop rev x f n

private def forUnassignedRevS (rev : Rev16) (x : ℕ) (f : ℕ → Rev16 → List SearchState) :
    List SearchState :=
  let r := rev.get x
  if r < 16 then f r rev
  else forUnassignedLoop rev x f 16

private def stepSearch (s : SearchState) : List SearchState :=
  match pickEdge s.rev s.rest with
  | none => []
  | some (u₀, v₀, rest₀) =>
      forUnassignedRevS s.rev u₀ fun d₂ rev₁ ↦
        forUnassignedRevS rev₁ v₀ fun rd₀ rev₂ ↦
          (mkInc rd₀).flatMap fun (d₁, e₁) ↦
            match eraseNat e₁ rest₀ with
            | none => []
            | some rest₁ =>
                let rd₁ := rev₂.get d₁
                if rd₁ < 16 then
                  (mkInc d₂).flatMap fun (x, e₂) ↦
                    if x == rd₁ then
                      match eraseNat e₂ rest₁ with
                      | none => []
                      | some rest₂ => [⟨rev₂, rest₂, (v₀, d₁, d₂) :: s.faces⟩]
                    else []
                else
                  (mkInc d₂).flatMap fun (rd₁', e₂) ↦
                    if rd₁' != d₁ && rev₂.get rd₁' == 16 then
                      match eraseNat e₂ rest₁ with
                      | none => []
                      | some rest₂ =>
                          [⟨(rev₂.set d₁ rd₁').set rd₁' d₁, rest₂,
                            (v₀, d₁, d₂) :: s.faces⟩]
                    else []

private def searchN : ℕ → List SearchState → List SearchState
  | 0, ss => ss
  | k + 1, ss => searchN k (ss.flatMap stepSearch)

private def initEdges : List ℕ := List.range 24
private def initRev (t₀ : ℕ) : Rev16 := (rev16All16.set 0 t₀).set t₀ 0
private def initState (t₀ : ℕ) : SearchState := ⟨initRev t₀, initEdges, []⟩

private def mkAutTable : List (List ℕ) :=
  [[1, 0, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2],
   [1, 0, 5, 6, 7, 2, 3, 4, 9, 8, 13, 14, 15, 10, 11, 12],
   [15, 0, 1, 12, 13, 14, 3, 2, 7, 8, 9, 4, 5, 6, 11, 10],
   [15, 0, 5, 4, 9, 10, 11, 6, 7, 8, 13, 12, 1, 2, 3, 14],
   [5, 0, 1, 2, 7, 6, 11, 12, 13, 8, 9, 10, 15, 14, 3, 4],
   [5, 0, 15, 10, 9, 4, 3, 14, 13, 8, 7, 2, 1, 12, 11, 6],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
   [0, 1, 12, 11, 10, 15, 14, 13, 8, 9, 4, 3, 2, 7, 6, 5],
   [2, 1, 0, 5, 4, 3, 14, 15, 10, 9, 8, 13, 12, 11, 6, 7],
   [2, 1, 12, 13, 8, 7, 6, 11, 10, 9, 4, 5, 0, 15, 14, 3],
   [12, 1, 0, 15, 10, 11, 6, 5, 4, 9, 8, 7, 2, 3, 14, 13],
   [12, 1, 2, 7, 8, 13, 14, 3, 4, 9, 10, 15, 0, 5, 6, 11],
   [3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4],
   [3, 2, 7, 8, 9, 4, 5, 6, 11, 10, 15, 0, 1, 12, 13, 14],
   [1, 2, 3, 14, 15, 0, 5, 4, 9, 10, 11, 6, 7, 8, 13, 12],
   [1, 2, 7, 6, 11, 12, 13, 8, 9, 10, 15, 14, 3, 4, 5, 0],
   [7, 2, 3, 4, 9, 8, 13, 14, 15, 10, 11, 12, 1, 0, 5, 6],
   [7, 2, 1, 12, 11, 6, 5, 0, 15, 10, 9, 4, 3, 14, 13, 8],
   [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1],
   [2, 3, 14, 13, 12, 1, 0, 15, 10, 11, 6, 5, 4, 9, 8, 7],
   [4, 3, 2, 7, 6, 5, 0, 1, 12, 11, 10, 15, 14, 13, 8, 9],
   [4, 3, 14, 15, 10, 9, 8, 13, 12, 11, 6, 7, 2, 1, 0, 5],
   [14, 3, 2, 1, 12, 13, 8, 7, 6, 11, 10, 9, 4, 5, 0, 15],
   [14, 3, 4, 9, 10, 15, 0, 5, 6, 11, 12, 1, 2, 7, 8, 13],
   [5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6],
   [5, 4, 9, 10, 11, 6, 7, 8, 13, 12, 1, 2, 3, 14, 15, 0],
   [3, 4, 5, 0, 1, 2, 7, 6, 11, 12, 13, 8, 9, 10, 15, 14],
   [3, 4, 9, 8, 13, 14, 15, 10, 11, 12, 1, 0, 5, 6, 7, 2],
   [9, 4, 5, 6, 11, 10, 15, 0, 1, 12, 13, 14, 3, 2, 7, 8],
   [9, 4, 3, 14, 13, 8, 7, 2, 1, 12, 11, 6, 5, 0, 15, 10],
   [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3],
   [4, 5, 0, 15, 14, 3, 2, 1, 12, 13, 8, 7, 6, 11, 10, 9],
   [6, 5, 4, 9, 8, 7, 2, 3, 14, 13, 12, 1, 0, 15, 10, 11],
   [6, 5, 0, 1, 12, 11, 10, 15, 14, 13, 8, 9, 4, 3, 2, 7],
   [0, 5, 4, 3, 14, 15, 10, 9, 8, 13, 12, 11, 6, 7, 2, 1],
   [0, 5, 6, 11, 12, 1, 2, 7, 8, 13, 14, 3, 4, 9, 10, 15],
   [7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8],
   [7, 6, 11, 12, 13, 8, 9, 10, 15, 14, 3, 4, 5, 0, 1, 2],
   [5, 6, 7, 2, 3, 4, 9, 8, 13, 14, 15, 10, 11, 12, 1, 0],
   [5, 6, 11, 10, 15, 0, 1, 12, 13, 14, 3, 2, 7, 8, 9, 4],
   [11, 6, 7, 8, 13, 12, 1, 2, 3, 14, 15, 0, 5, 4, 9, 10],
   [11, 6, 5, 0, 15, 10, 9, 4, 3, 14, 13, 8, 7, 2, 1, 12],
   [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5],
   [6, 7, 2, 1, 0, 5, 4, 3, 14, 15, 10, 9, 8, 13, 12, 11],
   [8, 7, 6, 11, 10, 9, 4, 5, 0, 15, 14, 3, 2, 1, 12, 13],
   [8, 7, 2, 3, 14, 13, 12, 1, 0, 15, 10, 11, 6, 5, 4, 9],
   [2, 7, 6, 5, 0, 1, 12, 11, 10, 15, 14, 13, 8, 9, 4, 3],
   [2, 7, 8, 13, 14, 3, 4, 9, 10, 15, 0, 5, 6, 11, 12, 1],
   [9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10],
   [9, 8, 13, 14, 15, 10, 11, 12, 1, 0, 5, 6, 7, 2, 3, 4],
   [7, 8, 9, 4, 5, 6, 11, 10, 15, 0, 1, 12, 13, 14, 3, 2],
   [7, 8, 13, 12, 1, 2, 3, 14, 15, 0, 5, 4, 9, 10, 11, 6],
   [13, 8, 9, 10, 15, 14, 3, 4, 5, 0, 1, 2, 7, 6, 11, 12],
   [13, 8, 7, 2, 1, 12, 11, 6, 5, 0, 15, 10, 9, 4, 3, 14],
   [8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7],
   [8, 9, 4, 3, 2, 7, 6, 5, 0, 1, 12, 11, 10, 15, 14, 13],
   [10, 9, 8, 13, 12, 11, 6, 7, 2, 1, 0, 5, 4, 3, 14, 15],
   [10, 9, 4, 5, 0, 15, 14, 3, 2, 1, 12, 13, 8, 7, 6, 11],
   [4, 9, 8, 7, 2, 3, 14, 13, 12, 1, 0, 15, 10, 11, 6, 5],
   [4, 9, 10, 15, 0, 5, 6, 11, 12, 1, 2, 7, 8, 13, 14, 3],
   [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12],
   [11, 10, 15, 0, 1, 12, 13, 14, 3, 2, 7, 8, 9, 4, 5, 6],
   [9, 10, 11, 6, 7, 8, 13, 12, 1, 2, 3, 14, 15, 0, 5, 4],
   [9, 10, 15, 14, 3, 4, 5, 0, 1, 2, 7, 6, 11, 12, 13, 8],
   [15, 10, 11, 12, 1, 0, 5, 6, 7, 2, 3, 4, 9, 8, 13, 14],
   [15, 10, 9, 4, 3, 14, 13, 8, 7, 2, 1, 12, 11, 6, 5, 0],
   [10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
   [10, 11, 6, 5, 4, 9, 8, 7, 2, 3, 14, 13, 12, 1, 0, 15],
   [12, 11, 10, 15, 14, 13, 8, 9, 4, 3, 2, 7, 6, 5, 0, 1],
   [12, 11, 6, 7, 2, 1, 0, 5, 4, 3, 14, 15, 10, 9, 8, 13],
   [6, 11, 10, 9, 4, 5, 0, 15, 14, 3, 2, 1, 12, 13, 8, 7],
   [6, 11, 12, 1, 2, 7, 8, 13, 14, 3, 4, 9, 10, 15, 0, 5],
   [13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 15, 14],
   [13, 12, 1, 2, 3, 14, 15, 0, 5, 4, 9, 10, 11, 6, 7, 8],
   [11, 12, 13, 8, 9, 10, 15, 14, 3, 4, 5, 0, 1, 2, 7, 6],
   [11, 12, 1, 0, 5, 6, 7, 2, 3, 4, 9, 8, 13, 14, 15, 10],
   [1, 12, 13, 14, 3, 2, 7, 8, 9, 4, 5, 6, 11, 10, 15, 0],
   [1, 12, 11, 6, 5, 0, 15, 10, 9, 4, 3, 14, 13, 8, 7, 2],
   [12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
   [12, 13, 8, 7, 6, 11, 10, 9, 4, 5, 0, 15, 14, 3, 2, 1],
   [14, 13, 12, 1, 0, 15, 10, 11, 6, 5, 4, 9, 8, 7, 2, 3],
   [14, 13, 8, 9, 4, 3, 2, 7, 6, 5, 0, 1, 12, 11, 10, 15],
   [8, 13, 12, 11, 6, 7, 2, 1, 0, 5, 4, 3, 14, 15, 10, 9],
   [8, 13, 14, 3, 4, 9, 10, 15, 0, 5, 6, 11, 12, 1, 2, 7],
   [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
   [15, 14, 3, 4, 5, 0, 1, 2, 7, 6, 11, 12, 13, 8, 9, 10],
   [13, 14, 15, 10, 11, 12, 1, 0, 5, 6, 7, 2, 3, 4, 9, 8],
   [13, 14, 3, 2, 7, 8, 9, 4, 5, 6, 11, 10, 15, 0, 1, 12],
   [3, 14, 15, 0, 5, 4, 9, 10, 11, 6, 7, 8, 13, 12, 1, 2],
   [3, 14, 13, 8, 7, 2, 1, 12, 11, 6, 5, 0, 15, 10, 9, 4],
   [14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
   [14, 15, 10, 9, 8, 13, 12, 11, 6, 7, 2, 1, 0, 5, 4, 3],
   [0, 15, 14, 3, 2, 1, 12, 13, 8, 7, 6, 11, 10, 9, 4, 5],
   [0, 15, 10, 11, 6, 5, 4, 9, 8, 7, 2, 3, 14, 13, 12, 1],
   [10, 15, 14, 13, 8, 9, 4, 3, 2, 7, 6, 5, 0, 1, 12, 11],
   [10, 15, 0, 5, 6, 11, 12, 1, 2, 7, 8, 13, 14, 3, 4, 9]]

private def rawFaceMatchBool (aut r₂rev : List ℕ) (t₁ t₂ : ℕ × ℕ × ℕ) : Bool :=
  let c₀ := aut.getD t₁.1 16
  let c₁ := aut.getD t₁.2.1 16
  let c₂ := aut.getD t₁.2.2 16
  let d₀ := r₂rev.getD c₀ 16
  let d₁ := r₂rev.getD c₁ 16
  let d₂ := r₂rev.getD c₂ 16
  let b₀ := t₂.1
  let b₁ := t₂.2.1
  let b₂ := t₂.2.2
  (b₀ == c₀ && b₁ == c₁ && b₂ == c₂) ||
  (b₁ == c₀ && b₂ == c₁ && b₀ == c₂) ||
  (b₂ == c₀ && b₀ == c₁ && b₁ == c₂) ||
  (b₀ == d₀ && b₂ == d₁ && b₁ == d₂) ||
  (b₁ == d₀ && b₀ == d₁ && b₂ == d₂) ||
  (b₂ == d₀ && b₁ == d₁ && b₀ == d₂)

private def fin16Nats : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

private def stateIsoBool (s : SearchState) (i k : ℕ) : Bool :=
  let r₂ := mk27RawList.getD i ⟨[], []⟩
  let aut := mkAutTable.getD k []
  fin16Nats.all (fun x ↦
    aut.getD (s.rev.get x) 16 == r₂.rev.getD (aut.getD x 16) 16) &&
  s.faces.all fun t₁ ↦ r₂.faces.any fun t₂ ↦ rawFaceMatchBool aut r₂.rev t₁ t₂

private def checkStatesCerts : List SearchState → List (ℕ × ℕ) → Bool
  | [], [] => true
  | s :: ss, (i, k) :: cs =>
      i < 27 && k < 96 && stateIsoBool s i k && checkStatesCerts ss cs
  | _, _ => false

end SearchAlgorithm

/-! ### 2. Table Specifications, Search Invariant, and Soundness -/

section CompletenessProof

private theorem mkAutTable_eq :
    (List.finRange 96).all (fun k ↦
      (List.finRange 16).all fun x ↦
        (mkAutTable.getD k.1 []).getD x.1 16 == (mkAutOfIdx k x).1) = true := by
  decide

private theorem mkAutTable_out :
    (List.finRange 96).all (fun k ↦ (mkAutTable.getD k.1 []).getD 16 16 == 16) = true := by
  decide

private theorem mkEdgeEnds_valid :
    (List.finRange 24).all (fun e ↦
      let p := mkEdgeEnds e.1
      p.1 < 16 && p.2 < 16) = true := by
  decide

private theorem mkEdgeEnds_adj :
    (List.finRange 24).all (fun e ↦
      let p := mkEdgeEnds e.1
      decide (moebiusKantorCyclicGraph.Adj
        ⟨p.1 % 16, Nat.mod_lt _ (by decide)⟩
        ⟨p.2 % 16, Nat.mod_lt _ (by decide)⟩)) = true := by
  decide

private theorem mkEdgeEnds_inj_bool :
    (List.finRange 24).all (fun e₁ ↦ (List.finRange 24).all fun e₂ ↦
      (e₁ == e₂) ||
      let p := mkEdgeEnds e₁.1
      let q := mkEdgeEnds e₂.1
      !((p.1 == q.1 && p.2 == q.2) || (p.1 == q.2 && p.2 == q.1))) = true := by
  decide

private theorem mkInc_complete_bool :
    (List.finRange 16).all (fun u ↦ (List.finRange 16).all fun v ↦
      !decide (moebiusKantorCyclicGraph.Adj u v) ||
      (mkInc u.1).any fun (w, e) ↦
        w == v.1 && e < 24 &&
        let p := mkEdgeEnds e
        (p.1 == u.1 && p.2 == v.1) || (p.2 == u.1 && p.1 == v.1)) = true := by
  decide

private theorem mk27Raw_rev_getD_eq :
    (List.finRange 27).all (fun i ↦ (List.finRange 16).all fun x ↦
      (mk27Raw i).rev.getD x.1 16 == ((mk27Wired i).rev x).1) = true := by
  decide

private theorem mk27Raw_faces_len :
    (List.finRange 27).all (fun i ↦ (mk27Raw i).faces.length == 8) = true := by
  decide

private theorem mk27Raw_faces_eq :
    (List.finRange 27).all (fun i ↦ (List.finRange 8).all fun f ↦
      let t := (mk27Raw i).faces.getD f.1 (0, 0, 0)
      t.1 == ((mk27Wired i).faces f 0).1 &&
      t.2.1 == ((mk27Wired i).faces f 1).1 &&
      t.2.2 == ((mk27Wired i).faces f 2).1) = true := by
  decide

private lemma mkAutTable_getD (k : Fin 96) (x : Fin 16) :
    (mkAutTable.getD k.1 []).getD x.1 16 = (mkAutOfIdx k x).1 := by
  have h1 := List.all_eq_true.mp mkAutTable_eq k (List.mem_finRange k)
  have h2 := List.all_eq_true.mp h1 x (List.mem_finRange x)
  exact beq_iff_eq.mp h2

private lemma mkAutTable_getD_16 (k : Fin 96) :
    (mkAutTable.getD k.1 []).getD 16 16 = 16 :=
  beq_iff_eq.mp (List.all_eq_true.mp mkAutTable_out k (List.mem_finRange k))

private lemma mk27Raw_rev_getD (i : Fin 27) (x : Fin 16) :
    (mk27Raw i).rev.getD x.1 16 = ((mk27Wired i).rev x).1 := by
  have h1 := List.all_eq_true.mp mk27Raw_rev_getD_eq i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 x (List.mem_finRange x)
  exact beq_iff_eq.mp h2

private def edgeEnd0 (e : ℕ) : Fin 16 :=
  ⟨(mkEdgeEnds e).1 % 16, Nat.mod_lt _ (by decide)⟩

private def edgeEnd1 (e : ℕ) : Fin 16 :=
  ⟨(mkEdgeEnds e).2 % 16, Nat.mod_lt _ (by decide)⟩

private def edgeSym2 (e : ℕ) : Sym2 (Fin 16) :=
  s(edgeEnd0 e, edgeEnd1 e)

private lemma mkEdgeEnds_lt {e : ℕ} (he : e < 24) :
    (mkEdgeEnds e).1 < 16 ∧ (mkEdgeEnds e).2 < 16 := by
  have h := List.all_eq_true.mp mkEdgeEnds_valid ⟨e, he⟩ (List.mem_finRange _)
  simpa [Bool.and_eq_true] using h

private lemma edgeEnd0_val {e : ℕ} (he : e < 24) : (edgeEnd0 e).1 = (mkEdgeEnds e).1 :=
  Nat.mod_eq_of_lt (mkEdgeEnds_lt he).1

private lemma edgeEnd1_val {e : ℕ} (he : e < 24) : (edgeEnd1 e).1 = (mkEdgeEnds e).2 :=
  Nat.mod_eq_of_lt (mkEdgeEnds_lt he).2

private lemma edgeSym2_inj {e₁ e₂ : ℕ} (h₁ : e₁ < 24) (h₂ : e₂ < 24)
    (heq : edgeSym2 e₁ = edgeSym2 e₂) : e₁ = e₂ := by
  have hchk := List.all_eq_true.mp
    (List.all_eq_true.mp mkEdgeEnds_inj_bool ⟨e₁, h₁⟩ (List.mem_finRange _))
    ⟨e₂, h₂⟩ (List.mem_finRange _)
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hchk
  rcases hchk with h | hfalse
  · exact Fin.ext_iff.mp h
  · exfalso
    rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have ha' : (mkEdgeEnds e₁).1 = (mkEdgeEnds e₂).1 := by
        simpa [edgeEnd0_val h₁, edgeEnd0_val h₂] using congrArg Fin.val ha
      have hb' : (mkEdgeEnds e₁).2 = (mkEdgeEnds e₂).2 := by
        simpa [edgeEnd1_val h₁, edgeEnd1_val h₂] using congrArg Fin.val hb
      simp [ha', hb'] at hfalse
    · have ha' : (mkEdgeEnds e₁).1 = (mkEdgeEnds e₂).2 := by
        simpa [edgeEnd0_val h₁, edgeEnd1_val h₂] using congrArg Fin.val ha
      have hb' : (mkEdgeEnds e₁).2 = (mkEdgeEnds e₂).1 := by
        simpa [edgeEnd1_val h₁, edgeEnd0_val h₂] using congrArg Fin.val hb
      simp [ha', hb'] at hfalse

private lemma mkInc_mem_of_adj {u v : Fin 16} (hadj : moebiusKantorCyclicGraph.Adj u v) :
    ∃ e, e < 24 ∧ (v.1, e) ∈ mkInc u.1 ∧ edgeSym2 e = s(u, v) := by
  have hchk := List.all_eq_true.mp
    (List.all_eq_true.mp mkInc_complete_bool u (List.mem_finRange u)) v (List.mem_finRange v)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with hno | ⟨⟨w, e⟩, hmem, ⟨⟨hw, he24⟩, hpair⟩⟩
  · exact absurd hadj hno
  · dsimp only at hw he24 hpair
    subst hw
    refine ⟨e, he24, hmem, ?_⟩
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha : edgeEnd0 e = u := Fin.ext ((edgeEnd0_val he24).trans h1)
      have hb : edgeEnd1 e = v := Fin.ext ((edgeEnd1_val he24).trans h2)
      rw [edgeSym2, ha, hb]
    · have ha : edgeEnd0 e = v := Fin.ext ((edgeEnd0_val he24).trans h2)
      have hb : edgeEnd1 e = u := Fin.ext ((edgeEnd1_val he24).trans h1)
      rw [edgeSym2, ha, hb, Sym2.eq_swap]

private lemma rev4_get_set_self (q : Rev4) (i : Fin 4) (v : ℕ) : (q.set i.1 v).get i.1 = v := by
  fin_cases i <;> rfl

private lemma rev4_get_set_ne (q : Rev4) {i j : Fin 4} (h : j ≠ i) (v : ℕ) :
    (q.set i.1 v).get j.1 = q.get j.1 := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl

private lemma rev16_get_set_self (r : Rev16) (x : Fin 16) (v : ℕ) :
    (r.set x.1 v).get x.1 = v := by
  fin_cases x <;> rfl

private lemma rev16_get_set_ne (r : Rev16) {x y : Fin 16} (h : y ≠ x) (v : ℕ) :
    (r.set x.1 v).get y.1 = r.get y.1 := by
  have hxy : y.1 ≠ x.1 := Fin.val_ne_of_ne h
  simp only [Rev16.set, Rev16.get]
  by_cases hx8 : x.1 < 8 <;> by_cases hy8 : y.1 < 8 <;> simp only [hx8, hy8, ↓reduceIte]
  · by_cases hx4 : x.1 < 4 <;> by_cases hy4 : y.1 < 4 <;> simp only [hx4, hy4, ↓reduceIte]
    · exact rev4_get_set_ne r.q0 (i := ⟨x.1, hx4⟩) (j := ⟨y.1, hy4⟩)
        (Fin.ne_of_val_ne hxy) v
    · exact rev4_get_set_ne r.q1 (i := ⟨x.1 - 4, by omega⟩) (j := ⟨y.1 - 4, by omega⟩)
        (Fin.ne_of_val_ne (show y.1 - 4 ≠ x.1 - 4 by omega)) v
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · by_cases hx12 : x.1 < 12 <;> by_cases hy12 : y.1 < 12 <;>
      simp only [hx12, hy12, ↓reduceIte]
    · exact rev4_get_set_ne r.q2 (i := ⟨x.1 - 8, by omega⟩) (j := ⟨y.1 - 8, by omega⟩)
        (Fin.ne_of_val_ne (show y.1 - 8 ≠ x.1 - 8 by omega)) v
    · exact rev4_get_set_ne r.q3 (i := ⟨x.1 - 12, by omega⟩) (j := ⟨y.1 - 12, by omega⟩)
        (Fin.ne_of_val_ne (show y.1 - 12 ≠ x.1 - 12 by omega)) v

private lemma rev16All16_get (x : Fin 16) : rev16All16.get x.1 = 16 := by
  fin_cases x <;> rfl

private lemma eraseNat_some_of_mem {e : ℕ} :
    ∀ {l : List ℕ}, e ∈ l → ∃ l', eraseNat e l = some l'
  | [], h => absurd h List.not_mem_nil
  | x :: xs, h => by
      by_cases hxe : x = e
      · exact ⟨xs, by simp [eraseNat, hxe]⟩
      · have hmem : e ∈ xs := (List.mem_cons.mp h).resolve_left (Ne.symm hxe)
        obtain ⟨xs', hxs'⟩ := eraseNat_some_of_mem hmem
        exact ⟨x :: xs', by simp [eraseNat, hxe, hxs']⟩

private lemma eraseNat_spec {e : ℕ} :
    ∀ {l l' : List ℕ}, l.Nodup → eraseNat e l = some l' →
      l'.Nodup ∧ ∀ x, x ∈ l' ↔ x ∈ l ∧ x ≠ e
  | [], _, _, hs => by simp [eraseNat] at hs
  | a :: xs, l', hnodup, hs => by
      rw [List.nodup_cons] at hnodup
      by_cases hae : a = e
      · simp only [eraseNat, hae, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hs
        subst hs
        refine ⟨hnodup.2, fun x ↦ ⟨fun hx ↦ ⟨List.mem_cons_of_mem _ hx, fun hxe ↦
          hnodup.1 (by rw [hxe, ← hae] at hx; exact hx)⟩, fun ⟨hx, hne⟩ ↦ ?_⟩⟩
        exact (List.mem_cons.mp hx).resolve_left (by rw [hae]; exact hne)
      · have hae' : (a == e) = false := beq_false_of_ne hae
        simp only [eraseNat, hae', Bool.false_eq_true, ↓reduceIte] at hs
        cases hrec : eraseNat e xs with
        | none => rw [hrec] at hs; simp at hs
        | some xs' =>
            rw [hrec] at hs
            simp only [Option.some.injEq] at hs
            subst hs
            obtain ⟨hn', hmem'⟩ := eraseNat_spec hnodup.2 hrec
            have ha_notin : a ∉ xs' := fun h ↦ hnodup.1 ((hmem' a).mp h).1
            refine ⟨List.nodup_cons.mpr ⟨ha_notin, hn'⟩, fun x ↦ ?_⟩
            simp only [List.mem_cons, hmem']
            constructor
            · rintro (rfl | ⟨hx, hne⟩)
              · exact ⟨Or.inl rfl, hae⟩
              · exact ⟨Or.inr hx, hne⟩
            · rintro ⟨rfl | hx, hne⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hx, hne⟩

private lemma findBoth_spec {rev : Rev16} :
    ∀ {l : List ℕ} {u v e : ℕ}, findBoth rev l = some (u, v, e) →
      e ∈ l ∧ (u, v) = mkEdgeEnds e
  | [], _, _, _, h => by simp [findBoth] at h
  | x :: xs, u, v, e, h => by
      simp only [findBoth] at h
      split_ifs at h with hc
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨List.mem_cons_self, rfl⟩
      · obtain ⟨hm, hp⟩ := findBoth_spec h
        exact ⟨List.mem_cons_of_mem _ hm, hp⟩

private lemma findOne_spec {rev : Rev16} :
    ∀ {l : List ℕ} {u v e : ℕ}, findOne rev l = some (u, v, e) →
      e ∈ l ∧ ((u, v) = mkEdgeEnds e ∨ (v, u) = mkEdgeEnds e)
  | [], _, _, _, h => by simp [findOne] at h
  | x :: xs, u, v, e, h => by
      simp only [findOne] at h
      split_ifs at h with h1 h2
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨List.mem_cons_self, Or.inl rfl⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨List.mem_cons_self, Or.inr rfl⟩
      · obtain ⟨hm, hp⟩ := findOne_spec h
        exact ⟨List.mem_cons_of_mem _ hm, hp⟩

private lemma pickEdge_spec {rev : Rev16} {l : List ℕ} (hne : l ≠ []) :
    ∃ u v e r, pickEdge rev l = some (u, v, r) ∧ e ∈ l ∧ eraseNat e l = some r ∧
      ((u, v) = mkEdgeEnds e ∨ (v, u) = mkEdgeEnds e) := by
  unfold pickEdge
  cases hfb : findBoth rev l with
  | some p =>
      rcases p with ⟨u, v, e⟩
      obtain ⟨he, hmk⟩ := findBoth_spec hfb
      obtain ⟨r, hr⟩ := eraseNat_some_of_mem he
      exact ⟨u, v, e, r, by simp [hr], he, hr, Or.inl hmk⟩
  | none =>
      cases hfo : findOne rev l with
      | some p =>
          rcases p with ⟨u, v, e⟩
          obtain ⟨he, hmk⟩ := findOne_spec hfo
          obtain ⟨r, hr⟩ := eraseNat_some_of_mem he
          exact ⟨u, v, e, r, by simp [hr], he, hr, hmk⟩
      | none =>
          cases l with
          | nil => exact absurd rfl hne
          | cons e r =>
              refine ⟨(mkEdgeEnds e).1, (mkEdgeEnds e).2, e, r, rfl, List.mem_cons_self,
                ?_, Or.inl rfl⟩
              simp [eraseNat]

private def RevMatch (W : WiredMK) (rev : Rev16) : Prop :=
  ∀ x : Fin 16,
    rev.get x.1 = 16 ∨ (rev.get x.1 = (W.rev x).1 ∧ rev.get (W.rev x).1 = x.1)

private lemma revMatch_set_pair {W : WiredMK} {rev : Rev16} (hrev : RevMatch W rev)
    {a : Fin 16} (ha : rev.get a.1 = 16) :
    let b := W.rev a
    let rev' := (rev.set a.1 b.1).set b.1 a.1
    b ≠ a ∧ rev.get b.1 = 16 ∧ RevMatch W rev' ∧ rev'.get a.1 = b.1 ∧ rev'.get b.1 = a.1 := by
  intro b rev'
  have hne : b ≠ a := W.rev_ne a
  have hb16 : rev.get b.1 = 16 := by
    rcases hrev b with h | ⟨_, hback⟩
    · exact h
    · exfalso
      have h' : rev.get a.1 = b.1 := by simpa [b, W.rev_rev] using hback
      rw [ha] at h'
      exact absurd h' (by omega)
  have hg_a : rev'.get a.1 = b.1 := by
    dsimp [rev']
    rw [rev16_get_set_ne _ hne.symm a.1, rev16_get_set_self]
  have hg_b : rev'.get b.1 = a.1 := rev16_get_set_self _ b a.1
  refine ⟨hne, hb16, fun x ↦ ?_, hg_a, hg_b⟩
  by_cases hxa : x = a
  · subst hxa; right; exact ⟨hg_a, hg_b⟩
  · by_cases hxb : x = b
    · subst hxb; right; simpa [b, W.rev_rev] using ⟨hg_b, hg_a⟩
    · have hrxa : W.rev x ≠ a := fun h ↦ hxb (by
        have h' := congrArg W.rev h
        simpa [b, W.rev_rev] using h')
      have hrxb : W.rev x ≠ b := fun h ↦ hxa (by
        have h' := congrArg W.rev h
        simpa [b, W.rev_rev] using h')
      have hx_eq : rev'.get x.1 = rev.get x.1 := by
        dsimp [rev']
        rw [rev16_get_set_ne _ hxb a.1, rev16_get_set_ne _ hxa b.1]
      have hrx_eq : rev'.get (W.rev x).1 = rev.get (W.rev x).1 := by
        dsimp [rev']
        rw [rev16_get_set_ne _ hrxb a.1, rev16_get_set_ne _ hrxa b.1]
      rw [hx_eq, hrx_eq]
      exact hrev x

private lemma mem_forUnassignedLoop {rev : Rev16} {x : ℕ} {f : ℕ → Rev16 → List SearchState} :
    ∀ n : ℕ, n ≤ 16 → ∀ {y : ℕ}, 16 - n ≤ y → y < 16 → y ≠ x → rev.get y = 16 →
      ∀ s ∈ f y ((rev.set x y).set y x), s ∈ forUnassignedLoop rev x f n
  | 0, _, y, hy1, hy2, _, _, _, _ => by omega
  | n + 1, hn, y, hy1, hy2, hyx, hry, s, hs => by
      by_cases heq : y = 15 - n
      · unfold forUnassignedLoop
        dsimp only
        split_ifs with h
        · rw [← heq]; exact List.mem_append_left _ hs
        · exfalso; simp [← heq, hyx, hry] at h
      · have hy1' : 16 - n ≤ y := by omega
        have hrec := mem_forUnassignedLoop n (by omega) hy1' hy2 hyx hry s hs
        unfold forUnassignedLoop
        dsimp only
        split_ifs
        · exact List.mem_append_right _ hrec
        · exact hrec

private lemma mem_forUnassignedRevS_of_revMatch {W : WiredMK} {rev : Rev16}
    (hrev : RevMatch W rev) (x : Fin 16) (f : ℕ → Rev16 → List SearchState) :
    ∃ rev', RevMatch W rev' ∧ rev'.get x.1 = (W.rev x).1 ∧
      ∀ s ∈ f (W.rev x).1 rev', s ∈ forUnassignedRevS rev x.1 f := by
  rcases hrev x with hx16 | ⟨hval, _⟩
  · obtain ⟨hne, hb16, hrev', hg_a, _⟩ := revMatch_set_pair hrev hx16
    refine ⟨(rev.set x.1 (W.rev x).1).set (W.rev x).1 x.1, hrev', hg_a, fun s hs ↦ ?_⟩
    unfold forUnassignedRevS
    dsimp only
    split_ifs with hlt
    · rw [hx16] at hlt; omega
    · exact mem_forUnassignedLoop 16 le_rfl (by omega) (W.rev x).2
        (Fin.val_ne_of_ne hne) hb16 s hs
  · refine ⟨rev, hrev, hval, fun s hs ↦ ?_⟩
    unfold forUnassignedRevS
    dsimp only
    split_ifs with hlt
    · rw [hval]; exact hs
    · rw [hval] at hlt; exact absurd (W.rev x).2 hlt

private def vec3 (a b c : Fin 16) : Fin 3 → Fin 16
  | 0 => a
  | 1 => b
  | _ => c

private def vec3Nat (t : ℕ × ℕ × ℕ) : Fin 3 → Fin 16 :=
  vec3 ⟨t.1 % 16, Nat.mod_lt _ (by decide)⟩
    ⟨t.2.1 % 16, Nat.mod_lt _ (by decide)⟩
    ⟨t.2.2 % 16, Nat.mod_lt _ (by decide)⟩

private def TripleRel (rev : Fin 16 → Fin 16) (g h : Fin 3 → Fin 16) : Prop :=
  (∃ s : Fin 3, ∀ i : Fin 3, h i = g (s + i)) ∨
  (∃ s : Fin 3, ∀ i : Fin 3, h i = rev (g (s - i)))

private lemma tripleRel_symm {rev : Fin 16 → Fin 16} (hinv : ∀ x, rev (rev x) = x)
    {g h : Fin 3 → Fin 16} (hgh : TripleRel rev g h) : TripleRel rev h g := by
  rcases hgh with ⟨s, hs⟩ | ⟨s, hs⟩
  · refine Or.inl ⟨-s, fun i ↦ ?_⟩
    rw [hs (-s + i)]
    congr 1
    fin_cases s <;> fin_cases i <;> rfl
  · refine Or.inr ⟨s, fun i ↦ ?_⟩
    rw [hs (s - i), hinv]
    congr 1
    fin_cases s <;> fin_cases i <;> rfl

private lemma tripleRel_trans {rev : Fin 16 → Fin 16} (hinv : ∀ x, rev (rev x) = x)
    {a b c : Fin 3 → Fin 16} (hab : TripleRel rev a b) (hbc : TripleRel rev b c) :
    TripleRel rev a c := by
  rcases hab with ⟨s₁, hs₁⟩ | ⟨s₁, hs₁⟩ <;> rcases hbc with ⟨s₂, hs₂⟩ | ⟨s₂, hs₂⟩
  · refine Or.inl ⟨s₁ + s₂, fun i ↦ ?_⟩
    rw [hs₂ i, hs₁ (s₂ + i), add_assoc]
  · refine Or.inr ⟨s₁ + s₂, fun i ↦ ?_⟩
    rw [hs₂ i, hs₁ (s₂ - i), add_sub_assoc]
  · refine Or.inr ⟨s₁ - s₂, fun i ↦ ?_⟩
    rw [hs₂ i, hs₁ (s₂ + i)]
    congr 2
    fin_cases s₁ <;> fin_cases s₂ <;> fin_cases i <;> rfl
  · refine Or.inl ⟨s₁ - s₂, fun i ↦ ?_⟩
    rw [hs₂ i, hs₁ (s₂ - i), hinv]
    congr 1
    fin_cases s₁ <;> fin_cases s₂ <;> fin_cases i <;> rfl

private lemma tripleRel_map {rev₁ rev₂ : Fin 16 → Fin 16} (φ : Fin 16 → Fin 16)
    (hφ : ∀ x, φ (rev₁ x) = rev₂ (φ x)) {g h : Fin 3 → Fin 16} (hgh : TripleRel rev₁ g h) :
    TripleRel rev₂ (φ ∘ g) (φ ∘ h) := by
  rcases hgh with ⟨s, hs⟩ | ⟨s, hs⟩
  · exact Or.inl ⟨s, fun i ↦ congrArg φ (hs i)⟩
  · exact Or.inr ⟨s, fun i ↦ (congrArg φ (hs i)).trans (hφ _)⟩

private lemma stepSearch_face_data (W : WiredMK) {f₀ : Fin 8} {i₀ : Fin 3} {u₀ v₀ : Fin 16}
    (hc : W.cornerEdge (f₀, i₀) = s(u₀, v₀)) :
    ∃ d₁ : Fin 16, ∃ i₁ i₂ : Fin 3,
      i₁ ≠ i₀ ∧ i₂ ≠ i₀ ∧ i₂ ≠ i₁ ∧
      W.cornerEdge (f₀, i₁) = s(W.rev v₀, d₁) ∧
      moebiusKantorCyclicGraph.Adj (W.rev v₀) d₁ ∧
      W.cornerEdge (f₀, i₂) = s(W.rev u₀, W.rev d₁) ∧
      moebiusKantorCyclicGraph.Adj (W.rev u₀) (W.rev d₁) ∧
      TripleRel W.rev (vec3 v₀ d₁ (W.rev u₀)) (W.faces f₀) := by
  have hc' : s(W.rev (W.faces f₀ ((finRotate 3).symm i₀)), W.faces f₀ i₀) = s(u₀, v₀) := hc
  rcases Sym2.eq_iff.mp hc' with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · have hd2 : W.faces f₀ ((finRotate 3).symm i₀) = W.rev u₀ := by
      have h' := congrArg W.rev hu; rwa [W.rev_rev] at h'
    let d₁ := W.faces f₀ (finRotate 3 i₀)
    refine ⟨d₁, finRotate 3 i₀, (finRotate 3).symm i₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · fin_cases i₀ <;> decide
    · fin_cases i₀ <;> decide
    · fin_cases i₀ <;> decide
    · change s(W.rev (W.faces f₀ ((finRotate 3).symm (finRotate 3 i₀))),
        W.faces f₀ (finRotate 3 i₀)) = s(W.rev v₀, d₁)
      rw [(finRotate 3).symm_apply_apply, hv]
    · have hadj := W.corner_adj f₀ (finRotate 3 i₀)
      rwa [(finRotate 3).symm_apply_apply, hv] at hadj
    · have hrot : (finRotate 3).symm ((finRotate 3).symm i₀) = finRotate 3 i₀ := by
        fin_cases i₀ <;> rfl
      change s(W.rev (W.faces f₀ ((finRotate 3).symm ((finRotate 3).symm i₀))),
        W.faces f₀ ((finRotate 3).symm i₀)) = s(W.rev u₀, W.rev d₁)
      rw [hrot, hd2, Sym2.eq_swap]
    · have hadj := (W.corner_adj f₀ ((finRotate 3).symm i₀)).symm
      have hrot : (finRotate 3).symm ((finRotate 3).symm i₀) = finRotate 3 i₀ := by
        fin_cases i₀ <;> rfl
      rwa [hrot, hd2] at hadj
    · have hstep0 : ∀ j : Fin 3, vec3 v₀ d₁ (W.rev u₀) j = W.faces f₀ (i₀ + j) := by
        intro j
        fin_cases j
        · simpa [vec3] using hv.symm
        · dsimp only [vec3, d₁]
          fin_cases i₀ <;> rfl
        · rw [← hd2]; dsimp only [vec3]
          fin_cases i₀ <;> rfl
      refine Or.inl ⟨-i₀, fun i ↦ ?_⟩
      rw [hstep0 (-i₀ + i)]
      congr 1; exact (add_neg_cancel_left i₀ i).symm
  · have hrd0 : W.faces f₀ ((finRotate 3).symm i₀) = W.rev v₀ := by
      have h' := congrArg W.rev hv; rwa [W.rev_rev] at h'
    let d₁ := W.rev (W.faces f₀ (finRotate 3 i₀))
    have hrd1 : W.rev d₁ = W.faces f₀ (finRotate 3 i₀) := W.rev_rev _
    refine ⟨d₁, (finRotate 3).symm i₀, finRotate 3 i₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · fin_cases i₀ <;> decide
    · fin_cases i₀ <;> decide
    · fin_cases i₀ <;> decide
    · have hrot : (finRotate 3).symm ((finRotate 3).symm i₀) = finRotate 3 i₀ := by
        fin_cases i₀ <;> rfl
      change s(W.rev (W.faces f₀ ((finRotate 3).symm ((finRotate 3).symm i₀))),
        W.faces f₀ ((finRotate 3).symm i₀)) = s(W.rev v₀, d₁)
      rw [hrot, hrd0, Sym2.eq_swap]
    · have hadj := (W.corner_adj f₀ ((finRotate 3).symm i₀)).symm
      have hrot : (finRotate 3).symm ((finRotate 3).symm i₀) = finRotate 3 i₀ := by
        fin_cases i₀ <;> rfl
      rwa [hrot, hrd0] at hadj
    · change s(W.rev (W.faces f₀ ((finRotate 3).symm (finRotate 3 i₀))),
        W.faces f₀ (finRotate 3 i₀)) = s(W.rev u₀, W.rev d₁)
      rw [(finRotate 3).symm_apply_apply, hu, ← hrd1]
    · have hadj := W.corner_adj f₀ (finRotate 3 i₀)
      rwa [(finRotate 3).symm_apply_apply, hu, ← hrd1] at hadj
    · have hstep0 : ∀ j : Fin 3,
          vec3 v₀ d₁ (W.rev u₀) j = W.rev (W.faces f₀ ((finRotate 3).symm i₀ - j)) := by
        intro j
        fin_cases j
        · simpa [vec3] using hv.symm
        · dsimp only [vec3, d₁]
          fin_cases i₀ <;> rfl
        · rw [← hu]; dsimp only [vec3]
          fin_cases i₀ <;> rfl
      refine Or.inr ⟨(finRotate 3).symm i₀, fun i ↦ ?_⟩
      rw [hstep0 ((finRotate 3).symm i₀ - i), W.rev_rev]
      congr 1; exact (sub_sub_cancel ((finRotate 3).symm i₀) i).symm

private structure SearchInvFor (W : WiredMK) (k : ℕ) (s : SearchState)
    (used : List (Fin 8)) : Prop where
  used_nodup : used.Nodup
  used_len : used.length + k = 8
  rev_ok : RevMatch W s.rev
  rest_lt : ∀ e ∈ s.rest, e < 24
  rest_nodup : s.rest.Nodup
  rest_disjoint : ∀ e ∈ s.rest, ∀ f ∈ used, ∀ i : Fin 3,
    W.cornerEdge (f, i) ≠ edgeSym2 e
  rest_cov : ∀ f : Fin 8, f ∉ used → ∀ i : Fin 3,
    ∃ e ∈ s.rest, W.cornerEdge (f, i) = edgeSym2 e
  faces_match : List.Forall₂
    (fun f t ↦ t.1 < 16 ∧ t.2.1 < 16 ∧ t.2.2 < 16 ∧ TripleRel W.rev (vec3Nat t) (W.faces f))
    used s.faces

private def SearchInv (W : WiredMK) (k : ℕ) (s : SearchState) : Prop :=
  ∃ used : List (Fin 8), SearchInvFor W k s used

private lemma initState_searchInv (W : WiredMK) :
    SearchInv W 8 (initState (W.rev 0).1) := by
  have hall : RevMatch W rev16All16 := fun x ↦ Or.inl (rev16All16_get x)
  obtain ⟨_, _, hrev', _, _⟩ := revMatch_set_pair hall (a := 0) (rev16All16_get 0)
  refine ⟨[], ?_⟩
  refine
    { used_nodup := List.nodup_nil
      used_len := rfl
      rev_ok := hrev'
      rest_lt := fun e he ↦ List.mem_range.mp he
      rest_nodup := List.nodup_range
      rest_disjoint := fun _ _ _ hf _ ↦ absurd hf List.not_mem_nil
      rest_cov := fun f _ i ↦ ?_
      faces_match := List.Forall₂.nil }
  obtain ⟨e, he24, _, hed⟩ := mkInc_mem_of_adj (W.corner_adj f i)
  exact ⟨e, List.mem_range.mpr he24, hed.symm⟩

private lemma fin3_eq_of_ne {i i₀ i₁ i₂ : Fin 3} (h10 : i₁ ≠ i₀) (h20 : i₂ ≠ i₀)
    (h21 : i₂ ≠ i₁) : i = i₀ ∨ i = i₁ ∨ i = i₂ := by
  fin_cases i <;> fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> simp_all

private lemma stepSearch_complete {W : WiredMK} {k : ℕ} {s : SearchState}
    (hs_ex : SearchInv W (k + 1) s) :
    ∃ s' ∈ stepSearch s, SearchInv W k s' := by
  rcases hs_ex with ⟨used, hs⟩
  have hne_used : ∃ f : Fin 8, f ∉ used := by
    by_contra hnone
    push Not at hnone
    have hsub : (Finset.univ : Finset (Fin 8)) ⊆ used.toFinset := fun f _ ↦
      List.mem_toFinset.mpr (hnone f)
    have hcard := (Finset.card_le_card hsub).trans used.toFinset_card_le
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    have := hs.used_len
    omega
  obtain ⟨f_any, hf_any⟩ := hne_used
  obtain ⟨e_any, he_any, _⟩ := hs.rest_cov f_any hf_any 0
  have hs_ne : s.rest ≠ [] := List.ne_nil_of_mem he_any
  obtain ⟨u₀, v₀, e₀, rest₀, hpick, he₀_mem, herase₀, he₀_ends⟩ := pickEdge_spec hs_ne
  have he₀24 : e₀ < 24 := hs.rest_lt e₀ he₀_mem
  have huv_lt : u₀ < 16 ∧ v₀ < 16 := by
    have hm := mkEdgeEnds_lt he₀24
    rcases he₀_ends with h | h
    · have h1 : u₀ = (mkEdgeEnds e₀).1 := congrArg Prod.fst h
      have h2 : v₀ = (mkEdgeEnds e₀).2 := congrArg Prod.snd h
      exact ⟨h1 ▸ hm.1, h2 ▸ hm.2⟩
    · have h1 : v₀ = (mkEdgeEnds e₀).1 := congrArg Prod.fst h
      have h2 : u₀ = (mkEdgeEnds e₀).2 := congrArg Prod.snd h
      exact ⟨h2 ▸ hm.2, h1 ▸ hm.1⟩
  let u₀' : Fin 16 := ⟨u₀, huv_lt.1⟩
  let v₀' : Fin 16 := ⟨v₀, huv_lt.2⟩
  have hedge₀ : s(u₀', v₀') = edgeSym2 e₀ := by
    rcases he₀_ends with h | h
    · have h1 : u₀' = edgeEnd0 e₀ :=
        Fin.ext ((congrArg Prod.fst h).trans (edgeEnd0_val he₀24).symm)
      have h2 : v₀' = edgeEnd1 e₀ :=
        Fin.ext ((congrArg Prod.snd h).trans (edgeEnd1_val he₀24).symm)
      rw [edgeSym2, h1, h2]
    · have h1 : v₀' = edgeEnd0 e₀ :=
        Fin.ext ((congrArg Prod.fst h).trans (edgeEnd0_val he₀24).symm)
      have h2 : u₀' = edgeEnd1 e₀ :=
        Fin.ext ((congrArg Prod.snd h).trans (edgeEnd1_val he₀24).symm)
      rw [edgeSym2, h1, h2, Sym2.eq_swap]
  have hadj₀ : moebiusKantorCyclicGraph.Adj u₀' v₀' := by
    have ha := List.all_eq_true.mp mkEdgeEnds_adj ⟨e₀, he₀24⟩ (List.mem_finRange _)
    have ha' : moebiusKantorCyclicGraph.Adj (edgeEnd0 e₀) (edgeEnd1 e₀) := of_decide_eq_true ha
    change s(u₀', v₀') ∈ moebiusKantorCyclicGraph.edgeSet
    rw [hedge₀]
    exact ha'
  obtain ⟨⟨f₀, i₀⟩, hfi₀⟩ := W.cornerEdgeEquiv.surjective ⟨s(u₀', v₀'), hadj₀⟩
  have hcorner₀ : W.cornerEdge (f₀, i₀) = s(u₀', v₀') := congrArg Subtype.val hfi₀
  have hf₀_notin : f₀ ∉ used := fun hmem ↦
    hs.rest_disjoint e₀ he₀_mem f₀ hmem i₀ (hcorner₀.trans hedge₀)
  obtain ⟨d₁, i₁, i₂, hi10, hi20, hi21, hc1, hadj1, hc2, hadj2, htri⟩ :=
    stepSearch_face_data W hcorner₀
  let d₂ : Fin 16 := W.rev u₀'
  let rd₀ : Fin 16 := W.rev v₀'
  obtain ⟨e₁, he₁24, hinc₁, hedge₁⟩ := mkInc_mem_of_adj hadj1
  obtain ⟨e₂, he₂24, hinc₂, hedge₂⟩ := mkInc_mem_of_adj hadj2
  have hce0 : W.cornerEdge (f₀, i₀) = edgeSym2 e₀ := hcorner₀.trans hedge₀
  have hce1 : W.cornerEdge (f₀, i₁) = edgeSym2 e₁ := hc1.trans hedge₁.symm
  have hce2 : W.cornerEdge (f₀, i₂) = edgeSym2 e₂ := hc2.trans hedge₂.symm
  obtain ⟨e₁', he₁'_mem, hce₁'⟩ := hs.rest_cov f₀ hf₀_notin i₁
  have he₁_eq : e₁ = e₁' :=
    edgeSym2_inj he₁24 (hs.rest_lt e₁' he₁'_mem) (hce1.symm.trans hce₁')
  have he₁_mem : e₁ ∈ s.rest := he₁_eq ▸ he₁'_mem
  have he₁_ne₀ : e₁ ≠ e₀ := fun heq ↦ by
    have hceq : W.cornerEdge (f₀, i₁) = W.cornerEdge (f₀, i₀) :=
      hce1.trans (heq ▸ hce0.symm)
    exact hi10 (congrArg Prod.snd (W.corner_inj hceq))
  obtain ⟨hnodup₀, hmem₀⟩ := eraseNat_spec hs.rest_nodup herase₀
  have he₁_rest₀ : e₁ ∈ rest₀ := (hmem₀ e₁).mpr ⟨he₁_mem, he₁_ne₀⟩
  obtain ⟨rest₁, herase₁⟩ := eraseNat_some_of_mem he₁_rest₀
  obtain ⟨hnodup₁, hmem₁⟩ := eraseNat_spec hnodup₀ herase₁
  obtain ⟨e₂', he₂'_mem, hce₂'⟩ := hs.rest_cov f₀ hf₀_notin i₂
  have he₂_eq : e₂ = e₂' :=
    edgeSym2_inj he₂24 (hs.rest_lt e₂' he₂'_mem) (hce2.symm.trans hce₂')
  have he₂_mem : e₂ ∈ s.rest := he₂_eq ▸ he₂'_mem
  have he₂_ne₀ : e₂ ≠ e₀ := fun heq ↦ by
    have hceq : W.cornerEdge (f₀, i₂) = W.cornerEdge (f₀, i₀) :=
      hce2.trans (heq ▸ hce0.symm)
    exact hi20 (congrArg Prod.snd (W.corner_inj hceq))
  have he₂_ne₁ : e₂ ≠ e₁ := fun heq ↦ by
    have hceq : W.cornerEdge (f₀, i₂) = W.cornerEdge (f₀, i₁) :=
      hce2.trans (heq ▸ hce1.symm)
    exact hi21 (congrArg Prod.snd (W.corner_inj hceq))
  have he₂_rest₁ : e₂ ∈ rest₁ := (hmem₁ e₂).mpr ⟨(hmem₀ e₂).mpr ⟨he₂_mem, he₂_ne₀⟩, he₂_ne₁⟩
  obtain ⟨rest₂, herase₂⟩ := eraseNat_some_of_mem he₂_rest₁
  obtain ⟨hnodup₂, hmem₂⟩ := eraseNat_spec hnodup₁ herase₂
  let stepTail (d₁' d₂' : ℕ) (rev₂' : Rev16) (rest₁' : List ℕ) : List SearchState :=
    let rd₁ := rev₂'.get d₁'
    if rd₁ < 16 then
      (mkInc d₂').flatMap fun (x, e₂'') ↦
        if x == rd₁ then
          match eraseNat e₂'' rest₁' with
          | none => []
          | some rest₂' => [⟨rev₂', rest₂', (v₀'.1, d₁', d₂') :: s.faces⟩]
        else []
    else
      (mkInc d₂').flatMap fun (rd₁', e₂'') ↦
        if rd₁' != d₁' && rev₂'.get rd₁' == 16 then
          match eraseNat e₂'' rest₁' with
          | none => []
          | some rest₂' =>
              [⟨(rev₂'.set d₁' rd₁').set rd₁' d₁', rest₂', (v₀'.1, d₁', d₂') :: s.faces⟩]
        else []
  let stepMid (d₂' rd₀' : ℕ) (rev₂' : Rev16) : List SearchState :=
    (mkInc rd₀').flatMap fun (d₁', e₁'') ↦
      match eraseNat e₁'' rest₀ with
      | none => []
      | some rest₁' => stepTail d₁' d₂' rev₂' rest₁'
  obtain ⟨rev₁, hrev₁, hg₁, hloop₁⟩ :=
    mem_forUnassignedRevS_of_revMatch hs.rev_ok u₀' fun d₂' rev₁' ↦
      forUnassignedRevS rev₁' v₀'.1 (stepMid d₂')
  obtain ⟨rev₂, hrev₂, hg₂, hloop₂⟩ :=
    mem_forUnassignedRevS_of_revMatch hrev₁ v₀' (stepMid d₂.1)
  have hbuild : ∀ (rev_fin : Rev16), RevMatch W rev_fin →
      SearchState.mk rev_fin rest₂ ((v₀'.1, d₁.1, d₂.1) :: s.faces) ∈
        stepTail d₁.1 d₂.1 rev₂ rest₁ →
      ∃ s' ∈ stepSearch s, SearchInv W k s' := by
    intro rev_fin hrev_fin hmem_inner
    let s' : SearchState := ⟨rev_fin, rest₂, (v₀'.1, d₁.1, d₂.1) :: s.faces⟩
    refine ⟨s', ?_, f₀ :: used, ?_⟩
    · unfold stepSearch
      rw [hpick]
      apply hloop₁
      apply hloop₂
      exact List.mem_flatMap.mpr ⟨(d₁.1, e₁), hinc₁, by simpa [stepMid, herase₁] using hmem_inner⟩
    · refine
        { used_nodup := List.nodup_cons.mpr ⟨hf₀_notin, hs.used_nodup⟩
          used_len := by have := hs.used_len; simp; omega
          rev_ok := hrev_fin
          rest_lt := fun e he ↦ by
            have he' := (hmem₀ e).mp ((hmem₁ e).mp ((hmem₂ e).mp he).1).1
            exact hs.rest_lt e he'.1
          rest_nodup := hnodup₂
          rest_disjoint := fun e he f hf i heq ↦ by
            have he2 := (hmem₂ e).mp he
            have he1 := (hmem₁ e).mp he2.1
            have he0 := (hmem₀ e).mp he1.1
            rcases List.mem_cons.mp hf with rfl | hf_used
            · have he24 : e < 24 := hs.rest_lt e he0.1
              rcases fin3_eq_of_ne (i := i) hi10 hi20 hi21 with rfl | rfl | rfl
              · exact he0.2 (edgeSym2_inj he24 he₀24 (heq.symm.trans hce0))
              · exact he1.2 (edgeSym2_inj he24 he₁24 (heq.symm.trans hce1))
              · exact he2.2 (edgeSym2_inj he24 he₂24 (heq.symm.trans hce2))
            · exact hs.rest_disjoint e he0.1 f hf_used i heq
          rest_cov := fun f hf i ↦ by
            have hne_f0 : f ≠ f₀ := fun h ↦ hf (h ▸ List.mem_cons_self)
            have hf_not : f ∉ used := fun h ↦ hf (List.mem_cons_of_mem _ h)
            obtain ⟨e, he_s, he_ce⟩ := hs.rest_cov f hf_not i
            have he24 : e < 24 := hs.rest_lt e he_s
            have hne0 : e ≠ e₀ := fun heq ↦ hne_f0 (congrArg Prod.fst (W.corner_inj
              (he_ce.trans (heq ▸ hce0.symm))))
            have hne1 : e ≠ e₁ := fun heq ↦ hne_f0 (congrArg Prod.fst (W.corner_inj
              (he_ce.trans (heq ▸ hce1.symm))))
            have hne2 : e ≠ e₂ := fun heq ↦ hne_f0 (congrArg Prod.fst (W.corner_inj
              (he_ce.trans (heq ▸ hce2.symm))))
            exact ⟨e, (hmem₂ e).mpr ⟨(hmem₁ e).mpr ⟨(hmem₀ e).mpr ⟨he_s, hne0⟩, hne1⟩, hne2⟩,
              he_ce⟩
          faces_match := by
            refine List.Forall₂.cons ⟨v₀'.2, d₁.2, d₂.2, ?_⟩ hs.faces_match
            have hvec : vec3Nat (v₀'.1, d₁.1, d₂.1) = vec3 v₀' d₁ d₂ := by
              funext j
              fin_cases j <;> simp [vec3Nat, vec3, Nat.mod_eq_of_lt v₀'.2,
                Nat.mod_eq_of_lt d₁.2, Nat.mod_eq_of_lt d₂.2]
            rw [hvec]
            exact htri }
  rcases hrev₂ d₁ with hd16 | ⟨hdval, _⟩
  · obtain ⟨hne_d1, hrd16, hrev₃, _, _⟩ := revMatch_set_pair hrev₂ hd16
    refine hbuild ((rev₂.set d₁.1 (W.rev d₁).1).set (W.rev d₁).1 d₁.1) hrev₃ ?_
    dsimp only [stepTail]
    split_ifs with hlt
    · rw [hd16] at hlt; omega
    · refine List.mem_flatMap.mpr ⟨((W.rev d₁).1, e₂), hinc₂, ?_⟩
      simp [Fin.val_ne_of_ne hne_d1, hrd16, herase₂]
  · refine hbuild rev₂ hrev₂ ?_
    dsimp only [stepTail]
    split_ifs with hlt
    · refine List.mem_flatMap.mpr ⟨((W.rev d₁).1, e₂), hinc₂, ?_⟩
      simp [hdval, herase₂]
    · rw [hdval] at hlt; exact absurd (W.rev d₁).2 hlt

private lemma searchN_complete {W : WiredMK} :
    ∀ (k : ℕ) (ss : List SearchState),
      (∃ s ∈ ss, SearchInv W k s) → ∃ s' ∈ searchN k ss, SearchInv W 0 s'
  | 0, _, ⟨s, hs, hinv⟩ => ⟨s, hs, hinv⟩
  | k + 1, ss, ⟨s, hs, hinv⟩ => by
      obtain ⟨s₁, hs₁, hinv₁⟩ := stepSearch_complete hinv
      exact searchN_complete k (ss.flatMap stepSearch)
        ⟨s₁, List.mem_flatMap.mpr ⟨s, hs, hs₁⟩, hinv₁⟩

private lemma searchN_append (k : ℕ) (l₁ l₂ : List SearchState) :
    searchN k (l₁ ++ l₂) = searchN k l₁ ++ searchN k l₂ := by
  induction k generalizing l₁ l₂ with
  | zero => rfl
  | succ k ih => simp only [searchN, List.flatMap_append, ih]

private lemma checkStatesCerts_sound :
    ∀ {ss : List SearchState} {cs : List (ℕ × ℕ)},
      checkStatesCerts ss cs = true →
      ∀ s ∈ ss, ∃ (i : Fin 27) (k : Fin 96), stateIsoBool s i.1 k.1 = true
  | [], _, _, s, hs => absurd hs List.not_mem_nil
  | _ :: _, [], h, _, _ => by simp [checkStatesCerts] at h
  | a :: ss, (i, k) :: cs, h, s, hs => by
      simp only [checkStatesCerts, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact ⟨⟨i, h.1.1.1⟩, ⟨k, h.1.1.2⟩, h.1.2⟩
      · exact checkStatesCerts_sound h.2 s hs'

private lemma mem_fin16Nats (x : Fin 16) : x.1 ∈ fin16Nats := by
  fin_cases x <;> decide

private lemma rawFaceMatchBool_sound {i : Fin 27} {k : Fin 96} {t₁ : ℕ × ℕ × ℕ}
    (ht₁ : t₁.1 < 16 ∧ t₁.2.1 < 16 ∧ t₁.2.2 < 16) (f₂ : Fin 8)
    (hm : rawFaceMatchBool (mkAutTable.getD k.1 []) (mk27Raw i).rev t₁
      ((mk27Raw i).faces.getD f₂.1 (0, 0, 0)) = true) :
    TripleRel (mk27Wired i).rev (mkAutOfIdx k ∘ vec3Nat t₁) ((mk27Wired i).faces f₂) := by
  let φ := mkAutOfIdx k
  let W₂ := mk27Wired i
  have hf2_eq := List.all_eq_true.mp
    (List.all_eq_true.mp mk27Raw_faces_eq i (List.mem_finRange i)) f₂ (List.mem_finRange f₂)
  simp only [Bool.and_eq_true, beq_iff_eq] at hf2_eq
  rcases hf2_eq with ⟨⟨hb0, hb1⟩, hb2⟩
  have hc0 : (mkAutTable.getD k.1 []).getD t₁.1 16 = (φ (vec3Nat t₁ 0)).1 := by
    simpa [vec3Nat, vec3, Nat.mod_eq_of_lt ht₁.1] using
      mkAutTable_getD k ⟨t₁.1, ht₁.1⟩
  have hc1 : (mkAutTable.getD k.1 []).getD t₁.2.1 16 = (φ (vec3Nat t₁ 1)).1 := by
    simpa [vec3Nat, vec3, Nat.mod_eq_of_lt ht₁.2.1] using
      mkAutTable_getD k ⟨t₁.2.1, ht₁.2.1⟩
  have hc2 : (mkAutTable.getD k.1 []).getD t₁.2.2 16 = (φ (vec3Nat t₁ 2)).1 := by
    simpa [vec3Nat, vec3, Nat.mod_eq_of_lt ht₁.2.2] using
      mkAutTable_getD k ⟨t₁.2.2, ht₁.2.2⟩
  have hd0 : (mk27Raw i).rev.getD ((mkAutTable.getD k.1 []).getD t₁.1 16) 16 =
      (W₂.rev (φ (vec3Nat t₁ 0))).1 := by
    rw [hc0]; exact mk27Raw_rev_getD i _
  have hd1 : (mk27Raw i).rev.getD ((mkAutTable.getD k.1 []).getD t₁.2.1 16) 16 =
      (W₂.rev (φ (vec3Nat t₁ 1))).1 := by
    rw [hc1]; exact mk27Raw_rev_getD i _
  have hd2 : (mk27Raw i).rev.getD ((mkAutTable.getD k.1 []).getD t₁.2.2 16) 16 =
      (W₂.rev (φ (vec3Nat t₁ 2))).1 := by
    rw [hc2]; exact mk27Raw_rev_getD i _
  simp only [rawFaceMatchBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc] at hm
  rcases hm with (((((⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩) | ⟨h0, h1, h2⟩) | ⟨h0, h1, h2⟩) |
      ⟨h0, h1, h2⟩) | ⟨h0, h1, h2⟩)
  · refine Or.inl ⟨0, fun j ↦ Fin.ext ?_⟩
    rcases j with ⟨_ | _ | _ | _, hj⟩
    · exact hb0.symm.trans (h0.trans hc0)
    · exact hb1.symm.trans (h1.trans hc1)
    · exact hb2.symm.trans (h2.trans hc2)
    · omega
  · refine Or.inl ⟨2, fun j ↦ Fin.ext ?_⟩
    rcases j with ⟨_ | _ | _ | _, hj⟩
    · exact hb0.symm.trans (h2.trans hc2)
    · exact hb1.symm.trans (h0.trans hc0)
    · exact hb2.symm.trans (h1.trans hc1)
    · omega
  · refine Or.inl ⟨1, fun j ↦ Fin.ext ?_⟩
    rcases j with ⟨_ | _ | _ | _, hj⟩
    · exact hb0.symm.trans (h1.trans hc1)
    · exact hb1.symm.trans (h2.trans hc2)
    · exact hb2.symm.trans (h0.trans hc0)
    · omega
  · refine Or.inr ⟨0, fun j ↦ Fin.ext ?_⟩
    rcases j with ⟨_ | _ | _ | _, hj⟩
    · exact hb0.symm.trans (h0.trans hd0)
    · exact hb1.symm.trans (h2.trans hd2)
    · exact hb2.symm.trans (h1.trans hd1)
    · omega
  · refine Or.inr ⟨1, fun j ↦ Fin.ext ?_⟩
    rcases j with ⟨_ | _ | _ | _, hj⟩
    · exact hb0.symm.trans (h1.trans hd1)
    · exact hb1.symm.trans (h0.trans hd0)
    · exact hb2.symm.trans (h2.trans hd2)
    · omega
  · refine Or.inr ⟨2, fun j ↦ Fin.ext ?_⟩
    rcases j with ⟨_ | _ | _ | _, hj⟩
    · exact hb0.symm.trans (h2.trans hd2)
    · exact hb1.symm.trans (h1.trans hd1)
    · exact hb2.symm.trans (h0.trans hd0)
    · omega

private lemma wiredFaceMatchBool_of_tripleRel {W₁ W₂ : WiredMK} {k : Fin 96} {f₁ f₂ : Fin 8}
    (ht : TripleRel W₂.rev (mkAutOfIdx k ∘ W₁.faces f₁) (W₂.faces f₂)) :
    wiredFaceMatchBool W₁ W₂ k f₁ f₂ = true := by
  change (((List.finRange 3).any fun s ↦ (List.finRange 3).all fun i ↦
      decide (W₂.faces f₂ (s + i) = mkAutOfIdx k (W₁.faces f₁ i))) ||
    ((List.finRange 3).any fun s ↦ (List.finRange 3).all fun i ↦
      decide (W₂.faces f₂ (s - i) = W₂.rev (mkAutOfIdx k (W₁.faces f₁ i))))) = true
  simp only [Bool.or_eq_true, List.any_eq_true, List.all_eq_true, List.mem_finRange, true_and,
    true_implies, decide_eq_true_eq]
  rcases ht with ⟨s, hs⟩ | ⟨s, hs⟩
  · refine Or.inl ⟨-s, fun j ↦ ?_⟩
    rw [hs (-s + j)]
    congr 2
    fin_cases s <;> fin_cases j <;> rfl
  · refine Or.inr ⟨s, fun j ↦ ?_⟩
    rw [hs (s - j)]
    congr 2
    fin_cases s <;> fin_cases j <;> rfl

private lemma forall₂_mem_left {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => exact absurd ha List.not_mem_nil
  | cons hr _ ih =>
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact ⟨_, List.mem_cons_self, hr⟩
      · obtain ⟨b, hb, hrb⟩ := ih ha'
        exact ⟨b, List.mem_cons_of_mem _ hb, hrb⟩

private lemma stateIsoBool_sound {W₁ : WiredMK} {s : SearchState} (hs_ex : SearchInv W₁ 0 s)
    {i : Fin 27} {k : Fin 96} (hiso : stateIsoBool s i.1 k.1 = true) :
    Nonempty (PolygonalComplexIso W₁.toPolygonalComplex (mk27Complex i)) := by
  rcases hs_ex with ⟨used, hs⟩
  let W₂ := mk27Wired i
  let φ := mkAutOfIdx k
  have hr2 : mk27RawList.getD i.1 ⟨[], []⟩ = mk27Raw i := rfl
  simp only [stateIsoBool, Bool.and_eq_true, List.all_eq_true, hr2] at hiso
  rcases hiso with ⟨hrev_chk, hfaces_chk⟩
  have hrev : ∀ x : Fin 16, φ (W₁.rev x) = W₂.rev (φ x) := by
    intro x
    have hx := beq_iff_eq.mp (hrev_chk x.1 (mem_fin16Nats x))
    rw [mkAutTable_getD k x, mk27Raw_rev_getD i (φ x)] at hx
    rcases hs.rev_ok x with h16 | ⟨hval, _⟩
    · rw [h16, mkAutTable_getD_16 k] at hx
      exfalso
      have hlt : (W₂.rev (φ x)).1 < 16 := (W₂.rev (φ x)).2
      omega
    · rw [hval, mkAutTable_getD k (W₁.rev x)] at hx
      exact Fin.ext hx
  apply nonempty_polygonalComplexIso_of_wiredMKIsoBool (k := k)
  change ((List.finRange 16).all (fun x ↦ decide (φ (W₁.rev x) = W₂.rev (φ x))) &&
    (List.finRange 8).all fun f₁ ↦ (List.finRange 8).any fun f₂ ↦
      wiredFaceMatchBool W₁ W₂ k f₁ f₂) = true
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq]
  refine ⟨hrev, fun f₁ ↦ ?_⟩
  have hf1_mem : f₁ ∈ used := by
    by_contra hnot
    have hsub : used.toFinset ⊆ Finset.univ.erase f₁ := fun g hg ↦
      Finset.mem_erase.mpr ⟨fun hEq ↦ hnot (hEq ▸ List.mem_toFinset.mp hg), Finset.mem_univ _⟩
    have hcard := Nat.lt_of_le_of_lt (Finset.card_le_card hsub)
      (Finset.card_erase_lt_of_mem (Finset.mem_univ f₁))
    have heq_card : used.toFinset.card = used.length :=
      List.toFinset_card_of_nodup hs.used_nodup
    have hlen : used.length = 8 := by have := hs.used_len; omega
    rw [heq_card, hlen, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨t₁, ht₁_mem, ht₁_lt0, ht₁_lt1, ht₁_lt2, htri₁⟩ :=
    forall₂_mem_left hs.faces_match hf1_mem
  have hface_any := List.any_eq_true.mp (hfaces_chk t₁ ht₁_mem)
  obtain ⟨t₂, ht₂_mem, hmatch₂⟩ := hface_any
  have hlen2 : (mk27Raw i).faces.length = 8 :=
    beq_iff_eq.mp (List.all_eq_true.mp mk27Raw_faces_len i (List.mem_finRange i))
  obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp ht₂_mem
  let f₂ : Fin 8 := ⟨idx, hlen2 ▸ hidx_lt⟩
  have ht2_getD : (mk27Raw i).faces[idx] = (mk27Raw i).faces.getD f₂.1 (0, 0, 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt]; rfl
  rw [ht2_getD] at hmatch₂
  have htri₂ := rawFaceMatchBool_sound ⟨ht₁_lt0, ht₁_lt1, ht₁_lt2⟩ f₂ hmatch₂
  have htri₁' := tripleRel_map φ hrev htri₁
  have htri₁₂ := tripleRel_trans W₂.rev_rev (tripleRel_symm W₂.rev_rev htri₁') htri₂
  exact List.any_eq_true.mpr ⟨f₂, List.mem_finRange f₂, wiredFaceMatchBool_of_tripleRel htri₁₂⟩

end CompletenessProof

/-! ### 3. Precomputed Search-Leaf Certificates and Completeness Theorem -/

section ChunkCertificates

private def certs_1_0 : List (ℕ × ℕ) := [(11, 1), (10, 1), (5, 1), (7, 78), (12, 6), (10, 6),
  (11, 6), (4, 6), (16, 50), (9, 6), (12, 1), (5, 6), (7, 73), (1, 20), (6, 26), (0, 1),
  (14, 73), (6, 20), (18, 11), (1, 1), (6, 1), (5, 26), (9, 1), (1, 6), (6, 6), (5, 20), (4, 1),
  (16, 44)]
private theorem chk_1_0 :
    checkStatesCerts (searchN 7 ((stepSearch (initState 1)).take 1)) certs_1_0 = true := by
  decide
private def certs_1_1 : List (ℕ × ℕ) := [(20, 73), (10, 60), (10, 54), (19, 64), (15, 38),
  (10, 88), (11, 88), (5, 57), (1, 53), (6, 95), (13, 81), (22, 54), (21, 67), (21, 61),
  (10, 22), (11, 22), (15, 33), (13, 86), (22, 48), (1, 65), (6, 65), (5, 62), (20, 65),
  (10, 48), (19, 75), (10, 66)]
private theorem chk_1_1 :
    checkStatesCerts (searchN 7 (((stepSearch (initState 1)).drop 1).take 1)) certs_1_1 = true
    := by decide
private def certs_1_2 : List (ℕ × ℕ) := [(1, 64), (6, 64), (5, 63), (22, 49), (10, 49), (19, 74),
  (10, 67), (20, 64), (15, 32), (11, 23), (10, 23), (21, 66), (21, 60), (22, 55), (13, 87),
  (11, 89), (10, 89), (15, 39), (10, 61), (10, 55), (19, 65), (20, 72), (13, 80), (5, 56),
  (1, 52), (6, 94)]
private theorem chk_1_2 :
    checkStatesCerts (searchN 7 (((stepSearch (initState 1)).drop 2).take 1)) certs_1_2 = true
    := by decide
private def certs_1_3 : List (ℕ × ℕ) := [(5, 21), (1, 7), (6, 7), (16, 45), (4, 0), (5, 27),
  (1, 0), (6, 0), (1, 21), (6, 21), (0, 0), (14, 72), (6, 27), (18, 10), (12, 0), (5, 7),
  (7, 72), (9, 0), (5, 0), (7, 79), (12, 7), (10, 0), (11, 0), (9, 7), (4, 7), (16, 51), (10, 7),
  (11, 7)]
private theorem chk_1_3 :
    checkStatesCerts (searchN 7 ((stepSearch (initState 1)).drop 3)) certs_1_3 = true := by
  decide
private def certs_2_0 : List (ℕ × ℕ) := [(16, 3), (23, 1), (11, 60), (11, 54), (2, 71), (21, 36),
  (0, 74), (0, 72), (21, 38), (11, 56), (2, 69), (11, 62), (16, 5), (23, 4), (0, 13), (9, 62),
  (25, 6), (20, 25), (7, 18), (6, 42), (18, 44), (3, 66), (7, 29), (6, 53), (18, 38), (21, 76),
  (13, 59), (13, 44), (13, 42), (13, 57)]
private theorem chk_2_0 :
    checkStatesCerts (searchN 7 ((stepSearch (initState 2)).take 30)) certs_2_0 = true := by
  decide
private def certs_2_1 : List (ℕ × ℕ) := [(21, 73), (21, 31), (20, 12), (21, 81), (21, 34),
  (20, 14), (21, 83), (20, 28), (0, 16), (25, 8), (9, 60), (7, 20), (18, 42), (6, 44), (3, 68),
  (18, 36), (6, 51), (7, 27)]
private theorem chk_2_1 :
    checkStatesCerts (searchN 7 ((stepSearch (initState 2)).drop 30)) certs_2_1 = true := by
  decide
private def certs_3_0 : List (ℕ × ℕ) := [(4, 8), (9, 8), (5, 24), (6, 8), (5, 8), (6, 24),
  (1, 8), (1, 18), (1, 4), (10, 8), (11, 8), (12, 8), (7, 80), (5, 4), (14, 76), (12, 4), (6, 4),
  (7, 76), (16, 48), (5, 18), (18, 9), (6, 18), (16, 42), (4, 4), (10, 4), (11, 4), (9, 4),
  (0, 4), (3, 13), (22, 1), (3, 16), (22, 4), (15, 9), (12, 44), (12, 40), (12, 74), (5, 37),
  (7, 93), (15, 47), (5, 79), (7, 41), (25, 1), (9, 56), (0, 18), (20, 16), (19, 13), (2, 21),
  (7, 7), (5, 17), (15, 19)]
private theorem chk_3_0 :
    checkStatesCerts (searchN 7 ((stepSearch (initState 3)).take 15)) certs_3_0 = true := by
  decide
private def certs_3_1 : List (ℕ × ℕ) := [(24, 1), (17, 4), (13, 4), (17, 0), (7, 0), (5, 46),
  (15, 12), (17, 7), (13, 35), (11, 46), (10, 46), (12, 24), (11, 17), (10, 17), (15, 2),
  (2, 18), (19, 14), (2, 13), (19, 8), (20, 20), (23, 10), (16, 28), (13, 38), (18, 19), (6, 38),
  (7, 14)]
private theorem chk_3_1 :
    checkStatesCerts (searchN 7 (((stepSearch (initState 3)).drop 15).take 15)) certs_3_1 = true
    := by decide
private def certs_3_2 : List (ℕ × ℕ) := [(17, 18), (13, 75), (14, 14), (3, 36), (22, 24),
  (12, 38), (7, 35), (5, 51), (2, 65), (19, 38), (12, 46), (11, 24), (10, 24), (10, 79), (19, 0),
  (11, 79), (2, 4), (15, 26), (5, 38), (7, 90), (15, 6), (10, 37), (11, 37), (13, 93), (13, 46),
  (9, 38), (9, 86), (13, 7)]
private theorem chk_3_2 :
    checkStatesCerts (searchN 7 (((stepSearch (initState 3)).drop 30).take 15)) certs_3_2 = true
    := by decide
private def certs_3_3 : List (ℕ × ℕ) := [(13, 8), (16, 22), (4, 38), (23, 16), (16, 14), (8, 0),
  (25, 23), (15, 10), (11, 38), (10, 38), (17, 22), (13, 18), (22, 18), (3, 30), (14, 0),
  (7, 61), (5, 69), (2, 63), (19, 36), (2, 3), (19, 4), (13, 24)]
private theorem chk_3_3 :
    checkStatesCerts (searchN 7 (((stepSearch (initState 3)).drop 45).take 15)) certs_3_3 = true
    := by decide
private def certs_3_4 : List (ℕ × ℕ) := [(7, 22), (6, 46), (18, 47), (13, 41), (12, 3), (5, 11),
  (7, 75), (11, 11), (10, 11), (15, 34), (10, 18), (11, 18), (10, 69), (19, 76), (10, 51),
  (16, 0), (23, 2), (13, 61)]
private theorem chk_3_4 :
    checkStatesCerts (searchN 7 (((stepSearch (initState 3)).drop 60).take 15)) certs_3_4 = true
    := by decide
private def certs_3_5 : List (ℕ × ℕ) := [(11, 69), (2, 8), (11, 51), (19, 24), (2, 55), (19, 16),
  (2, 23), (19, 27), (2, 59), (22, 33), (3, 45), (22, 8), (3, 20), (19, 30), (2, 49), (20, 50),
  (0, 24), (25, 15), (9, 52)]
private theorem chk_3_5 :
    checkStatesCerts (searchN 7 ((stepSearch (initState 3)).drop 75)) certs_3_5 = true := by
  decide
private def certs_7_0 : List (ℕ × ℕ) := [(10, 64), (1, 49), (20, 61), (10, 87), (15, 41),
  (10, 58), (20, 74), (10, 21), (15, 30), (10, 52), (22, 58), (11, 21), (6, 91), (19, 63),
  (19, 72), (10, 70), (13, 89), (21, 62), (11, 87), (5, 65), (1, 61), (6, 61), (13, 78), (5, 54),
  (22, 52), (21, 68), (21, 26), (21, 49), (3, 7), (7, 55), (6, 79), (18, 30), (25, 12), (11, 70),
  (11, 52), (2, 7), (17, 21), (8, 4), (12, 72), (12, 37), (12, 42), (15, 45), (7, 50), (5, 91),
  (14, 41), (5, 84), (7, 44), (14, 48)]
private theorem chk_7_0 :
    checkStatesCerts (searchN 7 ((stepSearch (initState 7)).take 18)) certs_7_0 = true := by
  decide
private def certs_7_1 : List (ℕ × ℕ) := [(0, 49), (6, 74), (1, 68), (18, 28), (6, 68), (14, 25),
  (0, 68), (21, 43), (21, 32), (0, 65), (3, 18), (22, 6), (3, 47), (22, 35), (5, 42), (7, 3),
  (15, 15), (12, 50), (12, 49), (12, 53), (15, 16), (5, 72), (7, 70), (14, 3), (14, 44), (3, 33),
  (22, 21), (22, 78), (3, 5), (14, 36), (5, 80), (7, 37), (7, 64), (5, 71), (14, 27)]
private theorem chk_7_1 :
    checkStatesCerts (searchN 7 (((stepSearch (initState 7)).drop 18).take 18)) certs_7_1 = true
    := by decide
private def certs_7_2 : List (ℕ × ℕ) := [(13, 11), (26, 4), (21, 19), (21, 13), (14, 47),
  (7, 38), (5, 83), (14, 38), (22, 80), (3, 3), (14, 29), (5, 53), (7, 33), (14, 17), (26, 2),
  (0, 62), (21, 8)]
private theorem chk_7_2 :
    checkStatesCerts (searchN 7 (((stepSearch (initState 7)).drop 36).take 18)) certs_7_2 = true
    := by decide
private def certs_7_3 : List (ℕ × ℕ) := [(3, 70), (7, 25), (6, 49), (18, 41), (23, 9), (16, 27),
  (21, 2), (16, 46), (4, 3), (10, 3), (11, 3), (5, 61), (6, 62), (1, 62), (2, 67), (11, 64),
  (11, 58), (21, 85), (7, 56), (18, 34), (6, 80)]
private theorem chk_7_3 :
    checkStatesCerts (searchN 7 (((stepSearch (initState 7)).drop 54).take 17)) certs_7_3 = true
    := by decide
private def certs_7_4 : List (ℕ × ℕ) := [(13, 12), (17, 54), (19, 34), (2, 50), (19, 28),
  (2, 56), (10, 33), (11, 33), (15, 22), (5, 74), (7, 67), (14, 6), (22, 11), (3, 23), (23, 27),
  (16, 57), (16, 9), (4, 16), (25, 11), (8, 6), (21, 79)]
private theorem chk_7_4 :
    checkStatesCerts (searchN 7 ((stepSearch (initState 7)).drop 71)) certs_7_4 = true := by
  decide
private def certs_8_0 : List (ℕ × ℕ) := [(9, 2), (13, 84), (13, 48), (9, 51), (13, 65)]
private theorem chk_8_0 :
    checkStatesCerts (searchN 7 ((stepSearch (initState 8)).take 21)) certs_8_0 = true := by
  decide
private def certs_8_1 : List (ℕ × ℕ) := [(13, 76), (13, 28), (13, 37), (13, 63), (13, 50),
  (9, 17), (9, 65), (13, 3), (13, 0), (13, 17), (13, 14), (9, 37), (9, 85)]
private theorem chk_8_1 :
    checkStatesCerts (searchN 7 (((stepSearch (initState 8)).drop 21).take 21)) certs_8_1 = true
    := by decide
private def certs_8_2 : List (ℕ × ℕ) := [(9, 36), (9, 84), (13, 77), (13, 64), (9, 50), (13, 49),
  (9, 3)]
private theorem chk_8_2 :
    checkStatesCerts (searchN 7 (((stepSearch (initState 8)).drop 42).take 21)) certs_8_2 = true
    := by decide
private def certs_8_3 : List (ℕ × ℕ) := [(13, 85), (13, 15), (13, 16), (13, 1), (13, 2), (9, 64),
  (9, 16), (13, 62), (13, 36), (13, 29), (13, 51)]
private theorem chk_8_3 :
    checkStatesCerts (searchN 7 ((stepSearch (initState 8)).drop 63)) certs_8_3 = true := by
  decide

private lemma forall_searchN_take_drop {k n : ℕ} {l : List SearchState}
    (h₁ : ∀ s ∈ searchN k (l.take n),
      ∃ (i : Fin 27) (idx : Fin 96), stateIsoBool s i.1 idx.1 = true)
    (h₂ : ∀ s ∈ searchN k (l.drop n),
      ∃ (i : Fin 27) (idx : Fin 96), stateIsoBool s i.1 idx.1 = true) :
    ∀ s ∈ searchN k l,
      ∃ (i : Fin 27) (idx : Fin 96), stateIsoBool s i.1 idx.1 = true := by
  intro s hs
  rw [← List.take_append_drop n l, searchN_append, List.mem_append] at hs
  exact hs.elim (h₁ s) (h₂ s)

private lemma forall_searchN_drop_take_drop {k a n : ℕ} {l : List SearchState}
    (h₁ : ∀ s ∈ searchN k ((l.drop a).take n),
      ∃ (i : Fin 27) (idx : Fin 96), stateIsoBool s i.1 idx.1 = true)
    (h₂ : ∀ s ∈ searchN k (l.drop (a + n)),
      ∃ (i : Fin 27) (idx : Fin 96), stateIsoBool s i.1 idx.1 = true) :
    ∀ s ∈ searchN k (l.drop a),
      ∃ (i : Fin 27) (idx : Fin 96), stateIsoBool s i.1 idx.1 = true := by
  refine forall_searchN_take_drop (n := n) h₁ ?_
  rw [List.drop_drop]
  exact h₂

private lemma all_search_1 :
    ∀ s ∈ searchN 7 (stepSearch (initState 1)),
      ∃ (i : Fin 27) (idx : Fin 96), stateIsoBool s i.1 idx.1 = true :=
  forall_searchN_take_drop (checkStatesCerts_sound chk_1_0) <|
    forall_searchN_drop_take_drop (a := 1) (n := 1) (checkStatesCerts_sound chk_1_1) <|
      forall_searchN_drop_take_drop (a := 2) (n := 1) (checkStatesCerts_sound chk_1_2)
        (checkStatesCerts_sound chk_1_3)

private lemma all_search_2 :
    ∀ s ∈ searchN 7 (stepSearch (initState 2)),
      ∃ (i : Fin 27) (idx : Fin 96), stateIsoBool s i.1 idx.1 = true :=
  forall_searchN_take_drop (checkStatesCerts_sound chk_2_0) (checkStatesCerts_sound chk_2_1)

private lemma all_search_3 :
    ∀ s ∈ searchN 7 (stepSearch (initState 3)),
      ∃ (i : Fin 27) (idx : Fin 96), stateIsoBool s i.1 idx.1 = true :=
  forall_searchN_take_drop (checkStatesCerts_sound chk_3_0) <|
    forall_searchN_drop_take_drop (a := 15) (n := 15) (checkStatesCerts_sound chk_3_1) <|
      forall_searchN_drop_take_drop (a := 30) (n := 15) (checkStatesCerts_sound chk_3_2) <|
        forall_searchN_drop_take_drop (a := 45) (n := 15) (checkStatesCerts_sound chk_3_3) <|
          forall_searchN_drop_take_drop (a := 60) (n := 15) (checkStatesCerts_sound chk_3_4)
            (checkStatesCerts_sound chk_3_5)

private lemma all_search_7 :
    ∀ s ∈ searchN 7 (stepSearch (initState 7)),
      ∃ (i : Fin 27) (idx : Fin 96), stateIsoBool s i.1 idx.1 = true :=
  forall_searchN_take_drop (checkStatesCerts_sound chk_7_0) <|
    forall_searchN_drop_take_drop (a := 18) (n := 18) (checkStatesCerts_sound chk_7_1) <|
      forall_searchN_drop_take_drop (a := 36) (n := 18) (checkStatesCerts_sound chk_7_2) <|
        forall_searchN_drop_take_drop (a := 54) (n := 17) (checkStatesCerts_sound chk_7_3)
          (checkStatesCerts_sound chk_7_4)

private lemma all_search_8 :
    ∀ s ∈ searchN 7 (stepSearch (initState 8)),
      ∃ (i : Fin 27) (idx : Fin 96), stateIsoBool s i.1 idx.1 = true :=
  forall_searchN_take_drop (checkStatesCerts_sound chk_8_0) <|
    forall_searchN_drop_take_drop (a := 21) (n := 21) (checkStatesCerts_sound chk_8_1) <|
      forall_searchN_drop_take_drop (a := 42) (n := 21) (checkStatesCerts_sound chk_8_2)
        (checkStatesCerts_sound chk_8_3)

end ChunkCertificates

/-- Every single-vertex Möbius–Kantor wired complex `W : WiredMK` is combinatorially isomorphic
to one of the $27$ canonical complexes `mk27Complex i` (`i : Fin 27`). -/
theorem exists_iso_mk27Complex_of_wiredMK (W : WiredMK) :
    ∃ i : Fin 27, Nonempty (PolygonalComplexIso W.toPolygonalComplex (mk27Complex i)) := by
  obtain ⟨k₀, hk₀_zero, hk₀_tgt⟩ := mkPairOrbit_ordered_rep (W.rev_ne 0).symm
  let φ := mkAutOfIdx k₀
  let W₁ := W.smul φ
  have hrev0 : W₁.rev 0 = mkPairOrbitTarget (mkPairOrbitId 0 (W.rev 0)) := by
    have hsymm : φ.symm 0 = 0 := φ.symm_apply_eq.mpr hk₀_zero.symm
    change φ (W.rev (φ.symm 0)) = _
    rw [hsymm]
    exact hk₀_tgt
  have hinv0 : SearchInv W₁ 8 (initState (W₁.rev 0).1) := initState_searchInv W₁
  obtain ⟨s, hs_mem, hs_inv⟩ :=
    searchN_complete 8 [initState (W₁.rev 0).1] ⟨_, List.mem_singleton_self _, hinv0⟩
  have hiso_s : ∃ (i : Fin 27) (k : Fin 96), stateIsoBool s i.1 k.1 = true := by
    have htgt : (W₁.rev 0).1 = (mkPairOrbitTarget (mkPairOrbitId 0 (W.rev 0))).1 :=
      congrArg Fin.val hrev0
    rw [htgt] at hs_mem
    have hs_mem' :
        s ∈ searchN 7
          (stepSearch (initState (mkPairOrbitTarget (mkPairOrbitId 0 (W.rev 0))).1)) := by
      simpa [searchN] using hs_mem
    obtain ⟨oid, hoid⟩ : ∃ oid, oid = mkPairOrbitId 0 (W.rev 0) := ⟨_, rfl⟩
    rw [← hoid] at hs_mem'
    fin_cases oid
    · exact all_search_1 s hs_mem'
    · exact all_search_2 s hs_mem'
    · exact all_search_3 s hs_mem'
    · exact all_search_7 s hs_mem'
    · exact all_search_8 s hs_mem'
  obtain ⟨i, k, hiso_chk⟩ := hiso_s
  obtain ⟨iso₁⟩ := stateIsoBool_sound hs_inv hiso_chk
  exact ⟨i, ⟨(W.smulIso φ).trans iso₁⟩⟩

end Papers.arxiv_2502_16308

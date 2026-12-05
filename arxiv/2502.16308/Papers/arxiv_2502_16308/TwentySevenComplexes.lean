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

public import Papers.arxiv_2502_16308.WiredComplex

import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases

/-!
# The $27$ Single-Vertex Möbius–Kantor Complexes

Formalizes all $27$ single-vertex Möbius–Kantor complexes $V_1, \ldots, V_{27}$ from §1 of
`arXiv:2502.16308v1` in Lean with standard axioms:
- Compact raw validation (`RawWiredMK`, `toWiredMK`, `mk27Raw_all_valid`) and verbatim §1
  matrix verification (`mk27PaperPairs_eq_section1`).
- Möbius–Kantor properties, edge/face counts, Euler characteristic $1$, and CW realization
  (`mk27GeometricRealization`).
- Classification of the $13$ positively oriented complexes (`admitsPositiveOrientation_mk27_iff`).
- Exact `Aut(moebiusKantorCyclicGraph)`-conjugacy criterion (`wiredMKIsoBool`), invariant
  `mkWiredInvariant`, and complete pairwise non-isomorphism (`pairwise_non_iso_mk27`).

## Source correspondence

Corresponds to §1 and §0 of `arXiv:2502.16308v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_16308

/-! ### 1. Compact Valid Constructor and the 27 Complexes of §1 -/

section RawData

/-- Raw compact specification of a single-vertex Möbius–Kantor wired complex. -/
structure RawWiredMK where
  /-- Raw `16`-element reversal table (`rev[x]`). -/
  rev : List ℕ
  /-- Raw `8`-element list of outgoing-side triples `(a, b, c)`. -/
  faces : List (ℕ × ℕ × ℕ)
  deriving DecidableEq

/-- Reversal map `Fin 16 → Fin 16` extracted from `RawWiredMK`. -/
@[expose] def RawWiredMK.revFun (r : RawWiredMK) (x : Fin 16) : Fin 16 :=
  ⟨r.rev.getD x.1 0 % 16, Nat.mod_lt _ (by decide)⟩

/-- Face-side map `Fin 8 → Fin 3 → Fin 16` extracted from `RawWiredMK`. -/
@[expose] def RawWiredMK.facesFun (r : RawWiredMK) (f : Fin 8) (i : Fin 3) : Fin 16 :=
  let t := r.faces.getD f.1 (0, 0, 0)
  ⟨(match i.1 with | 0 => t.1 | 1 => t.2.1 | _ => t.2.2) % 16, Nat.mod_lt _ (by decide)⟩

/-- Canonical enumeration of all `24` corner indices `(f, i) : Fin 8 × Fin 3`. -/
@[expose] def allFin8Fin3Pairs : List (Fin 8 × Fin 3) :=
  (List.finRange 8).flatMap fun f ↦ (List.finRange 3).map (f, ·)

/-- Canonical ordered key `(min u v, max u v)` for the corner edge at `(f, i)`. -/
@[expose] def rawCornerKey (r : RawWiredMK) (p : Fin 8 × Fin 3) : ℕ × ℕ :=
  let u := (r.revFun (r.facesFun p.1 ((finRotate 3).symm p.2))).1
  let v := (r.facesFun p.1 p.2).1
  (min u v, max u v)

/-- Boolean pairwise-distinctness test on `List (ℕ × ℕ)`. -/
@[expose] def listNoDupNatPair : List (ℕ × ℕ) → Bool
  | [] => true
  | x :: xs => xs.all (· != x) && listNoDupNatPair xs

private lemma nodup_of_listNoDupNatPair :
    ∀ {l : List (ℕ × ℕ)}, listNoDupNatPair l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
      simp only [listNoDupNatPair, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
      exact List.nodup_cons.mpr ⟨fun hx ↦ h.1 x hx rfl, nodup_of_listNoDupNatPair h.2⟩

private lemma mem_allFin8Fin3Pairs (p : Fin 8 × Fin 3) : p ∈ allFin8Fin3Pairs := by
  simp [allFin8Fin3Pairs, List.mem_flatMap, List.mem_map]

private lemma rawCornerKey_eq_of_sym2_eq (r : RawWiredMK) {p q : Fin 8 × Fin 3}
    (h : s(r.revFun (r.facesFun p.1 ((finRotate 3).symm p.2)), r.facesFun p.1 p.2) =
         s(r.revFun (r.facesFun q.1 ((finRotate 3).symm q.2)), r.facesFun q.1 q.2)) :
    rawCornerKey r p = rawCornerKey r q := by
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [rawCornerKey, h1, h2]
  · simp only [rawCornerKey, h1, h2, min_comm, max_comm]

/-- Decidable validity check for `RawWiredMK`. -/
@[expose] def isValidRawWiredMK (r : RawWiredMK) : Bool :=
  r.rev.length == 16 && r.faces.length == 8 && r.rev.all (· < 16) &&
  r.faces.all (fun t ↦ t.1 < 16 && t.2.1 < 16 && t.2.2 < 16) &&
  (List.finRange 16).all (fun x ↦ r.revFun (r.revFun x) == x && r.revFun x != x) &&
  allFin8Fin3Pairs.all (fun p ↦
    decide (moebiusKantorCyclicGraph.Adj
      (r.revFun (r.facesFun p.1 ((finRotate 3).symm p.2))) (r.facesFun p.1 p.2))) &&
  listNoDupNatPair (allFin8Fin3Pairs.map (rawCornerKey r))

/-- Sound conversion from a validated `RawWiredMK` to `WiredMK`. -/
@[expose] def toWiredMK (r : RawWiredMK) (hr : isValidRawWiredMK r = true) : WiredMK where
  rev := r.revFun
  rev_rev x := by
    simp only [isValidRawWiredMK, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
      true_implies, beq_iff_eq, bne_iff_ne] at hr
    exact (hr.1.1.2 x).1
  rev_ne x := by
    simp only [isValidRawWiredMK, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
      true_implies, beq_iff_eq, bne_iff_ne] at hr
    exact (hr.1.1.2 x).2
  faces := r.facesFun
  corner_adj f i := by
    simp only [isValidRawWiredMK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hr
    exact hr.1.2 (f, i) (mem_allFin8Fin3Pairs (f, i))
  corner_inj p q h := by
    simp only [isValidRawWiredMK, Bool.and_eq_true] at hr
    exact List.inj_on_of_nodup_map (nodup_of_listNoDupNatPair hr.2)
      (mem_allFin8Fin3Pairs p) (mem_allFin8Fin3Pairs q) (rawCornerKey_eq_of_sym2_eq r h)

/-- Raw data for all $27$ single-vertex Möbius–Kantor complexes $V_1, \ldots, V_{27}$ of §1. -/
@[expose] def mk27RawList : List RawWiredMK :=
  [
    ⟨[1, 0, 5, 7, 6, 2, 4, 3, 15, 12, 14, 13, 9, 11, 10, 8], [(1, 5, 1), (10, 3, 8),
     (15, 9, 1), (13, 12, 10), (15, 13, 10), (3, 6, 5), (6, 9, 13), (2, 6, 3)]⟩,
    ⟨[1, 0, 5, 4, 3, 2, 7, 6, 13, 12, 15, 14, 9, 8, 11, 10], [(1, 5, 1), (4, 2, 4),
     (7, 5, 7), (13, 9, 13), (15, 11, 15), (15, 9, 1), (7, 11, 13), (12, 4, 14)]⟩,
    ⟨[13, 11, 5, 8, 15, 2, 12, 10, 3, 14, 7, 1, 6, 0, 9, 4], [(1, 6, 13), (15, 9, 13),
     (5, 3, 13), (2, 6, 11), (12, 7, 11), (8, 4, 14), (4, 10, 2), (10, 8, 14)]⟩,
    ⟨[13, 11, 9, 8, 7, 14, 15, 4, 3, 2, 12, 1, 10, 0, 5, 6], [(1, 10, 13), (15, 5, 13),
     (5, 3, 13), (2, 10, 11), (9, 7, 3), (12, 15, 11), (3, 7, 9), (7, 5, 15)]⟩,
    ⟨[1, 0, 5, 4, 3, 2, 15, 14, 9, 8, 13, 12, 11, 10, 7, 6], [(1, 5, 1), (4, 2, 4),
     (10, 14, 6), (9, 13, 9), (12, 10, 12), (15, 11, 1), (7, 3, 9), (5, 7, 15)]⟩,
    ⟨[1, 0, 5, 4, 3, 2, 13, 12, 15, 10, 9, 14, 7, 6, 11, 8], [(1, 5, 1), (4, 2, 4),
     (10, 8, 10), (15, 7, 1), (8, 14, 6), (10, 4, 14), (5, 7, 13), (6, 14, 12)]⟩,
    ⟨[1, 0, 5, 4, 3, 2, 8, 13, 6, 12, 15, 14, 9, 7, 11, 10], [(1, 5, 1), (4, 2, 4),
     (15, 11, 15), (15, 9, 1), (6, 9, 13), (13, 8, 11), (13, 2, 6), (12, 4, 14)]⟩,
    ⟨[11, 14, 4, 9, 2, 8, 15, 10, 5, 3, 7, 0, 13, 12, 1, 6], [(13, 1, 13), (1, 15, 11),
     (15, 7, 11), (5, 13, 11), (2, 9, 14), (3, 8, 4), (8, 6, 10), (3, 10, 2)]⟩,
    ⟨[7, 14, 11, 10, 13, 12, 9, 0, 15, 6, 3, 2, 5, 4, 1, 8], [(1, 15, 7), (15, 9, 7),
     (5, 11, 7), (2, 10, 14), (14, 12, 4), (3, 9, 11), (9, 5, 13), (10, 4, 8)]⟩,
    ⟨[1, 0, 5, 4, 3, 2, 14, 15, 12, 11, 13, 9, 8, 10, 6, 7], [(1, 5, 1), (4, 2, 4),
     (15, 8, 1), (12, 9, 10), (6, 3, 9), (10, 8, 11), (10, 14, 7), (5, 7, 14)]⟩,
    ⟨[1, 0, 5, 14, 13, 2, 15, 12, 9, 8, 11, 10, 7, 4, 3, 6], [(1, 5, 1), (14, 4, 14),
     (9, 13, 9), (11, 15, 11), (15, 7, 1), (12, 8, 10), (4, 12, 2), (3, 15, 5)]⟩,
    ⟨[1, 0, 5, 14, 13, 2, 15, 12, 10, 11, 8, 9, 7, 4, 3, 6], [(1, 5, 1), (14, 4, 14),
     (15, 7, 1), (11, 10, 7), (4, 8, 11), (11, 8, 15), (4, 12, 2), (3, 15, 5)]⟩,
    ⟨[1, 0, 5, 14, 15, 2, 13, 10, 11, 12, 7, 8, 9, 6, 3, 4], [(1, 5, 1), (14, 4, 14),
     (15, 9, 1), (6, 12, 8), (3, 13, 5), (10, 6, 8), (9, 11, 7), (4, 10, 2)]⟩,
    ⟨[11, 9, 5, 12, 10, 2, 8, 15, 6, 1, 4, 0, 3, 14, 13, 7], [(14, 12, 14), (1, 4, 11),
     (15, 8, 11), (5, 3, 11), (14, 8, 7), (2, 6, 9), (10, 5, 7), (12, 4, 9)]⟩,
    ⟨[7, 14, 9, 10, 11, 8, 15, 0, 5, 2, 3, 4, 13, 12, 1, 6], [(13, 1, 13), (1, 15, 7),
     (15, 5, 7), (5, 9, 7), (2, 10, 14), (10, 4, 6), (3, 11, 9), (12, 8, 4)]⟩,
    ⟨[3, 8, 13, 0, 11, 6, 5, 14, 1, 10, 9, 4, 15, 2, 7, 12], [(6, 4, 6), (10, 4, 10),
     (1, 13, 3), (15, 11, 3), (5, 7, 3), (2, 14, 8), (14, 2, 12), (12, 10, 8)]⟩,
    ⟨[4, 14, 11, 10, 0, 15, 9, 8, 7, 6, 3, 2, 13, 12, 1, 5], [(8, 6, 8), (13, 1, 13),
     (1, 15, 4), (15, 6, 4), (5, 10, 4), (2, 10, 14), (11, 7, 13), (3, 9, 11)]⟩,
    ⟨[11, 14, 5, 10, 13, 2, 9, 12, 15, 6, 3, 0, 7, 4, 1, 8], [(1, 3, 11), (15, 9, 11),
     (5, 7, 11), (2, 4, 14), (12, 8, 14), (3, 9, 5), (9, 7, 13), (10, 4, 8)]⟩,
    ⟨[9, 12, 13, 15, 11, 7, 8, 5, 6, 0, 14, 4, 1, 2, 10, 3], [(12, 2, 12), (1, 11, 9),
     (15, 14, 9), (5, 6, 9), (14, 11, 3), (2, 8, 5), (15, 2, 14), (7, 4, 6)]⟩,
    ⟨[9, 14, 5, 8, 7, 2, 13, 4, 3, 0, 15, 12, 11, 6, 1, 10], [(15, 9, 15), (12, 6, 12),
     (1, 3, 9), (5, 7, 9), (2, 6, 14), (12, 10, 14), (3, 7, 5), (13, 7, 3)]⟩,
    ⟨[6, 3, 8, 1, 7, 9, 0, 4, 2, 5, 15, 14, 13, 12, 11, 10], [(15, 11, 15), (13, 11, 13),
     (1, 14, 6), (15, 9, 6), (5, 4, 6), (2, 7, 3), (9, 4, 2), (12, 8, 3)]⟩,
    ⟨[4, 13, 15, 6, 0, 7, 3, 5, 14, 12, 11, 10, 9, 1, 8, 2], [(11, 9, 11), (1, 12, 4),
     (15, 7, 4), (5, 6, 4), (2, 14, 13), (13, 12, 8), (3, 11, 15), (7, 6, 14)]⟩,
    ⟨[7, 6, 5, 12, 13, 2, 1, 0, 9, 8, 15, 14, 3, 4, 11, 10], [(9, 13, 9), (15, 11, 15),
     (1, 5, 7), (15, 9, 7), (5, 1, 7), (12, 14, 6), (3, 13, 5), (14, 12, 4)]⟩,
    ⟨[6, 5, 11, 10, 7, 1, 0, 4, 14, 13, 3, 2, 15, 9, 8, 12], [(1, 4, 6), (15, 1, 6),
     (5, 2, 6), (15, 13, 8), (11, 3, 15), (10, 14, 13), (7, 9, 14), (11, 7, 3)]⟩,
    ⟨[3, 6, 13, 0, 7, 10, 1, 4, 11, 14, 5, 8, 15, 2, 9, 12], [(1, 7, 3), (15, 13, 3),
     (5, 9, 3), (2, 8, 6), (13, 7, 9), (15, 11, 9), (12, 10, 6), (5, 11, 7)]⟩,
    ⟨[2, 6, 0, 12, 11, 7, 1, 5, 10, 14, 8, 4, 3, 15, 9, 13], [(1, 5, 2), (15, 12, 2),
     (5, 6, 2), (15, 14, 8), (14, 10, 13), (12, 4, 6), (3, 11, 9), (11, 5, 8)]⟩,
    ⟨[9, 8, 15, 6, 13, 12, 3, 10, 1, 0, 7, 14, 5, 4, 11, 2], [(1, 13, 9), (15, 7, 9),
     (5, 1, 9), (2, 10, 8), (14, 6, 2), (11, 3, 7), (14, 12, 4), (6, 4, 12)]⟩
  ]

/-- `mk27RawList` contains all $27$ raw complex specifications. -/
theorem length_mk27RawList : mk27RawList.length = 27 := by decide

/-- Indexed raw complex `mk27Raw i` (`i : Fin 27`) corresponding to $V_{i+1}$. -/
@[expose] def mk27Raw (i : Fin 27) : RawWiredMK := mk27RawList.getD i.1 ⟨[], []⟩

/-- Single `decide` theorem validating all $27$ complexes in `mk27RawList`. -/
theorem mk27Raw_all_valid : mk27RawList.all isValidRawWiredMK = true := by decide

/-- Each indexed raw complex `mk27Raw i` satisfies `isValidRawWiredMK`. -/
theorem isValidRawWiredMK_mk27Raw (i : Fin 27) : isValidRawWiredMK (mk27Raw i) = true := by
  have hmem : mk27Raw i ∈ mk27RawList := by
    rw [mk27Raw, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [length_mk27RawList]; exact i.2)]
    exact List.getElem_mem _
  exact List.all_eq_true.mp mk27Raw_all_valid (mk27Raw i) hmem

/-- Validated `WiredMK` realization of each complex $V_{i+1}$ (`i : Fin 27`). -/
@[expose] def mk27Wired (i : Fin 27) : WiredMK :=
  toWiredMK (mk27Raw i) (isValidRawWiredMK_mk27Raw i)

/-- Underlying `TauCeti.PolygonalComplex` of $V_{i+1}$ (`i : Fin 27`). -/
@[expose] def mk27Complex (i : Fin 27) : TauCeti.PolygonalComplex.{0, 0, 0} :=
  (mk27Wired i).toPolygonalComplex

/-- Definitional unfolding of `mk27Complex i`. -/
theorem mk27Complex_def (i : Fin 27) : mk27Complex i = (mk27Wired i).toPolygonalComplex := rfl

/-- Column-by-column `(a, b)` wire pairs of `mk27Wired i`, matching the $3 \times 8$ matrices
in §1 of `arXiv:2502.16308v1`. -/
@[expose] def mk27PaperPairs (i : Fin 27) : List (List (ℕ × ℕ)) :=
  (List.finRange 8).map fun f ↦
    (List.finRange 3).map fun j ↦
      (((mk27Wired i).faces f j).val, ((mk27Wired i).rev ((mk27Wired i).faces f j)).val)

/-- Verbatim list of the $27$ $3 \times 8$ wire-pair matrices from §1. -/
@[expose] def mk27Section1Matrices : List (List (List (ℕ × ℕ))) :=
  [
    [[(1, 0), (5, 2), (1, 0)], [(10, 14), (3, 7), (8, 15)], [(15, 8), (9, 12), (1, 0)],
     [(13, 11), (12, 9), (10, 14)], [(15, 8), (13, 11), (10, 14)], [(3, 7), (6, 4), (5, 2)],
     [(6, 4), (9, 12), (13, 11)], [(2, 5), (6, 4), (3, 7)]],
    [[(1, 0), (5, 2), (1, 0)], [(4, 3), (2, 5), (4, 3)], [(7, 6), (5, 2), (7, 6)],
     [(13, 8), (9, 12), (13, 8)], [(15, 10), (11, 14), (15, 10)], [(15, 10), (9, 12), (1, 0)],
     [(7, 6), (11, 14), (13, 8)], [(12, 9), (4, 3), (14, 11)]],
    [[(1, 11), (6, 12), (13, 0)], [(15, 4), (9, 14), (13, 0)], [(5, 2), (3, 8), (13, 0)],
     [(2, 5), (6, 12), (11, 1)], [(12, 6), (7, 10), (11, 1)], [(8, 3), (4, 15), (14, 9)],
     [(4, 15), (10, 7), (2, 5)], [(10, 7), (8, 3), (14, 9)]],
    [[(1, 11), (10, 12), (13, 0)], [(15, 6), (5, 14), (13, 0)], [(5, 14), (3, 8), (13, 0)],
     [(2, 9), (10, 12), (11, 1)], [(9, 2), (7, 4), (3, 8)], [(12, 10), (15, 6), (11, 1)],
     [(3, 8), (7, 4), (9, 2)], [(7, 4), (5, 14), (15, 6)]],
    [[(1, 0), (5, 2), (1, 0)], [(4, 3), (2, 5), (4, 3)], [(10, 13), (14, 7), (6, 15)],
     [(9, 8), (13, 10), (9, 8)], [(12, 11), (10, 13), (12, 11)], [(15, 6), (11, 12), (1, 0)],
     [(7, 14), (3, 4), (9, 8)], [(5, 2), (7, 14), (15, 6)]],
    [[(1, 0), (5, 2), (1, 0)], [(4, 3), (2, 5), (4, 3)], [(10, 9), (8, 15), (10, 9)],
     [(15, 8), (7, 12), (1, 0)], [(8, 15), (14, 11), (6, 13)], [(10, 9), (4, 3), (14, 11)],
     [(5, 2), (7, 12), (13, 6)], [(6, 13), (14, 11), (12, 7)]],
    [[(1, 0), (5, 2), (1, 0)], [(4, 3), (2, 5), (4, 3)], [(15, 10), (11, 14), (15, 10)],
     [(15, 10), (9, 12), (1, 0)], [(6, 8), (9, 12), (13, 7)], [(13, 7), (8, 6), (11, 14)],
     [(13, 7), (2, 5), (6, 8)], [(12, 9), (4, 3), (14, 11)]],
    [[(13, 12), (1, 14), (13, 12)], [(1, 14), (15, 6), (11, 0)], [(15, 6), (7, 10), (11, 0)],
     [(5, 8), (13, 12), (11, 0)], [(2, 4), (9, 3), (14, 1)], [(3, 9), (8, 5), (4, 2)],
     [(8, 5), (6, 15), (10, 7)], [(3, 9), (10, 7), (2, 4)]],
    [[(1, 14), (15, 8), (7, 0)], [(15, 8), (9, 6), (7, 0)], [(5, 12), (11, 2), (7, 0)],
     [(2, 11), (10, 3), (14, 1)], [(14, 1), (12, 5), (4, 13)], [(3, 10), (9, 6), (11, 2)],
     [(9, 6), (5, 12), (13, 4)], [(10, 3), (4, 13), (8, 15)]],
    [[(1, 0), (5, 2), (1, 0)], [(4, 3), (2, 5), (4, 3)], [(15, 7), (8, 12), (1, 0)],
     [(12, 8), (9, 11), (10, 13)], [(6, 14), (3, 4), (9, 11)], [(10, 13), (8, 12), (11, 9)],
     [(10, 13), (14, 6), (7, 15)], [(5, 2), (7, 15), (14, 6)]],
    [[(1, 0), (5, 2), (1, 0)], [(14, 3), (4, 13), (14, 3)], [(9, 8), (13, 4), (9, 8)],
     [(11, 10), (15, 6), (11, 10)], [(15, 6), (7, 12), (1, 0)], [(12, 7), (8, 9), (10, 11)],
     [(4, 13), (12, 7), (2, 5)], [(3, 14), (15, 6), (5, 2)]],
    [[(1, 0), (5, 2), (1, 0)], [(14, 3), (4, 13), (14, 3)], [(15, 6), (7, 12), (1, 0)],
     [(11, 9), (10, 8), (7, 12)], [(4, 13), (8, 10), (11, 9)], [(11, 9), (8, 10), (15, 6)],
     [(4, 13), (12, 7), (2, 5)], [(3, 14), (15, 6), (5, 2)]],
    [[(1, 0), (5, 2), (1, 0)], [(14, 3), (4, 15), (14, 3)], [(15, 4), (9, 12), (1, 0)],
     [(6, 13), (12, 9), (8, 11)], [(3, 14), (13, 6), (5, 2)], [(10, 7), (6, 13), (8, 11)],
     [(9, 12), (11, 8), (7, 10)], [(4, 15), (10, 7), (2, 5)]],
    [[(14, 13), (12, 3), (14, 13)], [(1, 9), (4, 10), (11, 0)], [(15, 7), (8, 6), (11, 0)],
     [(5, 2), (3, 12), (11, 0)], [(14, 13), (8, 6), (7, 15)], [(2, 5), (6, 8), (9, 1)],
     [(10, 4), (5, 2), (7, 15)], [(12, 3), (4, 10), (9, 1)]],
    [[(13, 12), (1, 14), (13, 12)], [(1, 14), (15, 6), (7, 0)], [(15, 6), (5, 8), (7, 0)],
     [(5, 8), (9, 2), (7, 0)], [(2, 9), (10, 3), (14, 1)], [(10, 3), (4, 11), (6, 15)],
     [(3, 10), (11, 4), (9, 2)], [(12, 13), (8, 5), (4, 11)]],
    [[(6, 5), (4, 11), (6, 5)], [(10, 9), (4, 11), (10, 9)], [(1, 8), (13, 2), (3, 0)],
     [(15, 12), (11, 4), (3, 0)], [(5, 6), (7, 14), (3, 0)], [(2, 13), (14, 7), (8, 1)],
     [(14, 7), (2, 13), (12, 15)], [(12, 15), (10, 9), (8, 1)]],
    [[(8, 7), (6, 9), (8, 7)], [(13, 12), (1, 14), (13, 12)], [(1, 14), (15, 5), (4, 0)],
     [(15, 5), (6, 9), (4, 0)], [(5, 15), (10, 3), (4, 0)], [(2, 11), (10, 3), (14, 1)],
     [(11, 2), (7, 8), (13, 12)], [(3, 10), (9, 6), (11, 2)]],
    [[(1, 14), (3, 10), (11, 0)], [(15, 8), (9, 6), (11, 0)], [(5, 2), (7, 12), (11, 0)],
     [(2, 5), (4, 13), (14, 1)], [(12, 7), (8, 15), (14, 1)], [(3, 10), (9, 6), (5, 2)],
     [(9, 6), (7, 12), (13, 4)], [(10, 3), (4, 13), (8, 15)]],
    [[(12, 1), (2, 13), (12, 1)], [(1, 12), (11, 4), (9, 0)], [(15, 3), (14, 10), (9, 0)],
     [(5, 7), (6, 8), (9, 0)], [(14, 10), (11, 4), (3, 15)], [(2, 13), (8, 6), (5, 7)],
     [(15, 3), (2, 13), (14, 10)], [(7, 5), (4, 11), (6, 8)]],
    [[(15, 10), (9, 0), (15, 10)], [(12, 11), (6, 13), (12, 11)], [(1, 14), (3, 8), (9, 0)],
     [(5, 2), (7, 4), (9, 0)], [(2, 5), (6, 13), (14, 1)], [(12, 11), (10, 15), (14, 1)],
     [(3, 8), (7, 4), (5, 2)], [(13, 6), (7, 4), (3, 8)]],
    [[(15, 10), (11, 14), (15, 10)], [(13, 12), (11, 14), (13, 12)], [(1, 3), (14, 11), (6, 0)],
     [(15, 10), (9, 5), (6, 0)], [(5, 9), (4, 7), (6, 0)], [(2, 8), (7, 4), (3, 1)],
     [(9, 5), (4, 7), (2, 8)], [(12, 13), (8, 2), (3, 1)]],
    [[(11, 10), (9, 12), (11, 10)], [(1, 13), (12, 9), (4, 0)], [(15, 2), (7, 5), (4, 0)],
     [(5, 7), (6, 3), (4, 0)], [(2, 15), (14, 8), (13, 1)], [(13, 1), (12, 9), (8, 14)],
     [(3, 6), (11, 10), (15, 2)], [(7, 5), (6, 3), (14, 8)]],
    [[(9, 8), (13, 4), (9, 8)], [(15, 10), (11, 14), (15, 10)], [(1, 6), (5, 2), (7, 0)],
     [(15, 10), (9, 8), (7, 0)], [(5, 2), (1, 6), (7, 0)], [(12, 3), (14, 11), (6, 1)],
     [(3, 12), (13, 4), (5, 2)], [(14, 11), (12, 3), (4, 13)]],
    [[(1, 5), (4, 7), (6, 0)], [(15, 12), (1, 5), (6, 0)], [(5, 1), (2, 11), (6, 0)],
     [(15, 12), (13, 9), (8, 14)], [(11, 2), (3, 10), (15, 12)], [(10, 3), (14, 8), (13, 9)],
     [(7, 4), (9, 13), (14, 8)], [(11, 2), (7, 4), (3, 10)]],
    [[(1, 6), (7, 4), (3, 0)], [(15, 12), (13, 2), (3, 0)], [(5, 10), (9, 14), (3, 0)],
     [(2, 13), (8, 11), (6, 1)], [(13, 2), (7, 4), (9, 14)], [(15, 12), (11, 8), (9, 14)],
     [(12, 15), (10, 5), (6, 1)], [(5, 10), (11, 8), (7, 4)]],
    [[(1, 6), (5, 7), (2, 0)], [(15, 13), (12, 3), (2, 0)], [(5, 7), (6, 1), (2, 0)],
     [(15, 13), (14, 9), (8, 10)], [(14, 9), (10, 8), (13, 15)], [(12, 3), (4, 11), (6, 1)],
     [(3, 12), (11, 4), (9, 14)], [(11, 4), (5, 7), (8, 10)]],
    [[(1, 8), (13, 4), (9, 0)], [(15, 2), (7, 10), (9, 0)], [(5, 12), (1, 8), (9, 0)],
     [(2, 15), (10, 7), (8, 1)], [(14, 11), (6, 3), (2, 15)], [(11, 14), (3, 6), (7, 10)],
     [(14, 11), (12, 5), (4, 13)], [(6, 3), (4, 13), (12, 5)]]
  ]

/-- The `i`-th §1 matrix (`i : Fin 27`) from `mk27Section1Matrices`. -/
@[expose] def mk27Section1Matrix (i : Fin 27) : List (List (ℕ × ℕ)) :=
  mk27Section1Matrices.getD i.1 []

/-- Every `mk27Wired i` realizes the corresponding $3 \times 8$ matrix in §1 verbatim. -/
theorem mk27PaperPairs_eq_section1 (i : Fin 27) :
    mk27PaperPairs i = mk27Section1Matrix i := by
  revert i; decide

end RawData

/-! ### 2. Möbius–Kantor Properties and Topological CW Realization -/

section Properties

/-- Each canonical complex `mk27Complex i` is a Möbius–Kantor complex. -/
theorem isMoebiusKantorComplex_mk27 (i : Fin 27) : IsMoebiusKantorComplex (mk27Complex i) :=
  (mk27Wired i).isMoebiusKantorComplex

/-- Each canonical complex `mk27Complex i` has a single vertex. -/
theorem isSingleVertexComplex_mk27 (i : Fin 27) : IsSingleVertexComplex (mk27Complex i) :=
  (mk27Wired i).isSingleVertexComplex

/-- Each canonical complex `mk27Complex i` has $8$ geometric edges. -/
theorem card_geomEdge_mk27 (i : Fin 27) : Nat.card (mk27Complex i).graph.GeomEdge = 8 :=
  (isMoebiusKantorComplex_mk27 i).card_geomEdge_of_isSingleVertexComplex
    (isSingleVertexComplex_mk27 i)

/-- Each canonical complex `mk27Complex i` has $8$ triangular faces. -/
theorem card_face_mk27 (i : Fin 27) : Nat.card (mk27Complex i).Face = 8 :=
  (isMoebiusKantorComplex_mk27 i).card_face_of_isSingleVertexComplex
    (isSingleVertexComplex_mk27 i)

/-- Each canonical complex `mk27Complex i` has Euler characteristic $1$. -/
theorem eulerChar_mk27 (i : Fin 27) : (mk27Complex i).eulerChar = 1 :=
  (isMoebiusKantorComplex_mk27 i).eulerChar_of_isSingleVertexComplex
    (isSingleVertexComplex_mk27 i)

/-- Topological $2$-dimensional CW realization of $V_{i+1}$. -/
noncomputable abbrev mk27GeometricRealization (i : Fin 27) : Type :=
  (mk27Complex i).Realization

/-- Definitional unfolding of `mk27GeometricRealization i`. -/
theorem mk27GeometricRealization_def (i : Fin 27) :
    mk27GeometricRealization i = (mk27Complex i).Realization := rfl

end Properties

/-! ### 3. The 13 Positively Oriented Complexes -/

section PositiveOrientation

/-- The $13$ zero-based indices corresponding to positively oriented complexes. -/
@[expose] def mk27PositiveIndices : Finset (Fin 27) :=
  {1, 4, 5, 8, 10, 12, 14, 15, 17, 19, 22, 24, 26}

/-- There are $13$ positively oriented complex indices in `Fin 27`. -/
theorem card_mk27PositiveIndices : mk27PositiveIndices.card = 13 := by decide

/-- Increasing `13`-element enumeration of `mk27PositiveIndices`. -/
@[expose] def mk27PositiveList : Fin 13 → Fin 27 :=
  ![1, 4, 5, 8, 10, 12, 14, 15, 17, 19, 22, 24, 26]

/-- The enumeration `mk27PositiveList` is strictly monotone. -/
theorem strictMono_mk27PositiveList : StrictMono mk27PositiveList := fun a b hab ↦ by
  fin_cases a <;> fin_cases b <;> simp_all [mk27PositiveList]

/-- Membership in `mk27PositiveIndices` is equivalent to lying in the image of
`mk27PositiveList`. -/
theorem mem_mk27PositiveIndices_iff (i : Fin 27) :
    i ∈ mk27PositiveIndices ↔ ∃ j : Fin 13, mk27PositiveList j = i := by
  fin_cases i <;> decide

/-- The $13$ positively oriented single-vertex Möbius–Kantor complexes. -/
@[expose] def mk27PositiveComplex (j : Fin 13) : TauCeti.PolygonalComplex.{0, 0, 0} :=
  mk27Complex (mk27PositiveList j)

private def sideOfSign (W : WiredMK) (f : Fin 8) (b : Bool) (i : Fin 3) : Fin 16 :=
  if b then W.faces f i else W.rev (W.faces f i)

private lemma orientedSide_eq_sideOfSign (W : WiredMK) (σ : Fin 8 → Bool) (f : Fin 8)
    (i : Fin 3) : W.toPolygonalComplex.orientedSide σ ⟨f, i⟩ = sideOfSign W f (σ f) i := by
  cases hs : σ f
  · have hF := TauCeti.PolygonalComplex.orientedSide_of_eq_false W.toPolygonalComplex
      (σ := σ) (c := ⟨f, i⟩) hs
    rw [TauCeti.PolygonalComplex.outgoing_def] at hF
    change W.toPolygonalComplex.orientedSide σ ⟨f, i⟩ = W.rev (W.faces f i) at hF
    rw [hF]; rfl
  · have hT := TauCeti.PolygonalComplex.orientedSide_of_eq_true W.toPolygonalComplex
      (σ := σ) (c := ⟨f, i⟩) hs
    rw [TauCeti.PolygonalComplex.outgoing_def] at hT
    change W.toPolygonalComplex.orientedSide σ ⟨f, i⟩ = W.faces f i at hT
    rw [hT]; rfl

private def mk27PosWitnessMask : Fin 13 → ℕ :=
  ![125, 22, 73, 103, 98, 85, 79, 28, 103, 50, 95, 72, 39]

private def posOrientWitnessOk (W : WiredMK) (m : ℕ) : Bool :=
  (List.finRange 8).all fun f₁ ↦ (List.finRange 3).all fun i₁ ↦
    (List.finRange 8).all fun f₂ ↦ (List.finRange 3).all fun i₂ ↦
      sideOfSign W f₁ ((m / 2 ^ f₁.1) % 2 == 1) i₁ !=
        W.rev (sideOfSign W f₂ ((m / 2 ^ f₂.1) % 2 == 1) i₂)

private theorem mk27PosWitness_all_ok : (List.finRange 13).all (fun j ↦
    posOrientWitnessOk (mk27Wired (mk27PositiveList j)) (mk27PosWitnessMask j)) = true := by
  decide

private def twoSatImpBool (W : WiredMK) (f₁ : Fin 8) (b₁ : Bool) (f₂ : Fin 8) (b₂ : Bool) :
    Bool :=
  (List.finRange 3).any fun i₁ ↦ (List.finRange 3).any fun i₂ ↦
    sideOfSign W f₁ b₁ i₁ == W.rev (sideOfSign W f₂ (!b₂) i₂)

private def twoSatPairContradiction (W : WiredMK) (f g : Fin 8) : Bool :=
  twoSatImpBool W f true g true && twoSatImpBool W g true f false &&
  twoSatImpBool W f false g true && twoSatImpBool W g true f true

private def mk27NegCerts : List (Fin 27 × Fin 8 × Fin 8) :=
  [(0, 1, 4), (2, 0, 3), (3, 0, 3), (6, 4, 5), (7, 4, 7), (9, 3, 5), (11, 3, 4),
   (13, 1, 7), (16, 2, 4), (18, 2, 4), (20, 3, 4), (21, 1, 5), (23, 0, 2), (25, 0, 2)]

private theorem mk27NegCerts_all_ok :
    (mk27NegCerts.all fun c ↦ twoSatPairContradiction (mk27Wired c.1) c.2.1 c.2.2) = true := by
  decide

private theorem mk27NegCerts_covers : (List.finRange 27).all (fun i ↦
    decide (i ∈ mk27PositiveIndices) || mk27NegCerts.any (fun c ↦ c.1 == i)) = true := by
  decide

private lemma twoSatImpBool_sound {W : WiredMK} {σ : Fin 8 → Bool}
    (hσ : ∀ (f₁ f₂ : Fin 8) (i₁ i₂ : Fin 3),
      sideOfSign W f₁ (σ f₁) i₁ ≠ W.rev (sideOfSign W f₂ (σ f₂) i₂))
    {f₁ f₂ : Fin 8} {b₁ b₂ : Bool} (himp : twoSatImpBool W f₁ b₁ f₂ b₂ = true)
    (hf₁ : σ f₁ = b₁) : σ f₂ = b₂ := by
  simp only [twoSatImpBool, List.any_eq_true, List.mem_finRange, true_and, beq_iff_eq] at himp
  obtain ⟨i₁, i₂, heq⟩ := himp
  by_contra hne
  have hf₂ : σ f₂ = !b₂ := by cases b₂ <;> cases h : σ f₂ <;> simp_all
  exact hσ f₁ f₂ i₁ i₂ (by rw [hf₁, hf₂, heq])

private lemma not_admitsPositiveOrientation_of_twoSatPair {W : WiredMK} {f g : Fin 8}
    (h : twoSatPairContradiction W f g = true) :
    ¬ AdmitsPositiveOrientation W.toPolygonalComplex := by
  intro hadm
  obtain ⟨σ, hσ⟩ := W.admitsPositiveOrientation_iff.mp hadm
  have hσ' : ∀ (f₁ f₂ : Fin 8) (i₁ i₂ : Fin 3),
      sideOfSign W f₁ (σ f₁) i₁ ≠ W.rev (sideOfSign W f₂ (σ f₂) i₂) := fun f₁ f₂ i₁ i₂ ↦ by
    have hs := hσ f₁ f₂ i₁ i₂
    rwa [orientedSide_eq_sideOfSign, orientedSide_eq_sideOfSign] at hs
  simp only [twoSatPairContradiction, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  cases hf : σ f
  · have hf' := twoSatImpBool_sound hσ' h4 (twoSatImpBool_sound hσ' h3 hf)
    rw [hf] at hf'; exact absurd hf' (by decide)
  · have hf' := twoSatImpBool_sound hσ' h2 (twoSatImpBool_sound hσ' h1 hf)
    rw [hf] at hf'; exact absurd hf' (by decide)

/-- `mk27Complex i` admits a positive orientation if and only if `i ∈ mk27PositiveIndices`. -/
theorem admitsPositiveOrientation_mk27_iff (i : Fin 27) :
    AdmitsPositiveOrientation (mk27Complex i) ↔ i ∈ mk27PositiveIndices := by
  constructor
  · intro hadm
    by_contra hnot
    have hcov := List.all_eq_true.mp mk27NegCerts_covers i (List.mem_finRange i)
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hcov
    rcases hcov with hmem | ⟨c, hc_mem, rfl⟩
    · exact hnot hmem
    · exact not_admitsPositiveOrientation_of_twoSatPair
        (List.all_eq_true.mp mk27NegCerts_all_ok c hc_mem) hadm
  · intro hmem
    obtain ⟨j, rfl⟩ := (mem_mk27PositiveIndices_iff i).mp hmem
    have hok := List.all_eq_true.mp mk27PosWitness_all_ok j (List.mem_finRange j)
    rw [mk27Complex_def, WiredMK.admitsPositiveOrientation_iff]
    refine ⟨fun f ↦ (mk27PosWitnessMask j / 2 ^ f.1) % 2 == 1, fun f₁ f₂ i₁ i₂ ↦ ?_⟩
    simp only [posOrientWitnessOk, List.all_eq_true, List.mem_finRange, true_implies,
      bne_iff_ne] at hok
    rw [orientedSide_eq_sideOfSign, orientedSide_eq_sideOfSign]
    exact hok f₁ i₁ f₂ i₂

/-- Each positive canonical complex `mk27PositiveComplex j` admits a positive orientation. -/
theorem admitsPositiveOrientation_mk27PositiveComplex (j : Fin 13) :
    AdmitsPositiveOrientation (mk27PositiveComplex j) :=
  (admitsPositiveOrientation_mk27_iff (mk27PositiveList j)).mpr
    ((mem_mk27PositiveIndices_iff _).mpr ⟨j, rfl⟩)

end PositiveOrientation

/-! ### 4. Automorphism-Conjugacy Isomorphism Test, Invariants, and Non-Isomorphism -/

section NonIsomorphism

/-- Decidable check that face `f₁` of `W₁` matches face `f₂` of `W₂` under `mkAutOfIdx k`,
up to cyclic rotation and optional orientation reversal. -/
@[expose] def wiredFaceMatchBool (W₁ W₂ : WiredMK) (k : Fin 96) (f₁ f₂ : Fin 8) : Bool :=
  let φ := mkAutOfIdx k
  ((List.finRange 3).any fun s ↦ (List.finRange 3).all fun i ↦
    decide (W₂.faces f₂ (s + i) = φ (W₁.faces f₁ i))) ||
  ((List.finRange 3).any fun s ↦ (List.finRange 3).all fun i ↦
    decide (W₂.faces f₂ (s - i) = W₂.rev (φ (W₁.faces f₁ i))))

/-- Decidable isomorphism test between `W₁` and `W₂` via `k : Fin 96` (`mkAutOfIdx k`). -/
@[expose] def wiredMKIsoBool (W₁ W₂ : WiredMK) (k : Fin 96) : Bool :=
  let φ := mkAutOfIdx k
  (List.finRange 16).all (fun x ↦ decide (φ (W₁.rev x) = W₂.rev (φ x))) &&
  (List.finRange 8).all fun f₁ ↦ (List.finRange 8).any fun f₂ ↦ wiredFaceMatchBool W₁ W₂ k f₁ f₂

private lemma finRotate3_eq (a : Fin 3) : finRotate 3 a = a + 1 := by fin_cases a <;> rfl

private lemma finRotate3_symm_eq (a : Fin 3) : (finRotate 3).symm a = a - 1 := by
  fin_cases a <;> rfl

private lemma fin3_eq_add_of_step {e : Fin 3 ≃ Fin 3}
    (h : ∀ i : Fin 3, e (finRotate 3 i) = finRotate 3 (e i)) (i : Fin 3) : e i = e 0 + i := by
  have h1 : e 1 = e 0 + 1 := (h 0).trans (finRotate3_eq (e 0))
  have h2 : e 2 = e 0 + 2 := (h 1).trans ((finRotate3_eq (e 1)).trans (by rw [h1, add_assoc]; rfl))
  fin_cases i <;> first | exact (add_zero _).symm | exact h1 | exact h2

private lemma fin3_eq_sub_of_step {e : Fin 3 ≃ Fin 3}
    (h : ∀ i : Fin 3, e (finRotate 3 i) = (finRotate 3).symm (e i)) (i : Fin 3) :
    e i = e 0 - i := by
  have h1 : e 1 = e 0 - 1 := (h 0).trans (finRotate3_symm_eq (e 0))
  have h2 : e 2 = e 0 - 2 :=
    (h 1).trans ((finRotate3_symm_eq (e 1)).trans (by rw [h1, sub_sub]; rfl))
  fin_cases i <;> first | exact (sub_zero _).symm | exact h1 | exact h2

private def shiftEquiv (pos : Bool) (s : Fin 3) : Fin 3 ≃ Fin 3 where
  toFun i := if pos then s + i else s - i
  invFun j := if pos then j - s else s - j
  left_inv i := by cases pos <;> fin_cases s <;> fin_cases i <;> rfl
  right_inv j := by cases pos <;> fin_cases s <;> fin_cases j <;> rfl

private lemma shiftEquiv_step (pos : Bool) (s i : Fin 3) :
    shiftEquiv pos s (finRotate 3 i) =
      cond pos (finRotate 3 (shiftEquiv pos s i)) ((finRotate 3).symm (shiftEquiv pos s i)) := by
  cases pos <;> fin_cases s <;> fin_cases i <;> rfl

private lemma exists_mkAut_eq_equivE_of_iso {W₁ W₂ : WiredMK}
    (iso : PolygonalComplexIso W₁.toPolygonalComplex W₂.toPolygonalComplex) :
    ∃ k : Fin 96, ∀ y : Fin 16, mkAutOfIdx k y = iso.graphIso.equivE y := by
  let liso := (WiredMK.vertexLinkIso W₁).symm.trans
    ((iso.vertexLinkIso PUnit.unit).trans (WiredMK.vertexLinkIso W₂))
  obtain ⟨k, hk⟩ := mkAutEquiv.surjective (serreGraphIsoToSimpleGraphIso liso)
  refine ⟨k, fun y ↦ ?_⟩
  rw [← mkAutEquiv_apply, hk]
  rfl

/-- Any combinatorial isomorphism `PolygonalComplexIso W₁.toPolygonalComplex W₂.toPolygonalComplex`
is witnessed by `wiredMKIsoBool W₁ W₂ k = true` for some `k : Fin 96`. -/
theorem wiredMKIsoBool_of_polygonalComplexIso {W₁ W₂ : WiredMK}
    (iso : PolygonalComplexIso W₁.toPolygonalComplex W₂.toPolygonalComplex) :
    ∃ k : Fin 96, wiredMKIsoBool W₁ W₂ k = true := by
  obtain ⟨k, hφ⟩ := exists_mkAut_eq_equivE_of_iso iso
  refine ⟨k, ?_⟩
  simp only [wiredMKIsoBool, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq]
  refine ⟨fun x ↦ by rw [hφ, hφ]; exact iso.graphIso.map_rev x,
    fun f₁ ↦ List.any_eq_true.mpr ⟨iso.equivF f₁, List.mem_finRange _, ?_⟩⟩
  simp only [wiredFaceMatchBool, Bool.or_eq_true, List.any_eq_true, List.all_eq_true,
    List.mem_finRange, true_and, true_implies, decide_eq_true_eq]
  cases ho : iso.orient f₁
  · right
    let e : Fin 3 ≃ Fin 3 := iso.equivSide f₁
    refine ⟨e (0 : Fin 3), fun i ↦ ?_⟩
    have hstep : ∀ j, e (finRotate 3 j) = (finRotate 3).symm (e j) := fun j ↦ by
      have hs := iso.equivSide_step f₁ j; rw [ho] at hs; exact hs
    have he : e i = e (0 : Fin 3) - i := fin3_eq_sub_of_step hstep i
    have hm := iso.map_side f₁ i; rw [ho] at hm
    change W₂.faces (iso.equivF f₁) (e i) = W₂.rev (iso.graphIso.equivE (W₁.faces f₁ i)) at hm
    rw [← he, hm, hφ]
  · left
    let e : Fin 3 ≃ Fin 3 := iso.equivSide f₁
    refine ⟨e (0 : Fin 3), fun i ↦ ?_⟩
    have hstep : ∀ j, e (finRotate 3 j) = finRotate 3 (e j) := fun j ↦ by
      have hs := iso.equivSide_step f₁ j; rw [ho] at hs; exact hs
    have he : e i = e (0 : Fin 3) + i := fin3_eq_add_of_step hstep i
    have hm := iso.map_side f₁ i; rw [ho] at hm
    change W₂.faces (iso.equivF f₁) (e i) = iso.graphIso.equivE (W₁.faces f₁ i) at hm
    rw [← he, hm, hφ]

private lemma cornerEdge_mem_of_wiredFaceMatchBool {W₁ W₂ : WiredMK} {k : Fin 96}
    {f₁ f₂ : Fin 8} (hrev : ∀ x, mkAutOfIdx k (W₁.rev x) = W₂.rev (mkAutOfIdx k x))
    (hm : wiredFaceMatchBool W₁ W₂ k f₁ f₂ = true) (j : Fin 3) :
    ∃ i : Fin 3, Sym2.map (mkAutOfIdx k) (W₁.cornerEdge (f₁, i)) = W₂.cornerEdge (f₂, j) := by
  simp only [wiredFaceMatchBool, Bool.or_eq_true, List.any_eq_true, List.all_eq_true,
    List.mem_finRange, true_and, true_implies, decide_eq_true_eq] at hm
  rcases hm with ⟨s, hs⟩ | ⟨s, hs⟩
  · refine ⟨j - s, ?_⟩
    have hij : s + (j - s) = j := by fin_cases s <;> fin_cases j <;> rfl
    have hprev : s + (finRotate 3).symm (j - s) = (finRotate 3).symm j := by
      fin_cases s <;> fin_cases j <;> rfl
    change Sym2.map (mkAutOfIdx k)
        s(W₁.rev (W₁.faces f₁ ((finRotate 3).symm (j - s))), W₁.faces f₁ (j - s)) =
      s(W₂.rev (W₂.faces f₂ ((finRotate 3).symm j)), W₂.faces f₂ j)
    rw [Sym2.map_mk, hrev, ← hs, ← hs, hij, hprev]
  · refine ⟨finRotate 3 (s - j), ?_⟩
    have hs1 : s - (finRotate 3).symm (finRotate 3 (s - j)) = j := by
      fin_cases s <;> fin_cases j <;> rfl
    have hs2 : s - finRotate 3 (s - j) = (finRotate 3).symm j := by
      fin_cases s <;> fin_cases j <;> rfl
    have hrf : ∀ x, mkAutOfIdx k (W₁.faces f₁ x) = W₂.rev (W₂.faces f₂ (s - x)) := fun x ↦ by
      rw [hs x, W₂.rev_rev]
    change Sym2.map (mkAutOfIdx k)
        s(W₁.rev (W₁.faces f₁ ((finRotate 3).symm (finRotate 3 (s - j)))),
          W₁.faces f₁ (finRotate 3 (s - j))) =
      s(W₂.rev (W₂.faces f₂ ((finRotate 3).symm j)), W₂.faces f₂ j)
    rw [Sym2.map_mk, hrev, hrf, hrf, W₂.rev_rev, hs1, hs2, Sym2.eq_swap]

/-- Soundness of `wiredMKIsoBool`: any witness `k : Fin 96` yields a `PolygonalComplexIso`. -/
theorem nonempty_polygonalComplexIso_of_wiredMKIsoBool {W₁ W₂ : WiredMK} {k : Fin 96}
    (h : wiredMKIsoBool W₁ W₂ k = true) :
    Nonempty (PolygonalComplexIso W₁.toPolygonalComplex W₂.toPolygonalComplex) := by
  classical
  simp only [wiredMKIsoBool, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at h
  rcases h with ⟨hrev, hfaces⟩
  have hfaces' : ∀ f₁, ∃ f₂, wiredFaceMatchBool W₁ W₂ k f₁ f₂ = true := fun f₁ ↦ by
    obtain ⟨f₂, _, hf₂⟩ := List.any_eq_true.mp (hfaces f₁)
    exact ⟨f₂, hf₂⟩
  let fMap : Fin 8 → Fin 8 := fun f₁ ↦ Classical.choose (hfaces' f₁)
  have hfMap : ∀ f₁, wiredFaceMatchBool W₁ W₂ k f₁ (fMap f₁) = true := fun f₁ ↦
    Classical.choose_spec (hfaces' f₁)
  have hinj : Function.Injective fMap := fun f₁ f₁' hEq ↦ by
    obtain ⟨i₁, hi₁⟩ := cornerEdge_mem_of_wiredFaceMatchBool hrev (hfMap f₁) 0
    obtain ⟨i₁', hi₁'⟩ := cornerEdge_mem_of_wiredFaceMatchBool hrev (hEq ▸ hfMap f₁') 0
    exact congrArg Prod.fst (W₁.corner_inj (Sym2.map.injective (mkAutOfIdx k).injective
      (hi₁.trans hi₁'.symm)))
  let equivF : Fin 8 ≃ Fin 8 :=
    Equiv.ofBijective fMap ((Fintype.bijective_iff_injective_and_card fMap).mpr ⟨hinj, rfl⟩)
  have hmatch : ∀ f₁ : Fin 8, ∃ (b : Bool) (s : Fin 3), ∀ i : Fin 3,
      W₂.faces (equivF f₁) (shiftEquiv b s i) =
        cond b (mkAutOfIdx k (W₁.faces f₁ i)) (W₂.rev (mkAutOfIdx k (W₁.faces f₁ i))) := by
    intro f₁
    have hm := hfMap f₁
    simp only [wiredFaceMatchBool, Bool.or_eq_true, List.any_eq_true, List.all_eq_true,
      List.mem_finRange, true_and, true_implies, decide_eq_true_eq] at hm
    rcases hm with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact ⟨true, s, fun i ↦ hs i⟩
    · exact ⟨false, s, fun i ↦ hs i⟩
  let orient : Fin 8 → Bool := fun f₁ ↦ Classical.choose (hmatch f₁)
  let shift : Fin 8 → Fin 3 := fun f₁ ↦ Classical.choose (Classical.choose_spec (hmatch f₁))
  refine ⟨⟨{ equivV := Equiv.refl PUnit, equivE := (mkAutOfIdx k).toEquiv,
             map_src := fun _ ↦ rfl, map_rev := hrev },
           equivF, orient, fun f₁ ↦ shiftEquiv (orient f₁) (shift f₁),
           fun f₁ i ↦ shiftEquiv_step (orient f₁) (shift f₁) i,
           fun f₁ i ↦ Classical.choose_spec (Classical.choose_spec (hmatch f₁)) i⟩⟩

/-- Exact decidable characterization of combinatorial isomorphism between `WiredMK` complexes. -/
theorem polygonalComplexIso_iff_exists_wiredMKIsoBool {W₁ W₂ : WiredMK} :
    Nonempty (PolygonalComplexIso W₁.toPolygonalComplex W₂.toPolygonalComplex) ↔
      ∃ k : Fin 96, wiredMKIsoBool W₁ W₂ k = true :=
  ⟨fun ⟨iso⟩ ↦ wiredMKIsoBool_of_polygonalComplexIso iso,
    fun ⟨_, hk⟩ ↦ nonempty_polygonalComplexIso_of_wiredMKIsoBool hk⟩

/-- Computable insertion of `a : ℕ` into an ascending `List ℕ`. -/
@[expose] def insertNat (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: insertNat a l

/-- Computable sorting of `List ℕ` matching `List.insertionSort (· ≤ ·)`. -/
@[expose] def sortNatList : List ℕ → List ℕ
  | [] => []
  | a :: l => insertNat a (sortNatList l)

private lemma insertNat_eq_orderedInsert (a : ℕ) (l : List ℕ) :
    insertNat a l = l.orderedInsert (· ≤ ·) a := by
  induction l with
  | nil => simp [insertNat]
  | cons b l ih => simp only [insertNat, List.orderedInsert_cons, ih]

private lemma sortNatList_eq_insertionSort (l : List ℕ) :
    sortNatList l = l.insertionSort (· ≤ ·) := by
  induction l with
  | nil => simp [sortNatList]
  | cons a l ih => simp only [sortNatList, List.insertionSort_cons, insertNat_eq_orderedInsert, ih]

/-- Sorted wire pair-orbit signature over the `16` darts of `W`. -/
@[expose] def wireOrbitSig (W : WiredMK) : List ℕ :=
  sortNatList ((List.finRange 16).map fun x ↦ (mkPairOrbitId x (W.rev x)).1)

/-- Number of face-side occurrences of the geometric edge `{x, W.rev x}` in `W`. -/
@[expose] def wireFreq (W : WiredMK) (x : Fin 16) : ℕ :=
  ((List.finRange 8).map fun f ↦
    ((List.finRange 3).map fun i ↦
      if W.faces f i = x ∨ W.faces f i = W.rev x then 1 else 0).sum).sum

/-- Sorted wire-frequency histogram over the `16` darts of `W`. -/
@[expose] def wireFreqSig (W : WiredMK) : List ℕ :=
  sortNatList ((List.finRange 16).map (wireFreq W))

/-- Canonical `ℕ` encoding of `(mkPairOrbitId x (W.rev x), wireFreq W x)` for a dart `x`. -/
@[expose] def sideCode (W : WiredMK) (x : Fin 16) : ℕ :=
  25 * (mkPairOrbitId x (W.rev x)).1 + wireFreq W x

/-- Canonical sorted signature of a single face `f` encoded as `ℕ`. -/
@[expose] def faceSigCode (W : WiredMK) (f : Fin 8) : ℕ :=
  (sortNatList ((List.finRange 3).map fun i ↦ sideCode W (W.faces f i))).foldl
    (fun acc v ↦ 125 * acc + v) 0

/-- Sorted multiset of face orbit-frequency signatures of `W`. -/
@[expose] def faceSig (W : WiredMK) : List ℕ :=
  sortNatList ((List.finRange 8).map (faceSigCode W))

/-- Combinatorial isomorphism invariant `(wireOrbitSig, wireFreqSig, faceSig)` of `W : WiredMK`. -/
@[expose] def mkWiredInvariant (W : WiredMK) : List ℕ × List ℕ × List ℕ :=
  (wireOrbitSig W, wireFreqSig W, faceSig W)

private lemma sortNatList_map_finRange_eq {n : ℕ} (σ : Equiv.Perm (Fin n))
    (g₁ g₂ : Fin n → ℕ) (h : ∀ i, g₁ i = g₂ (σ i)) :
    sortNatList ((List.finRange n).map g₁) = sortNatList ((List.finRange n).map g₂) := by
  simp only [sortNatList_eq_insertionSort]
  have hmap : (List.finRange n).map g₁ = ((List.finRange n).map σ).map g₂ := by
    rw [List.map_map]; exact List.map_congr_left fun i _ ↦ h i
  have hp : ((List.finRange n).map g₁).Perm ((List.finRange n).map g₂) := by
    rw [hmap]; exact (Equiv.Perm.map_finRange_perm σ).map g₂
  exact List.Perm.eq_of_pairwise' (List.pairwise_insertionSort (· ≤ ·) _)
    (List.pairwise_insertionSort (· ≤ ·) _)
    (((List.perm_insertionSort (· ≤ ·) _).trans hp).trans
      (List.perm_insertionSort (· ≤ ·) _).symm)

private lemma sum_map_finRange_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (g₁ g₂ : Fin n → ℕ)
    (h : ∀ i, g₁ i = g₂ (σ i)) :
    ((List.finRange n).map g₁).sum = ((List.finRange n).map g₂).sum := by
  have hmap : (List.finRange n).map g₁ = ((List.finRange n).map σ).map g₂ := by
    rw [List.map_map]; exact List.map_congr_left fun i _ ↦ h i
  rw [hmap]
  exact ((Equiv.Perm.map_finRange_perm σ).map g₂).sum_eq

private lemma sideCode_rev (W : WiredMK) (x : Fin 16) : sideCode W (W.rev x) = sideCode W x := by
  have horb : mkPairOrbitId (W.rev x) (W.rev (W.rev x)) = mkPairOrbitId x (W.rev x) := by
    rw [W.rev_rev]; exact mkPairOrbitId_comm (W.rev_ne x)
  have hfreq : wireFreq W (W.rev x) = wireFreq W x := by simp only [wireFreq, W.rev_rev, or_comm]
  simp only [sideCode, horb, hfreq]

private lemma mkWiredInvariant_eq_of_data {W₁ W₂ : WiredMK}
    (φ : moebiusKantorCyclicGraph ≃g moebiusKantorCyclicGraph)
    (eF : Equiv.Perm (Fin 8)) (eS : Fin 8 → Equiv.Perm (Fin 3)) (orient : Fin 8 → Bool)
    (hrev : ∀ x : Fin 16, φ (W₁.rev x) = W₂.rev (φ x))
    (hside : ∀ (f₁ : Fin 8) (i : Fin 3),
      W₂.faces (eF f₁) (eS f₁ i) =
        cond (orient f₁) (φ (W₁.faces f₁ i)) (W₂.rev (φ (W₁.faces f₁ i)))) :
    mkWiredInvariant W₁ = mkWiredInvariant W₂ := by
  have horb : ∀ x : Fin 16,
      (mkPairOrbitId x (W₁.rev x)).1 = (mkPairOrbitId (φ x) (W₂.rev (φ x))).1 := fun x ↦ by
    rw [← hrev x, mkPairOrbitId_map φ x (W₁.rev x)]
  have hfreq : ∀ x : Fin 16, wireFreq W₁ x = wireFreq W₂ (φ x) := fun x ↦ by
    refine sum_map_finRange_eq eF
      (fun f₁ ↦ ((List.finRange 3).map fun i ↦
        if W₁.faces f₁ i = x ∨ W₁.faces f₁ i = W₁.rev x then 1 else 0).sum)
      (fun f₂ ↦ ((List.finRange 3).map fun j ↦
        if W₂.faces f₂ j = φ x ∨ W₂.faces f₂ j = W₂.rev (φ x) then 1 else 0).sum) fun f₁ ↦
      sum_map_finRange_eq (eS f₁)
        (fun i ↦ if W₁.faces f₁ i = x ∨ W₁.faces f₁ i = W₁.rev x then 1 else 0)
        (fun j ↦ if W₂.faces (eF f₁) j = φ x ∨ W₂.faces (eF f₁) j = W₂.rev (φ x) then 1 else 0)
        fun i ↦ if_congr (by
          rw [hside f₁ i]
          cases orient f₁
          · simp only [Bool.cond_false]
            constructor
            · rintro (h | h); · right; rw [h]
              · left; rw [h, hrev x, W₂.rev_rev]
            · rintro (h | h)
              · right; apply φ.injective; rw [hrev x, ← h, W₂.rev_rev]
              · left; apply φ.injective; have h' := congrArg W₂.rev h
                rwa [W₂.rev_rev, W₂.rev_rev] at h'
          · simp only [Bool.cond_true]
            constructor
            · rintro (h | h); · left; rw [h]
              · right; rw [h, hrev x]
            · rintro (h | h); · exact Or.inl (φ.injective h)
              · exact Or.inr (φ.injective (h.trans (hrev x).symm))) rfl rfl
  have hcode : ∀ x : Fin 16, sideCode W₁ x = sideCode W₂ (φ x) := fun x ↦ by
    simp only [sideCode, horb x, hfreq x]
  have hface : ∀ f₁ : Fin 8, faceSigCode W₁ f₁ = faceSigCode W₂ (eF f₁) := fun f₁ ↦ by
    dsimp only [faceSigCode]
    congr 1
    refine sortNatList_map_finRange_eq (eS f₁) (fun i ↦ sideCode W₁ (W₁.faces f₁ i))
      (fun j ↦ sideCode W₂ (W₂.faces (eF f₁) j)) fun i ↦ ?_
    rw [hside f₁ i]
    cases orient f₁ <;> simp only [Bool.cond_false, Bool.cond_true, sideCode_rev, hcode]
  have h1 : wireOrbitSig W₁ = wireOrbitSig W₂ :=
    sortNatList_map_finRange_eq φ.toEquiv
      (fun x ↦ (mkPairOrbitId x (W₁.rev x)).1)
      (fun y ↦ (mkPairOrbitId y (W₂.rev y)).1) horb
  have h2 : wireFreqSig W₁ = wireFreqSig W₂ :=
    sortNatList_map_finRange_eq φ.toEquiv (wireFreq W₁) (wireFreq W₂) hfreq
  have h3 : faceSig W₁ = faceSig W₂ :=
    sortNatList_map_finRange_eq eF (faceSigCode W₁) (faceSigCode W₂) hface
  change (wireOrbitSig W₁, wireFreqSig W₁, faceSig W₁) =
    (wireOrbitSig W₂, wireFreqSig W₂, faceSig W₂)
  rw [h1, h2, h3]

/-- `mkWiredInvariant` is invariant under `PolygonalComplexIso`. -/
theorem mkWiredInvariant_eq_of_iso {W₁ W₂ : WiredMK}
    (iso : PolygonalComplexIso W₁.toPolygonalComplex W₂.toPolygonalComplex) :
    mkWiredInvariant W₁ = mkWiredInvariant W₂ := by
  obtain ⟨k, hφ⟩ := exists_mkAut_eq_equivE_of_iso iso
  refine mkWiredInvariant_eq_of_data (mkAutOfIdx k) iso.equivF iso.equivSide iso.orient
    (fun x ↦ by rw [hφ, hφ]; exact iso.graphIso.map_rev x) fun f₁ i ↦ ?_
  have hm := iso.map_side f₁ i
  change W₂.faces (iso.equivF f₁) (iso.equivSide f₁ i) =
    cond (iso.orient f₁) (iso.graphIso.equivE (W₁.faces f₁ i))
      (W₂.rev (iso.graphIso.equivE (W₁.faces f₁ i))) at hm
  rwa [← hφ (W₁.faces f₁ i)] at hm

private def mk27InvariantsList : List (List ℕ × List ℕ × List ℕ) :=
  (List.finRange 27).map fun i ↦ mkWiredInvariant (mk27Wired i)

private lemma getD_mk27InvariantsList (i : Fin 27) :
    mk27InvariantsList.getD i.1 ([], [], []) = mkWiredInvariant (mk27Wired i) := by
  rw [mk27InvariantsList, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp), List.getElem_map, List.getElem_finRange]
  rfl

private theorem mk27Invariants_distinct_except : (let invs := mk27InvariantsList
    (List.finRange 27).all fun i ↦ (List.finRange 27).all fun j ↦
      (i == j) || ((i.1 == 0 && j.1 == 18) || (i.1 == 18 && j.1 == 0) ||
        (i.1 == 23 && j.1 == 25) || (i.1 == 25 && j.1 == 23)) ||
      (invs.getD i.1 ([], [], []) != invs.getD j.1 ([], [], []))) = true := by decide

private theorem wiredMKIsoBool_0_18_false :
    (List.finRange 96).all (fun k ↦ !wiredMKIsoBool (mk27Wired 0) (mk27Wired 18) k) = true := by
  decide

private theorem wiredMKIsoBool_23_25_false :
    (List.finRange 96).all (fun k ↦ !wiredMKIsoBool (mk27Wired 23) (mk27Wired 25) k) = true := by
  decide

/-- The $27$ single-vertex Möbius–Kantor complexes $V_1, \ldots, V_{27}$ are pairwise
non-isomorphic. -/
theorem pairwise_non_iso_mk27 :
    ∀ i j : Fin 27, Nonempty (PolygonalComplexIso (mk27Complex i) (mk27Complex j)) → i = j := by
  intro i j ⟨iso⟩
  by_contra hne
  have hchk := List.all_eq_true.mp
    (List.all_eq_true.mp mk27Invariants_distinct_except i (List.mem_finRange i)) j
    (List.mem_finRange j)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    getD_mk27InvariantsList] at hchk
  have noIso : ∀ {a b : Fin 27},
      (List.finRange 96).all (fun k ↦ !wiredMKIsoBool (mk27Wired a) (mk27Wired b) k) = true →
      PolygonalComplexIso (mk27Complex a) (mk27Complex b) → False := fun hall h_iso ↦ by
    obtain ⟨k, hk⟩ := wiredMKIsoBool_of_polygonalComplexIso h_iso
    have hf := List.all_eq_true.mp hall k (List.mem_finRange k)
    simp [hk] at hf
  rcases hchk with ((hij | ((⟨hi0, hj18⟩ | ⟨hi18, hj0⟩) | ⟨hi23, hj25⟩) | ⟨hi25, hj23⟩) | hneq)
  · exact hne hij
  · obtain rfl : i = 0 := Fin.ext hi0; obtain rfl : j = 18 := Fin.ext hj18
    exact noIso wiredMKIsoBool_0_18_false iso
  · obtain rfl : i = 18 := Fin.ext hi18; obtain rfl : j = 0 := Fin.ext hj0
    exact noIso wiredMKIsoBool_0_18_false iso.symm
  · obtain rfl : i = 23 := Fin.ext hi23; obtain rfl : j = 25 := Fin.ext hj25
    exact noIso wiredMKIsoBool_23_25_false iso
  · obtain rfl : i = 25 := Fin.ext hi25; obtain rfl : j = 23 := Fin.ext hj23
    exact noIso wiredMKIsoBool_23_25_false iso.symm
  · exact hneq (mkWiredInvariant_eq_of_iso iso)

end NonIsomorphism

end Papers.arxiv_2502_16308

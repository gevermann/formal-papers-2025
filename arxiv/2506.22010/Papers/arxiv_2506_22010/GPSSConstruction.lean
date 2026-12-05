module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Fedor V. Fomin, Petr A.
   Golovach, Laure Morelle, "Fault-Tolerant Matroid Bases", arXiv:2506.22010,
   https://arxiv.org/abs/2506.22010. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.CNF.ModelCount

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Position Subset Selection (`GPSS`): Greedy Integer-Point Construction

This module defines rational **General Position Subset Selection** (`GPSS`) and constructs the
greedy integer-point placement reduction `gpssReduction` from `ExactThreeSAT` (Froese et al., 2017),
used in the proof of Theorem 2 (`thm:hard-r`) of Matthias Bentert, Fedor V. Fomin, Petr A.
Golovach, and Laure Morelle, *Fault-Tolerant Matroid Bases* (`arXiv:2506.22010`).

## Main definitions

- `CollinearRat`, `InGeneralPosition`: planar collinearity and general-position predicates over `ℚ`.
- `encGPSSInstance`, `GPSS`: binary encoding and decision problem for rational `GPSS`.
- `gpssReduction`: polynomial-time reduction `CNF ℕ → List (ℚ × ℚ) × ℕ` from `ExactThreeSAT`.

## Main results

- `foldl_gpssStep_spec`: exact collinearity and coordinate magnitude bounds for valid operation
  lists.
- `opsValid2_buildGPSSOps`: validity of the 3-SAT gadget operation sequence `buildGPSSOps`.
-/

public section

open Set Function Cslib.Logic.PL Turing.MultiTapeTM

namespace Papers.arxiv_2506_22010

section GPSSDefs

/-- Three rational points in the Euclidean plane are collinear iff their cross product vanishes. -/
@[expose] def CollinearRat (a b c : ℚ × ℚ) : Prop :=
  (b.1 - a.1) * (c.2 - a.2) = (b.2 - a.2) * (c.1 - a.1)

/-- Cross-product characterization of `CollinearRat`. -/
theorem collinearRat_iff (a b c : ℚ × ℚ) :
    CollinearRat a b c ↔ (b.1 - a.1) * (c.2 - a.2) = (b.2 - a.2) * (c.1 - a.1) :=
  Iff.rfl

/-- A set of rational planar points is in general position iff no three distinct points are
collinear. -/
@[expose] def InGeneralPosition (Q : Set (ℚ × ℚ)) : Prop :=
  ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, a ≠ b → a ≠ c → b ≠ c → ¬ CollinearRat a b c

/-- Binary encoding of a `GPSS` instance `(P, p)`. -/
abbrev encGPSSInstance : List (ℚ × ℚ) × ℕ ↪ List Bool :=
  encPair (encList (encPair encRat encRat)) encNat

/-- **General Position Subset Selection** (`GPSS`) over `ℚ`: given a list `P` of rational planar
points and a target integer `p ≥ 1`, decide whether `P` contains a subset of at least `p` distinct
points in general position. -/
@[expose] def GPSS : Set (List (ℚ × ℚ) × ℕ) :=
  {I | 1 ≤ I.2 ∧ ∃ Q : Finset (ℚ × ℚ), (∀ q ∈ Q, q ∈ I.1) ∧ I.2 ≤ Q.card ∧
    InGeneralPosition (Q : Set (ℚ × ℚ))}

theorem mem_GPSS_iff (I : List (ℚ × ℚ) × ℕ) :
    I ∈ GPSS ↔ 1 ≤ I.2 ∧ ∃ Q : Finset (ℚ × ℚ), (∀ q ∈ Q, q ∈ I.1) ∧ I.2 ≤ Q.card ∧
      InGeneralPosition (Q : Set (ℚ × ℚ)) := Iff.rfl

/-- Integer-coordinate planar collinearity. -/
@[expose] def CollinearInt (a b c : ℤ × ℤ) : Prop :=
  (b.1 - a.1) * (c.2 - a.2) = (b.2 - a.2) * (c.1 - a.1)

/-- Boolean test for integer-coordinate planar collinearity. -/
@[expose] def collinearIntBool (a b c : ℤ × ℤ) : Bool :=
  (b.1 - a.1) * (c.2 - a.2) == (b.2 - a.2) * (c.1 - a.1)

/-- Formula for `collinearIntBool`. -/
theorem collinearIntBool_eq (a b c : ℤ × ℤ) :
    collinearIntBool a b c = ((b.1 - a.1) * (c.2 - a.2) == (b.2 - a.2) * (c.1 - a.1)) :=
  rfl

theorem collinearIntBool_eq_true (a b c : ℤ × ℤ) :
    collinearIntBool a b c = true ↔ CollinearInt a b c := by
  simp [collinearIntBool, CollinearInt]

theorem collinearRat_intCast (a b c : ℤ × ℤ) :
    CollinearRat ((a.1 : ℚ), (a.2 : ℚ)) ((b.1 : ℚ), (b.2 : ℚ)) ((c.1 : ℚ), (c.2 : ℚ)) ↔
      CollinearInt a b c := by
  unfold CollinearRat CollinearInt
  dsimp only
  exact_mod_cast Iff.rfl

theorem collinearInt_comm12 {a b c : ℤ × ℤ} :
    CollinearInt a b c ↔ CollinearInt b a c := by
  unfold CollinearInt; constructor <;> intro h <;> linarith

theorem collinearInt_comm23 {a b c : ℤ × ℤ} :
    CollinearInt a b c ↔ CollinearInt a c b := by
  unfold CollinearInt; constructor <;> intro h <;> linarith

theorem collinearInt_comm13 {a b c : ℤ × ℤ} :
    CollinearInt a b c ↔ CollinearInt c b a := by
  unfold CollinearInt; constructor <;> intro h <;> linarith

private theorem collinearInt_line_trans {a b u v x y : ℤ × ℤ}
    (hab : a ≠ b) (huv : u ≠ v) (hxy : x ≠ y)
    (hau : CollinearInt a b u) (hav : CollinearInt a b v)
    (hxu : CollinearInt x y u) (hxv : CollinearInt x y v) :
    CollinearInt a b x ∧ CollinearInt a b y := by
  unfold CollinearInt at *
  have hdv : (b.1 - a.1) * (v.2 - u.2) = (b.2 - a.2) * (v.1 - u.1) := by linarith
  have hdv' : (y.1 - x.1) * (v.2 - u.2) = (y.2 - x.2) * (v.1 - u.1) := by linarith
  have hpar : (b.1 - a.1) * (y.2 - x.2) = (b.2 - a.2) * (y.1 - x.1) := by
    by_cases h1 : v.1 - u.1 = 0
    · have h2 : v.2 - u.2 ≠ 0 := fun h2 ↦ huv (Prod.ext (by omega) (by omega))
      have hb1 : b.1 - a.1 = 0 := by
        have : (b.1 - a.1) * (v.2 - u.2) = 0 := by rw [hdv, h1, mul_zero]
        exact (mul_eq_zero.mp this).resolve_right h2
      have hy1 : y.1 - x.1 = 0 := by
        have : (y.1 - x.1) * (v.2 - u.2) = 0 := by rw [hdv', h1, mul_zero]
        exact (mul_eq_zero.mp this).resolve_right h2
      rw [hb1, hy1, zero_mul, mul_zero]
    · have hm : ((b.1 - a.1) * (y.2 - x.2) - (b.2 - a.2) * (y.1 - x.1)) * (v.1 - u.1) = 0 := by
        calc ((b.1 - a.1) * (y.2 - x.2) - (b.2 - a.2) * (y.1 - x.1)) * (v.1 - u.1)
            = (b.1 - a.1) * ((y.2 - x.2) * (v.1 - u.1)) -
              (y.1 - x.1) * ((b.2 - a.2) * (v.1 - u.1)) := by ring
          _ = (b.1 - a.1) * ((y.1 - x.1) * (v.2 - u.2)) -
              (y.1 - x.1) * ((b.1 - a.1) * (v.2 - u.2)) := by rw [← hdv', ← hdv]
          _ = 0 := by ring
      linarith [(mul_eq_zero.mp hm).resolve_right h1]
  have hbx : (b.1 - a.1) * (x.2 - a.2) = (b.2 - a.2) * (x.1 - a.1) := by
    by_cases hy1 : y.1 - x.1 = 0
    · have hy2 : y.2 - x.2 ≠ 0 := fun h2 ↦ hxy (Prod.ext (by omega) (by omega))
      have hb1 : b.1 - a.1 = 0 := by
        have : (b.1 - a.1) * (y.2 - x.2) = 0 := by rw [hpar, hy1, mul_zero]
        exact (mul_eq_zero.mp this).resolve_right hy2
      have hux : u.1 - x.1 = 0 := by
        have : (y.2 - x.2) * (u.1 - x.1) = 0 := by rw [← hxu, hy1, zero_mul]
        exact (mul_eq_zero.mp this).resolve_left hy2
      have hba2 : b.2 - a.2 ≠ 0 := fun h2 ↦ hab (Prod.ext (by omega) (by omega))
      have hua : u.1 - a.1 = 0 := by
        have : (b.2 - a.2) * (u.1 - a.1) = 0 := by rw [← hau, hb1, zero_mul]
        exact (mul_eq_zero.mp this).resolve_left hba2
      have hxa : x.1 - a.1 = 0 := by omega
      rw [hb1, hxa, zero_mul, mul_zero]
    · have hm : ((b.1 - a.1) * (x.2 - a.2) - (b.2 - a.2) * (x.1 - a.1)) * (y.1 - x.1) = 0 := by
        have hstep : (b.1 - a.1) * (u.2 - x.2) * (y.1 - x.1) =
            (b.2 - a.2) * (u.1 - x.1) * (y.1 - x.1) := by
          calc (b.1 - a.1) * (u.2 - x.2) * (y.1 - x.1)
              = (b.1 - a.1) * ((y.1 - x.1) * (u.2 - x.2)) := by ring
            _ = (b.1 - a.1) * ((y.2 - x.2) * (u.1 - x.1)) := by rw [hxu]
            _ = ((b.1 - a.1) * (y.2 - x.2)) * (u.1 - x.1) := by ring
            _ = ((b.2 - a.2) * (y.1 - x.1)) * (u.1 - x.1) := by rw [hpar]
            _ = (b.2 - a.2) * (u.1 - x.1) * (y.1 - x.1) := by ring
        calc ((b.1 - a.1) * (x.2 - a.2) - (b.2 - a.2) * (x.1 - a.1)) * (y.1 - x.1)
            = ((b.1 - a.1) * (u.2 - a.2) - (b.2 - a.2) * (u.1 - a.1)) * (y.1 - x.1) -
              ((b.1 - a.1) * (u.2 - x.2) * (y.1 - x.1) -
               (b.2 - a.2) * (u.1 - x.1) * (y.1 - x.1)) := by ring
          _ = 0 := by rw [hau, hstep]; ring
      linarith [(mul_eq_zero.mp hm).resolve_right hy1]
  exact ⟨hbx, by linarith⟩

/-- Helper: a finite set with no three pairwise distinct elements has cardinality at most `2`. -/
private theorem card_le_two_of_forall_three {α : Type*} {s : Finset α}
    (h : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a = b ∨ a = c ∨ b = c) : s.card ≤ 2 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · have h1 : (s.erase a).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun b hb c hc ↦ ?_
      obtain ⟨hba, hbs⟩ := Finset.mem_erase.mp hb
      obtain ⟨hca, hcs⟩ := Finset.mem_erase.mp hc
      rcases h a ha b hbs c hcs with rfl | rfl | hbc
      · exact absurd rfl hba
      · exact absurd rfl hca
      · exact hbc
    have := Finset.card_erase_add_one ha
    omega

/-- At most 2 integer abscissas `t` place `(t, t^2)` on the line through two distinct points. -/
private theorem parabola_collinear_card_le_two (x y : ℤ × ℤ) (hxy : x ≠ y) (M : ℕ)
    [DecidablePred fun t : ℕ ↦ CollinearInt x y ((t : ℤ), (t : ℤ) * (t : ℤ))] :
    ((Finset.range M).filter fun t : ℕ ↦ CollinearInt x y ((t : ℤ), (t : ℤ) * (t : ℤ))).card ≤
      2 := by
  refine card_le_two_of_forall_three fun a ha b hb c hc ↦ ?_
  have ha' : CollinearInt x y ((a : ℤ), (a : ℤ) * (a : ℤ)) := (Finset.mem_filter.mp ha).2
  have hb' : CollinearInt x y ((b : ℤ), (b : ℤ) * (b : ℤ)) := (Finset.mem_filter.mp hb).2
  have hc' : CollinearInt x y ((c : ℤ), (c : ℤ) * (c : ℤ)) := (Finset.mem_filter.mp hc).2
  unfold CollinearInt at ha' hb' hc'
  by_contra hne
  push Not at hne
  obtain ⟨hab, hac, hbc⟩ := hne
  have habZ : (b : ℤ) - (a : ℤ) ≠ 0 := by omega
  have hacZ : (c : ℤ) - (a : ℤ) ≠ 0 := by omega
  have hbcZ : (b : ℤ) - (c : ℤ) ≠ 0 := by omega
  have h1 : (y.1 - x.1) * ((b : ℤ) + (a : ℤ)) = y.2 - x.2 := by
    have hm : ((y.1 - x.1) * ((b : ℤ) + (a : ℤ)) - (y.2 - x.2)) * ((b : ℤ) - (a : ℤ)) = 0 := by
      linarith
    linarith [(mul_eq_zero.mp hm).resolve_right habZ]
  have h2 : (y.1 - x.1) * ((c : ℤ) + (a : ℤ)) = y.2 - x.2 := by
    have hm : ((y.1 - x.1) * ((c : ℤ) + (a : ℤ)) - (y.2 - x.2)) * ((c : ℤ) - (a : ℤ)) = 0 := by
      linarith
    linarith [(mul_eq_zero.mp hm).resolve_right hacZ]
  have hdx : y.1 - x.1 = 0 := by
    have hm : (y.1 - x.1) * ((b : ℤ) - (c : ℤ)) = 0 := by linarith
    exact (mul_eq_zero.mp hm).resolve_right hbcZ
  have hdy : y.2 - x.2 = 0 := by rw [hdx, zero_mul] at h1; exact h1.symm
  exact hxy (Prod.ext (by omega) (by omega))

/-- Test whether candidate integer point `z` avoids `pts` and every line through two distinct
points of `pts`. -/
@[expose] def isFreeCand (pts : List (ℤ × ℤ)) (z : ℤ × ℤ) : Bool :=
  !(pts.any fun x ↦ x == z) &&
  pts.all fun x ↦ pts.all fun y ↦ (x == y) || !collinearIntBool x y z

/-- Find the least `t ∈ [0, pts.length^2]` such that `(t, t^2)` is free relative to `pts`. -/
@[expose] def findFree (pts : List (ℤ × ℤ)) : ℤ × ℤ :=
  let t : ℕ := ((List.range (pts.length * pts.length + 1)).find? fun (t : ℕ) ↦
    isFreeCand pts ((t : ℤ), (t : ℤ) * (t : ℤ))).getD 0
  ((t : ℤ), (t : ℤ) * (t : ℤ))

/-- Test whether candidate `z` avoids `pts` and every line through two distinct points of `pts`
other than `{a, b}`. -/
@[expose] def isOnLineCand (pts : List (ℤ × ℤ)) (a b z : ℤ × ℤ) : Bool :=
  !(pts.any fun x ↦ x == z) &&
  pts.all fun x ↦ pts.all fun y ↦
    (x == y) || ((x == a && y == b) || (x == b && y == a)) || !collinearIntBool x y z

/-- Point `a + (t + 2) * (b - a)` on the line through `a` and `b`. -/
@[expose] def linePt (a b : ℤ × ℤ) (t : ℕ) : ℤ × ℤ :=
  let s : ℤ := ((t + 2 : ℕ) : ℤ)
  (a.1 + s * (b.1 - a.1), a.2 + s * (b.2 - a.2))

/-- Find the least `t ∈ [0, pts.length^2]` such that `linePt a b t` avoids `pts` and all lines
in `pts` other than `(a, b)`. -/
@[expose] def findOnLine (pts : List (ℤ × ℤ)) (a b : ℤ × ℤ) : ℤ × ℤ :=
  let t := ((List.range (pts.length * pts.length + 1)).find? fun t ↦
    isOnLineCand pts a b (linePt a b t)).getD 0
  linePt a b t

/-- Coordinate magnitude bound sufficient for depth-2 greedy placement on `N` points. -/
@[expose] def coordBound (N : ℕ) : ℕ :=
  (2 * N * N + 5) * (2 * N * N + 5) * ((N + 1) * (N + 1) * (N + 1) * (N + 1))

/-- Clamp an integer point to `[-B, B]^2` (no-op on all reachable states; ensures unconditional
per-step encoding-length growth for `foldlWith_of_bounded_growth`). -/
@[expose] def clampPt (B : ℕ) (z : ℤ × ℤ) : ℤ × ℤ :=
  if decide (z.1.natAbs ≤ B) && decide (z.2.natAbs ≤ B) then z else (0, 0)

/-- Single placement step: `op = (false, _)` adds a free parabola point; `op = (true, (ia, ib))`
adds a point on the line through `pts[ia]` and `pts[ib]`. -/
@[expose] def gpssStep (B : ℕ) (pts : List (ℤ × ℤ)) (op : Bool × (ℕ × ℕ)) : List (ℤ × ℤ) :=
  let raw :=
    if !op.1 then findFree pts
    else findOnLine pts (pts.getD op.2.1 (0, 0)) (pts.getD op.2.2 (0, 0))
  pts ++ [clampPt B raw]

/-- Evaluation formula for `isFreeCand`. -/
theorem isFreeCand_eq (pts : List (ℤ × ℤ)) (z : ℤ × ℤ) :
    isFreeCand pts z =
      (!(pts.any fun x ↦ x == z) &&
        pts.all fun x ↦ pts.all fun y ↦ (x == y) || !collinearIntBool x y z) :=
  rfl

/-- Evaluation formula for `findFree`. -/
theorem findFree_eq (pts : List (ℤ × ℤ)) :
    findFree pts =
      let t : ℕ := ((List.range (pts.length * pts.length + 1)).find? fun (t : ℕ) ↦
        isFreeCand pts ((t : ℤ), (t : ℤ) * (t : ℤ))).getD 0
      ((t : ℤ), (t : ℤ) * (t : ℤ)) :=
  rfl

/-- Evaluation formula for `isOnLineCand`. -/
theorem isOnLineCand_eq (pts : List (ℤ × ℤ)) (a b z : ℤ × ℤ) :
    isOnLineCand pts a b z =
      (!(pts.any fun x ↦ x == z) &&
        pts.all fun x ↦ pts.all fun y ↦
          (x == y) || ((x == a && y == b) || (x == b && y == a)) || !collinearIntBool x y z) :=
  rfl

/-- Evaluation formula for `linePt`. -/
theorem linePt_eq (a b : ℤ × ℤ) (t : ℕ) :
    linePt a b t =
      (a.1 + ((t + 2 : ℕ) : ℤ) * (b.1 - a.1), a.2 + ((t + 2 : ℕ) : ℤ) * (b.2 - a.2)) :=
  rfl

/-- Evaluation formula for `findOnLine`. -/
theorem findOnLine_eq (pts : List (ℤ × ℤ)) (a b : ℤ × ℤ) :
    findOnLine pts a b =
      let t := ((List.range (pts.length * pts.length + 1)).find? fun t ↦
        isOnLineCand pts a b (linePt a b t)).getD 0
      linePt a b t :=
  rfl

/-- Evaluation formula for `coordBound`. -/
theorem coordBound_eq (N : ℕ) :
    coordBound N = (2 * N * N + 5) * (2 * N * N + 5) * ((N + 1) * (N + 1) * (N + 1) * (N + 1)) :=
  rfl

/-- Evaluation formula for `clampPt`. -/
theorem clampPt_eq (B : ℕ) (z : ℤ × ℤ) :
    clampPt B z =
      if decide (z.1.natAbs ≤ B) && decide (z.2.natAbs ≤ B) then z else (0, 0) :=
  rfl

/-- Coordinate bound guaranteed by `clampPt`. -/
theorem clampPt_natAbs_le (B : ℕ) (z : ℤ × ℤ) :
    (clampPt B z).1.natAbs ≤ B ∧ (clampPt B z).2.natAbs ≤ B := by
  unfold clampPt
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h
  · simp

/-- Evaluation formula for `gpssStep`. -/
theorem gpssStep_eq (B : ℕ) (pts : List (ℤ × ℤ)) (op : Bool × (ℕ × ℕ)) :
    gpssStep B pts op =
      pts ++ [clampPt B (if !op.1 then findFree pts
        else findOnLine pts (pts.getD op.2.1 (0, 0)) (pts.getD op.2.2 (0, 0)))] :=
  rfl

/-- Specification of `findFree`: the returned point avoids `pts`, avoids all lines through two
distinct points of `pts`, and has coordinates bounded by `pts.length^4`. -/
private theorem findFree_spec (pts : List (ℤ × ℤ)) :
    let z := findFree pts
    z ∉ pts ∧ (∀ x ∈ pts, ∀ y ∈ pts, x ≠ y → ¬ CollinearInt x y z) ∧
      z.1.natAbs ≤ pts.length * pts.length ∧
      z.2.natAbs ≤ pts.length * pts.length * (pts.length * pts.length) := by
  classical
  let L := pts.length
  let R := Finset.range (L * L + 1)
  let badMem : Finset ℕ := (Finset.range L).biUnion fun i ↦
    R.filter fun (t : ℕ) ↦ ((t : ℤ), (t : ℤ) * (t : ℤ)) = pts.getD i (0, 0)
  let pairs : Finset (ℕ × ℕ) := (Finset.range L ×ˢ Finset.range L).filter fun p ↦ p.1 < p.2
  let badLine : Finset ℕ := pairs.biUnion fun p ↦
    R.filter fun (t : ℕ) ↦ pts.getD p.1 (0, 0) ≠ pts.getD p.2 (0, 0) ∧
      CollinearInt (pts.getD p.1 (0, 0)) (pts.getD p.2 (0, 0)) ((t : ℤ), (t : ℤ) * (t : ℤ))
  have hbadMem : badMem.card ≤ L := by
    calc badMem.card
        ≤ ∑ i ∈ Finset.range L,
            (R.filter fun (t : ℕ) ↦ ((t : ℤ), (t : ℤ) * (t : ℤ)) = pts.getD i (0, 0)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range L, 1 := Finset.sum_le_sum fun i _ ↦ Finset.card_le_one.mpr
          fun a ha b hb ↦ by
            have ha' := congrArg Prod.fst (Finset.mem_filter.mp ha).2
            have hb' := congrArg Prod.fst (Finset.mem_filter.mp hb).2
            omega
      _ = L := by simp
  have hpairs_card : 2 * pairs.card ≤ L * (L - 1) := by
    have hdisj : Disjoint pairs (pairs.image Prod.swap) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      obtain ⟨⟨c, d⟩, hcd, heq⟩ := Finset.mem_image.mp h2
      simp only [pairs, Finset.mem_filter, Finset.mem_product] at h1 hcd
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      omega
    have hsub : pairs ∪ pairs.image Prod.swap ⊆
        (Finset.range L ×ˢ Finset.range L).filter fun p ↦ p.1 ≠ p.2 := by
      refine Finset.union_subset ?_ ?_
      · intro ⟨a, b⟩ h
        simp only [pairs, Finset.mem_filter, Finset.mem_product] at h ⊢
        exact ⟨h.1, by omega⟩
      · intro p h
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp h
        simp only [pairs, Finset.mem_filter, Finset.mem_product, Prod.swap] at hab ⊢
        exact ⟨⟨hab.1.2, hab.1.1⟩, by omega⟩
    have hcard_ne : ((Finset.range L ×ˢ Finset.range L).filter fun p ↦ p.1 ≠ p.2).card =
        L * (L - 1) := by
      have hdiag : ((Finset.range L ×ˢ Finset.range L).filter fun p ↦ p.1 = p.2).card = L := by
        have heq : (Finset.range L ×ˢ Finset.range L).filter (fun p ↦ p.1 = p.2) =
            (Finset.range L).image fun i ↦ (i, i) := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
          exact ⟨fun ⟨⟨ha, _⟩, h⟩ ↦ ⟨a, ha, rfl, h⟩,
            fun ⟨i, hi, h1, h2⟩ ↦ ⟨⟨h1 ▸ hi, h2 ▸ hi⟩, h1.symm.trans h2⟩⟩
        rw [heq, Finset.card_image_of_injective _ fun a b h ↦ (Prod.mk.inj h).1,
          Finset.card_range]
      have hsum := Finset.card_filter_add_card_filter_not (s := Finset.range L ×ˢ Finset.range L)
        (fun p : ℕ × ℕ ↦ p.1 = p.2)
      simp only [Finset.card_product, Finset.card_range, ne_eq] at hsum ⊢
      have hmul : L * (L - 1) + L = L * L := by
        cases L with
        | zero => simp
        | succ m => simp; ring
      omega
    have hcard_u : (pairs ∪ pairs.image Prod.swap).card = 2 * pairs.card := by
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Prod.swap_injective]
      omega
    exact hcard_u ▸ (Finset.card_le_card hsub).trans hcard_ne.le
  have hbadLine : badLine.card ≤ 2 * pairs.card := by
    calc badLine.card
        ≤ ∑ p ∈ pairs, (R.filter fun (t : ℕ) ↦ pts.getD p.1 (0, 0) ≠ pts.getD p.2 (0, 0) ∧
            CollinearInt (pts.getD p.1 (0, 0)) (pts.getD p.2 (0, 0))
              ((t : ℤ), (t : ℤ) * (t : ℤ))).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ pairs, 2 := Finset.sum_le_sum fun p _ ↦ by
          by_cases hne : pts.getD p.1 (0, 0) ≠ pts.getD p.2 (0, 0)
          · refine (Finset.card_le_card fun t ht ↦ ?_).trans
              (parabola_collinear_card_le_two _ _ hne (L * L + 1))
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2.2⟩
          · simp only [hne, false_and, Finset.filter_false, Finset.card_empty, Nat.zero_le]
      _ = 2 * pairs.card := by simp [Nat.mul_comm]
  have htot : (badMem ∪ badLine).card < R.card := by
    have h1 : (badMem ∪ badLine).card ≤ L * L := by
      have hmul : L + L * (L - 1) = L * L := by
        cases L with
        | zero => simp
        | succ m => simp; ring
      calc (badMem ∪ badLine).card ≤ badMem.card + badLine.card := Finset.card_union_le _ _
        _ ≤ L + 2 * pairs.card := Nat.add_le_add hbadMem hbadLine
        _ ≤ L + L * (L - 1) := Nat.add_le_add_left hpairs_card _
        _ = L * L := hmul
    rw [Finset.card_range]
    omega
  have hex : ∃ t ∈ R, t ∉ badMem ∪ badLine := by
    by_contra hall
    push Not at hall
    have := Finset.card_le_card (s := R) (t := badMem ∪ badLine) hall
    omega
  obtain ⟨t₀, ht₀R, ht₀good⟩ := hex
  have hgood_bool : isFreeCand pts ((t₀ : ℤ), (t₀ : ℤ) * (t₀ : ℤ)) = true := by
    unfold isFreeCand
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.all_eq_true,
      Bool.or_eq_true, beq_iff_eq]
    refine ⟨fun x hx heq ↦ ?_, fun x hx y hy ↦ ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      refine ht₀good (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi,
        Finset.mem_filter.mpr ⟨ht₀R, ?_⟩⟩))
      rw [List.getD_eq_getElem _ _ hi]
      exact heq.symm
    · by_cases hxy : x = y
      · exact Or.inl hxy
      · refine Or.inr ?_
        rw [Bool.eq_false_iff]
        intro hcol
        have hcol' : CollinearInt x y ((t₀ : ℤ), (t₀ : ℤ) * (t₀ : ℤ)) :=
          (collinearIntBool_eq_true _ _ _).mp hcol
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
        have hij : i ≠ j := fun h ↦ hxy (by subst h; rfl)
        rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
        · refine ht₀good (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨(i, j), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩, hlt⟩,
              Finset.mem_filter.mpr ⟨ht₀R, ?_, ?_⟩⟩))
          · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]; exact hxy
          · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]; exact hcol'
        · refine ht₀good (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨(j, i), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj, Finset.mem_range.mpr hi⟩, hgt⟩,
              Finset.mem_filter.mpr ⟨ht₀R, ?_, ?_⟩⟩))
          · rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hi]; exact Ne.symm hxy
          · rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hi]
            exact collinearInt_comm12.mp hcol'
  have hfind_isSome : ((List.range (L * L + 1)).find? fun (t : ℕ) ↦
      isFreeCand pts ((t : ℤ), (t : ℤ) * (t : ℤ))).isSome = true :=
    List.find?_isSome.mpr ⟨t₀, List.mem_range.mpr (Finset.mem_range.mp ht₀R), hgood_bool⟩
  obtain ⟨t, ht_eq⟩ := Option.isSome_iff_exists.mp hfind_isSome
  have ht_mem : t ∈ List.range (L * L + 1) := List.mem_of_find?_eq_some ht_eq
  have ht_sat : isFreeCand pts ((t : ℤ), (t : ℤ) * (t : ℤ)) = true :=
    List.find?_some (p := fun t : ℕ ↦ isFreeCand pts ((t : ℤ), (t : ℤ) * (t : ℤ))) ht_eq
  have ht_le : t ≤ L * L := Nat.lt_succ_iff.mp (List.mem_range.mp ht_mem)
  have hres : findFree pts = ((t : ℤ), (t : ℤ) * (t : ℤ)) := by
    have ht_eq' : ((List.range (pts.length * pts.length + 1)).find? fun (t : ℕ) ↦
        isFreeCand pts ((t : ℤ), (t : ℤ) * (t : ℤ))) = some t := ht_eq
    unfold findFree
    simp only [ht_eq', Option.getD_some]
  rw [hres]
  unfold isFreeCand at ht_sat
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq] at ht_sat
  refine ⟨fun hmem ↦ ht_sat.1 _ hmem rfl, fun x hx y hy hxy hcol ↦ ?_, ?_, ?_⟩
  · rcases ht_sat.2 x hx y hy with h | h
    · exact hxy h
    · rw [collinearIntBool_eq_true x y _ |>.mpr hcol] at h
      simp at h
  · simpa using ht_le
  · have : ((t : ℤ) * (t : ℤ)).natAbs = t * t := by exact_mod_cast Int.natAbs_mul (t : ℤ) (t : ℤ)
    rw [this]
    exact Nat.mul_le_mul ht_le ht_le

/-- Specification of `findOnLine`: assuming `a, b ∈ pts` are distinct and no other point in `pts`
lies on line `(a, b)`, `findOnLine pts a b` returns a fresh point on line `(a, b)` that is
collinear with no other pair in `pts` and satisfies an explicit coordinate magnitude bound. -/
private theorem findOnLine_spec (pts : List (ℤ × ℤ)) {a b : ℤ × ℤ}
    (hab : a ≠ b) (honly : ∀ x ∈ pts, x ≠ a → x ≠ b → ¬ CollinearInt a b x) :
    let z := findOnLine pts a b
    z ∉ pts ∧ CollinearInt a b z ∧
      (∀ x ∈ pts, ∀ y ∈ pts, x ≠ y →
        ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) → ¬ CollinearInt x y z) ∧
      ∃ t ≤ pts.length * pts.length, z = linePt a b t := by
  classical
  let L := pts.length
  let R := Finset.range (L * L + 1)
  let pairs : Finset (ℕ × ℕ) := (Finset.range L ×ˢ Finset.range L).filter fun p ↦ p.1 < p.2
  let badLine : Finset ℕ := pairs.biUnion fun p ↦
    R.filter fun t ↦
      let x := pts.getD p.1 (0, 0); let y := pts.getD p.2 (0, 0)
      x ≠ y ∧ ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∧ CollinearInt x y (linePt a b t)
  have hline_col : ∀ t : ℕ, CollinearInt a b (linePt a b t) := fun t ↦ by
    unfold CollinearInt linePt; dsimp only; ring
  have hline_inj : Function.Injective (linePt a b) := fun t₁ t₂ h ↦ by
    unfold linePt at h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    by_contra hne
    have hsne : ((t₁ + 2 : ℕ) : ℤ) - ((t₂ + 2 : ℕ) : ℤ) ≠ 0 := by omega
    have hdx : b.1 - a.1 = 0 := by
      have : (((t₁ + 2 : ℕ) : ℤ) - ((t₂ + 2 : ℕ) : ℤ)) * (b.1 - a.1) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hsne
    have hdy : b.2 - a.2 = 0 := by
      have : (((t₁ + 2 : ℕ) : ℤ) - ((t₂ + 2 : ℕ) : ℤ)) * (b.2 - a.2) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hsne
    exact hab (Prod.ext (by omega) (by omega))
  have hline_notMem : ∀ t : ℕ, linePt a b t ∉ pts := fun t hmem ↦ by
    have hnea : linePt a b t ≠ a := fun h ↦ by
      unfold linePt at h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      have hspos : ((t + 2 : ℕ) : ℤ) ≠ 0 := by omega
      have hdx : b.1 - a.1 = 0 := (mul_eq_zero.mp (by linarith :
        ((t + 2 : ℕ) : ℤ) * (b.1 - a.1) = 0)).resolve_left hspos
      have hdy : b.2 - a.2 = 0 := (mul_eq_zero.mp (by linarith :
        ((t + 2 : ℕ) : ℤ) * (b.2 - a.2) = 0)).resolve_left hspos
      exact hab (Prod.ext (by omega) (by omega))
    have hneb : linePt a b t ≠ b := fun h ↦ by
      unfold linePt at h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      have hspos : ((t + 2 : ℕ) : ℤ) - 1 ≠ 0 := by omega
      have hdx : b.1 - a.1 = 0 := (mul_eq_zero.mp (by linarith :
        (((t + 2 : ℕ) : ℤ) - 1) * (b.1 - a.1) = 0)).resolve_left hspos
      have hdy : b.2 - a.2 = 0 := (mul_eq_zero.mp (by linarith :
        (((t + 2 : ℕ) : ℤ) - 1) * (b.2 - a.2) = 0)).resolve_left hspos
      exact hab (Prod.ext (by omega) (by omega))
    exact honly _ hmem hnea hneb (hline_col t)
  have hbad_le : badLine.card ≤ L * L := by
    have hpair_le : pairs.card ≤ L * L := by
      calc pairs.card ≤ (Finset.range L ×ˢ Finset.range L).card := Finset.card_filter_le _ _
        _ = L * L := by simp
    calc badLine.card
        ≤ ∑ p ∈ pairs, (R.filter fun t ↦
            let x := pts.getD p.1 (0, 0); let y := pts.getD p.2 (0, 0)
            x ≠ y ∧ ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∧ CollinearInt x y (linePt a b t)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ pairs, 1 := Finset.sum_le_sum fun p hp ↦ by
          refine Finset.card_le_one.mpr fun t₁ ht₁ t₂ ht₂ ↦ ?_
          obtain ⟨_, hxy, hnotab, hcol1⟩ := Finset.mem_filter.mp ht₁
          obtain ⟨_, _, _, hcol2⟩ := Finset.mem_filter.mp ht₂
          by_contra hne
          have hp1 : p.1 < L :=
            Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
          have hp2 : p.2 < L :=
            Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
          have hxmem : pts.getD p.1 (0, 0) ∈ pts := by
            rw [List.getD_eq_getElem _ _ hp1]; exact List.getElem_mem hp1
          have hymem : pts.getD p.2 (0, 0) ∈ pts := by
            rw [List.getD_eq_getElem _ _ hp2]; exact List.getElem_mem hp2
          have hboth := collinearInt_line_trans hab (fun h ↦ hne (hline_inj h)) hxy
            (hline_col t₁) (hline_col t₂) hcol1 hcol2
          have hx_ab : pts.getD p.1 (0, 0) = a ∨ pts.getD p.1 (0, 0) = b := by
            by_contra h; push Not at h; exact honly _ hxmem h.1 h.2 hboth.1
          have hy_ab : pts.getD p.2 (0, 0) = a ∨ pts.getD p.2 (0, 0) = b := by
            by_contra h; push Not at h; exact honly _ hymem h.1 h.2 hboth.2
          rcases hx_ab with hx | hx <;> rcases hy_ab with hy | hy
          · exact hxy (hx.trans hy.symm)
          · exact hnotab (Or.inl ⟨hx, hy⟩)
          · exact hnotab (Or.inr ⟨hx, hy⟩)
          · exact hxy (hx.trans hy.symm)
      _ = pairs.card := by simp
      _ ≤ L * L := hpair_le
  have hex : ∃ t ∈ R, t ∉ badLine := by
    by_contra hall
    push Not at hall
    have hle := Finset.card_le_card (s := R) (t := badLine) hall
    rw [Finset.card_range] at hle
    omega
  obtain ⟨t₀, ht₀R, ht₀good⟩ := hex
  have hgood_bool : isOnLineCand pts a b (linePt a b t₀) = true := by
    unfold isOnLineCand
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.all_eq_true,
      Bool.or_eq_true, beq_iff_eq]
    refine ⟨fun x hx heq ↦ hline_notMem t₀ (heq ▸ hx), fun x hx y hy ↦ ?_⟩
    by_cases hxy : x = y
    · exact Or.inl (Or.inl hxy)
    · by_cases hab' : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
      · exact Or.inl (Or.inr hab')
      · refine Or.inr ?_
        rw [Bool.eq_false_iff]
        intro hcol
        have hcol' : CollinearInt x y (linePt a b t₀) := (collinearIntBool_eq_true _ _ _).mp hcol
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
        have hij : i ≠ j := fun h ↦ hxy (by subst h; rfl)
        rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
        · refine ht₀good (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩, hlt⟩,
            Finset.mem_filter.mpr ⟨ht₀R, ?_, ?_, ?_⟩⟩)
          · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]; exact hxy
          · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]; exact hab'
          · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]; exact hcol'
        · refine ht₀good (Finset.mem_biUnion.mpr ⟨(j, i), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj, Finset.mem_range.mpr hi⟩, hgt⟩,
            Finset.mem_filter.mpr ⟨ht₀R, ?_, ?_, ?_⟩⟩)
          · rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hi]; exact Ne.symm hxy
          · rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hi]; tauto
          · rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hi]
            exact collinearInt_comm12.mp hcol'
  have hfind_isSome : ((List.range (L * L + 1)).find? fun t ↦
      isOnLineCand pts a b (linePt a b t)).isSome = true :=
    List.find?_isSome.mpr ⟨t₀, List.mem_range.mpr (Finset.mem_range.mp ht₀R), hgood_bool⟩
  obtain ⟨t, ht_eq⟩ := Option.isSome_iff_exists.mp hfind_isSome
  have ht_mem : t ∈ List.range (L * L + 1) := List.mem_of_find?_eq_some ht_eq
  have ht_sat : isOnLineCand pts a b (linePt a b t) = true :=
    List.find?_some (p := fun t : ℕ ↦ isOnLineCand pts a b (linePt a b t)) ht_eq
  have ht_le : t ≤ L * L := Nat.lt_succ_iff.mp (List.mem_range.mp ht_mem)
  have hres : findOnLine pts a b = linePt a b t := by
    unfold findOnLine; simp [L, ht_eq]
  rw [hres]
  unfold isOnLineCand at ht_sat
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq] at ht_sat
  refine ⟨hline_notMem t, hline_col t, fun x hx y hy hxy hnotab hcol ↦ ?_, t, ht_le, rfl⟩
  rcases ht_sat.2 x hx y hy with (h | h) | h
  · exact hxy h
  · exact hnotab h
  · rw [(collinearIntBool_eq_true x y _).mpr hcol] at h
    simp at h

/-- Coordinate bound for `linePt a b t` when `t ≤ N^2` and `|a|, |b| ≤ M`. -/
private theorem linePt_natAbs_le {a b : ℤ × ℤ} {t N M : ℕ}
    (ht : t ≤ N * N) (ha1 : a.1.natAbs ≤ M) (ha2 : a.2.natAbs ≤ M)
    (hb1 : b.1.natAbs ≤ M) (hb2 : b.2.natAbs ≤ M) :
    (linePt a b t).1.natAbs ≤ (2 * N * N + 5) * M ∧
      (linePt a b t).2.natAbs ≤ (2 * N * N + 5) * M := by
  unfold linePt
  dsimp only
  have h1 : (a.1 + ((t + 2 : ℕ) : ℤ) * (b.1 - a.1)).natAbs ≤ (2 * N * N + 5) * M := by
    have htri := Int.natAbs_add_le a.1 (((t + 2 : ℕ) : ℤ) * (b.1 - a.1))
    rw [Int.natAbs_mul, Int.natAbs_natCast] at htri
    have hsub : (b.1 - a.1).natAbs ≤ 2 * M := by
      have := Int.natAbs_sub_le b.1 a.1; omega
    have hmul : (t + 2) * (b.1 - a.1).natAbs ≤ (N * N + 2) * (2 * M) :=
      Nat.mul_le_mul (by omega) hsub
    have : M + (N * N + 2) * (2 * M) = (2 * N * N + 5) * M := by ring
    omega
  have h2 : (a.2 + ((t + 2 : ℕ) : ℤ) * (b.2 - a.2)).natAbs ≤ (2 * N * N + 5) * M := by
    have htri := Int.natAbs_add_le a.2 (((t + 2 : ℕ) : ℤ) * (b.2 - a.2))
    rw [Int.natAbs_mul, Int.natAbs_natCast] at htri
    have hsub : (b.2 - a.2).natAbs ≤ 2 * M := by
      have := Int.natAbs_sub_le b.2 a.2; omega
    have hmul : (t + 2) * (b.2 - a.2).natAbs ≤ (N * N + 2) * (2 * M) :=
      Nat.mul_le_mul (by omega) hsub
    have : M + (N * N + 2) * (2 * M) = (2 * N * N + 5) * M := by ring
    omega
  exact ⟨h1, h2⟩

/-- Length of `l.foldl (gpssStep B) acc`. -/
theorem length_foldl_gpssStep (B : ℕ) (acc : List (ℤ × ℤ)) (l : List (Bool × (ℕ × ℕ))) :
    (l.foldl (gpssStep B) acc).length = acc.length + l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons op tl ih =>
    rw [List.foldl_cons, ih]
    simp [gpssStep]
    omega

/-- Depth-≤-2 validity of a placement instruction list `ops`. -/
@[expose] def OpsValid2 (ops : List (Bool × (ℕ × ℕ))) : Prop :=
  ∀ r (hr : r < ops.length), ops[r].1 = true →
    let ia := ops[r].2.1; let ib := ops[r].2.2
    ia < r ∧ ib < r ∧ ia ≠ ib ∧
    (∀ r' (hr' : r' < r), ops[r'].1 = true →
      let ja := ops[r'].2.1; let jb := ops[r'].2.2
      ¬ ((ia = ja ∨ ia = jb ∨ ia = r') ∧ (ib = ja ∨ ib = jb ∨ ib = r'))) ∧
    (∀ s (hs : s < r), (s = ia ∨ s = ib) → ops[s].1 = true →
      (ops.getD ops[s].2.1 (false, (0, 0))).1 = false ∧
      (ops.getD ops[s].2.2 (false, (0, 0))).1 = false)

/-- Main invariant theorem for running `gpssStep (coordBound N)` over a valid depth-≤-2
instruction prefix: every placed point is distinct, coordinates stay within depth bounds (so
`clampPt` never fires), and the collinear triples are *exact*. -/
theorem foldl_gpssStep_spec (ops : List (Bool × (ℕ × ℕ))) (hval : OpsValid2 ops) :
    let N := ops.length
    let B := coordBound N
    ∀ k (hkN : k ≤ N),
      let pts := (ops.take k).foldl (gpssStep B) []
      pts.length = k ∧ pts.Nodup ∧
      (∀ i j r (hij : i < j) (hjr : j < r) (hr : r < k),
        CollinearInt (pts[i]'(by rw [length_foldl_gpssStep]; simp; omega))
          (pts[j]'(by rw [length_foldl_gpssStep]; simp; omega))
          (pts[r]'(by rw [length_foldl_gpssStep]; simp; omega)) ↔
          (ops[r]'(by omega)).1 = true ∧
          ((i = (ops[r]'(by omega)).2.1 ∧ j = (ops[r]'(by omega)).2.2) ∨
           (i = (ops[r]'(by omega)).2.2 ∧ j = (ops[r]'(by omega)).2.1))) ∧
      (∀ r (hr : r < k),
        let pt := pts[r]'(by rw [length_foldl_gpssStep]; simp; omega)
        let M0 := (N + 1) * (N + 1) * (N + 1) * (N + 1)
        let M1 := (2 * N * N + 5) * M0
        let M2 := (2 * N * N + 5) * M1
        ((ops[r]'(by omega)).1 = false → pt.1.natAbs ≤ M0 ∧ pt.2.natAbs ≤ M0) ∧
        ((ops[r]'(by omega)).1 = true →
          (ops.getD (ops[r]'(by omega)).2.1 (false, (0, 0))).1 = false →
          (ops.getD (ops[r]'(by omega)).2.2 (false, (0, 0))).1 = false →
          pt.1.natAbs ≤ M1 ∧ pt.2.natAbs ≤ M1) ∧
        (pt.1.natAbs ≤ M2 ∧ pt.2.natAbs ≤ M2)) := by
  intro N B k
  induction k with
  | zero =>
    intro _
    exact ⟨rfl, List.nodup_nil, fun _ _ _ _ _ hr ↦ absurd hr (Nat.not_lt_zero _),
      fun _ hr ↦ absurd hr (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hkN
    have hklt : k < N := hkN
    obtain ⟨hlen, hnd, hcol, hmag⟩ := ih (Nat.le_of_lt hklt)
    let pts := (ops.take k).foldl (gpssStep B) []
    have hpts_len : pts.length = k := hlen
    have htake : ops.take (k + 1) = ops.take k ++ [ops[k]'hklt] :=
      List.take_succ_eq_append_getElem hklt
    have hpts_succ : (ops.take (k + 1)).foldl (gpssStep B) [] =
        gpssStep B pts (ops[k]'hklt) := by
      rw [htake, List.foldl_append]; rfl
    let M0 := (N + 1) * (N + 1) * (N + 1) * (N + 1)
    let M1 := (2 * N * N + 5) * M0
    let M2 := (2 * N * N + 5) * M1
    have hM2_eq : M2 = B := by dsimp only [M2, M1, M0, B, coordBound]; ring
    have hM0_le_M1 : M0 ≤ M1 := Nat.le_mul_of_pos_left M0 (by omega)
    have hM1_le_M2 : M1 ≤ M2 := Nat.le_mul_of_pos_left M1 (by omega)
    have hM0_le_M2 : M0 ≤ M2 := hM0_le_M1.trans hM1_le_M2
    cases hop : (ops[k]'hklt).1 with
    | false =>
      have hz := findFree_spec pts
      have hNsq : pts.length * pts.length ≤ (N + 1) * (N + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hz1 : (findFree pts).1.natAbs ≤ M0 := by
        have : (N + 1) * (N + 1) ≤ M0 := by
          dsimp only [M0]
          have hpos : 1 ≤ (N + 1) * (N + 1) := by nlinarith
          calc (N + 1) * (N + 1) = (N + 1) * (N + 1) * 1 := (Nat.mul_one _).symm
            _ ≤ (N + 1) * (N + 1) * ((N + 1) * (N + 1)) := Nat.mul_le_mul_left _ hpos
            _ = (N + 1) * (N + 1) * (N + 1) * (N + 1) := by ring
        exact hz.2.2.1.trans (hNsq.trans this)
      have hz2 : (findFree pts).2.natAbs ≤ M0 := by
        have : pts.length * pts.length * (pts.length * pts.length) ≤ M0 := by
          dsimp only [M0]
          have h4 := Nat.mul_le_mul hNsq hNsq
          have heq : (N + 1) * (N + 1) * ((N + 1) * (N + 1)) =
              (N + 1) * (N + 1) * (N + 1) * (N + 1) := by ring
          omega
        exact hz.2.2.2.trans this
      have hclamp : clampPt B (findFree pts) = findFree pts := by
        unfold clampPt
        have h1 : (findFree pts).1.natAbs ≤ B := hM2_eq ▸ hz1.trans hM0_le_M2
        have h2 : (findFree pts).2.natAbs ≤ B := hM2_eq ▸ hz2.trans hM0_le_M2
        simp [h1, h2]
      have hstep_eq : (ops.take (k + 1)).foldl (gpssStep B) [] = pts ++ [findFree pts] := by
        rw [hpts_succ, gpssStep, hop]; simpa using congrArg (pts ++ [·]) hclamp
      have hlen' : ((ops.take (k + 1)).foldl (gpssStep B) []).length = k + 1 := by
        rw [hstep_eq, List.length_append, List.length_singleton, hpts_len]
      have hnd' : ((ops.take (k + 1)).foldl (gpssStep B) []).Nodup := by
        rw [hstep_eq, List.nodup_append]
        exact ⟨hnd, List.nodup_singleton _, fun x hx y hy hxy ↦
          hz.1 (by simp only [List.mem_singleton] at hy; rwa [hxy, hy] at hx)⟩
      have hget : ∀ idx (hidx : idx < k),
          ((ops.take (k + 1)).foldl (gpssStep B) [])[idx]'(by omega) = pts[idx]'(by omega) := by
        intro idx hidx
        simp only [hstep_eq]
        rw [List.getElem_append_left (by omega)]
      have hgetk : ((ops.take (k + 1)).foldl (gpssStep B) [])[k]'(by omega) = findFree pts := by
        simp only [hstep_eq]
        rw [List.getElem_append_right (by omega)]
        simp [hpts_len]
      refine ⟨hlen', hnd', ?_, ?_⟩
      · intro i j r hij hjr hr
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hrlt | hreq
        · rw [hget i (by omega), hget j (by omega), hget r hrlt]
          exact hcol i j r hij hjr hrlt
        · subst hreq
          rw [hget i (by omega), hget j (by omega), hgetk]
          simp only [hop, Bool.false_eq_true, false_and, iff_false]
          have hne_ij : pts[i]'(by omega) ≠ pts[j]'(by omega) := fun h ↦ by
            have := (hnd.getElem_inj_iff (hi := by omega) (hj := by omega)).mp h
            omega
          exact hz.2.1 _ (List.getElem_mem _) _ (List.getElem_mem _) hne_ij
      · intro r hr
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hrlt | hreq
        · simpa only [hget r hrlt] using hmag r hrlt
        · subst hreq
          simp only [hgetk, hop, Bool.false_eq_true, false_implies, true_and]
          exact ⟨fun _ ↦ ⟨hz1, hz2⟩, hz1.trans hM0_le_M2, hz2.trans hM0_le_M2⟩
    | true =>
      obtain ⟨hia_lt, hib_lt, hne_ab, hnoprior, hdepth⟩ := hval k hklt hop
      let ia := (ops[k]'hklt).2.1
      let ib := (ops[k]'hklt).2.2
      have hget_a : pts.getD ia (0, 0) = pts[ia]'(by omega) := List.getD_eq_getElem _ _ (by omega)
      have hget_b : pts.getD ib (0, 0) = pts[ib]'(by omega) := List.getD_eq_getElem _ _ (by omega)
      have hpt_ne : pts[ia]'(by omega) ≠ pts[ib]'(by omega) := fun h ↦
        hne_ab ((hnd.getElem_inj_iff (hi := by omega) (hj := by omega)).mp h)
      have honly : ∀ x ∈ pts, x ≠ pts[ia]'(by omega) → x ≠ pts[ib]'(by omega) →
          ¬ CollinearInt (pts[ia]'(by omega)) (pts[ib]'(by omega)) x := by
        intro x hx hxa hxb hcolx
        obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hx
        have hca : c ≠ ia := fun h ↦ hxa (by subst h; rfl)
        have hcb : c ≠ ib := fun h ↦ hxb (by subst h; rfl)
        have hck : c < k := hpts_len ▸ hc
        have htriple : ∀ p q r (hpq : p < q) (hqr : q < r) (hrk : r < k),
            (ia = p ∨ ia = q ∨ ia = r) → (ib = p ∨ ib = q ∨ ib = r) →
            CollinearInt (pts[p]'(by rw [hpts_len]; omega))
              (pts[q]'(by rw [hpts_len]; omega)) (pts[r]'(by rw [hpts_len]; omega)) → False := by
          intro p q r hpq hqr hrk hia_in hib_in hcolpqr
          obtain ⟨hropt, hpq_eq⟩ := (hcol p q r hpq hqr hrk).mp hcolpqr
          refine hnoprior r hrk hropt ⟨?_, ?_⟩
          · rcases hpq_eq with ⟨hp, hq⟩ | ⟨hp, hq⟩
            · rcases hia_in with h | h | h
              · exact Or.inl (h.trans hp)
              · exact Or.inr (Or.inl (h.trans hq))
              · exact Or.inr (Or.inr h)
            · rcases hia_in with h | h | h
              · exact Or.inr (Or.inl (h.trans hp))
              · exact Or.inl (h.trans hq)
              · exact Or.inr (Or.inr h)
          · rcases hpq_eq with ⟨hp, hq⟩ | ⟨hp, hq⟩
            · rcases hib_in with h | h | h
              · exact Or.inl (h.trans hp)
              · exact Or.inr (Or.inl (h.trans hq))
              · exact Or.inr (Or.inr h)
            · rcases hib_in with h | h | h
              · exact Or.inr (Or.inl (h.trans hp))
              · exact Or.inl (h.trans hq)
              · exact Or.inr (Or.inr h)
        rcases Nat.lt_or_gt_of_ne hne_ab with hab_lt | hba_lt
        · rcases Nat.lt_or_gt_of_ne hca with hca_lt | hac_lt
          · exact htriple c ia ib hca_lt hab_lt hib_lt (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
              (collinearInt_comm13.mp (collinearInt_comm12.mp hcolx))
          · rcases Nat.lt_or_gt_of_ne hcb with hcb_lt | hbc_lt
            · exact htriple ia c ib hac_lt hcb_lt hib_lt (Or.inl rfl) (Or.inr (Or.inr rfl))
                (collinearInt_comm23.mp hcolx)
            · exact htriple ia ib c hab_lt hbc_lt hck (Or.inl rfl) (Or.inr (Or.inl rfl)) hcolx
        · rcases Nat.lt_or_gt_of_ne hcb with hcb_lt | hbc_lt
          · exact htriple c ib ia hcb_lt hba_lt hia_lt (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
              (collinearInt_comm13.mp hcolx)
          · rcases Nat.lt_or_gt_of_ne hca with hca_lt | hac_lt
            · exact htriple ib c ia hbc_lt hca_lt hia_lt (Or.inr (Or.inr rfl)) (Or.inl rfl)
                (collinearInt_comm23.mp (collinearInt_comm12.mp hcolx))
            · exact htriple ib ia c hba_lt hac_lt hck (Or.inr (Or.inl rfl)) (Or.inl rfl)
                (collinearInt_comm12.mp hcolx)
      have hz := findOnLine_spec pts hpt_ne honly
      obtain ⟨t, ht_le, hzt⟩ := hz.2.2.2
      have htN : t ≤ N * N := ht_le.trans (Nat.mul_le_mul (by omega) (by omega))
      have hmag_a := hmag ia hia_lt
      have hmag_b := hmag ib hib_lt
      have ha_M1 : (pts[ia]'(by omega)).1.natAbs ≤ M1 ∧ (pts[ia]'(by omega)).2.natAbs ≤ M1 := by
        cases hia_op : (ops[ia]'(by omega)).1 with
        | false =>
          have h0 := hmag_a.1 hia_op
          exact ⟨h0.1.trans hM0_le_M1, h0.2.trans hM0_le_M1⟩
        | true =>
          obtain ⟨hd1, hd2⟩ := hdepth ia hia_lt (Or.inl rfl) hia_op
          exact hmag_a.2.1 hia_op hd1 hd2
      have hb_M1 : (pts[ib]'(by omega)).1.natAbs ≤ M1 ∧ (pts[ib]'(by omega)).2.natAbs ≤ M1 := by
        cases hib_op : (ops[ib]'(by omega)).1 with
        | false =>
          have h0 := hmag_b.1 hib_op
          exact ⟨h0.1.trans hM0_le_M1, h0.2.trans hM0_le_M1⟩
        | true =>
          obtain ⟨hd1, hd2⟩ := hdepth ib hib_lt (Or.inr rfl) hib_op
          exact hmag_b.2.1 hib_op hd1 hd2
      have hz_M2 : (findOnLine pts (pts[ia]'(by omega)) (pts[ib]'(by omega))).1.natAbs ≤ M2 ∧
          (findOnLine pts (pts[ia]'(by omega)) (pts[ib]'(by omega))).2.natAbs ≤ M2 := by
        rw [hzt]
        exact linePt_natAbs_le htN ha_M1.1 ha_M1.2 hb_M1.1 hb_M1.2
      have hz_M1_if : (ops.getD ia (false, (0, 0))).1 = false →
          (ops.getD ib (false, (0, 0))).1 = false →
          (findOnLine pts (pts[ia]'(by omega)) (pts[ib]'(by omega))).1.natAbs ≤ M1 ∧
          (findOnLine pts (pts[ia]'(by omega)) (pts[ib]'(by omega))).2.natAbs ≤ M1 := by
        intro ha0 hb0
        rw [List.getD_eq_getElem _ _ (by omega)] at ha0 hb0
        have ha_M0 := hmag_a.1 ha0
        have hb_M0 := hmag_b.1 hb0
        rw [hzt]
        exact linePt_natAbs_le htN ha_M0.1 ha_M0.2 hb_M0.1 hb_M0.2
      have hclamp : clampPt B (findOnLine pts (pts[ia]'(by omega)) (pts[ib]'(by omega))) =
          findOnLine pts (pts[ia]'(by omega)) (pts[ib]'(by omega)) := by
        unfold clampPt
        have h1 : (findOnLine pts (pts[ia]'(by omega)) (pts[ib]'(by omega))).1.natAbs ≤ B :=
          hM2_eq ▸ hz_M2.1
        have h2 : (findOnLine pts (pts[ia]'(by omega)) (pts[ib]'(by omega))).2.natAbs ≤ B :=
          hM2_eq ▸ hz_M2.2
        simp [h1, h2]
      have hstep_eq : (ops.take (k + 1)).foldl (gpssStep B) [] =
          pts ++ [findOnLine pts (pts[ia]'(by omega)) (pts[ib]'(by omega))] := by
        rw [hpts_succ, gpssStep, hop]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        change pts ++ [clampPt B (findOnLine pts (pts.getD ia (0, 0)) (pts.getD ib (0, 0)))] = _
        rw [hget_a, hget_b, hclamp]
      have hlen' : ((ops.take (k + 1)).foldl (gpssStep B) []).length = k + 1 := by
        rw [hstep_eq, List.length_append, List.length_singleton, hpts_len]
      have hnd' : ((ops.take (k + 1)).foldl (gpssStep B) []).Nodup := by
        rw [hstep_eq, List.nodup_append]
        exact ⟨hnd, List.nodup_singleton _, fun x hx y hy hxy ↦
          hz.1 (by simp only [List.mem_singleton] at hy; rwa [hxy, hy] at hx)⟩
      have hget : ∀ idx (hidx : idx < k),
          ((ops.take (k + 1)).foldl (gpssStep B) [])[idx]'(by omega) = pts[idx]'(by omega) := by
        intro idx hidx
        simp only [hstep_eq]
        rw [List.getElem_append_left (by omega)]
      have hgetk : ((ops.take (k + 1)).foldl (gpssStep B) [])[k]'(by omega) =
          findOnLine pts (pts[ia]'(by omega)) (pts[ib]'(by omega)) := by
        simp only [hstep_eq]
        rw [List.getElem_append_right (by omega)]
        simp [hpts_len]
      refine ⟨hlen', hnd', ?_, ?_⟩
      · intro i j r hij hjr hr
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hrlt | hreq
        · rw [hget i (by omega), hget j (by omega), hget r hrlt]
          exact hcol i j r hij hjr hrlt
        · subst hreq
          rw [hget i (by omega), hget j (by omega), hgetk]
          simp only [hop, true_and]
          constructor
          · intro hcol_ij
            by_contra hnot
            have hne_ij : pts[i]'(by omega) ≠ pts[j]'(by omega) := fun h ↦ by
              have := (hnd.getElem_inj_iff (hi := by omega) (hj := by omega)).mp h
              omega
            have hnot_pts : ¬ ((pts[i]'(by omega) = pts[ia]'(by omega) ∧
                pts[j]'(by omega) = pts[ib]'(by omega)) ∨
                (pts[i]'(by omega) = pts[ib]'(by omega) ∧
                pts[j]'(by omega) = pts[ia]'(by omega))) := by
              rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact hnot (Or.inl ⟨(hnd.getElem_inj_iff (hi := by omega) (hj := by omega)).mp h1,
                  (hnd.getElem_inj_iff (hi := by omega) (hj := by omega)).mp h2⟩)
              · exact hnot (Or.inr ⟨(hnd.getElem_inj_iff (hi := by omega) (hj := by omega)).mp h1,
                  (hnd.getElem_inj_iff (hi := by omega) (hj := by omega)).mp h2⟩)
            exact hz.2.2.1 _ (List.getElem_mem _) _ (List.getElem_mem _) hne_ij hnot_pts hcol_ij
          · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
            · simp only [hi, hj]; exact hz.2.1
            · simp only [hi, hj]; exact collinearInt_comm12.mp hz.2.1
      · intro r hr
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hrlt | hreq
        · simpa only [hget r hrlt] using hmag r hrlt
        · subst hreq
          simp only [hgetk, hop, Bool.true_eq_false, false_implies, true_and]
          exact ⟨fun _ ↦ hz_M1_if, hz_M2⟩

/-- Literal endpoint index in the variable block (`0 .. 3n - 1`): `3 * i` for positive literal
`x_i`, `3 * i + 1` for negative literal `¬x_i`. -/
@[expose] def litPointIdx (vars : List ℕ) (c : Clause ℕ) (a : ℕ) : ℕ :=
  let lit := c.getD a (0, true)
  3 * vars.idxOf lit.1 + if lit.2 then 0 else 1

/-- Placement instruction list for the `ExactThreeSAT → GPSS` reduction (`3n + 12m` points). -/
@[expose] def buildGPSSOps (φ : CNF ℕ) : List (Bool × (ℕ × ℕ)) :=
  let vars := φ.distinctVars
  let n := vars.length
  let m := φ.length
  ((List.range n).flatMap fun i ↦
    [(false, (0, 0)), (false, (0, 0)), (true, (3 * i, 3 * i + 1))]) ++
  ((List.range m).flatMap fun j ↦
    let base := 3 * n + 12 * j
    let c := φ.getD j []
    [(false, (0, 0)),
     (false, (0, 0)),
     (true, (base, base + 1)),
     (false, (0, 0)),
     (true, (base, base + 3)),
     (true, (base + 3, litPointIdx vars c 0)),
     (false, (0, 0)),
     (true, (base + 1, base + 6)),
     (true, (base + 6, litPointIdx vars c 1)),
     (false, (0, 0)),
     (true, (base + 2, base + 9)),
     (true, (base + 9, litPointIdx vars c 2))])

/-- Full polynomial-time reduction from `ExactThreeSAT` to `GPSS`. -/
@[expose] def gpssReduction (φ : CNF ℕ) : List (ℚ × ℚ) × ℕ :=
  if φ.isEmpty then ([((0 : ℚ), (0 : ℚ))], 1)
  else if !(φ.all fun c ↦ c.length == 3) then ([], 1)
  else
    let ops := buildGPSSOps φ
    let B := coordBound ops.length
    let pts := ops.foldl (gpssStep B) []
    (pts.map fun p ↦ ((p.1 : ℚ), (p.2 : ℚ)), 2 * φ.distinctVars.length + 9 * φ.length)

/-- Evaluation formula for `litPointIdx`. -/
theorem litPointIdx_eq (vars : List ℕ) (c : Clause ℕ) (a : ℕ) :
    litPointIdx vars c a =
      3 * vars.idxOf (c.getD a (0, true)).1 + if (c.getD a (0, true)).2 then 0 else 1 :=
  rfl

/-- Evaluation formula for `buildGPSSOps`. -/
theorem buildGPSSOps_eq (φ : CNF ℕ) :
    buildGPSSOps φ =
      let vars := φ.distinctVars
      let n := vars.length
      let m := φ.length
      ((List.range n).flatMap fun i ↦
        [(false, (0, 0)), (false, (0, 0)), (true, (3 * i, 3 * i + 1))]) ++
      ((List.range m).flatMap fun j ↦
        let base := 3 * n + 12 * j
        let c := φ.getD j []
        [(false, (0, 0)), (false, (0, 0)), (true, (base, base + 1)),
         (false, (0, 0)), (true, (base, base + 3)), (true, (base + 3, litPointIdx vars c 0)),
         (false, (0, 0)), (true, (base + 1, base + 6)), (true, (base + 6, litPointIdx vars c 1)),
         (false, (0, 0)), (true, (base + 2, base + 9)),
         (true, (base + 9, litPointIdx vars c 2))]) :=
  rfl

/-- Evaluation formula for `gpssReduction`. -/
theorem gpssReduction_eq (φ : CNF ℕ) :
    gpssReduction φ =
      if φ.isEmpty then ([((0 : ℚ), (0 : ℚ))], 1)
      else if !(φ.all fun c ↦ c.length == 3) then ([], 1)
      else
        let ops := buildGPSSOps φ
        let B := coordBound ops.length
        let pts := ops.foldl (gpssStep B) []
        (pts.map fun p ↦ ((p.1 : ℚ), (p.2 : ℚ)), 2 * φ.distinctVars.length + 9 * φ.length) :=
  rfl

/-- Helper: length of a `flatMap` of fixed-length lists. -/
theorem length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (d : ℕ)
    (h : ∀ x ∈ l, (f x).length = d) : (l.flatMap f).length = l.length * d := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      h a List.mem_cons_self, ih (fun x hx ↦ h x (List.mem_cons_of_mem a hx))]
    ring

/-- Helper: indexing into a `flatMap` of fixed-length lists over `List.range m`. -/
theorem getElem_flatMap_range {α : Type*} (m d : ℕ) (f : ℕ → List α)
    (hd : 0 < d) (hlen : ∀ i < m, (f i).length = d)
    (r : ℕ) (hr : r < ((List.range m).flatMap f).length) :
    ((List.range m).flatMap f)[r]'hr =
      (f (r / d))[r % d]'(by
        have hm : ((List.range m).flatMap f).length = m * d := by
          rw [length_flatMap_const _ _ d (fun i hi ↦ hlen i (List.mem_range.mp hi)),
            List.length_range]
        rw [hlen (r / d) (by rw [hm] at hr; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))]
        exact Nat.mod_lt r hd) := by
  induction m generalizing r with
  | zero => simp at hr
  | succ m ih =>
    have hflat : (List.range (m + 1)).flatMap f = (List.range m).flatMap f ++ f m := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlenm : ((List.range m).flatMap f).length = m * d := by
      rw [length_flatMap_const _ _ d (fun i hi ↦ hlen i (Nat.lt_succ_of_lt (List.mem_range.mp hi))),
        List.length_range]
    have htot : ((List.range (m + 1)).flatMap f).length = (m + 1) * d := by
      rw [hflat, List.length_append, hlenm, hlen m (Nat.lt_succ_self m)]; ring
    by_cases hlt : r < m * d
    · have hlt' : r < ((List.range m).flatMap f).length := hlenm ▸ hlt
      have h1 : ((List.range (m + 1)).flatMap f)[r]'hr = ((List.range m).flatMap f)[r]'hlt' := by
        simp only [hflat]; exact List.getElem_append_left hlt'
      rw [h1, ih (fun i hi ↦ hlen i (Nat.lt_succ_of_lt hi)) r hlt']
    · have hge : m * d ≤ r := Nat.le_of_not_lt hlt
      have hge' : ((List.range m).flatMap f).length ≤ r := hlenm ▸ hge
      have hmd : (m + 1) * d = m * d + d := by ring
      have h1 : ((List.range (m + 1)).flatMap f)[r]'hr =
          (f m)[r - m * d]'(by rw [hlen m (Nat.lt_succ_self m)]; rw [htot, hmd] at hr; omega) := by
        simp only [hflat]
        rw [List.getElem_append_right hge']
        simp only [hlenm]
      have hdiv : r / d = m := by
        have hlt2 : r < m * d + d := by rw [htot, hmd] at hr; omega
        have hge_d : m ≤ r / d := by
          have : m * d / d ≤ r / d := Nat.div_le_div_right hge
          rwa [Nat.mul_div_cancel m hd] at this
        have hle_d : r / d < m + 1 := Nat.div_lt_of_lt_mul (by linarith)
        omega
      have hmod : r % d = r - m * d := by
        have hdm := Nat.div_add_mod r d
        rw [hdiv, Nat.mul_comm] at hdm
        omega
      rw [h1]
      simp only [hdiv, hmod]

/-- Length of `buildGPSSOps φ`. -/
theorem length_buildGPSSOps (φ : CNF ℕ) :
    (buildGPSSOps φ).length = 3 * φ.distinctVars.length + 12 * φ.length := by
  unfold buildGPSSOps
  rw [List.length_append,
    length_flatMap_const _ _ 3 (fun _ _ ↦ rfl),
    length_flatMap_const _ _ 12 (fun _ _ ↦ rfl),
    List.length_range, List.length_range]
  ring

/-- `buildGPSSOps φ` satisfies `OpsValid2` whenever every clause of `φ` has length `3`. -/
theorem opsValid2_buildGPSSOps (φ : CNF ℕ) (h3 : ∀ c ∈ φ, c.length = 3) :
    OpsValid2 (buildGPSSOps φ) := by
  let vars := φ.distinctVars
  let n := vars.length
  let m := φ.length
  let Lvar := (List.range n).flatMap fun i ↦
    [(false, (0, 0)), (false, (0, 0)), (true, (3 * i, 3 * i + 1))]
  let Lcls := (List.range m).flatMap fun j ↦
    let base := 3 * n + 12 * j
    let c := φ.getD j []
    [(false, (0, 0)), (false, (0, 0)), (true, (base, base + 1)),
     (false, (0, 0)), (true, (base, base + 3)), (true, (base + 3, litPointIdx vars c 0)),
     (false, (0, 0)), (true, (base + 1, base + 6)), (true, (base + 6, litPointIdx vars c 1)),
     (false, (0, 0)), (true, (base + 2, base + 9)), (true, (base + 9, litPointIdx vars c 2))]
  have hLvar_len : Lvar.length = 3 * n := by
    rw [length_flatMap_const _ _ 3 (fun _ _ ↦ rfl), List.length_range]; ring
  have hLcls_len : Lcls.length = 12 * m := by
    rw [length_flatMap_const _ _ 12 (fun _ _ ↦ rfl), List.length_range]; ring
  have hlen_ops : (buildGPSSOps φ).length = 3 * n + 12 * m := length_buildGPSSOps φ
  have hlit_lt : ∀ j < m, ∀ a < 3, litPointIdx vars (φ.getD j []) a < 3 * n := by
    intro j hj a ha
    unfold litPointIdx
    rw [List.getD_eq_getElem _ _ hj]
    have hcl : φ[j].length = 3 := h3 φ[j] (List.getElem_mem hj)
    rw [List.getD_eq_getElem _ _ (by omega)]
    have hmem : (φ[j][a]'(by omega)).1 ∈ vars :=
      CNF.mem_distinctVars.mpr
        (CNF.mem_vars.mpr ⟨φ[j], List.getElem_mem hj, (φ[j][a]'(by omega)).2, List.getElem_mem _⟩)
    have hidx : vars.idxOf (φ[j][a]'(by omega)).1 < n := List.idxOf_lt_length_of_mem hmem
    dsimp only
    split_ifs <;> omega
  have hget_var : ∀ r (hr : r < 3 * n),
      (buildGPSSOps φ)[r]'(by rw [hlen_ops]; omega) =
        ([(false, (0, 0)), (false, (0, 0)), (true, (3 * (r / 3), 3 * (r / 3) + 1))])[r % 3]'
          (Nat.mod_lt r (by omega)) := by
    intro r hr
    have h1 : (Lvar ++ Lcls)[r]'(by rw [List.length_append, hLvar_len, hLcls_len]; omega) =
        Lvar[r]'(by rw [hLvar_len]; omega) :=
      List.getElem_append_left (by rw [hLvar_len]; omega)
    exact h1.trans (getElem_flatMap_range n 3 _ (by omega) (fun _ _ ↦ rfl) r
      (by rw [hLvar_len]; omega))
  have hget_cls : ∀ r (hr1 : 3 * n ≤ r) (hr2 : r < 3 * n + 12 * m),
      (buildGPSSOps φ)[r]'(by rw [hlen_ops]; omega) =
        (let j := (r - 3 * n) / 12
         let base := 3 * n + 12 * j
         let c := φ.getD j []
         [(false, (0, 0)), (false, (0, 0)), (true, (base, base + 1)),
          (false, (0, 0)), (true, (base, base + 3)), (true, (base + 3, litPointIdx vars c 0)),
          (false, (0, 0)), (true, (base + 1, base + 6)), (true, (base + 6, litPointIdx vars c 1)),
          (false, (0, 0)), (true, (base + 2, base + 9)),
          (true, (base + 9, litPointIdx vars c 2))])[(r - 3 * n) % 12]'
          (Nat.mod_lt (r - 3 * n) (by omega)) := by
    intro r hr1 hr2
    have h1 : (Lvar ++ Lcls)[r]'(by rw [List.length_append, hLvar_len, hLcls_len]; omega) =
        Lcls[r - Lvar.length]'(by rw [hLvar_len, hLcls_len]; omega) :=
      List.getElem_append_right (by rw [hLvar_len]; omega)
    have h := getElem_flatMap_range m 12 (fun j ↦
      let base := 3 * n + 12 * j
      let c := φ.getD j []
      [(false, (0, 0)), (false, (0, 0)), (true, (base, base + 1)),
       (false, (0, 0)), (true, (base, base + 3)), (true, (base + 3, litPointIdx vars c 0)),
       (false, (0, 0)), (true, (base + 1, base + 6)), (true, (base + 6, litPointIdx vars c 1)),
       (false, (0, 0)), (true, (base + 2, base + 9)),
       (true, (base + 9, litPointIdx vars c 2))]) (by omega) (fun _ _ ↦ rfl)
      (r - 3 * n) (by rw [hLcls_len]; omega)
    change (Lvar ++ Lcls)[r]'(by rw [List.length_append, hLvar_len, hLcls_len]; omega) = _
    simpa only [hLvar_len] using h1.trans (by simpa only [hLvar_len] using h)
  have hbounds : ∀ r (hr : r < (buildGPSSOps φ).length), (buildGPSSOps φ)[r].1 = true →
      (buildGPSSOps φ)[r].2.1 < r ∧ (buildGPSSOps φ)[r].2.2 < r := by
    intro r hr htr
    rw [hlen_ops] at hr
    by_cases hvar : r < 3 * n
    · rw [hget_var r hvar] at htr ⊢
      have hdiv := Nat.div_add_mod r 3
      have h3c : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
      rcases h3c with hrem | hrem | hrem <;>
        simp only [hrem, List.getElem_cons_zero, List.getElem_cons_succ,
          Bool.false_eq_true] at htr ⊢
      omega
    · rw [hget_cls r (by omega) hr] at htr ⊢
      have hdiv := Nat.div_add_mod (r - 3 * n) 12
      have hj : (r - 3 * n) / 12 < m := Nat.div_lt_of_lt_mul (by omega)
      have h12c : (r - 3 * n) % 12 = 0 ∨ (r - 3 * n) % 12 = 1 ∨ (r - 3 * n) % 12 = 2 ∨
          (r - 3 * n) % 12 = 3 ∨ (r - 3 * n) % 12 = 4 ∨ (r - 3 * n) % 12 = 5 ∨
          (r - 3 * n) % 12 = 6 ∨ (r - 3 * n) % 12 = 7 ∨ (r - 3 * n) % 12 = 8 ∨
          (r - 3 * n) % 12 = 9 ∨ (r - 3 * n) % 12 = 10 ∨ (r - 3 * n) % 12 = 11 := by omega
      rcases h12c with hrem | hrem | hrem | hrem | hrem | hrem | hrem | hrem | hrem | hrem |
          hrem | hrem <;>
        simp only [hrem, List.getElem_cons_zero, List.getElem_cons_succ,
          Bool.false_eq_true] at htr ⊢
      all_goals
        first
        | omega
        | (have := hlit_lt ((r - 3 * n) / 12) hj 0 (by omega); omega)
        | (have := hlit_lt ((r - 3 * n) / 12) hj 1 (by omega); omega)
        | (have := hlit_lt ((r - 3 * n) / 12) hj 2 (by omega); omega)
  have hvar_false : ∀ s (hs : s < 3 * n), s % 3 ≠ 2 →
      (buildGPSSOps φ)[s]'(by rw [hlen_ops]; omega) = (false, (0, 0)) := by
    intro s hs hne2
    rw [hget_var s hs]
    have h3c : s % 3 = 0 ∨ s % 3 = 1 := by omega
    rcases h3c with hrem | hrem <;> simp only [hrem, List.getElem_cons_zero, List.getElem_cons_succ]
  have hcls_false : ∀ j (hj : j < m), ∀ o (ho : o ∈ ({0, 1, 3, 6, 9} : Finset ℕ)),
      ((buildGPSSOps φ)[3 * n + 12 * j + o]'(by
        rw [hlen_ops]
        simp only [Finset.mem_insert, Finset.mem_singleton] at ho
        rcases ho with rfl | rfl | rfl | rfl | rfl <;> omega)).1 = false := by
    intro j hj o ho
    simp only [Finset.mem_insert, Finset.mem_singleton] at ho
    have hr1 : 3 * n ≤ 3 * n + 12 * j + o := by omega
    have hr2 : 3 * n + 12 * j + o < 3 * n + 12 * m := by
      rcases ho with rfl | rfl | rfl | rfl | rfl <;> omega
    rw [hget_cls _ hr1 hr2]
    rcases ho with rfl | rfl | rfl | rfl | rfl
    · simp only [show (3 * n + 12 * j + 0 - 3 * n) % 12 = 0 by omega, List.getElem_cons_zero]
    · simp only [show (3 * n + 12 * j + 1 - 3 * n) % 12 = 1 by omega, List.getElem_cons_succ,
        List.getElem_cons_zero]
    · simp only [show (3 * n + 12 * j + 3 - 3 * n) % 12 = 3 by omega, List.getElem_cons_succ,
        List.getElem_cons_zero]
    · simp only [show (3 * n + 12 * j + 6 - 3 * n) % 12 = 6 by omega, List.getElem_cons_succ,
        List.getElem_cons_zero]
    · simp only [show (3 * n + 12 * j + 9 - 3 * n) % 12 = 9 by omega, List.getElem_cons_succ,
        List.getElem_cons_zero]
  intro r hr htr
  have hr_len : r < 3 * n + 12 * m := by rwa [length_buildGPSSOps] at hr
  have hno_lt_max : ∀ ia ib r' (hr' : r' < r),
      ((buildGPSSOps φ)[r']'(lt_trans hr' hr)).1 = true →
      r' < ia ∨ r' < ib →
      ¬ ((ia = ((buildGPSSOps φ)[r']'(lt_trans hr' hr)).2.1 ∨
          ia = ((buildGPSSOps φ)[r']'(lt_trans hr' hr)).2.2 ∨ ia = r') ∧
         (ib = ((buildGPSSOps φ)[r']'(lt_trans hr' hr)).2.1 ∨
          ib = ((buildGPSSOps φ)[r']'(lt_trans hr' hr)).2.2 ∨ ib = r')) := by
    intro ia ib r' hr' hr't hlt ⟨h1, h2⟩
    have hb' := hbounds r' (lt_trans hr' hr) hr't
    omega
  by_cases hvar : r < 3 * n
  · have hdiv := Nat.div_add_mod r 3
    have hrem2 : r % 3 = 2 := by
      rw [hget_var r hvar] at htr
      have h3c : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
      rcases h3c with hrem | hrem | hrem
      · simp [hrem] at htr
      · simp [hrem] at htr
      · exact hrem
    have hreq : (buildGPSSOps φ)[r]'hr = (true, (3 * (r / 3), 3 * (r / 3) + 1)) := by
      rw [hget_var r hvar]; simp [hrem2]
    simp only [hreq]
    refine ⟨by omega, by omega, by omega, fun r' hr' hr't ↦ ?_, fun s hs hsor hst ↦ ?_⟩
    · by_cases hlt : r' < 3 * (r / 3) + 1
      · exact hno_lt_max _ _ r' hr' hr't (Or.inr hlt)
      · have hr'eq : r' = 3 * (r / 3) + 1 := by omega
        have hfalse := hvar_false r' (by omega) (by omega)
        simp [hfalse] at hr't
    · rcases hsor with rfl | rfl
      · have hfalse := hvar_false (3 * (r / 3)) (by omega) (by omega); simp [hfalse] at hst
      · have hfalse := hvar_false (3 * (r / 3) + 1) (by omega) (by omega); simp [hfalse] at hst
  · have hdiv := Nat.div_add_mod (r - 3 * n) 12
    have hm12 : (r - 3 * n) % 12 < 12 := Nat.mod_lt _ (by omega)
    let j := (r - 3 * n) / 12
    have hj : j < m := Nat.div_lt_of_lt_mul (by omega)
    let base := 3 * n + 12 * j
    let c := φ.getD j []
    have hbase_ge : 3 * n ≤ base := Nat.le_add_right _ _
    have hr_base : r = base + (r - 3 * n) % 12 := by omega
    have hcls_at : (buildGPSSOps φ)[r]'hr =
        ([(false, (0, 0)), (false, (0, 0)), (true, (base, base + 1)),
          (false, (0, 0)), (true, (base, base + 3)), (true, (base + 3, litPointIdx vars c 0)),
          (false, (0, 0)), (true, (base + 1, base + 6)), (true, (base + 6, litPointIdx vars c 1)),
          (false, (0, 0)), (true, (base + 2, base + 9)),
          (true, (base + 9, litPointIdx vars c 2))])[(r - 3 * n) % 12]'hm12 :=
      hget_cls r (by omega) hr_len
    have hlit_false : ∀ a (ha : a < 3),
        (buildGPSSOps φ)[litPointIdx vars c a]'(by
          rw [hlen_ops]; have hlt : litPointIdx vars c a < 3 * n := hlit_lt j hj a ha; omega) =
          (false, (0, 0)) := by
      intro a ha
      refine hvar_false _ (hlit_lt j hj a ha) ?_
      unfold litPointIdx; dsimp only; split_ifs <;> omega
    have hbase_f : ∀ o (ho : o ∈ ({0, 1, 3, 6, 9} : Finset ℕ)),
        ((buildGPSSOps φ)[base + o]'(by
          rw [hlen_ops]
          simp only [Finset.mem_insert, Finset.mem_singleton] at ho
          rcases ho with rfl | rfl | rfl | rfl | rfl <;> omega)).1 = false :=
      hcls_false j hj
    have hbase_f0 : ((buildGPSSOps φ)[base]'(by rw [hlen_ops]; omega)).1 = false := by
      simpa only [Nat.add_zero] using hbase_f 0 (by simp)
    have hbase2_eq : (buildGPSSOps φ)[base + 2]'(by rw [hlen_ops]; omega) =
        (true, (base, base + 1)) := by
      rw [hget_cls (base + 2) (by omega) (by omega)]
      simp only [show (base + 2 - 3 * n) / 12 = j by omega,
        show (base + 2 - 3 * n) % 12 = 2 by omega]; rfl
    have hbase4_eq : (buildGPSSOps φ)[base + 4]'(by rw [hlen_ops]; omega) =
        (true, (base, base + 3)) := by
      rw [hget_cls (base + 4) (by omega) (by omega)]
      simp only [show (base + 4 - 3 * n) / 12 = j by omega,
        show (base + 4 - 3 * n) % 12 = 4 by omega]; rfl
    have hbase7_eq : (buildGPSSOps φ)[base + 7]'(by rw [hlen_ops]; omega) =
        (true, (base + 1, base + 6)) := by
      rw [hget_cls (base + 7) (by omega) (by omega)]
      simp only [show (base + 7 - 3 * n) / 12 = j by omega,
        show (base + 7 - 3 * n) % 12 = 7 by omega]; rfl
    have hbase10_eq : (buildGPSSOps φ)[base + 10]'(by rw [hlen_ops]; omega) =
        (true, (base + 2, base + 9)) := by
      rw [hget_cls (base + 10) (by omega) (by omega)]
      simp only [show (base + 10 - 3 * n) / 12 = j by omega,
        show (base + 10 - 3 * n) % 12 = 10 by omega]; rfl
    rw [hcls_at] at htr ⊢
    interval_cases hrem : (r - 3 * n) % 12 <;> simp only [List.getElem_cons_zero,
      List.getElem_cons_succ, Bool.false_eq_true] at htr ⊢
    · -- rem = 2: (base, base + 1)
      refine ⟨by omega, by omega, by omega, fun r' hr' hr't ↦ ?_, fun s hs hsor hst ↦ ?_⟩
      · by_cases hlt : r' < base + 1
        · exact hno_lt_max _ _ r' hr' hr't (Or.inr hlt)
        · have hr'eq : r' = base + 1 := by omega
          subst hr'eq; exact absurd hr't (by simp [hbase_f 1 (by simp)])
      · rcases hsor with rfl | rfl
        · exact absurd hst (by simp [hbase_f0])
        · exact absurd hst (by simp [hbase_f 1 (by simp)])
    · -- rem = 4: (base, base + 3)
      refine ⟨by omega, by omega, by omega, fun r' hr' hr't ↦ ?_, fun s hs hsor hst ↦ ?_⟩
      · by_cases hlt : r' < base + 3
        · exact hno_lt_max _ _ r' hr' hr't (Or.inr hlt)
        · have hr'eq : r' = base + 3 := by omega
          subst hr'eq; exact absurd hr't (by simp [hbase_f 3 (by simp)])
      · rcases hsor with rfl | rfl
        · exact absurd hst (by simp [hbase_f0])
        · exact absurd hst (by simp [hbase_f 3 (by simp)])
    · -- rem = 5: (base + 3, litPointIdx vars c 0)
      have hl0 : litPointIdx vars c 0 < 3 * n := hlit_lt j hj 0 (by omega)
      refine ⟨by omega, by omega, by omega, fun r' hr' hr't ↦ ?_, fun s hs hsor hst ↦ ?_⟩
      · by_cases hlt : r' < base + 3
        · exact hno_lt_max _ _ r' hr' hr't (Or.inl hlt)
        · have hcases : r' = base + 3 ∨ r' = base + 4 := by omega
          rcases hcases with rfl | rfl
          · exact absurd hr't (by simp [hbase_f 3 (by simp)])
          · simp only [hbase4_eq]; omega
      · rcases hsor with rfl | rfl
        · exact absurd hst (by simp [hbase_f 3 (by simp)])
        · simp [hlit_false 0 (by omega)] at hst
    · -- rem = 7: (base + 1, base + 6)
      refine ⟨by omega, by omega, by omega, fun r' hr' hr't ↦ ?_, fun s hs hsor hst ↦ ?_⟩
      · by_cases hlt : r' < base + 6
        · exact hno_lt_max _ _ r' hr' hr't (Or.inr hlt)
        · have hr'eq : r' = base + 6 := by omega
          subst hr'eq; exact absurd hr't (by simp [hbase_f 6 (by simp)])
      · rcases hsor with rfl | rfl
        · exact absurd hst (by simp [hbase_f 1 (by simp)])
        · exact absurd hst (by simp [hbase_f 6 (by simp)])
    · -- rem = 8: (base + 6, litPointIdx vars c 1)
      have hl1 : litPointIdx vars c 1 < 3 * n := hlit_lt j hj 1 (by omega)
      refine ⟨by omega, by omega, by omega, fun r' hr' hr't ↦ ?_, fun s hs hsor hst ↦ ?_⟩
      · by_cases hlt : r' < base + 6
        · exact hno_lt_max _ _ r' hr' hr't (Or.inl hlt)
        · have hcases : r' = base + 6 ∨ r' = base + 7 := by omega
          rcases hcases with rfl | rfl
          · exact absurd hr't (by simp [hbase_f 6 (by simp)])
          · simp only [hbase7_eq]; omega
      · rcases hsor with rfl | rfl
        · exact absurd hst (by simp [hbase_f 6 (by simp)])
        · simp [hlit_false 1 (by omega)] at hst
    · -- rem = 10: (base + 2, base + 9)
      refine ⟨by omega, by omega, by omega, fun r' hr' hr't ↦ ?_, fun s hs hsor hst ↦ ?_⟩
      · by_cases hlt : r' < base + 9
        · exact hno_lt_max _ _ r' hr' hr't (Or.inr hlt)
        · have hr'eq : r' = base + 9 := by omega
          subst hr'eq; exact absurd hr't (by simp [hbase_f 9 (by simp)])
      · rcases hsor with rfl | rfl
        · simp only [hbase2_eq]
          rw [List.getD_eq_getElem _ _ (by rw [hlen_ops]; omega),
            List.getD_eq_getElem _ _ (by rw [hlen_ops]; omega)]
          exact ⟨hbase_f0, hbase_f 1 (by simp)⟩
        · exact absurd hst (by simp [hbase_f 9 (by simp)])
    · -- rem = 11: (base + 9, litPointIdx vars c 2)
      have hl2 : litPointIdx vars c 2 < 3 * n := hlit_lt j hj 2 (by omega)
      refine ⟨by omega, by omega, by omega, fun r' hr' hr't ↦ ?_, fun s hs hsor hst ↦ ?_⟩
      · by_cases hlt : r' < base + 9
        · exact hno_lt_max _ _ r' hr' hr't (Or.inl hlt)
        · have hcases : r' = base + 9 ∨ r' = base + 10 := by omega
          rcases hcases with rfl | rfl
          · exact absurd hr't (by simp [hbase_f 9 (by simp)])
          · simp only [hbase10_eq]; omega
      · rcases hsor with rfl | rfl
        · exact absurd hst (by simp [hbase_f 9 (by simp)])
        · simp [hlit_false 2 (by omega)] at hst

end GPSSDefs

end Papers.arxiv_2506_22010


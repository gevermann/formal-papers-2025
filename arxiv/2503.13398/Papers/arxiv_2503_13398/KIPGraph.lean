module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Lou De Carufel, Anil Maheshwari, Saeed
   Odak, Bodhayan Roy, Michiel Smid, Marc Vicuna, "Deciding if a DAG is Interesting is Hard",
   arXiv:2503.13398 (v1), https://arxiv.org/abs/2503.13398v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13398.Basic
public import PaperLib.Computability.Complexity.SetCover
public import PaperLib.Computability.Complexity.IndependentSet
public import Mathlib.Data.Finset.Sort

/-!
# $(3,2)$-Set-Cover and the Section 3 Gadget DAG for $k$-IP ($k \ge 3$)

Formalizes the $(3,2)$-Set-Cover decision problem (`IsThreeTwoSetCover`,
`threeTwoSetCoverLanguage`) and the Section 3 gadget directed acyclic graph
`kipReductionGraph k I` with target threshold `kipReductionTarget k I = (k + 1)! ^ (2n + m - τ)`
for fixed `k ≥ 3` from De Carufel, Maheshwari, Odak, Roy, Smid, and Vicuna (`arXiv:2503.13398v1`,
Section 3, Theorem `thm:kip` and Figure `gadget2.pdf`):

1. **$(3,2)$-Set-Cover carrier & incidence helpers**: `IsThreeTwoSetCover`,
   `threeTwoSetCoverLanguage`, sorted set-element accessors (`setElem0`, `setElem1`, `setElem2`),
   sorted covering-set accessors (`firstSet`, `secondSet`), and slot indexing `elemSlot`.
2. **Section 3 gadget DAG & topological rank**: structured vertex decomposition `KIPVertex` with
   explicit equivalence `kipVertexEquiv` onto `Fin (kipNumVerts k I)`, `kipReductionGraph`,
   `kipReductionTarget`, `kipReduction`, and acyclicity proof `kipReductionGraph_isDAG` via
   strictly increasing topological ranks `0 .. d + 6` (`d = k - 3`).

## Main declarations

- `Papers.arxiv_2503_13398.IsThreeTwoSetCover`,
  `Papers.arxiv_2503_13398.threeTwoSetCoverLanguage`
- `Papers.arxiv_2503_13398.KIPVertex`, `Papers.arxiv_2503_13398.kipVertexEquiv`
- `Papers.arxiv_2503_13398.kipReductionGraph`, `Papers.arxiv_2503_13398.kipReductionTarget`,
  `Papers.arxiv_2503_13398.kipReduction`, `Papers.arxiv_2503_13398.kipReductionGraph_isDAG`

## Source correspondence

- `main.tex` (Section 3, lines 432–504) and
  `figs/gadget2.pdf`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_13398

open Computability

/-! ### Section 3.1: $(3,2)$-Set-Cover and Incidence Indexing -/

/-- A `SetCoverDecisionInstance` `I = ((n, m, S), τ)` is a valid $(3,2)$-Set-Cover instance if
`1 ≤ τ ≤ m`, every candidate set `S j` has cardinality `3`, and every ground element `x : Fin n`
belongs to exactly `2` candidate sets. -/
def IsThreeTwoSetCover (I : SetCoverDecisionInstance) : Prop :=
  1 ≤ I.2 ∧ I.2 ≤ I.1.numSets ∧
    (∀ j : Fin I.1.numSets, (I.1.sets j).card = 3) ∧
    (∀ x : Fin I.1.numElems,
      (Finset.univ.filter fun j : Fin I.1.numSets ↦ x ∈ I.1.sets j).card = 2)

/-- Definitional unfolding of `IsThreeTwoSetCover`. -/
lemma isThreeTwoSetCover_def (I : SetCoverDecisionInstance) :
    IsThreeTwoSetCover I =
      (1 ≤ I.2 ∧ I.2 ≤ I.1.numSets ∧
        (∀ j : Fin I.1.numSets, (I.1.sets j).card = 3) ∧
        (∀ x : Fin I.1.numElems,
          (Finset.univ.filter fun j : Fin I.1.numSets ↦ x ∈ I.1.sets j).card = 2)) := rfl

/-- Characterization of `IsThreeTwoSetCover`. -/
@[simp, grind =]
lemma isThreeTwoSetCover_iff {I : SetCoverDecisionInstance} :
    IsThreeTwoSetCover I ↔
      1 ≤ I.2 ∧ I.2 ≤ I.1.numSets ∧
        (∀ j : Fin I.1.numSets, (I.1.sets j).card = 3) ∧
        (∀ x : Fin I.1.numElems,
          (Finset.univ.filter fun j : Fin I.1.numSets ↦ x ∈ I.1.sets j).card = 2) := Iff.rfl

/-- The $(3,2)$-Set-Cover decision language: valid $(3,2)$-Set-Cover instances admitting a set
cover of cardinality at most `I.2`. -/
def threeTwoSetCoverLanguage : Set SetCoverDecisionInstance :=
  {I | IsThreeTwoSetCover I ∧ I ∈ setCoverLanguage}

/-- Definitional unfolding of `threeTwoSetCoverLanguage`. -/
lemma threeTwoSetCoverLanguage_def :
    threeTwoSetCoverLanguage = {I | IsThreeTwoSetCover I ∧ I ∈ setCoverLanguage} := rfl

/-- Membership characterization for `threeTwoSetCoverLanguage`. -/
@[simp, grind =]
lemma mem_threeTwoSetCoverLanguage_iff {I : SetCoverDecisionInstance} :
    I ∈ threeTwoSetCoverLanguage ↔ IsThreeTwoSetCover I ∧ I ∈ setCoverLanguage := Iff.rfl

/-- Ascending sorted list of elements in `H.sets j`. -/
def sortedSetElems (H : SetCoverInstance) (j : Fin H.numSets) : List (Fin H.numElems) :=
  (H.sets j).sort (· ≤ ·)

/-- First (`0`-th) sorted element of `H.sets j`, if present. -/
def setElem0 (H : SetCoverInstance) (j : Fin H.numSets) : Option (Fin H.numElems) :=
  (sortedSetElems H j)[0]?

/-- Second (`1`-st) sorted element of `H.sets j`, if present. -/
def setElem1 (H : SetCoverInstance) (j : Fin H.numSets) : Option (Fin H.numElems) :=
  (sortedSetElems H j)[1]?

/-- Third (`2`-nd) sorted element of `H.sets j`, if present. -/
def setElem2 (H : SetCoverInstance) (j : Fin H.numSets) : Option (Fin H.numElems) :=
  (sortedSetElems H j)[2]?

lemma sortedSetElems_length_eq_three {H : SetCoverInstance} {j : Fin H.numSets}
    (hcard : (H.sets j).card = 3) :
    (sortedSetElems H j).length = 3 := by
  rw [sortedSetElems, Finset.length_sort, hcard]

private lemma sortedSetElems_pairwise_lt (H : SetCoverInstance) (j : Fin H.numSets) :
    (sortedSetElems H j).Pairwise (· < ·) := by
  have hle : (sortedSetElems H j).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hnd : (sortedSetElems H j).Nodup := Finset.sort_nodup _ _
  exact (hle.and hnd).imp fun {a b} ⟨hab, hne⟩ ↦ lt_of_le_of_ne hab hne

lemma setElem0_lt_setElem1 {H : SetCoverInstance} {j : Fin H.numSets}
    (hcard : (H.sets j).card = 3) :
    (sortedSetElems H j)[0]'(by rw [sortedSetElems_length_eq_three hcard]; omega) <
      (sortedSetElems H j)[1]'(by rw [sortedSetElems_length_eq_three hcard]; omega) :=
  List.pairwise_iff_getElem.mp (sortedSetElems_pairwise_lt H j) 0 1 _ _ (by omega)

lemma setElem1_lt_setElem2 {H : SetCoverInstance} {j : Fin H.numSets}
    (hcard : (H.sets j).card = 3) :
    (sortedSetElems H j)[1]'(by rw [sortedSetElems_length_eq_three hcard]; omega) <
      (sortedSetElems H j)[2]'(by rw [sortedSetElems_length_eq_three hcard]; omega) :=
  List.pairwise_iff_getElem.mp (sortedSetElems_pairwise_lt H j) 1 2 _ _ (by omega)

lemma mem_sets_iff_eq_setElem {H : SetCoverInstance} {j : Fin H.numSets}
    (hcard : (H.sets j).card = 3) (x : Fin H.numElems) :
    x ∈ H.sets j ↔
      some x = setElem0 H j ∨ some x = setElem1 H j ∨ some x = setElem2 H j := by
  have hlen := sortedSetElems_length_eq_three hcard
  rw [← Finset.mem_sort (r := (· ≤ ·)), ← sortedSetElems, List.mem_iff_getElem]
  simp only [setElem0, setElem1, setElem2,
    List.getElem?_eq_getElem (by omega : 0 < (sortedSetElems H j).length),
    List.getElem?_eq_getElem (by omega : 1 < (sortedSetElems H j).length),
    List.getElem?_eq_getElem (by omega : 2 < (sortedSetElems H j).length),
    Option.some.injEq]
  constructor
  · rintro ⟨idx, hlt, rfl⟩
    have hidx : idx = 0 ∨ idx = 1 ∨ idx = 2 := by omega
    rcases hidx with rfl | rfl | rfl
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩

/-- Slot index `0, 1, 2` of element `x` inside `H.sets j`. -/
def elemSlot (H : SetCoverInstance) (j : Fin H.numSets) (x : Fin H.numElems) : Fin 3 :=
  if some x = setElem0 H j then 0
  else if some x = setElem1 H j then 1
  else 2

lemma elemSlot_getElem0 {H : SetCoverInstance} {j : Fin H.numSets}
    (hcard : (H.sets j).card = 3) :
    elemSlot H j ((sortedSetElems H j)[0]'(by rw [sortedSetElems_length_eq_three hcard]; omega)) =
      0 := by
  have hlen := sortedSetElems_length_eq_three hcard
  simp [elemSlot, setElem0, hlen]

lemma elemSlot_getElem1 {H : SetCoverInstance} {j : Fin H.numSets}
    (hcard : (H.sets j).card = 3) :
    elemSlot H j ((sortedSetElems H j)[1]'(by rw [sortedSetElems_length_eq_three hcard]; omega)) =
      1 := by
  have hlen := sortedSetElems_length_eq_three hcard
  have hne : (sortedSetElems H j)[1]'(by omega) ≠ (sortedSetElems H j)[0]'(by omega) :=
    ne_of_gt (setElem0_lt_setElem1 hcard)
  simp [elemSlot, setElem0, setElem1, hlen, hne]

lemma elemSlot_getElem2 {H : SetCoverInstance} {j : Fin H.numSets}
    (hcard : (H.sets j).card = 3) :
    elemSlot H j ((sortedSetElems H j)[2]'(by rw [sortedSetElems_length_eq_three hcard]; omega)) =
      2 := by
  have hlen := sortedSetElems_length_eq_three hcard
  have h01 := setElem0_lt_setElem1 hcard
  have h12 := setElem1_lt_setElem2 hcard
  have hne0 : (sortedSetElems H j)[2]'(by omega) ≠ (sortedSetElems H j)[0]'(by omega) :=
    ne_of_gt (lt_trans h01 h12)
  have hne1 : (sortedSetElems H j)[2]'(by omega) ≠ (sortedSetElems H j)[1]'(by omega) :=
    ne_of_gt h12
  simp [elemSlot, setElem0, setElem1, hlen, hne0, hne1]

lemma elemSlot_injOn {H : SetCoverInstance} {j : Fin H.numSets}
    (hcard : (H.sets j).card = 3) {x y : Fin H.numElems}
    (hx : x ∈ H.sets j) (hy : y ∈ H.sets j)
    (heq : elemSlot H j x = elemSlot H j y) : x = y := by
  have hlen := sortedSetElems_length_eq_three hcard
  rw [mem_sets_iff_eq_setElem hcard] at hx hy
  simp only [setElem0, setElem1, setElem2,
    List.getElem?_eq_getElem (by omega : 0 < (sortedSetElems H j).length),
    List.getElem?_eq_getElem (by omega : 1 < (sortedSetElems H j).length),
    List.getElem?_eq_getElem (by omega : 2 < (sortedSetElems H j).length),
    Option.some.injEq] at hx hy
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    rw [hx, hy] at heq ⊢ <;>
    simp [elemSlot_getElem0 hcard, elemSlot_getElem1 hcard, elemSlot_getElem2 hcard] at heq ⊢

/-- Ascending sorted list of candidate sets containing element `x`. -/
def coveringSetsList (H : SetCoverInstance) (x : Fin H.numElems) : List (Fin H.numSets) :=
  (Finset.univ.filter fun j : Fin H.numSets ↦ x ∈ H.sets j).sort (· ≤ ·)

/-- Smaller index `α_x` among the two sets containing `x`, if present. -/
def firstSet (H : SetCoverInstance) (x : Fin H.numElems) : Option (Fin H.numSets) :=
  (coveringSetsList H x)[0]?

lemma firstSet_def (H : SetCoverInstance) (x : Fin H.numElems) :
    firstSet H x = (coveringSetsList H x)[0]? := rfl

/-- Larger index `β_x` among the two sets containing `x`, if present. -/
def secondSet (H : SetCoverInstance) (x : Fin H.numElems) : Option (Fin H.numSets) :=
  (coveringSetsList H x)[1]?

lemma secondSet_def (H : SetCoverInstance) (x : Fin H.numElems) :
    secondSet H x = (coveringSetsList H x)[1]? := rfl

lemma coveringSetsList_length_eq_two {H : SetCoverInstance} {x : Fin H.numElems}
    (hcard : (Finset.univ.filter fun j : Fin H.numSets ↦ x ∈ H.sets j).card = 2) :
    (coveringSetsList H x).length = 2 := by
  rw [coveringSetsList, Finset.length_sort, hcard]

private lemma coveringSetsList_pairwise_lt (H : SetCoverInstance) (x : Fin H.numElems) :
    (coveringSetsList H x).Pairwise (· < ·) := by
  have hle : (coveringSetsList H x).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hnd : (coveringSetsList H x).Nodup := Finset.sort_nodup _ _
  exact (hle.and hnd).imp fun {a b} ⟨hab, hne⟩ ↦ lt_of_le_of_ne hab hne

lemma firstSet_lt_secondSet {H : SetCoverInstance} {x : Fin H.numElems}
    (hcard : (Finset.univ.filter fun j : Fin H.numSets ↦ x ∈ H.sets j).card = 2) :
    (coveringSetsList H x)[0]'(by rw [coveringSetsList_length_eq_two hcard]; omega) <
      (coveringSetsList H x)[1]'(by rw [coveringSetsList_length_eq_two hcard]; omega) :=
  List.pairwise_iff_getElem.mp (coveringSetsList_pairwise_lt H x) 0 1 _ _ (by omega)

lemma mem_sets_iff_eq_firstSet_or_secondSet {H : SetCoverInstance} {x : Fin H.numElems}
    (hcard : (Finset.univ.filter fun j : Fin H.numSets ↦ x ∈ H.sets j).card = 2)
    (j : Fin H.numSets) :
    x ∈ H.sets j ↔ some j = firstSet H x ∨ some j = secondSet H x := by
  have hlen := coveringSetsList_length_eq_two hcard
  have hmem : x ∈ H.sets j ↔ j ∈ coveringSetsList H x := by
    rw [coveringSetsList, Finset.mem_sort, Finset.mem_filter]
    simp
  rw [hmem, List.mem_iff_getElem]
  simp only [firstSet, secondSet,
    List.getElem?_eq_getElem (by omega : 0 < (coveringSetsList H x).length),
    List.getElem?_eq_getElem (by omega : 1 < (coveringSetsList H x).length),
    Option.some.injEq]
  constructor
  · rintro ⟨idx, hlt, rfl⟩
    have hidx : idx = 0 ∨ idx = 1 := by omega
    rcases hidx with rfl | rfl
    · left; rfl
    · right; rfl
  · rintro (rfl | rfl)
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩

lemma mem_sets_firstSet {H : SetCoverInstance} {x : Fin H.numElems}
    (hcard : (Finset.univ.filter fun j : Fin H.numSets ↦ x ∈ H.sets j).card = 2) :
    x ∈ H.sets
      ((coveringSetsList H x)[0]'(by rw [coveringSetsList_length_eq_two hcard]; omega)) := by
  have hlen := coveringSetsList_length_eq_two hcard
  rw [mem_sets_iff_eq_firstSet_or_secondSet hcard]
  left
  simp [firstSet, hlen]

lemma mem_sets_secondSet {H : SetCoverInstance} {x : Fin H.numElems}
    (hcard : (Finset.univ.filter fun j : Fin H.numSets ↦ x ∈ H.sets j).card = 2) :
    x ∈ H.sets
      ((coveringSetsList H x)[1]'(by rw [coveringSetsList_length_eq_two hcard]; omega)) := by
  have hlen := coveringSetsList_length_eq_two hcard
  rw [mem_sets_iff_eq_firstSet_or_secondSet hcard]
  right
  simp [secondSet, hlen]

/-! ### Section 3.2: Structured Vertices, Gadget DAG, and Topological Rank -/

/-- Structured vertex type for the Section 3 $k$-IP reduction gadget with `m` set gadgets,
`n` element gadgets, and tail length `d = k - 3`:
- `setTail j t`: tail vertex `a_{j,t}` (`0 ≤ t < d`),
- `setNode j s`: set vertex `u_{j,s}` (`s ∈ {0,1,2,3}` for `u_{j,p_j}, u_{j,q_j}, u_{j,r_j}, u_j`),
- `elemTail1 i t`: first branch tail vertex `b1_{i,t}` (`0 ≤ t < d`),
- `elemTail2 i t`: second branch tail vertex `b2_{i,t}` (`0 ≤ t < d`),
- `elemNode i s`: element vertex (`s = 0,1,2,3` for `v_{i,1}, v_{i,2}, v_{i,3}, v_{i,4}`). -/
inductive KIPVertex (m n d : ℕ) : Type
  | setTail (j : Fin m) (t : Fin d)
  | setNode (j : Fin m) (s : Fin 4)
  | elemTail1 (i : Fin n) (t : Fin d)
  | elemTail2 (i : Fin n) (t : Fin d)
  | elemNode (i : Fin n) (s : Fin 4)
deriving DecidableEq

/-- Total vertex count `m * (d + 4) + n * (2 * d + 4)` of the Section 3 gadget DAG (`d = k - 3`). -/
def kipNumVerts (k : ℕ) (I : SetCoverDecisionInstance) : ℕ :=
  I.1.numSets * ((k - 3) + 4) + I.1.numElems * (2 * (k - 3) + 4)

/-- Forward coordinate map from `KIPVertex m n d` into `Fin (m * (d + 4) + n * (2 * d + 4))`. -/
def kipVertexToFin {m n d : ℕ} : KIPVertex m n d → Fin (m * (d + 4) + n * (2 * d + 4))
  | .setTail j t =>
      ⟨j.1 * (d + 4) + t.1, by
        have h1 : (j.1 + 1) * (d + 4) ≤ m * (d + 4) := Nat.mul_le_mul_right _ j.2
        have h2 := t.2
        have h3 : j.1 * (d + 4) + (d + 4) = (j.1 + 1) * (d + 4) := by ring
        omega⟩
  | .setNode j s =>
      ⟨j.1 * (d + 4) + d + s.1, by
        have h1 : (j.1 + 1) * (d + 4) ≤ m * (d + 4) := Nat.mul_le_mul_right _ j.2
        have h2 := s.2
        have h3 : j.1 * (d + 4) + (d + 4) = (j.1 + 1) * (d + 4) := by ring
        omega⟩
  | .elemTail1 i t =>
      ⟨m * (d + 4) + i.1 * (2 * d + 4) + t.1, by
        have h1 : (i.1 + 1) * (2 * d + 4) ≤ n * (2 * d + 4) := Nat.mul_le_mul_right _ i.2
        have h2 := t.2
        have h3 : i.1 * (2 * d + 4) + (2 * d + 4) = (i.1 + 1) * (2 * d + 4) := by ring
        omega⟩
  | .elemTail2 i t =>
      ⟨m * (d + 4) + i.1 * (2 * d + 4) + d + t.1, by
        have h1 : (i.1 + 1) * (2 * d + 4) ≤ n * (2 * d + 4) := Nat.mul_le_mul_right _ i.2
        have h2 := t.2
        have h3 : i.1 * (2 * d + 4) + (2 * d + 4) = (i.1 + 1) * (2 * d + 4) := by ring
        omega⟩
  | .elemNode i s =>
      ⟨m * (d + 4) + i.1 * (2 * d + 4) + 2 * d + s.1, by
        have h1 : (i.1 + 1) * (2 * d + 4) ≤ n * (2 * d + 4) := Nat.mul_le_mul_right _ i.2
        have h2 := s.2
        have h3 : i.1 * (2 * d + 4) + (2 * d + 4) = (i.1 + 1) * (2 * d + 4) := by ring
        omega⟩

/-- Inverse coordinate map from `Fin (m * (d + 4) + n * (2 * d + 4))` to `KIPVertex m n d`. -/
def kipVertexOfFin {m n d : ℕ} (x : Fin (m * (d + 4) + n * (2 * d + 4))) : KIPVertex m n d :=
  if hx : x.1 < m * (d + 4) then
    let j : Fin m := ⟨x.1 / (d + 4), Nat.div_lt_of_lt_mul (Nat.mul_comm m (d + 4) ▸ hx)⟩
    let r := x.1 % (d + 4)
    if hr : r < d then .setTail j ⟨r, hr⟩
    else .setNode j ⟨r - d, by have := Nat.mod_lt x.1 (by omega : 0 < d + 4); omega⟩
  else
    let y := x.1 - m * (d + 4)
    have hy : y < n * (2 * d + 4) := by have := x.2; omega
    let i : Fin n := ⟨y / (2 * d + 4), Nat.div_lt_of_lt_mul (Nat.mul_comm n (2 * d + 4) ▸ hy)⟩
    let r := y % (2 * d + 4)
    if hr1 : r < d then .elemTail1 i ⟨r, hr1⟩
    else if hr2 : r < 2 * d then .elemTail2 i ⟨r - d, by omega⟩
    else .elemNode i ⟨r - 2 * d, by have := Nat.mod_lt y (by omega : 0 < 2 * d + 4); omega⟩

lemma kipVertex_left_inv {m n d : ℕ} (v : KIPVertex m n d) :
    kipVertexOfFin (kipVertexToFin v) = v := by
  cases v with
  | setTail j t =>
    have hlt : j.1 * (d + 4) + t.1 < m * (d + 4) := by
      have h1 : (j.1 + 1) * (d + 4) ≤ m * (d + 4) := Nat.mul_le_mul_right _ j.2
      have h2 := t.2
      have h3 : j.1 * (d + 4) + (d + 4) = (j.1 + 1) * (d + 4) := by ring
      omega
    have hd : (j.1 * (d + 4) + t.1) / (d + 4) = j.1 := by
      rw [Nat.mul_comm j.1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    have hm : (j.1 * (d + 4) + t.1) % (d + 4) = t.1 := by
      rw [Nat.mul_comm j.1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp [kipVertexOfFin, kipVertexToFin, hlt, hd, hm, t.2]
  | setNode j s =>
    have hlt : j.1 * (d + 4) + d + s.1 < m * (d + 4) := by
      have h1 : (j.1 + 1) * (d + 4) ≤ m * (d + 4) := Nat.mul_le_mul_right _ j.2
      have h2 := s.2
      have h3 : j.1 * (d + 4) + (d + 4) = (j.1 + 1) * (d + 4) := by ring
      omega
    have hd : (j.1 * (d + 4) + d + s.1) / (d + 4) = j.1 := by
      rw [show j.1 * (d + 4) + d + s.1 = (d + 4) * j.1 + (d + s.1) by ring,
        Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    have hm : (j.1 * (d + 4) + d + s.1) % (d + 4) = d + s.1 := by
      rw [show j.1 * (d + 4) + d + s.1 = (d + 4) * j.1 + (d + s.1) by ring,
        Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hnot : ¬ d + s.1 < d := by omega
    simp [kipVertexOfFin, kipVertexToFin, hlt, hd, hm, hnot]
  | elemTail1 i t =>
    have hge : ¬ m * (d + 4) + i.1 * (2 * d + 4) + t.1 < m * (d + 4) := by omega
    have hsub : m * (d + 4) + i.1 * (2 * d + 4) + t.1 - m * (d + 4) =
        i.1 * (2 * d + 4) + t.1 := by omega
    have hd : (i.1 * (2 * d + 4) + t.1) / (2 * d + 4) = i.1 := by
      rw [Nat.mul_comm i.1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    have hm : (i.1 * (2 * d + 4) + t.1) % (2 * d + 4) = t.1 := by
      rw [Nat.mul_comm i.1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp [kipVertexOfFin, kipVertexToFin, hge, hsub, hd, hm, t.2]
  | elemTail2 i t =>
    have hge : ¬ m * (d + 4) + i.1 * (2 * d + 4) + d + t.1 < m * (d + 4) := by omega
    have hsub : m * (d + 4) + i.1 * (2 * d + 4) + d + t.1 - m * (d + 4) =
        i.1 * (2 * d + 4) + (d + t.1) := by omega
    have hd : (i.1 * (2 * d + 4) + (d + t.1)) / (2 * d + 4) = i.1 := by
      rw [Nat.mul_comm i.1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    have hm : (i.1 * (2 * d + 4) + (d + t.1)) % (2 * d + 4) = d + t.1 := by
      rw [Nat.mul_comm i.1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hn1 : ¬ d + t.1 < d := by omega
    have hn2 : d + t.1 < 2 * d := by omega
    simp [kipVertexOfFin, kipVertexToFin, hge, hsub, hd, hm, hn1, hn2]
  | elemNode i s =>
    have hge : ¬ m * (d + 4) + i.1 * (2 * d + 4) + 2 * d + s.1 < m * (d + 4) := by omega
    have hsub : m * (d + 4) + i.1 * (2 * d + 4) + 2 * d + s.1 - m * (d + 4) =
        i.1 * (2 * d + 4) + (2 * d + s.1) := by omega
    have hd : (i.1 * (2 * d + 4) + (2 * d + s.1)) / (2 * d + 4) = i.1 := by
      rw [Nat.mul_comm i.1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    have hm : (i.1 * (2 * d + 4) + (2 * d + s.1)) % (2 * d + 4) = 2 * d + s.1 := by
      rw [Nat.mul_comm i.1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hn1 : ¬ 2 * d + s.1 < d := by omega
    have hn2 : ¬ 2 * d + s.1 < 2 * d := by omega
    simp [kipVertexOfFin, kipVertexToFin, hge, hsub, hd, hm, hn1, hn2]

lemma kipVertex_right_inv {m n d : ℕ} (x : Fin (m * (d + 4) + n * (2 * d + 4))) :
    kipVertexToFin (kipVertexOfFin x) = x := by
  ext
  dsimp only [kipVertexOfFin]
  split_ifs with hx hr hr1 hr2
  · simp only [kipVertexToFin]
    have hdm := Nat.div_add_mod x.1 (d + 4)
    rw [Nat.mul_comm (x.1 / (d + 4)) (d + 4)]
    omega
  · simp only [kipVertexToFin]
    have hdm := Nat.div_add_mod x.1 (d + 4)
    rw [Nat.mul_comm (x.1 / (d + 4)) (d + 4)]
    omega
  · simp only [kipVertexToFin]
    have hdm := Nat.div_add_mod (x.1 - m * (d + 4)) (2 * d + 4)
    rw [Nat.mul_comm ((x.1 - m * (d + 4)) / (2 * d + 4)) (2 * d + 4)]
    omega
  · simp only [kipVertexToFin]
    have hdm := Nat.div_add_mod (x.1 - m * (d + 4)) (2 * d + 4)
    rw [Nat.mul_comm ((x.1 - m * (d + 4)) / (2 * d + 4)) (2 * d + 4)]
    omega
  · simp only [kipVertexToFin]
    have hdm := Nat.div_add_mod (x.1 - m * (d + 4)) (2 * d + 4)
    rw [Nat.mul_comm ((x.1 - m * (d + 4)) / (2 * d + 4)) (2 * d + 4)]
    omega

/-- Explicit equivalence between structured gadget vertices and `Fin (kipNumVerts k I)`. -/
def kipVertexEquiv (k : ℕ) (I : SetCoverDecisionInstance) :
    KIPVertex I.1.numSets I.1.numElems (k - 3) ≃ Fin (kipNumVerts k I) where
  toFun := kipVertexToFin
  invFun := kipVertexOfFin
  left_inv := kipVertex_left_inv
  right_inv := kipVertex_right_inv

/-- Directed adjacency relation on structured vertices `KIPVertex` of the Section 3 gadget. -/
def kipVertexAdj (k : ℕ) (I : SetCoverDecisionInstance) :
    KIPVertex I.1.numSets I.1.numElems (k - 3) →
      KIPVertex I.1.numSets I.1.numElems (k - 3) → Prop
  | .setTail j t, .setTail j' t' => j = j' ∧ t.1 + 1 = t'.1
  | .setTail j t, .setNode j' s => j = j' ∧ t.1 + 1 = k - 3 ∧ s = 0
  | .setNode j s, .setNode j' s' => j = j' ∧ s.1 + 1 = s'.1
  | .elemTail1 i t, .elemTail1 i' t' => i = i' ∧ t.1 + 1 = t'.1
  | .elemTail1 i t, .elemNode i' s => i = i' ∧ t.1 + 1 = k - 3 ∧ s = 0
  | .elemNode i s, .elemNode i' s' =>
      i = i' ∧ ((s = 0 ∧ s' = 2) ∨ (s = 2 ∧ s' = 3) ∨ (s = 1 ∧ s' = 3))
  | .elemTail2 i t, .elemTail2 i' t' => i = i' ∧ t.1 + 1 = t'.1
  | .elemTail2 i t, .elemNode i' s => i = i' ∧ t.1 + 1 = k - 3 ∧ s = 1
  | .elemNode i s, .setNode j s' =>
      s = 3 ∧ (some j = firstSet I.1 i ∨ some j = secondSet I.1 i) ∧
        s' = (elemSlot I.1 j i).castSucc
  | _, _ => False

lemma kipVertexAdj_def (k : ℕ) (I : SetCoverDecisionInstance)
    (u v : KIPVertex I.1.numSets I.1.numElems (k - 3)) :
    kipVertexAdj k I u v =
      match u, v with
      | .setTail j t, .setTail j' t' => j = j' ∧ t.1 + 1 = t'.1
      | .setTail j t, .setNode j' s => j = j' ∧ t.1 + 1 = k - 3 ∧ s = 0
      | .setNode j s, .setNode j' s' => j = j' ∧ s.1 + 1 = s'.1
      | .elemTail1 i t, .elemTail1 i' t' => i = i' ∧ t.1 + 1 = t'.1
      | .elemTail1 i t, .elemNode i' s => i = i' ∧ t.1 + 1 = k - 3 ∧ s = 0
      | .elemNode i s, .elemNode i' s' =>
          i = i' ∧ ((s = 0 ∧ s' = 2) ∨ (s = 2 ∧ s' = 3) ∨ (s = 1 ∧ s' = 3))
      | .elemTail2 i t, .elemTail2 i' t' => i = i' ∧ t.1 + 1 = t'.1
      | .elemTail2 i t, .elemNode i' s => i = i' ∧ t.1 + 1 = k - 3 ∧ s = 1
      | .elemNode i s, .setNode j s' =>
          s = 3 ∧ (some j = firstSet I.1 i ∨ some j = secondSet I.1 i) ∧
            s' = (elemSlot I.1 j i).castSucc
      | _, _ => False := by
  cases u <;> cases v <;> rfl

/-- Underlying directed graph of the Section 3 reduction gadget on `Fin (kipNumVerts k I)`. -/
def kipReductionDigraph (k : ℕ) (I : SetCoverDecisionInstance) :
    Digraph (Fin (kipNumVerts k I)) where
  Adj x y := kipVertexAdj k I ((kipVertexEquiv k I).symm x) ((kipVertexEquiv k I).symm y)

lemma kipReductionDigraph_adj_iff (k : ℕ) (I : SetCoverDecisionInstance)
    (x y : Fin (kipNumVerts k I)) :
    (kipReductionDigraph k I).Adj x y ↔
      kipVertexAdj k I ((kipVertexEquiv k I).symm x) ((kipVertexEquiv k I).symm y) :=
  Iff.rfl

/-- Section 3 gadget weighted finite directed graph `G_k(I)` with uniform unit arc weights. -/
def kipReductionGraph (k : ℕ) (I : SetCoverDecisionInstance) : WeightedFinDigraph where
  numVerts := kipNumVerts k I
  digraph := kipReductionDigraph k I
  weight := fun _ _ ↦ 1

@[simp]
lemma kipReductionGraph_numVerts (k : ℕ) (I : SetCoverDecisionInstance) :
    (kipReductionGraph k I).numVerts = kipNumVerts k I := rfl

@[simp]
lemma kipReductionGraph_digraph (k : ℕ) (I : SetCoverDecisionInstance) :
    (kipReductionGraph k I).digraph = kipReductionDigraph k I := rfl

/-- Section 3 target threshold `(k + 1)! ^ (2n + m - τ)`. -/
def kipReductionTarget (k : ℕ) (I : SetCoverDecisionInstance) : ℕ :=
  (Nat.factorial (k + 1)) ^ (2 * I.1.numElems + I.1.numSets - I.2)

/-- Section 3 Karp reduction mapping `(I, k)` to the $k$-IP decision instance
`⟨kipReductionGraph k I, kipReductionTarget k I⟩`. -/
def kipReduction (k : ℕ) (I : SetCoverDecisionInstance) : KIPInstance :=
  ⟨kipReductionGraph k I, kipReductionTarget k I⟩

@[simp]
lemma kipReduction_graph (k : ℕ) (I : SetCoverDecisionInstance) :
    (kipReduction k I).graph = kipReductionGraph k I := rfl

@[simp]
lemma kipReduction_target (k : ℕ) (I : SetCoverDecisionInstance) :
    (kipReduction k I).target = kipReductionTarget k I := rfl

@[simp]
lemma kipReductionDigraph_adj_equiv (k : ℕ) (I : SetCoverDecisionInstance)
    (u v : KIPVertex I.1.numSets I.1.numElems (k - 3)) :
    (kipReductionDigraph k I).Adj (kipVertexEquiv k I u) (kipVertexEquiv k I v) ↔
      kipVertexAdj k I u v := by
  simp [kipReductionDigraph]

lemma kipReductionGraph_adj_equiv (k : ℕ) (I : SetCoverDecisionInstance)
    (u v : KIPVertex I.1.numSets I.1.numElems (k - 3)) :
    (kipReductionGraph k I).digraph.Adj (kipVertexEquiv k I u) (kipVertexEquiv k I v) ↔
      kipVertexAdj k I u v :=
  kipReductionDigraph_adj_equiv k I u v

/-- Topological rank function witnessing acyclicity (`b1/b2/v` in `0..d+2`, `a/u` in `3..d+6`). -/
def kipRank {m n d : ℕ} : KIPVertex m n d → ℕ
  | .setTail _ t => 3 + t.1
  | .setNode _ s => 3 + d + s.1
  | .elemTail1 _ t => t.1
  | .elemTail2 _ t => 1 + t.1
  | .elemNode _ 0 => d
  | .elemNode _ 1 => d + 1
  | .elemNode _ 2 => d + 1
  | .elemNode _ 3 => d + 2

lemma kipRank_def {m n d : ℕ} (u : KIPVertex m n d) :
    kipRank u =
      match u with
      | .setTail _ t => 3 + t.1
      | .setNode _ s => 3 + d + s.1
      | .elemTail1 _ t => t.1
      | .elemTail2 _ t => 1 + t.1
      | .elemNode _ 0 => d
      | .elemNode _ 1 => d + 1
      | .elemNode _ 2 => d + 1
      | .elemNode _ 3 => d + 2 := by
  cases u with
  | elemNode _ s => fin_cases s <;> rfl
  | _ => rfl

lemma kipRank_lt_of_kipVertexAdj {k : ℕ} {I : SetCoverDecisionInstance}
    {u v : KIPVertex I.1.numSets I.1.numElems (k - 3)}
    (hadj : kipVertexAdj k I u v) :
    kipRank u < kipRank v := by
  cases u <;> cases v <;> simp only [kipVertexAdj] at hadj
  · simp only [kipRank]; omega
  · rcases hadj with ⟨-, ht, rfl⟩; simp only [kipRank]; omega
  · simp only [kipRank]; omega
  · simp only [kipRank]; omega
  · rcases hadj with ⟨-, ht, rfl⟩; simp only [kipRank]; omega
  · simp only [kipRank]; omega
  · rcases hadj with ⟨-, ht, rfl⟩; simp only [kipRank]; omega
  · rcases hadj with ⟨rfl, _⟩; simp only [kipRank]; omega
  · rcases hadj with ⟨-, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;> simp only [kipRank] <;> omega

/-- Every gadget graph `kipReductionGraph k I` is a directed acyclic graph. -/
theorem kipReductionGraph_isDAG (k : ℕ) (I : SetCoverDecisionInstance) :
    (kipReductionGraph k I).IsDAG := by
  rw [WeightedFinDigraph.isDAG_iff]
  have hmono : ∀ x y : Fin (kipNumVerts k I),
      Relation.TransGen (kipReductionGraph k I).digraph.Adj x y →
        kipRank ((kipVertexEquiv k I).symm x) < kipRank ((kipVertexEquiv k I).symm y) := by
    intro x y hxy
    induction hxy with
    | single hadj => exact kipRank_lt_of_kipVertexAdj hadj
    | tail _ hadj ih => exact ih.trans (kipRank_lt_of_kipVertexAdj hadj)
  intro v hv
  exact Nat.lt_irrefl _ (hmono v v hv)

end Papers.arxiv_2503_13398

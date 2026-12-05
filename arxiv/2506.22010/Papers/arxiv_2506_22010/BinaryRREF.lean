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

public import Papers.arxiv_2506_22010.LinearTruncation
public import Mathlib.LinearAlgebra.Matrix.Rank

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Binary RREF, Exact Rank, and Kernel Basis

This module implements deterministic polynomial-time reduced row echelon form (RREF) over `𝔽₂`
(`ZMod 2`) on bit-row matrices, yielding two ingredients for Proposition 1 (`prop:hardtodecide`)
of Matthias Bentert, Fedor V. Fomin, Petr A. Golovach, and Laure Morelle, *Fault-Tolerant Matroid
Bases* (`arXiv:2506.22010`):

1. **Exact binary matroid rank** (`binaryColsRank`): computes `(vectorMatroid (ZMod 2) ...).rank`
   in polynomial time so that the reduction from `Rank h-Reduction` to `LinearMatroidHasFTBᶜ`
   determines the exact truncation target `s = r - h + 1`.
2. **Exact kernel / dual-representation basis** (`kernelBasisCols`): given a binary matrix `B`,
   computes columns of a full-row-rank matrix `C` whose rowspace equals `ker(B.mulVecLin)`.
   Deleting any column set `X` drops the rank of `C` by exactly `|X| - rank(B|_X)`, providing a
   direct polynomial-time cographic representation of any graph's incidence matrix for the `W[1]`-
   and `NP`-hardness reduction from `Clique` to `BinaryRankReduction`.

## Main definitions

- `rrefBinary`: incremental Gaussian elimination to reduced row echelon form over `ZMod 2`.
- `freeColsOf`, `kernelBasisCols`: non-pivot columns and columns of the kernel-basis matrix.
- `binaryColsRank`: exact rank `(rrefBinary d cols).length` of a binary column matrix.
- `rowVecZ2`: interpretation of a bit list as a vector in `Fin m → ZMod 2`.

## Main results

- `rrefBinary_spec`: `rrefBinary` preserves row span, produces linearly independent rows in RREF,
  and has length equal to the row-space finrank.
- `binaryColsRank_eq_rank`: `binaryColsRank d cols` equals the matroid rank of `binaryColVec`.
- `kernelBasisCols_rank_drop`: deleting `X` from `kernelBasisCols m (rrefBinary m rows)` drops the
  binary matroid rank by exactly `X.card - rank(B|_X)`.
- `computableInPolyTime_rrefBinary`, `computableInPolyTime_freeColsOf`,
  `computableInPolyTime_kernelBasisCols`, `computableInPolyTime_binaryColsRank`: polynomial-time
  computability of all constructions.
-/

public section

open Finset Cslib.BitString Turing.MultiTapeTM
open scoped Matroid Matrix

namespace Papers.arxiv_2506_22010

section BinaryRREF

/-! ### Executable Binary RREF and Kernel-Basis Definitions -/

/-- Pad or truncate a bit list to exact width `m`. -/
@[expose] def padBitsWidth (m : ℕ) (v : List Bool) : List Bool :=
  (List.range m).map fun j ↦ v.getD j false

/-- Bitwise XOR of two bit lists, normalized to exact width `m`. -/
@[expose] def xorBitsWidth (m : ℕ) (a b : List Bool) : List Bool :=
  (List.range m).map fun j ↦ xor (a.getD j false) (b.getD j false)

/-- Reduce a bit row `v` against an existing list of `(pivotCol, pivotRow)` pairs over `𝔽₂`. -/
@[expose] def reduceByPivots (m : ℕ) (pivots : List (ℕ × List Bool)) (v : List Bool) : List Bool :=
  pivots.foldl
    (fun cur pr ↦ if cur.getD pr.1 false then xorBitsWidth m cur pr.2 else cur)
    (padBitsWidth m v)

/-- Insert one bit row `v` into an RREF pivot list `pivots` of width `m`, back-eliminating the new
pivot column from all existing pivot rows. -/
@[expose] def rrefStep (m : ℕ) (pivots : List (ℕ × List Bool)) (v : List Bool) :
    List (ℕ × List Bool) :=
  let v' := reduceByPivots m pivots v
  match (List.range m).find? fun q ↦ v'.getD q false with
  | none => pivots
  | some q =>
    (pivots.map fun pr ↦
      (pr.1, if pr.2.getD q false then xorBitsWidth m pr.2 v' else pr.2)) ++ [(q, v')]

/-- Compute a reduced row echelon pivot list `(pivotCol, pivotRow)` for a list of width-`m` bit
rows over `𝔽₂`. -/
@[expose] def rrefBinary (m : ℕ) (rows : List (List Bool)) : List (ℕ × List Bool) :=
  rows.foldl (rrefStep m) []

/-- The list of non-pivot (free) column indices in `{0, ..., m - 1}` for an RREF pivot list. -/
@[expose] def freeColsOf (m : ℕ) (pivots : List (ℕ × List Bool)) : List ℕ :=
  (List.range m).filter fun j ↦ !(pivots.any fun pr ↦ pr.1 == j)

/-- Columns of the `d × m` kernel-basis matrix (`d = (freeColsOf m pivots).length`) whose rowspace
equals the kernel of the RREF pivot matrix. Column `e < m` has length `d`, with bit `i` equal to
`prow[freeCols[i]]` if `(e, prow) ∈ pivots`, or `freeCols[i] == e` if `e` is free. -/
@[expose] def kernelBasisCols (m : ℕ) (pivots : List (ℕ × List Bool)) : List (List Bool) :=
  let frees := freeColsOf m pivots
  (List.range m).map fun e ↦
    match pivots.find? fun pr ↦ pr.1 == e with
    | some (_, prow) => frees.map fun f ↦ prow.getD f false
    | none => frees.map fun f ↦ f == e

/-- Exact rank over `ZMod 2` of a binary column matrix of ambient dimension `d`. -/
@[expose] def binaryColsRank (d : ℕ) (cols : List (List Bool)) : ℕ :=
  (rrefBinary d cols).length

/-- Vector interpretation of a bit list in `Fin m → ZMod 2`. -/
@[expose] def rowVecZ2 (m : ℕ) (r : List Bool) : Fin m → ZMod 2 :=
  fun j ↦ bitEquiv.symm (r.getD j.1 false)

/-- Entrywise evaluation of `rowVecZ2`. -/
theorem rowVecZ2_apply (m : ℕ) (r : List Bool) (j : Fin m) :
    rowVecZ2 m r j = bitEquiv.symm (r.getD j.1 false) :=
  rfl

/-- Reduced row echelon invariant for a width-`m` pivot list `pivots`. -/
@[expose] def IsRREF (m : ℕ) (pivots : List (ℕ × List Bool)) : Prop :=
  (∀ pr ∈ pivots, pr.1 < m ∧ pr.2.length = m ∧ pr.2.getD pr.1 false = true) ∧
  (pivots.map Prod.fst).Nodup ∧
  (∀ i (hi : i < pivots.length) j (hj : j < pivots.length),
    i ≠ j → (pivots[i]'hi).2.getD (pivots[j]'hj).1 false = false)

/-! ### Bit-Vector & RREF Algebra -/

private theorem bitEquiv_symm_xor (a b : Bool) :
    bitEquiv.symm (xor a b) = bitEquiv.symm a + bitEquiv.symm b := by
  cases a <;> cases b <;> decide

private theorem length_padBitsWidth (m : ℕ) (v : List Bool) : (padBitsWidth m v).length = m := by
  simp [padBitsWidth]

private theorem getD_padBitsWidth {m j : ℕ} (v : List Bool) (hj : j < m) :
    (padBitsWidth m v).getD j false = v.getD j false := by
  unfold padBitsWidth
  rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]

private theorem rowVecZ2_padBitsWidth (m : ℕ) (v : List Bool) :
    rowVecZ2 m (padBitsWidth m v) = rowVecZ2 m v := by
  funext j
  simp only [rowVecZ2, getD_padBitsWidth v j.2]

private theorem length_xorBitsWidth (m : ℕ) (a b : List Bool) :
    (xorBitsWidth m a b).length = m := by
  simp [xorBitsWidth]

private theorem getD_xorBitsWidth {m j : ℕ} (a b : List Bool) (hj : j < m) :
    (xorBitsWidth m a b).getD j false = xor (a.getD j false) (b.getD j false) := by
  unfold xorBitsWidth
  rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]

private theorem rowVecZ2_xorBitsWidth (m : ℕ) (a b : List Bool) :
    rowVecZ2 m (xorBitsWidth m a b) = rowVecZ2 m a + rowVecZ2 m b := by
  funext j
  simp only [rowVecZ2, Pi.add_apply, getD_xorBitsWidth a b j.2, bitEquiv_symm_xor]

private theorem zmod2_add_self {m : ℕ} (u : Fin m → ZMod 2) : u + u = 0 := by
  funext j
  change u j + u j = 0
  generalize u j = x
  fin_cases x <;> decide

/-- Helper: `reduceByPivots` produces a length-`m` vector congruent to `v` modulo `span(pivots)`
that vanishes at every pivot column of an RREF list. -/
private theorem reduceByPivots_spec {m : ℕ} {pivots : List (ℕ × List Bool)}
    (hrref : IsRREF m pivots) (v : List Bool) :
    (reduceByPivots m pivots v).length = m ∧
    (rowVecZ2 m (reduceByPivots m pivots v) + rowVecZ2 m v) ∈
      Submodule.span (ZMod 2) {rowVecZ2 m pr.2 | pr ∈ pivots} ∧
    ∀ pr ∈ pivots, (reduceByPivots m pivots v).getD pr.1 false = false := by
  have hfold : ∀ (L : List (ℕ × List Bool)),
      (∀ pr ∈ L, pr ∈ pivots) →
      ∀ (cur : List Bool), cur.length = m →
      (cur_out : List Bool) →
      cur_out = L.foldl
        (fun c pr ↦ if c.getD pr.1 false then xorBitsWidth m c pr.2 else c) cur →
      cur_out.length = m ∧
      (rowVecZ2 m cur_out + rowVecZ2 m cur) ∈
        Submodule.span (ZMod 2) {rowVecZ2 m pr.2 | pr ∈ pivots} ∧
      (∀ q < m, (∀ pr ∈ L, pr.2.getD q false = false) →
        cur.getD q false = false → cur_out.getD q false = false) ∧
      (∀ i (hi : i < L.length),
        (∀ j (hj : j < L.length), i < j → (L[j]'hj).2.getD (L[i]'hi).1 false = false) →
        cur_out.getD (L[i]'hi).1 false = false) := by
    intro L
    induction L with
    | nil =>
      intro _ cur hlen cur_out hout
      subst hout
      refine ⟨hlen, ?_, fun q _ _ hq ↦ hq, fun _ hi ↦ by simp at hi⟩
      rw [zmod2_add_self]
      exact Submodule.zero_mem _
    | cons hd tl ih =>
      intro hsub cur hlen cur_out hout
      have hhd_mem : hd ∈ pivots := hsub hd (List.mem_cons_self ..)
      have hhd_spec := hrref.1 hd hhd_mem
      let cur1 := if cur.getD hd.1 false then xorBitsWidth m cur hd.2 else cur
      have hcur1_len : cur1.length = m := by
        dsimp only [cur1]
        split_ifs
        · exact length_xorBitsWidth m cur hd.2
        · exact hlen
      have hcur1_diff : rowVecZ2 m cur1 + rowVecZ2 m cur ∈
          Submodule.span (ZMod 2) {rowVecZ2 m pr.2 | pr ∈ pivots} := by
        dsimp only [cur1]
        split_ifs
        · rw [rowVecZ2_xorBitsWidth, add_comm (rowVecZ2 m cur), add_assoc, zmod2_add_self, add_zero]
          exact Submodule.subset_span ⟨hd, hhd_mem, rfl⟩
        · rw [zmod2_add_self]
          exact Submodule.zero_mem _
      have hcur1_hd : cur1.getD hd.1 false = false := by
        dsimp only [cur1]
        split_ifs with hbit
        · rw [getD_xorBitsWidth cur hd.2 hhd_spec.1, hbit, hhd_spec.2.2]; rfl
        · exact Bool.eq_false_iff.mpr hbit
      have hrec := ih (fun pr hpr ↦ hsub pr (List.mem_cons_of_mem _ hpr)) cur1 hcur1_len
        cur_out (by simpa [cur1] using hout)
      refine ⟨hrec.1, ?_, ?_, ?_⟩
      · have heq : rowVecZ2 m cur_out + rowVecZ2 m cur =
            (rowVecZ2 m cur_out + rowVecZ2 m cur1) + (rowVecZ2 m cur1 + rowVecZ2 m cur) := by
          have : rowVecZ2 m cur1 + rowVecZ2 m cur1 = 0 := zmod2_add_self _
          calc rowVecZ2 m cur_out + rowVecZ2 m cur
              = rowVecZ2 m cur_out + (0 + rowVecZ2 m cur) := by rw [zero_add]
            _ = rowVecZ2 m cur_out + ((rowVecZ2 m cur1 + rowVecZ2 m cur1) + rowVecZ2 m cur) := by
                  rw [this]
            _ = (rowVecZ2 m cur_out + rowVecZ2 m cur1) + (rowVecZ2 m cur1 + rowVecZ2 m cur) := by
                  abel
        rw [heq]
        exact Submodule.add_mem _ hrec.2.1 hcur1_diff
      · intro q hqm hzero hcur_q
        refine hrec.2.2.1 q hqm (fun pr hpr ↦ hzero pr (List.mem_cons_of_mem _ hpr)) ?_
        dsimp only [cur1]
        split_ifs
        · rw [getD_xorBitsWidth cur hd.2 hqm, hcur_q, hzero hd (List.mem_cons_self ..)]; rfl
        · exact hcur_q
      · intro i hi hfuture
        cases i with
        | zero =>
          refine hrec.2.2.1 hd.1 hhd_spec.1 (fun pr hpr ↦ ?_) hcur1_hd
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hpr
          exact hfuture (j + 1) (by simpa using hj) (Nat.zero_lt_succ j)
        | succ i' =>
          have hi' : i' < tl.length := by simpa using hi
          refine hrec.2.2.2 i' hi' fun j hj hij ↦ ?_
          exact hfuture (j + 1) (by simpa using hj) (Nat.succ_lt_succ hij)
  have hmain := hfold pivots (fun _ h ↦ h) (padBitsWidth m v) (length_padBitsWidth m v)
    (reduceByPivots m pivots v) rfl
  refine ⟨hmain.1, by have h1 := hmain.2.1; rwa [rowVecZ2_padBitsWidth] at h1, fun pr hpr ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hpr
  exact hmain.2.2.2 i hi fun j hj hij ↦ hrref.2.2 j hj i hi (Nat.ne_of_gt hij)

/-- `rrefStep` preserves `IsRREF`, updates the row span by inserting `rowVecZ2 m v`, and grows the
pivot list by at most `1`. -/
private theorem rrefStep_spec {m : ℕ} {pivots : List (ℕ × List Bool)} (hrref : IsRREF m pivots)
    (v : List Bool) :
    IsRREF m (rrefStep m pivots v) ∧
    Submodule.span (ZMod 2) {rowVecZ2 m pr.2 | pr ∈ rrefStep m pivots v} =
      Submodule.span (ZMod 2) (insert (rowVecZ2 m v) {rowVecZ2 m pr.2 | pr ∈ pivots}) ∧
    (rrefStep m pivots v).length ≤ pivots.length + 1 := by
  obtain ⟨hv'_len, hv'_diff, hv'_zero⟩ := reduceByPivots_spec hrref v
  set v' := reduceByPivots m pivots v
  have hspan_v' :
      Submodule.span (ZMod 2) (insert (rowVecZ2 m v') {rowVecZ2 m pr.2 | pr ∈ pivots}) =
      Submodule.span (ZMod 2) (insert (rowVecZ2 m v) {rowVecZ2 m pr.2 | pr ∈ pivots}) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro w (rfl | hw)
      · have hsub : Submodule.span (ZMod 2) {rowVecZ2 m pr.2 | pr ∈ pivots} ≤
            Submodule.span (ZMod 2) (insert (rowVecZ2 m v) {rowVecZ2 m pr.2 | pr ∈ pivots}) :=
          Submodule.span_mono (Set.subset_insert _ _)
        have h1 := hsub hv'_diff
        have h2 : rowVecZ2 m v ∈
            Submodule.span (ZMod 2) (insert (rowVecZ2 m v) {rowVecZ2 m pr.2 | pr ∈ pivots}) :=
          Submodule.subset_span (Set.mem_insert _ _)
        have hsum := Submodule.add_mem _ h1 h2
        rw [add_assoc, zmod2_add_self, add_zero] at hsum
        exact hsum
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ hw)
    · rw [Submodule.span_le]
      rintro w (rfl | hw)
      · have hsub : Submodule.span (ZMod 2) {rowVecZ2 m pr.2 | pr ∈ pivots} ≤
            Submodule.span (ZMod 2) (insert (rowVecZ2 m v') {rowVecZ2 m pr.2 | pr ∈ pivots}) :=
          Submodule.span_mono (Set.subset_insert _ _)
        have h1 := hsub hv'_diff
        have h2 : rowVecZ2 m v' ∈
            Submodule.span (ZMod 2) (insert (rowVecZ2 m v') {rowVecZ2 m pr.2 | pr ∈ pivots}) :=
          Submodule.subset_span (Set.mem_insert _ _)
        have hsum := Submodule.add_mem _ h2 h1
        rw [← add_assoc, zmod2_add_self, zero_add] at hsum
        exact hsum
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ hw)
  unfold rrefStep
  dsimp only
  cases hfind : (List.range m).find? (fun q ↦ v'.getD q false) with
  | none =>
    have hv'_is_zero : rowVecZ2 m v' = 0 := by
      funext j
      have hfalse := List.find?_eq_none.mp hfind j.1 (List.mem_range.mpr j.2)
      have hbit : v'.getD j.1 false = false := Bool.eq_false_iff.mpr hfalse
      simp only [rowVecZ2, hbit, bitEquiv_symm_false, Pi.zero_apply]
    refine ⟨hrref, ?_, Nat.le_succ _⟩
    rw [← hspan_v', hv'_is_zero, Submodule.span_insert_zero]
  | some q =>
    have hq_mem : q ∈ List.range m := List.mem_of_find?_eq_some hfind
    have hq_lt : q < m := List.mem_range.mp hq_mem
    have hq_bit : v'.getD q false = true := List.find?_some (p := fun q ↦ v'.getD q false) hfind
    have hq_not_mem : q ∉ pivots.map Prod.fst := by
      intro hmem
      obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hmem
      have hfalse := hv'_zero pr hpr
      rw [hfalse] at hq_bit
      exact Bool.false_ne_true hq_bit
    let upd (pr : ℕ × List Bool) : ℕ × List Bool :=
      (pr.1, if pr.2.getD q false then xorBitsWidth m pr.2 v' else pr.2)
    let out := pivots.map upd ++ [(q, v')]
    have hout_len : out.length = pivots.length + 1 := by simp [out]
    have hupd_spec : ∀ pr ∈ pivots,
        (upd pr).1 = pr.1 ∧ (upd pr).1 < m ∧ (upd pr).2.length = m ∧
        (upd pr).2.getD pr.1 false = true ∧ (upd pr).2.getD q false = false := by
      intro pr hpr
      have hs := hrref.1 pr hpr
      refine ⟨rfl, hs.1, ?_, ?_, ?_⟩
      · dsimp only [upd]
        split_ifs
        · exact length_xorBitsWidth m pr.2 v'
        · exact hs.2.1
      · dsimp only [upd]
        split_ifs
        · rw [getD_xorBitsWidth pr.2 v' hs.1, hs.2.2, hv'_zero pr hpr]; rfl
        · exact hs.2.2
      · dsimp only [upd]
        split_ifs with hbit
        · rw [getD_xorBitsWidth pr.2 v' hq_lt, hbit, hq_bit]; rfl
        · exact Bool.eq_false_iff.mpr hbit
    have hout_rref : IsRREF m out := by
      refine ⟨?_, ?_, ?_⟩
      · intro pr hpr
        rcases List.mem_append.mp hpr with h1 | h2
        · obtain ⟨pr0, hpr0, rfl⟩ := List.mem_map.mp h1
          have hs := hupd_spec pr0 hpr0
          exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
        · rw [List.mem_singleton.mp h2]
          exact ⟨hq_lt, hv'_len, hq_bit⟩
      · have hmap : out.map Prod.fst = pivots.map Prod.fst ++ [q] := by
          simp [out, upd, List.map_map, Function.comp_def]
        rw [hmap, List.nodup_append]
        refine ⟨hrref.2.1, List.nodup_singleton q, fun a ha b hb hab ↦ ?_⟩
        rw [List.mem_singleton.mp hb] at hab
        exact hq_not_mem (hab ▸ ha)
      · intro i hi j hj hij
        by_cases hi_lt : i < pivots.length
        · have hi_get : out[i]'hi = upd (pivots[i]'hi_lt) := by
            simp only [out,
              List.getElem_append_left (by simp [hi_lt] : i < (pivots.map upd).length),
              List.getElem_map]
          rw [hi_get]
          by_cases hj_lt : j < pivots.length
          · have hj_get : out[j]'hj = upd (pivots[j]'hj_lt) := by
              simp only [out,
                List.getElem_append_left (by simp [hj_lt] : j < (pivots.map upd).length),
                List.getElem_map]
            rw [hj_get]
            have hjs := hrref.1 (pivots[j]'hj_lt) (List.getElem_mem hj_lt)
            have hzero_ij := hrref.2.2 i hi_lt j hj_lt hij
            have hzero_v' := hv'_zero (pivots[j]'hj_lt) (List.getElem_mem hj_lt)
            dsimp only [upd]
            split_ifs
            · rw [getD_xorBitsWidth _ v' hjs.1, hzero_ij, hzero_v']; rfl
            · exact hzero_ij
          · have hj_eq : j = pivots.length := by omega
            have hj_get : out[j]'hj = (q, v') := by
              simp only [out,
                List.getElem_append_right (by simp; omega : (pivots.map upd).length ≤ j)]
              simp [hj_eq]
            rw [hj_get]
            exact (hupd_spec (pivots[i]'hi_lt) (List.getElem_mem hi_lt)).2.2.2.2
        · have hi_eq : i = pivots.length := by omega
          have hi_get : out[i]'hi = (q, v') := by
            simp only [out,
              List.getElem_append_right (by simp; omega : (pivots.map upd).length ≤ i)]
            simp [hi_eq]
          have hj_lt : j < pivots.length := by omega
          have hj_get : out[j]'hj = upd (pivots[j]'hj_lt) := by
            simp only [out,
              List.getElem_append_left (by simp [hj_lt] : j < (pivots.map upd).length),
              List.getElem_map]
          rw [hi_get, hj_get]
          exact hv'_zero (pivots[j]'hj_lt) (List.getElem_mem hj_lt)
    refine ⟨hout_rref, ?_, hout_len.le⟩
    rw [← hspan_v']
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro w ⟨pr, hpr, rfl⟩
      rcases List.mem_append.mp hpr with h1 | h2
      · obtain ⟨pr0, hpr0, rfl⟩ := List.mem_map.mp h1
        dsimp only [upd]
        split_ifs
        · rw [rowVecZ2_xorBitsWidth]
          exact Submodule.add_mem _
            (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨pr0, hpr0, rfl⟩))
            (Submodule.subset_span (Set.mem_insert _ _))
        · exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨pr0, hpr0, rfl⟩)
      · rw [List.mem_singleton.mp h2]
        exact Submodule.subset_span (Set.mem_insert _ _)
    · rw [Submodule.span_le]
      rintro w (rfl | ⟨pr0, hpr0, rfl⟩)
      · exact Submodule.subset_span
          ⟨(q, v'), List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
      · have hupd_mem : rowVecZ2 m (upd pr0).2 ∈
            Submodule.span (ZMod 2) {rowVecZ2 m pr.2 | pr ∈ out} :=
          Submodule.subset_span ⟨upd pr0, List.mem_append_left _ (List.mem_map_of_mem hpr0), rfl⟩
        have hv'_mem : rowVecZ2 m v' ∈ Submodule.span (ZMod 2) {rowVecZ2 m pr.2 | pr ∈ out} :=
          Submodule.subset_span ⟨(q, v'), List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
        dsimp only [upd] at hupd_mem
        split_ifs at hupd_mem
        · rw [rowVecZ2_xorBitsWidth] at hupd_mem
          have hsum := Submodule.add_mem _ hupd_mem hv'_mem
          rw [add_assoc, zmod2_add_self, add_zero] at hsum
          exact hsum
        · exact hupd_mem

/-- The rows of any RREF pivot list are linearly independent over `ZMod 2`. -/
theorem linearIndependent_of_isRREF {m : ℕ} {pivots : List (ℕ × List Bool)}
    (hrref : IsRREF m pivots) :
    LinearIndependent (ZMod 2) (fun i : Fin pivots.length ↦ rowVecZ2 m (pivots[i.1]'i.2).2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hjs := hrref.1 (pivots[j.1]'j.2) (List.getElem_mem j.2)
  have heval := congrFun hc ⟨(pivots[j.1]'j.2).1, hjs.1⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  rw [Finset.sum_eq_single j] at heval
  · simp only [rowVecZ2, hjs.2.2, bitEquiv_symm_true, mul_one] at heval
    exact heval
  · intro i _ hij
    have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    have hzero := hrref.2.2 i.1 i.2 j.1 j.2 hne
    simp only [rowVecZ2, hzero, bitEquiv_symm_false, mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- **Main RREF correctness theorem**: `rrefBinary m rows` satisfies `IsRREF m`, spans the exact
row space of `rows`, and has length equal to the row-space finrank (and `≤ m`). -/
theorem rrefBinary_spec (m : ℕ) (rows : List (List Bool)) :
    let pivots := rrefBinary m rows
    IsRREF m pivots ∧
    Submodule.span (ZMod 2)
        (Set.range fun i : Fin pivots.length ↦ rowVecZ2 m (pivots[i.1]'i.2).2) =
      Submodule.span (ZMod 2)
        (Set.range fun i : Fin rows.length ↦ rowVecZ2 m (rows[i.1]'i.2)) ∧
    pivots.length = Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2)
        (Set.range fun i : Fin rows.length ↦ rowVecZ2 m (rows[i.1]'i.2))) := by
  have hfold : ∀ (L : List (List Bool)) (acc : List (ℕ × List Bool)),
      IsRREF m acc →
      let res := L.foldl (rrefStep m) acc
      IsRREF m res ∧
      Submodule.span (ZMod 2) {rowVecZ2 m pr.2 | pr ∈ res} =
        Submodule.span (ZMod 2) ({rowVecZ2 m r | r ∈ L} ∪ {rowVecZ2 m pr.2 | pr ∈ acc}) := by
    intro L
    induction L with
    | nil =>
      intro acc hacc
      refine ⟨hacc, ?_⟩
      simp
    | cons v tl ih =>
      intro acc hacc
      obtain ⟨hstep_rref, hstep_span, _⟩ := rrefStep_spec hacc v
      obtain ⟨hres_rref, hres_span⟩ := ih (rrefStep m acc v) hstep_rref
      refine ⟨hres_rref, ?_⟩
      change Submodule.span (ZMod 2)
          {rowVecZ2 m pr.2 | pr ∈ tl.foldl (rrefStep m) (rrefStep m acc v)} = _
      rw [hres_span, Submodule.span_union, hstep_span, ← Submodule.span_union]
      congr 1
      ext w
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, List.mem_cons]
      constructor
      · rintro (⟨r, hr, rfl⟩ | rfl | ⟨pr, hpr, rfl⟩)
        · exact Or.inl ⟨r, Or.inr hr, rfl⟩
        · exact Or.inl ⟨v, Or.inl rfl, rfl⟩
        · exact Or.inr ⟨pr, hpr, rfl⟩
      · rintro (⟨r, rfl | hr, rfl⟩ | ⟨pr, hpr, rfl⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl ⟨r, hr, rfl⟩
        · exact Or.inr (Or.inr ⟨pr, hpr, rfl⟩)
  have hnil : IsRREF m [] := ⟨fun _ h ↦ by simp at h, List.nodup_nil, fun _ hi ↦ by simp at hi⟩
  obtain ⟨hrref, hspan0⟩ := hfold rows [] hnil
  have hrange_piv :
      (Set.range fun i : Fin (rrefBinary m rows).length ↦
        rowVecZ2 m ((rrefBinary m rows)[i.1]'i.2).2) =
      {rowVecZ2 m pr.2 | pr ∈ rrefBinary m rows} := by
    ext w
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨_, List.getElem_mem i.2, hi⟩, fun ⟨pr, hpr, hw⟩ ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hpr
      exact ⟨⟨i, hi⟩, hw⟩⟩
  have hrange_rows :
      (Set.range fun i : Fin rows.length ↦ rowVecZ2 m (rows[i.1]'i.2)) =
      {rowVecZ2 m r | r ∈ rows} := by
    ext w
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨_, List.getElem_mem i.2, hi⟩, fun ⟨r, hr, hw⟩ ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
      exact ⟨⟨i, hi⟩, hw⟩⟩
  have hspan :
      Submodule.span (ZMod 2)
        (Set.range fun i : Fin (rrefBinary m rows).length ↦
          rowVecZ2 m ((rrefBinary m rows)[i.1]'i.2).2) =
      Submodule.span (ZMod 2)
        (Set.range fun i : Fin rows.length ↦ rowVecZ2 m (rows[i.1]'i.2)) := by
    rw [hrange_piv, hrange_rows]
    simpa [rrefBinary] using hspan0
  change IsRREF m (rrefBinary m rows) at hrref
  refine ⟨hrref, hspan, ?_⟩
  rw [← hspan, finrank_span_eq_card (linearIndependent_of_isRREF hrref), Fintype.card_fin]

/-- Exact matroid rank: `binaryColsRank d cols` equals the rank of the binary vector matroid
represented by `cols`. -/
theorem binaryColsRank_eq_rank (d : ℕ) (cols : List (List Bool)) :
    binaryColsRank d cols =
      (Matroid.vectorMatroid (ZMod 2) (binaryColVec d cols) Set.univ).rank := by
  have hspec := (rrefBinary_spec d cols).2.2
  rw [Matroid.vectorMatroid_rank_eq_finrank, Set.image_univ]
  exact hspec

/-! ### Kernel-Basis Matrix and Rank-Drop Duality Formula -/

private theorem length_freeColsOf {m : ℕ} {pivots : List (ℕ × List Bool)}
    (hrref : IsRREF m pivots) :
    (freeColsOf m pivots).length = m - pivots.length := by
  have hnd_f : (freeColsOf m pivots).Nodup := (List.nodup_range (n := m)).filter _
  have hnd_p : (pivots.map Prod.fst).Nodup := hrref.2.1
  let F : Finset ℕ := (freeColsOf m pivots).toFinset
  let P : Finset ℕ := (pivots.map Prod.fst).toFinset
  have hdisj : Disjoint F P := by
    rw [Finset.disjoint_left]
    intro x hxF hxP
    have hxF' := List.mem_filter.mp (List.mem_toFinset.mp hxF)
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hxP)
    have hany : (pivots.any fun q ↦ q.1 == pr.1) = true :=
      List.any_eq_true.mpr ⟨pr, hpr, by simp⟩
    simp [hany] at hxF'
  have hunion : F ∪ P = Finset.range m := by
    ext x
    simp only [Finset.mem_union, Finset.mem_range, F, P, List.mem_toFinset, freeColsOf,
      List.mem_filter, List.mem_range, List.mem_map, Bool.not_eq_true', List.any_eq_false,
      beq_iff_eq]
    constructor
    · rintro (⟨hxm, _⟩ | ⟨pr, hpr, rfl⟩)
      · exact hxm
      · exact (hrref.1 pr hpr).1
    · intro hxm
      by_cases h : ∃ pr ∈ pivots, pr.1 = x
      · exact Or.inr h
      · push Not at h
        exact Or.inl ⟨hxm, h⟩
  have hsum : F.card + P.card = m := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  have hF : F.card = (freeColsOf m pivots).length := List.toFinset_card_of_nodup hnd_f
  have hP : P.card = pivots.length := by
    rw [List.toFinset_card_of_nodup hnd_p, List.length_map]
  omega

/-- Helper: entry lookup of `kernelBasisCols m pivots`. -/
private theorem kernelBasisCols_entry {m : ℕ} (pivots : List (ℕ × List Bool))
    (e : Fin m) (i : Fin (freeColsOf m pivots).length) :
    let cols := kernelBasisCols m pivots
    let frees := freeColsOf m pivots
    let f := frees[i.1]'i.2
    binaryColVec frees.length cols ⟨e.1, by simp [cols, kernelBasisCols]⟩ i =
      match pivots.find? fun pr ↦ pr.1 == e.1 with
      | some (_, prow) => bitEquiv.symm (prow.getD f false)
      | none => if f = e.1 then 1 else 0 := by
  dsimp only
  rw [binaryColVec_apply]
  have hcol : (kernelBasisCols m pivots)[e.1]'(by simp [kernelBasisCols]) =
      match pivots.find? fun pr ↦ pr.1 == e.1 with
      | some (_, prow) => (freeColsOf m pivots).map fun f ↦ prow.getD f false
      | none => (freeColsOf m pivots).map fun f ↦ f == e.1 := by
    simp only [kernelBasisCols, List.getElem_map, List.getElem_range]
  rw [hcol]
  cases hfind : pivots.find? fun pr ↦ pr.1 == e.1 with
  | none =>
    rw [List.getD_eq_getElem _ _ (by simp [i.2]), List.getElem_map]
    by_cases hfe : (freeColsOf m pivots)[i.1]'i.2 = e.1
    · simp only [hfe, beq_self_eq_true, bitEquiv_symm_true, ↓reduceIte]
    · have hbeq : ((freeColsOf m pivots)[i.1]'i.2 == e.1) = false := beq_eq_false_iff_ne.mpr hfe
      simp only [hfe, hbeq, ↓reduceIte, bitEquiv_symm_false]
  | some pr =>
    rcases pr with ⟨p, prow⟩
    rw [List.getD_eq_getElem _ _ (by simp [i.2]), List.getElem_map]

/-- **Kernel-Basis Rank-Drop Duality Theorem**:
Let `B : Matrix (Fin rows.length) (Fin m) (ZMod 2)` be the matrix whose rows are `rows`, and let
`cols := kernelBasisCols m (rrefBinary m rows)` with ambient dimension
`d := (freeColsOf m (rrefBinary m rows)).length`.
Then:
1. `cols.length = m` and `d = m - (rrefBinary m rows).length`;
2. `M := Matroid.vectorMatroid (ZMod 2) (binaryColVec d cols) Set.univ` has `M.rank = d`;
3. For every column subset `X : Finset (Fin m)` (identified via `cols.length = m`),
   `M.rank - M.rk (Set.univ \ (X : Set (Fin cols.length))) = X.card - rank(B|_X)`. -/
theorem kernelBasisCols_rank_drop (m : ℕ) (rows : List (List Bool)) :
    let pivots := rrefBinary m rows
    let d := (freeColsOf m pivots).length
    let cols := kernelBasisCols m pivots
    let M := Matroid.vectorMatroid (ZMod 2) (binaryColVec d cols) Set.univ
    let B : Matrix (Fin rows.length) (Fin m) (ZMod 2) :=
      fun r c ↦ rowVecZ2 m (rows[r.1]'r.2) c
    cols.length = m ∧
    d = m - pivots.length ∧
    M.rank = d ∧
    ∀ (X : Finset (Fin m)),
      let X' : Set (Fin cols.length) :=
        {e | ⟨e.1, by simpa [cols, kernelBasisCols] using e.2⟩ ∈ X}
      M.rank - M.rk (Set.univ \ X') =
        X.card - Matrix.rank (Matrix.of fun (r : Fin rows.length) (e : X) ↦ B r e.1) := by
  classical
  obtain ⟨hrref, hspan_rows, hlen_piv⟩ := rrefBinary_spec m rows
  set pivots := rrefBinary m rows
  set frees := freeColsOf m pivots
  set d := frees.length
  set cols := kernelBasisCols m pivots
  set M := Matroid.vectorMatroid (ZMod 2) (binaryColVec d cols) Set.univ
  set B : Matrix (Fin rows.length) (Fin m) (ZMod 2) :=
    fun r c ↦ rowVecZ2 m (rows[r.1]'r.2) c
  have hcols_len : cols.length = m := by simp [cols, kernelBasisCols]
  have hd_eq : d = m - pivots.length := length_freeColsOf hrref
  -- Matrix `C : Matrix (Fin d) (Fin m) (ZMod 2)` with columns `binaryColVec d cols`.
  let C : Matrix (Fin d) (Fin m) (ZMod 2) :=
    fun i e ↦ binaryColVec d cols ⟨e.1, by omega⟩ i
  have hf_lt : ∀ i : Fin d, (frees[i.1]'i.2) < m := fun i ↦
    List.mem_range.mp (List.mem_filter.mp (List.getElem_mem i.2)).1
  have hf_free : ∀ i : Fin d, pivots.find? (fun pr ↦ pr.1 == frees[i.1]'i.2) = none := by
    intro i
    rw [List.find?_eq_none]
    intro pr hpr
    have hmem := (List.mem_filter.mp (List.getElem_mem i.2)).2
    simp only [Bool.not_eq_true', List.any_eq_false] at hmem
    exact hmem pr hpr
  have hf_nd : frees.Nodup := (List.nodup_range (n := m)).filter _
  -- `C` has the identity matrix on the free columns, so its `d` rows are linearly independent!
  have hC_free : ∀ i j : Fin d, C i ⟨frees[j.1]'j.2, hf_lt j⟩ = if i = j then 1 else 0 := by
    intro i j
    dsimp only [C]
    rw [kernelBasisCols_entry pivots ⟨frees[j.1]'j.2, hf_lt j⟩ i, hf_free j]
    change (if frees[i.1]'i.2 = frees[j.1]'j.2 then (1 : ZMod 2) else 0) = if i = j then 1 else 0
    by_cases hij : i = j
    · subst hij; simp
    · have hne : frees[i.1]'i.2 ≠ frees[j.1]'j.2 := fun h ↦
        hij (Fin.ext ((List.Nodup.getElem_inj_iff hf_nd).mp h))
      simp [hij, hne]
  have hC_li : LinearIndependent (ZMod 2) (fun i : Fin d ↦ C i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hev := congrFun hg ⟨frees[j.1]'j.2, hf_lt j⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hC_free] at hev
    rw [Finset.sum_eq_single j] at hev
    · simpa using hev
    · intro i _ hij; simp [hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  -- Every row of `C` is orthogonal to every pivot row, hence lies in `ker(B.mulVecLin)`.
  have hC_mem_ker : ∀ i : Fin d, C i ∈ LinearMap.ker B.mulVecLin := by
    intro i
    have horth_piv : ∀ (k : Fin pivots.length),
        dotProduct (rowVecZ2 m (pivots[k.1]'k.2).2) (C i) = 0 := by
      intro k
      set p := (pivots[k.1]'k.2).1
      set prow := (pivots[k.1]'k.2).2
      have hks := hrref.1 (pivots[k.1]'k.2) (List.getElem_mem k.2)
      have hks_bit : prow.getD p false = true := hks.2.2
      set f := frees[i.1]'i.2
      have hfp : f ≠ p := by
        intro h
        have hnone : pivots.find? (fun pr ↦ pr.1 == f) = none := hf_free i
        rw [h] at hnone
        exact List.find?_eq_none.mp hnone (pivots[k.1]'k.2) (List.getElem_mem k.2) (by simp [p])
      have hterm : ∀ e : Fin m, rowVecZ2 m prow e * C i e =
          if e.1 = p then bitEquiv.symm (prow.getD f false)
          else if e.1 = f then bitEquiv.symm (prow.getD f false)
          else 0 := by
        intro e
        by_cases hep : e.1 = p
        · have hfind_p : pivots.find? (fun pr ↦ pr.1 == e.1) = some (p, prow) := by
            have hne : (pivots.find? fun pr ↦ pr.1 == e.1).isSome = true :=
              List.find?_isSome.mpr ⟨pivots[k.1]'k.2, List.getElem_mem k.2, by simp [p, hep]⟩
            obtain ⟨pr, hpr⟩ := Option.isSome_iff_exists.mp hne
            have hpr_mem : pr ∈ pivots := List.mem_of_find?_eq_some hpr
            have hpr_fst : pr.1 = p := by simpa [hep] using List.find?_some hpr
            obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hpr_mem
            have hlk : l = k.1 := by
              have hnd := hrref.2.1
              have hinj := (List.Nodup.getElem_inj_iff hnd).mp
                (show (pivots.map Prod.fst)[l]'(by simp [hl]) =
                  (pivots.map Prod.fst)[k.1]'(by simp [k.2]) by simp [hpr_fst, p])
              exact hinj
            subst hlk
            exact hpr
          dsimp only [C]
          rw [kernelBasisCols_entry pivots e i, hfind_p]
          change bitEquiv.symm (prow.getD e.1 false) * bitEquiv.symm (prow.getD f false) = _
          simp only [hep, hks_bit, bitEquiv_symm_true, one_mul, ↓reduceIte]
        · by_cases hef : e.1 = f
          · have hfind_f : pivots.find? (fun pr ↦ pr.1 == e.1) = none := by
              rw [hef]; exact hf_free i
            dsimp only [C]
            rw [kernelBasisCols_entry pivots e i, hfind_f]
            change bitEquiv.symm (prow.getD e.1 false) * (if f = e.1 then 1 else 0) = _
            simp only [hef, hfp, ↓reduceIte, mul_one]
          · dsimp only [C]
            rw [kernelBasisCols_entry pivots e i]
            cases hfind_e : pivots.find? (fun pr ↦ pr.1 == e.1) with
            | none =>
              have hne : f ≠ e.1 := fun h ↦ hef h.symm
              change rowVecZ2 m prow e * (if f = e.1 then 1 else 0) = _
              simp [hep, hef, hne]
            | some pr =>
              have hpr_mem := List.mem_of_find?_eq_some hfind_e
              have hpr_fst : pr.1 = e.1 := by simpa using List.find?_some hfind_e
              obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hpr_mem
              have hne_kl : k.1 ≠ l := by
                intro h
                have h1 : pivots[l]'hl = pivots[k.1]'k.2 := by congr 1; exact h.symm
                exact hep (hpr_fst.symm.trans (congrArg Prod.fst h1))
              have hzero : prow.getD e.1 false = false := by
                rw [← hpr_fst]; exact hrref.2.2 k.1 k.2 l hl hne_kl
              simp only [rowVecZ2, hzero, bitEquiv_symm_false, zero_mul, hep, hef, ↓reduceIte]
      change ∑ e : Fin m, rowVecZ2 m prow e * C i e = 0
      have hsplit : ∑ e : Fin m, rowVecZ2 m prow e * C i e =
          bitEquiv.symm (prow.getD f false) + bitEquiv.symm (prow.getD f false) := by
        have hp_fin : (⟨p, hks.1⟩ : Fin m) ≠ ⟨f, hf_lt i⟩ := fun h ↦ hfp (congrArg Fin.val h).symm
        calc ∑ e : Fin m, rowVecZ2 m prow e * C i e
            = ∑ e : Fin m, (if e = ⟨p, hks.1⟩ then bitEquiv.symm (prow.getD f false) else 0) +
              ∑ e : Fin m, (if e = ⟨f, hf_lt i⟩ then bitEquiv.symm (prow.getD f false) else 0) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun e _ ↦ ?_
                rw [hterm e]
                by_cases h1 : e.1 = p
                · have h1' : e = ⟨p, hks.1⟩ := Fin.ext h1
                  simp only [h1', hp_fin, ↓reduceIte, add_zero]
                · have h1' : e ≠ ⟨p, hks.1⟩ := fun h ↦ h1 (congrArg Fin.val h)
                  by_cases h2 : e.1 = f
                  · have h2' : e = ⟨f, hf_lt i⟩ := Fin.ext h2
                    simp only [h2', hp_fin.symm, hfp, ↓reduceIte, zero_add]
                  · have h2' : e ≠ ⟨f, hf_lt i⟩ := fun h ↦ h2 (congrArg Fin.val h)
                    simp only [h1, h1', h2, h2', ↓reduceIte, add_zero]
          _ = bitEquiv.symm (prow.getD f false) + bitEquiv.symm (prow.getD f false) := by simp
      rw [hsplit]
      generalize bitEquiv.symm (prow.getD f false) = x
      fin_cases x <;> decide
    rw [LinearMap.mem_ker]
    funext r
    change dotProduct (rowVecZ2 m (rows[r.1]'r.2)) (C i) = 0
    have hmem : rowVecZ2 m (rows[r.1]'r.2) ∈
        Submodule.span (ZMod 2)
          (Set.range fun k : Fin pivots.length ↦ rowVecZ2 m (pivots[k.1]'k.2).2) := by
      rw [hspan_rows]
      exact Submodule.subset_span ⟨r, rfl⟩
    let lin : (Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun u ↦ dotProduct u (C i)
        map_add' := fun u w ↦ add_dotProduct u w (C i)
        map_smul' := fun a u ↦ smul_dotProduct a u (C i) }
    have hle : Submodule.span (ZMod 2)
        (Set.range fun k : Fin pivots.length ↦ rowVecZ2 m (pivots[k.1]'k.2).2) ≤
        LinearMap.ker lin := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact horth_piv k
    exact hle hmem
  -- Row space of `C` equals `ker(B.mulVecLin)` by dimension comparison!
  have hB_rank : B.rank = pivots.length := by
    rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols]
    exact hlen_piv.symm
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker B.mulVecLin) = d := by
    have hrm := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_fin_fun] at hrm
    have hrng : Module.finrank (ZMod 2) (LinearMap.range B.mulVecLin) = B.rank := rfl
    omega
  have hC_row_eq_ker : Submodule.span (ZMod 2) (Set.range fun i : Fin d ↦ C i) =
      LinearMap.ker B.mulVecLin := by
    have hle : Submodule.span (ZMod 2) (Set.range fun i : Fin d ↦ C i) ≤
        LinearMap.ker B.mulVecLin := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hC_mem_ker i
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [finrank_span_eq_card hC_li, Fintype.card_fin, hker_dim]
  -- `M.rank = d`.
  have hM_rank : M.rank = d := by
    have h1 : M.rank = C.rank := by
      rw [Matroid.vectorMatroid_rank_eq_finrank, Set.image_univ, Matrix.rank_eq_finrank_span_cols]
      have hset : Set.range (binaryColVec d cols) = Set.range C.col := by
        ext w
        simp only [Set.mem_range]
        exact ⟨fun ⟨e, he⟩ ↦ ⟨⟨e.1, by omega⟩, he⟩, fun ⟨e, he⟩ ↦ ⟨⟨e.1, by omega⟩, he⟩⟩
      rw [hset]
    rw [h1, ← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols]
    have htr : Set.range Cᵀ.col = Set.range fun i : Fin d ↦ C i := rfl
    rw [htr, hC_row_eq_ker, hker_dim]
  refine ⟨hcols_len, hd_eq, hM_rank, fun X ↦ ?_⟩
  let X' : Set (Fin cols.length) := {e | ⟨e.1, by omega⟩ ∈ X}
  let Y : Finset (Fin m) := Xᶜ
  -- Restriction map `π_Y : (Fin m → ZMod 2) →ₗ (Y → ZMod 2)` restricted to `ker(B.mulVecLin)`.
  let πY : (Fin m → ZMod 2) →ₗ[ZMod 2] (Y → ZMod 2) :=
    { toFun := fun u y ↦ u y.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let f : LinearMap.ker B.mulVecLin →ₗ[ZMod 2] (Y → ZMod 2) :=
    πY.comp (LinearMap.ker B.mulVecLin).subtype
  -- `M.rk (Set.univ \ X') = finrank (range f)`.
  let CY : Matrix (Fin d) Y (ZMod 2) := fun i y ↦ C i y.1
  have hrk_Y : M.rk (Set.univ \ X') = Module.finrank (ZMod 2) (LinearMap.range f) := by
    have h1 : M.rk (Set.univ \ X') = CY.rank := by
      rw [Matroid.vectorMatroid_rk_eq_finrank (ZMod 2) (binaryColVec d cols) Set.univ
        (Set.univ \ X'), Set.inter_univ, Matrix.rank_eq_finrank_span_cols]
      have hset : binaryColVec d cols '' (Set.univ \ X') = Set.range CY.col := by
        ext w
        simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_range, X',
          Set.mem_ofPred_eq, CY, C]
        constructor
        · rintro ⟨e, heX, rfl⟩
          exact ⟨⟨⟨e.1, by omega⟩, Finset.mem_compl.mpr heX⟩, rfl⟩
        · rintro ⟨⟨e, heY⟩, rfl⟩
          exact ⟨⟨e.1, by omega⟩, Finset.mem_compl.mp heY, rfl⟩
      rw [hset]
    have h2 : CY.rank = Module.finrank (ZMod 2) (LinearMap.range f) := by
      rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols]
      have hsub_eq : Submodule.span (ZMod 2) (Set.range CYᵀ.col) = LinearMap.range f := by
        have hrange_f : LinearMap.range f = Submodule.map πY (LinearMap.ker B.mulVecLin) := by
          ext u; simp [f]
        rw [hrange_f, ← hC_row_eq_ker, LinearMap.map_span]
        congr 1
        ext u
        simp only [Set.mem_image, Set.mem_range]
        constructor
        · rintro ⟨i, hi⟩; exact ⟨C i, ⟨i, rfl⟩, hi⟩
        · rintro ⟨w, ⟨i, rfl⟩, hi⟩; exact ⟨i, hi⟩
      rw [hsub_eq]
    exact h1.trans h2
  -- `ker f ≃ₗ ker (B_X.mulVecLin)`.
  let BX : Matrix (Fin rows.length) X (ZMod 2) := Matrix.of fun r e ↦ B r e.1
  let eker : LinearMap.ker f ≃ₗ[ZMod 2] LinearMap.ker BX.mulVecLin :=
    { toFun := fun w ↦
        ⟨fun e ↦ w.1.1 e.1, by
          rw [LinearMap.mem_ker]
          funext r
          have hwB := congrFun (LinearMap.mem_ker.mp w.1.2) r
          have hwY : ∀ y : Fin m, y ∉ X → w.1.1 y = 0 := fun y hy ↦
            congrFun (LinearMap.mem_ker.mp w.2) ⟨y, Finset.mem_compl.mpr hy⟩
          change ∑ e : X, B r e.1 * w.1.1 e.1 = 0
          rw [Finset.sum_coe_sort X (fun e ↦ B r e * w.1.1 e)]
          have hfull : ∑ e : Fin m, B r e * w.1.1 e = 0 := hwB
          rw [← hfull]
          exact Finset.sum_subset (Finset.subset_univ X) fun e _ heX ↦ by simp [hwY e heX]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun u ↦
        ⟨⟨fun e ↦ if he : e ∈ X then u.1 ⟨e, he⟩ else 0, by
          rw [LinearMap.mem_ker]
          funext r
          have huB := congrFun (LinearMap.mem_ker.mp u.2) r
          change ∑ e : Fin m, B r e * (if he : e ∈ X then u.1 ⟨e, he⟩ else 0) = 0
          rw [← Finset.sum_subset (Finset.subset_univ X) (fun e _ heX ↦ by simp [heX])]
          rw [← Finset.sum_coe_sort X]
          refine (Finset.sum_congr rfl fun e _ ↦ ?_).trans huB
          simp only [e.2, ↓reduceDIte]
          rfl⟩, by
          rw [LinearMap.mem_ker]
          funext y
          have hy : y.1 ∉ X := Finset.mem_compl.mp y.2
          simp [f, πY, hy]⟩
      left_inv := fun w ↦ by
        ext e
        by_cases he : e ∈ X
        · simp [he]
        · have hwY : w.1.1 e = 0 := congrFun (LinearMap.mem_ker.mp w.2) ⟨e, Finset.mem_compl.mpr he⟩
          simp [he, hwY]
      right_inv := fun u ↦ by
        ext e
        simp [e.2] }
  have hrm_f := LinearMap.finrank_range_add_finrank_ker f
  have hrm_BX := LinearMap.finrank_range_add_finrank_ker BX.mulVecLin
  rw [hker_dim] at hrm_f
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrm_BX
  have hker_eq : Module.finrank (ZMod 2) (LinearMap.ker f) =
      Module.finrank (ZMod 2) (LinearMap.ker BX.mulVecLin) := eker.finrank_eq
  have hBX_rank : Module.finrank (ZMod 2) (LinearMap.range BX.mulVecLin) = BX.rank := rfl
  change M.rank - M.rk (Set.univ \ X') = X.card - BX.rank
  rw [hM_rank, hrk_Y]
  omega

/-! ### Polynomial-Time Computability of Binary RREF & Kernel Basis -/

section PolyTime

attribute [local irreducible] ComputableInPolyTime

/-- Encoding of a single `(pivotCol, pivotRow)` entry (column index in unary, bit row raw). -/
abbrev encPivot : ℕ × List Bool ↪ List Bool := encPair encUnary encBits

private theorem computableInPolyTime_padBitsWidth :
    ComputableInPolyTime (fun p : ℕ × List Bool ↦ padBitsWidth p.1 p.2)
      (encPair encUnary encBits) encBits := by
  unfold padBitsWidth
  let encIn := encPair encUnary encBits
  have hr : ComputableInPolyTime (fun p : ℕ × List Bool ↦ List.range p.1)
      encIn (encList encUnary) :=
    ComputableInPolyTime.unary_range' (ComputableInPolyTime.fst encUnary encBits)
  have hv_list : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ ↦ q.1.2)
      (encPair encIn encUnary) (encList encBool) :=
    ComputableInPolyTime.bitsToList.comp
      ((ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.fst encIn encUnary))
  have hbody : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ ↦ q.1.2.getD q.2 false)
      (encPair encIn encUnary) encBool := by
    have _ := hv_list
    fun_prop
  exact ComputableInPolyTime.listToBits.comp (ComputableInPolyTime.mapWithInput hr hbody)

private theorem computableInPolyTime_xorBitsWidth :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool ↦ xorBitsWidth p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encBits) encBits := by
  unfold xorBitsWidth
  let encIn := encPair (encPair encUnary encBits) encBits
  have hm : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool ↦ p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp
      (ComputableInPolyTime.fst (encPair encUnary encBits) encBits)
  have hr : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool ↦ List.range p.1.1)
      encIn (encList encUnary) := ComputableInPolyTime.unary_range' hm
  have ha_list : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × ℕ ↦ q.1.1.2)
      (encPair encIn encUnary) (encList encBool) :=
    ComputableInPolyTime.bitsToList.comp
      ((ComputableInPolyTime.snd encUnary encBits).comp
        ((ComputableInPolyTime.fst (encPair encUnary encBits) encBits).comp
          (ComputableInPolyTime.fst encIn encUnary)))
  have hb_list : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × ℕ ↦ q.1.2)
      (encPair encIn encUnary) (encList encBool) :=
    ComputableInPolyTime.bitsToList.comp
      ((ComputableInPolyTime.snd (encPair encUnary encBits) encBits).comp
        (ComputableInPolyTime.fst encIn encUnary))
  have hbody : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List Bool) × ℕ ↦
        xor (q.1.1.2.getD q.2 false) (q.1.2.getD q.2 false))
      (encPair encIn encUnary) encBool := by
    have hgetA : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × List Bool) × ℕ ↦ q.1.1.2.getD q.2 false)
        (encPair encIn encUnary) encBool := by
      have _ := ha_list; fun_prop
    have hgetB : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × List Bool) × ℕ ↦ q.1.2.getD q.2 false)
        (encPair encIn encUnary) encBool := by
      have _ := hb_list; fun_prop
    have hxor_eq : (fun q : ((ℕ × List Bool) × List Bool) × ℕ ↦
        xor (q.1.1.2.getD q.2 false) (q.1.2.getD q.2 false)) =
        fun q ↦ (q.1.1.2.getD q.2 false) != (q.1.2.getD q.2 false) := by
      funext q; cases q.1.1.2.getD q.2 false <;> cases q.1.2.getD q.2 false <;> rfl
    rw [hxor_eq]
    fun_prop
  exact ComputableInPolyTime.listToBits.comp (ComputableInPolyTime.mapWithInput hr hbody)

private theorem computableInPolyTime_reduceByPivots :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × List Bool)) × List Bool ↦ reduceByPivots p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encPivot)) encBits) encBits := by
  let encIn := encPair (encPair encUnary (encList encPivot)) encBits
  have hm : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × List Bool)) × List Bool ↦ p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary (encList encPivot)).comp
      (ComputableInPolyTime.fst (encPair encUnary (encList encPivot)) encBits)
  have hpivs : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × List Bool)) × List Bool ↦ p.1.2) encIn (encList encPivot) :=
    (ComputableInPolyTime.snd encUnary (encList encPivot)).comp
      (ComputableInPolyTime.fst (encPair encUnary (encList encPivot)) encBits)
  have hinit : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × List Bool)) × List Bool ↦ padBitsWidth p.1.1 p.2) encIn encBits :=
    computableInPolyTime_padBitsWidth.comp
      (hm.prod (ComputableInPolyTime.snd (encPair encUnary (encList encPivot)) encBits))
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × (ℕ × List Bool) ↦
        if q.1.2.getD q.2.1 false then xorBitsWidth q.1.1 q.1.2 q.2.2 else q.1.2)
      (encPair (encPair encUnary encBits) encPivot) encBits := by
    let encQ := encPair (encPair encUnary encBits) encPivot
    have hcur_list : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × (ℕ × List Bool) ↦ q.1.2) encQ (encList encBool) :=
      ComputableInPolyTime.bitsToList.comp
        ((ComputableInPolyTime.snd encUnary encBits).comp
          (ComputableInPolyTime.fst (encPair encUnary encBits) encPivot))
    have hcond : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × (ℕ × List Bool) ↦ q.1.2.getD q.2.1 false) encQ encBool := by
      have _ := hcur_list; fun_prop
    have hxor : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × (ℕ × List Bool) ↦ xorBitsWidth q.1.1 q.1.2 q.2.2)
        encQ encBits :=
      computableInPolyTime_xorBitsWidth.comp
        ((ComputableInPolyTime.fst (encPair encUnary encBits) encPivot).prod
          ((ComputableInPolyTime.snd encUnary encBits).comp
            (ComputableInPolyTime.snd (encPair encUnary encBits) encPivot)))
    exact hcond.ite hxor
      ((ComputableInPolyTime.snd encUnary encBits).comp
        (ComputableInPolyTime.fst (encPair encUnary encBits) encPivot))
  have hB : PolyBounded (fun p : (ℕ × List (ℕ × List Bool)) × List Bool ↦ (encIn p).length)
      (fun p ↦ p.1.1) := by
    refine PolyBounded.of_forall_le 1 1 fun p ↦ ?_
    simp only [encIn, length_encPair, encUnary_apply, List.length_replicate, pow_one]
    omega
  have hstates : ∀ (p : (ℕ × List (ℕ × List Bool)) × List Bool) (i : ℕ), i ≤ p.1.2.length →
      (encBits ((p.1.2.take i).foldl
        (fun cur pr ↦ if cur.getD pr.1 false then xorBitsWidth p.1.1 cur pr.2 else cur)
        (padBitsWidth p.1.1 p.2))).length ≤ p.1.1 := by
    intro p i _
    have hlen : ∀ (L : List (ℕ × List Bool)) (cur : List Bool), cur.length = p.1.1 →
        (L.foldl (fun c pr ↦ if c.getD pr.1 false then xorBitsWidth p.1.1 c pr.2 else c)
          cur).length = p.1.1 := by
      intro L
      induction L with
      | nil => intro cur h; exact h
      | cons pr tl ih =>
        intro cur h
        apply ih
        dsimp only
        split_ifs
        · exact length_xorBitsWidth p.1.1 cur pr.2
        · exact h
    simp only [encBits_apply]
    exact (hlen _ _ (length_padBitsWidth p.1.1 p.2)).le
  unfold reduceByPivots
  exact ComputableInPolyTime.foldlWith (encA := encPivot) (encB := encBits)
    (encL := encList encPivot) (encP := encUnary)
    (par := fun p : (ℕ × List (ℕ × List Bool)) × List Bool ↦ p.1.1)
    (list := fun p ↦ p.1.2)
    (init := fun p ↦ padBitsWidth p.1.1 p.2)
    (step := fun m cur pr ↦ if cur.getD pr.1 false then xorBitsWidth m cur pr.2 else cur)
    hm hpivs hinit hstep hB hstates

section RrefPolyTime

attribute [local irreducible] padBitsWidth xorBitsWidth reduceByPivots

private theorem computableInPolyTime_rrefStep :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × List Bool)) × List Bool ↦ rrefStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encPivot)) encBits) (encList encPivot) := by
  let encIn := encPair (encPair encUnary (encList encPivot)) encBits
  have hm : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × List Bool)) × List Bool ↦ p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary (encList encPivot)).comp
      (ComputableInPolyTime.fst (encPair encUnary (encList encPivot)) encBits)
  have hpivs : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × List Bool)) × List Bool ↦ p.1.2) encIn (encList encPivot) :=
    (ComputableInPolyTime.snd encUnary (encList encPivot)).comp
      (ComputableInPolyTime.fst (encPair encUnary (encList encPivot)) encBits)
  have hv' : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × List Bool)) × List Bool ↦ reduceByPivots p.1.1 p.1.2 p.2)
      encIn encBits := computableInPolyTime_reduceByPivots
  have hfind : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × List Bool)) × List Bool ↦
        (List.range p.1.1).find? fun q ↦ (reduceByPivots p.1.1 p.1.2 p.2).getD q false)
      encIn (encOption encUnary) := by
    have hv'_list : ComputableInPolyTime
        (fun r : (((ℕ × List (ℕ × List Bool)) × List Bool) × ℕ) ↦
          reduceByPivots r.1.1.1 r.1.1.2 r.1.2)
        (encPair encIn encUnary) (encList encBool) :=
      ComputableInPolyTime.bitsToList.comp (hv'.comp (ComputableInPolyTime.fst encIn encUnary))
    have htest : ComputableInPolyTime
        (fun r : (((ℕ × List (ℕ × List Bool)) × List Bool) × ℕ) ↦
          (reduceByPivots r.1.1.1 r.1.1.2 r.1.2).getD r.2 false)
        (encPair encIn encUnary) encBool := by
      have _ := hv'_list; fun_prop
    exact ComputableInPolyTime.findWithInput (ComputableInPolyTime.unary_range' hm) htest
  have hupd_some : ComputableInPolyTime
      (fun s : ((ℕ × List (ℕ × List Bool)) × List Bool) × ℕ ↦
        (s.1.1.2.map fun pr ↦
          (pr.1, if pr.2.getD s.2 false
            then xorBitsWidth s.1.1.1 pr.2 (reduceByPivots s.1.1.1 s.1.1.2 s.1.2)
            else pr.2)) ++ [(s.2, reduceByPivots s.1.1.1 s.1.1.2 s.1.2)])
      (encPair encIn encUnary) (encList encPivot) := by
    let encS := encPair encIn encUnary
    have hpivs_s : ComputableInPolyTime
        (fun s : ((ℕ × List (ℕ × List Bool)) × List Bool) × ℕ ↦ s.1.1.2)
        encS (encList encPivot) := hpivs.comp (ComputableInPolyTime.fst encIn encUnary)
    have hmap_body : ComputableInPolyTime
        (fun t : (((ℕ × List (ℕ × List Bool)) × List Bool) × ℕ) × (ℕ × List Bool) ↦
          (t.2.1, if t.2.2.getD t.1.2 false
            then xorBitsWidth t.1.1.1.1 t.2.2 (reduceByPivots t.1.1.1.1 t.1.1.1.2 t.1.1.2)
            else t.2.2))
        (encPair encS encPivot) encPivot := by
      let encT := encPair encS encPivot
      have hpr1 : ComputableInPolyTime
          (fun t : (((ℕ × List (ℕ × List Bool)) × List Bool) × ℕ) × (ℕ × List Bool) ↦ t.2.1)
          encT encUnary :=
        (ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.snd encS encPivot)
      have hpr2 : ComputableInPolyTime
          (fun t : (((ℕ × List (ℕ × List Bool)) × List Bool) × ℕ) × (ℕ × List Bool) ↦ t.2.2)
          encT encBits :=
        (ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.snd encS encPivot)
      have hpr2_list : ComputableInPolyTime
          (fun t : (((ℕ × List (ℕ × List Bool)) × List Bool) × ℕ) × (ℕ × List Bool) ↦ t.2.2)
          encT (encList encBool) := ComputableInPolyTime.bitsToList.comp hpr2
      have hq : ComputableInPolyTime
          (fun t : (((ℕ × List (ℕ × List Bool)) × List Bool) × ℕ) × (ℕ × List Bool) ↦ t.1.2)
          encT encUnary :=
        (ComputableInPolyTime.snd encIn encUnary).comp (ComputableInPolyTime.fst encS encPivot)
      have hcond : ComputableInPolyTime
          (fun t : (((ℕ × List (ℕ × List Bool)) × List Bool) × ℕ) × (ℕ × List Bool) ↦
            t.2.2.getD t.1.2 false) encT encBool := by
        have _ := hpr2_list; have _ := hq; fun_prop
      have hm_t : ComputableInPolyTime
          (fun t : (((ℕ × List (ℕ × List Bool)) × List Bool) × ℕ) × (ℕ × List Bool) ↦ t.1.1.1.1)
          encT encUnary :=
        hm.comp ((ComputableInPolyTime.fst encIn encUnary).comp
          (ComputableInPolyTime.fst encS encPivot))
      have hv'_t : ComputableInPolyTime
          (fun t : (((ℕ × List (ℕ × List Bool)) × List Bool) × ℕ) × (ℕ × List Bool) ↦
            reduceByPivots t.1.1.1.1 t.1.1.1.2 t.1.1.2) encT encBits :=
        hv'.comp ((ComputableInPolyTime.fst encIn encUnary).comp
          (ComputableInPolyTime.fst encS encPivot))
      have hxor : ComputableInPolyTime
          (fun t : (((ℕ × List (ℕ × List Bool)) × List Bool) × ℕ) × (ℕ × List Bool) ↦
            xorBitsWidth t.1.1.1.1 t.2.2 (reduceByPivots t.1.1.1.1 t.1.1.1.2 t.1.1.2))
          encT encBits :=
        computableInPolyTime_xorBitsWidth.comp ((hm_t.prod hpr2).prod hv'_t)
      exact hpr1.prod (hcond.ite hxor hpr2)
    have hmapped : ComputableInPolyTime
        (fun s : ((ℕ × List (ℕ × List Bool)) × List Bool) × ℕ ↦
          s.1.1.2.map fun pr ↦
            (pr.1, if pr.2.getD s.2 false
              then xorBitsWidth s.1.1.1 pr.2 (reduceByPivots s.1.1.1 s.1.1.2 s.1.2)
              else pr.2))
        encS (encList encPivot) :=
      ComputableInPolyTime.mapWithInput hpivs_s hmap_body
    have hnew : ComputableInPolyTime
        (fun s : ((ℕ × List (ℕ × List Bool)) × List Bool) × ℕ ↦
          [(s.2, reduceByPivots s.1.1.1 s.1.1.2 s.1.2)])
        encS (encList encPivot) := by
      have hpair : ComputableInPolyTime
          (fun s : ((ℕ × List (ℕ × List Bool)) × List Bool) × ℕ ↦
            (s.2, reduceByPivots s.1.1.1 s.1.1.2 s.1.2)) encS encPivot :=
        (ComputableInPolyTime.snd encIn encUnary).prod
          (hv'.comp (ComputableInPolyTime.fst encIn encUnary))
      exact hpair.cons' (ComputableInPolyTime.const (encIn := encS) (encOut := encList encPivot) [])
    exact ComputableInPolyTime.listAppend' hmapped hnew
  have hcond_some : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × List Bool)) × List Bool ↦
        ((List.range p.1.1).find? fun q ↦
          (reduceByPivots p.1.1 p.1.2 p.2).getD q false).isSome)
      encIn encBool := by
    have _ := hfind; fun_prop
  have hgetD : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × List Bool)) × List Bool ↦
        ((List.range p.1.1).find? fun q ↦
          (reduceByPivots p.1.1 p.1.2 p.2).getD q false).getD 0)
      encIn encUnary :=
    (ComputableInPolyTime.optionGetD encUnary).comp
      (hfind.prod (ComputableInPolyTime.const (encIn := encIn) (encOut := encUnary) (0 : ℕ)))
  have hite : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × List Bool)) × List Bool ↦
        if ((List.range p.1.1).find? fun q ↦
            (reduceByPivots p.1.1 p.1.2 p.2).getD q false).isSome then
          let q := ((List.range p.1.1).find? fun q ↦
            (reduceByPivots p.1.1 p.1.2 p.2).getD q false).getD 0
          (p.1.2.map fun pr ↦
            (pr.1, if pr.2.getD q false
              then xorBitsWidth p.1.1 pr.2 (reduceByPivots p.1.1 p.1.2 p.2)
              else pr.2)) ++ [(q, reduceByPivots p.1.1 p.1.2 p.2)]
        else p.1.2)
      encIn (encList encPivot) :=
    hcond_some.ite (hupd_some.comp (ComputableInPolyTime.id'.prod hgetD)) hpivs
  have heq : (fun p : (ℕ × List (ℕ × List Bool)) × List Bool ↦ rrefStep p.1.1 p.1.2 p.2) =
      fun p ↦
        if ((List.range p.1.1).find? fun q ↦
            (reduceByPivots p.1.1 p.1.2 p.2).getD q false).isSome then
          let q := ((List.range p.1.1).find? fun q ↦
            (reduceByPivots p.1.1 p.1.2 p.2).getD q false).getD 0
          (p.1.2.map fun pr ↦
            (pr.1, if pr.2.getD q false
              then xorBitsWidth p.1.1 pr.2 (reduceByPivots p.1.1 p.1.2 p.2)
              else pr.2)) ++ [(q, reduceByPivots p.1.1 p.1.2 p.2)]
        else p.1.2 := by
    funext p
    unfold rrefStep
    dsimp only
    cases (List.range p.1.1).find? fun q ↦ (reduceByPivots p.1.1 p.1.2 p.2).getD q false <;> rfl
  rw [heq]
  exact hite

/-- Polynomial-time computability of `rrefBinary` (with column count `m` in unary). -/
theorem computableInPolyTime_rrefBinary :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ rrefBinary p.1 p.2)
      (encPair encUnary (encList encBits)) (encList encPivot) := by
  let encIn := encPair encUnary (encList encBits)
  have hm : ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ p.1) encIn encUnary :=
    ComputableInPolyTime.fst encUnary (encList encBits)
  have hrows : ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ p.2) encIn (encList encBits) :=
    ComputableInPolyTime.snd encUnary (encList encBits)
  have hB : PolyBounded (fun p : ℕ × List (List Bool) ↦ (encIn p).length)
      (fun p ↦ p.2.length * (6 * p.1 + 3)) := by
    have h1 : PolyBounded (fun p : ℕ × List (List Bool) ↦ (encIn p).length) (fun p ↦ p.2.length) :=
      PolyBounded.of_forall_le 1 1 fun p ↦ by
        have hlen := length_le_length_encList encBits p.2
        simp only [encIn, length_encPair, pow_one]
        omega
    have h2 : PolyBounded (fun p : ℕ × List (List Bool) ↦ (encIn p).length) (fun p ↦ p.1) :=
      PolyBounded.of_forall_le 1 1 fun p ↦ by
        simp only [encIn, length_encPair, encUnary_apply, List.length_replicate, pow_one]
        omega
    exact h1.mul (((PolyBounded.const 6).mul h2).add (PolyBounded.const 3))
  have hstates : ∀ (p : ℕ × List (List Bool)) (i : ℕ), i ≤ p.2.length →
      (encList encPivot ((p.2.take i).foldl (rrefStep p.1) [])).length ≤
        p.2.length * (6 * p.1 + 3) := by
    intro p i hi
    have htake : ∀ L : List (List Bool),
        let st := L.foldl (rrefStep p.1) []
        IsRREF p.1 st ∧ st.length ≤ L.length := by
      intro L
      have hgen : ∀ (L' : List (List Bool)) (acc : List (ℕ × List Bool)),
          IsRREF p.1 acc →
          IsRREF p.1 (L'.foldl (rrefStep p.1) acc) ∧
            (L'.foldl (rrefStep p.1) acc).length ≤ acc.length + L'.length := by
        intro L'
        induction L' with
        | nil => intro acc hacc; exact ⟨hacc, by simp⟩
        | cons v tl ih =>
          intro acc hacc
          obtain ⟨hs_rref, _, hs_len⟩ := rrefStep_spec hacc v
          obtain ⟨hr, hl⟩ := ih (rrefStep p.1 acc v) hs_rref
          exact ⟨hr, by simp only [List.foldl_cons, List.length_cons]; omega⟩
      have hnil : IsRREF p.1 [] :=
        ⟨fun _ h ↦ by simp at h, List.nodup_nil, fun _ hi ↦ by simp at hi⟩
      simpa using hgen L [] hnil
    obtain ⟨hrref, hlen⟩ := htake (p.2.take i)
    have hlen_le : ((p.2.take i).foldl (rrefStep p.1) []).length ≤ p.2.length :=
      hlen.trans (by simp)
    have helem_bound : ∀ L : List (ℕ × List Bool),
        (∀ pr ∈ L, pr.1 < p.1 ∧ pr.2.length = p.1) →
        (encList encPivot L).length ≤ L.length * (6 * p.1 + 3) := by
      intro L
      induction L with
      | nil => intro _; simp [encList_nil]
      | cons pr tl ih =>
        intro hall
        have hpr := hall pr (List.mem_cons_self ..)
        have htl := ih fun q hq ↦ hall q (List.mem_cons_of_mem _ hq)
        simp only [encList_cons, List.length_append, length_frame, List.length_cons]
        have hpr_len : (encPivot pr).length ≤ 2 * p.1 + 1 + p.1 := by
          simp only [encPivot, length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
          omega
        have hmul : (tl.length + 1) * (6 * p.1 + 3) =
            tl.length * (6 * p.1 + 3) + (6 * p.1 + 3) := by ring
        omega
    have hbound := helem_bound _ fun pr hpr ↦ ⟨(hrref.1 pr hpr).1, (hrref.1 pr hpr).2.1⟩
    exact hbound.trans (Nat.mul_le_mul_right _ hlen_le)
  unfold rrefBinary
  exact ComputableInPolyTime.foldlWith (encA := encBits) (encB := encList encPivot)
    (encL := encList encBits) (encP := encUnary)
    (par := fun p : ℕ × List (List Bool) ↦ p.1)
    (list := fun p ↦ p.2)
    (init := fun _ ↦ [])
    (step := rrefStep)
    hm hrows
    (ComputableInPolyTime.const (encIn := encIn) (encOut := encList encPivot) [])
    computableInPolyTime_rrefStep hB hstates

/-- Polynomial-time computability of `freeColsOf`. -/
theorem computableInPolyTime_freeColsOf :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × List Bool) ↦ freeColsOf p.1 p.2)
      (encPair encUnary (encList encPivot)) (encList encUnary) := by
  unfold freeColsOf
  let encIn := encPair encUnary (encList encPivot)
  have hr : ComputableInPolyTime (fun p : ℕ × List (ℕ × List Bool) ↦ List.range p.1)
      encIn (encList encUnary) :=
    ComputableInPolyTime.unary_range' (ComputableInPolyTime.fst encUnary (encList encPivot))
  have htest : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × List Bool)) × ℕ ↦ !(q.1.2.any fun pr ↦ pr.1 == q.2))
      (encPair encIn encUnary) encBool := by
    have hany : ComputableInPolyTime
        (fun q : (ℕ × List (ℕ × List Bool)) × ℕ ↦ q.1.2.any fun pr ↦ pr.1 == q.2)
        (encPair encIn encUnary) encBool :=
      ComputableInPolyTime.anyWithInput
        ((ComputableInPolyTime.snd encUnary (encList encPivot)).comp
          (ComputableInPolyTime.fst encIn encUnary))
        (by fun_prop)
    exact ComputableInPolyTime.bool_not.comp hany
  exact ComputableInPolyTime.filterWithInput hr htest

attribute [local irreducible] freeColsOf in
/-- Polynomial-time computability of `kernelBasisCols`. -/
theorem computableInPolyTime_kernelBasisCols :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × List Bool) ↦ kernelBasisCols p.1 p.2)
      (encPair encUnary (encList encPivot)) (encList encBits) := by
  unfold kernelBasisCols
  dsimp only
  let encIn := encPair encUnary (encList encPivot)
  have hr : ComputableInPolyTime (fun p : ℕ × List (ℕ × List Bool) ↦ List.range p.1)
      encIn (encList encUnary) :=
    ComputableInPolyTime.unary_range' (ComputableInPolyTime.fst encUnary (encList encPivot))
  have hbody : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × List Bool)) × ℕ ↦
        match q.1.2.find? fun pr ↦ pr.1 == q.2 with
        | some (_, prow) => (freeColsOf q.1.1 q.1.2).map fun f ↦ prow.getD f false
        | none => (freeColsOf q.1.1 q.1.2).map fun f ↦ f == q.2)
      (encPair encIn encUnary) encBits := by
    let encQ := encPair encIn encUnary
    have hfrees : ComputableInPolyTime
        (fun q : (ℕ × List (ℕ × List Bool)) × ℕ ↦ freeColsOf q.1.1 q.1.2)
        encQ (encList encUnary) :=
      computableInPolyTime_freeColsOf.comp (ComputableInPolyTime.fst encIn encUnary)
    have hfind : ComputableInPolyTime
        (fun q : (ℕ × List (ℕ × List Bool)) × ℕ ↦ q.1.2.find? fun pr ↦ pr.1 == q.2)
        encQ (encOption encPivot) :=
      ComputableInPolyTime.findWithInput
        ((ComputableInPolyTime.snd encUnary (encList encPivot)).comp
          (ComputableInPolyTime.fst encIn encUnary))
        (by fun_prop)
    have hisSome : ComputableInPolyTime
        (fun q : (ℕ × List (ℕ × List Bool)) × ℕ ↦ (q.1.2.find? fun pr ↦ pr.1 == q.2).isSome)
        encQ encBool := by
      have _ := hfind; fun_prop
    have hprow : ComputableInPolyTime
        (fun q : (ℕ × List (ℕ × List Bool)) × ℕ ↦
          ((q.1.2.find? fun pr ↦ pr.1 == q.2).getD (0, [])).2)
        encQ encBits :=
      (ComputableInPolyTime.snd encUnary encBits).comp
        ((ComputableInPolyTime.optionGetD encPivot).comp
          (hfind.prod (ComputableInPolyTime.const (encIn := encQ) (encOut := encPivot) (0, []))))
    have hsome : ComputableInPolyTime
        (fun q : (ℕ × List (ℕ × List Bool)) × ℕ ↦
          (freeColsOf q.1.1 q.1.2).map fun f ↦
            (((q.1.2.find? fun pr ↦ pr.1 == q.2).getD (0, [])).2).getD f false)
        encQ encBits := by
      have hprow_list : ComputableInPolyTime
          (fun r : ((ℕ × List (ℕ × List Bool)) × ℕ) × ℕ ↦
            ((r.1.1.2.find? fun pr ↦ pr.1 == r.1.2).getD (0, [])).2)
          (encPair encQ encUnary) (encList encBool) :=
        ComputableInPolyTime.bitsToList.comp (hprow.comp (ComputableInPolyTime.fst encQ encUnary))
      have hget : ComputableInPolyTime
          (fun r : ((ℕ × List (ℕ × List Bool)) × ℕ) × ℕ ↦
            (((r.1.1.2.find? fun pr ↦ pr.1 == r.1.2).getD (0, [])).2).getD r.2 false)
          (encPair encQ encUnary) encBool := by
        have _ := hprow_list; fun_prop
      exact ComputableInPolyTime.listToBits.comp (ComputableInPolyTime.mapWithInput hfrees hget)
    have hnone : ComputableInPolyTime
        (fun q : (ℕ × List (ℕ × List Bool)) × ℕ ↦
          (freeColsOf q.1.1 q.1.2).map fun f ↦ f == q.2)
        encQ encBits :=
      ComputableInPolyTime.listToBits.comp
        (ComputableInPolyTime.mapWithInput hfrees (by fun_prop))
    have heq : (fun q : (ℕ × List (ℕ × List Bool)) × ℕ ↦
        match q.1.2.find? fun pr ↦ pr.1 == q.2 with
        | some (_, prow) => (freeColsOf q.1.1 q.1.2).map fun f ↦ prow.getD f false
        | none => (freeColsOf q.1.1 q.1.2).map fun f ↦ f == q.2) =
        fun q ↦
          if (q.1.2.find? fun pr ↦ pr.1 == q.2).isSome then
            (freeColsOf q.1.1 q.1.2).map fun f ↦
              (((q.1.2.find? fun pr ↦ pr.1 == q.2).getD (0, [])).2).getD f false
          else (freeColsOf q.1.1 q.1.2).map fun f ↦ f == q.2 := by
      funext q
      cases q.1.2.find? fun pr ↦ pr.1 == q.2 <;> rfl
    rw [heq]
    exact hisSome.ite hsome hnone
  exact ComputableInPolyTime.mapWithInput hr hbody

/-- Polynomial-time computability of `binaryColsRank` (output in unary). -/
theorem computableInPolyTime_binaryColsRank :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ binaryColsRank p.1 p.2)
      (encPair encUnary (encList encBits)) encUnary :=
  (ComputableInPolyTime.length encPivot).comp computableInPolyTime_rrefBinary

end RrefPolyTime

end PolyTime

end BinaryRREF

end Papers.arxiv_2506_22010

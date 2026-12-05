module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. M. Buchinskiy, M. V. Kotov, A. V.
   Treier, "On tropical knapsack-type problems", arXiv:2503.09983,
   https://arxiv.org/abs/2503.09983, DOI: https://doi.org/10.1142/S021819672650027X. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09983.Encodings
public import Papers.arxiv_2503_09983.TropicalNP2

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_09983.TropicalDP
import Papers.arxiv_2503_09983.TropicalNPBase

/-!
# Principal-Solution Integer Boxes and Mixed-Radix Enumeration for Max-Times Systems

This module formalizes fixed-width bit packing for `MaxTimesMat k` and the principal-solution
integer-box decomposition and mixed-radix bijection for the one-sided tropical max-times linear
system $A \otimes X = B$ (`linSolMaxTimes A B`) from Buchinskiy, Kotov, and Treier, *On tropical
knapsack-type problems* (`arXiv:2503.09983`), under standard Lean axioms.

## Main declarations

- **Bit-packed `MaxTimesMat k` helpers**:
  `matPackMaxTimes`, `matPackMaxTimes_def`, `matPackMaxTimes_length`, `matPackMaxTimes_injOn`,
  `matCellRead_matPackMaxTimes`, and `matPackMaxTimes_eq_build`.
- **Principal-solution integer-box characterization**:
  `argminQuotFn`, `minNumDenFn`, `minNumDenFn_eq_argmin`, `argminQuotFn_le`, `argminQuotMaxTimes`,
  `principalSolMaxTimes_eq_argmin`, `uBoxFn`, `canTightFn`, `slackHiFn`, `activeMaskFn`, `maskMem`,
  `isValidMaskFn`, `boxRadixFn`, `maskCountFn`, `linSolCountFn`, `decodeMaskEntryFn`,
  `maskPrefixSumFn`, `decodeGlobalEntryFn`, `uBoxMaxTimes`, `canTightMaxTimes`,
  `slackHiMaxTimes`, `activeMaskMaxTimes`, `isValidMaskMaxTimes`, `maskCountMaxTimes`, and
  `linSolCountMaxTimes`.
- **Mixed-radix box decoding and global bijection**:
  `decodeMaskMat`, `decodeGlobalMaxTimes`, `linSolCountMaxTimes_eq_ncard_and_bij`,
  `linSolCountMaxTimes_eq_ncard`, and `decodeGlobalMaxTimes_bijOn`.

## Source correspondence

- Section 2, Lemma 1 (`\label{Lemma10}`, lines 284–295) and Section 5, Theorem 3 (`\label{Th3}`,
  lines 895–920): enumeration of $\mathrm{V}(A \otimes X = B)$ over $\mathcal{M}_{\max,\times}^k$
  via the principal solution $X^*(A, B)$ and active row sets $M_{ij}(A, B)$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_09983

open Computability

private lemma add_mul_div_of_lt {i j k : ℕ} (hj : j < k) : (i * k + j) / k = i := by
  have hk : 0 < k := Nat.zero_lt_of_lt hj
  rw [add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hj, zero_add]

private lemma add_mul_mod_of_lt {i j k : ℕ} (hj : j < k) : (i * k + j) % k = j := by
  rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

/-! ### Bit-Packed Max-Times Matrices -/

/-- Fixed-width bit packing (`k ^ 2 * W` bits) of a positive-integer tropical matrix
`A : MaxTimesMat k`. -/
def matPackMaxTimes {k : ℕ} (W : ℕ) (A : MaxTimesMat k) : List Bool :=
  matBitsPack W ((rowMajorList A).map PNat.val)

/-- Unfolding lemma for `matPackMaxTimes`. -/
lemma matPackMaxTimes_def {k : ℕ} (W : ℕ) (A : MaxTimesMat k) :
    matPackMaxTimes W A = matBitsPack W ((rowMajorList A).map PNat.val) := rfl

/-- `matPackMaxTimes W A` has exact bit length `k ^ 2 * W`. -/
lemma matPackMaxTimes_length {k : ℕ} (W : ℕ) (A : MaxTimesMat k) :
    (matPackMaxTimes W A).length = k ^ 2 * W := by
  rw [matPackMaxTimes_def, matBitsPack_length, List.length_map, length_rowMajorList]

private lemma rowMajorList_mem_len_pnat {k : ℕ} (W : ℕ) (A : MaxTimesMat k)
    (hA : ∀ i j : Fin k, (encodeBinaryNat (A i j : ℕ)).length ≤ W) :
    ∀ x ∈ (rowMajorList A).map PNat.val, (encodeBinaryNat x).length ≤ W := by
  intro x hx
  rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
  have hmem : ∀ (l : List (Fin k)),
      ∀ q ∈ l.flatMap (fun i ↦ (List.finRange k).map fun j ↦ A i j),
        (encodeBinaryNat (q : ℕ)).length ≤ W := fun l q hq ↦ by
    simp only [List.mem_flatMap, List.mem_map] at hq
    rcases hq with ⟨i, _, j, _, rfl⟩
    exact hA i j
  exact hmem (List.finRange k) p hp

/-- `matPackMaxTimes W` is injective on `MaxTimesMat k` matrices whose entries have binary
encoding length at most `W`. -/
lemma matPackMaxTimes_injOn {k : ℕ} (W : ℕ) :
    Set.InjOn (matPackMaxTimes (k := k) W)
      {A : MaxTimesMat k | ∀ i j : Fin k, (encodeBinaryNat (A i j : ℕ)).length ≤ W} := by
  intro A hA B hB hEq
  have hL : (rowMajorList A).map PNat.val = (rowMajorList B).map PNat.val :=
    matBitsPack_injective (by simp [length_rowMajorList])
      (rowMajorList_mem_len_pnat W A hA) (rowMajorList_mem_len_pnat W B hB) hEq
  exact rowMajorList_injective (List.map_injective_iff.mpr PNat.coe_injective hL)

/-- Reading flat cell `i.1 * k + j.1` from `matPackMaxTimes W A` recovers `(A i j : ℕ)` whenever
all entries of `A` fit in `W` bits. -/
lemma matCellRead_matPackMaxTimes {k : ℕ} (W : ℕ) (A : MaxTimesMat k)
    (hA : ∀ i j : Fin k, (encodeBinaryNat (A i j : ℕ)).length ≤ W) (i j : Fin k) :
    matCellRead W (matPackMaxTimes W A) (i.1 * k + j.1) = (A i j : ℕ) := by
  have hlt : i.1 * k + j.1 < ((rowMajorList A).map PNat.val).length := by
    rw [List.length_map, length_rowMajorList]
    exact flat_idx_lt_sq i j
  rw [matPackMaxTimes_def, matCellRead_matBitsPack W _ (rowMajorList_mem_len_pnat W A hA) hlt]
  have hltA : i.1 * k + j.1 < (rowMajorList A).length := by simpa using hlt
  rw [List.getElem_map, rowMajorList_getElem_flat A i j hltA]

/-- Expresses `matPackMaxTimes W A` as `matBitsPack W` over `List.range (k ^ 2)` indexed by
quotient and remainder modulo `k`. -/
lemma matPackMaxTimes_eq_build {k : ℕ} [NeZero k] (W : ℕ) (A : MaxTimesMat k) :
    matPackMaxTimes W A =
      matBitsPack W ((List.range (k ^ 2)).map fun r ↦
        if hr : r < k ^ 2 then
          (A ⟨r / k, by rw [sq] at hr; exact Nat.div_lt_of_lt_mul hr⟩
            ⟨r % k, Nat.mod_lt r (NeZero.pos k)⟩ : ℕ)
        else 0) := by
  rw [matPackMaxTimes_def]
  congr 1
  apply List.ext_getElem (by simp [length_rowMajorList])
  intro r h1 h2
  simp only [List.length_map, length_rowMajorList] at h1
  simp only [List.getElem_map, List.getElem_range, dite_eq_left h1]
  have hltA : r < (rowMajorList A).length := by rw [length_rowMajorList]; exact h1
  have hdiv : (⟨r / k, by rw [sq] at h1; exact Nat.div_lt_of_lt_mul h1⟩ : Fin k).1 * k +
      (⟨r % k, Nat.mod_lt r (NeZero.pos k)⟩ : Fin k).1 = r := Nat.div_add_mod' r k
  have hget := rowMajorList_getElem_flat A
    ⟨r / k, by rw [sq] at h1; exact Nat.div_lt_of_lt_mul h1⟩
    ⟨r % k, Nat.mod_lt r (NeZero.pos k)⟩ (by rwa [hdiv])
  simp only [hdiv] at hget
  rw [hget]

/-! ### Principal-Solution Integer Box and Mixed-Radix Enumeration -/

/-- Row index `l : Fin k` minimizing `(b l j : ℚ) / (a l i : ℚ)` via exact integer
cross-multiplication. Operates on `ℕ`-valued matrices so mathematical `MaxTimesMat k` and
bit-packed cell readers share one definition. -/
def argminQuotFn {k : ℕ} [NeZero k] (a b : Fin k → Fin k → ℕ) (i j : Fin k) : Fin k :=
  (List.finRange k).foldl
    (fun acc l ↦ if b l j * a acc i < b acc j * a l i then l else acc)
    ⟨0, NeZero.pos k⟩

/-- Direct pair-returning `(b l* j, a l* i)` version of `argminQuotFn` for polynomial-time binary
evaluation. -/
def minNumDenFn {k : ℕ} [NeZero k] (a b : Fin k → Fin k → ℕ) (i j : Fin k) : ℕ × ℕ :=
  (List.finRange k).foldl
    (fun acc l ↦ if b l j * acc.2 < acc.1 * a l i then (b l j, a l i) else acc)
    (b ⟨0, NeZero.pos k⟩ j, a ⟨0, NeZero.pos k⟩ i)

/-- `minNumDenFn` returns the numerator and denominator at the minimizing index `argminQuotFn`. -/
lemma minNumDenFn_eq_argmin {k : ℕ} [NeZero k] (a b : Fin k → Fin k → ℕ) (i j : Fin k) :
    minNumDenFn a b i j =
      (b (argminQuotFn a b i j) j, a (argminQuotFn a b i j) i) := by
  dsimp only [minNumDenFn, argminQuotFn]
  have hgen : ∀ (ls : List (Fin k)) (init : Fin k),
      ls.foldl (fun acc l ↦ if b l j * acc.2 < acc.1 * a l i then (b l j, a l i) else acc)
        (b init j, a init i) =
      (b (ls.foldl (fun acc l ↦ if b l j * a acc i < b acc j * a l i then l else acc) init) j,
       a (ls.foldl (fun acc l ↦ if b l j * a acc i < b acc j * a l i then l else acc) init) i) := by
    intro ls
    induction ls with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro init
      dsimp only [List.foldl_cons]
      split_ifs with h <;> exact ih _
  exact hgen (List.finRange k) ⟨0, NeZero.pos k⟩

private lemma argminQuotFn_fold_spec {k : ℕ} (a b : Fin k → Fin k → ℕ) (i j : Fin k)
    (ha : ∀ l, 0 < a l i) :
    ∀ (ls : List (Fin k)) (init : Fin k),
      let r := ls.foldl (fun acc l ↦ if b l j * a acc i < b acc j * a l i then l else acc) init
      (r = init ∨ r ∈ ls) ∧ b r j * a init i ≤ b init j * a r i ∧
        ∀ l ∈ ls, b r j * a l i ≤ b l j * a r i := by
  intro ls
  induction ls with
  | nil => intro init; exact ⟨Or.inl rfl, le_rfl, fun _ h ↦ by simp at h⟩
  | cons x xs ih =>
    intro init
    dsimp only [List.foldl_cons]
    let nxt := if b x j * a init i < b init j * a x i then x else init
    obtain ⟨hmem, hle_nxt, hall_xs⟩ := ih nxt
    have hx_le : b nxt j * a init i ≤ b init j * a nxt i ∧ b nxt j * a x i ≤ b x j * a nxt i := by
      dsimp only [nxt]; split_ifs with hlt
      · exact ⟨hlt.le, le_rfl⟩
      · exact ⟨le_rfl, Nat.not_lt.mp hlt⟩
    let r := xs.foldl (fun acc l ↦ if b l j * a acc i < b acc j * a l i then l else acc) nxt
    have htrans : ∀ u v w : Fin k,
        b u j * a v i ≤ b v j * a u i → b v j * a w i ≤ b w j * a v i →
          b u j * a w i ≤ b w j * a u i := fun u v w huv hvw ↦ by
      have hav : 0 < a v i := ha v
      nlinarith
    refine ⟨?_, htrans r nxt init hle_nxt hx_le.1, fun l hl ↦ ?_⟩
    · rcases hmem with hr | hr
      · rw [hr]; dsimp only [nxt]; split_ifs
        · exact Or.inr List.mem_cons_self
        · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ hr)
    · rcases List.mem_cons.mp hl with rfl | hls
      · exact htrans r nxt l hle_nxt hx_le.2
      · exact hall_xs l hls

/-- Cross-multiplied minimality of `argminQuotFn` when denominators `a r i` are positive. -/
lemma argminQuotFn_le {k : ℕ} [NeZero k] (a b : Fin k → Fin k → ℕ) (i j l : Fin k)
    (ha : ∀ r, 0 < a r i) :
    b (argminQuotFn a b i j) j * a l i ≤ b l j * a (argminQuotFn a b i j) i :=
  (argminQuotFn_fold_spec a b i j ha (List.finRange k) ⟨0, NeZero.pos k⟩).2.2
    l (List.mem_finRange l)

/-- Minimizing row index achieving the principal solution entry `X^*(A, B)_{ij}` over
`MaxTimesMat k`. -/
def argminQuotMaxTimes {k : ℕ} [NeZero k] (A B : MaxTimesMat k) (i j : Fin k) : Fin k :=
  argminQuotFn (fun r c ↦ (A r c : ℕ)) (fun r c ↦ (B r c : ℕ)) i j

/-- Expresses `principalSolMaxTimes A B i j` as the quotient at `argminQuotMaxTimes A B i j`. -/
lemma principalSolMaxTimes_eq_argmin {k : ℕ} [NeZero k] (A B : MaxTimesMat k) (i j : Fin k) :
    principalSolMaxTimes A B i j =
      ((B (argminQuotMaxTimes A B i j) j : ℕ) : ℚ) /
        ((A (argminQuotMaxTimes A B i j) i : ℕ) : ℚ) := by
  rw [principalSolMaxTimes_apply]
  apply le_antisymm
  · exact Finset.inf'_le (fun l : Fin k ↦ ((B l j : ℕ) : ℚ) / ((A l i : ℕ) : ℚ))
      (Finset.mem_univ (argminQuotMaxTimes A B i j))
  · refine Finset.le_inf' Finset.univ_nonempty _ fun l _ ↦ ?_
    have hA1 : (0 : ℚ) < ((A (argminQuotMaxTimes A B i j) i : ℕ) : ℚ) :=
      Nat.cast_pos.mpr (A _ _).pos
    have hA2 : (0 : ℚ) < ((A l i : ℕ) : ℚ) := Nat.cast_pos.mpr (A l i).pos
    rw [div_le_div_iff₀ hA1 hA2]
    exact_mod_cast argminQuotFn_le (fun r c ↦ (A r c : ℕ)) (fun r c ↦ (B r c : ℕ))
      i j l (fun r ↦ (A r i).pos)

/-- Integer upper bound `⌊X^*(A, B)_{ij}⌋` computed on `ℕ`-valued matrices. -/
def uBoxFn {k : ℕ} [NeZero k] (a b : Fin k → Fin k → ℕ) (i j : Fin k) : ℕ :=
  let nd := minNumDenFn a b i j
  nd.1 / nd.2

/-- Whether cell `(i, j)` admits tight integer equality `X_{ij} = X^*(A, B)_{ij}`. -/
def canTightFn {k : ℕ} [NeZero k] (a b : Fin k → Fin k → ℕ) (i j : Fin k) : Bool :=
  let nd := minNumDenFn a b i j
  decide (nd.1 % nd.2 = 0)

/-- Maximum allowed slack value for `(i, j)` when strictly below `X^*(A, B)_{ij}` (`u_{ij} - 1`
when `X^*(A, B)_{ij}` is an integer, and `u_{ij}` otherwise). -/
def slackHiFn {k : ℕ} [NeZero k] (a b : Fin k → Fin k → ℕ) (i j : Fin k) : ℕ :=
  if canTightFn a b i j then uBoxFn a b i j - 1 else uBoxFn a b i j

/-- Active row indicator deciding `(l, j) ∈ M_{ij}(A, B)` via exact cross-multiplication. -/
def activeMaskFn {k : ℕ} [NeZero k] (a b : Fin k → Fin k → ℕ) (i j l : Fin k) : Bool :=
  let nd := minNumDenFn a b i j
  decide (b l j * nd.2 = nd.1 * a l i)

/-- Bitmask membership `(i, j) ∈ mask` indexed by flat coordinate `i.1 * k + j.1`. -/
def maskMem {k : ℕ} (mask : ℕ) (i j : Fin k) : Bool :=
  Nat.testBit mask (i.1 * k + j.1)

/-- Decides whether tight-cell bitmask `mask < 2 ^ (k ^ 2)` defines a nonempty integer box whose
tight cells cover every `(l, j)` via active sets $M_{ij}(A, B)$. -/
def isValidMaskFn {k : ℕ} [NeZero k] (a b : Fin k → Fin k → ℕ) (mask : ℕ) : Bool :=
  ((List.finRange k).all fun i ↦ (List.finRange k).all fun j ↦
    if maskMem mask i j then canTightFn a b i j else decide (1 ≤ slackHiFn a b i j)) &&
  ((List.finRange k).all fun l ↦ (List.finRange k).all fun j ↦
    (List.finRange k).any fun i ↦ maskMem mask i j && activeMaskFn a b i j l)

/-- Per-coordinate mixed-radix base for flat coordinate `r ∈ [0, k ^ 2)` under tight bitmask
`mask`. -/
def boxRadixFn {k : ℕ} [NeZero k] (a b : Fin k → Fin k → ℕ) (mask r : ℕ) : ℕ :=
  if hr : r < k ^ 2 then
    let qi : Fin k := ⟨r / k, by rw [sq] at hr; exact Nat.div_lt_of_lt_mul hr⟩
    let qj : Fin k := ⟨r % k, Nat.mod_lt r (NeZero.pos k)⟩
    if maskMem mask qi qj then 1 else slackHiFn a b qi qj
  else 1

/-- Unfolding lemma for `boxRadixFn`. -/
lemma boxRadixFn_def {k : ℕ} [NeZero k] (a b : Fin k → Fin k → ℕ) (mask r : ℕ) :
    boxRadixFn a b mask r =
      if hr : r < k ^ 2 then
        let qi : Fin k := ⟨r / k, by rw [sq] at hr; exact Nat.div_lt_of_lt_mul hr⟩
        let qj : Fin k := ⟨r % k, Nat.mod_lt r (NeZero.pos k)⟩
        if maskMem mask qi qj then 1 else slackHiFn a b qi qj
      else 1 := rfl

/-- Cardinality of the integer solution box associated with tight-cell bitmask `mask`. -/
def maskCountFn {k : ℕ} [NeZero k] (a b : Fin k → Fin k → ℕ) (mask : ℕ) : ℕ :=
  if isValidMaskFn a b mask then ((List.range (k ^ 2)).map (boxRadixFn a b mask)).prod else 0

/-- Total solution count across all tight-cell bitmasks `mask < 2 ^ (k ^ 2)`. -/
def linSolCountFn {k : ℕ} [NeZero k] (a b : Fin k → Fin k → ℕ) : ℕ :=
  ((List.range (2 ^ (k ^ 2))).map (maskCountFn a b)).sum

/-- Mixed-radix entry decoding at cell `(i, j)` for box index `idx < maskCountFn a b mask`. -/
def decodeMaskEntryFn {k : ℕ} [NeZero k] (a b : Fin k → Fin k → ℕ) (mask idx : ℕ)
    (i j : Fin k) : ℕ :=
  if maskMem mask i j then uBoxFn a b i j
  else
    let r := i.1 * k + j.1
    let stride := ((List.range r).map (boxRadixFn a b mask)).prod
    1 + (idx / stride) % slackHiFn a b i j

/-- Unfolding lemma for `decodeMaskEntryFn`. -/
lemma decodeMaskEntryFn_def {k : ℕ} [NeZero k] (a b : Fin k → Fin k → ℕ) (mask idx : ℕ)
    (i j : Fin k) :
    decodeMaskEntryFn a b mask idx i j =
      if maskMem mask i j then uBoxFn a b i j
      else
        let r := i.1 * k + j.1
        let stride := ((List.range r).map (boxRadixFn a b mask)).prod
        1 + (idx / stride) % slackHiFn a b i j := rfl

/-- Prefix sum `∑ m < mask, maskCountFn a b m` locating box `mask` in global enumeration order. -/
def maskPrefixSumFn {k : ℕ} [NeZero k] (a b : Fin k → Fin k → ℕ) (mask : ℕ) : ℕ :=
  ((List.range mask).map (maskCountFn a b)).sum

/-- Global solution entry decoding at cell `(i, j)` for global index `g < linSolCountFn a b`. -/
def decodeGlobalEntryFn {k : ℕ} [NeZero k] (a b : Fin k → Fin k → ℕ) (g : ℕ) (i j : Fin k) : ℕ :=
  (List.range (2 ^ (k ^ 2))).foldl
    (fun acc mask ↦
      let p0 := maskPrefixSumFn a b mask
      let cnt := maskCountFn a b mask
      if p0 ≤ g ∧ g < p0 + cnt then decodeMaskEntryFn a b mask (g - p0) i j else acc)
    1

/-- Integer floor `⌊X^*(A, B)_{ij}⌋` of the principal solution for `A B : MaxTimesMat k`. -/
def uBoxMaxTimes {k : ℕ} [NeZero k] (A B : MaxTimesMat k) (i j : Fin k) : ℕ :=
  uBoxFn (fun r c ↦ (A r c : ℕ)) (fun r c ↦ (B r c : ℕ)) i j

/-- Boolean indicator of whether `X^*(A, B)_{ij}` is an integer for `A B : MaxTimesMat k`. -/
def canTightMaxTimes {k : ℕ} [NeZero k] (A B : MaxTimesMat k) (i j : Fin k) : Bool :=
  canTightFn (fun r c ↦ (A r c : ℕ)) (fun r c ↦ (B r c : ℕ)) i j

/-- Strict-slack integer upper bound for cell `(i, j)` of `A ⊗ X = B` over `MaxTimesMat k`. -/
def slackHiMaxTimes {k : ℕ} [NeZero k] (A B : MaxTimesMat k) (i j : Fin k) : ℕ :=
  slackHiFn (fun r c ↦ (A r c : ℕ)) (fun r c ↦ (B r c : ℕ)) i j

/-- Boolean indicator of `(l, j) ∈ activeMaxTimes A B i j` ($M_{ij}(A, B)$). -/
def activeMaskMaxTimes {k : ℕ} [NeZero k] (A B : MaxTimesMat k) (i j l : Fin k) : Bool :=
  activeMaskFn (fun r c ↦ (A r c : ℕ)) (fun r c ↦ (B r c : ℕ)) i j l

/-- Validity predicate on tight-cell bitmask `mask` for `A B : MaxTimesMat k`. -/
def isValidMaskMaxTimes {k : ℕ} [NeZero k] (A B : MaxTimesMat k) (mask : ℕ) : Bool :=
  isValidMaskFn (fun r c ↦ (A r c : ℕ)) (fun r c ↦ (B r c : ℕ)) mask

/-- Number of solutions in `linSolMaxTimes A B` having tight-cell bitmask `mask`. -/
def maskCountMaxTimes {k : ℕ} [NeZero k] (A B : MaxTimesMat k) (mask : ℕ) : ℕ :=
  maskCountFn (fun r c ↦ (A r c : ℕ)) (fun r c ↦ (B r c : ℕ)) mask

/-- Total count of solutions to `A ⊗ X = B` computed by summing `maskCountMaxTimes` over all
`2 ^ (k ^ 2)` tight-cell bitmasks. -/
def linSolCountMaxTimes {k : ℕ} [NeZero k] (A B : MaxTimesMat k) : ℕ :=
  linSolCountFn (fun r c ↦ (A r c : ℕ)) (fun r c ↦ (B r c : ℕ))

/-- Whenever cell `(i, j)` can be tight, `uBoxMaxTimes A B i j` is positive. -/
lemma uBoxMaxTimes_pos_of_canTight {k : ℕ} [NeZero k] (A B : MaxTimesMat k) {i j : Fin k}
    (ht : canTightMaxTimes A B i j = true) : 1 ≤ uBoxMaxTimes A B i j := by
  dsimp only [canTightMaxTimes, canTightFn, uBoxMaxTimes, uBoxFn] at ht ⊢
  rw [minNumDenFn_eq_argmin] at ht ⊢
  simp only [decide_eq_true_eq] at ht
  let l := argminQuotFn (fun r c ↦ (A r c : ℕ)) (fun r c ↦ (B r c : ℕ)) i j
  have hBpos : 0 < (B l j : ℕ) := (B l j).pos
  have hApos : 0 < (A l i : ℕ) := (A l i).pos
  have hdvd : (A l i : ℕ) ∣ (B l j : ℕ) := Nat.dvd_of_mod_eq_zero ht
  exact Nat.div_pos (Nat.le_of_dvd hBpos hdvd) hApos

/-- Integer inequality `(x : ℚ) ≤ X^*(A, B)_{ij}` holds iff `x ≤ uBoxMaxTimes A B i j`. -/
lemma le_principalSolMaxTimes_iff {k : ℕ} [NeZero k] (A B : MaxTimesMat k) (i j : Fin k)
    (x : ℕ) :
    (x : ℚ) ≤ principalSolMaxTimes A B i j ↔ x ≤ uBoxMaxTimes A B i j := by
  rw [principalSolMaxTimes_eq_argmin]
  dsimp only [uBoxMaxTimes, uBoxFn, argminQuotMaxTimes]
  rw [minNumDenFn_eq_argmin]
  let l := argminQuotFn (fun r c ↦ (A r c : ℕ)) (fun r c ↦ (B r c : ℕ)) i j
  have hApos : (0 : ℚ) < ((A l i : ℕ) : ℚ) := Nat.cast_pos.mpr (A l i).pos
  rw [le_div_iff₀ hApos]
  constructor
  · intro h
    have hnat : x * (A l i : ℕ) ≤ (B l j : ℕ) := by exact_mod_cast h
    exact (Nat.le_div_iff_mul_le (A l i).pos).mpr hnat
  · intro h
    have hnat : x * (A l i : ℕ) ≤ (B l j : ℕ) := (Nat.le_div_iff_mul_le (A l i).pos).mp h
    exact_mod_cast hnat

/-- Integer equality `(x : ℚ) = X^*(A, B)_{ij}` holds iff `canTightMaxTimes A B i j = true` and
`x = uBoxMaxTimes A B i j`. -/
lemma eq_principalSolMaxTimes_iff {k : ℕ} [NeZero k] (A B : MaxTimesMat k) (i j : Fin k)
    (x : ℕ) :
    (x : ℚ) = principalSolMaxTimes A B i j ↔
      canTightMaxTimes A B i j = true ∧ x = uBoxMaxTimes A B i j := by
  rw [principalSolMaxTimes_eq_argmin]
  dsimp only [canTightMaxTimes, canTightFn, uBoxMaxTimes, uBoxFn, argminQuotMaxTimes]
  rw [minNumDenFn_eq_argmin]
  let l := argminQuotFn (fun r c ↦ (A r c : ℕ)) (fun r c ↦ (B r c : ℕ)) i j
  have hAne : ((A l i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (A l i).ne_zero
  rw [eq_div_iff hAne, decide_eq_true_eq]
  constructor
  · intro h
    have hnat : x * (A l i : ℕ) = (B l j : ℕ) := by exact_mod_cast h
    refine ⟨?_, ((Nat.div_eq_of_eq_mul_left (A l i).pos hnat.symm)).symm⟩
    change (B l j : ℕ) % (A l i : ℕ) = 0
    rw [← hnat]
    exact Nat.mul_mod_left x (A l i : ℕ)
  · rintro ⟨hmod, rfl⟩
    have hdvd : (A l i : ℕ) ∣ (B l j : ℕ) := Nat.dvd_of_mod_eq_zero hmod
    have hnat : ((B l j : ℕ) / (A l i : ℕ)) * (A l i : ℕ) = (B l j : ℕ) :=
      Nat.div_mul_cancel hdvd
    exact_mod_cast hnat

/-- Strict integer inequality `(x : ℚ) < X^*(A, B)_{ij}` holds iff `x ≤ slackHiMaxTimes A B i j`. -/
lemma lt_principalSolMaxTimes_iff {k : ℕ} [NeZero k] (A B : MaxTimesMat k) (i j : Fin k)
    (x : ℕ) :
    (x : ℚ) < principalSolMaxTimes A B i j ↔ x ≤ slackHiMaxTimes A B i j := by
  rw [lt_iff_le_and_ne, ne_eq, le_principalSolMaxTimes_iff, eq_principalSolMaxTimes_iff]
  dsimp only [slackHiMaxTimes, slackHiFn]
  change (x ≤ uBoxMaxTimes A B i j ∧ ¬ (canTightMaxTimes A B i j = true ∧
    x = uBoxMaxTimes A B i j)) ↔
      x ≤ if canTightMaxTimes A B i j = true then uBoxMaxTimes A B i j - 1
        else uBoxMaxTimes A B i j
  by_cases ht : canTightMaxTimes A B i j = true
  · simp only [ht, ↓reduceIte, true_and]
    have hpos := uBoxMaxTimes_pos_of_canTight A B ht
    omega
  · simp [ht]

/-- Equivalence between `(l, j) ∈ activeMaxTimes A B i j` and `activeMaskMaxTimes A B i j l`. -/
lemma mem_activeMaxTimes_iff_mask {k : ℕ} [NeZero k] (A B : MaxTimesMat k) (i j l : Fin k) :
    (l, j) ∈ activeMaxTimes A B i j ↔ activeMaskMaxTimes A B i j l = true := by
  rw [mem_activeMaxTimes_iff, principalSolMaxTimes_eq_argmin]
  dsimp only [activeMaskMaxTimes, activeMaskFn, argminQuotMaxTimes]
  rw [minNumDenFn_eq_argmin]
  let l0 := argminQuotFn (fun r c ↦ (A r c : ℕ)) (fun r c ↦ (B r c : ℕ)) i j
  have hA1 : (0 : ℚ) < ((A l0 i : ℕ) : ℚ) := Nat.cast_pos.mpr (A l0 i).pos
  have hA2 : (0 : ℚ) < ((A l i : ℕ) : ℚ) := Nat.cast_pos.mpr (A l i).pos
  simp only [true_and, decide_eq_true_eq]
  rw [div_eq_div_iff hA1.ne' hA2.ne']
  constructor
  · intro h
    have hnat : (B l0 j : ℕ) * (A l i : ℕ) = (B l j : ℕ) * (A l0 i : ℕ) := by exact_mod_cast h
    exact hnat.symm
  · intro h
    have hnat : (B l j : ℕ) * (A l0 i : ℕ) = (B l0 j : ℕ) * (A l i : ℕ) := h
    exact_mod_cast hnat.symm

/-! ### Bitmask Helpers and Mixed-Radix Bijection -/

private lemma sum_two_pow_range_lt (n : ℕ) : ∑ r ∈ Finset.range n, 2 ^ r < 2 ^ n := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, pow_succ']; omega

private lemma sum_two_pow_lt_of_subset (T : Finset ℕ) (n : ℕ) (hT : ∀ r ∈ T, r < n) :
    ∑ r ∈ T, 2 ^ r < 2 ^ n :=
  (Finset.sum_le_sum_of_subset fun r hr ↦ Finset.mem_range.mpr (hT r hr)).trans_lt
    (sum_two_pow_range_lt n)

private lemma testBit_eq_decide_div_mod_one (m q : ℕ) :
    m.testBit q = decide ((m / 2 ^ q) % 2 = 1) := by
  rw [Nat.testBit, Nat.and_comm, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  have hlt : (m / 2 ^ q) % 2 < 2 := Nat.mod_lt _ (by decide)
  rcases (by omega : (m / 2 ^ q) % 2 = 0 ∨ (m / 2 ^ q) % 2 = 1) with h | h <;> simp [h]

private lemma testBit_sum_two_pow (T : Finset ℕ) (q : ℕ) :
    (∑ r ∈ T, 2 ^ r).testBit q = decide (q ∈ T) := by
  have hsplit : T = T.filter (· < q) ∪ (if q ∈ T then {q} else ∅) ∪ T.filter (q < ·) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    split_ifs with hq <;> constructor <;> intro hx
    · rcases Nat.lt_trichotomy x q with h | rfl | h
      · exact Or.inl (Or.inl ⟨hx, h⟩)
      · exact Or.inl (Or.inr (Finset.mem_singleton_self _))
      · exact Or.inr ⟨hx, h⟩
    · rcases hx with (⟨hx, _⟩ | h) | ⟨hx, _⟩
      · exact hx
      · rw [Finset.mem_singleton] at h; subst h; exact hq
      · exact hx
    · rcases Nat.lt_trichotomy x q with h | rfl | h
      · exact Or.inl (Or.inl ⟨hx, h⟩)
      · exact absurd hx hq
      · exact Or.inr ⟨hx, h⟩
    · rcases hx with (⟨hx, _⟩ | h) | ⟨hx, _⟩
      · exact hx
      · exact False.elim (Finset.notMem_empty x h)
      · exact hx
  have hd1 : Disjoint (T.filter (· < q)) (if q ∈ T then {q} else ∅) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have hlt : x < q := (Finset.mem_filter.mp hx1).2
    split_ifs at hx2 with hq
    · rw [Finset.mem_singleton] at hx2; omega
    · exact Finset.notMem_empty x hx2
  have hd2 : Disjoint (T.filter (· < q) ∪ (if q ∈ T then {q} else ∅)) (T.filter (q < ·)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have hgt : q < x := (Finset.mem_filter.mp hx2).2
    rcases Finset.mem_union.mp hx1 with hx1 | hmid
    · have hlt : x < q := (Finset.mem_filter.mp hx1).2; omega
    · split_ifs at hmid with hq
      · rw [Finset.mem_singleton] at hmid; omega
      · exact Finset.notMem_empty x hmid
  let low := ∑ r ∈ T.filter (· < q), 2 ^ r
  let mid := ∑ r ∈ (if q ∈ T then {q} else ∅), 2 ^ r
  let high := ∑ r ∈ T.filter (q < ·), 2 ^ r
  have hsum : ∑ r ∈ T, 2 ^ r = low + mid + high := by
    conv_lhs => rw [hsplit]
    rw [Finset.sum_union hd2, Finset.sum_union hd1]
  have hlow_lt : low < 2 ^ q :=
    sum_two_pow_lt_of_subset _ q fun x hx ↦ (Finset.mem_filter.mp hx).2
  have hhigh_dvd : 2 ^ (q + 1) ∣ high := by
    refine Finset.dvd_sum fun r hr ↦ ?_
    have hqr : q + 1 ≤ r := (Finset.mem_filter.mp hr).2
    exact Nat.pow_dvd_pow 2 hqr
  rcases hhigh_dvd with ⟨K, hK⟩
  have hpow : 2 ^ (q + 1) = 2 ^ q * 2 := by rw [pow_succ]
  rw [hsum, hK, hpow]
  have h2q : 0 < 2 ^ q := Nat.two_pow_pos q
  have hdiv : (low + mid + 2 ^ q * 2 * K) / 2 ^ q =
      (low + mid) / 2 ^ q + 2 * K := by
    rw [show 2 ^ q * 2 * K = (2 * K) * 2 ^ q by ring]
    exact Nat.add_mul_div_right _ _ h2q
  rw [testBit_eq_decide_div_mod_one, hdiv, Nat.add_mul_mod_self_left]
  by_cases hq : q ∈ T
  · have hmid : mid = 2 ^ q := by simp [mid, hq]
    rw [hmid]
    have hdiv2 : (low + 2 ^ q) / 2 ^ q = 1 := by
      rw [show low + 2 ^ q = low + 1 * 2 ^ q by ring, Nat.add_mul_div_right _ _ h2q,
        Nat.div_eq_of_lt hlow_lt, zero_add]
    simp [hq, hdiv2]
  · have hmid : mid = 0 := by simp [mid, hq]
    rw [hmid, add_zero, Nat.div_eq_of_lt hlow_lt]
    simp [hq]

private lemma mr_prod_range_pos (d : ℕ → ℕ) (n : ℕ) (hd : ∀ r < n, 1 ≤ d r) :
    0 < ∏ r ∈ Finset.range n, d r :=
  Finset.prod_pos fun r hr ↦ hd r (Finset.mem_range.mp hr)

private lemma mr_prod_dvd_prod {d : ℕ → ℕ} {r n : ℕ} (hrn : r < n) :
    (∏ q ∈ Finset.range r, d q) * d r ∣ ∏ q ∈ Finset.range n, d q := by
  induction n with
  | zero => exact absurd hrn (Nat.not_lt_zero r)
  | succ m ih =>
    rw [Finset.prod_range_succ]
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hrn) with rfl | hrm
    · exact dvd_rfl
    · exact dvd_mul_of_dvd_left (ih hrm) (d m)

private lemma mr_encode_lt (d c : ℕ → ℕ) (n : ℕ) (hc : ∀ r < n, c r < d r) :
    (∑ r ∈ Finset.range n, c r * ∏ q ∈ Finset.range r, d q) < ∏ r ∈ Finset.range n, d r := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hlt := ih fun r hr ↦ hc r (Nat.lt_succ_of_lt hr)
    have hcm : c m ≤ d m - 1 := Nat.le_pred_of_lt (hc m (Nat.lt_succ_self m))
    have hdm : 1 ≤ d m := Nat.one_le_of_lt (hc m (Nat.lt_succ_self m))
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hprod_le : c m * (∏ q ∈ Finset.range m, d q) ≤
        (d m - 1) * (∏ q ∈ Finset.range m, d q) :=
      Nat.mul_le_mul_right _ hcm
    have hmul : (∏ q ∈ Finset.range m, d q) * d m =
        (∏ q ∈ Finset.range m, d q) + (d m - 1) * (∏ q ∈ Finset.range m, d q) := by
      have : d m = 1 + (d m - 1) := by omega
      conv_lhs => rw [this, Nat.mul_add, Nat.mul_one, mul_comm _ (d m - 1)]
    omega

private lemma mr_digit_encode (d c : ℕ → ℕ) (n : ℕ) (hc : ∀ r < n, c r < d r)
    {r : ℕ} (hr : r < n) :
    ((∑ j ∈ Finset.range n, c j * ∏ q ∈ Finset.range j, d q) /
      ∏ q ∈ Finset.range r, d q) % d r = c r := by
  have hd : ∀ s < n, 1 ≤ d s := fun s hs ↦ Nat.one_le_of_lt (hc s hs)
  have hsplit : Finset.range n = Finset.range r ∪
      (insert r (Finset.Ico (r + 1) n)) := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico, Finset.mem_range]; omega
  have hdisj : Disjoint (Finset.range r) (insert r (Finset.Ico (r + 1) n)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico] at hx1 hx2; omega
  have hnot : r ∉ Finset.Ico (r + 1) n := by simp
  let low := ∑ j ∈ Finset.range r, c j * ∏ q ∈ Finset.range j, d q
  let hi := ∑ j ∈ Finset.Ico (r + 1) n, c j * ∏ q ∈ Finset.range j, d q
  let Pr := ∏ q ∈ Finset.range r, d q
  have hPr_pos : 0 < Pr := mr_prod_range_pos d r fun s hs ↦ hd s (hs.trans hr)
  have hlow_lt : low < Pr := mr_encode_lt d c r fun s hs ↦ hc s (hs.trans hr)
  have hhi_dvd : Pr * d r ∣ hi := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    have hjr : r < j := (Finset.mem_Ico.mp hj).1
    exact dvd_mul_of_dvd_right (mr_prod_dvd_prod hjr) _
  rcases hhi_dvd with ⟨K, hK⟩
  have hsum : ∑ j ∈ Finset.range n, c j * ∏ q ∈ Finset.range j, d q =
      low + (c r * Pr + (d r * K) * Pr) := by
    conv_lhs => rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert hnot]
    change low + (c r * Pr + hi) = _
    rw [hK]; ring
  rw [hsum]
  have hdiv : (low + (c r * Pr + d r * K * Pr)) / Pr = c r + d r * K := by
    rw [← Nat.add_mul, Nat.add_mul_div_right _ _ hPr_pos, Nat.div_eq_of_lt hlow_lt, zero_add]
  rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc r hr)]

private lemma mr_encode_inj (d : ℕ → ℕ) (n : ℕ) (hd : ∀ r < n, 1 ≤ d r) :
    ∀ idx < ∏ r ∈ Finset.range n, d r,
      (∑ r ∈ Finset.range n,
        ((idx / ∏ q ∈ Finset.range r, d q) % d r) * ∏ q ∈ Finset.range r, d q) = idx := by
  induction n with
  | zero => intro idx hidx; simp at hidx; simp [hidx]
  | succ m ih =>
    intro idx hidx
    rw [Finset.prod_range_succ] at hidx
    let Pm := ∏ r ∈ Finset.range m, d r
    have hPm_pos : 0 < Pm := mr_prod_range_pos d m fun r hr ↦ hd r (Nat.lt_succ_of_lt hr)
    have hmod_lt : idx % Pm < Pm := Nat.mod_lt idx hPm_pos
    have hih := ih (fun r hr ↦ hd r (Nat.lt_succ_of_lt hr)) (idx % Pm) hmod_lt
    have hcongr : ∀ r ∈ Finset.range m,
        ((idx / ∏ q ∈ Finset.range r, d q) % d r) * (∏ q ∈ Finset.range r, d q) =
          (((idx % Pm) / ∏ q ∈ Finset.range r, d q) % d r) * (∏ q ∈ Finset.range r, d q) := by
      intro r hr
      have hrm : r < m := Finset.mem_range.mp hr
      rcases mr_prod_dvd_prod (d := d) hrm with ⟨K, hK⟩
      let Pr := ∏ q ∈ Finset.range r, d q
      have hPr_pos : 0 < Pr :=
        mr_prod_range_pos d r fun s hs ↦ hd s (hs.trans (Nat.lt_succ_of_lt hrm))
      have hPm_eq : Pm = Pr * d r * K := hK
      have hdecomp : idx = idx % Pm + (idx / Pm) * (Pr * d r * K) := by
        rw [← hPm_eq]; exact (Nat.mod_add_div' idx Pm).symm
      congr 1
      conv_lhs =>
        rw [hdecomp,
          show (idx / Pm) * (Pr * d r * K) = ((idx / Pm) * d r * K) * Pr by ring,
          Nat.add_mul_div_right _ _ hPr_pos,
          show (idx / Pm) * d r * K = d r * ((idx / Pm) * K) by ring,
          Nat.add_mul_mod_self_left]
    rw [Finset.sum_range_succ, Finset.sum_congr rfl hcongr, hih]
    have hdiv_lt : idx / Pm < d m := (Nat.div_lt_iff_lt_mul hPm_pos).mpr (by rwa [mul_comm])
    rw [Nat.mod_eq_of_lt hdiv_lt, add_comm, Nat.div_add_mod']

private lemma list_range_prod_eq_finset (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).prod = ∏ r ∈ Finset.range n, f r := by
  induction n with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ih, Finset.prod_range_succ]

private lemma list_range_sum_eq_finset (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ r ∈ Finset.range n, f r := by
  induction n with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih, Finset.sum_range_succ]

/-- Decodes a `MaxTimesMat k` from `linSolMaxTimes A B` at valid `(mask, idx)`. -/
def decodeMaskMat {k : ℕ} [NeZero k] (A B : MaxTimesMat k) (mask idx : ℕ) : MaxTimesMat k :=
  fun i j ↦
    ⟨max 1 (decodeMaskEntryFn (fun r c ↦ (A r c : ℕ)) (fun r c ↦ (B r c : ℕ)) mask idx i j),
      by omega⟩

private lemma coe_decodeMaskMat {k : ℕ} [NeZero k] (A B : MaxTimesMat k) (mask idx : ℕ)
    (i j : Fin k) :
    (decodeMaskMat A B mask idx i j : ℕ) =
      max 1 (decodeMaskEntryFn (fun r c ↦ (A r c : ℕ)) (fun r c ↦ (B r c : ℕ)) mask idx i j) :=
  rfl

/-- Decodes a `MaxTimesMat k` from global solution index `g < linSolCountMaxTimes A B`. -/
def decodeGlobalMaxTimes {k : ℕ} [NeZero k] (A B : MaxTimesMat k) (g : ℕ) : MaxTimesMat k :=
  fun i j ↦
    ⟨max 1 (decodeGlobalEntryFn (fun r c ↦ (A r c : ℕ)) (fun r c ↦ (B r c : ℕ)) g i j),
      by omega⟩

private lemma coe_decodeGlobalMaxTimes {k : ℕ} [NeZero k] (A B : MaxTimesMat k) (g : ℕ)
    (i j : Fin k) :
    (decodeGlobalMaxTimes A B g i j : ℕ) =
      max 1 (decodeGlobalEntryFn (fun r c ↦ (A r c : ℕ)) (fun r c ↦ (B r c : ℕ)) g i j) :=
  rfl

/-- Joint exactness of `linSolCountMaxTimes A B` and bijectivity of `decodeGlobalMaxTimes A B` onto
the one-sided solution set `linSolMaxTimes A B`. -/
lemma linSolCountMaxTimes_eq_ncard_and_bij {k : ℕ} [NeZero k] (A B : MaxTimesMat k) :
    linSolCountMaxTimes A B = (linSolMaxTimes A B).ncard ∧
      Set.BijOn (decodeGlobalMaxTimes A B) {g | g < linSolCountMaxTimes A B}
        (linSolMaxTimes A B) := by
  let a : Fin k → Fin k → ℕ := fun r c ↦ (A r c : ℕ)
  let b : Fin k → Fin k → ℕ := fun r c ↦ (B r c : ℕ)
  let maskOf (X : MaxTimesMat k) : ℕ :=
    ∑ r ∈ (Finset.range (k ^ 2)).filter (fun r ↦
      if hr : r < k ^ 2 then
        let qi : Fin k := ⟨r / k, by rw [sq] at hr; exact Nat.div_lt_of_lt_mul hr⟩
        let qj : Fin k := ⟨r % k, Nat.mod_lt r (NeZero.pos k)⟩
        ((X qi qj : ℕ) : ℚ) = principalSolMaxTimes A B qi qj
      else False), 2 ^ r
  have hmaskOf_lt : ∀ X, maskOf X < 2 ^ (k ^ 2) := fun X ↦
    sum_two_pow_lt_of_subset _ (k ^ 2) fun r hr ↦ Finset.mem_range.mp (Finset.mem_filter.mp hr).1
  have hmaskMem_of : ∀ X (i j : Fin k),
      maskMem (maskOf X) i j = true ↔
        ((X i j : ℕ) : ℚ) = principalSolMaxTimes A B i j := fun X i j ↦ by
    dsimp only [maskMem, maskOf]
    rw [testBit_sum_two_pow, decide_eq_true_eq, Finset.mem_filter, Finset.mem_range]
    have hlt := flat_idx_lt_sq i j
    have hdiv : (i.1 * k + j.1) / k = i.1 := add_mul_div_of_lt j.2
    have hmod : (i.1 * k + j.1) % k = j.1 := add_mul_mod_of_lt j.2
    simp only [hlt, ↓reduceDIte, hdiv, hmod, Fin.eta, true_and]
  have hbox_iff : ∀ mask (hmask : mask < 2 ^ (k ^ 2)) (X : MaxTimesMat k),
      (X ∈ linSolMaxTimes A B ∧ maskOf X = mask) ↔
        isValidMaskMaxTimes A B mask = true ∧
          (∀ i j : Fin k, if maskMem mask i j then
            (X i j : ℕ) = uBoxMaxTimes A B i j
          else (X i j : ℕ) ≤ slackHiMaxTimes A B i j) := by
    intro mask hmask X
    have htest_eq : maskOf X = mask ↔
        ∀ i j : Fin k, maskMem mask i j = true ↔
          ((X i j : ℕ) : ℚ) = principalSolMaxTimes A B i j := by
      constructor
      · intro h i j; rw [← h]; exact hmaskMem_of X i j
      · intro h
        have hbits : ∀ r : ℕ, (maskOf X).testBit r = mask.testBit r := fun r ↦ by
          by_cases hr : r < k ^ 2
          · let qi : Fin k := ⟨r / k, by rw [sq] at hr; exact Nat.div_lt_of_lt_mul hr⟩
            let qj : Fin k := ⟨r % k, Nat.mod_lt r (NeZero.pos k)⟩
            have hr_eq : qi.1 * k + qj.1 = r := Nat.div_add_mod' r k
            rw [← hr_eq]
            exact Bool.eq_iff_iff.mpr ((hmaskMem_of X qi qj).trans (h qi qj).symm)
          · have h1 : (maskOf X).testBit r = false :=
              Nat.testBit_lt_two_pow ((hmaskOf_lt X).trans_le
                (Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hr)))
            have h2 : mask.testBit r = false :=
              Nat.testBit_lt_two_pow (hmask.trans_le
                (Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hr)))
            rw [h1, h2]
        exact Nat.eq_of_testBit_eq hbits
    rw [mem_linSolMaxTimes_iff_principal, htest_eq]
    constructor
    · rintro ⟨⟨hle, hcov⟩, hm⟩
      have hval : isValidMaskMaxTimes A B mask = true := by
        dsimp only [isValidMaskMaxTimes, isValidMaskFn]
        rw [Bool.and_eq_true]
        refine ⟨?_, ?_⟩
        · simp only [List.all_eq_true, List.mem_finRange, true_implies]
          intro i j
          by_cases hmem : maskMem mask i j = true
          · rw [ite_eq_left hmem]
            have heq := (hm i j).mp hmem
            exact ((eq_principalSolMaxTimes_iff A B i j (X i j)).mp heq).1
          · rw [ite_eq_right hmem, decide_eq_true_eq]
            have hne : ((X i j : ℕ) : ℚ) ≠ principalSolMaxTimes A B i j := fun heq ↦
              hmem ((hm i j).mpr heq)
            have hlt : ((X i j : ℕ) : ℚ) < principalSolMaxTimes A B i j :=
              lt_of_le_of_ne (hle i j) hne
            have hleS := (lt_principalSolMaxTimes_iff A B i j (X i j)).mp hlt
            exact (X i j).pos.trans_le hleS
        · simp only [List.all_eq_true, List.mem_finRange, List.any_eq_true, Bool.and_eq_true,
            true_implies]
          intro l j
          have hmem : (l, j) ∈ ⋃ p ∈ {q : Fin k × Fin k |
              ((X q.1 q.2 : ℕ) : ℚ) = principalSolMaxTimes A B q.1 q.2},
              activeMaxTimes A B p.1 p.2 := by rw [hcov]; trivial
          rcases Set.mem_iUnion₂.mp hmem with ⟨⟨i, j'⟩, htight, hact⟩
          simp only [Set.mem_ofPred_eq] at htight
          rw [mem_activeMaxTimes_iff] at hact
          rcases hact with ⟨rfl, hp⟩
          exact ⟨i, trivial, (hm i j).mpr htight,
            (mem_activeMaxTimes_iff_mask A B i j l).mp ⟨rfl, hp⟩⟩
      refine ⟨hval, fun i j ↦ ?_⟩
      by_cases hmem : maskMem mask i j = true
      · rw [ite_eq_left hmem]
        exact ((eq_principalSolMaxTimes_iff A B i j (X i j)).mp ((hm i j).mp hmem)).2
      · rw [ite_eq_right hmem]
        have hne : ((X i j : ℕ) : ℚ) ≠ principalSolMaxTimes A B i j := fun heq ↦
          hmem ((hm i j).mpr heq)
        exact (lt_principalSolMaxTimes_iff A B i j (X i j)).mp (lt_of_le_of_ne (hle i j) hne)
    · rintro ⟨hval, hbox⟩
      dsimp only [isValidMaskMaxTimes, isValidMaskFn] at hval
      rw [Bool.and_eq_true] at hval
      rcases hval with ⟨hval1, hval2⟩
      simp only [List.all_eq_true, List.mem_finRange, true_implies] at hval1 hval2
      have htight_iff : ∀ i j : Fin k,
          maskMem mask i j = true ↔ ((X i j : ℕ) : ℚ) = principalSolMaxTimes A B i j := by
        intro i j
        have hbi := hbox i j
        have hv1 := hval1 i j
        by_cases hmem : maskMem mask i j = true
        · rw [ite_eq_left hmem] at hbi hv1
          exact ⟨fun _ ↦ (eq_principalSolMaxTimes_iff A B i j (X i j)).mpr ⟨hv1, hbi⟩,
            fun _ ↦ hmem⟩
        · rw [ite_eq_right hmem] at hbi
          refine ⟨fun h ↦ absurd h hmem, fun heq ↦ ?_⟩
          have hlt := (lt_principalSolMaxTimes_iff A B i j (X i j)).mpr hbi
          exact absurd heq hlt.ne
      refine ⟨⟨fun i j ↦ ?_, Set.eq_univ_of_forall fun ⟨l, j⟩ ↦ ?_⟩, htight_iff⟩
      · have hbi := hbox i j
        by_cases hmem : maskMem mask i j = true
        · rw [ite_eq_left hmem] at hbi
          exact (le_principalSolMaxTimes_iff A B i j (X i j)).mpr hbi.le
        · rw [ite_eq_right hmem] at hbi
          exact ((lt_principalSolMaxTimes_iff A B i j (X i j)).mpr hbi).le
      · have hv2 := hval2 l j
        simp only [List.any_eq_true, List.mem_finRange, Bool.and_eq_true, true_and] at hv2
        rcases hv2 with ⟨i, hmem, hact⟩
        exact Set.mem_iUnion₂.mpr ⟨(i, j), (htight_iff i j).mp hmem,
          (mem_activeMaxTimes_iff_mask A B i j l).mpr hact⟩
  have hmask_valid_rad : ∀ mask, isValidMaskMaxTimes A B mask = true →
      ∀ r < k ^ 2, 1 ≤ boxRadixFn a b mask r := fun mask hval r hr ↦ by
    dsimp only [isValidMaskMaxTimes, isValidMaskFn] at hval
    rw [Bool.and_eq_true] at hval
    have h1 := hval.1
    simp only [List.all_eq_true, List.mem_finRange, true_implies] at h1
    dsimp only [boxRadixFn]
    rw [dite_eq_left hr]
    let qi : Fin k := ⟨r / k, by rw [sq] at hr; exact Nat.div_lt_of_lt_mul hr⟩
    let qj : Fin k := ⟨r % k, Nat.mod_lt r (NeZero.pos k)⟩
    have hv := h1 qi qj
    by_cases hmem : maskMem mask qi qj = true
    · dsimp only [qi, qj] at hmem
      rw [ite_eq_left hmem]
    · dsimp only [qi, qj] at hmem hv
      rw [ite_eq_right hmem] at hv ⊢
      exact of_decide_eq_true hv
  have hmask_bij : ∀ mask (hmask : mask < 2 ^ (k ^ 2)),
      Set.BijOn (decodeMaskMat A B mask) {idx | idx < maskCountMaxTimes A B mask}
        {X ∈ linSolMaxTimes A B | maskOf X = mask} := by
    intro mask hmask
    by_cases hval : isValidMaskMaxTimes A B mask = true
    · have hcnt_eq : maskCountMaxTimes A B mask =
          ∏ r ∈ Finset.range (k ^ 2), boxRadixFn a b mask r := by
        dsimp only [maskCountMaxTimes, maskCountFn, isValidMaskMaxTimes] at hval ⊢
        rw [ite_eq_left hval, list_range_prod_eq_finset]
      have hrad := hmask_valid_rad mask hval
      have hval1 : ∀ i j : Fin k,
          if maskMem mask i j then canTightMaxTimes A B i j = true
          else 1 ≤ slackHiMaxTimes A B i j := by
        dsimp only [isValidMaskMaxTimes, isValidMaskFn] at hval
        rw [Bool.and_eq_true] at hval
        have h1 := hval.1
        simp only [List.all_eq_true, List.mem_finRange, true_implies] at h1
        intro i j
        have hv := h1 i j
        by_cases hmem : maskMem mask i j = true
        · rw [ite_eq_left hmem] at hv ⊢; exact hv
        · rw [ite_eq_right hmem] at hv ⊢; exact of_decide_eq_true hv
      refine ⟨fun idx hidx ↦ ?_, fun i₁ hi₁ i₂ hi₂ hEq ↦ ?_, fun X ⟨hX, hXm⟩ ↦ ?_⟩
      · rw [Set.mem_ofPred_eq, hcnt_eq] at hidx
        refine (hbox_iff mask hmask _).mpr ⟨hval, fun i j ↦ ?_⟩
        have hv := hval1 i j
        by_cases hmem : maskMem mask i j = true
        · rw [ite_eq_left hmem] at hv ⊢
          rw [coe_decodeMaskMat]
          dsimp only [decodeMaskEntryFn, uBoxMaxTimes, a, b]
          rw [ite_eq_left hmem]
          have hpos : 1 ≤ uBoxFn a b i j := uBoxMaxTimes_pos_of_canTight A B hv
          dsimp only [a, b] at hpos
          omega
        · rw [ite_eq_right hmem] at hv ⊢
          rw [coe_decodeMaskMat]
          dsimp only [decodeMaskEntryFn, slackHiMaxTimes] at hv ⊢
          rw [ite_eq_right hmem]
          have hmod_lt : (idx / ((List.range (i.1 * k + j.1)).map
              (boxRadixFn (fun r c ↦ (A r c : ℕ)) (fun r c ↦ (B r c : ℕ)) mask)).prod) %
              slackHiFn (fun r c ↦ (A r c : ℕ)) (fun r c ↦ (B r c : ℕ)) i j <
              slackHiFn (fun r c ↦ (A r c : ℕ)) (fun r c ↦ (B r c : ℕ)) i j :=
            Nat.mod_lt _ hv
          omega
      · rw [Set.mem_ofPred_eq, hcnt_eq] at hi₁ hi₂
        let c (i r : ℕ) : ℕ :=
          (i / ∏ q ∈ Finset.range r, boxRadixFn a b mask q) % boxRadixFn a b mask r
        have hc_eq : ∀ (i r : ℕ) (hr : r < k ^ 2), c i r =
            (decodeMaskMat A B mask i ⟨r / k, by rw [sq] at hr; exact Nat.div_lt_of_lt_mul hr⟩
              ⟨r % k, Nat.mod_lt r (NeZero.pos k)⟩ : ℕ) -
              (if maskMem mask ⟨r / k, by rw [sq] at hr; exact Nat.div_lt_of_lt_mul hr⟩
                  ⟨r % k, Nat.mod_lt r (NeZero.pos k)⟩ then
                (decodeMaskMat A B mask i ⟨r / k, by rw [sq] at hr; exact Nat.div_lt_of_lt_mul hr⟩
                  ⟨r % k, Nat.mod_lt r (NeZero.pos k)⟩ : ℕ)
              else 1) := fun i r hr ↦ by
          let qi : Fin k := ⟨r / k, by rw [sq] at hr; exact Nat.div_lt_of_lt_mul hr⟩
          let qj : Fin k := ⟨r % k, Nat.mod_lt r (NeZero.pos k)⟩
          have hr_eq : qi.1 * k + qj.1 = r := Nat.div_add_mod' r k
          have hrad_r : boxRadixFn a b mask r =
              if maskMem mask qi qj then 1 else slackHiFn a b qi qj := by
            dsimp only [boxRadixFn]; rw [dite_eq_left hr]
          rw [coe_decodeMaskMat]
          dsimp only [c, decodeMaskEntryFn]
          rw [hrad_r]
          by_cases hmem : maskMem mask qi qj = true
          · dsimp only [qi, qj] at hmem
            rw [ite_eq_left hmem, ite_eq_left hmem, ite_eq_left hmem, tsub_self, Nat.mod_one]
          · dsimp only [qi, qj, a, b] at hmem hr_eq ⊢
            rw [ite_eq_right hmem, ite_eq_right hmem, ite_eq_right hmem, hr_eq,
              list_range_prod_eq_finset]
            omega
        have hmr1 := mr_encode_inj (boxRadixFn a b mask) (k ^ 2) hrad i₁ hi₁
        have hmr2 := mr_encode_inj (boxRadixFn a b mask) (k ^ 2) hrad i₂ hi₂
        rw [← hmr1, ← hmr2]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr2 := Finset.mem_range.mp hr
        have h1 := hc_eq i₁ r hr2
        have h2 := hc_eq i₂ r hr2
        have hmat : (decodeMaskMat A B mask i₁
            ⟨r / k, by rw [sq] at hr2; exact Nat.div_lt_of_lt_mul hr2⟩
            ⟨r % k, Nat.mod_lt r (NeZero.pos k)⟩ : ℕ) =
            (decodeMaskMat A B mask i₂
            ⟨r / k, by rw [sq] at hr2; exact Nat.div_lt_of_lt_mul hr2⟩
            ⟨r % k, Nat.mod_lt r (NeZero.pos k)⟩ : ℕ) := by
          rw [hEq]
        change c i₁ r * _ = c i₂ r * _
        rw [h1, h2, hmat]
      · obtain ⟨_, hbox⟩ := (hbox_iff mask hmask X).mp ⟨hX, hXm⟩
        let c : ℕ → ℕ := fun r ↦
          if hr : r < k ^ 2 then
            let qi : Fin k := ⟨r / k, by rw [sq] at hr; exact Nat.div_lt_of_lt_mul hr⟩
            let qj : Fin k := ⟨r % k, Nat.mod_lt r (NeZero.pos k)⟩
            if maskMem mask qi qj then 0 else (X qi qj : ℕ) - 1
          else 0
        have hc_lt : ∀ r < k ^ 2, c r < boxRadixFn a b mask r := fun r hr ↦ by
          dsimp only [c, boxRadixFn]
          rw [dite_eq_left hr, dite_eq_left hr]
          let qi : Fin k := ⟨r / k, by rw [sq] at hr; exact Nat.div_lt_of_lt_mul hr⟩
          let qj : Fin k := ⟨r % k, Nat.mod_lt r (NeZero.pos k)⟩
          have hbi := hbox qi qj
          have hv := hval1 qi qj
          by_cases hmem : maskMem mask qi qj = true
          · dsimp only [qi, qj] at hmem
            rw [ite_eq_left hmem, ite_eq_left hmem]
            exact Nat.zero_lt_one
          · have hpos := (X qi qj).pos
            dsimp only [slackHiMaxTimes, a, b, qi, qj] at hmem hbi hv hpos ⊢
            rw [ite_eq_right hmem] at hbi hv
            rw [ite_eq_right hmem, ite_eq_right hmem]
            omega
        let idx := ∑ r ∈ Finset.range (k ^ 2), c r * ∏ q ∈ Finset.range r, boxRadixFn a b mask q
        refine ⟨idx, ?_, ?_⟩
        · rw [Set.mem_ofPred_eq, hcnt_eq]
          exact mr_encode_lt (boxRadixFn a b mask) c (k ^ 2) hc_lt
        · ext i j; apply PNat.eq
          rw [coe_decodeMaskMat]
          dsimp only [decodeMaskEntryFn]
          have hbi := hbox i j
          have hv := hval1 i j
          by_cases hmem : maskMem mask i j = true
          · rw [ite_eq_left hmem] at hbi hv ⊢
            have hpos := uBoxMaxTimes_pos_of_canTight A B hv
            dsimp only [uBoxMaxTimes] at hbi hpos
            omega
          · rw [ite_eq_right hmem] at hbi hv ⊢
            have hr := flat_idx_lt_sq i j
            have hdig := mr_digit_encode (boxRadixFn a b mask) c (k ^ 2) hc_lt hr
            have hdiv : (i.1 * k + j.1) / k = i.1 := add_mul_div_of_lt j.2
            have hmod : (i.1 * k + j.1) % k = j.1 := add_mul_mod_of_lt j.2
            have hrad_eq : boxRadixFn a b mask (i.1 * k + j.1) = slackHiFn a b i j := by
              dsimp only [boxRadixFn]
              simp only [hr, ↓reduceDIte, hdiv, hmod, Fin.eta, hmem, Bool.false_eq_true, ↓reduceIte]
            have hc_eq : c (i.1 * k + j.1) = (X i j : ℕ) - 1 := by
              dsimp only [c]
              simp only [hr, ↓reduceDIte, hdiv, hmod, Fin.eta, hmem, Bool.false_eq_true, ↓reduceIte]
            change max 1 (1 + (idx / ((List.range (i.1 * k + j.1)).map
              (boxRadixFn a b mask)).prod) % slackHiFn a b i j) = (X i j : ℕ)
            rw [list_range_prod_eq_finset, ← hrad_eq, hdig, hc_eq]
            have hpos := (X i j).pos
            omega
    · have hcnt0 : maskCountMaxTimes A B mask = 0 := by
        dsimp only [maskCountMaxTimes, maskCountFn, isValidMaskMaxTimes] at hval ⊢
        rw [ite_eq_right hval]
      have hempty : {X ∈ linSolMaxTimes A B | maskOf X = mask} = ∅ := by
        ext X; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        exact hval ((hbox_iff mask hmask X).mp h).1
      rw [hcnt0, hempty]
      simp [Set.BijOn, Set.MapsTo, Set.InjOn, Set.SurjOn]
  have hpart : linSolMaxTimes A B =
      ⋃ mask ∈ Finset.range (2 ^ (k ^ 2)), {X ∈ linSolMaxTimes A B | maskOf X = mask} := by
    ext X
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_range, exists_prop]
    exact ⟨fun h ↦ ⟨maskOf X, hmaskOf_lt X, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
  have hfin_slice : ∀ mask ∈ Finset.range (2 ^ (k ^ 2)),
      {X ∈ linSolMaxTimes A B | maskOf X = mask}.Finite := fun mask _ ↦
    (finite_linSolMaxTimes A B).subset fun _ h ↦ h.1
  have hcard_slice : ∀ mask, mask < 2 ^ (k ^ 2) →
      {X ∈ linSolMaxTimes A B | maskOf X = mask}.ncard = maskCountMaxTimes A B mask :=
    fun mask hm ↦ by
      have hbij := hmask_bij mask hm
      have heq := Set.ncard_congr (fun idx _ ↦ decodeMaskMat A B mask idx)
        (fun x hx ↦ hbij.mapsTo hx)
        (fun x₁ x₂ hx₁ hx₂ h ↦ hbij.injOn hx₁ hx₂ h)
        (fun y hy ↦ by obtain ⟨x, hx, rfl⟩ := hbij.surjOn hy; exact ⟨x, hx, rfl⟩)
      simpa [Set.ncard_eq_toFinset_card, Set.finite_lt_nat] using heq.symm
  have hcnt_eq : linSolCountMaxTimes A B = (linSolMaxTimes A B).ncard := by
    dsimp only [linSolCountMaxTimes, linSolCountFn]
    rw [list_range_sum_eq_finset, hpart]
    have hdisj : ∀ m₁ ∈ Finset.range (2 ^ (k ^ 2)), ∀ m₂ ∈ Finset.range (2 ^ (k ^ 2)),
        m₁ ≠ m₂ → Disjoint {X ∈ linSolMaxTimes A B | maskOf X = m₁}
          {X ∈ linSolMaxTimes A B | maskOf X = m₂} := fun m₁ _ m₂ _ hne ↦
      Set.disjoint_left.mpr fun X ⟨_, h1⟩ ⟨_, h2⟩ ↦ hne (h1.symm.trans h2)
    have hunion_ncard :
        (⋃ m ∈ Finset.range (2 ^ (k ^ 2)),
          {X ∈ linSolMaxTimes A B | maskOf X = m}).ncard =
        ∑ m ∈ Finset.range (2 ^ (k ^ 2)),
          {X ∈ linSolMaxTimes A B | maskOf X = m}.ncard := by
      classical
      let F : {m // m ∈ Finset.range (2 ^ (k ^ 2))} → Finset (MaxTimesMat k) := fun m ↦
        (hfin_slice m.1 m.2).toFinset
      have hEq : (⋃ m ∈ Finset.range (2 ^ (k ^ 2)),
            {X ∈ linSolMaxTimes A B | maskOf X = m}) =
          (((Finset.range (2 ^ (k ^ 2))).attach.biUnion F : Finset (MaxTimesMat k)) :
            Set (MaxTimesMat k)) := by
        ext X; simp [F]
      rw [hEq, Set.ncard_coe_finset, Finset.card_biUnion]
      · simp_rw [F, ← Set.ncard_eq_toFinset_card]
        exact Finset.sum_attach (Finset.range (2 ^ (k ^ 2)))
          fun m ↦ {X ∈ linSolMaxTimes A B | maskOf X = m}.ncard
      · intro x _ y _ hne
        exact Set.Finite.disjoint_toFinset.mpr
          (hdisj x.1 x.2 y.1 y.2 fun h ↦ hne (Subtype.ext h))
    rw [hunion_ncard]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    exact (hcard_slice m (Finset.mem_range.mp hm)).symm
  refine ⟨hcnt_eq, ?_⟩
  have hpref_succ : ∀ m,
      maskPrefixSumFn a b (m + 1) = maskPrefixSumFn a b m + maskCountFn a b m := fun m ↦ by
    dsimp only [maskPrefixSumFn]
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  have hdecode_eq : ∀ m, m < 2 ^ (k ^ 2) → ∀ idx < maskCountMaxTimes A B m,
      decodeGlobalMaxTimes A B (maskPrefixSumFn a b m + idx) = decodeMaskMat A B m idx := by
    intro m hm idx hidx
    dsimp only [maskCountMaxTimes] at hidx
    let g := maskPrefixSumFn a b m + idx
    have hfold : ∀ K ≤ 2 ^ (k ^ 2), ∀ (i j : Fin k),
        (List.range K).foldl (fun acc mask ↦
          let p0 := maskPrefixSumFn a b mask
          let cnt := maskCountFn a b mask
          if p0 ≤ g ∧ g < p0 + cnt then decodeMaskEntryFn a b mask (g - p0) i j else acc) 1 =
        if m < K then decodeMaskEntryFn a b m idx i j else 1 := by
      intro K hK i j
      induction K with
      | zero => simp
      | succ K ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
        by_cases hKm : K = m
        · subst hKm
          have hcond :
              maskPrefixSumFn a b K ≤ g ∧ g < maskPrefixSumFn a b K + maskCountFn a b K := by
            dsimp only [g, a, b] at hidx ⊢
            exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hidx _⟩
          rw [ite_eq_left hcond, ite_eq_left (Nat.lt_succ_self K)]
          simp [g]
        · have hmono : ∀ u v, u ≤ v → maskPrefixSumFn a b u ≤ maskPrefixSumFn a b v := by
            intro u v huv; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
            induction d with
            | zero => exact le_rfl
            | succ d ihd =>
              rw [Nat.add_succ, hpref_succ]
              exact (ihd (by omega)).trans (Nat.le_add_right _ _)
          have hnot :
              ¬ (maskPrefixSumFn a b K ≤ g ∧ g < maskPrefixSumFn a b K + maskCountFn a b K) := by
            intro ⟨h1, h2⟩
            rcases Nat.lt_or_gt_of_ne hKm with hlt | hgt
            · have hle := hmono (K + 1) m hlt
              rw [hpref_succ] at hle
              dsimp only [g, a, b] at h2 hle
              omega
            · have hle := hmono (m + 1) K hgt
              rw [hpref_succ] at hle
              dsimp only [g, a, b] at h1 hidx hle
              omega
          rw [ite_eq_right hnot]
          by_cases hmK : m < K
          · rw [ite_eq_left hmK, ite_eq_left (Nat.lt_succ_of_lt hmK)]
          · rw [ite_eq_right hmK, ite_eq_right (by omega : ¬ m < K + 1)]
    ext i j; apply PNat.eq
    rw [coe_decodeGlobalMaxTimes, coe_decodeMaskMat]
    change max 1 (decodeGlobalEntryFn a b g i j) = max 1 (decodeMaskEntryFn a b m idx i j)
    dsimp only [decodeGlobalEntryFn]
    rw [hfold (2 ^ (k ^ 2)) le_rfl i j, ite_eq_left hm]
  have huniq : ∀ g < linSolCountMaxTimes A B,
      ∃ m < 2 ^ (k ^ 2), ∃ idx < maskCountMaxTimes A B m, g = maskPrefixSumFn a b m + idx := by
    intro g hg
    dsimp only [linSolCountMaxTimes, linSolCountFn] at hg
    have haux : ∀ n, g < ((List.range n).map (maskCountFn a b)).sum →
        ∃ m < n, ∃ idx < maskCountMaxTimes A B m, g = maskPrefixSumFn a b m + idx := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro hg'
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton] at hg'
        by_cases hg0 : g < ((List.range n).map (maskCountFn a b)).sum
        · obtain ⟨m, hm, idx, hidx, rfl⟩ := ih hg0
          exact ⟨m, Nat.lt_succ_of_lt hm, idx, hidx, rfl⟩
        · refine ⟨n, Nat.lt_succ_self n, g - maskPrefixSumFn a b n, ?_, ?_⟩
          · dsimp only [maskPrefixSumFn, maskCountMaxTimes, a, b] at hg' hg0 ⊢; omega
          · dsimp only [maskPrefixSumFn] at hg0 ⊢; omega
    exact haux (2 ^ (k ^ 2)) hg
  refine ⟨fun g hg ↦ ?_, fun g₁ hg₁ g₂ hg₂ hEq ↦ ?_, fun X hX ↦ ?_⟩
  · obtain ⟨m, hm, idx, hidx, rfl⟩ := huniq g hg
    rw [hdecode_eq m hm idx hidx]
    exact ((hmask_bij m hm).mapsTo hidx).1
  · obtain ⟨m₁, hm₁, i₁, hi₁, rfl⟩ := huniq g₁ hg₁
    obtain ⟨m₂, hm₂, i₂, hi₂, rfl⟩ := huniq g₂ hg₂
    rw [hdecode_eq m₁ hm₁ i₁ hi₁, hdecode_eq m₂ hm₂ i₂ hi₂] at hEq
    have hm1 := (hmask_bij m₁ hm₁).mapsTo hi₁
    have hm2 := (hmask_bij m₂ hm₂).mapsTo hi₂
    have hm_eq : m₁ = m₂ := by rw [← hm1.2, ← hm2.2, hEq]
    subst hm_eq
    have hi_eq := (hmask_bij m₁ hm₁).injOn hi₁ hi₂ hEq
    subst hi_eq; rfl
  · have hm := hmaskOf_lt X
    obtain ⟨idx, hidx, hX_eq⟩ := (hmask_bij (maskOf X) hm).surjOn ⟨hX, rfl⟩
    have hlt_tot : maskPrefixSumFn a b (maskOf X) + idx < linSolCountMaxTimes A B := by
      have hsplit : Finset.range (2 ^ (k ^ 2)) = Finset.range (maskOf X) ∪
          insert (maskOf X) (Finset.Ico (maskOf X + 1) (2 ^ (k ^ 2))) := by
        ext r; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range (maskOf X))
          (insert (maskOf X) (Finset.Ico (maskOf X + 1) (2 ^ (k ^ 2)))) := by
        rw [Finset.disjoint_left]; intro r hr1 hr2
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico] at hr1 hr2; omega
      rw [Set.mem_ofPred_eq] at hidx
      dsimp only [linSolCountMaxTimes, linSolCountFn, maskPrefixSumFn, maskCountMaxTimes, a, b]
        at hidx ⊢
      rw [list_range_sum_eq_finset, list_range_sum_eq_finset, hsplit, Finset.sum_union hdisj,
        Finset.sum_insert (by simp)]
      omega
    exact ⟨maskPrefixSumFn a b (maskOf X) + idx, hlt_tot,
      by rw [hdecode_eq (maskOf X) hm idx hidx, hX_eq]⟩

/-- `linSolCountMaxTimes A B` equals the set cardinality `(linSolMaxTimes A B).ncard`. -/
theorem linSolCountMaxTimes_eq_ncard {k : ℕ} [NeZero k] (A B : MaxTimesMat k) :
    linSolCountMaxTimes A B = (linSolMaxTimes A B).ncard :=
  (linSolCountMaxTimes_eq_ncard_and_bij A B).1

/-- `decodeGlobalMaxTimes A B` is a bijection from `{g | g < linSolCountMaxTimes A B}` onto
`linSolMaxTimes A B`. -/
theorem decodeGlobalMaxTimes_bijOn {k : ℕ} [NeZero k] (A B : MaxTimesMat k) :
    Set.BijOn (decodeGlobalMaxTimes A B) {g | g < linSolCountMaxTimes A B}
      (linSolMaxTimes A B) :=
  (linSolCountMaxTimes_eq_ncard_and_bij A B).2

end Papers.arxiv_2503_09983

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md. Tanzeem Rahat, Md. Manzurul Hasan,
   "Space-Efficient and Output-Sensitive Algorithms for the Longest Common Bitonic Subsequence",
   arXiv:2511.08958v1, https://arxiv.org/abs/2511.08958v1. Original paper copyright (c) 2025
   Md. Tanzeem Rahat and Md. Manzurul Hasan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08958.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Section 2.1–2.5: Literal Baseline Algorithms 1 & 2 and Counterexamples

This module defines the shared lookup-table state `LCISState` for Algorithm 1 (`algo:lcis`,
`main.tex:437-470`) and transcribes the literal pseudocode of Algorithm 1 (`lcisLengthsLiteral`)
and Algorithm 2 (`lcbsLiteralLength`, `main.tex:501-545`), proving under standard Lean axioms:

* `lcisLengthsLiteral_missing_match`: literal Algorithm 1 omits matching pairs `(i, j)` whenever
  `best + 1 ≤ dp[j]` (`main.tex:455`), refuting the literal Lemma (`main.tex:566-568`).
* `lcbsLiteral_incorrect_const` and `lcbsLiteral_incorrect_nontrivial`: literal Algorithm 2 returns
  suboptimal lengths on inputs with repeated symbols (`A = [2, 2], B = [2]` and
  `A = [1, 3, 3, 2], B = [1, 3, 2]`), refuting the literal Theorem (`main.tex:574-576`).
* `lcisLengthsLiteral_inc_length_le` and `strictlyIncreasing_match_card`: literal Algorithm 1
  stores at most `∑_{j=0}^{m-1} (j + 1) ≤ m²` entries in `inc` regardless of `n`, and the strictly
  increasing witness `A = B = List.range n` in the proof of Proposition `prop:lcbstight`
  (`main.tex:614`) has only `n` matching pairs (not `n²`).

The repaired algorithms and full correctness/complexity proofs live in
`Papers.arxiv_2511_08958.QuadraticDP`.
-/

public section

namespace Papers.arxiv_2511_08958

open scoped List

/-! ### Lookup Table State for Algorithm 1 (`algo:lcis`) -/

/-- State maintained across rows and columns of Algorithm 1 (`main.tex:447-469`). -/
structure LCISState {α : Type*} (A B : List α) where
  /-- Column-wise best LCIS length `dp[0..m-1]`. -/
  dp : Fin B.length → ℕ
  /-- Row index `dp_i[0..m-1]` achieving `dp[j]` (`none` encodes `-1`). -/
  dpI : Fin B.length → Option (Fin A.length)
  /-- Lookup table `inc` mapping match pairs `(i, j)` to LCIS length. -/
  inc : List ((Fin A.length × Fin B.length) × ℕ)
  /-- Predecessor map `parent` mapping `(i, j)` to its preceding match `(i', j')`. -/
  parent : List ((Fin A.length × Fin B.length) × (Fin A.length × Fin B.length))

/-- Initial state of Algorithm 1 (`main.tex:447-450`). -/
@[expose] def LCISState.init {α : Type*} (A B : List α) : LCISState A B where
  dp := fun _ ↦ 0
  dpI := fun _ ↦ none
  inc := []
  parent := []

@[simp]
theorem LCISState.init_dp {α : Type*} (A B : List α) (j : Fin B.length) :
    (LCISState.init A B).dp j = 0 := rfl

@[simp]
theorem LCISState.init_dpI {α : Type*} (A B : List α) (j : Fin B.length) :
    (LCISState.init A B).dpI j = none := rfl

@[simp]
theorem LCISState.init_inc {α : Type*} (A B : List α) :
    (LCISState.init A B).inc = [] := rfl

@[simp]
theorem LCISState.init_parent {α : Type*} (A B : List α) :
    (LCISState.init A B).parent = [] := rfl

/-- Auxiliary working memory (in words) held by an `LCISState`: two `m`-element arrays (`dp`,
`dp_i`) plus the stored key-value entries in `inc` and `parent`. -/
@[expose] def LCISState.space {α : Type*} {A B : List α} (st : LCISState A B) : ℕ :=
  2 * B.length + st.inc.length + st.parent.length

theorem LCISState.space_mono {α : Type*} {A B : List α} {s t : LCISState A B}
    (h1 : s.inc.length ≤ t.inc.length) (h2 : s.parent.length ≤ t.parent.length) :
    s.space ≤ t.space := by
  unfold LCISState.space; omega

theorem LCISState.init_space {α : Type*} (A B : List α) :
    (LCISState.init A B).space = 2 * B.length := by
  simp [LCISState.space]

theorem LCISState.space_ge_inc {α : Type*} {A B : List α} (st : LCISState A B) :
    2 * B.length + st.inc.length ≤ st.space := by
  unfold LCISState.space; omega

theorem LCISState.space_le_of_parent_le {α : Type*} {A B : List α} {st : LCISState A B}
    (h : st.parent.length ≤ st.inc.length) :
    st.space ≤ 2 * B.length + 2 * st.inc.length := by
  unfold LCISState.space; omega

/-- Map a reversed-sequence lookup table back to original coordinates (`main.tex:517-520`). -/
@[expose] def mapRevTable {α : Type*} {A B : List α}
    (tbl : List ((Fin A.reverse.length × Fin B.reverse.length) × ℕ)) :
    List ((Fin A.length × Fin B.length) × ℕ) :=
  tbl.map fun ⟨⟨ir, jr⟩, val⟩ ↦
    ((ir.rev.cast List.length_reverse, jr.rev.cast List.length_reverse), val)

theorem mapRevTable_cons {α : Type*} {A B : List α}
    (ir : Fin A.reverse.length) (jr : Fin B.reverse.length) (val : ℕ)
    (tl : List ((Fin A.reverse.length × Fin B.reverse.length) × ℕ)) :
    mapRevTable (((ir, jr), val) :: tl) =
      ((ir.rev.cast List.length_reverse, jr.rev.cast List.length_reverse), val) ::
        mapRevTable tl := rfl

/-! ### Literal Algorithms 1 & 2 (`main.tex:437-545`) and Disproofs -/

section LiteralAlgo

variable {α : Type*} [LinearOrder α]

/-- Inner loop step of literal Algorithm 1 (`main.tex:454-466`), where inserting into `inc` and
`parent` is guarded by `best + 1 > dp[j]` (`main.tex:455`). -/
private def lcisLiteralColLoop (A B : List α) (i : Fin A.length) :
    (k : ℕ) → k ≤ B.length → ℕ → Option (Fin B.length) → LCISState A B → LCISState A B
  | 0, _, _, _, st => st
  | k + 1, hk, best, bestJ, st =>
    let j : Fin B.length := ⟨B.length - (k + 1), by omega⟩
    let st1 : LCISState A B :=
      if A[i] = B[j] then
        if best + 1 > st.dp j then
          let parent' :=
            match bestJ with
            | some bj =>
              match st.dpI bj with
              | some pi => ((i, j), (pi, bj)) :: st.parent
              | none => st.parent
            | none => st.parent
          { dp := Function.update st.dp j (best + 1)
            dpI := Function.update st.dpI j (some i)
            inc := ((i, j), best + 1) :: st.inc
            parent := parent' }
        else st
      else st
    let best' : ℕ := if B[j] < A[i] then if st1.dp j > best then st1.dp j else best else best
    let bestJ' : Option (Fin B.length) :=
      if B[j] < A[i] then if st1.dp j > best then some j else bestJ else bestJ
    lcisLiteralColLoop A B i k (by omega) best' bestJ' st1

/-- Outer loop of literal Algorithm 1 (`main.tex:452-468`). -/
private def lcisLiteralRowLoop (A B : List α) :
    (r : ℕ) → r ≤ A.length → LCISState A B → LCISState A B
  | 0, _, st => st
  | r + 1, hr, st =>
    let i : Fin A.length := ⟨A.length - (r + 1), by omega⟩
    let st' := lcisLiteralColLoop A B i B.length le_rfl 0 none st
    lcisLiteralRowLoop A B r (by omega) st'

/-- Literal Algorithm 1 (`LCISLengths`, `main.tex:437-470`). -/
def lcisLengthsLiteral (A B : List α) : LCISState A B :=
  lcisLiteralRowLoop A B A.length le_rfl (LCISState.init A B)

/-- Literal Algorithm 2 peak-selection length (`main.tex:510-539`), scanning `inc` and looking up
each key in `dec`. -/
def lcbsLiteralLength (A B : List α) : ℕ :=
  let fwd := lcisLengthsLiteral A B
  let rev := lcisLengthsLiteral A.reverse B.reverse
  let dec := mapRevTable rev.inc
  fwd.inc.foldl (fun best ⟨k, incVal⟩ ↦
    match dec.lookup k with
    | some decVal => max best (incVal + decVal - 1)
    | none => best) 0

/-- **Disproof of Lemma (`main.tex:566-568`) for literal Algorithm 1**: on `A = [2, 2]` and
`B = [2]`, `(1, 0)` is a match (`A[1] = B[0] = 2`), yet literal Algorithm 1 omits `(1, 0)` from
`inc` because `best + 1 = 1` does not strictly exceed `dp[0] = 1`. -/
theorem lcisLengthsLiteral_missing_match :
    let A : List ℕ := [2, 2]
    let B : List ℕ := [2]
    let i1 : Fin A.length := ⟨1, by decide⟩
    let j0 : Fin B.length := ⟨0, by decide⟩
    A[i1] = B[j0] ∧ (lcisLengthsLiteral A B).inc.lookup (i1, j0) = none := by
  decide

/-- **Disproof of Theorem (`main.tex:574-576`) for literal Algorithm 2** (minimal instance):
on `A = [2, 2]` and `B = [2]`, `lcbsLiteralLength` outputs `0`, whereas `lcbsLength [2, 2] [2] = 1`
(witnessed by `[2]`). -/
theorem lcbsLiteral_incorrect_const :
    lcbsLiteralLength ([2, 2] : List ℕ) [2] = 0 ∧
      lcbsLength ([2, 2] : List ℕ) [2] = 1 := by
  refine ⟨by decide, le_antisymm (lcbsLength_le_right _ _) ?_⟩
  have hsub : IsCommonBitonicSubseq ([2, 2] : List ℕ) [2] [2] :=
    isCommonBitonicSubseq_of_sublist (isBitonic_singleton 2) (by decide) (by decide)
  exact hsub.length_le_lcbsLength

/-- **Non-degenerate disproof of Theorem (`main.tex:574-576`) for literal Algorithm 2**:
on `A = [1, 3, 3, 2]` and `B = [1, 3, 2]`, the unique peak value `3` is repeated in `A`, causing
`inc` to contain `(1, 1)` and `dec` to contain `(2, 1)` with disjoint keys at column `1`. Literal
Algorithm 2 returns `2`, whereas the true LCBS `[1, 3, 2]` has length `3`. -/
theorem lcbsLiteral_incorrect_nontrivial :
    lcbsLiteralLength ([1, 3, 3, 2] : List ℕ) [1, 3, 2] = 2 ∧
      lcbsLength ([1, 3, 3, 2] : List ℕ) [1, 3, 2] = 3 := by
  refine ⟨by decide, le_antisymm (lcbsLength_le_right _ _) ?_⟩
  have hsub : IsCommonBitonicSubseq ([1, 3, 3, 2] : List ℕ) [1, 3, 2] [1, 3, 2] :=
    isCommonBitonicSubseq_of_sublist
      (isBitonic_iff.mpr (Or.inr ⟨[1], [2], 3, rfl, by decide, by decide⟩))
      (by decide) (by decide)
  exact hsub.length_le_lcbsLength

/-- **Refutation of the `Ω(n²)` match claim in the proof of Proposition `prop:lcbstight`
(`main.tex:614`)**: for `A = B = List.range n` (strictly increasing sequences), `A[i] = B[j]`
holds only on the diagonal `i = j`, so there are exactly `n` matches (strictly fewer than `n * n`
for all `n ≥ 2`). -/
theorem strictlyIncreasing_match_card (n : ℕ) :
    Fintype.card (MatchPos (List.range n) (List.range n)) = n := by
  let e : MatchPos (List.range n) (List.range n) ≃ Fin n :=
    { toFun := fun v ↦ v.i.cast List.length_range
      invFun := fun k ↦
        ⟨k.cast List.length_range.symm, k.cast List.length_range.symm, rfl⟩
      left_inv := fun v ↦ by
        have hEq : v.i.val = v.j.val := by
          simpa [Fin.getElem_fin, List.getElem_range] using v.eq
        ext
        · simp
        · simpa using hEq
      right_inv := fun k ↦ by ext; simp }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- Invariant for `lcisLiteralColLoop`: every insertion into `inc` increases `∑ j, dp j` by at
least `1`, and `dp j ≤ j.val + 1` throughout. -/
private theorem lcisLiteralColLoop_inc_bound (A B : List α) (i : Fin A.length) :
    ∀ (k : ℕ) (hk : k ≤ B.length) (best : ℕ) (bestJ : Option (Fin B.length))
      (st : LCISState A B),
      best ≤ B.length - k →
      (∀ j : Fin B.length, st.dp j ≤ j.val + 1) →
      st.inc.length ≤ ∑ j : Fin B.length, st.dp j →
      let st' := lcisLiteralColLoop A B i k hk best bestJ st
      (∀ j : Fin B.length, st'.dp j ≤ j.val + 1) ∧
        st'.inc.length ≤ ∑ j : Fin B.length, st'.dp j := by
  intro k
  induction k with
  | zero =>
    intro hk best bestJ st _ hdp hlen
    exact ⟨hdp, hlen⟩
  | succ k ih =>
    intro hk best bestJ st hbest hdp hlen
    simp only [lcisLiteralColLoop]
    set j : Fin B.length := ⟨B.length - (k + 1), by omega⟩
    have hj_val : j.val = B.length - (k + 1) := rfl
    set st1 : LCISState A B :=
      if A[i] = B[j] then
        if best + 1 > st.dp j then
          let parent' :=
            match bestJ with
            | some bj => match st.dpI bj with
              | some pi => ((i, j), (pi, bj)) :: st.parent
              | none => st.parent
            | none => st.parent
          { dp := Function.update st.dp j (best + 1)
            dpI := Function.update st.dpI j (some i)
            inc := ((i, j), best + 1) :: st.inc
            parent := parent' }
        else st
      else st
    have hst1 : (∀ col : Fin B.length, st1.dp col ≤ col.val + 1) ∧
        st1.inc.length ≤ ∑ col : Fin B.length, st1.dp col := by
      simp only [st1]
      split_ifs with heq hgt
      · refine ⟨fun col ↦ ?_, ?_⟩
        · by_cases hcj : col = j
          · subst hcj; simp only [Function.update_self]; omega
          · simp only [Function.update_of_ne hcj]; exact hdp col
        · simp only [List.length_cons]
          have hsum : ∑ col : Fin B.length, Function.update st.dp j (best + 1) col + st.dp j =
              (∑ col : Fin B.length, st.dp col) + (best + 1) := by
            have h1 := Finset.add_sum_erase Finset.univ (Function.update st.dp j (best + 1))
              (Finset.mem_univ j)
            have h2 := Finset.add_sum_erase Finset.univ st.dp (Finset.mem_univ j)
            have hcongr : ∑ col ∈ Finset.univ.erase j, Function.update st.dp j (best + 1) col =
                ∑ col ∈ Finset.univ.erase j, st.dp col :=
              Finset.sum_congr rfl fun col hcol ↦
                Function.update_of_ne (Finset.ne_of_mem_erase hcol) _ _
            simp only [Function.update_self] at h1
            omega
          omega
      · exact ⟨hdp, hlen⟩
      · exact ⟨hdp, hlen⟩
    have hbest' :
        (if B[j] < A[i] then if st1.dp j > best then st1.dp j else best else best) ≤
          B.length - k := by
      split_ifs
      · have := hst1.1 j
        omega
      · omega
      · omega
    exact ih (by omega) _ _ st1 hbest' hst1.1 hst1.2

private theorem lcisLiteralRowLoop_inc_bound (A B : List α) :
    ∀ (r : ℕ) (hr : r ≤ A.length) (st : LCISState A B),
      (∀ j : Fin B.length, st.dp j ≤ j.val + 1) →
      st.inc.length ≤ ∑ j : Fin B.length, st.dp j →
      let st' := lcisLiteralRowLoop A B r hr st
      (∀ j : Fin B.length, st'.dp j ≤ j.val + 1) ∧
        st'.inc.length ≤ ∑ j : Fin B.length, st'.dp j := by
  intro r
  induction r with
  | zero => intro _ st hdp hlen; exact ⟨hdp, hlen⟩
  | succ r ih =>
    intro hr st hdp hlen
    simp only [lcisLiteralRowLoop]
    have hrow := lcisLiteralColLoop_inc_bound A B ⟨A.length - (r + 1), by omega⟩ B.length le_rfl
      0 none st (Nat.zero_le _) hdp hlen
    exact ih (by omega) _ hrow.1 hrow.2

/-- **Disproof of literal Algorithm 1's `Ω(nm)` lookup-table space claim (`prop:lcbstight`,
`main.tex:597-626`)**: because literal Algorithm 1 only inserts into `inc` when `dp[j]` strictly
increases and `dp[j] ≤ j + 1`, the table `inc` has at most `∑_{j=0}^{m-1} (j + 1) ≤ m²` entries
regardless of `n = A.length` (e.g., at most `1` entry when `m = 1` for arbitrarily large `n`). -/
theorem lcisLengthsLiteral_inc_length_le (A B : List α) :
    (lcisLengthsLiteral A B).inc.length ≤ ∑ j : Fin B.length, (j.val + 1) := by
  have h := lcisLiteralRowLoop_inc_bound A B A.length le_rfl (LCISState.init A B)
    (fun _ ↦ Nat.zero_le _) (by simp [LCISState.init])
  exact le_trans h.2 (Finset.sum_le_sum fun j _ ↦ h.1 j)

/-- Specialization of `lcisLengthsLiteral_inc_length_le` to `B = [x]`: at most `1` entry for
arbitrarily long `A`. -/
theorem lcisLengthsLiteral_inc_length_singleton_right (A : List α) (x : α) :
    (lcisLengthsLiteral A [x]).inc.length ≤ 1 := by
  simpa using lcisLengthsLiteral_inc_length_le A [x]

end LiteralAlgo

end Papers.arxiv_2511_08958

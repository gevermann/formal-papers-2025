module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayank Manjrekar, "On Automating Proofs of
   Multiplier Adder Trees using the RTL Books", arXiv:2507.19010,
   https://arxiv.org/abs/2507.19010v1, DOI: https://doi.org/10.4204/EPTCS.423.5. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19010.RtlPrimitives
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-!
# Compression Trees and the `8 × 8` Multiplier Running Example

This module formalizes under standard Lean axioms the generic width-`w` 3:2 compressor stage,
list-of-partial-products reduction invariants, and the 4-stage `8 × 8` multiplier compression tree
running example from Section 1 and Figure 1 (`fig:8x8-bit-matrix`) of Mayank Manjrekar,
*On Automating Proofs of Multiplier Adder Trees using the RTL Books* (`arXiv:2507.19010v1`,
EPTCS 423, 2025, pp. 51–55).

## Main declarations

* `Papers.arxiv_2507_19010.compressorStage32` and
  `Papers.arxiv_2507_19010.compressorStage32_modEq`: width-`w` 3:2 compressor stage producing
  sum and shifted carry truncated to `w` bits via `setbits 0 w (w - 1) 0`, preserving the sum
  modulo `2 ^ w` for `0 < w`.
* `Papers.arxiv_2507_19010.compressStep32`, `Papers.arxiv_2507_19010.compressStepAt32`, and
  `Papers.arxiv_2507_19010.compressList32`: single-step and iterated 3:2 compression on lists of
  partial products, reducing list length by `1` per step while preserving `xs.sum % (2 ^ w : ℤ)`
  (`compressStep32_sum_modEq`, `compressStepAt32_sum_modEq`, `compressList32_sum_modEq`).
* `Papers.arxiv_2507_19010.compress8x8` and `Papers.arxiv_2507_19010.compressLemma8x8`: the
  4-stage 16-bit compression tree and final carry-propagate adder matching Figure 1 and the ACL2
  theorem `compress-lemma-8x8`.
* `Papers.arxiv_2507_19010.genPP8x8`, `Papers.arxiv_2507_19010.genPPVec8x8`,
  `Papers.arxiv_2507_19010.bitn_genPP8x8_eq_zero_of_not_mem`, and
  `Papers.arxiv_2507_19010.sum_genPP8x8_eq_mul_bits`: partial product generation, the shifted
  `8 × 8` parallelogram bit-support invariant of Figure 1, and exact summation to
  `bits a 7 0 * bits b 7 0`.
* `Papers.arxiv_2507_19010.computeProd8x8`,
  `Papers.arxiv_2507_19010.computeProd8x8_eq_bits_mul`,
  and `Papers.arxiv_2507_19010.computeProd8x8_eq_mul`: end-to-end correctness of the `8 × 8`
  multiplier for arbitrary integers and 8-bit unsigned inputs `0 ≤ a, b < 256`.

## Source correspondence

* Section 1, Figure 1 (`fig:8x8-bit-matrix`): `bitn_genPP8x8_eq_zero_of_not_mem`,
  `bitn_genPPVec8x8_eq_zero_of_not_mem`, `compress8x8`.
* Section 1, RAC `compress` / `computeProd` and ACL2 `compress-lemma-8x8`:
  `compressorStage32`, `compress8x8`, `compressLemma8x8`, `genPP8x8`, `computeProd8x8`,
  `computeProd8x8_eq_mul`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_19010

/-! ### Generic width-`w` 3:2 compressor stage -/

/-- Width-`w` 3:2 compressor stage mapping three partial products `(x, y, z)` to `(sum, carry)`
truncated to the low `w` bits `[w - 1 : 0]` via `setbits 0 w (w - 1) 0`. -/
def compressorStage32 (w : ℕ) (x y z : ℤ) : ℤ × ℤ :=
  (setbits 0 w (w - 1) 0 (compressorSum x y z),
    setbits 0 w (w - 1) 0 (compressorCarry x y z <<< (1 : ℕ)))

/-- Definitional unfolding of `compressorStage32`. -/
theorem compressorStage32_def (w : ℕ) (x y z : ℤ) :
    compressorStage32 w x y z =
      (setbits 0 w (w - 1) 0 (compressorSum x y z),
        setbits 0 w (w - 1) 0 (compressorCarry x y z <<< (1 : ℕ))) :=
  rfl

@[simp, grind =]
theorem compressorStage32_zero (x y z : ℤ) : compressorStage32 0 x y z = (0, 0) := by
  rw [compressorStage32_def, setbits_def, setbits_def]
  simp

/-- First component (sum output) of `compressorStage32 w x y z`. -/
theorem compressorStage32_fst (w : ℕ) (x y z : ℤ) :
    (compressorStage32 w x y z).1 = setbits 0 w (w - 1) 0 (compressorSum x y z) :=
  rfl

/-- Second component (shifted carry output) of `compressorStage32 w x y z`. -/
theorem compressorStage32_snd (w : ℕ) (x y z : ℤ) :
    (compressorStage32 w x y z).2 =
      setbits 0 w (w - 1) 0 (compressorCarry x y z <<< (1 : ℕ)) :=
  rfl

/-- First component of a positive-width `compressorStage32` expressed via `bits`. -/
theorem compressorStage32_fst_eq_bits {w : ℕ} (hw : 0 < w) (x y z : ℤ) :
    (compressorStage32 w x y z).1 = bits (compressorSum x y z) (w - 1) 0 := by
  rw [compressorStage32_fst, setbits_zero_eq_bits _ hw]

/-- Second component of a positive-width `compressorStage32` expressed via `bits`. -/
theorem compressorStage32_snd_eq_bits {w : ℕ} (hw : 0 < w) (x y z : ℤ) :
    (compressorStage32 w x y z).2 = bits (compressorCarry x y z <<< (1 : ℕ)) (w - 1) 0 := by
  rw [compressorStage32_snd, setbits_zero_eq_bits _ hw]

/-- Both outputs of `compressorStage32` are non-negative. -/
theorem compressorStage32_nonneg (w : ℕ) (x y z : ℤ) :
    0 ≤ (compressorStage32 w x y z).1 ∧ 0 ≤ (compressorStage32 w x y z).2 := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  · rw [compressorStage32_fst_eq_bits hw, compressorStage32_snd_eq_bits hw]
    exact ⟨bits_nonneg _ _ _, bits_nonneg _ _ _⟩

/-- Both outputs of `compressorStage32` are strictly bounded by `2 ^ w`. -/
theorem compressorStage32_lt (w : ℕ) (x y z : ℤ) :
    (compressorStage32 w x y z).1 < (2 ^ w : ℤ) ∧ (compressorStage32 w x y z).2 < (2 ^ w : ℤ) := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  · rw [compressorStage32_fst_eq_bits hw, compressorStage32_snd_eq_bits hw]
    have hw1 : w - 1 - 0 + 1 = w := by omega
    have h1 := bits_lt (compressorSum x y z) (w - 1) 0
    have h2 := bits_lt (compressorCarry x y z <<< (1 : ℕ)) (w - 1) 0
    rw [hw1] at h1 h2
    exact ⟨h1, h2⟩

/-- Bit-slice form of the 3:2 compressor stage invariant for `0 < w`. -/
theorem compressorStage32_bits (w : ℕ) (hw : 0 < w) (x y z : ℤ) :
    bits ((compressorStage32 w x y z).1 + (compressorStage32 w x y z).2) (w - 1) 0 =
      bits (x + y + z) (w - 1) 0 := by
  rw [compressorStage32_fst, compressorStage32_snd]
  exact add3_bits_modEq x y z w hw

/-- Modular preservation of the 3:2 compressor stage: for `0 < w`, the sum of the two `w`-bit
outputs agrees with `x + y + z` modulo `2 ^ w`. -/
theorem compressorStage32_modEq (w : ℕ) (hw : 0 < w) (x y z : ℤ) :
    ((compressorStage32 w x y z).1 + (compressorStage32 w x y z).2) % (2 ^ w : ℤ) =
      (x + y + z) % (2 ^ w : ℤ) := by
  rw [← bits_eq_emod _ hw, ← bits_eq_emod (x + y + z) hw]
  exact compressorStage32_bits w hw x y z

/-! ### General list-of-partial-products reduction -/

private lemma add_emod_congr {a a' b b' m : ℤ}
    (ha : a % m = a' % m) (hb : b % m = b' % m) :
    (a + b) % m = (a' + b') % m := by
  rw [Int.add_emod, ha, hb, ← Int.add_emod]

/-- Single width-`w` 3:2 compression step replacing the first three elements `(x, y, z)` of a
partial-product list by `(s, c) = compressorStage32 w x y z`; lists of length at most `2` are
unchanged. -/
def compressStep32 (w : ℕ) : List ℤ → List ℤ
  | x :: y :: z :: rest =>
    let p := compressorStage32 w x y z
    p.1 :: p.2 :: rest
  | xs => xs

/-- Unfolding `compressStep32` on a list with at least three elements. -/
theorem compressStep32_cons (w : ℕ) (x y z : ℤ) (rest : List ℤ) :
    compressStep32 w (x :: y :: z :: rest) =
      (compressorStage32 w x y z).1 :: (compressorStage32 w x y z).2 :: rest :=
  rfl

/-- Lists with at most two partial products are fixed by `compressStep32`. -/
theorem compressStep32_of_length_le_two (w : ℕ) {xs : List ℤ} (hxs : xs.length ≤ 2) :
    compressStep32 w xs = xs := by
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · simp at hxs

/-- Replacing three partial products via `compressStep32` strictly reduces list length by `1`
whenever at least three partial products are present. -/
theorem compressStep32_length_of_three_le (w : ℕ) {xs : List ℤ} (hxs : 3 ≤ xs.length) :
    (compressStep32 w xs).length + 1 = xs.length := by
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
  · simp at hxs
  · simp at hxs
  · simp at hxs
  · simp [compressStep32_cons]

/-- `compressStep32` preserves the sum of the partial-product list modulo `2 ^ w` for `0 < w`. -/
theorem compressStep32_sum_modEq (w : ℕ) (hw : 0 < w) (xs : List ℤ) :
    (compressStep32 w xs).sum % (2 ^ w : ℤ) = xs.sum % (2 ^ w : ℤ) := by
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · rw [compressStep32_cons]
    simp only [List.sum_cons]
    have hst := compressorStage32_modEq w hw x y z
    have hcalc :
        ((compressorStage32 w x y z).1 + ((compressorStage32 w x y z).2 + rest.sum)) %
            (2 ^ w : ℤ) =
          (((compressorStage32 w x y z).1 + (compressorStage32 w x y z).2) + rest.sum) %
            (2 ^ w : ℤ) := by
      ring_nf
    have hcalc2 :
        (x + (y + (z + rest.sum))) % (2 ^ w : ℤ) =
          ((x + y + z) + rest.sum) % (2 ^ w : ℤ) := by
      ring_nf
    rw [hcalc, hcalc2]
    exact add_emod_congr hst rfl

/-- Single width-`w` 3:2 compression step replacing the three partial products at indices
`i < j < k < xs.length` by `(s, c) = compressorStage32 w xs[i] xs[j] xs[k]`; if indices are out
of order or out of bounds, `xs` is returned unchanged. -/
def compressStepAt32 (w i j k : ℕ) (xs : List ℤ) : List ℤ :=
  if h : i < j ∧ j < k ∧ k < xs.length then
    let p := compressorStage32 w xs[i] xs[j] xs[k]
    p.1 :: p.2 :: (((xs.eraseIdx k).eraseIdx j).eraseIdx i)
  else
    xs

/-- `compressStepAt32` reduces list length by `1` whenever `i < j < k < xs.length`. -/
theorem compressStepAt32_length (w i j k : ℕ) {xs : List ℤ}
    (hij : i < j) (hjk : j < k) (hk : k < xs.length) :
    (compressStepAt32 w i j k xs).length + 1 = xs.length := by
  rw [compressStepAt32]
  split_ifs with h
  · have hj_len : j < (xs.eraseIdx k).length := by
      rw [List.length_eraseIdx_of_lt hk]
      omega
    have hi_len : i < ((xs.eraseIdx k).eraseIdx j).length := by
      rw [List.length_eraseIdx_of_lt hj_len, List.length_eraseIdx_of_lt hk]
      omega
    simp only [List.length_cons, List.length_eraseIdx_of_lt hi_len,
      List.length_eraseIdx_of_lt hj_len, List.length_eraseIdx_of_lt hk]
    omega
  · exact (h ⟨hij, hjk, hk⟩).elim

private lemma perm_cons_eraseIdx :
    ∀ {l : List ℤ} {idx : ℕ} (hidx : idx < l.length), l.Perm (l[idx] :: l.eraseIdx idx)
  | [], _, h => by simp at h
  | x :: xs, 0, _ => by simp
  | x :: xs, idx + 1, h => by
    have h' : idx < xs.length := by simpa using h
    have ih := perm_cons_eraseIdx h'
    simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ]
    exact (List.Perm.cons x ih).trans (List.Perm.swap _ _ _)

/-- `compressStepAt32` preserves the sum of the partial-product list modulo `2 ^ w` for `0 < w`. -/
theorem compressStepAt32_sum_modEq (w i j k : ℕ) (hw : 0 < w) (xs : List ℤ) :
    (compressStepAt32 w i j k xs).sum % (2 ^ w : ℤ) = xs.sum % (2 ^ w : ℤ) := by
  rw [compressStepAt32]
  split_ifs with h
  · rcases h with ⟨hij, hjk, hk⟩
    have hj_len : j < (xs.eraseIdx k).length := by
      rw [List.length_eraseIdx_of_lt hk]
      omega
    have hi_len : i < ((xs.eraseIdx k).eraseIdx j).length := by
      rw [List.length_eraseIdx_of_lt hj_len, List.length_eraseIdx_of_lt hk]
      omega
    have hj_elem : (xs.eraseIdx k)[j] = xs[j] :=
      List.getElem_eraseIdx_of_lt hj_len (by omega)
    have hi_elem : ((xs.eraseIdx k).eraseIdx j)[i] = xs[i] := by
      rw [List.getElem_eraseIdx_of_lt hi_len (by omega),
        List.getElem_eraseIdx_of_lt (by omega) (by omega)]
    let rest := ((xs.eraseIdx k).eraseIdx j).eraseIdx i
    have hk_perm : xs.Perm (xs[k] :: xs.eraseIdx k) := perm_cons_eraseIdx hk
    have hj_perm : (xs.eraseIdx k).Perm (xs[j] :: (xs.eraseIdx k).eraseIdx j) := by
      simpa [hj_elem] using perm_cons_eraseIdx hj_len
    have hi_perm : ((xs.eraseIdx k).eraseIdx j).Perm (xs[i] :: rest) := by
      simpa [rest, hi_elem] using perm_cons_eraseIdx hi_len
    have hperm1 : xs.Perm (xs[k] :: xs[j] :: xs[i] :: rest) :=
      hk_perm.trans (List.Perm.cons _ (hj_perm.trans (List.Perm.cons _ hi_perm)))
    have hperm2 : (xs[k] :: xs[j] :: xs[i] :: rest).Perm (xs[i] :: xs[j] :: xs[k] :: rest) :=
      ((List.Perm.swap xs[j] xs[k] _).trans
        (List.Perm.cons _ (List.Perm.swap xs[i] xs[k] _))).trans
        (List.Perm.swap xs[i] xs[j] _)
    have hperm : xs.Perm (xs[i] :: xs[j] :: xs[k] :: rest) := hperm1.trans hperm2
    rw [hperm.sum_eq]
    simpa [rest, compressStep32] using
      compressStep32_sum_modEq w hw (xs[i] :: xs[j] :: xs[k] :: rest)
  · rfl

/-- Iterated width-`w` 3:2 compression reducing any list of partial products down to a list of
length at most `2`. -/
def compressList32 (w : ℕ) (xs : List ℤ) : List ℤ :=
  match xs with
  | x :: y :: z :: rest =>
    let p := compressorStage32 w x y z
    compressList32 w (p.1 :: p.2 :: rest)
  | _ => xs
termination_by xs.length

/-- Iterated 3:2 compression always terminates with at most two partial products. -/
theorem compressList32_length_le (w : ℕ) (xs : List ℤ) :
    (compressList32 w xs).length ≤ 2 := by
  match xs with
  | [] => simp [compressList32]
  | [x] => simp [compressList32]
  | [x, y] => simp [compressList32]
  | x :: y :: z :: rest =>
    rw [compressList32]
    exact compressList32_length_le w ((compressorStage32 w x y z).1 ::
      (compressorStage32 w x y z).2 :: rest)
termination_by xs.length

/-- Iterated 3:2 compression preserves the sum of the partial-product list modulo `2 ^ w` for
`0 < w`. -/
theorem compressList32_sum_modEq (w : ℕ) (hw : 0 < w) (xs : List ℤ) :
    (compressList32 w xs).sum % (2 ^ w : ℤ) = xs.sum % (2 ^ w : ℤ) := by
  match xs with
  | [] => simp [compressList32]
  | [x] => simp [compressList32]
  | [x, y] => simp [compressList32]
  | x :: y :: z :: rest =>
    rw [compressList32]
    have ih := compressList32_sum_modEq w hw ((compressorStage32 w x y z).1 ::
      (compressorStage32 w x y z).2 :: rest)
    have hstep := compressStep32_sum_modEq w hw (x :: y :: z :: rest)
    rw [ih]
    simpa [compressStep32] using hstep
termination_by xs.length

/-- Bit-slice invariance of iterated 3:2 compression for `0 < w`. -/
theorem compressList32_bits_sum (w : ℕ) (hw : 0 < w) (xs : List ℤ) :
    bits (compressList32 w xs).sum (w - 1) 0 = bits xs.sum (w - 1) 0 := by
  rw [bits_eq_emod _ hw, bits_eq_emod _ hw]
  exact compressList32_sum_modEq w hw xs

/-! ### Figure 1 4-stage `8 × 8` compression tree (`compress8x8` and `compressLemma8x8`) -/

/-- The 4-stage 16-bit `8 × 8` multiplier compression tree and final carry-propagate adder
corresponding to the `compress` running example. -/
def compress8x8 (pp0 pp1 pp2 pp3 pp4 pp5 pp6 pp7 : ℤ) : ℤ :=
  let (l1pp0, l1pp1) := compressorStage32 16 pp0 pp1 pp2
  let (l1pp2, l1pp3) := compressorStage32 16 pp3 pp4 pp5
  let (l2pp0, l2pp1) := compressorStage32 16 l1pp0 l1pp1 l1pp2
  let (l2pp2, l2pp3) := compressorStage32 16 l1pp3 pp6 pp7
  let (l3pp0, l3pp1) := compressorStage32 16 l2pp0 l2pp1 l2pp2
  let (l4pp0, l4pp1) := compressorStage32 16 l3pp0 l3pp1 l2pp3
  bits (l4pp0 + l4pp1) 15 0

/-- Definitional unfolding of `compress8x8`. -/
theorem compress8x8_def (pp0 pp1 pp2 pp3 pp4 pp5 pp6 pp7 : ℤ) :
    compress8x8 pp0 pp1 pp2 pp3 pp4 pp5 pp6 pp7 =
      let (l1pp0, l1pp1) := compressorStage32 16 pp0 pp1 pp2
      let (l1pp2, l1pp3) := compressorStage32 16 pp3 pp4 pp5
      let (l2pp0, l2pp1) := compressorStage32 16 l1pp0 l1pp1 l1pp2
      let (l2pp2, l2pp3) := compressorStage32 16 l1pp3 pp6 pp7
      let (l3pp0, l3pp1) := compressorStage32 16 l2pp0 l2pp1 l2pp2
      let (l4pp0, l4pp1) := compressorStage32 16 l3pp0 l3pp1 l2pp3
      bits (l4pp0 + l4pp1) 15 0 :=
  rfl

/-- Correctness of the `8 × 8` compression tree (corresponding to ACL2 `compress-lemma-8x8`):
for arbitrary integers `pp0, ..., pp7`, `compress8x8` computes the low 16 bits of their sum. -/
theorem compressLemma8x8 (pp0 pp1 pp2 pp3 pp4 pp5 pp6 pp7 : ℤ) :
    compress8x8 pp0 pp1 pp2 pp3 pp4 pp5 pp6 pp7 =
      bits (pp0 + pp1 + pp2 + pp3 + pp4 + pp5 + pp6 + pp7) 15 0 := by
  have hw : 0 < 16 := by decide
  let l1_01 := compressorStage32 16 pp0 pp1 pp2
  let l1_23 := compressorStage32 16 pp3 pp4 pp5
  let l2_01 := compressorStage32 16 l1_01.1 l1_01.2 l1_23.1
  let l2_23 := compressorStage32 16 l1_23.2 pp6 pp7
  let l3_01 := compressorStage32 16 l2_01.1 l2_01.2 l2_23.1
  let l4_01 := compressorStage32 16 l3_01.1 l3_01.2 l2_23.2
  have h1_01 : (l1_01.1 + l1_01.2) % (2 ^ 16 : ℤ) = (pp0 + pp1 + pp2) % (2 ^ 16 : ℤ) :=
    compressorStage32_modEq 16 hw pp0 pp1 pp2
  have h1_23 : (l1_23.1 + l1_23.2) % (2 ^ 16 : ℤ) = (pp3 + pp4 + pp5) % (2 ^ 16 : ℤ) :=
    compressorStage32_modEq 16 hw pp3 pp4 pp5
  have h2_01 :
      (l2_01.1 + l2_01.2) % (2 ^ 16 : ℤ) = (l1_01.1 + l1_01.2 + l1_23.1) % (2 ^ 16 : ℤ) :=
    compressorStage32_modEq 16 hw l1_01.1 l1_01.2 l1_23.1
  have h2_23 : (l2_23.1 + l2_23.2) % (2 ^ 16 : ℤ) = (l1_23.2 + pp6 + pp7) % (2 ^ 16 : ℤ) :=
    compressorStage32_modEq 16 hw l1_23.2 pp6 pp7
  have h3_01 :
      (l3_01.1 + l3_01.2) % (2 ^ 16 : ℤ) = (l2_01.1 + l2_01.2 + l2_23.1) % (2 ^ 16 : ℤ) :=
    compressorStage32_modEq 16 hw l2_01.1 l2_01.2 l2_23.1
  have h4_01 :
      (l4_01.1 + l4_01.2) % (2 ^ 16 : ℤ) = (l3_01.1 + l3_01.2 + l2_23.2) % (2 ^ 16 : ℤ) :=
    compressorStage32_modEq 16 hw l3_01.1 l3_01.2 l2_23.2
  have hmod :
      (l4_01.1 + l4_01.2) % (2 ^ 16 : ℤ) =
        (pp0 + pp1 + pp2 + pp3 + pp4 + pp5 + pp6 + pp7) % (2 ^ 16 : ℤ) := by
    calc
      (l4_01.1 + l4_01.2) % (2 ^ 16 : ℤ)
        = (l3_01.1 + l3_01.2 + l2_23.2) % (2 ^ 16 : ℤ) := h4_01
      _ = ((l2_01.1 + l2_01.2 + l2_23.1) + l2_23.2) % (2 ^ 16 : ℤ) :=
        add_emod_congr h3_01 rfl
      _ = ((l2_01.1 + l2_01.2) + (l2_23.1 + l2_23.2)) % (2 ^ 16 : ℤ) := by ring_nf
      _ = ((l1_01.1 + l1_01.2 + l1_23.1) + (l1_23.2 + pp6 + pp7)) % (2 ^ 16 : ℤ) :=
        add_emod_congr h2_01 h2_23
      _ = (((l1_01.1 + l1_01.2) + (l1_23.1 + l1_23.2)) + (pp6 + pp7)) % (2 ^ 16 : ℤ) := by ring_nf
      _ = (((pp0 + pp1 + pp2) + (pp3 + pp4 + pp5)) + (pp6 + pp7)) % (2 ^ 16 : ℤ) :=
        add_emod_congr (add_emod_congr h1_01 h1_23) rfl
      _ = (pp0 + pp1 + pp2 + pp3 + pp4 + pp5 + pp6 + pp7) % (2 ^ 16 : ℤ) := by ring_nf
  change bits (l4_01.1 + l4_01.2) 15 0 =
    bits (pp0 + pp1 + pp2 + pp3 + pp4 + pp5 + pp6 + pp7) 15 0
  rw [bits_eq_emod _ hw, bits_eq_emod (pp0 + pp1 + pp2 + pp3 + pp4 + pp5 + pp6 + pp7) hw]
  exact hmod

/-! ### Partial product generation and the `8 × 8` multiplier -/

/-- Partial product row `j` for an `8 × 8` unsigned multiplier on low 8-bit slices of `a` and `b`:
equals `bits a 7 0 <<< j` when bit `j` of `b` is `1`, and `0` otherwise. -/
def genPP8x8 (a b : ℤ) (j : ℕ) : ℤ :=
  if b.testBit j then bits a 7 0 <<< j else 0

/-- Definitional unfolding of `genPP8x8`. -/
theorem genPP8x8_def (a b : ℤ) (j : ℕ) :
    genPP8x8 a b j = if b.testBit j then bits a 7 0 <<< j else 0 :=
  rfl

/-- Vector of all eight partial products `(pp0, ..., pp7)` for the `8 × 8` multiplier. -/
def genPPVec8x8 (a b : ℤ) : List ℤ :=
  (List.range 8).map (genPP8x8 a b)

/-- Definitional unfolding of `genPPVec8x8`. -/
theorem genPPVec8x8_def (a b : ℤ) :
    genPPVec8x8 a b = (List.range 8).map (genPP8x8 a b) :=
  rfl

@[simp, grind =]
theorem genPPVec8x8_length (a b : ℤ) : (genPPVec8x8 a b).length = 8 := by
  simp [genPPVec8x8]

/-- Entry `j` (`j < 8`) of `genPPVec8x8 a b` equals `genPP8x8 a b j`. -/
theorem genPPVec8x8_getElem (a b : ℤ) {j : ℕ} (hj : j < 8) :
    (genPPVec8x8 a b)[j]'(by simp [hj]) = genPP8x8 a b j := by
  simp [genPPVec8x8]

/-- Exact bit-level characterization of partial product row `j`. -/
theorem bitn_genPP8x8 (a b : ℤ) (j k : ℕ) :
    bitn (genPP8x8 a b j) k =
      if b.testBit j ∧ j ≤ k ∧ k < j + 8 then bitn a (k - j) else 0 := by
  rw [genPP8x8_def]
  by_cases hb : b.testBit j
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hb).elim, bitn_shiftLeft_nat]
    by_cases hjk : j ≤ k
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hjk).elim, bitn_bits]
      by_cases hk8 : k < j + 8
      · have h1 : 0 ≤ 7 ∧ k - j ≤ 7 - 0 := by omega
        have h2 : b.testBit j ∧ j ≤ k ∧ k < j + 8 := ⟨hb, hjk, hk8⟩
        rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim,
          ite_eq_left_iff.mpr fun h ↦ (h h2).elim, Nat.zero_add]
      · have h1 : ¬ (0 ≤ 7 ∧ k - j ≤ 7 - 0) := by omega
        have h2 : ¬ (b.testBit j ∧ j ≤ k ∧ k < j + 8) := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
          ite_eq_right_iff.mpr fun h ↦ (h2 h).elim]
    · have h2 : ¬ (b.testBit j ∧ j ≤ k ∧ k < j + 8) := fun hc ↦ hjk hc.2.1
      rw [ite_eq_right_iff.mpr fun h ↦ (hjk h).elim,
        ite_eq_right_iff.mpr fun h ↦ (h2 h).elim]
  · have h2 : ¬ (b.testBit j ∧ j ≤ k ∧ k < j + 8) := fun hc ↦ hb hc.1
    rw [ite_eq_right_iff.mpr fun h ↦ (hb h).elim,
      ite_eq_right_iff.mpr fun h ↦ (h2 h).elim, bitn_zero]

/-- Shifted-parallelogram bit-support invariant: each partial product row `j` is `0` at every bit
column `k` outside the shifted window `[j, j + 7]`. -/
theorem bitn_genPP8x8_eq_zero_of_not_mem (a b : ℤ) (j k : ℕ) (hk : k < j ∨ j + 8 ≤ k) :
    bitn (genPP8x8 a b j) k = 0 := by
  rw [bitn_genPP8x8]
  have hnot : ¬ (b.testBit j ∧ j ≤ k ∧ k < j + 8) := fun hc ↦ by
    rcases hc with ⟨_, hjk, hk8⟩
    omega
  rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]

/-- Corollary of the shifted-parallelogram bit-support invariant: for every row `j < 8`, bits at
positions `15 ≤ k` vanish. -/
theorem bitn_genPP8x8_eq_zero_of_ge (a b : ℤ) {j k : ℕ} (hj : j < 8) (hk : 15 ≤ k) :
    bitn (genPP8x8 a b j) k = 0 :=
  bitn_genPP8x8_eq_zero_of_not_mem a b j k (Or.inr (by omega))

/-- Row-wise bit-support invariant directly on `genPPVec8x8` for `j < 8`. -/
theorem bitn_genPPVec8x8_eq_zero_of_not_mem (a b : ℤ) {j k : ℕ} (hj : j < 8)
    (hk : k < j ∨ j + 8 ≤ k) :
    bitn ((genPPVec8x8 a b)[j]'(by simp [hj])) k = 0 := by
  rw [genPPVec8x8_getElem a b hj]
  exact bitn_genPP8x8_eq_zero_of_not_mem a b j k hk

/-- Every partial product generated by `genPP8x8` is non-negative. -/
theorem genPP8x8_nonneg (a b : ℤ) (j : ℕ) : 0 ≤ genPP8x8 a b j := by
  rw [genPP8x8_def]
  split_ifs
  · rw [shiftLeft_nat_eq_mul_pow]
    exact Int.mul_nonneg (bits_nonneg a 7 0) (pow_nonneg (by decide : (0 : ℤ) ≤ 2) j)
  · exact le_rfl

/-- Every partial product row `j < 8` generated by `genPP8x8` is strictly less than `2 ^ 15`. -/
theorem genPP8x8_lt (a b : ℤ) {j : ℕ} (hj : j < 8) : genPP8x8 a b j < (2 ^ 15 : ℤ) := by
  rw [genPP8x8_def]
  split_ifs
  · rw [shiftLeft_nat_eq_mul_pow]
    have ha : bits a 7 0 < (2 ^ 8 : ℤ) := bits_lt a 7 0
    have hp : (0 : ℤ) < 2 ^ j := pow_pos (by decide : (0 : ℤ) < 2) j
    have hmul : bits a 7 0 * (2 ^ j : ℤ) < (2 ^ 8 : ℤ) * (2 ^ j : ℤ) :=
      Int.mul_lt_mul_of_pos_right ha hp
    have hpow : (2 ^ 8 : ℤ) * (2 ^ j : ℤ) ≤ (2 ^ 15 : ℤ) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (by omega)
    exact lt_of_lt_of_le hmul hpow
  · decide

/-- Exact partial-product summation identity: the sum of the eight partial products generated by
`genPP8x8` equals `bits a 7 0 * bits b 7 0`. -/
theorem sum_genPP8x8_eq_mul_bits (a b : ℤ) :
    (∑ j ∈ Finset.range 8, genPP8x8 a b j) = bits a 7 0 * bits b 7 0 := by
  have hterm : ∀ j : ℕ, genPP8x8 a b j = bits a 7 0 * (bitn b j * (2 ^ j : ℤ)) := by
    intro j
    rw [genPP8x8_def, bitn_def]
    by_cases hb : b.testBit j
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hb).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hb).elim, shiftLeft_nat_eq_mul_pow, one_mul]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hb h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hb h).elim, zero_mul, mul_zero]
  simp_rw [hterm]
  rw [← Finset.mul_sum, sum_range_bitn_mul_two_pow b 8, bits_eq_emod b (by decide : 0 < 8)]

/-- List-sum form of `sum_genPP8x8_eq_mul_bits` for `genPPVec8x8`. -/
theorem genPPVec8x8_sum (a b : ℤ) : (genPPVec8x8 a b).sum = bits a 7 0 * bits b 7 0 := by
  rw [genPPVec8x8_def, ← sum_genPP8x8_eq_mul_bits a b]
  simp [Finset.sum_range_succ, List.range_succ]
  ring

/-- Top-level `8 × 8` multiplier combining partial-product generation `genPP8x8` with the 4-stage
compression tree `compress8x8` (corresponding to RAC `computeProd`). -/
def computeProd8x8 (a b : ℤ) : ℤ :=
  compress8x8 (genPP8x8 a b 0) (genPP8x8 a b 1) (genPP8x8 a b 2) (genPP8x8 a b 3)
    (genPP8x8 a b 4) (genPP8x8 a b 5) (genPP8x8 a b 6) (genPP8x8 a b 7)

/-- Definitional unfolding of `computeProd8x8`. -/
theorem computeProd8x8_def (a b : ℤ) :
    computeProd8x8 a b =
      compress8x8 (genPP8x8 a b 0) (genPP8x8 a b 1) (genPP8x8 a b 2) (genPP8x8 a b 3)
        (genPP8x8 a b 4) (genPP8x8 a b 5) (genPP8x8 a b 6) (genPP8x8 a b 7) :=
  rfl

/-- General correctness of `computeProd8x8` for arbitrary two's-complement integers `a` and `b`:
the multiplier output equals the low 16 bits of `bits a 7 0 * bits b 7 0`. -/
theorem computeProd8x8_eq_bits_mul (a b : ℤ) :
    computeProd8x8 a b = bits (bits a 7 0 * bits b 7 0) 15 0 := by
  rw [computeProd8x8_def, compressLemma8x8]
  have hsum :
      genPP8x8 a b 0 + genPP8x8 a b 1 + genPP8x8 a b 2 + genPP8x8 a b 3 +
          genPP8x8 a b 4 + genPP8x8 a b 5 + genPP8x8 a b 6 + genPP8x8 a b 7 =
        ∑ j ∈ Finset.range 8, genPP8x8 a b j := by
    simp [Finset.sum_range_succ]
  rw [hsum, sum_genPP8x8_eq_mul_bits]

/-- End-to-end correctness of the `8 × 8` multiplier for unsigned 8-bit inputs
`0 ≤ a < 256` and `0 ≤ b < 256`. -/
theorem computeProd8x8_eq_mul (a b : ℤ)
    (ha0 : 0 ≤ a) (ha1 : a < 256) (hb0 : 0 ≤ b) (hb1 : b < 256) :
    computeProd8x8 a b = a * b := by
  rw [computeProd8x8_eq_bits_mul]
  have ha : bits a 7 0 = a := by
    rw [bits_eq_emod a (by decide : 0 < 8)]
    exact Int.emod_eq_of_lt ha0 (by omega)
  have hb : bits b 7 0 = b := by
    rw [bits_eq_emod b (by decide : 0 < 8)]
    exact Int.emod_eq_of_lt hb0 (by omega)
  rw [ha, hb, bits_eq_emod (a * b) (by decide : 0 < 16)]
  have hnonneg : 0 ≤ a * b := Int.mul_nonneg ha0 hb0
  have hle : a * b ≤ 255 * 255 :=
    Int.mul_le_mul (by omega) (by omega) hb0 (by decide)
  exact Int.emod_eq_of_lt hnonneg (by omega)

/-- The 4-stage `8 × 8` multiplier `computeProd8x8` computes the same 16-bit slice as iterating
`compressList32 16` over the partial-product list `genPPVec8x8 a b`. -/
theorem computeProd8x8_eq_compressList32 (a b : ℤ) :
    computeProd8x8 a b = bits (compressList32 16 (genPPVec8x8 a b)).sum 15 0 := by
  rw [computeProd8x8_eq_bits_mul, compressList32_bits_sum 16 (by decide), genPPVec8x8_sum]

end Papers.arxiv_2507_19010

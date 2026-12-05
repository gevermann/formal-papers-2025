module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiwei Zhang, Jiayu Shen, Niraj Kumar,
   Marco Pistoia, "New Improvements in Solving Large LABS Instances Using Massively
   Parallelizable Memetic Tabu Search", arXiv:2504.00987, https://arxiv.org/abs/2504.00987.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00987.SkewDeviation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Verified Kernel Reflection Evaluators for LABS Energy and Skew-Symmetry Deviation

This module provides pure `List Bool` evaluators for:
1. hexadecimal nibble decoding into binary spin sequences (`hexToBoolList`, `boolListToSeqN`),
2. $O(N^2)$ exact LABS sidelobe energy (`fastEnergyList`),
3. $O(N^2)$ exact odd-length rotational skew-symmetry deviation (`fastOddSkewDev`),
4. $O(N^2)$ exact even-length deletion and Eq. (9) skew-symmetry deviation via prefix–suffix
   decomposition (`fastEvenDelSkewDev`, `fastEvenSkewDev`), and
5. exhaustive skew-symmetric lower-bound checking (`allSkewEnergyGe`),

each proved unconditionally equal to the corresponding mathematical definition in `CodingTheory`
and `SkewDeviation` under standard Lean axioms (zero `native_decide`).

## Main results

* `sidelobeEnergy_boolListToSeqN`: `sidelobeEnergy (boolListToSeqN n bs) = fastEnergyList bs`.
* `oddSkewDeviation_eq_of_cert`: kernel-verified equality for `oddSkewDeviation` from
  `allOddSkewGe` plus one witness rotation.
* `evenDelSkewDeviation_ge_of_scanAllEven`, `evenDelSkewDeviation_eq_of_cert`:
  kernel-verified lower bound and equality for `evenDelSkewDeviation` from the sliding-window
  checker `scanAllEven` plus one witness `(r, i)`.
* `evenSkewDeviation_eq_of_del_and_alt_ge`, `evenSkewDeviation_eq_of_certs`: kernel-verified
  equality for full Eq. (9) `evenSkewDeviation` combining `scanAllEven` with the
  Insertion–Deletion Duality Theorem.
* `sidelobeEnergy_ge_of_allSkewEnergyGe`: sound lower bound over all skew-symmetric binary
  sequences of odd length $2m + 1$.
-/

public section

namespace Papers.arxiv_2504_00987

/-! ### 1. Boolean-List & Hexadecimal Sequence Decoding -/

/-- Convert a boolean flag to a $\pm 1$ spin (`true ↦ 1`, `false ↦ -1`). -/
@[expose] def boolToSpin (b : Bool) : ℤ :=
  if b then 1 else -1

/-- Decode a single hexadecimal nibble `0..15` into 4 MSB-first bits. -/
@[expose] def hexNibbleBits : ℕ → List Bool
  | 0 => [false, false, false, false]
  | 1 => [false, false, false, true]
  | 2 => [false, false, true, false]
  | 3 => [false, false, true, true]
  | 4 => [false, true, false, false]
  | 5 => [false, true, false, true]
  | 6 => [false, true, true, false]
  | 7 => [false, true, true, true]
  | 8 => [true, false, false, false]
  | 9 => [true, false, false, true]
  | 10 => [true, false, true, false]
  | 11 => [true, false, true, true]
  | 12 => [true, true, false, false]
  | 13 => [true, true, false, true]
  | 14 => [true, true, true, false]
  | 15 => [true, true, true, true]
  | _ => []

/-- Decode a list of hexadecimal nibbles into its first `n` MSB-first bits
(Table 1 caption, `main.tex:367`). -/
@[expose] def hexToBoolList (n : ℕ) (nibbles : List ℕ) : List Bool :=
  (nibbles.flatMap hexNibbleBits).take n

/-- Trailing padding bits beyond length `n` in a hexadecimal nibble encoding. -/
@[expose] def hexPaddingBits (n : ℕ) (nibbles : List ℕ) : List Bool :=
  (nibbles.flatMap hexNibbleBits).drop n

/-- Convert a `List Bool` into a fixed-length spin sequence `Fin n → ℤ`. -/
@[expose] def boolListToSeqN (n : ℕ) (bs : List Bool) : Fin n → ℤ :=
  fun i ↦ boolToSpin (bs.getD i.1 false)

/-- Every decoded `boolListToSeqN n bs` is a binary spin sequence. -/
theorem isBinarySeq_boolListToSeqN (n : ℕ) (bs : List Bool) :
    IsBinarySeq (boolListToSeqN n bs) := by
  rw [isBinarySeq_iff]
  intro i
  dsimp only [boolListToSeqN, boolToSpin]
  cases bs.getD i.1 false <;> simp

/-- Flip alternating (odd-indexed) bits of a `List Bool`, mirroring `seqAltNeg`. -/
@[expose] def altFlipBoolListAux : Bool → List Bool → List Bool
  | _, [] => []
  | flip, b :: bs => (if flip then !b else b) :: altFlipBoolListAux (!flip) bs

/-- Flip alternating (odd-indexed) bits of a `List Bool` starting at index $0$ unflipped. -/
@[expose] def altFlipBoolList (bs : List Bool) : List Bool :=
  altFlipBoolListAux false bs

private lemma length_altFlipBoolListAux (flip : Bool) (bs : List Bool) :
    (altFlipBoolListAux flip bs).length = bs.length := by
  induction bs generalizing flip with
  | nil => rfl
  | cons b tl ih => simp [altFlipBoolListAux, ih]

/-- `altFlipBoolList` preserves list length. -/
theorem length_altFlipBoolList (bs : List Bool) : (altFlipBoolList bs).length = bs.length :=
  length_altFlipBoolListAux false bs

private lemma getElem?_altFlipBoolListAux (flip : Bool) (bs : List Bool) (i : ℕ) :
    (altFlipBoolListAux flip bs)[i]? =
      (bs[i]?).map (fun b ↦ if (i % 2 == 1) != flip then !b else b) := by
  induction bs generalizing flip i with
  | nil => simp [altFlipBoolListAux]
  | cons b tl ih =>
    cases i with
    | zero => cases flip <;> simp [altFlipBoolListAux]
    | succ j =>
      simp only [altFlipBoolListAux, List.getElem?_cons_succ, ih]
      congr 1
      ext x
      cases flip <;> rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
        simp [hj, Nat.add_mod]

/-- `boolListToSeqN n (altFlipBoolList bs)` equals `seqAltNeg (boolListToSeqN n bs)` whenever
`bs.length = n`. -/
theorem boolListToSeqN_altFlipBoolList {n : ℕ} {bs : List Bool} (hlen : bs.length = n) :
    boolListToSeqN n (altFlipBoolList bs) = seqAltNeg (boolListToSeqN n bs) := by
  ext i
  have hi : i.1 < bs.length := by omega
  simp only [boolListToSeqN, CodingTheory.seqAltNeg_apply, List.getD_eq_getElem?_getD,
    altFlipBoolList, getElem?_altFlipBoolListAux, List.getElem?_eq_getElem hi, Option.map_some,
    Option.getD_some, Bool.bne_false]
  rcases Nat.even_or_odd i.1 with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hmod : i.1 % 2 = 0 := by omega
    have hpow : (-1 : ℤ) ^ i.1 = 1 := by rw [hr, ← two_mul, pow_mul, neg_one_sq, one_pow]
    simp [hmod, hpow]
  · have hmod : i.1 % 2 = 1 := by omega
    have hpow : (-1 : ℤ) ^ i.1 = -1 := by
      rw [hr, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
    cases bs[i.1] <;> simp [hmod, hpow, boolToSpin]

/-! ### 2. Verified $O(N^2)$ Kernel Energy Evaluator -/

/-- Tail-recursive count of matching positions between two boolean lists. -/
@[expose] def lagMatchCount : List Bool → List Bool → ℕ → ℕ
  | a :: as, b :: bs, acc => lagMatchCount as bs (if a == b then acc + 1 else acc)
  | _, _, acc => acc

/-- Squared autocorrelation $C_k^2 = (2m - L)^2$ from match count $m$ and overlap length $L$. -/
@[expose] def lagSqFromMatches (len matchCnt : ℕ) : ℕ :=
  let d := if 2 * matchCnt ≥ len then 2 * matchCnt - len else len - 2 * matchCnt
  d * d

/-- Accumulate squared autocorrelations over suffixes of `orig`. -/
@[expose] def energyLoop (orig : List Bool) : List Bool → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | b :: tl, len, acc =>
    let m := lagMatchCount orig (b :: tl) 0
    energyLoop orig tl (len - 1) (acc + lagSqFromMatches len m)

/-- Fast $O(N^2)$ LABS sidelobe energy evaluator on `List Bool`. -/
@[expose] def fastEnergyList (bs : List Bool) : ℕ :=
  match bs with
  | [] => 0
  | _ :: tl => energyLoop bs tl tl.length 0

private lemma lagMatchCount_acc (l₁ l₂ : List Bool) (acc : ℕ) :
    lagMatchCount l₁ l₂ acc = acc + lagMatchCount l₁ l₂ 0 := by
  induction l₁ generalizing l₂ acc with
  | nil => simp [lagMatchCount]
  | cons a as ih =>
    cases l₂ with
    | nil => simp [lagMatchCount]
    | cons b bs =>
      simp only [lagMatchCount]
      rw [ih bs (if a == b then acc + 1 else acc), ih bs (if a == b then 0 + 1 else 0)]
      split_ifs <;> omega

private lemma lagMatchCount_eq_sum (l₁ l₂ : List Bool) (h : l₂.length ≤ l₁.length) :
    (2 * (lagMatchCount l₁ l₂ 0 : ℤ) - (l₂.length : ℤ)) =
      ∑ j : Fin l₂.length,
        boolToSpin (l₁[j.1]'(by omega)) * boolToSpin (l₂[j.1]'j.2) := by
  induction l₂ generalizing l₁ with
  | nil => simp [lagMatchCount]
  | cons b bs ih =>
    cases l₁ with
    | nil => simp at h
    | cons a as =>
      simp only [lagMatchCount, List.length_cons] at h ⊢
      rw [lagMatchCount_acc, Fin.sum_univ_succ]
      have ih' := ih as (by omega)
      have hhead :
          boolToSpin a * boolToSpin b =
            2 * ((if a == b then (1 : ℕ) else 0) : ℤ) - 1 := by
        cases a <;> cases b <;> decide
      have hcast :
          (2 * ((if a == b then 0 + 1 else 0) + lagMatchCount as bs 0 : ℕ) -
            ((bs.length + 1 : ℕ) : ℤ)) =
          (2 * ((if a == b then (1 : ℕ) else 0) : ℤ) - 1) +
            (2 * (lagMatchCount as bs 0 : ℤ) - (bs.length : ℤ)) := by
        split_ifs <;> push_cast <;> ring
      rw [hcast, ← hhead, ih']
      rfl

private lemma lagSqFromMatches_cast (len matchCnt : ℕ) :
    (lagSqFromMatches len matchCnt : ℤ) = (2 * (matchCnt : ℤ) - (len : ℤ)) ^ 2 := by
  dsimp only [lagSqFromMatches]
  split_ifs with h
  · have hcast : ((2 * matchCnt - len : ℕ) : ℤ) = 2 * (matchCnt : ℤ) - (len : ℤ) := by omega
    rw [Nat.cast_mul, hcast, sq]
  · have hcast : ((len - 2 * matchCnt : ℕ) : ℤ) = (len : ℤ) - 2 * (matchCnt : ℤ) := by omega
    rw [Nat.cast_mul, hcast]
    ring

private lemma energyLoop_eq_sum (bs : List Bool) (k : ℕ) (hk : k ≤ bs.length) (acc : ℕ) :
    (energyLoop bs (bs.drop k) (bs.length - k) acc : ℤ) =
      (acc : ℤ) + ∑ u ∈ Finset.Ico k bs.length,
        aperiodicAutocorr (boolListToSeqN bs.length bs) u ^ 2 := by
  induction hlen : bs.length - k generalizing k acc with
  | zero =>
    have hnil : bs.drop k = [] := List.drop_eq_nil_iff.mpr (by omega)
    have hemp : Finset.Ico k bs.length = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hnil, hemp, energyLoop, Finset.sum_empty, add_zero]
  | succ r ih =>
    have hklt : k < bs.length := by omega
    have hdrop : bs.drop k = bs[k] :: bs.drop (k + 1) := List.drop_eq_getElem_cons hklt
    rw [hdrop, energyLoop, Nat.succ_sub_one]
    have hrec := ih (k + 1) (by omega)
      (acc + lagSqFromMatches (r + 1) (lagMatchCount bs (bs[k] :: bs.drop (k + 1)) 0)) (by omega)
    have hIco : Finset.Ico k bs.length = insert k (Finset.Ico (k + 1) bs.length) := by
      ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : k ∉ Finset.Ico (k + 1) bs.length := by simp
    rw [hrec, hIco, Finset.sum_insert hnotmem, Nat.cast_add, add_assoc]
    congr 1
    rw [lagSqFromMatches_cast, ← hdrop]
    have hdl : (bs.drop k).length = r + 1 := by rw [List.length_drop]; omega
    rw [← hdl, lagMatchCount_eq_sum bs (bs.drop k) (by rw [List.length_drop]; omega)]
    congr 1
    apply congrArg (· ^ 2)
    rw [aperiodicAutocorr_apply]
    refine Finset.sum_bij (fun j _ ↦ ⟨j.1, by have := j.2; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j _
      exact ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro j _
      have hj1 : j.1 < bs.length := by have := j.2; omega
      have hj2 : j.1 + k < bs.length := by have := j.2; omega
      simp only [boolListToSeqN, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1,
        List.getElem?_eq_getElem hj2, Option.getD_some, List.getElem_drop]
      have hcomm : k + j.1 = j.1 + k := add_comm k j.1
      simp only [hcomm]

/-- Reflection theorem for LABS sidelobe energy: `fastEnergyList bs` equals the exact
`CodingTheory.sidelobeEnergy` of `boolListToSeqN n bs` whenever `bs.length = n`. -/
theorem sidelobeEnergy_boolListToSeqN {n : ℕ} {bs : List Bool} (hlen : bs.length = n) :
    sidelobeEnergy (boolListToSeqN n bs) = (fastEnergyList bs : ℤ) := by
  subst hlen
  rw [sidelobeEnergy_eq_sum]
  cases bs with
  | nil => simp [fastEnergyList]
  | cons a tl =>
    simp only [fastEnergyList]
    have hdrop : (a :: tl).drop 1 = tl := rfl
    have hsub : (a :: tl).length - 1 = tl.length := by simp
    have h := energyLoop_eq_sum (a :: tl) 1 (by simp) 0
    rw [hdrop, hsub, Nat.cast_zero, zero_add] at h
    exact h.symm

/-! ### 3. Verified $O(N^2)$ Odd-Length Skew-Symmetry Deviation Evaluator -/

/-- Tail-recursive count of non-skew-symmetric pairs given reversed left half and right half. -/
@[expose] def skewMismatchAux : Bool → List Bool → List Bool → ℕ → ℕ
  | _, [], _, acc => acc
  | _, _, [], acc => acc
  | oddStep, l :: ls, r :: rs, acc =>
    let bad := if oddStep then l == r else l != r
    skewMismatchAux (!oddStep) ls rs (if bad then acc + 1 else acc)

/-- Non-skew-symmetric pair count for an odd-length `List Bool` of length $2m + 1$. -/
@[expose] def fastNonSkewList (m : ℕ) (w : List Bool) : ℕ :=
  skewMismatchAux true (w.take m).reverse (w.drop (m + 1)) 0

/-- Direct cyclic left rotation by `r` (`bs.drop r ++ bs.take r`, avoiding nested thunks). -/
@[expose] def fastRot (bs : List Bool) (r : ℕ) : List Bool :=
  bs.drop r ++ bs.take r

/-- Delete the element at index `i` from a boolean list. -/
@[expose] def listDelAt (i : ℕ) (w : List Bool) : List Bool :=
  w.take i ++ w.drop (i + 1)

/-- Check `bound ≤ fastNonSkewList m (fastRot bs r)` for all `r < steps` via short-circuiting
`&&` (strictly $O(N^2)$ with zero `min`-branch re-evaluation in kernel WHNF). -/
@[expose] def allOddSkewGeLoop (m bound : ℕ) (bs : List Bool) : ℕ → Bool
  | 0 => true
  | r + 1 =>
    Nat.ble bound (fastNonSkewList m (fastRot bs r)) && allOddSkewGeLoop m bound bs r

/-- Fast $O(N^2)$ lower-bound checker for odd-length rotational skew-symmetry deviation
$d_{\mathrm{odd}}(S)$. -/
@[expose] def allOddSkewGe (m bound : ℕ) (bs : List Bool) : Bool :=
  allOddSkewGeLoop m bound bs (2 * m + 1)

private lemma fastRot_eq_rotate {bs : List Bool} {r : ℕ} (hr : r ≤ bs.length) :
    fastRot bs r = bs.rotate r := by
  dsimp only [fastRot]
  exact (List.rotate_eq_drop_append_take hr).symm

private lemma length_listDelAt {w : List Bool} {i : ℕ} (hi : i < w.length) :
    (listDelAt i w).length = w.length - 1 := by
  dsimp only [listDelAt]
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

private lemma boolListToSeqN_listDelAt {n : ℕ} {w : List Bool} (hlen : w.length = n + 1)
    {i : ℕ} (hi : i < n + 1) :
    boolListToSeqN n (listDelAt i w) = seqDel (boolListToSeqN (n + 1) w) ⟨i, hi⟩ := by
  ext k
  have hk_del : k.1 < (listDelAt i w).length := by
    rw [length_listDelAt (by omega)]; omega
  rw [seqDel_apply]
  simp only [boolListToSeqN, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_del,
    Option.getD_some]
  by_cases hki : k.1 < i
  · have hlt : k.1 < (w.take i).length := by rw [List.length_take]; omega
    have hkw : k.1 < w.length := by omega
    have hget : (listDelAt i w)[k.1]'hk_del = w[k.1]'hkw := by
      dsimp only [listDelAt] at hk_del ⊢
      rw [List.getElem_append_left hlt, List.getElem_take]
    simp only [hki, ↓reduceIte, List.getElem?_eq_getElem hkw, Option.getD_some, hget]
  · have hge : (w.take i).length ≤ k.1 := by rw [List.length_take]; omega
    have hkw : k.1 + 1 < w.length := by omega
    have hget : (listDelAt i w)[k.1]'hk_del = w[k.1 + 1]'hkw := by
      dsimp only [listDelAt] at hk_del ⊢
      rw [List.getElem_append_right hge, List.getElem_drop]
      congr 1
      rw [List.length_take]
      omega
    simp only [hki, ↓reduceIte, List.getElem?_eq_getElem hkw, Option.getD_some, hget]

private lemma skewMismatchAux_acc (oddStep : Bool) (ls rs : List Bool) (acc : ℕ) :
    skewMismatchAux oddStep ls rs acc = acc + skewMismatchAux oddStep ls rs 0 := by
  induction ls generalizing oddStep rs acc with
  | nil => simp [skewMismatchAux]
  | cons l ls ih =>
    cases rs with
    | nil => simp [skewMismatchAux]
    | cons r rs =>
      simp only [skewMismatchAux]
      rw [ih (!oddStep) rs (if (if oddStep then l == r else l != r) then acc + 1 else acc),
        ih (!oddStep) rs (if (if oddStep then l == r else l != r) then 0 + 1 else 0)]
      split_ifs <;> omega

private lemma skewMismatchAux_eq_card (oddStep : Bool) (ls rs : List Bool)
    (hlen : ls.length = rs.length) :
    skewMismatchAux oddStep ls rs 0 =
      (Finset.univ.filter (fun j : Fin ls.length ↦
        boolToSpin (rs[j.1]'(by omega)) ≠
          (-1 : ℤ) ^ (j.1 + if oddStep then 1 else 0) * boolToSpin (ls[j.1]'j.2))).card := by
  induction ls generalizing oddStep rs with
  | nil =>
    cases rs with
    | nil => simp [skewMismatchAux]
    | cons _ _ => simp at hlen
  | cons l ls ih =>
    cases rs with
    | nil => simp at hlen
    | cons r rs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [skewMismatchAux]
      rw [skewMismatchAux_acc]
      have hcard_split :
          (Finset.univ.filter (fun j : Fin (l :: ls).length ↦
            boolToSpin ((r :: rs)[j.1]'(by simp only [List.length_cons] at *; omega)) ≠
              (-1 : ℤ) ^ (j.1 + if oddStep then 1 else 0) *
                boolToSpin ((l :: ls)[j.1]'j.2))).card =
          (if boolToSpin r ≠ (-1 : ℤ) ^ (0 + if oddStep then 1 else 0) * boolToSpin l
            then 1 else 0) +
          (Finset.univ.filter (fun j : Fin ls.length ↦
            boolToSpin (rs[j.1]'(by omega)) ≠
              (-1 : ℤ) ^ (j.1 + 1 + if oddStep then 1 else 0) *
                boolToSpin (ls[j.1]'j.2))).card := by
        rw [Finset.card_filter]
        have hsum := Fin.sum_univ_succ (n := ls.length) (fun j : Fin (ls.length + 1) ↦
          if boolToSpin ((r :: rs)[j.1]'(by simp only [List.length_cons]; omega)) ≠
              (-1 : ℤ) ^ (j.1 + if oddStep then 1 else 0) *
                boolToSpin ((l :: ls)[j.1]'j.2)
          then 1 else 0)
        rw [Finset.card_filter]
        exact hsum
      rw [hcard_split, ih (!oddStep) rs hlen]
      have hhead :
          (if (if oddStep then l == r else l != r) then 0 + 1 else 0) =
            if boolToSpin r ≠ (-1 : ℤ) ^ (0 + if oddStep then 1 else 0) * boolToSpin l
            then 1 else 0 := by
        cases oddStep <;> cases l <;> cases r <;> decide
      have htail :
          (Finset.univ.filter (fun j : Fin ls.length ↦
            boolToSpin (rs[j.1]'(by omega)) ≠
              (-1 : ℤ) ^ (j.1 + if !oddStep then 1 else 0) * boolToSpin (ls[j.1]'j.2))) =
          (Finset.univ.filter (fun j : Fin ls.length ↦
            boolToSpin (rs[j.1]'(by omega)) ≠
              (-1 : ℤ) ^ (j.1 + 1 + if oddStep then 1 else 0) * boolToSpin (ls[j.1]'j.2))) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hpar : (-1 : ℤ) ^ (j.1 + if !oddStep then 1 else 0) =
            (-1 : ℤ) ^ (j.1 + 1 + if oddStep then 1 else 0) := by
          cases oddStep
          · simp
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, add_zero]
            rw [add_assoc, pow_add]
            norm_num
        rw [hpar]
      rw [hhead, htail]

/-- `fastNonSkewList m w` equals `nonSkewCount (boolListToSeqN (2 * m + 1) w)` whenever
`w.length = 2 * m + 1`. -/
theorem fastNonSkewList_eq_nonSkewCount {m : ℕ} {w : List Bool} (hlen : w.length = 2 * m + 1) :
    fastNonSkewList m w = nonSkewCount (boolListToSeqN (2 * m + 1) w) := by
  dsimp only [fastNonSkewList]
  rw [nonSkewCount_eq_card]
  have hl1 : (w.take m).reverse.length = m := by simp [hlen]; omega
  have hl2 : (w.drop (m + 1)).length = m := by simp [hlen]; omega
  rw [skewMismatchAux_eq_card true _ _ (by omega)]
  let e : Fin (w.take m).reverse.length ≃ Fin m := finCongr hl1
  rw [← Finset.card_map e.toEmbedding]
  congr 1
  ext j
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hj1 : m + (i.1 + 1) < w.length := by omega
    have hj2 : m - (i.1 + 1) < w.length := by omega
    have hev : (e i).1 = i.1 := rfl
    have hr : (w.drop (m + 1))[i.1]'(by omega) = w[m + (i.1 + 1)]'hj1 := by
      rw [List.getElem_drop]; congr 1; omega
    have hl : (w.take m).reverse[i.1]'i.2 = w[m - (i.1 + 1)]'hj2 := by
      rw [List.getElem_reverse, List.getElem_take]
      congr 1; simp [List.length_take, hlen]; omega
    simp only [boolListToSeqN, hev, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1,
      List.getElem?_eq_getElem hj2, Option.getD_some]
    simpa only [hr, hl, ↓reduceIte] using hi
  · intro hj
    refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
    have hval : (e.symm j).1 = j.1 := rfl
    have hj1 : m + (j.1 + 1) < w.length := by omega
    have hj2 : m - (j.1 + 1) < w.length := by omega
    have hr : (w.drop (m + 1))[(e.symm j).1]'(by omega) = w[m + (j.1 + 1)]'hj1 := by
      rw [List.getElem_drop]; congr 1; omega
    have hl : (w.take m).reverse[(e.symm j).1]'(e.symm j).2 = w[m - (j.1 + 1)]'hj2 := by
      rw [List.getElem_reverse, List.getElem_take]
      congr 1; simp [List.length_take, hlen]; omega
    simp only [boolListToSeqN, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1,
      List.getElem?_eq_getElem hj2, Option.getD_some] at hj
    rw [hr, hl]
    simpa only [hval, ↓reduceIte] using hj

private lemma boolListToSeqN_rotate {n : ℕ} {bs : List Bool} (hlen : bs.length = n) (r : ℕ) :
    boolListToSeqN n (bs.rotate r) = seqRot (boolListToSeqN n bs) r := by
  ext k
  have hk : k.1 < (bs.rotate r).length := by rw [List.length_rotate]; omega
  have hkm : (k.1 + r) % n < bs.length := by
    have : 0 < n := by have := k.2; omega
    have := Nat.mod_lt (k.1 + r) this
    omega
  rw [seqRot_apply]
  simp only [boolListToSeqN, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
    List.getElem?_eq_getElem hkm, Option.getD_some]
  congr 1
  rw [List.getElem_rotate]
  congr 1
  simp [hlen]

private lemma allOddSkewGeLoop_sound (m bound : ℕ) (bs : List Bool) :
    ∀ steps, allOddSkewGeLoop m bound bs steps = true →
      ∀ r < steps, bound ≤ fastNonSkewList m (fastRot bs r) := by
  intro steps
  induction steps with
  | zero => intro _ _ hr; omega
  | succ s ih =>
    intro hok r hr
    simp only [allOddSkewGeLoop, Bool.and_eq_true, Nat.ble_eq] at hok
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · exact ih hok.2 r hlt
    · exact hok.1

/-- Sound lower bound for `oddSkewDeviation` via `allOddSkewGe`. -/
theorem oddSkewDeviation_ge_of_allOddSkewGe {m bound : ℕ} {bs : List Bool}
    (hlen : bs.length = 2 * m + 1) (hge : allOddSkewGe m bound bs = true) :
    bound ≤ oddSkewDeviation (boolListToSeqN (2 * m + 1) bs) := by
  rw [le_oddSkewDeviation_iff]
  intro r
  have h1 := allOddSkewGeLoop_sound m bound bs (2 * m + 1) hge r.1 r.2
  rw [fastRot_eq_rotate (by omega),
    fastNonSkewList_eq_nonSkewCount (by rw [List.length_rotate]; exact hlen),
    boolListToSeqN_rotate hlen] at h1
  exact h1

/-- Kernel certification theorem for odd-length rotational skew-symmetry deviation
$d_{\mathrm{odd}}(S)$: combines `allOddSkewGe` (lower bound over all rotations) with one
witness rotation `r₀` (upper bound). -/
theorem oddSkewDeviation_eq_of_cert {m d r₀ : ℕ} {bs : List Bool}
    (hlen : bs.length = 2 * m + 1) (hr₀ : r₀ < 2 * m + 1)
    (hge : allOddSkewGe m d bs = true)
    (hwit : fastNonSkewList m (fastRot bs r₀) = d) :
    oddSkewDeviation (boolListToSeqN (2 * m + 1) bs) = d := by
  apply le_antisymm
  · rw [← hwit, fastRot_eq_rotate (by omega),
      fastNonSkewList_eq_nonSkewCount (by rw [List.length_rotate]; exact hlen),
      boolListToSeqN_rotate hlen]
    exact oddSkewDeviation_le _ ⟨r₀, hr₀⟩
  · exact oddSkewDeviation_ge_of_allOddSkewGe hlen hge

/-! ### 4. Verified $O(N^2)$ Even-Length Prefix–Suffix Deviation Checker -/

/-- Pairwise skew-symmetry mismatch flags (boolean list of length `min ls.length rs.length`). -/
@[expose] def skewFlagList : Bool → List Bool → List Bool → List Bool
  | _, [], _ => []
  | _, _, [] => []
  | oddStep, l :: ls, r :: rs =>
    (if oddStep then l == r else l != r) :: skewFlagList (!oddStep) ls rs

/-- Simultaneous $O(m)$ prefix–suffix verifier for both left and right deletion halves of an
even-length rotation: verifies `countB = cB` and that `bound ≤ curA` and `bound ≤ curAp` hold
at every split point $0 \le t \le k$, evaluating `Nat.ble` only on strict decrements. -/
@[expose] def scanWordAux (bound : ℕ) :
    ℕ → Bool → List Bool → List Bool → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, cB, cntB, _, _ => Nat.beq cntB cB
  | k + 1, oddStep, l0 :: l1 :: ls, r0 :: r1 :: rs, cB, cntB, curA, curAp =>
    let fB := if oddStep then l1 == r1 else l1 != r1
    let fA := if oddStep then l0 == r1 else l0 != r1
    let fAp := if oddStep then l1 == r0 else l1 != r0
    let curA' := match fA, fB with
      | true, false => curA + 1
      | false, true => curA - 1
      | _, _ => curA
    let curAp' := match fAp, fB with
      | true, false => curAp + 1
      | false, true => curAp - 1
      | _, _ => curAp
    let okA := match fA, fB with | false, true => Nat.ble bound curA' | _, _ => true
    let okAp := match fAp, fB with | false, true => Nat.ble bound curAp' | _, _ => true
    okA && okAp &&
    scanWordAux bound k (!oddStep) (l1 :: ls) (r1 :: rs) cB
      (if fB then cntB + 1 else cntB) curA' curAp'
  | _, _, _, _, _, _, _, _ => false

/-- Check `bound ≤ nonSkewCount (seqDel w d)` for all $d \in \{0, \dots, 2m + 1\}$ in one
$O(m)$ pass given the literal count `cB` of mismatch flags in `flagsB`. -/
@[expose] def scanWord (m bound cB : ℕ) (left right : List Bool) : Bool :=
  Nat.ble bound cB && scanWordAux bound m true left right cB 0 cB cB

/-- $O(1)$-step sliding-window loop over cyclic rotations using `left' = r0 :: left` and
`right' = rs` (zero per-rotation `take`, `drop`, or `reverse`). -/
@[expose] def scanAllEvenLoop (m bound : ℕ) : List ℕ → List Bool → List Bool → Bool
  | [], _, _ => true
  | c :: cs, left, r0 :: rs =>
    scanWord m bound c left (r0 :: rs) && scanAllEvenLoop m bound cs (r0 :: left) rs
  | _ :: _, _, [] => false

/-- Fast $O(N^2)$ sliding-window lower-bound checker for `evenDelSkewDeviation` given the list
`cs` of per-rotation baseline mismatch counts (`cs.length = 2 * m + 2`). -/
@[expose] def scanAllEven (m bound : ℕ) (cs : List ℕ) (bs : List Bool) : Bool :=
  scanAllEvenLoop m bound cs (bs.take (m + 1)).reverse (bs.drop (m + 1) ++ bs ++ bs)

private lemma length_skewFlagList (oddStep : Bool) (ls rs : List Bool) :
    (skewFlagList oddStep ls rs).length = min ls.length rs.length := by
  induction ls generalizing oddStep rs with
  | nil => simp [skewFlagList]
  | cons l ls ih =>
    cases rs with
    | nil => simp [skewFlagList]
    | cons r rs =>
      simp only [skewFlagList, List.length_cons, ih]
      omega

private lemma skewFlagList_take_left (oddStep : Bool) (ls rs : List Bool) {k : ℕ}
    (hk : rs.length ≤ k) :
    skewFlagList oddStep (ls.take k) rs = skewFlagList oddStep ls rs := by
  induction ls generalizing oddStep rs k with
  | nil => simp [skewFlagList]
  | cons l ls ih =>
    cases rs with
    | nil => cases k <;> simp [skewFlagList]
    | cons r rs =>
      cases k with
      | zero => simp at hk
      | succ k' =>
        simp only [List.take_succ_cons, skewFlagList]
        congr 1
        exact ih (!oddStep) rs (by simp at hk; omega)

private lemma skewFlagList_take_right (oddStep : Bool) (ls rs : List Bool) {k : ℕ}
    (hk : ls.length ≤ k) :
    skewFlagList oddStep ls (rs.take k) = skewFlagList oddStep ls rs := by
  induction ls generalizing oddStep rs k with
  | nil => simp [skewFlagList]
  | cons l ls ih =>
    cases rs with
    | nil => simp [skewFlagList]
    | cons r rs =>
      cases k with
      | zero => simp at hk
      | succ k' =>
        simp only [List.take_succ_cons, skewFlagList]
        congr 1
        exact ih (!oddStep) rs (by simp at hk; omega)

private lemma getElem_skewFlagList (oddStep : Bool) (ls rs : List Bool) (j : ℕ)
    (hj : j < (skewFlagList oddStep ls rs).length) :
    (skewFlagList oddStep ls rs)[j]'hj =
      decide (boolToSpin (rs[j]'(by rw [length_skewFlagList] at hj; omega)) ≠
        (-1 : ℤ) ^ (j + if oddStep then 1 else 0) *
          boolToSpin (ls[j]'(by rw [length_skewFlagList] at hj; omega))) := by
  induction ls generalizing oddStep rs j with
  | nil => simp [skewFlagList] at hj
  | cons l ls ih =>
    cases rs with
    | nil => simp [skewFlagList] at hj
    | cons r rs =>
      cases j with
      | zero =>
        simp only [skewFlagList, List.getElem_cons_zero]
        cases oddStep <;> cases l <;> cases r <;> rfl
      | succ j' =>
        simp only [skewFlagList, List.getElem_cons_succ]
        have hj' : j' < (skewFlagList (!oddStep) ls rs).length := by
          simp only [skewFlagList, List.length_cons] at hj; omega
        rw [ih (!oddStep) rs j' hj']
        congr 1
        have hpar : (-1 : ℤ) ^ (j' + if !oddStep then 1 else 0) =
            (-1 : ℤ) ^ (j' + 1 + if oddStep then 1 else 0) := by
          cases oddStep
          · simp
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, add_zero]
            rw [add_assoc, pow_add]; norm_num
        rw [hpar]

private lemma scanWordAux_countB (bound : ℕ) :
    ∀ (k : ℕ) (oddStep : Bool) (left right : List Bool) (cB cntB curA curAp : ℕ),
      scanWordAux bound k oddStep left right cB cntB curA curAp = true →
      cntB + (skewFlagList oddStep (left.tail.take k) (right.tail.take k)).count true = cB := by
  intro k
  induction k with
  | zero =>
    intro oddStep left right cB cntB curA curAp hok
    simp only [scanWordAux, Nat.beq_eq] at hok
    simpa [skewFlagList] using hok
  | succ k ih =>
    intro oddStep left right cB cntB curA curAp hok
    match left, right with
    | l0 :: l1 :: ls, r0 :: r1 :: rs =>
      simp only [scanWordAux, Bool.and_eq_true] at hok
      have hrec := ih (!oddStep) (l1 :: ls) (r1 :: rs) cB _ _ _ hok.2
      simp only [List.tail_cons, List.take_succ_cons, skewFlagList]
      cases hf : (if oddStep then l1 == r1 else l1 != r1) <;>
        simp [hf] at hrec ⊢ <;> omega
    | [], _ => change false = true at hok; cases hok
    | [_], _ => change false = true at hok; cases hok
    | _ :: _ :: _, [] => change false = true at hok; cases hok
    | _ :: _ :: _, [_] => change false = true at hok; cases hok

private lemma scanWordAux_sound (bound : ℕ) :
    ∀ (k : ℕ) (oddStep : Bool) (left right : List Bool) (cB cntB preA preAp : ℕ),
      bound ≤ preA + (skewFlagList oddStep (left.tail.take k) (right.tail.take k)).count true →
      bound ≤ preAp + (skewFlagList oddStep (left.tail.take k) (right.tail.take k)).count true →
      scanWordAux bound k oddStep left right cB cntB
        (preA + (skewFlagList oddStep (left.tail.take k) (right.tail.take k)).count true)
        (preAp + (skewFlagList oddStep (left.tail.take k) (right.tail.take k)).count true) = true →
      (∀ t ≤ k, bound ≤ preA +
          ((skewFlagList oddStep (left.take k) (right.tail.take k)).take t).count true +
          ((skewFlagList oddStep (left.tail.take k) (right.tail.take k)).drop t).count true) ∧
      (∀ t ≤ k, bound ≤ preAp +
          ((skewFlagList oddStep (left.tail.take k) (right.take k)).take t).count true +
          ((skewFlagList oddStep (left.tail.take k) (right.tail.take k)).drop t).count true) := by
  intro k
  induction k with
  | zero =>
    intro oddStep left right cB cntB preA preAp hA hAp _
    constructor
    · intro t ht
      have ht0 : t = 0 := by omega
      subst ht0
      simpa [skewFlagList] using hA
    · intro t ht
      have ht0 : t = 0 := by omega
      subst ht0
      simpa [skewFlagList] using hAp
  | succ k ih =>
    intro oddStep left right cB cntB preA preAp hA hAp hok
    match left, right with
    | l0 :: l1 :: ls, r0 :: r1 :: rs =>
      have hflB : skewFlagList oddStep ((l0 :: l1 :: ls).tail.take (k + 1))
          ((r0 :: r1 :: rs).tail.take (k + 1)) =
          (if oddStep then l1 == r1 else l1 != r1) ::
            skewFlagList (!oddStep) (ls.take k) (rs.take k) := rfl
      have hflA : skewFlagList oddStep ((l0 :: l1 :: ls).take (k + 1))
          ((r0 :: r1 :: rs).tail.take (k + 1)) =
          (if oddStep then l0 == r1 else l0 != r1) ::
            skewFlagList (!oddStep) ((l1 :: ls).take k) (rs.take k) := rfl
      have hflAp : skewFlagList oddStep ((l0 :: l1 :: ls).tail.take (k + 1))
          ((r0 :: r1 :: rs).take (k + 1)) =
          (if oddStep then l1 == r0 else l1 != r0) ::
            skewFlagList (!oddStep) (ls.take k) ((r1 :: rs).take k) := rfl
      rw [hflB] at hA hAp hok
      simp only [scanWordAux, Bool.and_eq_true] at hok
      rcases hok with ⟨⟨hokA, hokAp⟩, hnext⟩
      set flagsB' := skewFlagList (!oddStep) (ls.take k) (rs.take k)
      set flagsA' := skewFlagList (!oddStep) ((l1 :: ls).take k) (rs.take k)
      set flagsAp' := skewFlagList (!oddStep) (ls.take k) ((r1 :: rs).take k)
      rw [hflB, hflA, hflAp]
      generalize (if oddStep then l1 == r1 else l1 != r1) = fB at hA hAp hokA hokAp hnext ⊢
      generalize (if oddStep then l0 == r1 else l0 != r1) = fA at hokA hnext ⊢
      generalize (if oddStep then l1 == r0 else l1 != r0) = fAp at hokAp hnext ⊢
      have hA' : bound ≤ (if fA then preA + 1 else preA) + flagsB'.count true := by
        cases fA <;> cases fB <;> simp [Nat.ble_eq] at hA hokA ⊢ <;> omega
      have hAp' : bound ≤ (if fAp then preAp + 1 else preAp) + flagsB'.count true := by
        cases fAp <;> cases fB <;> simp [Nat.ble_eq] at hAp hokAp ⊢ <;> omega
      have hnext' : scanWordAux bound k (!oddStep) (l1 :: ls) (r1 :: rs) cB
          (if fB then cntB + 1 else cntB)
          ((if fA then preA + 1 else preA) + flagsB'.count true)
          ((if fAp then preAp + 1 else preAp) + flagsB'.count true) = true := by
        cases fB <;> cases fA <;> cases fAp <;>
          (convert hnext using 2 <;> simp <;> omega)
      have hrec := ih (!oddStep) (l1 :: ls) (r1 :: rs) cB (if fB then cntB + 1 else cntB)
        (if fA then preA + 1 else preA) (if fAp then preAp + 1 else preAp) hA' hAp' hnext'
      constructor
      · intro t ht
        cases t with
        | zero => simpa using hA
        | succ t' =>
          have h1 := hrec.1 t' (by omega)
          have htake : ((fA :: flagsA').take (t' + 1)).count true =
              (if fA then 1 else 0) + (flagsA'.take t').count true := by
            cases fA <;> simp; omega
          have hdrop : (fB :: flagsB').drop (t' + 1) = flagsB'.drop t' := rfl
          rw [htake, hdrop]
          change bound ≤ (if fA then preA + 1 else preA) +
            (flagsA'.take t').count true + (flagsB'.drop t').count true at h1
          cases fA <;> simp at h1 ⊢ <;> omega
      · intro t ht
        cases t with
        | zero => simpa using hAp
        | succ t' =>
          have h1 := hrec.2 t' (by omega)
          have htake : ((fAp :: flagsAp').take (t' + 1)).count true =
              (if fAp then 1 else 0) + (flagsAp'.take t').count true := by
            cases fAp <;> simp; omega
          have hdrop : (fB :: flagsB').drop (t' + 1) = flagsB'.drop t' := rfl
          rw [htake, hdrop]
          change bound ≤ (if fAp then preAp + 1 else preAp) +
            (flagsAp'.take t').count true + (flagsB'.drop t').count true at h1
          cases fAp <;> simp at h1 ⊢ <;> omega
    | [], _ => change false = true at hok; cases hok
    | [_], _ => change false = true at hok; cases hok
    | _ :: _ :: _, [] => change false = true at hok; cases hok
    | _ :: _ :: _, [_] => change false = true at hok; cases hok

private lemma count_true_eq_card_filter (l : List Bool) :
    l.count true = (Finset.univ.filter (fun j : Fin l.length ↦ l[j.1]'j.2 = true)).card := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [Finset.card_filter]
    have hsum :
        (∑ j : Fin (a :: tl).length, if (a :: tl)[j.1]'j.2 = true then 1 else 0) =
          (if a = true then 1 else 0) +
            ∑ j : Fin tl.length, if tl[j.1]'j.2 = true then 1 else 0 := by
      exact Fin.sum_univ_succ (n := tl.length)
        (fun j : Fin (tl.length + 1) ↦ if (a :: tl)[j.1]'j.2 = true then 1 else 0)
    rw [hsum, ← Finset.card_filter, ← ih]
    cases a
    · simp
    · simp; omega

private lemma count_take_add_drop_eq_card {m : ℕ} (as bs : List Bool)
    (ha : as.length = m) (hb : bs.length = m) (t : ℕ) (ht : t ≤ m) :
    (as.take t).count true + (bs.drop t).count true =
      (Finset.univ.filter (fun j : Fin m ↦
        (if j.1 < t then as[j.1]'(by omega) else bs[j.1]'(by omega)) = true)).card := by
  have htake_len : (as.take t).length = t := by rw [List.length_take]; omega
  have hdrop_len : (bs.drop t).length = m - t := by rw [List.length_drop]; omega
  have h1 : (as.take t).count true =
      (Finset.univ.filter (fun j : Fin m ↦ j.1 < t ∧ as[j.1]'(by omega) = true)).card := by
    rw [count_true_eq_card_filter]
    refine Finset.card_bij (fun j _ ↦ ⟨j.1, by have := j.2; omega⟩) ?_ ?_ ?_
    · intro j hj
      have hjf := (Finset.mem_filter.mp hj).2
      have hlt : j.1 < t := by have := j.2; omega
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hlt, by simpa [List.getElem_take] using hjf⟩
    · intro j₁ _ j₂ _ heq
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro j hj
      have hjf := (Finset.mem_filter.mp hj).2
      refine ⟨⟨j.1, by omega⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_take]
      exact hjf.2
  have h2 : (bs.drop t).count true =
      (Finset.univ.filter (fun j : Fin m ↦ ¬(j.1 < t) ∧ bs[j.1]'(by omega) = true)).card := by
    rw [count_true_eq_card_filter]
    refine Finset.card_bij (fun j _ ↦ ⟨t + j.1, by have := j.2; omega⟩) ?_ ?_ ?_
    · intro j hj
      have hjf := (Finset.mem_filter.mp hj).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, by simpa [List.getElem_drop] using hjf⟩
    · intro j₁ _ j₂ _ heq
      have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega)
    · intro j hj
      have hjf := (Finset.mem_filter.mp hj).2
      refine ⟨⟨j.1 - t, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_drop]
      have hidx : t + (j.1 - t) = j.1 := by omega
      simpa only [hidx] using hjf.2
  rw [h1, h2, ← Finset.card_union_of_disjoint]
  · congr 1
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hj : j.1 < t <;> simp [hj]
  · rw [Finset.disjoint_filter]
    intro j _ hlt hnot
    exact hnot.1 hlt.1

private lemma scanWord_sound {m bound cB : ℕ} {w left right : List Bool}
    (hlen : w.length = 2 * m + 2)
    (hL : left.take (m + 1) = (w.take (m + 1)).reverse)
    (hR : right.take (m + 1) = w.drop (m + 1))
    (hok : scanWord m bound cB left right = true) (d : Fin (2 * m + 2)) :
    bound ≤ nonSkewCount (seqDel (boolListToSeqN (2 * m + 2) w) d) := by
  let leftA := (w.take (m + 1)).reverse
  let leftB := leftA.tail
  let rightAp := w.drop (m + 1)
  let rightA := rightAp.tail
  let flagsB := skewFlagList true leftB rightA
  let flagsA := skewFlagList true leftA rightA
  let flagsAp := skewFlagList true leftB rightAp
  have hlA : leftA.length = m + 1 := by simp [leftA, hlen]; omega
  have hlB : leftB.length = m := by simp [leftB, hlA]
  have hrAp : rightAp.length = m + 1 := by simp [rightAp, hlen]; omega
  have hrA : rightA.length = m := by simp [rightA, hrAp]
  have hflB : flagsB.length = m := by rw [length_skewFlagList, hlB, hrA, min_self]
  have hflA : flagsA.length = m := by rw [length_skewFlagList, hlA, hrA]; omega
  have hflAp : flagsAp.length = m := by rw [length_skewFlagList, hlB, hrAp]; omega
  have getLeftA : ∀ j (hj : j < m + 1), leftA[j]'(by omega) = w[m - j]'(by omega) := by
    intro j hj
    simp only [leftA, List.getElem_reverse, List.getElem_take]
    congr 1; simp [List.length_take, hlen]; omega
  have getLeftB : ∀ j (hj : j < m), leftB[j]'(by omega) = w[m - (j + 1)]'(by omega) := by
    intro j hj
    have htail : leftB[j]'(by omega) = leftA[j + 1]'(by omega) :=
      List.getElem_tail (by rw [List.length_tail]; omega)
    rw [htail, getLeftA (j + 1) (by omega)]
  have getRightAp : ∀ j (hj : j < m + 1), rightAp[j]'(by omega) = w[m + 1 + j]'(by omega) := by
    intro j hj
    simp only [rightAp, List.getElem_drop]
  have getRightA : ∀ j (hj : j < m), rightA[j]'(by omega) = w[m + 2 + j]'(by omega) := by
    intro j hj
    have htail : rightA[j]'(by omega) = rightAp[j + 1]'(by omega) :=
      List.getElem_tail (by rw [List.length_tail]; omega)
    rw [htail, getRightAp (j + 1) (by omega)]
    congr 1; omega
  have hleft_del : ∀ t (ht : t ≤ m),
      (flagsA.take t).count true + (flagsB.drop t).count true =
        nonSkewCount (seqDel (boolListToSeqN (2 * m + 2) w) ⟨m - t, by omega⟩) := by
    intro t ht
    rw [count_take_add_drop_eq_card flagsA flagsB hflA hflB t ht, nonSkewCount_eq_card]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hR' : ¬(m + (j.1 + 1) < m - t) := by omega
    have hjR : m + (j.1 + 1) + 1 < w.length := by omega
    have hidxR : m + 2 + j.1 = m + (j.1 + 1) + 1 := by omega
    by_cases hjt : j.1 < t
    · have hL' : ¬(m - (j.1 + 1) < m - t) := by omega
      have hjL : m - (j.1 + 1) + 1 < w.length := by omega
      have hidxL : m - j.1 = m - (j.1 + 1) + 1 := by omega
      simp only [hjt, ↓reduceIte, flagsA, getElem_skewFlagList, getLeftA j.1 (by omega),
        getRightA j.1 j.2, decide_eq_true_eq, seqDel_apply, hR', hL', boolListToSeqN,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjR, List.getElem?_eq_getElem hjL,
        Option.getD_some, hidxR, hidxL]
    · have hL' : m - (j.1 + 1) < m - t := by omega
      have hjL : m - (j.1 + 1) < w.length := by omega
      simp only [hjt, ↓reduceIte, flagsB, getElem_skewFlagList, getLeftB j.1 j.2,
        getRightA j.1 j.2, decide_eq_true_eq, seqDel_apply, hR', hL', boolListToSeqN,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjR, List.getElem?_eq_getElem hjL,
        Option.getD_some, hidxR]
  have hright_del : ∀ t (ht : t ≤ m),
      (flagsAp.take t).count true + (flagsB.drop t).count true =
        nonSkewCount (seqDel (boolListToSeqN (2 * m + 2) w) ⟨m + 1 + t, by omega⟩) := by
    intro t ht
    rw [count_take_add_drop_eq_card flagsAp flagsB hflAp hflB t ht, nonSkewCount_eq_card]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hL' : m - (j.1 + 1) < m + 1 + t := by omega
    have hjL : m - (j.1 + 1) < w.length := by omega
    by_cases hjt : j.1 < t
    · have hR' : m + (j.1 + 1) < m + 1 + t := by omega
      have hjR : m + (j.1 + 1) < w.length := by omega
      have hidxR : m + 1 + j.1 = m + (j.1 + 1) := by omega
      simp only [hjt, ↓reduceIte, flagsAp, getElem_skewFlagList, getLeftB j.1 j.2,
        getRightAp j.1 (by omega), decide_eq_true_eq, seqDel_apply, hR', hL', boolListToSeqN,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjR, List.getElem?_eq_getElem hjL,
        Option.getD_some, hidxR]
    · have hR' : ¬(m + (j.1 + 1) < m + 1 + t) := by omega
      have hjR : m + (j.1 + 1) + 1 < w.length := by omega
      have hidxR : m + 2 + j.1 = m + (j.1 + 1) + 1 := by omega
      simp only [hjt, ↓reduceIte, flagsB, getElem_skewFlagList, getLeftB j.1 j.2,
        getRightA j.1 j.2, decide_eq_true_eq, seqDel_apply, hR', hL', boolListToSeqN,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjR, List.getElem?_eq_getElem hjL,
        Option.getD_some, hidxR]
  have hleftTail : left.tail.take m = leftB := by
    have h1 : (left.take (m + 1)).tail = left.tail.take m := by
      cases left with
      | nil => simp
      | cons a tl => simp
    rw [← h1, hL]
  have hrightTail : right.tail.take m = rightA := by
    have h1 : (right.take (m + 1)).tail = right.tail.take m := by
      cases right with
      | nil => simp
      | cons a tl => simp
    rw [← h1, hR]
  have hleftTake : left.take m = leftA.take m := by
    dsimp only [leftA]
    rw [← hL, List.take_take, min_eq_left (by omega)]
  have hrightTake : right.take m = rightAp.take m := by
    dsimp only [rightAp]
    rw [← hR, List.take_take, min_eq_left (by omega)]
  have heqB : skewFlagList true (left.tail.take m) (right.tail.take m) = flagsB := by
    rw [hleftTail, hrightTail]
  have heqA : skewFlagList true (left.take m) (right.tail.take m) = flagsA := by
    rw [hleftTake, hrightTail]
    exact skewFlagList_take_left true leftA rightA (by omega)
  have heqAp : skewFlagList true (left.tail.take m) (right.take m) = flagsAp := by
    rw [hleftTail, hrightTake]
    exact skewFlagList_take_right true leftB rightAp (by omega)
  simp only [scanWord, Bool.and_eq_true, Nat.ble_eq] at hok
  have hcB := scanWordAux_countB bound m true left right cB 0 cB cB hok.2
  rw [zero_add, heqB] at hcB
  have hspec := scanWordAux_sound bound m true left right cB 0 0 0
    (by rw [zero_add, heqB, hcB]; exact hok.1)
    (by rw [zero_add, heqB, hcB]; exact hok.1)
    (by rw [zero_add, heqB, hcB]; exact hok.2)
  rw [heqB, heqA, heqAp] at hspec
  by_cases hd : d.1 ≤ m
  · have h1 := hspec.1 (m - d.1) (by omega)
    rw [zero_add, hleft_del (m - d.1) (by omega)] at h1
    have hfin : (⟨m - (m - d.1), by omega⟩ : Fin (2 * m + 2)) = d := Fin.ext (by dsimp; omega)
    rwa [hfin] at h1
  · have h1 := hspec.2 (d.1 - (m + 1)) (by omega)
    rw [zero_add, hright_del (d.1 - (m + 1)) (by omega)] at h1
    have hfin : (⟨m + 1 + (d.1 - (m + 1)), by omega⟩ : Fin (2 * m + 2)) = d :=
      Fin.ext (by dsimp; omega)
    rwa [hfin] at h1

private lemma scanAllEvenLoop_sound {m bound : ℕ} {bs : List Bool}
    (hlen : bs.length = 2 * m + 2) :
    ∀ (cs : List ℕ) (r : ℕ) (left right : List Bool)
      (hlenL : m + 1 ≤ left.length),
      cs.length + m ≤ right.length →
      (∀ j (hj : j < m + 1),
        left[j]'(by omega) =
          bs[(r + m + (2 * m + 2) - j) % (2 * m + 2)]'(by
            have := Nat.mod_lt (r + m + (2 * m + 2) - j) (by omega : 0 < 2 * m + 2); omega)) →
      (∀ j (hj : j < right.length),
        right[j]'hj =
          bs[(r + m + 1 + j) % (2 * m + 2)]'(by
            have := Nat.mod_lt (r + m + 1 + j) (by omega : 0 < 2 * m + 2); omega)) →
      scanAllEvenLoop m bound cs left right = true →
      ∀ k < cs.length, ∀ d : Fin (2 * m + 2),
        bound ≤ nonSkewCount (seqDel (boolListToSeqN (2 * m + 2) (bs.rotate (r + k))) d) := by
  intro cs
  induction cs with
  | nil => intro _ _ _ _ _ _ _ _ _ hk; simp at hk
  | cons c cs ih =>
    intro r left right hlenL hlenR hgetL hgetR hok k hk d
    cases right with
    | nil => simp at hlenR
    | cons r0 rs =>
      simp only [scanAllEvenLoop, Bool.and_eq_true] at hok
      cases k with
      | zero =>
        rw [add_zero]
        have hrot_len : (bs.rotate r).length = 2 * m + 2 := by rw [List.length_rotate]; exact hlen
        have hL_eq : left.take (m + 1) = ((bs.rotate r).take (m + 1)).reverse := by
          apply List.ext_getElem
          · simp [List.length_take, hrot_len]; omega
          · intro j hj1 hj2
            have hj : j < m + 1 := by simp only [List.length_take] at hj1; omega
            rw [List.getElem_take, hgetL j hj, List.getElem_reverse, List.getElem_take,
              List.getElem_rotate]
            congr 1
            have hlt_len : ((bs.rotate r).take (m + 1)).length = m + 1 := by
              rw [List.length_take, hrot_len]; omega
            rw [hlt_len, hlen]
            have hnum : r + m + (2 * m + 2) - j = (m + 1 - 1 - j + r) + (2 * m + 2) := by omega
            rw [hnum, Nat.add_mod_right]
        have hR_eq : (r0 :: rs).take (m + 1) = (bs.rotate r).drop (m + 1) := by
          apply List.ext_getElem
          · simp only [List.length_cons] at hlenR
            simp [List.length_take, List.length_drop, hrot_len]; omega
          · intro j hj1 hj2
            have hj : j < m + 1 := by simp only [List.length_take] at hj1; omega
            rw [List.getElem_take, hgetR j (by simp only [List.length_cons] at hlenR ⊢; omega),
              List.getElem_drop, List.getElem_rotate]
            congr 1
            rw [hlen]
            have hnum : r + m + 1 + j = m + 1 + j + r := by omega
            rw [hnum]
        exact scanWord_sound hrot_len hL_eq hR_eq hok.1 d
      | succ k' =>
        have hidx : r + (k' + 1) = (r + 1) + k' := by omega
        rw [hidx]
        refine ih (r + 1) (r0 :: left) rs (by simp; omega)
          (by simp only [List.length_cons] at hlenR ⊢; omega) ?_ ?_ hok.2 k'
          (by simp only [List.length_cons] at hk; omega) d
        · intro j hj
          cases j with
          | zero =>
            have h0 := hgetR 0 (by simp)
            simp only [List.getElem_cons_zero] at h0 ⊢
            rw [h0]
            congr 1
            have hnum : r + 1 + m + (2 * m + 2) - 0 = (r + m + 1 + 0) + (2 * m + 2) := by omega
            rw [hnum, Nat.add_mod_right]
          | succ j' =>
            simp only [List.getElem_cons_succ]
            rw [hgetL j' (by omega)]
            congr 1
            have hnum : r + m + (2 * m + 2) - j' = r + 1 + m + (2 * m + 2) - (j' + 1) := by omega
            rw [hnum]
        · intro j hj
          have h1 := hgetR (j + 1) (by simp only [List.length_cons]; omega)
          simp only [List.getElem_cons_succ] at h1
          rw [h1]
          congr 1
          have hnum : r + m + 1 + (j + 1) = r + 1 + m + 1 + j := by omega
          rw [hnum]

/-- Sound lower bound for `evenDelSkewDeviation` via the $O(1)$-step sliding-window checker
`scanAllEven`. -/
theorem evenDelSkewDeviation_ge_of_scanAllEven {m bound : ℕ} {cs : List ℕ} {bs : List Bool}
    (hlen : bs.length = 2 * m + 2) (hcs : cs.length = 2 * m + 2)
    (hge : scanAllEven m bound cs bs = true) :
    bound ≤ evenDelSkewDeviation (boolListToSeqN (2 * m + 2) bs) := by
  have hloop := scanAllEvenLoop_sound hlen cs 0
    (bs.take (m + 1)).reverse (bs.drop (m + 1) ++ bs ++ bs)
    (by simp [hlen]; omega)
    (by simp [hlen, hcs]; omega)
    (by
      intro j hj
      rw [List.getElem_reverse, List.getElem_take]
      congr 1
      have hlenT : (bs.take (m + 1)).length = m + 1 := by rw [List.length_take, hlen]; omega
      rw [hlenT]
      have hnum : 0 + m + (2 * m + 2) - j = (m + 1 - 1 - j) + (2 * m + 2) := by omega
      rw [hnum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
    (by
      intro j hj
      have hlenD : (bs.drop (m + 1)).length = m + 1 := by rw [List.length_drop, hlen]; omega
      by_cases h1 : j < m + 1
      · have hlt1 : j < (bs.drop (m + 1) ++ bs).length := by simp [hlenD, hlen]; omega
        rw [List.getElem_append_left hlt1, List.getElem_append_left (by omega), List.getElem_drop]
        congr 1
        have hnum : 0 + m + 1 + j = m + 1 + j := by omega
        rw [hnum, Nat.mod_eq_of_lt (by omega)]
      · by_cases h2 : j < 3 * m + 3
        · have hlt1 : j < (bs.drop (m + 1) ++ bs).length := by simp [hlenD, hlen]; omega
          rw [List.getElem_append_left hlt1, List.getElem_append_right (by omega)]
          congr 1
          rw [hlenD]
          have hnum : 0 + m + 1 + j = (j - (m + 1)) + (2 * m + 2) := by omega
          rw [hnum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · have hge1 : (bs.drop (m + 1) ++ bs).length ≤ j := by simp [hlenD, hlen]; omega
          rw [List.getElem_append_right hge1]
          congr 1
          have hlen12 : (bs.drop (m + 1) ++ bs).length = 3 * m + 3 := by simp [hlenD, hlen]; omega
          rw [hlen12]
          have hj_lt : j < 5 * m + 5 := by simp [hlenD, hlen] at hj; omega
          have hnum : 0 + m + 1 + j = (j - (3 * m + 3)) + 2 * (2 * m + 2) := by omega
          rw [hnum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)])
    hge
  rw [le_evenDelSkewDeviation_iff]
  intro r d
  have h1 := hloop r.1 (by omega) d
  rw [zero_add, boolListToSeqN_rotate hlen] at h1
  exact h1

/-- Kernel certification theorem for the even-length deletion branch $d_{\mathrm{del}}(S)$:
combines `scanAllEven` (lower bound over all rotations and deletions) with a single
witness `(r₀, i₀)` (upper bound). -/
theorem evenDelSkewDeviation_eq_of_cert {m d r₀ i₀ : ℕ} {cs : List ℕ} {bs : List Bool}
    (hlen : bs.length = 2 * m + 2) (hcs : cs.length = 2 * m + 2)
    (hr₀ : r₀ < 2 * m + 2) (hi₀ : i₀ < 2 * m + 2)
    (hge : scanAllEven m d cs bs = true)
    (hwit : fastNonSkewList m (listDelAt i₀ (fastRot bs r₀)) = d) :
    evenDelSkewDeviation (boolListToSeqN (2 * m + 2) bs) = d := by
  apply le_antisymm
  · have hrot_len : (fastRot bs r₀).length = 2 * m + 2 := by
      rw [fastRot_eq_rotate (by omega), List.length_rotate]; exact hlen
    have hdel_len : (listDelAt i₀ (fastRot bs r₀)).length = 2 * m + 1 := by
      rw [length_listDelAt (by omega)]; omega
    rw [← hwit, fastNonSkewList_eq_nonSkewCount hdel_len,
      boolListToSeqN_listDelAt hrot_len hi₀, fastRot_eq_rotate (by omega),
      boolListToSeqN_rotate hlen]
    exact evenDelSkewDeviation_le _ ⟨r₀, hr₀⟩ ⟨i₀, hi₀⟩
  · exact evenDelSkewDeviation_ge_of_scanAllEven hlen hcs hge

/-- Kernel certification theorem for full Eq. (9) `evenSkewDeviation` when `dDel ≤ dAlt`:
if `evenDelSkewDeviation = dDel` and `scanAllEven m dDel csAlt (altFlipBoolList bs) = true`,
then `evenSkewDeviation = dDel`. -/
theorem evenSkewDeviation_eq_of_del_and_alt_ge {m dDel : ℕ} {csAlt : List ℕ} {bs : List Bool}
    (hlen : bs.length = 2 * m + 2) (hcsAlt : csAlt.length = 2 * m + 2)
    (hdel : evenDelSkewDeviation (boolListToSeqN (2 * m + 2) bs) = dDel)
    (halt : scanAllEven m dDel csAlt (altFlipBoolList bs) = true) :
    evenSkewDeviation (boolListToSeqN (2 * m + 2) bs) = dDel := by
  rw [evenSkewDeviation_eq_min_del_alt (isBinarySeq_boolListToSeqN _ _), hdel,
    ← boolListToSeqN_altFlipBoolList hlen]
  have hge := evenDelSkewDeviation_ge_of_scanAllEven
    (by rw [length_altFlipBoolList]; exact hlen) hcsAlt halt
  exact min_eq_left hge

/-- Kernel certification theorem for full Eq. (9) `evenSkewDeviation` when `dAlt ≤ dDel`:
combines `evenDelSkewDeviation x = dDel` with `evenDelSkewDeviation (seqAltNeg x) = dAlt`. -/
theorem evenSkewDeviation_eq_of_certs {m dDel dAlt : ℕ} {bs : List Bool}
    (hlen : bs.length = 2 * m + 2)
    (hdel : evenDelSkewDeviation (boolListToSeqN (2 * m + 2) bs) = dDel)
    (halt : evenDelSkewDeviation (boolListToSeqN (2 * m + 2) (altFlipBoolList bs)) = dAlt) :
    evenSkewDeviation (boolListToSeqN (2 * m + 2) bs) = min dDel dAlt := by
  rw [evenSkewDeviation_eq_min_del_alt (isBinarySeq_boolListToSeqN _ _), hdel,
    ← boolListToSeqN_altFlipBoolList hlen, halt]

/-! ### 5. Exhaustive Skew-Symmetric Lower-Bound Reflector (Section 2.3) -/

/-- Construct the right half $[s_{m+1}, \dots, s_{2m}]$ of a skew-symmetric sequence from the
reversed strict left half $[s_{m-1}, \dots, s_0]$. -/
@[expose] def skewRightHalf : Bool → List Bool → List Bool
  | _, [] => []
  | oddStep, b :: bs => (if oddStep then !b else b) :: skewRightHalf (!oddStep) bs

/-- Construct the unique length-$(2m+1)$ skew-symmetric `List Bool` determined by its first
$m + 1$ bits `half`. -/
@[expose] def skewFullFromHalf (half : List Bool) : List Bool :=
  half ++ skewRightHalf true (half.dropLast).reverse

/-- Exhaustively check whether every skew-symmetric binary sequence extending `revHalf.reverse`
by `k` additional left-half bits has energy $\ge \texttt{bound}$. -/
@[expose] def allSkewEnergyGeAux (bound : ℕ) : ℕ → List Bool → Bool
  | 0, revHalf => decide (bound ≤ fastEnergyList (skewFullFromHalf revHalf.reverse))
  | k + 1, revHalf =>
    allSkewEnergyGeAux bound k (false :: revHalf) &&
    allSkewEnergyGeAux bound k (true :: revHalf)

/-- Exhaustively check whether every skew-symmetric binary sequence of odd length $2m + 1$
(with $s_0 = 1$, hence all skew-symmetric sequences by complementation) has energy
$\ge \texttt{bound}$. -/
@[expose] def allSkewEnergyGe (m bound : ℕ) : Bool :=
  allSkewEnergyGeAux bound m [true]

private lemma length_skewRightHalf (oddStep : Bool) (bs : List Bool) :
    (skewRightHalf oddStep bs).length = bs.length := by
  induction bs generalizing oddStep with
  | nil => rfl
  | cons b bs ih => simp [skewRightHalf, ih]

private lemma getElem_skewRightHalf (oddStep : Bool) (bs : List Bool) (j : ℕ)
    (hj : j < (skewRightHalf oddStep bs).length) :
    boolToSpin ((skewRightHalf oddStep bs)[j]'hj) =
      (-1 : ℤ) ^ (j + if oddStep then 1 else 0) *
        boolToSpin (bs[j]'(by rw [length_skewRightHalf] at hj; exact hj)) := by
  induction bs generalizing oddStep j with
  | nil => simp [skewRightHalf] at hj
  | cons b bs ih =>
    cases j with
    | zero =>
      simp only [skewRightHalf, List.getElem_cons_zero]
      cases oddStep <;> cases b <;> decide
    | succ j' =>
      simp only [skewRightHalf, List.getElem_cons_succ]
      have hj' : j' < (skewRightHalf (!oddStep) bs).length := by
        simp only [skewRightHalf, List.length_cons] at hj; omega
      rw [ih (!oddStep) j' hj']
      congr 1
      cases oddStep
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [add_assoc, pow_add]; norm_num

private lemma allSkewEnergyGeAux_sound (bound : ℕ) :
    ∀ (k : ℕ) (revHalf ext : List Bool),
      allSkewEnergyGeAux bound k revHalf = true →
      ext.length = k →
      bound ≤ fastEnergyList (skewFullFromHalf (revHalf.reverse ++ ext)) := by
  intro k
  induction k with
  | zero =>
    intro revHalf ext hok hext
    have hnil : ext = [] := List.eq_nil_of_length_eq_zero hext
    subst hnil
    simpa [allSkewEnergyGeAux] using hok
  | succ k ih =>
    intro revHalf ext hok hext
    cases ext with
    | nil => simp at hext
    | cons b tl =>
      simp only [List.length_cons, Nat.succ.injEq] at hext
      simp only [allSkewEnergyGeAux, Bool.and_eq_true] at hok
      have hcat : revHalf.reverse ++ (b :: tl) = (b :: revHalf).reverse ++ tl := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hcat]
      cases b
      · exact ih (false :: revHalf) tl hok.1 hext
      · exact ih (true :: revHalf) tl hok.2 hext

/-- Soundness of exhaustive skew-symmetric lower-bound checking: if
`allSkewEnergyGe m bound = true`, then EVERY skew-symmetric binary sequence
$x \in \{-1, 1\}^{2m+1}$ satisfies `bound ≤ sidelobeEnergy x`. -/
theorem sidelobeEnergy_ge_of_allSkewEnergyGe {m bound : ℕ}
    (hok : allSkewEnergyGe m bound = true) {x : Fin (2 * m + 1) → ℤ}
    (hbin : IsBinarySeq x) (hskew : IsSkewSymmetricSeq x) :
    (bound : ℤ) ≤ sidelobeEnergy x := by
  suffices hmain : ∀ y : Fin (2 * m + 1) → ℤ,
      IsBinarySeq y → IsSkewSymmetricSeq y → y ⟨0, by omega⟩ = 1 →
      (bound : ℤ) ≤ sidelobeEnergy y by
    rcases CodingTheory.isBinarySeq_iff.mp hbin ⟨0, by omega⟩ with h0 | h0
    · exact hmain x hbin hskew h0
    · rw [← sidelobeEnergy_seqNeg x]
      refine hmain (seqNeg x) hbin.seqNeg hskew.seqNeg ?_
      rw [seqNeg_apply, h0]
      norm_num
  intro y hy_bin hy_skew hy0
  let ext : List Bool := List.ofFn (fun i : Fin m ↦ decide (y ⟨i.1 + 1, by omega⟩ = 1))
  have hext_len : ext.length = m := List.length_ofFn
  have hle : bound ≤ fastEnergyList (skewFullFromHalf ([true].reverse ++ ext)) :=
    allSkewEnergyGeAux_sound bound m [true] ext hok hext_len
  let half : List Bool := true :: ext
  have hhalf_eq : [true].reverse ++ ext = half := rfl
  rw [hhalf_eq] at hle
  have hhalf_len : half.length = m + 1 := by simp [half, hext_len]
  have hfull_len : (skewFullFromHalf half).length = 2 * m + 1 := by
    simp only [skewFullFromHalf, List.length_append, length_skewRightHalf, List.length_reverse,
      List.length_dropLast, hhalf_len]
    omega
  have hhalf_get : ∀ i : ℕ, (hi : i ≤ m) →
      boolToSpin (half[i]'(by omega)) = y ⟨i, by omega⟩ := by
    intro i hi
    cases i with
    | zero =>
      simp only [half, List.getElem_cons_zero, boolToSpin, ↓reduceIte, hy0]
    | succ j =>
      simp only [half, List.getElem_cons_succ, ext, List.getElem_ofFn]
      rcases CodingTheory.isBinarySeq_iff.mp hy_bin ⟨j + 1, by omega⟩ with h | h <;>
        simp [boolToSpin, h]
  have hy_eq : boolListToSeqN (2 * m + 1) (skewFullFromHalf half) = y := by
    ext k
    have hk : k.1 < (skewFullFromHalf half).length := by omega
    simp only [boolListToSeqN, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
      Option.getD_some]
    by_cases hkm : k.1 ≤ m
    · have hlt : k.1 < half.length := by omega
      have hget : (skewFullFromHalf half)[k.1]'hk = half[k.1]'hlt := by
        dsimp only [skewFullFromHalf]
        exact List.getElem_append_left hlt
      rw [hget, hhalf_get k.1 hkm]
    · have hge : half.length ≤ k.1 := by omega
      have hget : (skewFullFromHalf half)[k.1]'hk =
          (skewRightHalf true half.dropLast.reverse)[k.1 - half.length]'(by
            rw [length_skewRightHalf, List.length_reverse, List.length_dropLast]; omega) := by
        dsimp only [skewFullFromHalf]
        exact List.getElem_append_right hge
      rw [hget, getElem_skewRightHalf]
      have hrev : half.dropLast.reverse[k.1 - half.length]'(by
            rw [List.length_reverse, List.length_dropLast]; omega) =
          half[2 * m - k.1]'(by omega) := by
        rw [List.getElem_reverse, List.getElem_dropLast]
        congr 1; simp [List.length_dropLast, hhalf_len]; omega
      rw [hrev, hhalf_get (2 * m - k.1) (by omega)]
      have hrel := (CodingTheory.isSkewSymmetricSeq_iff.mp hy_skew).2 (k.1 - m) (by omega)
      have idx1 : (⟨(2 * m + 1) / 2 + (k.1 - m), by omega⟩ : Fin (2 * m + 1)) = k :=
        Fin.ext (by dsimp; omega)
      have idx2 : (⟨(2 * m + 1) / 2 - (k.1 - m), by omega⟩ : Fin (2 * m + 1)) =
          ⟨2 * m - k.1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hexp : k.1 - half.length + 1 = k.1 - m := by omega
      rw [idx1, idx2] at hrel
      simp only [↓reduceIte, hexp]
      exact hrel.symm
  rw [← hy_eq, sidelobeEnergy_boolListToSeqN hfull_len]
  exact_mod_cast hle

end Papers.arxiv_2504_00987

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Civino and Valerio Fedele,
   "Classification of small binary bibraces via bilinear maps", arXiv:2510.05848 (v1),
   https://arxiv.org/abs/2510.05848v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05848.PrimitiveAndRanks

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases

/-!
# Verified Bitmask Linear Algebra (`m ≤ 6`)

This module provides a verified `Nat`-bitmask linear-algebra engine (`m ≤ 6`) for binary
skew-symmetric matrices in $\Lambda_m$, bridging bitmask kernel counts, ascendant rank sequences
(`ascendantRankSeq_eq_seqRankListBits`), subplane rank multisets
(`subplaneRankMultiset_eq_of_congr`), and nondegeneracy checks (`isNondegenerate_of_radCountBits`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2510_05848

open Matrix

/-! ### 1. Verified Bitmask Linear Algebra (`m ≤ 6`) -/

section BitmaskLinearAlgebra

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

/-- Decode a `Nat` bitmask into a length-`m` vector over `ZMod 2`. -/
@[expose] def ofBits (m n : ℕ) : Fin m → ZMod 2 := fun i ↦ if n.testBit i.1 then 1 else 0

/-- Encode a vector `Fin m → ZMod 2` as a `Nat` bitmask. -/
@[expose] def vecBits {m : ℕ} (v : Fin m → ZMod 2) : ℕ :=
  ∑ i : Fin m, if v i = 1 then 2 ^ i.1 else 0

theorem vecBits_eq_sum {m : ℕ} (v : Fin m → ZMod 2) :
    vecBits v = ∑ i : Fin m, if v i = 1 then 2 ^ i.1 else 0 := rfl

private lemma vecBits_succ {m : ℕ} (v : Fin (m + 1) → ZMod 2) : vecBits v =
    vecBits (fun i : Fin m ↦ v i.castSucc) + if v (Fin.last m) = 1 then 2 ^ m else 0 := by
  simp only [vecBits, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]

theorem vecBits_lt {m : ℕ} (v : Fin m → ZMod 2) : vecBits v < 2 ^ m := by
  induction m with | zero => simp [vecBits] | succ m ih =>
    have := ih fun i ↦ v i.castSucc; rw [vecBits_succ, pow_succ']; split_ifs <;> omega

private lemma testBit_add_two_pow_of_lt {a m k : ℕ} (ha : a < 2 ^ m) :
    (a + 2 ^ m).testBit k = if k = m then true else a.testBit k := by
  rcases lt_trichotomy k m with hkm | rfl | hmk
  · obtain ⟨d, _⟩ := Nat.exists_eq_add_of_lt hkm
    rw [ite_eq_right (Nat.ne_of_lt hkm), Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq, show m = k + (d + 1) by omega, pow_add,
      Nat.add_mul_div_left _ _ (by positivity), pow_succ', Nat.add_mul_mod_self_left]
  · rw [ite_eq_left rfl, Nat.testBit_eq_decide_div_mod_eq, show (a + 2 ^ k) / 2 ^ k = 1 by
      rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt ha, zero_add]]; decide
  · have hp : 2 ^ (m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hmk
    rw [ite_eq_right (Nat.ne_of_gt hmk), Nat.testBit_lt_two_pow (by rw [pow_succ'] at hp; omega),
      Nat.testBit_lt_two_pow (lt_trans ha (Nat.pow_lt_pow_right (by decide) hmk))]

theorem testBit_vecBits {m : ℕ} (v : Fin m → ZMod 2) (k : ℕ) :
    (vecBits v).testBit k = if hk : k < m then decide (v ⟨k, hk⟩ = 1) else false := by
  induction m generalizing k with | zero => simp [vecBits] | succ m ih =>
    rw [vecBits_succ]; by_cases hb : v (Fin.last m) = 1
    · rw [ite_eq_left hb, testBit_add_two_pow_of_lt (vecBits_lt _), ih]
      rcases lt_trichotomy k m with h | rfl | h
      · rw [ite_eq_right (by omega), dite_eq_left h, dite_eq_left (Nat.lt_succ_of_lt h)]; rfl
      · rw [ite_eq_left rfl, dite_eq_left (Nat.lt_succ_self k)]; exact (decide_eq_true hb).symm
      · rw [ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
    · rw [ite_eq_right hb, add_zero, ih]; rcases lt_trichotomy k m with h | rfl | h
      · rw [dite_eq_left h, dite_eq_left (Nat.lt_succ_of_lt h)]; rfl
      · rw [dite_eq_right (by omega), dite_eq_left (Nat.lt_succ_self k)]
        exact (decide_eq_false hb).symm
      · rw [dite_eq_right (by omega), dite_eq_right (by omega)]

theorem ofBits_vecBits {m : ℕ} (v : Fin m → ZMod 2) : ofBits m (vecBits v) = v := by
  ext i; rw [ofBits, testBit_vecBits, dite_eq_left i.2]; rcases zmod2_cases (v i) with h | h <;>
    simp [h]

theorem vecBits_ofBits {m n : ℕ} (hn : n < 2 ^ m) : vecBits (ofBits m n) = n :=
  Nat.eq_of_testBit_eq fun k ↦ by
    rw [testBit_vecBits]; split_ifs with hk
    · by_cases hb : n.testBit k = true <;> simp [ofBits, hb]
    · exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hn
        (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem vecBits_injective {m : ℕ} : Function.Injective (vecBits (m := m)) :=
  fun _ _ h ↦ by simpa [ofBits_vecBits] using congrArg (ofBits m) h

@[simp] theorem vecBits_zero {m : ℕ} : vecBits (0 : Fin m → ZMod 2) = 0 := by simp [vecBits]

theorem vecBits_add {m : ℕ} (u v : Fin m → ZMod 2) : vecBits (u + v) = vecBits u ^^^ vecBits v :=
  Nat.eq_of_testBit_eq fun k ↦ by
    rw [Nat.testBit_xor, testBit_vecBits, testBit_vecBits, testBit_vecBits]; split_ifs with hk
    · rcases zmod2_cases (u ⟨k, hk⟩) with hu | hu <;>
        rcases zmod2_cases (v ⟨k, hk⟩) with hv | hv <;> simp [hu, hv]
    · rfl

theorem vecBits_ne_zero_iff {m : ℕ} (v : Fin m → ZMod 2) : vecBits v ≠ 0 ↔ v ≠ 0 :=
  vecBits_injective.ne_iff' vecBits_zero

/-- Fast GF(2) dot product on bitmasks (`m ≤ 6`, in fact `m ≤ 8`). -/
@[expose] def dotBits (a b : ℕ) : Bool :=
  let v := a &&& b; let q := (v &&& 15) ^^^ (v >>> 4); ((0x6996 >>> q) &&& 1) == 1

theorem dotBits_comm (a b : ℕ) : dotBits a b = dotBits b a := by simp [dotBits, Nat.and_comm]

theorem dotBits_zero_left (b : ℕ) : dotBits 0 b = false := by simp [dotBits]

private def foldXorRange : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false | n + 1, f => xor (foldXorRange n f) (f n)

private lemma foldXorRange_congr : ∀ {n : ℕ} {f g : ℕ → Bool},
    (∀ i < n, f i = g i) → foldXorRange n f = foldXorRange n g
  | 0, _, _, _ => rfl | n + 1, f, g, h =>
    congrArg₂ xor (foldXorRange_congr fun i hi ↦ h i (Nat.lt_succ_of_lt hi)) (h n (by omega))

private lemma foldXorRange_xor : ∀ {n : ℕ} (f g : ℕ → Bool),
    foldXorRange n (fun i ↦ xor (f i) (g i)) = xor (foldXorRange n f) (foldXorRange n g)
  | 0, _, _ => rfl | n + 1, f, g => by
    rw [foldXorRange, foldXorRange, foldXorRange, foldXorRange_xor f g]
    cases foldXorRange n f <;> cases foldXorRange n g <;> cases f n <;> cases g n <;> rfl

private lemma dotBits_eq_foldXorRange_of_lt_256 {a b : ℕ} (h : (a &&& b) < 256) :
    dotBits a b = foldXorRange 8 (fun i ↦ (a &&& b).testBit i) := by
  set v := a &&& b
  have hqb (i) (hi : i < 4) :
      ((v &&& 15) ^^^ (v >>> 4)).testBit i = (v.testBit i ^^ v.testBit (4 + i)) := by
    rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight,
      (by decide : ∀ j < 4, Nat.testBit 15 j = true) i hi]; simp
  change (((0x6996 >>> ((v &&& 15) ^^^ (v >>> 4))) &&& 1) == 1) = _
  rw [(by decide : ∀ q : Fin 16, (((0x6996 >>> q.1) &&& 1) == 1) = (q.1.testBit 0 ^^ q.1.testBit 1
        ^^ q.1.testBit 2 ^^ q.1.testBit 3)) ⟨(v &&& 15) ^^^ (v >>> 4), Nat.xor_lt_two_pow (n := 4)
        (Nat.lt_of_le_of_lt (Nat.and_le_right (m := 15)) (by decide))
        (by rw [Nat.shiftRight_eq_div_pow]; omega)⟩,
    hqb 0 (by decide), hqb 1 (by decide), hqb 2 (by decide), hqb 3 (by decide)]
  simp only [foldXorRange, Bool.false_xor]
  cases v.testBit 0 <;> cases v.testBit 1 <;> cases v.testBit 2 <;> cases v.testBit 3 <;>
    cases v.testBit 4 <;> cases v.testBit 5 <;> cases v.testBit 6 <;> cases v.testBit 7 <;> rfl

theorem dotBits_vecBits {m : ℕ} (hm : m ≤ 6) (u v : Fin m → ZMod 2) :
    dotBits (vecBits u) (vecBits v) = decide (u ⬝ᵥ v = 1) := by
  let w : Fin m → ZMod 2 := fun i ↦ u i * v i
  have hand : (vecBits u &&& vecBits v) = vecBits w := Nat.eq_of_testBit_eq fun k ↦ by
    rw [Nat.testBit_and, testBit_vecBits, testBit_vecBits, testBit_vecBits]; split_ifs with hk
    · rcases zmod2_cases (u ⟨k, hk⟩) with hu | hu <;>
        rcases zmod2_cases (v ⟨k, hk⟩) with hv | hv <;> simp [w, hu, hv]
    · rfl
  have hle (n : ℕ) (hmn : m ≤ n) :
      foldXorRange n (fun i ↦ (vecBits w).testBit i) =
        foldXorRange m (fun i ↦ (vecBits w).testBit i) := by
    induction n with | zero => cases Nat.eq_zero_of_le_zero hmn; rfl | succ n ih =>
      rcases Nat.eq_or_lt_of_le hmn with rfl | _; · rfl
      rw [foldXorRange, testBit_vecBits, dite_eq_right (by omega), Bool.xor_false]
      exact ih (by omega)
  have hsum : ∀ {k : ℕ} (z : Fin k → ZMod 2), decide (∑ i : Fin k, z i = 1) =
      foldXorRange k (fun i ↦ if h : i < k then decide (z ⟨i, h⟩ = 1) else false) := by
    intro k; induction k with | zero => simp [foldXorRange] | succ k ih =>
      intro z; rw [Fin.sum_univ_castSucc, foldXorRange, dite_eq_left (Nat.lt_succ_self k),
        foldXorRange_congr (g := fun i ↦ if h : i < k then
            decide (z (⟨i, h⟩ : Fin k).castSucc = 1) else false) (fun i hi ↦ by
          rw [dite_eq_left (Nat.lt_succ_of_lt hi), dite_eq_left hi]; rfl),
        ← ih (fun i ↦ z i.castSucc),
        show (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k from rfl]
      rcases zmod2_cases (∑ i : Fin k, z i.castSucc) with hs | hs <;>
        rcases zmod2_cases (z (Fin.last k)) with hl | hl <;> simp [hs, hl]
  rw [dotBits_eq_foldXorRange_of_lt_256 (hand ▸ lt_of_lt_of_le (vecBits_lt w)
      ((Nat.pow_le_pow_right (n := 2) (by decide) (by omega : m ≤ 8)).trans (by decide))), hand,
    hle 8 (by omega), show (u ⬝ᵥ v) = ∑ i : Fin m, w i from rfl, hsum w]
  exact foldXorRange_congr fun i hi ↦ by rw [testBit_vecBits, dite_eq_left hi]

theorem dotBits_xor_left {a b c : ℕ} (hc : c < 256) :
    dotBits (a ^^^ b) c = xor (dotBits a c) (dotBits b c) := by
  have h1 : (a ^^^ b) &&& c = (a &&& c) ^^^ (b &&& c) := Nat.eq_of_testBit_eq fun k ↦ by
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_and]
    cases a.testBit k <;> cases b.testBit k <;> cases c.testBit k <;> rfl
  have hle (x) : (x &&& c) < 256 := lt_of_le_of_lt Nat.and_le_right hc
  rw [dotBits_eq_foldXorRange_of_lt_256 (hle _), dotBits_eq_foldXorRange_of_lt_256 (hle a),
    dotBits_eq_foldXorRange_of_lt_256 (hle b), h1,
    foldXorRange_congr fun i _ ↦ Nat.testBit_xor _ _ i, foldXorRange_xor]

/-- Encode the rows of an `m × m` binary matrix as a list of `Nat` bitmasks. -/
@[expose] def matRowsBits {m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod 2)) : List ℕ :=
  (List.finRange m).map fun i ↦ vecBits (M i)

theorem matRowsBits_eq_map {m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod 2)) :
    matRowsBits M = (List.finRange m).map fun i ↦ vecBits (M i) := rfl

theorem mem_matRowsBits_iff {m : ℕ} {M : Matrix (Fin m) (Fin m) (ZMod 2)} {r : ℕ} :
    r ∈ matRowsBits M ↔ ∃ i : Fin m, vecBits (M i) = r := by
  simp [matRowsBits]

theorem matRowsBits_getD {m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod 2)) {i : ℕ} (hi : i < m) :
    (matRowsBits M).getD i 0 = vecBits (M ⟨i, hi⟩) := by
  simp [matRowsBits, List.getD_eq_getElem?_getD, hi]

/-- Encode a `k`-tuple of `m × m` alternating matrices as row-bitmask lists. -/
@[expose] def toSeqRows {m k : ℕ} (B : Fin k → AltMatrixF2 m) : List (List ℕ) :=
  (List.finRange k).map fun r ↦ matRowsBits (B r).1

theorem toSeqRows_eq_map {m k : ℕ} (B : Fin k → AltMatrixF2 m) :
    toSeqRows B = (List.finRange k).map fun r ↦ matRowsBits (B r).1 := rfl

theorem toSeqRows_length {m k : ℕ} (B : Fin k → AltMatrixF2 m) :
    (toSeqRows B).length = k := by simp [toSeqRows]

/-- Multiply a row-bitmask matrix by a column-vector bitmask over GF(2). -/
@[expose] def matMulVecBits : List ℕ → ℕ → ℕ
  | [], _ => 0 | r :: rs, y => (if dotBits r y then 1 else 0) ||| (matMulVecBits rs y <<< 1)

theorem matMulVecBits_nil (y : ℕ) : matMulVecBits [] y = 0 := rfl

theorem matMulVecBits_cons (r : ℕ) (rs : List ℕ) (y : ℕ) :
    matMulVecBits (r :: rs) y = (if dotBits r y then 1 else 0) ||| (matMulVecBits rs y <<< 1) :=
  rfl

theorem matMulVecBits_vecBits {m : ℕ} (hm : m ≤ 6) (M : Matrix (Fin m) (Fin m) (ZMod 2))
    (y : Fin m → ZMod 2) : matMulVecBits (matRowsBits M) (vecBits y) = vecBits (M *ᵥ y) := by
  have htb : ∀ (rows : List ℕ) (z k : ℕ), (matMulVecBits rows z).testBit k =
      if h : k < rows.length then dotBits rows[k] z else false := by
    intro rows z k; induction rows generalizing k with
    | nil => simp [matMulVecBits]
    | cons r rs ih => cases k with
      | zero => simp only [matMulVecBits, Nat.testBit_or, Nat.testBit_shiftLeft,
          show ¬ (0 : ℕ) ≥ 1 from by decide, decide_false, Bool.false_and, Bool.or_false,
          List.length_cons, Nat.zero_lt_succ, dite_eq_left, List.getElem_cons_zero]
                cases dotBits r z <;> decide
      | succ k =>
        have hbit : (if dotBits r z then 1 else 0).testBit (k + 1) = false := by
          cases dotBits r z <;> simp [Nat.testBit_lt_two_pow
            (show 1 < 2 ^ (k + 1) from Nat.one_lt_pow (Nat.succ_ne_zero k) (by decide))]
        simp only [matMulVecBits, Nat.testBit_or, Nat.testBit_shiftLeft, show k + 1 ≥ 1 from
          by omega, decide_true, Bool.true_and, Nat.add_sub_cancel, ih, List.length_cons,
          Nat.succ_lt_succ_iff, List.getElem_cons_succ, hbit, Bool.false_or]
  refine Nat.eq_of_testBit_eq fun k ↦ ?_; rw [htb, testBit_vecBits]
  by_cases hk : k < m
  · rw [dite_eq_left (by simpa [matRowsBits] using hk), dite_eq_left hk]
    simp only [matRowsBits, List.getElem_map, List.getElem_finRange]; exact dotBits_vecBits hm _ y
  · rw [dite_eq_right (by simpa [matRowsBits] using hk), dite_eq_right hk]

/-- Count kernel vectors `v ∈ [0 .. 2^m - 1]` of a row-bitmask matrix. -/
@[expose] def kerCountBits (m : ℕ) (rows : List ℕ) : ℕ :=
  (List.range (2 ^ m)).countP fun v ↦ matMulVecBits rows v == 0

private lemma countP_range_vecBits {m : ℕ} (p : ℕ → Bool) (q : (Fin m → ZMod 2) → Bool)
    (hpq : ∀ y, p (vecBits y) = q y) :
    (List.range (2 ^ m)).countP p = Nat.card {y : Fin m → ZMod 2 // q y = true} := by
  classical
  have hset : ((List.range (2 ^ m)).filter p).toFinset =
      (Finset.univ.filter fun i : Fin (2 ^ m) ↦ p i.1 = true).image Fin.val := by
    ext x; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨x, h1⟩, h2, rfl⟩, fun ⟨i, hi, hix⟩ ↦ hix ▸ ⟨i.2, hi⟩⟩
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter p),
    hset, Finset.card_image_of_injective _ Fin.val_injective, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquiv (⟨fun v ↦ ⟨vecBits v, vecBits_lt v⟩,
    fun n ↦ ofBits m n.1, ofBits_vecBits, fun n ↦ Fin.ext (vecBits_ofBits n.2)⟩ :
    (Fin m → ZMod 2) ≃ Fin (2 ^ m)).symm fun i ↦ by
    change p i.1 = true ↔ q (ofBits m i.1) = true; rw [← hpq (ofBits m i.1), vecBits_ofBits i.2])

private lemma natCard_submodule_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (K : Submodule (ZMod 2) V) :
    Nat.card K = 2 ^ Module.finrank (ZMod 2) K := by
  rw [Nat.card_congr (Module.finBasis (ZMod 2) K).equivFun.toEquiv, Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_fin]

theorem two_pow_sub_rank_eq_kerCountBits {m : ℕ} (hm : m ≤ 6)
    (M : Matrix (Fin m) (Fin m) (ZMod 2)) : 2 ^ (m - M.rank) = kerCountBits m (matRowsBits M) := by
  classical
  have hker : kerCountBits m (matRowsBits M) = Nat.card (LinearMap.ker (Matrix.mulVecLin M)) := by
    rw [kerCountBits, countP_range_vecBits _ (fun y ↦ decide (M *ᵥ y = 0)) fun y ↦ by
      rw [matMulVecBits_vecBits hm, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
      exact ⟨fun h ↦ vecBits_injective (h.trans vecBits_zero.symm), (· ▸ vecBits_zero)⟩]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun y ↦ by simp [LinearMap.mem_ker])
  have hnull := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin M)
  change M.rank + Module.finrank (ZMod 2) (LinearMap.ker (Matrix.mulVecLin M)) =
    Module.finrank (ZMod 2) (Fin m → ZMod 2) at hnull
  rw [hker, natCard_submodule_zmod2]; rw [Module.finrank_fin_fun] at hnull; congr 1; omega

theorem rank_eq_of_kerCountBits {m r : ℕ} (hm : m ≤ 6) (hr : r ≤ m)
    (M : Matrix (Fin m) (Fin m) (ZMod 2)) (hk : kerCountBits m (matRowsBits M) = 2 ^ (m - r)) :
    M.rank = r := by
  have h2 := two_pow_sub_rank_eq_kerCountBits hm M; rw [hk] at h2
  have hexp : m - M.rank = m - r := Nat.pow_right_injective (by decide : 1 < 2) h2
  have hle : M.rank ≤ m := (Matrix.rank_le_card_height M).trans_eq (Fintype.card_fin m); omega

/-- Entrywise XOR of two bitmask row lists. -/
@[expose] def xorRows (A B : List ℕ) : List ℕ := List.zipWith (· ^^^ ·) A B

/-- Auxiliary structural recursion for bitmask linear combination of matrices. -/
@[expose] def linCombRowsBitsAux : List (List ℕ) → ℕ → List ℕ → List ℕ
  | [], _, acc => acc
  | M :: Ms, c, acc => linCombRowsBitsAux Ms (c >>> 1) (if c &&& 1 == 1 then xorRows acc M else acc)

/-- Combine row-bitmask matrices according to bitmask `c`. -/
@[expose] def linCombRowsBits (m : ℕ) (Brows : List (List ℕ)) (c : ℕ) : List ℕ :=
  linCombRowsBitsAux Brows c (List.replicate m 0)

lemma linCombRowsBits_matRowsBits {m k : ℕ} (B : Fin k → AltMatrixF2 m)
    (g : Fin k → ZMod 2) :
    linCombRowsBits m (toSeqRows B) (vecBits g) = matRowsBits (∑ r : Fin k, g r • (B r).1) := by
  have haux : ∀ {n : ℕ} (M : Fin n → Matrix (Fin m) (Fin m) (ZMod 2)) (f : Fin n → ZMod 2)
      (A₀ : Matrix (Fin m) (Fin m) (ZMod 2)),
      linCombRowsBitsAux ((List.finRange n).map fun r ↦ matRowsBits (M r))
        (vecBits f) (matRowsBits A₀) = matRowsBits (A₀ + ∑ r : Fin n, f r • M r) := by
    intro n; induction n with | zero => simp [linCombRowsBitsAux] | succ n ih =>
      intro M f A₀
      have hbit0 : (vecBits f &&& 1 == 1) = decide (f 0 = 1) := by
        have h1 : vecBits f &&& 1 ≤ 1 := Nat.and_le_right (n := vecBits f) (m := 1)
        have hb : (vecBits f &&& 1).testBit 0 = decide (f 0 = 1) := by
          rw [Nat.testBit_and, testBit_vecBits, dite_eq_left (Nat.zero_lt_succ n)]; simp; rfl
        rcases (by omega : vecBits f &&& 1 = 0 ∨ vecBits f &&& 1 = 1) with h | h <;>
          rw [h] at hb ⊢ <;> simp [← hb]
      have hshift : vecBits f >>> 1 = vecBits (fun r : Fin n ↦ f r.succ) := Nat.eq_of_testBit_eq
        fun i ↦ by
          rw [Nat.testBit_shiftRight, testBit_vecBits, testBit_vecBits]
          split_ifs with h1 h2 h2 <;> [exact congrArg (fun x ↦ decide (x = 1))
            (congrArg f (Fin.ext (Nat.add_comm 1 i))); omega; omega; rfl]
      have hxor : xorRows (matRowsBits A₀) (matRowsBits (M 0)) = matRowsBits (A₀ + M 0) :=
        List.ext_getElem (by simp [xorRows, matRowsBits]) fun i hi1 _ ↦ by
          have hi : i < m := by simpa [xorRows, matRowsBits] using hi1
          simp only [xorRows, matRowsBits, List.getElem_zipWith, List.getElem_map,
            List.getElem_finRange]; exact (vecBits_add (A₀ ⟨i, hi⟩) (M 0 ⟨i, hi⟩)).symm
      rw [List.finRange_succ, List.map_cons, linCombRowsBitsAux, hbit0, hshift]
      simp only [List.map_map, Function.comp_def]; rcases zmod2_cases (f 0) with h0 | h0
      · simp [h0, ih (fun r ↦ M r.succ) (fun r ↦ f r.succ) A₀, Fin.sum_univ_succ]
      · simp only [h0, decide_true, ↓reduceIte, hxor]
        rw [ih (fun r ↦ M r.succ) (fun r ↦ f r.succ) (A₀ + M 0), Fin.sum_univ_succ, h0, one_smul,
          add_assoc]
  have hz : matRowsBits (0 : Matrix (Fin m) (Fin m) (ZMod 2)) = List.replicate m 0 :=
    List.ext_getElem (by simp [matRowsBits]) fun i _ _ ↦ by
      simp only [matRowsBits, List.getElem_map, List.getElem_replicate]; exact vecBits_zero
  rw [linCombRowsBits, toSeqRows, ← hz]; simpa using haux (fun r ↦ (B r).1) g 0

/-- Sorted ascendant rank sequence computed via bitmask kernel counts. -/
@[expose] def seqRankListBits (m k : ℕ) (Brows : List (List ℕ)) : List ℕ :=
  ((List.range (2 ^ k)).tail.map fun c ↦
    m - Nat.log2 (kerCountBits m (linCombRowsBits m Brows c))).mergeSort

private lemma mergeSort_nat_pairwise (l : List ℕ) : l.mergeSort.Pairwise (· ≤ ·) :=
  (List.pairwise_mergeSort (le := fun a b : ℕ ↦ decide (a ≤ b))
    (fun _ _ _ h1 h2 ↦ decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)))
    (fun a b ↦ by rcases Nat.le_total a b with h | h <;> simp [h]) l).imp fun h ↦
      of_decide_eq_true h

theorem seqRankListBits_eq_of_perm {m k : ℕ} {rows : List (List ℕ)} {raw exp : List ℕ}
    (hraw : (List.range (2 ^ k)).tail.map (fun c ↦
        m - Nat.log2 (kerCountBits m (linCombRowsBits m rows c))) = raw)
    (hp : raw.Perm exp) (hs : exp.Pairwise (· ≤ ·)) :
    seqRankListBits m k rows = exp := by
  rw [seqRankListBits, hraw]
  exact List.Perm.eq_of_pairwise' (mergeSort_nat_pairwise raw) hs
    ((List.mergeSort_perm raw _).trans hp)

lemma mem_tail_range_iff {N c : ℕ} : c ∈ (List.range N).tail ↔ 0 < c ∧ c < N := by
  cases N with | zero => simp | succ n =>
    have htail : (List.range (n + 1)).tail = (List.range n).map (· + 1) := by
      induction n with | zero => rfl | succ k ih =>
        rw [List.range_succ, List.tail_append_of_ne_nil (by simp [List.range_eq_nil]), ih,
          List.range_succ, List.map_append, List.map_singleton]
    rw [htail, List.mem_map]; exact ⟨fun ⟨_, hx, h⟩ ↦ by rw [List.mem_range] at hx; omega,
      fun ⟨h1, h2⟩ ↦ ⟨c - 1, List.mem_range.mpr (by omega), by omega⟩⟩

/-- Canonical `LinearEquiv` between `Fin n → ZMod 2` and the span of a linearly independent
`n`-tuple in `AltMatrixF2 m`. -/
@[expose] noncomputable def linearEquivSpanOfLI {n m : ℕ} (seq : Fin n → AltMatrixF2 m)
    (hli : LinearIndependent (ZMod 2) seq) :
    (Fin n → ZMod 2) ≃ₗ[ZMod 2] Submodule.span (ZMod 2) (Set.range seq) :=
  LinearEquiv.ofBijective ((Fintype.linearCombination (ZMod 2) seq).codRestrict _ fun c ↦ by
      rw [Fintype.linearCombination_apply]; exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
    ⟨fun c₁ c₂ h ↦ by
        have h0 : Fintype.linearCombination (ZMod 2) seq (c₁ - c₂) = 0 := by
          rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val h
        ext i; rw [← sub_eq_zero]; exact Fintype.linearIndependent_iff.mp hli (c₁ - c₂) h0 i,
      fun ⟨_, hx⟩ ↦ by
        rw [← Fintype.range_linearCombination] at hx; obtain ⟨c, rfl⟩ := hx; exact ⟨c, rfl⟩⟩

theorem coe_linearEquivSpanOfLI_apply {n m : ℕ} (seq : Fin n → AltMatrixF2 m)
    (hli : LinearIndependent (ZMod 2) seq) (c : Fin n → ZMod 2) :
    (linearEquivSpanOfLI seq hli c : AltMatrixF2 m) = ∑ i : Fin n, c i • seq i :=
  Fintype.linearCombination_apply (ZMod 2) seq c

private lemma multiset_sort_le_eq {M : Multiset ℕ} {L : List ℕ}
    (hperm : M = (L : Multiset ℕ)) (hsorted : L.Pairwise (· ≤ ·)) : M.sort (· ≤ ·) = L :=
  List.Perm.eq_of_pairwise' (Multiset.pairwise_sort M (· ≤ ·)) hsorted
    (Multiset.coe_eq_coe.mp ((Multiset.sort_eq M (· ≤ ·)).trans hperm))

private lemma finset_filter_map_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    {p : α → Prop} {q : β → Prop} [DecidablePred p] [DecidablePred q] (hpq : ∀ a, q (e a) ↔ p a) :
    Finset.univ.filter q = (Finset.univ.filter p).map e.toEmbedding := by
  classical
  ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Equiv.coe_toEmbedding]
  exact ⟨fun hb ↦ ⟨e.symm b, (hpq _).mp (by simpa using hb), e.apply_symm_apply b⟩,
    fun ⟨a, ha, h⟩ ↦ h ▸ (hpq a).mpr ha⟩

lemma toMatrix'_symm_mul {k : ℕ} (L : (Fin k → ZMod 2) ≃ₗ[ZMod 2] (Fin k → ZMod 2)) :
    LinearMap.toMatrix' L.symm.toLinearMap * LinearMap.toMatrix' L.toLinearMap = 1 := by
  rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
    LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]

private lemma finset_filter_val_eq_map_ofBits {k : ℕ} (p : (Fin k → ZMod 2) → Prop)
    [DecidablePred p] (pb : ℕ → Bool) (hpb : ∀ c : Fin k → ZMod 2, pb (vecBits c) = decide (p c)) :
    (Finset.univ.filter (fun g : Fin k → ZMod 2 ↦ g ≠ 0 ∧ p g)).val = Multiset.map
      (fun c : ℕ ↦ ofBits k c) (((List.range (2 ^ k)).tail.filter pb : List ℕ) : Multiset ℕ) := by
  classical
  have hnd : (Multiset.map (fun c : ℕ ↦ ofBits k c)
      (((List.range (2 ^ k)).tail.filter pb : List ℕ) : Multiset ℕ)).Nodup := by
    rw [Multiset.map_coe, Multiset.coe_nodup]
    refine List.Nodup.map_on (fun c₁ hc₁ c₂ hc₂ h ↦ ?_) ((List.nodup_range.tail).filter pb)
    simpa [vecBits_ofBits (mem_tail_range_iff.mp (List.mem_filter.mp hc₁).1).2,
      vecBits_ofBits (mem_tail_range_iff.mp (List.mem_filter.mp hc₂).1).2] using congrArg vecBits h
  refine (Multiset.Nodup.ext (Finset.nodup _) hnd).mpr fun g ↦ ?_
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and,
    Multiset.mem_coe, List.mem_filter]
  refine ⟨fun ⟨hg, hp⟩ ↦ ⟨vecBits g, ⟨mem_tail_range_iff.mpr ⟨Nat.pos_of_ne_zero
    ((vecBits_ne_zero_iff g).mpr hg), vecBits_lt g⟩, by rw [hpb g, decide_eq_true_eq]; exact hp⟩,
    ofBits_vecBits g⟩, ?_⟩
  rintro ⟨c, ⟨hc, hpc⟩, rfl⟩; have hc' := mem_tail_range_iff.mp hc; refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hv := congrArg vecBits h0; rw [vecBits_ofBits hc'.2, vecBits_zero] at hv; omega
  · have hpc' := hpb (ofBits k c); rw [vecBits_ofBits hc'.2, hpc] at hpc'
    exact of_decide_eq_true hpc'.symm

private lemma map_rank_eq_map_kerCountBits {m k : ℕ} (hm : m ≤ 6) (B : Fin k → AltMatrixF2 m)
    (l : List ℕ) (hl : ∀ c ∈ l, c < 2 ^ k) :
    Multiset.map (fun c ↦ (∑ r : Fin k, ofBits k c r • (B r).1).rank) (l : Multiset ℕ) =
      ((l.map fun c ↦ m - Nat.log2 (kerCountBits m (linCombRowsBits m (toSeqRows B) c)) :
        List ℕ) : Multiset ℕ) := by
  rw [Multiset.map_coe]; congr 1; refine List.map_congr_left fun c hc ↦ ?_
  let M := ∑ r : Fin k, ofBits k c r • (B r).1
  have hcomb : linCombRowsBits m (toSeqRows B) c = matRowsBits M := by
    (conv_lhs => rw [← vecBits_ofBits (hl c hc)]); exact linCombRowsBits_matRowsBits B (ofBits k c)
  rw [hcomb, ← two_pow_sub_rank_eq_kerCountBits hm M, Nat.log2_two_pow]
  exact (Nat.sub_sub_self ((Matrix.rank_le_card_height M).trans_eq (Fintype.card_fin m))).symm

theorem ascendantRankSeq_eq_seqRankListBits {m k : ℕ} (hm : m ≤ 6)
    (B : Fin k → AltMatrixF2 m) (hli : LinearIndependent (ZMod 2) B) :
    ascendantRankSeq (Submodule.span (ZMod 2) (Set.range B)) =
      seqRankListBits m k ((List.finRange k).map fun r ↦ matRowsBits (B r).1) := by
  classical
  let e := linearEquivSpanOfLI B hli
  have hasc : ascendantRankSeq (Submodule.span (ZMod 2) (Set.range B)) =
      (Multiset.map (fun g : Fin k → ZMod 2 ↦ (∑ r : Fin k, g r • (B r).1).rank)
        (Finset.univ.filter (fun g : Fin k → ZMod 2 ↦ g ≠ 0)).val).sort (· ≤ ·) := by
    rw [ascendantRankSeq_eq_sort_of_equiv e.toEquiv fun _ ↦ map_ne_zero_iff e e.injective]
    exact congrArg (Multiset.sort · (· ≤ ·)) (Multiset.map_congr rfl fun g _ ↦ by
      change (e g).1.1.rank = _
      rw [coe_linearEquivSpanOfLI_apply]
      simp [SetLike.val_smul])
  let raw := (List.range (2 ^ k)).tail.map fun c ↦
    m - Nat.log2 (kerCountBits m (linCombRowsBits m (toSeqRows B) c))
  have hmult : Multiset.map (fun g : Fin k → ZMod 2 ↦ (∑ r : Fin k, g r • (B r).1).rank)
        (Finset.univ.filter (fun g : Fin k → ZMod 2 ↦ g ≠ 0)).val =
      (raw.mergeSort : Multiset ℕ) := by
    rw [Multiset.coe_eq_coe.mpr (List.mergeSort_perm raw _),
      show (Finset.univ.filter (fun g : Fin k → ZMod 2 ↦ g ≠ 0)).val =
        Multiset.map (ofBits k) ((List.range (2 ^ k)).tail : Multiset ℕ) by
        simpa using finset_filter_val_eq_map_ofBits (k := k) (fun _ ↦ True) (fun _ ↦ true)
          fun _ ↦ rfl, Multiset.map_map]
    exact map_rank_eq_map_kerCountBits hm B _ fun c hc ↦ (mem_tail_range_iff.mp hc).2
  rw [hasc]; exact multiset_sort_le_eq hmult (mergeSort_nat_pairwise raw)

/-- Lexicographic `≤` on `List ℕ`. -/
@[expose] def listLe : List ℕ → List ℕ → Bool
  | [], _ => true | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then listLe as bs else decide (a ≤ b)

private lemma listLe_trans : ∀ a b c : List ℕ,
    listLe a b = true → listLe b c = true → listLe a c = true
  | [], _, _, _, _ => rfl | _ :: _, [], _, h, _ | _ :: _, _ :: _, [], _, h => by simp [listLe] at h
  | a :: as, b :: bs, c :: cs, hab, hbc => by
    simp only [listLe] at hab hbc ⊢; by_cases h1 : a = b <;> by_cases h2 : b = c
    · subst h1 h2; simp only [beq_self_eq_true, ↓reduceIte] at hab hbc ⊢
      exact listLe_trans as bs cs hab hbc
    · subst h1; simpa [h2] using hbc
    · subst h2; simpa [h1] using hab
    · simp only [beq_iff_eq, h1, h2, ↓reduceIte] at hab hbc
      have := of_decide_eq_true hab; have := of_decide_eq_true hbc
      simp [show a ≠ c by omega, show a ≤ c by omega]

private lemma listLe_total : ∀ a b : List ℕ, (listLe a b || listLe b a) = true
  | [], _ | _ :: _, [] => by simp [listLe]
  | a :: as, b :: bs => by
    simp only [listLe]; by_cases h : a = b
    · subst h; simp only [beq_self_eq_true, ↓reduceIte]; exact listLe_total as bs
    · simp only [beq_iff_eq, h, Ne.symm h, ↓reduceIte]; rcases Nat.le_total a b with h1 | h1 <;>
        simp [h1]

private lemma listLe_antisymm : ∀ a b : List ℕ, listLe a b = true → listLe b a = true → a = b
  | [], [], _, _ => rfl | [], _ :: _, _, h | _ :: _, [], h, _ => by simp [listLe] at h
  | a :: as, b :: bs, hab, hba => by
    simp only [listLe] at hab hba; by_cases h : a = b
    · subst h; simp only [beq_self_eq_true, ↓reduceIte] at hab hba
      rw [listLe_antisymm as bs hab hba]
    · simp only [beq_iff_eq, h, Ne.symm h, ↓reduceIte] at hab hba
      have := of_decide_eq_true hab; have := of_decide_eq_true hba; omega

/-- Multiset of sorted 3-element rank lists over all 2-dimensional subplanes (for `k = 3`). -/
@[expose] def subplaneRankMultiset (m : ℕ) (Brows : List (List ℕ)) : List (List ℕ) :=
  let ranks := (List.range 8).tail.map fun c ↦
    m - Nat.log2 (kerCountBits m (linCombRowsBits m Brows c))
  ((List.range 8).tail.map fun w ↦ (((List.range 8).tail.zip ranks).filterMap fun (c, r) ↦
    if dotBits w c then none else some r).mergeSort).mergeSort listLe

private noncomputable def subplaneTriple {m : ℕ} (S : Fin 3 → AltMatrixF2 m)
    (w : Fin 3 → ZMod 2) : List ℕ := by
  classical
  exact (Multiset.map (fun c : Fin 3 → ZMod 2 ↦ (∑ r : Fin 3, c r • (S r).1).rank)
    (Finset.univ.filter (fun c : Fin 3 → ZMod 2 ↦ c ≠ 0 ∧ w ⬝ᵥ c = 0)).val).sort (· ≤ ·)

private lemma subplaneRankMultiset_eq_multiset {m : ℕ} (hm : m ≤ 6) (S : Fin 3 → AltMatrixF2 m) :
    (subplaneRankMultiset m (toSeqRows S) : Multiset (List ℕ)) =
      Multiset.map (subplaneTriple S)
        (Finset.univ.filter (fun w : Fin 3 → ZMod 2 ↦ w ≠ 0)).val := by
  classical
  have hfm (l : List ℕ) (f : ℕ → ℕ) (p : ℕ → Bool) : ((l.zip (l.map f)).filterMap fun (c, r) ↦
      if p c then none else some r) = (l.filter fun c ↦ !p c).map f := by
    induction l with | nil => rfl | cons x xs ih =>
      simp only [List.map_cons, List.zip_cons_cons, List.filterMap_cons, List.filter_cons]
      cases p x <;> simp [ih]
  rw [subplaneRankMultiset, Multiset.coe_eq_coe.mpr (List.mergeSort_perm _ listLe)]
  simp only [hfm]; rw [show (Finset.univ.filter (fun g : Fin 3 → ZMod 2 ↦ g ≠ 0)).val =
      Multiset.map (ofBits 3) ((List.range 8).tail : Multiset ℕ) by
      simpa using finset_filter_val_eq_map_ofBits (k := 3) (fun _ ↦ True) (fun _ ↦ true)
        fun _ ↦ rfl, Multiset.map_map, Multiset.map_coe]
  congr 1; refine List.map_congr_left fun w hw ↦ ?_
  have hvw : w = vecBits (ofBits 3 w) := (vecBits_ofBits (mem_tail_range_iff.mp hw).2).symm
  let raw := ((List.range 8).tail.filter fun c ↦ !dotBits w c).map fun c ↦
    m - Nat.log2 (kerCountBits m (linCombRowsBits m (toSeqRows S) c))
  have hmult : Multiset.map (fun c : Fin 3 → ZMod 2 ↦ (∑ r : Fin 3, c r • (S r).1).rank)
        (Finset.univ.filter (fun c : Fin 3 → ZMod 2 ↦ c ≠ 0 ∧ ofBits 3 w ⬝ᵥ c = 0)).val =
      (raw.mergeSort : Multiset ℕ) := by
    rw [Multiset.coe_eq_coe.mpr (List.mergeSort_perm raw _), finset_filter_val_eq_map_ofBits
        (k := 3) (fun c ↦ ofBits 3 w ⬝ᵥ c = 0) (fun c ↦ !dotBits w c) (fun c ↦ by
          conv_lhs => rw [hvw, dotBits_vecBits (by decide : 3 ≤ 6)]
          rcases zmod2_cases (ofBits 3 w ⬝ᵥ c) with h0 | h0 <;> simp [h0]), Multiset.map_map]
    exact map_rank_eq_map_kerCountBits hm S _ fun c hc ↦
      (mem_tail_range_iff.mp (List.mem_filter.mp hc).1).2
  exact (multiset_sort_le_eq hmult (mergeSort_nat_pairwise raw)).symm

theorem subplaneRankMultiset_eq_of_congr {m : ℕ} (hm : m ≤ 6) {B C : Fin 3 → AltMatrixF2 m}
    (hliB : LinearIndependent (ZMod 2) B) (hliC : LinearIndependent (ZMod 2) C)
    (hcongr : AreCongruentAltSubspaces
      (Submodule.span (ZMod 2) (Set.range B)) (Submodule.span (ZMod 2) (Set.range C))) :
    subplaneRankMultiset m ((List.finRange 3).map fun r ↦ matRowsBits (B r).1) =
      subplaneRankMultiset m ((List.finRange 3).map fun r ↦ matRowsBits (C r).1) := by
  classical
  obtain ⟨A, hA⟩ := hcongr
  let eB := linearEquivSpanOfLI B hliB; let eC := linearEquivSpanOfLI C hliC
  let L : (Fin 3 → ZMod 2) ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) := eC.trans
    (((altMatrixCongrEquiv A).submoduleMap (Submodule.span (ZMod 2) (Set.range C))).trans
      ((LinearEquiv.ofEq _ _ hA).trans eB.symm))
  have hrank_L (c : Fin 3 → ZMod 2) :
      (∑ r : Fin 3, L c r • (B r).1).rank = (∑ r : Fin 3, c r • (C r).1).rank := by
    have hr := congrArg (fun X : AltMatrixF2 m ↦ X.1.rank)
      (by simp [L] : (eB (L c)).1 = altMatrixCongrEquiv A (eC c).1)
    change (Fintype.linearCombination (ZMod 2) B (L c)).1.rank =
      (altMatrixCongrEquiv A (Fintype.linearCombination (ZMod 2) C c)).1.rank at hr
    rw [rank_altMatrixCongrEquiv, Fintype.linearCombination_apply,
      Fintype.linearCombination_apply] at hr; simpa [Submodule.coe_sum, SetLike.val_smul] using hr
  let M := LinearMap.toMatrix' L.toLinearMap; let N := LinearMap.toMatrix' L.symm.toLinearMap
  have hNM : N * M = 1 := toMatrix'_symm_mul L; have hMN : M * N = 1 := toMatrix'_symm_mul L.symm
  let φ : (Fin 3 → ZMod 2) ≃ (Fin 3 → ZMod 2) := ⟨(Nᵀ *ᵥ ·), (Mᵀ *ᵥ ·),
    fun w ↦ by dsimp; rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hNM, Matrix.transpose_one,
      Matrix.one_mulVec], fun w ↦ by dsimp; rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hMN,
      Matrix.transpose_one, Matrix.one_mulVec]⟩
  have hφ_dot (w c : Fin 3 → ZMod 2) : φ w ⬝ᵥ L c = w ⬝ᵥ c := by
    change (Nᵀ *ᵥ w) ⬝ᵥ L.toLinearMap c = w ⬝ᵥ c
    rw [← LinearMap.toMatrix'_mulVec L.toLinearMap c, Matrix.mulVec_transpose,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hNM, Matrix.vecMul_one]
  have hφ_ne (w : Fin 3 → ZMod 2) : φ w ≠ 0 ↔ w ≠ 0 := not_congr
    ⟨fun h ↦ by have h0 := congrArg φ.symm h; rw [φ.symm_apply_apply] at h0; simpa [φ] using h0,
      fun h ↦ by simp [φ, h]⟩
  have htriple (w : Fin 3 → ZMod 2) : subplaneTriple B (φ w) = subplaneTriple C w := by
    simp only [subplaneTriple, finset_filter_map_equiv L.toEquiv (p := fun c ↦ c ≠ 0 ∧ w ⬝ᵥ c = 0)
      (q := fun c' ↦ c' ≠ 0 ∧ φ w ⬝ᵥ c' = 0) fun c ↦ and_congr (map_ne_zero_iff L L.injective)
        (by simp [hφ_dot w c]), Finset.map_val, Multiset.map_map]
    exact congrArg (Multiset.sort · (· ≤ ·)) (Multiset.map_congr rfl fun c _ ↦ hrank_L c)
  have hmult : (subplaneRankMultiset m (toSeqRows B) : Multiset (List ℕ)) =
      (subplaneRankMultiset m (toSeqRows C) : Multiset (List ℕ)) := by
    rw [subplaneRankMultiset_eq_multiset hm B, subplaneRankMultiset_eq_multiset hm C]
    (conv_lhs => rw [finset_filter_map_equiv φ (p := (· ≠ 0)) (q := (· ≠ 0)) hφ_ne, Finset.map_val,
      Multiset.map_map]); exact Multiset.map_congr rfl fun w _ ↦ htriple w
  exact List.Perm.eq_of_pairwise (fun a b _ _ ↦ listLe_antisymm a b) (List.pairwise_mergeSort
    listLe_trans listLe_total _) (List.pairwise_mergeSort listLe_trans listLe_total _)
    (Multiset.coe_eq_coe.mp hmult)

/-- Check nondegeneracy of a matrix tuple via bitmask radical count `= 1`. -/
@[expose] def isNondegenerateBits (m : ℕ) (Brows : List (List ℕ)) : Bool :=
  (List.range (2 ^ m)).countP (fun v ↦ Brows.all fun rows ↦ matMulVecBits rows v == 0) == 1

theorem isNondegenerate_of_radCountBits {m k : ℕ} (hm : m ≤ 6) (B : Fin k → AltMatrixF2 m)
    (h : ((List.range (2 ^ m)).countP
      (fun v ↦ (toSeqRows B).all fun rows ↦ matMulVecBits rows v == 0) == 1) = true) :
    (altHorizConcat B).rank = m := by
  classical
  have h1 := beq_iff_eq.mp h
  rw [countP_range_vecBits _ (fun y ↦ decide (y ∈ altSeqRadical B)) fun y ↦ by
      rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, mem_altSeqRadical_iff]
      refine ⟨fun hall r ↦ ?_, fun hrad rows hr ↦ ?_⟩
      · have heq := beq_iff_eq.mp (hall _ (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩))
        rw [matMulVecBits_vecBits hm] at heq; exact vecBits_injective (heq.trans vecBits_zero.symm)
      · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hr
        rw [beq_iff_eq, matMulVecBits_vecBits hm, hrad r, vecBits_zero],
    Nat.card_congr (Equiv.subtypeEquivRight (q := (· ∈ altSeqRadical B)) fun _ ↦
      decide_eq_true_iff), natCard_submodule_zmod2] at h1
  exact (rank_altHorizConcat_eq_iff_radical_eq_bot B).mpr
    (Submodule.finrank_eq_zero.mp (Nat.pow_right_injective (by decide : 1 < 2) h1))

end BitmaskLinearAlgebra

end Papers.arxiv_2510_05848

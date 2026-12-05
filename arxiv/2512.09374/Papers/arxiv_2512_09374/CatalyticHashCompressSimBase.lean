module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.CatalyticHashCompressQuery
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simulation Base Helpers for the Catalytic Hash-Compression Machine

Provides mask/index/bit-reading equivalence lemmas (`nthValIdx_eq_filter_getD`,
`hcFreeBitPos_eq_freeBitPos`, `goodPrefixFromTape_eq_map_nthValIdx`, `readFreeWord_testBit_eq`),
virtual query semantics and 1-step `QReaderSpecAt` verification (`hcVirtualQuery`,
`hcQReader_spec`), compositional execution segments (`HCSeg`), and uniform `O(log n)` state-size
and query-length bounds (`hc_state_size_bounds`, `hc_qlen_bound`).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity

/-! ### 1. Pure Helpers for `decodeMask`, `nthValIdx`, `countGoodBefore`, and Bit Reading -/

section MaskAndBitHelpers

theorem decodeMask_length (mask : List ℕ) : (decodeMask mask).length = mask.length := by
  simp [decodeMask_eq]

theorem decodeMask_getD {mask : List ℕ} {j : ℕ} (hj : j < mask.length) :
    (decodeMask mask).getD j none =
      if mask.getD j 0 = 1 then some false
      else if mask.getD j 0 = 2 then some true
      else none := by
  simp only [decodeMask_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]

theorem decodeMask_append_singleton (mask : List ℕ) (v : ℕ) :
    decodeMask (mask ++ [v]) =
      decodeMask mask ++ [if v = 1 then some false else if v = 2 then some true else none] := by
  simp [decodeMask_eq]

theorem nthValStep_iter (target : ℕ) (mask : List ℕ) (idx : ℕ) :
    ∀ k ≤ mask.length,
      let f := (List.range k).filter fun j => mask.getD j 0 == target
      (nthValStep target)^[k] ((mask, idx), (0, 0, mask.length)) =
        ((mask, idx), (k, f.length, f.getD idx mask.length)) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    dsimp only [nthValStep_eq]
    rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
    set f := (List.range k).filter fun j => mask.getD j 0 == target
    by_cases ht : mask.getD k 0 = target
    · simp only [ht, beq_self_eq_true, ↓reduceIte, List.length_append, List.length_singleton]
      congr 1; congr 1; congr 1
      by_cases hsi : f.length = idx
      · subst hsi
        simp only [↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      · simp only [hsi, ↓reduceIte, List.getD_eq_getElem?_getD]
        by_cases hlt : idx < f.length
        · rw [List.getElem?_append_left hlt]
        · have hgt : f.length < idx := by omega
          have h1 : [k][idx - f.length]? = none := List.getElem?_eq_none (by simp; omega)
          have h2 : f[idx]? = none := List.getElem?_eq_none (by omega)
          rw [List.getElem?_append_right hgt.le, h1, h2]
    · have hbf : (mask.getD k 0 == target) = false := beq_false_of_ne ht
      simp only [ht, hbf, ↓reduceIte, Bool.false_eq_true, List.append_nil]

theorem nthValIdx_eq_filter_getD (target : ℕ) (mask : List ℕ) (idx : ℕ) :
    nthValIdx target mask idx =
      ((List.range mask.length).filter fun j => mask.getD j 0 == target).getD idx mask.length := by
  dsimp only [nthValIdx_eq]
  rw [nthValStep_iter target mask idx mask.length le_rfl]

theorem nthValIdx_one_eq_nthBadIdx {mask : List ℕ} {idx : ℕ}
    (hidx : idx < ((List.range mask.length).filter fun j =>
      (decodeMask mask).getD j none == some false).length) :
    nthValIdx 1 mask idx = nthBadIdx (decodeMask mask) idx := by
  rw [nthValIdx_eq_filter_getD, nthBadIdx_eq, decodeMask_length]
  have hflt : (List.range mask.length).filter (fun j => mask.getD j 0 == 1) =
      (List.range mask.length).filter fun j => (decodeMask mask).getD j none == some false := by
    refine List.filter_congr fun j hj => ?_
    have hlt : j < mask.length := List.mem_range.mp hj
    rw [decodeMask_getD hlt]
    by_cases h1 : mask.getD j 0 = 1
    · simp only [h1, ↓reduceIte]; rfl
    · by_cases h2 : mask.getD j 0 = 2
      · simp only [h2, ↓reduceIte]; rfl
      · simp only [h1, h2, ↓reduceIte, beq_false_of_ne h1]; rfl
  rw [hflt, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hidx]
  rfl

theorem hcFreeBitPos_eq_freeBitPos {mask : List ℕ} {b s j : ℕ}
    (hdiv : j / s < ((List.range mask.length).filter fun k =>
      (decodeMask mask).getD k none == some false).length) :
    hcFreeBitPos mask b s j = freeBitPos (decodeMask mask) b s j := by
  dsimp only [hcFreeBitPos_eq, freeBitPos_eq]
  rw [nthValIdx_one_eq_nthBadIdx hdiv]

theorem countGoodStep_iter (mask : List ℕ) (k : ℕ) :
    ∀ t ≤ mask.length,
      countGoodStep^[t] ((mask, k), (0, 0)) =
        ((mask, k), (t, ((List.range (min t k)).filter fun j => mask.getD j 0 == 2).length)) := by
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    dsimp only [countGoodStep_eq]
    by_cases htk : t < k
    · have hmin1 : min (t + 1) k = t + 1 := Nat.min_eq_left htk
      have hmin2 : min t k = t := Nat.min_eq_left htk.le
      rw [hmin1, hmin2, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
      simp only [htk, ↓reduceIte]
      by_cases h2 : mask.getD t 0 = 2
      · simp only [h2, beq_self_eq_true, ↓reduceIte, List.length_append, List.length_singleton]
      · have hbf : (mask.getD t 0 == 2) = false := beq_false_of_ne h2
        simp only [h2, hbf, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    · have hmin1 : min (t + 1) k = k := Nat.min_eq_right (by omega)
      have hmin2 : min t k = k := Nat.min_eq_right (by omega)
      simp only [htk, ↓reduceIte, hmin1, hmin2]

theorem countGoodBefore_eq (mask : List ℕ) (k : ℕ) :
    countGoodBefore mask k =
      ((List.range (min mask.length k)).filter fun j => mask.getD j 0 == 2).length := by
  dsimp only [countGoodBefore_iter_eq]
  rw [countGoodStep_iter mask k mask.length le_rfl]

theorem countGoodBefore_eq_good_filter {mask : List ℕ} {k : ℕ} (hk : k ≤ mask.length) :
    countGoodBefore mask k =
      ((List.range k).filter fun j => (decodeMask mask).getD j none == some true).length := by
  rw [countGoodBefore_eq, Nat.min_eq_right hk]
  congr 1
  refine List.filter_congr fun j hj => ?_
  have hlt : j < mask.length := lt_of_lt_of_le (List.mem_range.mp hj) hk
  rw [decodeMask_getD hlt]
  by_cases h1 : mask.getD j 0 = 1
  · simp only [h1, ↓reduceIte]; rfl
  · by_cases h2 : mask.getD j 0 = 2
    · simp only [h2, ↓reduceIte]; rfl
    · simp only [h1, h2, ↓reduceIte, beq_false_of_ne h2]; rfl

theorem filter_good_take_getD {mask : List ℕ} {k slot : ℕ} (hk : k ≤ mask.length)
    (hslot : slot < countGoodBefore mask k) :
    nthValIdx 2 mask slot =
      ((List.range k).filter fun j => (decodeMask mask).getD j none == some true).getD slot 0 := by
  rw [nthValIdx_eq_filter_getD]
  have hsplit : List.range mask.length =
      List.range k ++ (List.range (mask.length - k)).map (· + k) := by
    have : mask.length = k + (mask.length - k) := by omega
    conv_lhs => rw [this, List.range_add]
    congr 1; apply List.map_congr_left; intro a _; omega
  rw [hsplit, List.filter_append]
  have hfilt_eq : (List.range k).filter (fun j => mask.getD j 0 == 2) =
      (List.range k).filter fun j => (decodeMask mask).getD j none == some true := by
    refine List.filter_congr fun j hj => ?_
    have hlt : j < mask.length := lt_of_lt_of_le (List.mem_range.mp hj) hk
    rw [decodeMask_getD hlt]
    by_cases h1 : mask.getD j 0 = 1
    · simp only [h1, ↓reduceIte]; rfl
    · by_cases h2 : mask.getD j 0 = 2
      · simp only [h2, ↓reduceIte]; rfl
      · simp only [h1, h2, ↓reduceIte, beq_false_of_ne h2]; rfl
  rw [hfilt_eq]
  rw [countGoodBefore_eq_good_filter hk] at hslot
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hslot,
    List.getElem?_eq_getElem hslot]
  rfl

theorem goodPrefixFromTape_eq_map_nthValIdx {catLen : ℕ} (τ : Fin catLen → Bool)
    (mask : List ℕ) (b k : ℕ) (hk : k ≤ mask.length) :
    (List.range (countGoodBefore mask k)).map
        (fun slot => readBits τ (nthValIdx 2 mask slot * b) b) =
      goodPrefixFromTape τ (decodeMask mask) b k := by
  dsimp only [goodPrefixFromTape_eq]
  set f := (List.range k).filter fun j => (decodeMask mask).getD j none == some true
  have hlen : countGoodBefore mask k = f.length := countGoodBefore_eq_good_filter hk
  refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  have hslot : i < countGoodBefore mask k := by simpa using hi1
  rw [filter_good_take_getD hk hslot]
  congr 1; congr 1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ hslot), Option.getD_some]

theorem tail_iterate_headD {w : List Bool} {pos : ℕ} (hpos : pos < w.length) :
    ((List.tail)^[pos] w).headD false = w[pos] := by
  induction pos generalizing w with
  | zero =>
    cases w with
    | nil => simp at hpos
    | cons a xs => rfl
  | succ pos ih =>
    cases w with
    | nil => simp at hpos
    | cons a xs =>
      rw [Function.iterate_succ_apply]
      exact ih (by simpa using hpos)

private theorem testBit_add_two_pow_lt {a k j : ℕ} (hj : j < k) :
    (a + 2 ^ k).testBit j = a.testBit j := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ k = 2 ^ j * (2 * 2 ^ (k - j - 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  rw [hpow, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero (by positivity)),
    Nat.add_mul_mod_self_left]

private theorem testBit_add_two_pow_self {a k : ℕ} (ha : a < 2 ^ k) :
    (a + 2 ^ k).testBit k = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : (a + 2 ^ k) / 2 ^ k = 1 := by
    rw [Nat.add_div_right a (Nat.pos_of_ne_zero (by positivity)), Nat.div_eq_of_lt ha]
  simp [hdiv]

private theorem testBit_false_of_lt_pow_sb {a k : ℕ} (ha : a < 2 ^ k) : a.testBit k = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt ha]; simp

theorem readFreeWord_testBit_eq {catLen : ℕ} (τ : Fin catLen → Bool)
    {mask : List ℕ} {b s slot j : ℕ}
    (hs_pos : 0 < s) (hsb : s ≤ b) (hj : j < b)
    (hcap : (slot + 1) * b ≤
      ((List.range mask.length).filter fun k =>
        (decodeMask mask).getD k none == some false).length * s)
    (hcat : mask.length * b ≤ catLen) :
    (readFreeWord τ (decodeMask mask) b s slot).testBit j =
      τ ⟨hcFreeBitPos mask b s (slot * b + j), by
        have hdiv0 : (slot * b + j) / s <
            ((List.range mask.length).filter fun k =>
              (decodeMask mask).getD k none == some false).length :=
          Nat.div_lt_of_lt_mul (by
            rw [Nat.mul_comm s]
            have : slot * b + j < (slot + 1) * b := by rw [Nat.add_mul, one_mul]; omega
            exact lt_of_lt_of_le this hcap)
        rw [hcFreeBitPos_eq_freeBitPos hdiv0]
        have hlt := freeBitPos_lt hs_pos hsb (by rwa [decodeMask_length])
        rw [decodeMask_length] at hlt; omega⟩ := by
  have hdiv_j : (slot * b + j) / s <
      ((List.range mask.length).filter fun k =>
        (decodeMask mask).getD k none == some false).length :=
    Nat.div_lt_of_lt_mul (by
      rw [Nat.mul_comm s]
      have : slot * b + j < (slot + 1) * b := by rw [Nat.add_mul, one_mul]; omega
      exact lt_of_lt_of_le this hcap)
  have hpos_lt : ∀ u < b, freeBitPos (decodeMask mask) b s (slot * b + u) < catLen := fun u hu => by
    have hdiv : (slot * b + u) / s <
        ((List.range (decodeMask mask).length).filter fun k =>
          (decodeMask mask).getD k none == some false).length :=
      Nat.div_lt_of_lt_mul (by
        rw [decodeMask_length, Nat.mul_comm s]
        have : slot * b + u < (slot + 1) * b := by rw [Nat.add_mul, one_mul]; omega
        exact lt_of_lt_of_le this hcap)
    have hlt := freeBitPos_lt hs_pos hsb hdiv
    rw [decodeMask_length] at hlt; omega
  let stepFn := fun (acc u : ℕ) =>
    let p := freeBitPos (decodeMask mask) b s (slot * b + u)
    let bit := if hp : p < catLen then (τ ⟨p, hp⟩).toNat else 0
    acc + bit * 2 ^ u
  have hbound : ∀ k, (List.range k).foldl stepFn 0 < 2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [stepFn]
      have hbit_le : (if hp : freeBitPos (decodeMask mask) b s (slot * b + k) < catLen then
          (τ ⟨freeBitPos (decodeMask mask) b s (slot * b + k), hp⟩).toNat else 0) ≤ 1 := by
        split_ifs with hp
        · cases τ ⟨_, hp⟩ <;> simp
        · simp
      have hmul : (if hp : freeBitPos (decodeMask mask) b s (slot * b + k) < catLen then
          (τ ⟨freeBitPos (decodeMask mask) b s (slot * b + k), hp⟩).toNat else 0) * 2 ^ k ≤ 2 ^ k :=
        (Nat.mul_le_mul_right _ hbit_le).trans (by simp)
      have hsum := Nat.add_lt_add_of_lt_of_le ih hmul
      rw [pow_succ']; exact lt_of_lt_of_le hsum (by omega)
  have hgen : ∀ k ≤ b, j < k →
      ((List.range k).foldl stepFn 0).testBit j =
        τ ⟨freeBitPos (decodeMask mask) b s (slot * b + j), hpos_lt j hj⟩ := by
    intro k hk hjk
    induction k with
    | zero => omega
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [stepFn]
      have hlt_k := hbound k
      have hpk := hpos_lt k (by omega)
      simp only [hpk, ↓reduceDIte]
      by_cases hjlt : j < k
      · have hrec := ih (by omega) hjlt
        cases τ ⟨freeBitPos (decodeMask mask) b s (slot * b + k), hpk⟩
        · simp only [Bool.toNat_false, zero_mul, add_zero]
          exact hrec
        · simp only [Bool.toNat_true, one_mul]
          rw [testBit_add_two_pow_lt hjlt, hrec]
      · have hjeq : j = k := by omega
        subst hjeq
        cases hbit : τ ⟨freeBitPos (decodeMask mask) b s (slot * b + j), hpk⟩
        · simp only [Bool.toNat_false, zero_mul, add_zero]
          exact testBit_false_of_lt_pow_sb hlt_k
        · simp only [Bool.toNat_true, one_mul]
          exact testBit_add_two_pow_self hlt_k
  have hfin := hgen b le_rfl hj
  simpa only [readFreeWord_eq, stepFn, hcFreeBitPos_eq_freeBitPos hdiv_j] using hfin

theorem encList_encNat_mask_le {mask : List ℕ} (hval : ∀ v ∈ mask, v ≤ 2) :
    (encList encNat mask).length ≤ 5 * mask.length := by
  induction mask with
  | nil => simp
  | cons v rest ih =>
    rw [encList_cons, List.length_append, List.length_cons]
    have hv : v ≤ 2 := hval v (List.mem_cons_self ..)
    have hfr : (frame (encNat v)).length ≤ 5 := by
      have hlen : (encNat v).length ≤ 2 := by
        interval_cases v <;> decide
      have : (frame (encNat v)).length = 2 * (encNat v).length + 1 := by simp
      omega
    have hrest := ih fun u hu => hval u (List.mem_cons_of_mem v hu)
    omega

end MaskAndBitHelpers

/-! ### 2. Virtual Query Semantics and 1-Step `QReaderSpecAt` -/

section VirtualQuery

/-- Virtual query word read by `hcQInit` from `(x, st, τ)`. -/
@[expose] def hcVirtualQuery (x : List Bool) {c1 : ℕ} (st : HCState) (τ : Fin c1 → Bool) :
    List Bool :=
  let (_, b, s, Δ, _, _) := st.1
  let mask := st.2.2.1
  let (isEval, useFree, m, cand) := hcQueryMeta st
  let hs := (List.range m).map fun slot =>
    if useFree then readFreeWord τ (decodeMask mask) b s slot
    else readBits τ (nthValIdx 2 mask slot * b) b
  hashCompQuery isEval x Δ b hs cand

/-- Uniform 1-step `QReaderSpecAt` verification for `hashCompMachine`. -/
theorem hcQReader_spec (c : ℕ) (ℓFn ΔFn : ℕ → ℕ) {c1 Smax PosMax : ℕ}
    (x : List Bool) (st : HCState) (τ : Fin c1 → Bool)
    (hn : st.1.1 = x.length)
    (hs_pos : 0 < st.1.2.2.1) (hsb : st.1.2.2.1 ≤ st.1.2.1)
    (hcat : st.2.2.1.length * st.1.2.1 ≤ c1)
    (hpos_x : x.length ≤ PosMax) (hpos_c : c1 ≤ PosMax)
    (hreadOk :
      let (_, b, s, _, _, _) := st.1
      let mask := st.2.2.1
      let (_, useFree, m, _) := hcQueryMeta st
      if useFree then
        m * b ≤ ((List.range mask.length).filter fun k =>
          (decodeMask mask).getD k none == some false).length * s
      else
        ∀ slot < m, nthValIdx 2 mask slot < mask.length)
    (hS : ∀ pos ≤ (hcVirtualQuery x st τ).length,
      (encHCQState (hcQInit (st, pos))).length ≤ Smax ∧
      (encHCQState (true, none, none)).length ≤ Smax ∧
      (encHCQState (true, some false, none)).length ≤ Smax ∧
      (encHCQState (true, some true, none)).length ≤ Smax) :
    (hashCompMachine c ℓFn ΔFn).QReaderSpecAt
      encHCQState x (hcVirtualQuery x) st τ 1 Smax PosMax := by
  intro pos hpos
  rcases st with ⟨⟨n, b, s, Δ, q, t⟩, regs, mask, ansBit, useFree0⟩
  dsimp only at hn hs_pos hsb hcat hreadOk
  subst hn
  set qm := hcQueryMeta ((x.length, b, s, Δ, q, t), regs, mask, ansBit, useFree0)
  rcases hqm : qm with ⟨isEval, useFree, m, cand⟩
  set hs := (List.range m).map fun slot =>
    if useFree then readFreeWord τ (decodeMask mask) b s slot
    else readBits τ (nthValIdx 2 mask slot * b) b
  set fhdr := frame (encHCHdr (isEval, x.length, Δ, b, m, cand))
  have hqeq : hcVirtualQuery x ((x.length, b, s, Δ, q, t), regs, mask, ansBit, useFree0) τ =
      fhdr ++ (x ++ encodeHashList b hs) := by
    unfold hcVirtualQuery; dsimp only [hashCompQuery_eq]
    rw [show hcQueryMeta ((x.length, b, s, Δ, q, t), regs, mask, ansBit, useFree0) =
      (isEval, useFree, m, cand) from hqm]
    dsimp only
    rw [encPair_apply, encBits_apply]
    simp only [List.length_map, List.length_range, fhdr, hs]
  have hhslen : (encodeHashList b hs).length = m * b := by
    rw [length_encodeHashList]; simp [hs]
  have hqinit_eq : hcQInit (((x.length, b, s, Δ, q, t), regs, mask, ansBit, useFree0), pos) =
      if pos < fhdr.length then (true, some (((List.tail)^[pos] fhdr).headD false), none)
      else if pos < fhdr.length + x.length then (false, none, some (.readInput (pos - fhdr.length)))
      else if pos < fhdr.length + x.length + m * b then
        let j := pos - (fhdr.length + x.length)
        let catIdx :=
          if useFree then hcFreeBitPos mask b s j
          else nthValIdx 2 mask (j / b) * b + j % b
        (false, none, some (.readCat catIdx))
      else (true, none, none) := by
    dsimp only [hcQInit_eq]
    rw [show hcQueryMeta ((x.length, b, s, Δ, q, t), regs, mask, ansBit, useFree0) =
      (isEval, useFree, m, cand) from hqm]
  have hSpos := hS pos hpos
  by_cases h1 : pos < fhdr.length
  · refine ⟨0, Nat.zero_le 1, ?_, fun _ h => by omega, ?_, fun j hj => ?_, fun _ h => by omega⟩
    · simp [hashCompMachine_eq, hcQMachine_eq, hqinit_eq, h1]
    · simp only [Function.iterate_zero, id_eq, hashCompMachine_eq, hqinit_eq, h1, ↓reduceIte, hqeq]
      rw [List.getElem?_append_left h1, List.getElem?_eq_getElem h1, tail_iterate_headD h1]
    · obtain rfl : j = 0 := by omega
      exact hSpos.1
  · by_cases h2 : pos < fhdr.length + x.length
    · refine ⟨1, le_rfl, ?_, fun j hj => ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩
      · simp [hashCompMachine_eq, hcQMachine_eq, CatalyticOracleQueryMachine.step_eq, hqinit_eq, h1,
        h2]
      · obtain rfl : j = 0 := by omega
        simp [hashCompMachine_eq, hcQMachine_eq, hqinit_eq, h1, h2]
      · simp only [Function.iterate_one, hashCompMachine_eq, hcQMachine_eq,
          CatalyticOracleQueryMachine.step_eq, hqinit_eq, h1, h2, ↓reduceIte, Bool.false_eq_true,
          Option.getD_some, execCatOpSem_eq, hqeq]
        rw [List.getElem?_append_right (Nat.le_of_not_lt h1),
          List.getElem?_append_left (by omega)]
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
        · exact hSpos.1
        · simp only [Function.iterate_one, hashCompMachine_eq, hcQMachine_eq,
            CatalyticOracleQueryMachine.step_eq, hqinit_eq, h1, h2, ↓reduceIte, Bool.false_eq_true,
            Option.getD_some, execCatOpSem_eq]
          cases hx : x[pos - fhdr.length]? with
          | none => exact hSpos.2.1
          | some bv => cases bv <;> [exact hSpos.2.2.1; exact hSpos.2.2.2]
      · obtain rfl : j = 0 := by omega
        simp only [Function.iterate_zero, id_eq, hashCompMachine_eq, hcQMachine_eq, hqinit_eq, h1,
          h2,
          ↓reduceIte, Option.getD_some, CatOp.IsReadOnly_eq, CatOp.scanPos_eq, reduceCtorEq,
          false_implies, implies_true, and_true, true_and]
        omega
    · by_cases h3 : pos < fhdr.length + x.length + m * b
      · set j := pos - (fhdr.length + x.length)
        have hjlt : j < m * b := by omega
        have hbpos : 0 < b := lt_of_lt_of_le hs_pos hsb
        have hdiv_lt : j / b < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hjlt)
        have hmod_lt : j % b < b := Nat.mod_lt j hbpos
        have hcatIdx_lt : (if useFree then hcFreeBitPos mask b s j
            else nthValIdx 2 mask (j / b) * b + j % b) < c1 := by
          rw [hqm] at hreadOk
          split_ifs with huf
          · simp only [huf, ↓reduceIte] at hreadOk
            have hdiv0 : j / s < ((List.range mask.length).filter fun k =>
                (decodeMask mask).getD k none == some false).length :=
              Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm s]; exact lt_of_lt_of_le hjlt hreadOk)
            rw [hcFreeBitPos_eq_freeBitPos hdiv0]
            have hlt := freeBitPos_lt hs_pos hsb (by rwa [decodeMask_length])
            rw [decodeMask_length] at hlt; omega
          · simp only [huf, Bool.false_eq_true, ↓reduceIte] at hreadOk
            have hnv := hreadOk (j / b) hdiv_lt
            have hmul : (nthValIdx 2 mask (j / b) + 1) * b ≤ mask.length * b :=
              Nat.mul_le_mul_right b hnv
            rw [Nat.add_mul, one_mul] at hmul; omega
        refine ⟨1, le_rfl, ?_, fun i hi => ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
        · simp [hashCompMachine_eq, hcQMachine_eq, CatalyticOracleQueryMachine.step_eq, hqinit_eq,
            h1, h2, h3]
        · obtain rfl : i = 0 := by omega
          simp [hashCompMachine_eq, hcQMachine_eq, hqinit_eq, h1, h2, h3]
        · simp only [Function.iterate_one, hashCompMachine_eq, hcQMachine_eq,
            CatalyticOracleQueryMachine.step_eq, hqinit_eq, h1, h2, h3, ↓reduceIte,
            Bool.false_eq_true, Option.getD_some, execCatOpSem_eq, hcatIdx_lt, ↓reduceDIte, hqeq]
          rw [List.getElem?_append_right (Nat.le_of_not_lt h1),
            List.getElem?_append_right (by omega),
            show pos - fhdr.length - x.length = j by omega,
            getElem?_encodeHashList hbpos (by simpa [hs] using hjlt)]
          congr 1
          have hget : hs.getD (j / b) 0 =
              if useFree then readFreeWord τ (decodeMask mask) b s (j / b)
              else readBits τ (nthValIdx 2 mask (j / b) * b) b := by
            simp [hs, List.getD_eq_getElem?_getD, hdiv_lt]
          rw [hget]
          rw [hqm] at hreadOk
          split_ifs with huf
          · simp only [huf, ↓reduceIte] at hreadOk
            have hcap : (j / b + 1) * b ≤
                ((List.range mask.length).filter fun k =>
                  (decodeMask mask).getD k none == some false).length * s :=
              (Nat.mul_le_mul_right b hdiv_lt).trans hreadOk
            have hjeq : j / b * b + j % b = j := by
              rw [Nat.mul_comm, Nat.div_add_mod]
            have htb := readFreeWord_testBit_eq τ hs_pos hsb hmod_lt hcap hcat
            rw [htb]
            congr 1
            exact Fin.ext (by dsimp only; rw [hjeq])
          · simp only [huf, Bool.false_eq_true, ↓reduceIte] at hreadOk
            have hnv := hreadOk (j / b) hdiv_lt
            have hbd : nthValIdx 2 mask (j / b) * b + b ≤ c1 := by
              have hmul : (nthValIdx 2 mask (j / b) + 1) * b ≤ mask.length * b :=
                Nat.mul_le_mul_right b hnv
              rw [Nat.add_mul, one_mul] at hmul; omega
            exact (testBit_readBits τ hmod_lt hbd).symm
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
          · exact hSpos.1
          · simp only [Function.iterate_one, hashCompMachine_eq, hcQMachine_eq,
              CatalyticOracleQueryMachine.step_eq, hqinit_eq, h1, h2, h3, ↓reduceIte,
              Bool.false_eq_true, Option.getD_some, execCatOpSem_eq, hcatIdx_lt, ↓reduceDIte]
            cases τ ⟨_, hcatIdx_lt⟩ <;> [exact hSpos.2.2.1; exact hSpos.2.2.2]
        · obtain rfl : i = 0 := by omega
          simp only [Function.iterate_zero, id_eq, hashCompMachine_eq, hcQMachine_eq, hqinit_eq, h1,
            h2,
            h3, ↓reduceIte, Option.getD_some, CatOp.IsReadOnly_eq, CatOp.scanPos_eq,
              CatOp.readCat.injEq,
            true_and]
          exact ⟨hcatIdx_lt.le.trans hpos_c, fun _ h => h ▸ hcatIdx_lt⟩
      · refine ⟨0, Nat.zero_le 1, ?_, fun _ h => by omega, ?_, fun j hj => ?_, fun _ h => by omega⟩
        · simp [hashCompMachine_eq, hcQMachine_eq, hqinit_eq, h1, h2, h3]
        · simp only [Function.iterate_zero, id_eq, hashCompMachine_eq, hqinit_eq, h1, h2, h3,
            ↓reduceIte, hqeq]
          rw [List.getElem?_eq_none]
          simp only [List.length_append, hhslen]; omega
        · obtain rfl : j = 0 := by omega
          exact hSpos.1

end VirtualQuery

/-! ### 3. Compositional Segment Simulation (`HCSeg`) and Uniform Size Bounds -/

section SegmentSimulation

/-- Compositional invariant-preserving execution segment of `M` from `cfg0` to `cfg1`
in `d` steps. -/
@[expose] def HCSeg (M : CatalyticImplicitOracleMachine HCState HCQState) (A : Set (List Bool))
    {c1 : ℕ} (qWord : HCState → (Fin c1 → Bool) → List Bool) (x : List Bool)
    (Smax PosMax QlenMax : ℕ) (cfg0 cfg1 : CatalyticImplicitOracleMachine.Cfg HCState c1)
    (d : ℕ) : Prop :=
  (M.step A qWord x)^[d] cfg0 = cfg1 ∧
  (∀ j < d,
    let cj := (M.step A qWord x)^[j] cfg0
    M.halted cj.state = false ∧
    (encHCState cj.state).length ≤ Smax ∧
    (encHCQState (M.qInit (cj.state, 0))).length ≤ Smax ∧
    (∀ op, M.stepOp cj.state = some op → op.IsOuterAllowed c1 ∧ op.scanPos ≤ PosMax) ∧
    (M.stepOp cj.state = none →
      (qWord cj.state cj.catTape).length ≤ QlenMax ∧
      M.QReaderSpecAt encHCQState x qWord cj.state cj.catTape 1 Smax PosMax))

theorem HCSeg.refl {M : CatalyticImplicitOracleMachine HCState HCQState}
    {A : Set (List Bool)} {c1 : ℕ} {qWord : HCState → (Fin c1 → Bool) → List Bool}
    {x : List Bool} {Smax PosMax QlenMax : ℕ}
    (cfg : CatalyticImplicitOracleMachine.Cfg HCState c1) :
    HCSeg M A qWord x Smax PosMax QlenMax cfg cfg 0 :=
  ⟨rfl, fun _ h => by omega⟩

theorem HCSeg.trans {M : CatalyticImplicitOracleMachine HCState HCQState}
    {A : Set (List Bool)} {c1 : ℕ} {qWord : HCState → (Fin c1 → Bool) → List Bool}
    {x : List Bool} {Smax PosMax QlenMax d₁ d₂ : ℕ}
    {cfg0 cfg1 cfg2 : CatalyticImplicitOracleMachine.Cfg HCState c1}
    (h1 : HCSeg M A qWord x Smax PosMax QlenMax cfg0 cfg1 d₁)
    (h2 : HCSeg M A qWord x Smax PosMax QlenMax cfg1 cfg2 d₂) :
    HCSeg M A qWord x Smax PosMax QlenMax cfg0 cfg2 (d₁ + d₂) := by
  refine ⟨?_, fun j hj => ?_⟩
  · rw [Nat.add_comm, Function.iterate_add_apply, h1.1, h2.1]
  · by_cases hlt : j < d₁
    · exact h1.2 j hlt
    · have hj2 : j - d₁ < d₂ := by omega
      have heq : (M.step A qWord x)^[j] cfg0 = (M.step A qWord x)^[j - d₁] cfg1 := by
        conv_lhs => rw [show j = d₁ + (j - d₁) by omega]
        rw [Nat.add_comm, Function.iterate_add_apply, h1.1]
      simpa only [heq] using h2.2 (j - d₁) hj2

theorem HCSeg.single {M : CatalyticImplicitOracleMachine HCState HCQState}
    {A : Set (List Bool)} {c1 : ℕ} {qWord : HCState → (Fin c1 → Bool) → List Bool}
    {x : List Bool} {Smax PosMax QlenMax : ℕ}
    {cfg0 cfg1 : CatalyticImplicitOracleMachine.Cfg HCState c1}
    (hstep : M.step A qWord x cfg0 = cfg1)
    (hnh : M.halted cfg0.state = false)
    (hS : (encHCState cfg0.state).length ≤ Smax)
    (hSq0 : (encHCQState (M.qInit (cfg0.state, 0))).length ≤ Smax)
    (hOp : ∀ op, M.stepOp cfg0.state = some op → op.IsOuterAllowed c1 ∧ op.scanPos ≤ PosMax)
    (hQ : M.stepOp cfg0.state = none →
      (qWord cfg0.state cfg0.catTape).length ≤ QlenMax ∧
      M.QReaderSpecAt encHCQState x qWord cfg0.state cfg0.catTape 1 Smax PosMax) :
    HCSeg M A qWord x Smax PosMax QlenMax cfg0 cfg1 1 := by
  refine ⟨by simpa using hstep, fun j hj => ?_⟩
  obtain rfl : j = 0 := by omega
  exact ⟨hnh, hS, hSq0, hOp, hQ⟩

private theorem encNat_len_le_of_lt_two_pow_sb {a k : ℕ} (h : a < 2 ^ k) :
    (encNat a).length ≤ k := by
  rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr h

private theorem encNat_len_le_of_le_two_pow_sb {a b : ℕ} (h : a ≤ 2 ^ b) :
    (encNat a).length ≤ b + 1 := by
  have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  exact encNat_len_le_of_lt_two_pow_sb (by rw [pow_succ']; omega)

private theorem encNat_len_le_self_sb (a : ℕ) : (encNat a).length ≤ a := by
  rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self

private theorem encHCQState_const_bounds {Smax : ℕ} (hS : 100 ≤ Smax) :
    (encHCQState (true, none, none)).length ≤ Smax ∧
    (encHCQState (true, some false, none)).length ≤ Smax ∧
    (encHCQState (true, some true, none)).length ≤ Smax := by
  have h1 : (encHCQState (true, none, none)).length ≤ 30 := by decide
  have h2 : (encHCQState (true, some false, none)).length ≤ 30 := by decide
  have h3 : (encHCQState (true, some true, none)).length ≤ 30 := by decide
  omega

private theorem length_encHCQState_true_some (bb : Bool) :
    (encHCQState (true, some bb, none)).length ≤ 30 := by
  cases bb <;> decide

private theorem length_encHCQState_readInput (p : ℕ) :
    (encHCQState (false, none, some (.readInput p))).length ≤ (encNat p).length + 30 := by
  have h0 : (encHCQState (false, none, some (.readInput p))).length =
      (frame (encBool false)).length + ((frame (encOption encBool none)).length +
        (encOption encCatOp (some (.readInput p))).length) := by
    simp only [encHCQState_eq, encPair_apply, List.length_append]
  have h1 : (frame (encBool false)).length ≤ 10 := by decide
  have h2 : (frame (encOption encBool none)).length ≤ 10 := by decide
  have h3 : (encOption encCatOp (some (.readInput p))).length = (encNat p).length + 4 := by
    change (true :: ([true, false, false] ++ encNat p)).length = (encNat p).length + 4
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega
  omega

private theorem length_encHCQState_readCat (p : ℕ) :
    (encHCQState (false, none, some (.readCat p))).length ≤ (encNat p).length + 30 := by
  have h0 : (encHCQState (false, none, some (.readCat p))).length =
      (frame (encBool false)).length + ((frame (encOption encBool none)).length +
        (encOption encCatOp (some (.readCat p))).length) := by
    simp only [encHCQState_eq, encPair_apply, List.length_append]
  have h1 : (frame (encBool false)).length ≤ 10 := by decide
  have h2 : (frame (encOption encBool none)).length ≤ 10 := by decide
  have h3 : (encOption encCatOp (some (.readCat p))).length = (encNat p).length + 4 := by
    change (true :: ([true, false, true] ++ encNat p)).length = (encNat p).length + 4
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega
  omega

private theorem length_encHCParams_le (p : HCParams) {B : ℕ}
    (h1 : (encNat p.1).length ≤ B) (h2 : (encNat p.2.1).length ≤ B)
    (h3 : (encNat p.2.2.1).length ≤ B) (h4 : (encNat p.2.2.2.1).length ≤ B)
    (h5 : (encNat p.2.2.2.2.1).length ≤ B) (h6 : (encNat p.2.2.2.2.2).length ≤ B) :
    (encHCParams p).length ≤ 16 * B + 16 := by
  simp only [encHCParams_eq, length_encPair]
  omega

private theorem length_encHCRegs_le (r : HCRegs) {B : ℕ}
    (h1 : (encNat r.1).length ≤ B) (h2 : (encNat r.2.1).length ≤ B)
    (h3 : (encNat r.2.2.1).length ≤ B) (h4 : (encNat r.2.2.2.1).length ≤ B)
    (h5 : (encNat r.2.2.2.2.1).length ≤ B) (h6 : (encNat r.2.2.2.2.2.1).length ≤ B)
    (h7 : (encNat r.2.2.2.2.2.2.1).length ≤ B) (h8 : (encNat r.2.2.2.2.2.2.2).length ≤ B) :
    (encHCRegs r).length ≤ 32 * B + 32 := by
  simp only [encHCRegs_eq, length_encPair]
  omega

private theorem length_encHCState_le (st : HCState) {Bp Br Bm : ℕ}
    (hp : (encHCParams st.1).length ≤ Bp) (hr : (encHCRegs st.2.1).length ≤ Br)
    (hm : (encList encNat st.2.2.1).length ≤ Bm) :
    (encHCState st).length ≤ 2 * Bp + 2 * Br + 2 * Bm + 16 := by
  simp only [encHCState_eq, length_encPair, encBool_apply, List.length_singleton]
  omega

private theorem hcQInit_len_bound_core (st : HCState) (pos nMax bMax tMax L U Smax : ℕ)
    (hn : st.1.1 ≤ nMax) (hb : st.1.2.1 ≤ bMax) (hs : st.1.2.2.1 ≤ bMax)
    (hpos_or : st.1.2.1 = 0 ∨ (0 < st.1.2.1 ∧ 0 < st.1.2.2.1))
    (hmlen : st.2.2.1.length ≤ tMax)
    (hlen_x : ∀ a ≤ nMax, (encNat a).length ≤ L)
    (ht2 : tMax + 2 ≤ 2 ^ (U + 2)) (hb1 : bMax + 1 ≤ 2 ^ (U + 1))
    (hS : 2 * U + L + 100 ≤ Smax) :
    (encHCQState (hcQInit (st, pos))).length ≤ Smax := by
  rcases st with ⟨⟨n0, b0, s0, Δ0, q0, t0⟩, regs, mask, ansBit, useFree0⟩
  dsimp only at hn hb hs hpos_or hmlen
  dsimp only [hcQInit_eq]
  generalize hcQueryMeta ((n0, b0, s0, Δ0, q0, t0), regs, mask, ansBit, useFree0) = qm
  generalize frame (encHCHdr (qm.1, n0, Δ0, b0, qm.2.2.1, qm.2.2.2)) = fhdr
  have hnv_le : ∀ trg idx, nthValIdx trg mask idx ≤ mask.length := fun trg idx => by
    rw [nthValIdx_eq_filter_getD]
    set f := (List.range mask.length).filter fun u => mask.getD u 0 == trg
    rw [List.getD_eq_getElem?_getD]
    cases h : f[idx]? with
    | none => exact le_rfl
    | some v =>
      have hmem : v ∈ f := List.mem_of_getElem? h
      exact (List.mem_range.mp (List.mem_filter.mp hmem).1).le
  have hcat_bound_fin : ∀ idx : ℕ, idx ≤ (tMax + 2) * (bMax + 1) →
      (encHCQState (false, none, some (.readCat idx))).length ≤ Smax := fun idx hle => by
    have hmul : (tMax + 2) * (bMax + 1) < 2 ^ (2 * U + 8) :=
      (Nat.mul_le_mul ht2 hb1).trans_lt (by
        rw [← pow_add]; exact Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega))
    have hlen : (encNat idx).length ≤ 2 * U + 8 :=
      encNat_len_le_of_lt_two_pow_sb (lt_of_le_of_lt hle hmul)
    calc (encHCQState (false, none, some (.readCat idx))).length
        ≤ (encNat idx).length + 30 := length_encHCQState_readCat idx
      _ ≤ 2 * U + 8 + 30 := Nat.add_le_add_right hlen 30
      _ ≤ Smax := by omega
  split_ifs with h1 h2 h3 huf
  · exact (length_encHCQState_true_some _).trans (by omega)
  · calc (encHCQState (false, none, some (.readInput (pos - fhdr.length)))).length
        ≤ (encNat (pos - fhdr.length)).length + 30 := length_encHCQState_readInput _
      _ ≤ L + 30 := Nat.add_le_add_right (hlen_x _ (by omega)) 30
      _ ≤ Smax := by omega
  · rcases hpos_or with hb0 | ⟨_, hspos⟩
    · rw [hb0, Nat.mul_zero, Nat.add_zero] at h3; exact absurd h3 h2
    refine hcat_bound_fin _ ?_
    dsimp only [hcFreeBitPos_eq]
    have h1' := (hnv_le 1 ((pos - (fhdr.length + n0)) / s0)).trans hmlen
    have hmod : (pos - (fhdr.length + n0)) % s0 ≤ s0 := (Nat.mod_lt _ hspos).le
    have hmul : nthValIdx 1 mask ((pos - (fhdr.length + n0)) / s0) * b0 ≤ tMax * bMax :=
      Nat.mul_le_mul h1' hb
    have hexp : (tMax + 2) * (bMax + 1) = tMax * bMax + tMax + 2 * bMax + 2 := by ring
    omega
  · rcases hpos_or with hb0 | ⟨hbpos, _⟩
    · rw [hb0, Nat.mul_zero, Nat.add_zero] at h3; exact absurd h3 h2
    refine hcat_bound_fin _ ?_
    have h1' := (hnv_le 2 ((pos - (fhdr.length + n0)) / b0)).trans hmlen
    have hmod : (pos - (fhdr.length + n0)) % b0 ≤ b0 := (Nat.mod_lt _ hbpos).le
    have hmul : nthValIdx 2 mask ((pos - (fhdr.length + n0)) / b0) * b0 ≤ tMax * bMax :=
      Nat.mul_le_mul h1' hb
    have hexp : (tMax + 2) * (bMax + 1) = tMax * bMax + tMax + 2 * bMax + 2 := by ring
    omega
  · exact (encHCQState_const_bounds (Smax := Smax) (by omega)).1

/-- Uniform state-size and query-state-size bound when all scalar parameters/registers are bounded
by `max (x.length + 1) (2 ^ b)`, `mask` has entries `≤ 2`, and `mask.length ≤ t`. -/
theorem hc_state_size_bounds {x : List Bool} {c dL b s Δ q t : ℕ}
    (hc : 2 ≤ c) (hdL : 1 ≤ dL)
    (hb : b = c * (Nat.log2 x.length + 1))
    (hs : s = Nat.log2 x.length + 1)
    (hΔ : Δ ≤ dL * (Nat.log2 x.length + 1))
    (hq : q ≤ dL * (Nat.log2 x.length + 1))
    (ht : t ≤ (c + 1) * dL * (Nat.log2 x.length + 1))
    {st : HCState}
    (hP : st.1 = (x.length, b, s, Δ, q, t) ∨
      (st.1.1 ≤ x.length ∧ st.1.2 = (0, 0, 0, 0, 0)))
    (hph : st.2.1.1 ≤ 13)
    (hk : st.2.1.2.1 ≤ max t q)
    (hmG : st.2.1.2.2.1 ≤ q)
    (hbit : st.2.1.2.2.2.1 ≤ b)
    (hval : st.2.1.2.2.2.2.1 ≤ 2 ^ b)
    (hp2 : st.2.1.2.2.2.2.2.1 ≤ 2 ^ b)
    (hcand : st.2.1.2.2.2.2.2.2.1 ≤ 2 ^ b)
    (hcnt : st.2.1.2.2.2.2.2.2.2 ≤ 2 ^ b)
    (hmlen : st.2.2.1.length ≤ t)
    (hmvals : ∀ v ∈ st.2.2.1, v ≤ 2) :
    let L := Nat.log2 x.length + 1
    let Smax := (4000 * (c + 2) * (dL + 1) + 4000) * L
    (encHCState st).length ≤ Smax ∧
    (∀ pos, pos ≤ (2 * (300 * (c + 2) * (dL + 1) * L) + 1) + x.length + q * b →
      (encHCQState (hcQInit (st, pos))).length ≤ Smax) ∧
    (encHCQState (true, none, none)).length ≤ Smax ∧
    (encHCQState (true, some false, none)).length ≤ Smax ∧
    (encHCQState (true, some true, none)).length ≤ Smax := by
  intro L Smax
  have hL1 : 1 ≤ L := Nat.succ_pos _
  set U := (c + 2) * (dL + 1) * L
  have hU_ge_L : L ≤ U := Nat.le_mul_of_pos_left L (Nat.mul_pos (by omega) (by omega))
  have hU_ge_cL : c * L ≤ U := by
    refine Nat.mul_le_mul_right L ?_
    calc c ≤ c + 2 := by omega
      _ = (c + 2) * 1 := (Nat.mul_one _).symm
      _ ≤ (c + 2) * (dL + 1) := Nat.mul_le_mul_left _ (by omega)
  have hU_ge_dL : dL * L ≤ U := by
    refine Nat.mul_le_mul_right L ?_
    calc dL ≤ dL + 1 := by omega
      _ = 1 * (dL + 1) := (Nat.one_mul _).symm
      _ ≤ (c + 2) * (dL + 1) := Nat.mul_le_mul_right _ (by omega)
  have hU_ge_cdL : (c + 1) * dL * L ≤ U :=
    Nat.mul_le_mul_right L (Nat.mul_le_mul (by omega) (by omega))
  have hb_le_U : b ≤ U := hb ▸ hU_ge_cL
  have ht_le_U : t ≤ U := ht.trans hU_ge_cdL
  have hSmax_eq : Smax = 4000 * U + 4000 * L := by dsimp only [Smax, U]; ring
  have hlen_x : ∀ a ≤ x.length, (encNat a).length ≤ L := fun a ha =>
    encNat_len_le_of_lt_two_pow_sb (lt_of_le_of_lt ha Nat.lt_log2_self)
  have hP_len : (encHCParams st.1).length ≤ 16 * U + 16 := by
    rcases hP with hEq | ⟨hn_le, hrest⟩
    · rw [hEq]
      exact length_encHCParams_le _ ((hlen_x x.length le_rfl).trans hU_ge_L)
        ((encNat_len_le_self_sb b).trans (hb ▸ hU_ge_cL))
        ((encNat_len_le_self_sb s).trans (hs ▸ hU_ge_L))
        ((encNat_len_le_self_sb Δ).trans (hΔ.trans hU_ge_dL))
        ((encNat_len_le_self_sb q).trans (hq.trans hU_ge_dL))
        ((encNat_len_le_self_sb t).trans (ht.trans hU_ge_cdL))
    · have h0 : (encNat 0).length ≤ U := by
        exact (encNat_len_le_self_sb 0).trans (Nat.zero_le U)
      refine length_encHCParams_le st.1 ((hlen_x st.1.1 hn_le).trans hU_ge_L) ?_ ?_ ?_ ?_ ?_
      · rw [congrArg Prod.fst hrest]; exact h0
      · rw [congrArg (fun p => p.2.1) hrest]; exact h0
      · rw [congrArg (fun p => p.2.2.1) hrest]; exact h0
      · rw [congrArg (fun p => p.2.2.2.1) hrest]; exact h0
      · rw [congrArg (fun p => p.2.2.2.2) hrest]; exact h0
  have hR_len : (encHCRegs st.2.1).length ≤ 32 * (U + 4) + 32 := by
    refine length_encHCRegs_le st.2.1
      ((encNat_len_le_of_lt_two_pow_sb (by omega : st.2.1.1 < 2 ^ 4)).trans (by omega))
      ((encNat_len_le_self_sb _).trans ((hk.trans (max_le (ht.trans hU_ge_cdL)
        (hq.trans hU_ge_dL))).trans (by omega)))
      ((encNat_len_le_self_sb _).trans ((hmG.trans (hq.trans hU_ge_dL)).trans (by omega)))
      ((encNat_len_le_self_sb _).trans ((hbit.trans (hb ▸ hU_ge_cL)).trans (by omega)))
      ((encNat_len_le_of_le_two_pow_sb hval).trans (by omega))
      ((encNat_len_le_of_le_two_pow_sb hp2).trans (by omega))
      ((encNat_len_le_of_le_two_pow_sb hcand).trans (by omega))
      ((encNat_len_le_of_le_two_pow_sb hcnt).trans (by omega))
  have hM_len : (encList encNat st.2.2.1).length ≤ 5 * U :=
    (encList_encNat_mask_le hmvals).trans (Nat.mul_le_mul_left 5 (hmlen.trans (ht.trans hU_ge_cdL)))
  have hSt_len : (encHCState st).length ≤ Smax :=
    (length_encHCState_le st hP_len hR_len hM_len).trans (by rw [hSmax_eq]; omega)
  have hconst_le := encHCQState_const_bounds (Smax := Smax) (by rw [hSmax_eq]; omega)
  have hn_le : st.1.1 ≤ x.length := by
    rcases hP with hEq | ⟨h1, _⟩
    · rw [hEq]
    · exact h1
  have hb_le : st.1.2.1 ≤ b := by
    rcases hP with hEq | ⟨_, hrest⟩
    · rw [hEq]
    · rw [congrArg Prod.fst hrest]; exact Nat.zero_le _
  have hs_le : st.1.2.2.1 ≤ b := by
    rcases hP with hEq | ⟨_, hrest⟩
    · rw [hEq]; dsimp only; rw [hb, hs]; exact Nat.le_mul_of_pos_left L (by omega)
    · rw [congrArg (fun p => p.2.1) hrest]; exact Nat.zero_le _
  have hpos_or : st.1.2.1 = 0 ∨ (0 < st.1.2.1 ∧ 0 < st.1.2.2.1) := by
    rcases hP with hEq | ⟨_, hrest⟩
    · rw [hEq]; right; exact ⟨hb ▸ Nat.mul_pos (by omega) hL1, hs ▸ hL1⟩
    · left; exact congrArg Prod.fst hrest
  have ht2 : t + 2 ≤ 2 ^ (U + 2) :=
    (show t + 2 ≤ U + 2 by omega).trans Nat.lt_two_pow_self.le
  have hb1 : b + 1 ≤ 2 ^ (U + 1) :=
    (show b + 1 ≤ U + 1 by omega).trans Nat.lt_two_pow_self.le
  exact ⟨hSt_len, fun pos _ => hcQInit_len_bound_core st pos x.length b t L U Smax
    hn_le hb_le hs_le hpos_or hmlen hlen_x ht2 hb1 (by rw [hSmax_eq]; omega), hconst_le⟩

/-- Bound on `hcVirtualQuery` length whenever `hcQueryMeta` fields are bounded by `q` and `2^b`. -/
theorem hc_qlen_bound {x : List Bool} {c dL b s Δ q t : ℕ}
    (hc : 2 ≤ c) (hdL : 1 ≤ dL)
    (hb : b = c * (Nat.log2 x.length + 1))
    (hΔ : Δ ≤ dL * (Nat.log2 x.length + 1))
    (hq : q ≤ dL * (Nat.log2 x.length + 1))
    {st : HCState} {c1 : ℕ} (τ : Fin c1 → Bool)
    (hP : st.1 = (x.length, b, s, Δ, q, t))
    (hm_le : (hcQueryMeta st).2.2.1 ≤ q)
    (hcand_le : (hcQueryMeta st).2.2.2 ≤ 2 ^ b) :
    let L := Nat.log2 x.length + 1
    (hcVirtualQuery x st τ).length ≤
      (2 * (300 * (c + 2) * (dL + 1) * L) + 1) + x.length + q * b := by
  intro L
  have hL1 : 1 ≤ L := Nat.succ_pos _
  set U := (c + 2) * (dL + 1) * L
  have hU_ge_L : L ≤ U := Nat.le_mul_of_pos_left L (by positivity)
  have hU_ge_cL : c * L ≤ U := Nat.mul_le_mul_right L (by nlinarith)
  have hU_ge_dL : dL * L ≤ U := Nat.mul_le_mul_right L (by nlinarith)
  have hlen_x : (encNat x.length).length ≤ L :=
    encNat_len_le_of_lt_two_pow_sb Nat.lt_log2_self
  have hlen_Δ : (encNat Δ).length ≤ dL * L := (encNat_len_le_self_sb Δ).trans hΔ
  have hlen_b : (encNat b).length ≤ c * L := (encNat_len_le_self_sb b).trans (le_of_eq hb)
  have hlen_m : (encNat (hcQueryMeta st).2.2.1).length ≤ dL * L :=
    (encNat_len_le_self_sb _).trans (hm_le.trans hq)
  have hlen_cand : (encNat (hcQueryMeta st).2.2.2).length ≤ c * L + 1 := by
    rw [← hb]; exact encNat_len_le_of_le_two_pow_sb hcand_le
  unfold hcVirtualQuery
  rw [hP]
  dsimp only [hashCompQuery_eq]
  rw [length_encPair, encBits_apply, List.length_append, length_encodeHashList, List.length_map,
    List.length_range]
  dsimp only
  have hhdr : (encHCHdr ((hcQueryMeta st).1, x.length, Δ, b, (hcQueryMeta st).2.2.1,
      (hcQueryMeta st).2.2.2)).length ≤ 300 * U := by
    simp only [encHCHdr_eq, length_encPair, encBool_apply, List.length_singleton]
    omega
  have hmb : (hcQueryMeta st).2.2.1 * b ≤ q * b := Nat.mul_le_mul_right b hm_le
  have h300 : 300 * (c + 2) * (dL + 1) * L = 300 * U := by dsimp only [U]; ring
  rw [h300, ← Nat.add_assoc]
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hhdr) 1) le_rfl) hmb

end SegmentSimulation

/-! ### Semantic API Lemmas -/

theorem hcVirtualQuery_eq (x : List Bool) {c1 : ℕ} (st : HCState) (τ : Fin c1 → Bool) :
    hcVirtualQuery x st τ =
      let (_, b, s, Δ, _, _) := st.1
      let mask := st.2.2.1
      let (isEval, useFree, m, cand) := hcQueryMeta st
      let hs := (List.range m).map fun slot =>
        if useFree then readFreeWord τ (decodeMask mask) b s slot
        else readBits τ (nthValIdx 2 mask slot * b) b
      hashCompQuery isEval x Δ b hs cand := rfl

end Papers.arxiv_2512_09374

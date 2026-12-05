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

public import Papers.arxiv_2512_09374.UniversalHashing
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compress-or-Compute Catalytic Hashing Specification (`Alg. 1–3`, `log2.tex`)

This module formalizes the exact bit-for-bit functional specification of Algorithms 1–3 of
`log2.tex` (`log2.tex:83-219`):

* Bit-slice addressing on a catalytic tape (`readBits`, `writeBits`).
* Compression ranking (`badRank`, `Alg. 2`) and decompression unranking (`badUnrank`, `Alg. 3`).
* Three-state block mask `List (Option Bool)` (`none` = unprocessed `-1`, `some true` = good `1`,
  `some false` = compressed bad `0`), free-bit addressing (`nthBadIdx`, `freeBitPos`), and
  free-word storage (`writeFreeWord`, `readFreeWord`).
* Forward compression (`hashCompForward`), greedy fallback search (`hashCompGreedy`), and reverse
  decompression (`hashCompRestore`), together with `hashComp_spec_correct` proving both valid
  good-hash output and exact bit-for-bit catalytic tape restoration.
-/

public section

namespace Papers.arxiv_2512_09374

section CompressSpec

/-- Read an LSB-first `len`-bit unsigned integer starting at bit offset `off` from `τ`. -/
@[expose] def readBits {catLen : ℕ} (τ : Fin catLen → Bool) (off len : ℕ) : ℕ :=
  match len with
  | 0 => 0
  | len + 1 =>
    let bit := if h : off < catLen then (τ ⟨off, h⟩).toNat else 0
    bit + 2 * readBits τ (off + 1) len

/-- Write the lower `len` LSB-first bits of `val` starting at bit offset `off` into `τ`. -/
@[expose] def writeBits {catLen : ℕ} (τ : Fin catLen → Bool) (off len val : ℕ) :
    Fin catLen → Bool :=
  fun i =>
    if off ≤ i.val ∧ i.val < off + len then val.testBit (i.val - off) else τ i

theorem writeBits_apply_of_lt {catLen : ℕ} (τ : Fin catLen → Bool) {off len val : ℕ}
    {i : Fin catLen} (hi : i.val < off) : writeBits τ off len val i = τ i := by
  unfold writeBits; simp [show ¬(off ≤ i.val ∧ i.val < off + len) by omega]

theorem writeBits_apply_of_ge {catLen : ℕ} (τ : Fin catLen → Bool) {off len val : ℕ}
    {i : Fin catLen} (hi : off + len ≤ i.val) : writeBits τ off len val i = τ i := by
  unfold writeBits; simp [show ¬(off ≤ i.val ∧ i.val < off + len) by omega]

theorem writeBits_apply_mem {catLen : ℕ} (τ : Fin catLen → Bool) {off len val : ℕ}
    {i : Fin catLen} (h1 : off ≤ i.val) (h2 : i.val < off + len) :
    writeBits τ off len val i = val.testBit (i.val - off) := by
  unfold writeBits; simp [h1, h2]

theorem readBits_lt_pow {catLen : ℕ} (τ : Fin catLen → Bool) (off len : ℕ) :
    readBits τ off len < 2 ^ len := by
  induction len generalizing off with
  | zero => simp [readBits]
  | succ len ih =>
    unfold readBits
    dsimp only
    have hbit : (if h : off < catLen then (τ ⟨off, h⟩).toNat else 0) ≤ 1 := by
      split_ifs with h
      · cases τ ⟨off, h⟩ <;> simp
      · simp
    have := ih (off + 1)
    rw [pow_succ']
    omega

theorem testBit_readBits {catLen : ℕ} (τ : Fin catLen → Bool) {off len j : ℕ}
    (hj : j < len) (hbd : off + len ≤ catLen) :
    (readBits τ off len).testBit j = τ ⟨off + j, by omega⟩ := by
  induction len generalizing off j with
  | zero => omega
  | succ len ih =>
    unfold readBits
    dsimp only
    have hoff : off < catLen := by omega
    simp only [hoff, ↓reduceDIte]
    cases j with
    | zero =>
      simp only [Nat.add_zero]
      cases h : τ ⟨off, hoff⟩ <;> simp [Nat.testBit_zero]
    | succ j =>
      rw [Nat.testBit_succ]
      have hdiv : ((τ ⟨off, hoff⟩).toNat + 2 * readBits τ (off + 1) len) / 2 =
          readBits τ (off + 1) len := by
        cases τ ⟨off, hoff⟩ <;> dsimp [Bool.toNat] <;> omega
      rw [hdiv, ih (by omega) (by omega)]
      exact congrArg τ (Fin.ext (by dsimp only; omega))

private theorem testBit_false_of_lt_pow {x k : ℕ} (h : x < 2 ^ k) : x.testBit k = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]; simp

theorem readBits_writeBits {catLen : ℕ} (τ : Fin catLen → Bool) {off len val : ℕ}
    (hval : val < 2 ^ len) (hbd : off + len ≤ catLen) :
    readBits (writeBits τ off len val) off len = val := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < len
  · rw [testBit_readBits _ hj hbd,
      writeBits_apply_mem _ (by dsimp only; omega) (by dsimp only; omega)]
    simp
  · have h1 : (readBits (writeBits τ off len val) off len).testBit j = false :=
      testBit_false_of_lt_pow ((readBits_lt_pow _ _ _).trans_le
        (Nat.pow_le_pow_right two_pos (by omega)))
    have h2 : val.testBit j = false :=
      testBit_false_of_lt_pow (hval.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
    rw [h1, h2]

theorem writeBits_readBits {catLen : ℕ} (τ : Fin catLen → Bool) {off len : ℕ}
    (hbd : off + len ≤ catLen) :
    writeBits τ off len (readBits τ off len) = τ := by
  funext i
  by_cases h : off ≤ i.val ∧ i.val < off + len
  · rw [writeBits_apply_mem _ h.1 h.2, testBit_readBits _ (by omega) hbd]
    exact congrArg τ (Fin.ext (by dsimp only; omega))
  · unfold writeBits; simp [h]

theorem readBits_congr {catLen : ℕ} {τ₁ τ₂ : Fin catLen → Bool} {off len : ℕ}
    (h : ∀ i : Fin catLen, off ≤ i.val → i.val < off + len → τ₁ i = τ₂ i) :
    readBits τ₁ off len = readBits τ₂ off len := by
  induction len generalizing off with
  | zero => rfl
  | succ len ih =>
    unfold readBits
    dsimp only
    have h0 : (if hlt : off < catLen then (τ₁ ⟨off, hlt⟩).toNat else 0) =
        (if hlt : off < catLen then (τ₂ ⟨off, hlt⟩).toNat else 0) := by
      split_ifs with hlt
      · rw [h ⟨off, hlt⟩ le_rfl (by dsimp only; omega)]
      · rfl
    rw [h0, ih (fun i h1 h2 => h i (by omega) (by omega))]

/-- Number of bad candidates strictly below `v` (`Alg. 2`, `log2.tex:185-201`). -/
@[expose] def badRank (isBad : ℕ → Bool) (v : ℕ) : ℕ :=
  ((List.range v).filter fun h => isBad h).length

/-- Find the `idx`-th bad candidate below `M` (`Alg. 3`, `log2.tex:203-219`). -/
@[expose] def badUnrank (isBad : ℕ → Bool) (M idx : ℕ) : ℕ :=
  ((List.range M).filter fun h => isBad h).getD idx 0

private theorem range_split_at {M v : ℕ} (hv : v < M) :
    List.range M = List.range v ++ [v] ++ (List.range (M - v - 1)).map (v + 1 + ·) := by
  have h1 : M = v + 1 + (M - v - 1) := by omega
  conv_lhs => rw [h1, List.range_add, List.range_succ]

theorem badRank_lt_card_bad (isBad : ℕ → Bool) {M v : ℕ} (hv : v < M) (hb : isBad v = true) :
    badRank isBad v < ((List.range M).filter fun h => isBad h).length := by
  unfold badRank
  rw [range_split_at hv, List.filter_append, List.filter_append, List.length_append,
    List.length_append]
  simp only [List.filter_cons, hb, ↓reduceIte, List.filter_nil, List.length_cons, List.length_nil]
  omega

theorem badUnrank_badRank (isBad : ℕ → Bool) {M v : ℕ} (hv : v < M) (hb : isBad v = true) :
    badUnrank isBad M (badRank isBad v) = v := by
  unfold badUnrank badRank
  rw [range_split_at hv, List.filter_append, List.filter_append, List.append_assoc]
  simp only [List.filter_cons, hb, ↓reduceIte, List.filter_nil, List.cons_append, List.nil_append]
  set pref := (List.range v).filter fun h => isBad h
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]
  simp

/-- Index of the `j`-th compressed bad block (`some false`, corresponding to `b_k = 0`) in a
three-state mask `mask : List (Option Bool)`. -/
@[expose] def nthBadIdx (mask : List (Option Bool)) (j : ℕ) : ℕ :=
  ((List.range mask.length).filter fun k => mask.getD k none == some false).getD j 0

/-- Position on the catalytic tape of the `r`-th free bit (each compressed bad block `k` contributes
its upper `s` bits `[k * b + (b - s), (k + 1) * b)`). -/
@[expose] def freeBitPos (mask : List (Option Bool)) (b s r : ℕ) : ℕ :=
  let k := nthBadIdx mask (r / s)
  k * b + (b - s) + (r % s)

/-- Sequence of good hashes already fixed on tape blocks `< k`. -/
@[expose] def goodPrefixFromTape {catLen : ℕ} (τ : Fin catLen → Bool)
    (mask : List (Option Bool)) (b k : ℕ) : List ℕ :=
  ((List.range k).filter fun j => mask.getD j none == some true).map
    (fun j => readBits τ (j * b) b)

theorem nthBadIdx_spec {mask : List (Option Bool)} {j : ℕ}
    (hj : j < ((List.range mask.length).filter fun k => mask.getD k none == some false).length) :
    nthBadIdx mask j < mask.length ∧ mask.getD (nthBadIdx mask j) none = some false := by
  unfold nthBadIdx
  set flt := (List.range mask.length).filter fun k => mask.getD k none == some false
  have hmem : flt.getD j 0 ∈ flt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    exact List.getElem_mem hj
  simp only [flt, List.mem_filter, List.mem_range, beq_iff_eq] at hmem
  exact hmem

theorem nthBadIdx_injective {mask : List (Option Bool)} {j₁ j₂ : ℕ}
    (h1 : j₁ < ((List.range mask.length).filter fun k => mask.getD k none == some false).length)
    (h2 : j₂ < ((List.range mask.length).filter fun k => mask.getD k none == some false).length)
    (heq : nthBadIdx mask j₁ = nthBadIdx mask j₂) : j₁ = j₂ := by
  unfold nthBadIdx at heq
  set flt := (List.range mask.length).filter fun k => mask.getD k none == some false
  have hnd : flt.Nodup := List.nodup_range.filter _
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at heq
  exact (List.Nodup.getElem_inj_iff hnd).mp (Option.some.inj (by simpa using heq))

theorem freeBitPos_lt {mask : List (Option Bool)} {b s r : ℕ} (hs : 0 < s) (hsb : s ≤ b)
    (hr : r / s <
      ((List.range mask.length).filter fun k => mask.getD k none == some false).length) :
    freeBitPos mask b s r < mask.length * b := by
  have hk := (nthBadIdx_spec hr).1
  have hrm : r % s < s := Nat.mod_lt r hs
  unfold freeBitPos
  dsimp only
  have h1 : (nthBadIdx mask (r / s) + 1) * b ≤ mask.length * b :=
    Nat.mul_le_mul_right b hk
  rw [Nat.add_mul, one_mul] at h1
  omega

theorem freeBitPos_injective {mask : List (Option Bool)} {b s r₁ r₂ : ℕ} (hs : 0 < s) (hsb : s ≤ b)
    (h1 : r₁ / s < ((List.range mask.length).filter fun k => mask.getD k none == some false).length)
    (h2 : r₂ / s < ((List.range mask.length).filter fun k => mask.getD k none == some false).length)
    (heq : freeBitPos mask b s r₁ = freeBitPos mask b s r₂) : r₁ = r₂ := by
  unfold freeBitPos at heq
  dsimp only at heq
  have hm1 : r₁ % s < s := Nat.mod_lt r₁ hs
  have hm2 : r₂ % s < s := Nat.mod_lt r₂ hs
  set k₁ := nthBadIdx mask (r₁ / s)
  set k₂ := nthBadIdx mask (r₂ / s)
  have hk_eq : k₁ = k₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k₁ + 1) * b ≤ k₂ * b := Nat.mul_le_mul_right b hlt
      rw [Nat.add_mul, one_mul] at this; omega
    · have : (k₂ + 1) * b ≤ k₁ * b := Nat.mul_le_mul_right b hgt
      rw [Nat.add_mul, one_mul] at this; omega
  have hdiv : r₁ / s = r₂ / s := nthBadIdx_injective h1 h2 hk_eq
  have hmod : r₁ % s = r₂ % s := by rw [hk_eq] at heq; omega
  have e1 := Nat.div_add_mod r₁ s
  have e2 := Nat.div_add_mod r₂ s
  rw [hdiv, hmod] at e1
  linarith

theorem freeBitPos_disjoint_good_and_rank {mask : List (Option Bool)} {b s r k pos : ℕ}
    (hs : 0 < s) (hsb : s ≤ b)
    (hr : r / s < ((List.range mask.length).filter fun k => mask.getD k none == some false).length)
    (hpos : k * b ≤ pos ∧ pos < (k + 1) * b)
    (hguard : mask.getD k none ≠ some false ∨ pos < k * b + (b - s)) :
    freeBitPos mask b s r ≠ pos := by
  intro heq
  unfold freeBitPos at heq
  dsimp only at heq
  have hrm : r % s < s := Nat.mod_lt r hs
  set k' := nthBadIdx mask (r / s)
  have hk'_false : mask.getD k' none = some false := (nthBadIdx_spec hr).2
  have hk_eq : k' = k := by
    have hk'b : (k' + 1) * b = k' * b + b := by rw [Nat.add_mul, one_mul]
    have hkb : (k + 1) * b = k * b + b := by rw [Nat.add_mul, one_mul]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k' + 1) * b ≤ k * b := Nat.mul_le_mul_right b hlt
      omega
    · have : (k + 1) * b ≤ k' * b := Nat.mul_le_mul_right b hgt
      omega
  subst hk_eq
  rcases hguard with hne | hlt
  · exact hne hk'_false
  · omega

/-- Write a `b`-bit integer `val` into free-bit slots `[slot * b, (slot + 1) * b)` of `τ`. -/
@[expose] def writeFreeWord {catLen : ℕ} (τ : Fin catLen → Bool) (mask : List (Option Bool))
    (b s slot val : ℕ) : Fin catLen → Bool :=
  (List.range b).foldl (fun acc j =>
    let p := freeBitPos mask b s (slot * b + j)
    if hp : p < catLen then Function.update acc ⟨p, hp⟩ (val.testBit j) else acc) τ

/-- Read a `b`-bit integer from free-bit slots `[slot * b, (slot + 1) * b)` of `τ`. -/
@[expose] def readFreeWord {catLen : ℕ} (τ : Fin catLen → Bool) (mask : List (Option Bool))
    (b s slot : ℕ) : ℕ :=
  (List.range b).foldl (fun acc j =>
    let p := freeBitPos mask b s (slot * b + j)
    let bit := if hp : p < catLen then (τ ⟨p, hp⟩).toNat else 0
    acc + bit * 2 ^ j) 0

/-- Writing a free word leaves every tape position outside its `b` free-bit positions unchanged. -/
theorem writeFreeWord_apply_of_ne {catLen : ℕ} (τ : Fin catLen → Bool) (mask : List (Option Bool))
    (b s slot val : ℕ) {i : Fin catLen}
    (hne : ∀ j < b, freeBitPos mask b s (slot * b + j) ≠ i.val) :
    writeFreeWord τ mask b s slot val i = τ i := by
  unfold writeFreeWord
  suffices ∀ (l : List ℕ) (acc : Fin catLen → Bool),
      (∀ j ∈ l, freeBitPos mask b s (slot * b + j) ≠ i.val) →
      (l.foldl (fun a j =>
        let p := freeBitPos mask b s (slot * b + j)
        if hp : p < catLen then Function.update a ⟨p, hp⟩ (val.testBit j) else a) acc) i =
        acc i from
    this (List.range b) τ fun j hj => hne j (List.mem_range.mp hj)
  intro l
  induction l with
  | nil => intro acc _; rfl
  | cons a t ih =>
    intro acc hall
    simp only [List.foldl_cons]
    rw [ih _ (fun j hj => hall j (List.mem_cons_of_mem a hj))]
    have ha := hall a (List.mem_cons_self ..)
    split_ifs with hp
    · exact Function.update_of_ne (fun h => ha (congrArg Fin.val h).symm) _ _
    · rfl

theorem writeFreeWord_apply_at {catLen : ℕ} (τ : Fin catLen → Bool) {mask : List (Option Bool)}
    {b s slot val j : ℕ} (hs : 0 < s) (hsb : s ≤ b) (hj : j < b)
    (hfree : (slot + 1) * b ≤
      ((List.range mask.length).filter fun k => mask.getD k none == some false).length * s)
    (hbd : mask.length * b ≤ catLen) :
    let p := freeBitPos mask b s (slot * b + j)
    have hp : p < catLen :=
      (freeBitPos_lt hs hsb (Nat.div_lt_of_lt_mul (by
        have : slot * b + j < (slot + 1) * b := by rw [Nat.add_mul, one_mul]; omega
        rw [Nat.mul_comm s]; exact lt_of_lt_of_le this hfree))).trans_le hbd
    writeFreeWord τ mask b s slot val ⟨p, hp⟩ = val.testBit j := by
  intro p hp
  unfold writeFreeWord
  rw [range_split_at hj, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hpres : ∀ (l : List ℕ) (acc : Fin catLen → Bool),
      (∀ m ∈ l, freeBitPos mask b s (slot * b + m) ≠ p) →
      (l.foldl (fun a m =>
        let q := freeBitPos mask b s (slot * b + m)
        if hq : q < catLen then Function.update a ⟨q, hq⟩ (val.testBit m) else a) acc) ⟨p, hp⟩ =
        acc ⟨p, hp⟩ := by
    intro l
    induction l with
    | nil => intro acc _; rfl
    | cons m t ih =>
      intro acc hall
      simp only [List.foldl_cons]
      rw [ih _ (fun u hu => hall u (List.mem_cons_of_mem m hu))]
      have hm := hall m (List.mem_cons_self ..)
      split_ifs with hq
      · exact Function.update_of_ne (fun h => hm (congrArg Fin.val h).symm) _ _
      · rfl
  rw [hpres]
  · simp only [p, hp, ↓reduceDIte, Function.update_self]
  · intro m hm heq
    simp only [List.mem_map, List.mem_range] at hm
    obtain ⟨u, hu, rfl⟩ := hm
    have h1 : (slot * b + (j + 1 + u)) / s <
        ((List.range mask.length).filter fun k => mask.getD k none == some false).length :=
      Nat.div_lt_of_lt_mul (by
        have : slot * b + (j + 1 + u) < (slot + 1) * b := by rw [Nat.add_mul, one_mul]; omega
        rw [Nat.mul_comm s]; exact lt_of_lt_of_le this hfree)
    have h2 : (slot * b + j) / s <
        ((List.range mask.length).filter fun k => mask.getD k none == some false).length :=
      Nat.div_lt_of_lt_mul (by
        have : slot * b + j < (slot + 1) * b := by rw [Nat.add_mul, one_mul]; omega
        rw [Nat.mul_comm s]; exact lt_of_lt_of_le this hfree)
    have := freeBitPos_injective hs hsb h1 h2 heq
    omega

theorem readFreeWord_congr {catLen : ℕ} {τ₁ τ₂ : Fin catLen → Bool} {mask : List (Option Bool)}
    {b s slot : ℕ}
    (h : ∀ j < b, ∀ hp : freeBitPos mask b s (slot * b + j) < catLen,
      τ₁ ⟨freeBitPos mask b s (slot * b + j), hp⟩ = τ₂ ⟨freeBitPos mask b s (slot * b + j), hp⟩) :
    readFreeWord τ₁ mask b s slot = readFreeWord τ₂ mask b s slot := by
  unfold readFreeWord
  suffices ∀ (l : List ℕ) (acc : ℕ),
      (∀ j ∈ l, ∀ hp : freeBitPos mask b s (slot * b + j) < catLen,
        τ₁ ⟨freeBitPos mask b s (slot * b + j), hp⟩ =
          τ₂ ⟨freeBitPos mask b s (slot * b + j), hp⟩) →
      l.foldl (fun a j =>
        let p := freeBitPos mask b s (slot * b + j)
        let bit := if hp : p < catLen then (τ₁ ⟨p, hp⟩).toNat else 0
        a + bit * 2 ^ j) acc =
      l.foldl (fun a j =>
        let p := freeBitPos mask b s (slot * b + j)
        let bit := if hp : p < catLen then (τ₂ ⟨p, hp⟩).toNat else 0
        a + bit * 2 ^ j) acc from
    this (List.range b) 0 fun j hj => h j (List.mem_range.mp hj)
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons a t ih =>
    intro acc hall
    simp only [List.foldl_cons]
    have ha := hall a (List.mem_cons_self ..)
    have hbit : (if hp : freeBitPos mask b s (slot * b + a) < catLen then
        (τ₁ ⟨freeBitPos mask b s (slot * b + a), hp⟩).toNat else 0) =
      (if hp : freeBitPos mask b s (slot * b + a) < catLen then
        (τ₂ ⟨freeBitPos mask b s (slot * b + a), hp⟩).toNat else 0) := by
      split_ifs with hp
      · rw [ha hp]
      · rfl
    rw [hbit]
    exact ih _ (fun j hj => hall j (List.mem_cons_of_mem a hj))

theorem readFreeWord_writeFreeWord {catLen : ℕ} (τ : Fin catLen → Bool) {mask : List (Option Bool)}
    {b s slot val : ℕ} (hs : 0 < s) (hsb : s ≤ b) (hval : val < 2 ^ b)
    (hfree : (slot + 1) * b ≤
      ((List.range mask.length).filter fun k => mask.getD k none == some false).length * s)
    (hbd : mask.length * b ≤ catLen) :
    readFreeWord (writeFreeWord τ mask b s slot val) mask b s slot = val := by
  unfold readFreeWord
  have hfold : ∀ k ≤ b,
      (List.range k).foldl (fun acc j =>
        let p := freeBitPos mask b s (slot * b + j)
        let bit := if hp : p < catLen then
          (writeFreeWord τ mask b s slot val ⟨p, hp⟩).toNat else 0
        acc + bit * 2 ^ j) 0 = val % 2 ^ k := by
    intro k hk
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      dsimp only
      have hp : freeBitPos mask b s (slot * b + k) < catLen :=
        (freeBitPos_lt hs hsb (Nat.div_lt_of_lt_mul (by
          have : slot * b + k < (slot + 1) * b := by rw [Nat.add_mul, one_mul]; omega
          rw [Nat.mul_comm s]; exact lt_of_lt_of_le this hfree))).trans_le hbd
      simp only [hp, ↓reduceDIte]
      rw [writeFreeWord_apply_at τ hs hsb (by omega) hfree hbd]
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : val % 2 ^ (k + 1) = val % 2 ^ k + ((val / 2 ^ k) % 2) * 2 ^ k := by
        have := Nat.mod_add_div (val % 2 ^ (k + 1)) (2 ^ k)
        have h1 : (val % 2 ^ (k + 1)) % 2 ^ k = val % 2 ^ k :=
          Nat.mod_mod_of_dvd val (by rw [pow_succ]; exact dvd_mul_right _ 2)
        have h2 : (val % 2 ^ (k + 1)) / 2 ^ k = (val / 2 ^ k) % 2 := by
          rw [pow_succ, Nat.mod_mul_right_div_self]
        rw [h1, h2] at this
        linarith
      rw [hdiv]
      rcases Nat.mod_two_eq_zero_or_one (val / 2 ^ k) with h0 | h1
      · simp [h0]
      · simp [h1]
  rw [hfold b le_rfl, Nat.mod_eq_of_lt hval]

/-- Forward compression loop of `Alg. 1` (`log2.tex:83-102`) over blocks `0 .. t - 1`:
classifies each processed block `k` as good (`some true`, `b_k = 1`) or bad (`some false`,
`b_k = 0`), compressing bad blocks into their `(b - s)`-bit rank; once `q` good blocks are found,
remaining blocks are marked unprocessed (`none`, `b_k = -1`). -/
@[expose] def hashCompForward {catLen : ℕ} (good : List ℕ → ℕ → Bool)
    (t q b s : ℕ) (τ : Fin catLen → Bool) :
    (Fin catLen → Bool) × List (Option Bool) × List ℕ :=
  (List.range t).foldl
    (fun (st : (Fin catLen → Bool) × List (Option Bool) × List ℕ) k =>
      let τc := st.1; let mask := st.2.1; let hs := st.2.2
      if hs.length < q then
        let v := readBits τc (k * b) b
        if good hs v then
          (τc, mask ++ [some true], hs ++ [v])
        else
          let idx := badRank (fun h => !good hs h) v
          (writeBits τc (k * b) (b - s) idx, mask ++ [some false], hs)
      else
        (τc, mask ++ [none], hs))
    (τ, [], [])

/-- Single reverse-decompression step at block `k` (`Alg. 1` / `Alg. 3`, `log2.tex:109-113`). -/
@[expose] def hashCompRestoreStep {catLen : ℕ} (good : List ℕ → ℕ → Bool)
    (b s : ℕ) (mask : List (Option Bool)) (k : ℕ) (τc : Fin catLen → Bool) : Fin catLen → Bool :=
  if mask.getD k none == some false then
    let hsPref := goodPrefixFromTape τc mask b k
    let idx := readBits τc (k * b) (b - s)
    let orig := badUnrank (fun h => !good hsPref h) (2 ^ b) idx
    writeBits τc (k * b) b orig
  else
    τc

/-- Reverse decompression loop of `Alg. 1` / `Alg. 3` (`log2.tex:109-113, 203-219`):
restores every compressed block (`mask[k] = some false`) back to its original `b`-bit value. -/
@[expose] def hashCompRestore {catLen : ℕ} (good : List ℕ → ℕ → Bool)
    (b s : ℕ) (mask : List (Option Bool)) (τ : Fin catLen → Bool) : Fin catLen → Bool :=
  (List.range mask.length).foldr (hashCompRestoreStep good b s mask) τ

/-- Greedy search for `q` good hashes written into the free-bit slots (`Alg. 1`,
`log2.tex:106-108, 150`). -/
@[expose] def hashCompGreedy {catLen : ℕ} (good : List ℕ → ℕ → Bool)
    (q b s : ℕ) (mask : List (Option Bool)) (τ : Fin catLen → Bool) :
    (Fin catLen → Bool) × List ℕ :=
  (List.range q).foldl
    (fun (st : (Fin catLen → Bool) × List ℕ) slot =>
      let τc := st.1; let hs := st.2
      let cand := ((List.range (2 ^ b)).find? fun h => good hs h).getD 0
      (writeFreeWord τc mask b s slot cand, hs ++ [cand]))
    (τ, [])

/-- Valid good hash prefix predicate. -/
@[expose] def IsGoodHashPrefix (good : List ℕ → ℕ → Bool) (b : ℕ) : List ℕ → Prop
  | [] => True
  | hs => ∀ j (hj : j < hs.length), hs[j] < 2 ^ b ∧ good (hs.take j) hs[j] = true

theorem isGoodHashPrefix_nil (good : List ℕ → ℕ → Bool) (b : ℕ) :
    IsGoodHashPrefix good b [] := trivial

theorem isGoodHashPrefix_append_singleton {good : List ℕ → ℕ → Bool} {b : ℕ} {hs : List ℕ} {v : ℕ}
    (hpref : IsGoodHashPrefix good b hs) (hv : v < 2 ^ b) (hg : good hs v = true) :
    IsGoodHashPrefix good b (hs ++ [v]) := by
  cases hs with
  | nil =>
    intro j hj
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    exact ⟨hv, hg⟩
  | cons x xs =>
    intro j hj
    by_cases hlt : j < (x :: xs).length
    · have hget : ((x :: xs) ++ [v])[j] = (x :: xs)[j] := List.getElem_append_left hlt
      have htake : ((x :: xs) ++ [v]).take j = (x :: xs).take j :=
        List.take_append_of_le_length hlt.le
      rw [hget, htake]
      exact hpref j hlt
    · have hjeq : j = (x :: xs).length := by simp at hj hlt ⊢; omega
      subst hjeq
      have hget : ((x :: xs) ++ [v])[(x :: xs).length] = v := by simp
      have htake : ((x :: xs) ++ [v]).take (x :: xs).length = x :: xs := List.take_left
      rw [hget, htake]
      exact ⟨hv, hg⟩

/-- Exact restoration lemma for `hashCompRestore` by induction on prefix length `m`. -/
private theorem hashCompRestore_prefix_eq {catLen : ℕ} (good : List ℕ → ℕ → Bool)
    {b s : ℕ} {mask : List (Option Bool)} (hsb : s ≤ b) (hcat : mask.length * b ≤ catLen)
    (τ : Fin catLen → Bool) :
    ∀ m ≤ mask.length, ∀ τc : Fin catLen → Bool,
      (∀ i : Fin catLen, m * b ≤ i.val → τc i = τ i) →
      (∀ j < m, mask.getD j none ≠ some false →
        ∀ i : Fin catLen, j * b ≤ i.val → i.val < (j + 1) * b → τc i = τ i) →
      (∀ j < m, mask.getD j none = some false →
        good (goodPrefixFromTape τ mask b j) (readBits τ (j * b) b) = false ∧
        readBits τc (j * b) (b - s) =
          badRank (fun h => !good (goodPrefixFromTape τ mask b j) h) (readBits τ (j * b) b)) →
      (List.range m).foldr (hashCompRestoreStep good b s mask) τc = τ := by
  intro m
  induction m with
  | zero =>
    intro _ τc htail _ _
    funext i
    exact htail i (by simp)
  | succ m ih =>
    intro hm τc htail hgoodB hbadB
    rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil]
    apply ih (by omega) (hashCompRestoreStep good b s mask m τc)
    · intro i hi
      by_cases hi_ge : (m + 1) * b ≤ i.val
      · unfold hashCompRestoreStep
        split_ifs with hmf
        · rw [writeBits_apply_of_ge _ (by rw [Nat.add_mul, one_mul] at hi_ge; exact hi_ge)]
          exact htail i hi_ge
        · exact htail i hi_ge
      · have hi_lt : i.val < (m + 1) * b := by omega
        unfold hashCompRestoreStep
        by_cases hmf : mask.getD m none = some false
        · have hbmf : (mask.getD m none == some false) = true := beq_iff_eq.mpr hmf
          simp only [hbmf, ↓reduceIte]
          obtain ⟨hbadm, hrankm⟩ := hbadB m (Nat.lt_succ_self m) hmf
          have hpref_eq : goodPrefixFromTape τc mask b m = goodPrefixFromTape τ mask b m := by
            unfold goodPrefixFromTape
            refine List.map_congr_left fun j hj => ?_
            simp only [List.mem_filter, List.mem_range, beq_iff_eq] at hj
            exact readBits_congr fun u hu1 hu2 =>
              hgoodB j (by omega) (by rw [hj.2]; simp) u hu1 (by rw [Nat.add_mul, one_mul]; omega)
          rw [hpref_eq, hrankm,
            badUnrank_badRank _ (readBits_lt_pow τ (m * b) b) (by simp [hbadm])]
          have hmbd : m * b + b ≤ catLen := by
            have : (m + 1) * b ≤ mask.length * b := Nat.mul_le_mul_right b hm
            rw [Nat.add_mul, one_mul] at this; omega
          rw [writeBits_apply_mem _ hi (by rw [Nat.add_mul, one_mul] at hi_lt; exact hi_lt),
            testBit_readBits τ (by rw [Nat.add_mul, one_mul] at hi_lt; omega) hmbd]
          exact congrArg τ (Fin.ext (by dsimp only; omega))
        · have hbmf : (mask.getD m none == some false) = false := beq_false_of_ne hmf
          simp only [hbmf, Bool.false_eq_true, ↓reduceIte]
          exact hgoodB m (Nat.lt_succ_self m) hmf i hi hi_lt
    · intro j hj hgj i h1 h2
      have hlt_mb : i.val < m * b := by
        have : (j + 1) * b ≤ m * b := Nat.mul_le_mul_right b hj; omega
      unfold hashCompRestoreStep
      split_ifs
      · rw [writeBits_apply_of_lt _ hlt_mb]
        exact hgoodB j (by omega) hgj i h1 h2
      · exact hgoodB j (by omega) hgj i h1 h2
    · intro j hj hbj
      obtain ⟨hbadj, hrankj⟩ := hbadB j (by omega) hbj
      refine ⟨hbadj, ?_⟩
      have hrc : readBits (hashCompRestoreStep good b s mask m τc) (j * b) (b - s) =
          readBits τc (j * b) (b - s) := by
        refine readBits_congr fun i h1 h2 => ?_
        have hlt_mb : i.val < m * b := by
          have : (j + 1) * b ≤ m * b := Nat.mul_le_mul_right b hj
          rw [Nat.add_mul, one_mul] at this; omega
        unfold hashCompRestoreStep
        split_ifs
        · exact writeBits_apply_of_lt _ hlt_mb
        · rfl
      rw [hrc, hrankj]

/-- **Exact bit-for-bit correctness of `Alg. 1–3`** (`log2.tex:83-219`):
whenever every valid good prefix of length `< q` has at most `2 ^ (b - s)` bad hashes (with
`0 < s < b`), running `hashCompForward`, optionally `hashCompGreedy` when fewer than `q` good
blocks were found, and `hashCompRestore` produces a valid sequence of `q` good hashes AND restores
the catalytic tape `τ` identically bit-for-bit. -/
theorem hashComp_spec_correct {catLen : ℕ} (good : List ℕ → ℕ → Bool)
    {t q b s : ℕ} (hs_pos : 0 < s) (hsb : s < b)
    (hfree_cap : q * b ≤ (t - q) * s) (hcat : t * b ≤ catLen)
    (hdens : ∀ hs, hs.length < q → IsGoodHashPrefix good b hs →
      ((List.range (2 ^ b)).filter fun h => !good hs h).length ≤ 2 ^ (b - s))
    (τ : Fin catLen → Bool) :
    let fwd := hashCompForward good t q b s τ
    let τ1 := fwd.1
    let mask := fwd.2.1
    let hs1 := fwd.2.2
    mask.length = t ∧
    (if hs1.length = q then
      hs1.length = q ∧ IsGoodHashPrefix good b hs1 ∧ hashCompRestore good b s mask τ1 = τ
    else
      let gr := hashCompGreedy good q b s mask τ1
      gr.2.length = q ∧ IsGoodHashPrefix good b gr.2 ∧
      (∀ slot < q, readFreeWord gr.1 mask b s slot = gr.2.getD slot 0) ∧
      hashCompRestore good b s mask gr.1 = τ) := by
  intro fwd τ1 mask hs1
  let stepF (st : (Fin catLen → Bool) × List (Option Bool) × List ℕ) (k : ℕ) :=
    let τc := st.1; let m := st.2.1; let hs := st.2.2
    if hs.length < q then
      let v := readBits τc (k * b) b
      if good hs v then (τc, m ++ [some true], hs ++ [v])
      else (writeBits τc (k * b) (b - s) (badRank (fun h => !good hs h) v), m ++ [some false], hs)
    else (τc, m ++ [none], hs)
  have hfwd_inv : ∀ k ≤ t,
      let st := (List.range k).foldl stepF (τ, [], [])
      st.2.1.length = k ∧
      st.2.2.length ≤ q ∧
      IsGoodHashPrefix good b st.2.2 ∧
      st.2.2 = goodPrefixFromTape τ st.2.1 b k ∧
      (st.2.2.length < q →
        ((List.range k).filter fun j => st.2.1.getD j none == some false).length +
          st.2.2.length = k) ∧
      (∀ i : Fin catLen, k * b ≤ i.val → st.1 i = τ i) ∧
      (∀ j < k, st.2.1.getD j none ≠ some false →
        ∀ i : Fin catLen, j * b ≤ i.val → i.val < (j + 1) * b → st.1 i = τ i) ∧
      (∀ j < k, st.2.1.getD j none = some false →
        good (goodPrefixFromTape τ st.2.1 b j) (readBits τ (j * b) b) = false ∧
        readBits st.1 (j * b) (b - s) =
          badRank (fun h => !good (goodPrefixFromTape τ st.2.1 b j) h) (readBits τ (j * b) b)) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨rfl, Nat.zero_le q, isGoodHashPrefix_nil good b, rfl, fun _ => rfl,
        fun _ _ => rfl, fun j hj => by omega, fun j hj => by omega⟩
    | succ k ih =>
      obtain ⟨hmlen, hhslen, hhspref, hhseq, hcnt, htail, hgoodB, hbadB⟩ := ih (by omega)
      set st := (List.range k).foldl stepF (τ, [], [])
      have hfold_eq : (List.range (k + 1)).foldl stepF (τ, [], []) = stepF st k := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hfold_eq]
      have hmask_lt : ∀ (x : Option Bool) (j : ℕ), j < k →
          (st.2.1 ++ [x]).getD j none = st.2.1.getD j none := fun x j hj => by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : j < st.2.1.length)]
      have hmask_eq : ∀ (x : Option Bool), (st.2.1 ++ [x]).getD k none = x := fun x => by
        simp [List.getD_eq_getElem?_getD, hmlen]
      have hpref_congr : ∀ (x : Option Bool) (j : ℕ), j ≤ k →
          goodPrefixFromTape τ (st.2.1 ++ [x]) b j = goodPrefixFromTape τ st.2.1 b j :=
        fun x j hj => by
          unfold goodPrefixFromTape
          exact congrArg (List.map _) (List.filter_congr fun r hr => by
            rw [hmask_lt x r (by have := List.mem_range.mp hr; omega)])
      have hread_k : readBits st.1 (k * b) b = readBits τ (k * b) b :=
        readBits_congr fun i h1 _ => htail i h1
      dsimp only [stepF]
      by_cases hltq : st.2.2.length < q
      · simp only [hltq, ↓reduceIte, hread_k]
        by_cases hgk : good st.2.2 (readBits τ (k * b) b) = true
        · simp only [hgk, ↓reduceIte]
          refine ⟨by simp [hmlen], by simp; omega,
            isGoodHashPrefix_append_singleton hhspref (readBits_lt_pow τ (k * b) b) hgk, ?_, ?_,
            fun i hi => htail i (by
              have : k * b ≤ (k + 1) * b := Nat.mul_le_mul_right b (Nat.le_succ k); omega),
            fun j hj hmj i h1 h2 => ?_, fun j hj hmj => ?_⟩
          · unfold goodPrefixFromTape
            simp only [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil,
              hmask_eq (some true), beq_self_eq_true, ↓reduceIte, List.map_append,
              List.map_singleton]
            congr 1
            rw [hhseq]
            exact (hpref_congr (some true) k le_rfl).symm
          · intro _
            rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil,
              hmask_eq (some true)]
            have hfl : ((List.range k).filter fun j =>
                (st.2.1 ++ [some true]).getD j none == some false) =
                ((List.range k).filter fun j => st.2.1.getD j none == some false) :=
              List.filter_congr fun j hj => by rw [hmask_lt (some true) j (List.mem_range.mp hj)]
            have hfalse : (some true == some false) = false := rfl
            simp only [hfl, hfalse, Bool.false_eq_true, ↓reduceIte, List.append_nil,
              List.length_append, List.length_singleton]
            have := hcnt hltq; omega
          · by_cases hjk : j < k
            · rw [hmask_lt (some true) j hjk] at hmj
              exact hgoodB j hjk hmj i h1 h2
            · have hjeq : j = k := by omega
              rcases hjeq with rfl; exact htail i h1
          · by_cases hjk : j < k
            · rw [hmask_lt (some true) j hjk] at hmj
              rw [hpref_congr (some true) j hjk.le]
              exact hbadB j hjk hmj
            · have hjeq : j = k := by omega
              rcases hjeq with rfl; rw [hmask_eq (some true)] at hmj; simp at hmj
        · have hgkF : good st.2.2 (readBits τ (k * b) b) = false := Bool.eq_false_iff.mpr hgk
          simp only [hgkF, Bool.false_eq_true, ↓reduceIte]
          set idx := badRank (fun h => !good st.2.2 h) (readBits τ (k * b) b)
          have hidx_lt : idx < 2 ^ (b - s) :=
            (badRank_lt_card_bad (fun h => !good st.2.2 h) (readBits_lt_pow τ (k * b) b)
              (by simp [hgkF])).trans_le (hdens st.2.2 hltq hhspref)
          have hkbd : k * b + (b - s) ≤ catLen := by
            have : (k + 1) * b ≤ t * b := Nat.mul_le_mul_right b hk
            rw [Nat.add_mul, one_mul] at this; omega
          refine ⟨by simp [hmlen], hhslen, hhspref, ?_, ?_, fun i hi => ?_,
            fun j hj hmj i h1 h2 => ?_, fun j hj hmj => ?_⟩
          · unfold goodPrefixFromTape
            rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil,
              hmask_eq (some false)]
            have hfalse : (some false == some true) = false := rfl
            simp only [hfalse, Bool.false_eq_true, ↓reduceIte, List.append_nil]
            rw [hhseq]
            exact (hpref_congr (some false) k le_rfl).symm
          · intro _
            rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil,
              hmask_eq (some false), beq_self_eq_true]
            simp only [↓reduceIte]
            have hfl : ((List.range k).filter fun j =>
                (st.2.1 ++ [some false]).getD j none == some false) =
                ((List.range k).filter fun j => st.2.1.getD j none == some false) :=
              List.filter_congr fun j hj => by rw [hmask_lt (some false) j (List.mem_range.mp hj)]
            rw [hfl, List.length_append, List.length_singleton]
            have := hcnt hltq; omega
          · rw [writeBits_apply_of_ge st.1 (by rw [Nat.add_mul, one_mul] at hi; omega)]
            exact htail i (by
              have : k * b ≤ (k + 1) * b := Nat.mul_le_mul_right b (Nat.le_succ k); omega)
          · by_cases hjk : j < k
            · rw [hmask_lt (some false) j hjk] at hmj
              rw [writeBits_apply_of_lt st.1 (by
                have : (j + 1) * b ≤ k * b := Nat.mul_le_mul_right b hjk; omega)]
              exact hgoodB j hjk hmj i h1 h2
            · have hjeq : j = k := by omega
              rcases hjeq with rfl; rw [hmask_eq (some false)] at hmj; exact absurd rfl hmj
          · by_cases hjk : j < k
            · rw [hmask_lt (some false) j hjk] at hmj
              rw [hpref_congr (some false) j hjk.le]
              have hrc : readBits (writeBits st.1 (k * b) (b - s) idx) (j * b) (b - s) =
                  readBits st.1 (j * b) (b - s) :=
                readBits_congr fun i h1 h2 => writeBits_apply_of_lt st.1 (by
                  have : (j + 1) * b ≤ k * b := Nat.mul_le_mul_right b hjk
                  rw [Nat.add_mul, one_mul] at this; omega)
              rw [hrc]
              exact hbadB j hjk hmj
            · have hjeq : j = k := by omega
              rcases hjeq with rfl
              rw [hpref_congr (some false) j le_rfl, ← hhseq,
                readBits_writeBits st.1 hidx_lt hkbd]
              exact ⟨hgkF, rfl⟩
      · simp only [hltq, ↓reduceIte]
        refine ⟨by simp [hmlen], hhslen, hhspref, ?_, False.elim,
          fun i hi => htail i (by
            have : k * b ≤ (k + 1) * b := Nat.mul_le_mul_right b (Nat.le_succ k); omega),
          fun j hj hmj i h1 h2 => ?_, fun j hj hmj => ?_⟩
        · unfold goodPrefixFromTape
          rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil,
            hmask_eq none]
          have hfalse : (none == some true) = false := rfl
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte, List.append_nil]
          rw [hhseq]
          exact (hpref_congr none k le_rfl).symm
        · by_cases hjk : j < k
          · rw [hmask_lt none j hjk] at hmj
            exact hgoodB j hjk hmj i h1 h2
          · have hjeq : j = k := by omega
            rcases hjeq with rfl; exact htail i h1
        · by_cases hjk : j < k
          · rw [hmask_lt none j hjk] at hmj
            rw [hpref_congr none j hjk.le]
            exact hbadB j hjk hmj
          · have hjeq : j = k := by omega
            rcases hjeq with rfl; rw [hmask_eq none] at hmj; simp at hmj
  obtain ⟨hmlen, hhslen, hhspref, _, hcnt, htail, hgoodB, hbadB⟩ := hfwd_inv t le_rfl
  change mask.length = t at hmlen
  change hs1.length ≤ q at hhslen
  change IsGoodHashPrefix good b hs1 at hhspref
  refine ⟨hmlen, ?_⟩
  by_cases hfull : hs1.length = q
  · simp only [hfull, ↓reduceIte]
    refine ⟨trivial, hhspref, ?_⟩
    unfold hashCompRestore
    rw [hmlen]
    exact hashCompRestore_prefix_eq good hsb.le (by rw [hmlen]; exact hcat) τ t
      (by rw [hmlen]) τ1 htail hgoodB hbadB
  · simp only [hfull, ↓reduceIte]
    have hltq : hs1.length < q := lt_of_le_of_ne hhslen hfull
    have hbad_cnt : ((List.range mask.length).filter fun j =>
        mask.getD j none == some false).length + hs1.length = t := by
      rw [hmlen]; exact hcnt hltq
    have hnumBad_ge : t - q ≤ ((List.range mask.length).filter fun j =>
        mask.getD j none == some false).length := by omega
    have hfree_tot : q * b ≤ ((List.range mask.length).filter fun j =>
        mask.getD j none == some false).length * s :=
      hfree_cap.trans (Nat.mul_le_mul_right s hnumBad_ge)
    -- Greedy-search invariant over `m = 0 .. q`.
    let stepG (st : (Fin catLen → Bool) × List ℕ) (slot : ℕ) :=
      let τc := st.1; let hs := st.2
      let cand := ((List.range (2 ^ b)).find? fun h => good hs h).getD 0
      (writeFreeWord τc mask b s slot cand, hs ++ [cand])
    have hgr_inv : ∀ m ≤ q,
        let st := (List.range m).foldl stepG (τ1, [])
        st.2.length = m ∧
        IsGoodHashPrefix good b st.2 ∧
        (∀ slot < m, readFreeWord st.1 mask b s slot = st.2.getD slot 0) ∧
        (∀ i : Fin catLen, t * b ≤ i.val → st.1 i = τ i) ∧
        (∀ j < t, mask.getD j none ≠ some false →
          ∀ i : Fin catLen, j * b ≤ i.val → i.val < (j + 1) * b → st.1 i = τ i) ∧
        (∀ j < t, mask.getD j none = some false →
          good (goodPrefixFromTape τ mask b j) (readBits τ (j * b) b) = false ∧
          readBits st.1 (j * b) (b - s) =
            badRank (fun h => !good (goodPrefixFromTape τ mask b j) h) (readBits τ (j * b) b)) := by
      intro m hm
      induction m with
      | zero =>
        refine ⟨rfl, isGoodHashPrefix_nil good b, fun _ h => by omega, htail, hgoodB, hbadB⟩
      | succ m ih =>
        obtain ⟨hslen, hspref, hreads, hgtail, hggood, hgbad⟩ := ih (by omega)
        set st := (List.range m).foldl stepG (τ1, [])
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only [stepG]
        have hex_good : ∃ h ∈ List.range (2 ^ b), good st.2 h = true := by
          by_contra hnone
          push Not at hnone
          have hflt_eq : (List.range (2 ^ b)).filter (fun h => !good st.2 h) =
              List.range (2 ^ b) := by
            rw [List.filter_eq_self]
            intro h hh
            have hf := hnone h hh
            simp [Bool.eq_false_iff.mpr hf]
          have hcard := hdens st.2 (by omega) hspref
          rw [hflt_eq, List.length_range] at hcard
          have hstrict : 2 ^ (b - s) < 2 ^ b := Nat.pow_lt_pow_right (by omega) (by omega)
          omega
        have hfind_some : ∃ c, ((List.range (2 ^ b)).find? fun h => good st.2 h) = some c := by
          cases hf : (List.range (2 ^ b)).find? (fun h => good st.2 h) with
          | none =>
            obtain ⟨h, hmem, hg⟩ := hex_good
            exact absurd hg (by simpa using List.find?_eq_none.mp hf h hmem)
          | some c => exact ⟨c, rfl⟩
        obtain ⟨c, hc_find⟩ := hfind_some
        have hc_mem : c ∈ List.range (2 ^ b) := List.mem_of_find?_eq_some hc_find
        have hc_lt : c < 2 ^ b := List.mem_range.mp hc_mem
        have hc_good : good st.2 c = true := List.find?_some hc_find
        have hcand_eq : ((List.range (2 ^ b)).find? fun h => good st.2 h).getD 0 = c := by
          rw [hc_find]; rfl
        rw [hcand_eq]
        have hfree_m : (m + 1) * b ≤
            ((List.range mask.length).filter fun k => mask.getD k none == some false).length * s :=
          (Nat.mul_le_mul_right b hm).trans hfree_tot
        have hdiv_m : ∀ j < b, (m * b + j) / s <
            ((List.range mask.length).filter fun k => mask.getD k none == some false).length :=
          fun j hj => Nat.div_lt_of_lt_mul (by
            have : m * b + j < (m + 1) * b := by rw [Nat.add_mul, one_mul]; omega
            rw [Nat.mul_comm s]; exact lt_of_lt_of_le this hfree_m)
        refine ⟨by simp only [List.length_append, List.length_singleton]
                   exact congrArg (· + 1) hslen,
          isGoodHashPrefix_append_singleton hspref hc_lt hc_good, ?_, ?_, ?_, ?_⟩
        · intro slot hslot
          by_cases hsl : slot < m
          · have hget : (st.2 ++ [c]).getD slot 0 = st.2.getD slot 0 := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by omega : slot < st.2.length)]
            rw [hget, ← hreads slot hsl]
            refine readFreeWord_congr fun j hj hp => writeFreeWord_apply_of_ne st.1 mask b s m c
              fun j' hj' heq => ?_
            have hdiv_s : (slot * b + j) / s <
                ((List.range mask.length).filter fun k => mask.getD k none == some false).length :=
              Nat.div_lt_of_lt_mul (by
                have h1 : slot * b + j < (slot + 1) * b := by rw [Nat.add_mul, one_mul]; omega
                have h2 : (slot + 1) * b ≤ (m + 1) * b := Nat.mul_le_mul_right b (by omega)
                rw [Nat.mul_comm s]; exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2) hfree_m)
            have hinj := freeBitPos_injective hs_pos hsb.le (hdiv_m j' hj') hdiv_s heq
            have h1 : (slot + 1) * b ≤ m * b := Nat.mul_le_mul_right b hsl
            rw [Nat.add_mul, one_mul] at h1
            omega
          · have hseq : slot = m := by omega
            rcases hseq with rfl
            have hget : (st.2 ++ [c]).getD slot 0 = c := by
              simp [List.getD_eq_getElem?_getD, hslen]
            rw [hget]
            exact readFreeWord_writeFreeWord st.1 hs_pos hsb.le hc_lt hfree_m
              (by rw [hmlen]; exact hcat)
        · intro i hi
          rw [writeFreeWord_apply_of_ne st.1 mask b s m c fun j hj heq => ?_]
          · exact hgtail i hi
          · have hlt := freeBitPos_lt hs_pos hsb.le (hdiv_m j hj)
            rw [hmlen] at hlt; omega
        · intro j hj hgj i h1 h2
          rw [writeFreeWord_apply_of_ne st.1 mask b s m c fun u hu =>
            freeBitPos_disjoint_good_and_rank hs_pos hsb.le (hdiv_m u hu) ⟨h1, h2⟩ (Or.inl hgj)]
          exact hggood j hj hgj i h1 h2
        · intro j hj hbj
          obtain ⟨hbadj, hrankj⟩ := hgbad j hj hbj
          refine ⟨hbadj, ?_⟩
          have hrc : readBits (writeFreeWord st.1 mask b s m c) (j * b) (b - s) =
              readBits st.1 (j * b) (b - s) :=
            readBits_congr fun i h1 h2 =>
              writeFreeWord_apply_of_ne st.1 mask b s m c fun u hu =>
                freeBitPos_disjoint_good_and_rank hs_pos hsb.le (hdiv_m u hu)
                  ⟨h1, by rw [Nat.add_mul, one_mul]; omega⟩ (Or.inr h2)
          rw [hrc, hrankj]
    obtain ⟨hgrlen, hgrpref, hgrreads, hgrtail, hgrgood, hgrbad⟩ := hgr_inv q le_rfl
    refine ⟨hgrlen, hgrpref, hgrreads, ?_⟩
    unfold hashCompRestore
    rw [hmlen]
    exact hashCompRestore_prefix_eq good hsb.le (by rw [hmlen]; exact hcat) τ t
      (by rw [hmlen]) _ hgrtail hgrgood hgrbad

end CompressSpec

/-! ### 2. Real-`α ∈ [0, 0.5]` Catalytic Scaling (`log2.tex:58, 117-157`) -/

section AlphaScaling

/-- Oracle space scale `⌈(log₂ n + 1)^{1 + α}⌉₊` (`log2.tex:118`, `circuit.tex:178`). -/
@[expose] noncomputable def log1PlusAlpha (α : ℝ) (n : ℕ) : ℕ :=
  ⌈((Nat.log2 n + 1 : ℕ) : ℝ) ^ (1 + α)⌉₊

/-- Catalytic space scale `⌈(log₂ n + 1)^{2 - α}⌉₊` (`log2.tex:118`, `circuit.tex:178`). -/
@[expose] noncomputable def log2MinusAlpha (α : ℝ) (n : ℕ) : ℕ :=
  ⌈((Nat.log2 n + 1 : ℕ) : ℝ) ^ (2 - α)⌉₊

theorem log1PlusAlpha_zero (n : ℕ) : log1PlusAlpha 0 n = Nat.log2 n + 1 := by
  unfold log1PlusAlpha
  rw [add_zero, Real.rpow_one, Nat.ceil_natCast]

theorem log2MinusAlpha_zero (n : ℕ) : log2MinusAlpha 0 n = (Nat.log2 n + 1) ^ 2 := by
  unfold log2MinusAlpha
  rw [sub_zero, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← Nat.cast_pow,
    Nat.ceil_natCast]

theorem le_log1PlusAlpha {α : ℝ} (hα : 0 ≤ α) (n : ℕ) : Nat.log2 n + 1 ≤ log1PlusAlpha α n := by
  unfold log1PlusAlpha
  have hL : (1 : ℝ) ≤ ((Nat.log2 n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (Nat.log2 n)
  have hR : ((Nat.log2 n + 1 : ℕ) : ℝ) ≤ ((⌈((Nat.log2 n + 1 : ℕ) : ℝ) ^ (1 + α)⌉₊ : ℕ) : ℝ) :=
    calc ((Nat.log2 n + 1 : ℕ) : ℝ) = ((Nat.log2 n + 1 : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ((Nat.log2 n + 1 : ℕ) : ℝ) ^ (1 + α) :=
          Real.rpow_le_rpow_of_exponent_le hL (by linarith)
      _ ≤ ((⌈((Nat.log2 n + 1 : ℕ) : ℝ) ^ (1 + α)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  exact_mod_cast hR

theorem le_log2MinusAlpha {α : ℝ} (hα : α ≤ 1) (n : ℕ) : Nat.log2 n + 1 ≤ log2MinusAlpha α n := by
  unfold log2MinusAlpha
  have hL : (1 : ℝ) ≤ ((Nat.log2 n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (Nat.log2 n)
  have hR : ((Nat.log2 n + 1 : ℕ) : ℝ) ≤ ((⌈((Nat.log2 n + 1 : ℕ) : ℝ) ^ (2 - α)⌉₊ : ℕ) : ℝ) :=
    calc ((Nat.log2 n + 1 : ℕ) : ℝ) = ((Nat.log2 n + 1 : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ((Nat.log2 n + 1 : ℕ) : ℝ) ^ (2 - α) :=
          Real.rpow_le_rpow_of_exponent_le hL (by linarith)
      _ ≤ ((⌈((Nat.log2 n + 1 : ℕ) : ℝ) ^ (2 - α)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  exact_mod_cast hR

theorem log2MinusAlpha_le_sq {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    log2MinusAlpha α n ≤ (Nat.log2 n + 1) ^ 2 := by
  unfold log2MinusAlpha
  rw [Nat.ceil_le]
  have hL : (1 : ℝ) ≤ ((Nat.log2 n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (Nat.log2 n)
  calc ((Nat.log2 n + 1 : ℕ) : ℝ) ^ (2 - α)
      ≤ ((Nat.log2 n + 1 : ℕ) : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    _ = (((Nat.log2 n + 1) ^ 2 : ℕ) : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Nat.cast_pow]

/-- **Uniform real-`α` catalytic tape-length scaling lemma**:
measuring `catLen = (c + 2) * c * log2MinusAlpha α n + (c + 2) * c` on the catalytic tape yields
uniform parameters `(t, q, Δ)` with `t = O(log n)`, `(c + 1) * q ≤ t`, `ℓ ≤ q * Δ`, and
`Δ * (log₂ n + 1) ≤ (2 * dL + 1) * log1PlusAlpha α n`, for every real `α ∈ [0, 1/2]`. -/
theorem hashComp_alpha_scaling {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    {c dL n ℓ : ℕ} (hc : 2 ≤ c) (hdL : 1 ≤ dL) (hℓ1 : 1 ≤ ℓ)
    (hℓ : ℓ ≤ dL * (Nat.log2 n + 1)) :
    let L := Nat.log2 n + 1
    let b := c * L
    let catLen := (c + 2) * c * log2MinusAlpha α n + (c + 2) * c
    let t := catLen / b
    let q := min ℓ (max 1 (t / (c + 1)))
    let Δ := (ℓ + q - 1) / q
    t * b ≤ catLen ∧
    t ≤ (2 * c + 4) * L ∧
    1 ≤ q ∧ q ≤ ℓ ∧
    (c + 1) * q ≤ t ∧
    ℓ ≤ q * Δ ∧
    Δ * L ≤ (2 * dL + 1) * log1PlusAlpha α n := by
  intro L b catLen t q Δ
  have hLpos : 1 ≤ L := Nat.succ_pos _
  have hbpos : 0 < b := Nat.mul_pos (by omega) hLpos
  have hlog2_ge : L ≤ log2MinusAlpha α n := le_log2MinusAlpha (by linarith) n
  have hlog2_le : log2MinusAlpha α n ≤ L ^ 2 := log2MinusAlpha_le_sq hα0 n
  have hlog1_ge : L ≤ log1PlusAlpha α n := le_log1PlusAlpha hα0 n
  have htb : t * b ≤ catLen := Nat.div_mul_le_self catLen b
  have ht_le : t ≤ (2 * c + 4) * L := by
    refine Nat.div_le_of_le_mul ?_
    have h1 : (c + 2) * c * log2MinusAlpha α n ≤ (c + 2) * c * L ^ 2 :=
      Nat.mul_le_mul_left _ hlog2_le
    have h2 : (c + 2) * c ≤ (c + 2) * c * L ^ 2 :=
      Nat.le_mul_of_pos_right _ (by positivity)
    have h3 : 2 * ((c + 2) * c * L ^ 2) = (c * L) * ((2 * c + 4) * L) := by ring
    dsimp only [catLen, b]; omega
  have ht_ge : c + 2 ≤ t := by
    refine (Nat.le_div_iff_mul_le hbpos).mpr ?_
    have : (c + 2) * (c * L) ≤ (c + 2) * c * log2MinusAlpha α n := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left c hlog2_ge)
    dsimp only [catLen, b]; omega
  have hq1 : 1 ≤ q := le_min hℓ1 (le_max_left 1 _)
  have hqℓ : q ≤ ℓ := min_le_left _ _
  have hdiv_ge : 1 ≤ t / (c + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hq_le_div : q ≤ t / (c + 1) := (min_le_right _ _).trans (max_le hdiv_ge le_rfl)
  have hcq : (c + 1) * q ≤ t :=
    (Nat.mul_le_mul_left (c + 1) hq_le_div).trans (Nat.mul_div_le t (c + 1))
  have hℓqΔ : ℓ ≤ q * Δ := by
    have h1 : ℓ + q - 1 < q * (Δ + 1) := Nat.lt_mul_div_succ (ℓ + q - 1) (show 0 < q by omega)
    rw [mul_add, mul_one] at h1; omega
  have hΔL : Δ * L ≤ (2 * dL + 1) * log1PlusAlpha α n := by
    by_cases hq_eq : q = ℓ
    · have hΔ1 : Δ = 1 := by
        dsimp only [Δ]; rw [hq_eq]
        have : ℓ + ℓ - 1 = ℓ * 1 + (ℓ - 1) := by omega
        rw [this, Nat.mul_add_div (show 0 < ℓ by omega), Nat.div_eq_of_lt (by omega)]
      rw [hΔ1, one_mul]
      calc L ≤ log1PlusAlpha α n := hlog1_ge
        _ ≤ (2 * dL + 1) * log1PlusAlpha α n := Nat.le_mul_of_pos_left _ (by omega)
    · have hq_div : q = t / (c + 1) := by
        have hlt : q < ℓ := lt_of_le_of_ne hqℓ hq_eq
        have hmx : max 1 (t / (c + 1)) = t / (c + 1) := max_eq_right hdiv_ge
        have hmn : min ℓ (t / (c + 1)) = t / (c + 1) := by
          dsimp only [q] at hlt; rw [hmx] at hlt
          exact min_eq_right (by omega)
        dsimp only [q]; rw [hmx, hmn]
      have hLr : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLpos
      have hLposR : (0 : ℝ) < (L : ℝ) := by positivity
      have h1ma_ge : (1 : ℝ) ≤ (L : ℝ) ^ (1 - α) := by
        calc (1 : ℝ) = (L : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
          _ ≤ (L : ℝ) ^ (1 - α) := Real.rpow_le_rpow_of_exponent_le hLr (by linarith)
      have htb_gt : catLen < (t + 1) * b := by
        rw [mul_comm]; exact Nat.lt_mul_div_succ catLen hbpos
      have hcat_geR : ((c + 2 : ℕ) : ℝ) * (c : ℝ) * (L : ℝ) ^ (2 - α) ≤ (catLen : ℝ) := by
        have hceil : (L : ℝ) ^ (2 - α) ≤ (log2MinusAlpha α n : ℝ) := Nat.le_ceil _
        have h1 : ((c + 2 : ℕ) : ℝ) * (c : ℝ) * (L : ℝ) ^ (2 - α) ≤
            ((c + 2 : ℕ) : ℝ) * (c : ℝ) * (log2MinusAlpha α n : ℝ) :=
          mul_le_mul_of_nonneg_left hceil (by positivity)
        have h2 : ((c + 2 : ℕ) : ℝ) * (c : ℝ) * (log2MinusAlpha α n : ℝ) ≤ (catLen : ℝ) := by
          have hnat : (c + 2) * c * log2MinusAlpha α n ≤ catLen := Nat.le_add_right _ _
          have hcast : (((c + 2) * c * log2MinusAlpha α n : ℕ) : ℝ) ≤ (catLen : ℝ) := by
            exact_mod_cast hnat
          simpa [Nat.cast_mul] using hcast
        exact h1.trans h2
      have ht_gtR : ((c + 2 : ℕ) : ℝ) * (L : ℝ) ^ (1 - α) < (t + 1 : ℝ) := by
        have hbR : (b : ℝ) = (c : ℝ) * (L : ℝ) := by simp [b]
        have htbR : (catLen : ℝ) < ((t + 1 : ℕ) : ℝ) * (b : ℝ) := by exact_mod_cast htb_gt
        have hrpow : (L : ℝ) ^ (2 - α) = (L : ℝ) * (L : ℝ) ^ (1 - α) := by
          rw [show (2 - α : ℝ) = 1 + (1 - α) by ring, Real.rpow_add hLposR, Real.rpow_one]
        rw [hrpow] at hcat_geR
        have hlt := lt_of_le_of_lt hcat_geR htbR
        rw [hbR] at hlt
        have hcL_pos : (0 : ℝ) < (c : ℝ) * (L : ℝ) := by positivity
        have hlt' : ((c + 2 : ℕ) : ℝ) * (L : ℝ) ^ (1 - α) * ((c : ℝ) * (L : ℝ)) <
            ((t + 1 : ℕ) : ℝ) * ((c : ℝ) * (L : ℝ)) := by linarith
        have := lt_of_mul_lt_mul_right hlt' hcL_pos.le
        simpa [Nat.cast_add, Nat.cast_one] using this
      have hqt_gt : t < (c + 1) * (q + 1) := by
        rw [hq_div]; exact Nat.lt_mul_div_succ t (by omega)
      have h2q_gt : (L : ℝ) ^ (1 - α) ≤ (2 * q : ℝ) := by
        have hqtR : (t : ℝ) < ((c + 1 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ) := by exact_mod_cast hqt_gt
        have hc1_pos : (0 : ℝ) < ((c + 1 : ℕ) : ℝ) := by positivity
        have hcmp : ((c + 1 : ℕ) : ℝ) * (L : ℝ) ^ (1 - α) ≤
            ((c + 1 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ) := by
          have : ((c + 2 : ℕ) : ℝ) = ((c + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [this] at ht_gtR
          nlinarith
        have hq1_ge : (L : ℝ) ^ (1 - α) ≤ ((q + 1 : ℕ) : ℝ) :=
          le_of_mul_le_mul_left hcmp hc1_pos
        have hq_le_2q : ((q + 1 : ℕ) : ℝ) ≤ (2 * q : ℝ) := by
          have : q + 1 ≤ 2 * q := by omega
          exact_mod_cast this
        exact hq1_ge.trans hq_le_2q
      have hΔ_le : Δ ≤ ℓ / q + 1 := by
        dsimp only [Δ]
        have : ℓ + q - 1 ≤ ℓ + q := by omega
        calc (ℓ + q - 1) / q ≤ (ℓ + q) / q := Nat.div_le_div_right this
          _ = ℓ / q + 1 := Nat.add_div_right ℓ (by omega)
      have hΔR : ((Δ * L : ℕ) : ℝ) ≤ ((2 * dL + 1 : ℕ) : ℝ) * (L : ℝ) ^ (1 + α) := by
        have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
        have hdivR : ((ℓ / q : ℕ) : ℝ) ≤ (ℓ : ℝ) / (q : ℝ) := by
          rw [le_div_iff₀ hqposR]
          exact_mod_cast Nat.div_mul_le_self ℓ q
        have hℓR : (ℓ : ℝ) ≤ (dL : ℝ) * (L : ℝ) := by exact_mod_cast hℓ
        have hL1a : (L : ℝ) ^ (1 - α) * (L : ℝ) ^ (1 + α) = (L : ℝ) * (L : ℝ) := by
          rw [← Real.rpow_add hLposR, show (1 - α) + (1 + α) = (2 : ℝ) by ring,
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
        have hdiv_bound : (ℓ : ℝ) / (q : ℝ) * (L : ℝ) ≤ 2 * (dL : ℝ) * (L : ℝ) ^ (1 + α) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hqposR]
          calc (ℓ : ℝ) * (L : ℝ) ≤ (dL : ℝ) * ((L : ℝ) * (L : ℝ)) := by nlinarith
            _ = (dL : ℝ) * ((L : ℝ) ^ (1 - α) * (L : ℝ) ^ (1 + α)) := by rw [hL1a]
            _ ≤ (dL : ℝ) * ((2 * (q : ℝ)) * (L : ℝ) ^ (1 + α)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact mul_le_mul_of_nonneg_right h2q_gt (by positivity)
            _ = 2 * (dL : ℝ) * (L : ℝ) ^ (1 + α) * (q : ℝ) := by ring
        have hL_le_1a : (L : ℝ) ≤ (L : ℝ) ^ (1 + α) := by
          calc (L : ℝ) = (L : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (L : ℝ) ^ (1 + α) := Real.rpow_le_rpow_of_exponent_le hLr (by linarith)
        have hstep1 : ((Δ * L : ℕ) : ℝ) ≤ (((ℓ / q + 1 : ℕ) : ℝ) * (L : ℝ)) := by
          exact_mod_cast Nat.mul_le_mul_right L hΔ_le
        push_cast at hstep1 ⊢
        nlinarith
      have hceil : (L : ℝ) ^ (1 + α) ≤ (log1PlusAlpha α n : ℝ) := Nat.le_ceil _
      have htot : ((Δ * L : ℕ) : ℝ) ≤ (((2 * dL + 1) * log1PlusAlpha α n : ℕ) : ℝ) := by
        calc ((Δ * L : ℕ) : ℝ) ≤ ((2 * dL + 1 : ℕ) : ℝ) * (L : ℝ) ^ (1 + α) := hΔR
          _ ≤ ((2 * dL + 1 : ℕ) : ℝ) * (log1PlusAlpha α n : ℝ) :=
              mul_le_mul_of_nonneg_left hceil (by positivity)
          _ = (((2 * dL + 1) * log1PlusAlpha α n : ℕ) : ℝ) := by push_cast; rfl
      exact_mod_cast htot
  exact ⟨htb, ht_le, hq1, hqℓ, hcq, hℓqΔ, hΔL⟩

end AlphaScaling

/-! ### Semantic API Lemmas -/

theorem readBits_zero {catLen : ℕ} (τ : Fin catLen → Bool) (off : ℕ) :
    readBits τ off 0 = 0 := rfl

theorem readBits_succ {catLen : ℕ} (τ : Fin catLen → Bool) (off len : ℕ) :
    readBits τ off (len + 1) =
      (if h : off < catLen then (τ ⟨off, h⟩).toNat else 0) + 2 * readBits τ (off + 1) len := rfl

theorem writeBits_eq {catLen : ℕ} (τ : Fin catLen → Bool) (off len val : ℕ) :
    writeBits τ off len val =
      fun i => if off ≤ i.val ∧ i.val < off + len then val.testBit (i.val - off) else τ i := rfl

theorem badRank_eq (isBad : ℕ → Bool) (v : ℕ) :
    badRank isBad v = ((List.range v).filter fun h => isBad h).length := rfl

theorem nthBadIdx_eq (mask : List (Option Bool)) (j : ℕ) :
    nthBadIdx mask j =
      ((List.range mask.length).filter fun k => mask.getD k none == some false).getD j 0 := rfl

theorem freeBitPos_eq (mask : List (Option Bool)) (b s r : ℕ) :
    freeBitPos mask b s r = nthBadIdx mask (r / s) * b + (b - s) + (r % s) := rfl

theorem goodPrefixFromTape_eq {catLen : ℕ} (τ : Fin catLen → Bool)
    (mask : List (Option Bool)) (b k : ℕ) :
    goodPrefixFromTape τ mask b k =
      ((List.range k).filter fun j => mask.getD j none == some true).map
        (fun j => readBits τ (j * b) b) := rfl

theorem readFreeWord_eq {catLen : ℕ} (τ : Fin catLen → Bool) (mask : List (Option Bool))
    (b s slot : ℕ) :
    readFreeWord τ mask b s slot =
      (List.range b).foldl (fun acc j =>
        let p := freeBitPos mask b s (slot * b + j)
        let bit := if hp : p < catLen then (τ ⟨p, hp⟩).toNat else 0
        acc + bit * 2 ^ j) 0 := rfl

end Papers.arxiv_2512_09374

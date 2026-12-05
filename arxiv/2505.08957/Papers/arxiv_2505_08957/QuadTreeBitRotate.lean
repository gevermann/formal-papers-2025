module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Feng, Piotr Indyk, "Even Faster
   Algorithm for the Chamfer Distance", arXiv:2505.08957, https://arxiv.org/abs/2505.08957.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08957.QuadTreeRuntime
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: 3-Reversal Bit-Address Rotation and Packed-Word Swap Algebra

Bit-level algebra underlying the `O(d log t)` Case-2 (`d = 2^a ≤ t = 2^c`) Word-RAM matrix
transposition in `QuadTreeWordRAM.lean`, supporting Lemma 3.6 of Ying Feng and Piotr Indyk,
*Even Faster Algorithm for the Chamfer Distance* (`arXiv:2505.08957`):
- 3-reversal cyclic bit-address rotation schedule `rotateAddrSwaps a c` of length `≤ a + c`.
- Packed-word bit-string representation `unpackWords a c` and proof that applying
  `(rotateAddrSwaps a c).reverse` yields `quadHashTransposeString (2^c) h`.
- Constant-time bitwise word formulas `colSwapWord` and `crossSwapWord` using `periodicMask`.

## Main definitions

* `Papers.arxiv_2505_08957.swapAddrBits`, `Papers.arxiv_2505_08957.reverseSliceSwaps`,
  `Papers.arxiv_2505_08957.rotateAddrSwaps`: 3-reversal cyclic bit-address rotation schedule.
* `Papers.arxiv_2505_08957.unpackWords`: flat `(2^a * 2^c)`-bit string packed across `2^a` words.
* `Papers.arxiv_2505_08957.colSwapWord`, `Papers.arxiv_2505_08957.crossSwapWord`: bitwise
  word transformations for within-word and cross-word bit swaps.

## Main results

* `Papers.arxiv_2505_08957.applySwaps_rotateAddrSwaps_reverse`: 3-reversal rotates `[j | r]`
  to `[r | j]`.
* `Papers.arxiv_2505_08957.unpackWords_rotate_eq_quadHashTransposeString`: bit-rotation yields
  `quadHashTransposeString`.
* `Papers.arxiv_2505_08957.testBit_colSwapWord`,
  `Papers.arxiv_2505_08957.testBit_crossSwapWord`,
  `Papers.arxiv_2505_08957.testBit_mul_two_pow_add`.
-/

public section

namespace Papers.arxiv_2505_08957


/-! ### Bit-Address 3-Reversal Rotation Algebra -/

/-- Swap bit positions `p` and `q` in a natural number `addr`. -/
def swapAddrBits {m : ℕ} (p q : Fin m) (addr : ℕ) : ℕ :=
  let bp := addr.testBit p.val
  let bq := addr.testBit q.val
  if bp = bq then addr
  else addr ^^^ ((1 <<< p.val) ||| (1 <<< q.val))

/-- Evaluation equation for `swapAddrBits`. -/
theorem swapAddrBits_eq {m : ℕ} (p q : Fin m) (addr : ℕ) :
    swapAddrBits p q addr =
      if addr.testBit p.val = addr.testBit q.val then addr
      else addr ^^^ ((1 <<< p.val) ||| (1 <<< q.val)) := by rfl

/-- `swapAddrBits` swaps bits `p` and `q` and fixes all other bits. -/
theorem testBit_swapAddrBits {m : ℕ} (p q : Fin m) (addr b : ℕ) :
    (swapAddrBits p q addr).testBit b =
      if b = p.val then addr.testBit q.val
      else if b = q.val then addr.testBit p.val
      else addr.testBit b := by
  unfold swapAddrBits
  dsimp only
  by_cases heq : addr.testBit p.val = addr.testBit q.val
  · simp only [heq, ↓reduceIte]
    by_cases hbp : b = p.val
    · subst hbp; simp [heq]
    · by_cases hbq : b = q.val
      · subst hbq; simp [hbp]
      · simp [hbp, hbq]
  · simp only [heq, ↓reduceIte]
    by_cases hbp : b = p.val
    · subst hbp
      simp only [↓reduceIte, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft]
      have h1 : (1 : ℕ).testBit (p.val - p.val) = true := by simp
      simp only [le_refl, decide_true, Bool.true_and, h1, Bool.true_or, Bool.bne_true]
      cases hp : addr.testBit p.val <;> cases hq : addr.testBit q.val <;> simp_all
    · by_cases hbq : b = q.val
      · subst hbq
        simp only [hbp, ↓reduceIte, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft]
        have h1 : (1 : ℕ).testBit (q.val - q.val) = true := by simp
        simp only [le_refl, decide_true, Bool.true_and, h1, Bool.or_true, Bool.bne_true]
        cases hp : addr.testBit p.val <;> cases hq : addr.testBit q.val <;> simp_all
      · simp only [hbp, hbq, ↓reduceIte, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft]
        have hf : ∀ k : ℕ, b ≠ k → (decide (k ≤ b) && (1 : ℕ).testBit (b - k)) = false :=
          fun k hk ↦ by
            by_cases hle : k ≤ b
            · have hgt : 1 < 2 ^ (b - k) := by
                calc 1 < 2 ^ 1 := by norm_num
                  _ ≤ 2 ^ (b - k) := Nat.pow_le_pow_right (by norm_num) (by omega)
              simp [hle, Nat.testBit_lt_two_pow hgt]
            · simp [hle]
        rw [hf p.val hbp, hf q.val hbq]
        simp

/-- `swapAddrBits p q` preserves `< 2 ^ m`. -/
theorem swapAddrBits_lt {m : ℕ} (p q : Fin m) {addr : ℕ} (h : addr < 2 ^ m) :
    swapAddrBits p q addr < 2 ^ m := by
  by_contra hge
  push Not at hge
  have hpos : 0 < swapAddrBits p q addr / 2 ^ m := Nat.div_pos hge (Nat.two_pow_pos m)
  obtain ⟨r, hr⟩ : ∃ r, (swapAddrBits p q addr / 2 ^ m).testBit r = true := by
    by_contra hall; push Not at hall
    have : swapAddrBits p q addr / 2 ^ m = 0 :=
      Nat.eq_of_testBit_eq fun r ↦ by
        simp only [Nat.zero_testBit]; exact Bool.eq_false_iff.mpr (hall r)
    omega
  have htb : (swapAddrBits p q addr).testBit (r + m) = true := by
    rwa [← Nat.testBit_div_two_pow]
  rw [testBit_swapAddrBits] at htb
  have hne1 : r + m ≠ p.val := by omega
  have hne2 : r + m ≠ q.val := by omega
  simp only [hne1, hne2, ↓reduceIte] at htb
  have hfalse : addr.testBit (r + m) = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega)))
  rw [hfalse] at htb
  cases htb

/-- `swapAddrBits p q` is an involution. -/
theorem swapAddrBits_involutive {m : ℕ} (p q : Fin m) (addr : ℕ) :
    swapAddrBits p q (swapAddrBits p q addr) = addr := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [testBit_swapAddrBits]
  split_ifs with h1 h2
  · rw [testBit_swapAddrBits]
    by_cases hpq : q.val = p.val <;> simp [h1, hpq]
  · rw [testBit_swapAddrBits]; simp [h2]
  · rw [testBit_swapAddrBits]; simp [h1, h2]

/-- Reverse a contiguous slice `[lo, hi)` of address bits via `(hi - lo) / 2` disjoint swaps. -/
def reverseSliceSwaps {m : ℕ} (lo hi : ℕ) (hhi : hi ≤ m) : List (Fin m × Fin m) :=
  (List.range ((hi - lo) / 2)).attach.map fun ⟨i, hi_mem⟩ ↦
    have hi_lt : i < (hi - lo) / 2 := List.mem_range.mp hi_mem
    (⟨lo + i, by omega⟩, ⟨hi - 1 - i, by omega⟩)

/-- Every swap `(p, q)` in `reverseSliceSwaps lo hi hhi` satisfies `p.val < q.val`. -/
theorem reverseSliceSwaps_lt {m : ℕ} (lo hi : ℕ) (hhi : hi ≤ m)
    {pq : Fin m × Fin m} (hmem : pq ∈ reverseSliceSwaps lo hi hhi) :
    pq.1.val < pq.2.val := by
  unfold reverseSliceSwaps at hmem
  rw [List.mem_map] at hmem
  obtain ⟨⟨i, hi_mem⟩, _, rfl⟩ := hmem
  have hi_lt : i < (hi - lo) / 2 := List.mem_range.mp hi_mem
  dsimp only
  omega

/-- Applying a list of bit-index swaps to an address (left to right). -/
def applySwaps {m : ℕ} (swaps : List (Fin m × Fin m)) (addr : ℕ) : ℕ :=
  swaps.foldl (fun x pq ↦ swapAddrBits pq.1 pq.2 x) addr

/-- `applySwaps` on the empty list is the identity. -/
theorem applySwaps_nil {m : ℕ} (addr : ℕ) :
    applySwaps ([] : List (Fin m × Fin m)) addr = addr := by rfl

/-- `applySwaps` on a singleton list applies a single `swapAddrBits`. -/
theorem applySwaps_singleton {m : ℕ} (p q : Fin m) (addr : ℕ) :
    applySwaps [(p, q)] addr = swapAddrBits p q addr := by rfl

/-- `applySwaps` preserves `< 2 ^ m`. -/
theorem applySwaps_lt {m : ℕ} (swaps : List (Fin m × Fin m)) {addr : ℕ} (h : addr < 2 ^ m) :
    applySwaps swaps addr < 2 ^ m := by
  unfold applySwaps
  induction swaps generalizing addr with
  | nil => exact h
  | cons pq tl ih => exact ih (swapAddrBits_lt pq.1 pq.2 h)

/-- `applySwaps` distributes over list append. -/
theorem applySwaps_append {m : ℕ} (l₁ l₂ : List (Fin m × Fin m)) (addr : ℕ) :
    applySwaps (l₁ ++ l₂) addr = applySwaps l₂ (applySwaps l₁ addr) := by
  unfold applySwaps
  exact List.foldl_append

/-- Prefix helper: applying the first `k` disjoint swaps of `reverseSliceSwaps lo hi` (either
forward or in reverse) reverses the outer `k` bit pairs of `[lo, hi)` and fixes all others. -/
private theorem testBit_foldl_reverseSlice_prefix {m : ℕ} (lo hi : ℕ) (hhi : hi ≤ m)
    (k : ℕ) (hk : k ≤ (hi - lo) / 2) :
    let sw : List (Fin m × Fin m) :=
      (List.range k).attach.map fun ⟨i, hi_mem⟩ ↦
        have hi_lt : i < k := List.mem_range.mp hi_mem
        (⟨lo + i, by omega⟩, ⟨hi - 1 - i, by omega⟩)
    (∀ x b : ℕ, (applySwaps sw x).testBit b =
      if (lo ≤ b ∧ b < lo + k) ∨ (hi - k ≤ b ∧ b < hi) then x.testBit (lo + hi - 1 - b)
      else x.testBit b) ∧
    (∀ x b : ℕ, (applySwaps sw.reverse x).testBit b =
      if (lo ≤ b ∧ b < lo + k) ∨ (hi - k ≤ b ∧ b < hi) then x.testBit (lo + hi - 1 - b)
      else x.testBit b) := by
  induction k with
  | zero =>
    constructor <;> (intro x b; simp [applySwaps])
  | succ r ih =>
    obtain ⟨ih_fwd, ih_rev⟩ := ih (by omega)
    let sw_r : List (Fin m × Fin m) :=
      (List.range r).attach.map fun ⟨i, hi_mem⟩ ↦
        have hi_lt : i < r := List.mem_range.mp hi_mem
        (⟨lo + i, by omega⟩, ⟨hi - 1 - i, by omega⟩)
    let p_r : Fin m := ⟨lo + r, by omega⟩
    let q_r : Fin m := ⟨hi - 1 - r, by omega⟩
    have hlist :
        ((List.range (r + 1)).attach.map fun ⟨i, hi_mem⟩ ↦
          have hi_lt : i < r + 1 := List.mem_range.mp hi_mem
          ((⟨lo + i, by omega⟩ : Fin m), (⟨hi - 1 - i, by omega⟩ : Fin m))) =
        sw_r ++ [(p_r, q_r)] := by
      apply List.ext_getElem
      · simp [sw_r]
      · intro n h1 h2
        simp only [List.length_map, List.length_attach, List.length_range] at h1
        by_cases hnr : n < r
        · simp [sw_r, List.getElem_append_left, hnr]
        · have heq : n = r := by omega
          subst heq
          simp [sw_r, p_r, q_r]
    have hrev_list : (sw_r ++ [(p_r, q_r)]).reverse = (p_r, q_r) :: sw_r.reverse := by
      simp
    have hstep_b : ∀ (f : ℕ → ℕ),
        (∀ x b, (f x).testBit b =
          if (lo ≤ b ∧ b < lo + r) ∨ (hi - r ≤ b ∧ b < hi) then x.testBit (lo + hi - 1 - b)
          else x.testBit b) →
        ∀ x b, (swapAddrBits p_r q_r (f x)).testBit b =
          if (lo ≤ b ∧ b < lo + (r + 1)) ∨ (hi - (r + 1) ≤ b ∧ b < hi)
          then x.testBit (lo + hi - 1 - b) else x.testBit b := by
      intro f hf x b
      rw [testBit_swapAddrBits]
      by_cases hb1 : b = p_r.val
      · subst hb1
        have hcond : (lo ≤ p_r.val ∧ p_r.val < lo + (r + 1)) ∨
            (hi - (r + 1) ≤ p_r.val ∧ p_r.val < hi) := by
          left; dsimp only [p_r]; omega
        have hnot_q : ¬ ((lo ≤ q_r.val ∧ q_r.val < lo + r) ∨
            (hi - r ≤ q_r.val ∧ q_r.val < hi)) := by
          dsimp only [q_r]; omega
        have hsub : lo + hi - 1 - p_r.val = q_r.val := by dsimp only [p_r, q_r]; omega
        simp only [↓reduceIte, hcond, hsub, hf x q_r.val, hnot_q]
      · by_cases hb2 : b = q_r.val
        · subst hb2
          have hcond : (lo ≤ q_r.val ∧ q_r.val < lo + (r + 1)) ∨
              (hi - (r + 1) ≤ q_r.val ∧ q_r.val < hi) := by
            right; dsimp only [q_r]; omega
          have hnot_p : ¬ ((lo ≤ p_r.val ∧ p_r.val < lo + r) ∨
              (hi - r ≤ p_r.val ∧ p_r.val < hi)) := by
            dsimp only [p_r]; omega
          have hsub : lo + hi - 1 - q_r.val = p_r.val := by dsimp only [p_r, q_r]; omega
          simp only [hb1, ↓reduceIte, hcond, hsub, hf x p_r.val, hnot_p]
        · simp only [hb1, hb2, ↓reduceIte, hf x b]
          have hiff : ((lo ≤ b ∧ b < lo + r) ∨ (hi - r ≤ b ∧ b < hi)) ↔
              ((lo ≤ b ∧ b < lo + (r + 1)) ∨ (hi - (r + 1) ≤ b ∧ b < hi)) := by
            dsimp only [p_r, q_r] at hb1 hb2; omega
          simp only [hiff]
    constructor
    · intro x b
      rw [hlist, applySwaps_append]
      exact hstep_b (applySwaps sw_r) ih_fwd x b
    · intro x b
      rw [hlist, hrev_list]
      change (applySwaps sw_r.reverse (swapAddrBits p_r q_r x)).testBit b = _
      rw [ih_rev]
      by_cases hcond : (lo ≤ b ∧ b < lo + r) ∨ (hi - r ≤ b ∧ b < hi)
      · have hcond1 : (lo ≤ b ∧ b < lo + (r + 1)) ∨ (hi - (r + 1) ≤ b ∧ b < hi) := by omega
        have hne1 : lo + hi - 1 - b ≠ p_r.val := by dsimp only [p_r]; omega
        have hne2 : lo + hi - 1 - b ≠ q_r.val := by dsimp only [q_r]; omega
        simp only [hcond, hcond1, ↓reduceIte, testBit_swapAddrBits, hne1, hne2]
      · simp only [hcond, ↓reduceIte, testBit_swapAddrBits]
        by_cases hb1 : b = p_r.val
        · subst hb1
          have hcond1 : (lo ≤ p_r.val ∧ p_r.val < lo + (r + 1)) ∨
              (hi - (r + 1) ≤ p_r.val ∧ p_r.val < hi) := by
            left; dsimp only [p_r]; omega
          have hsub : lo + hi - 1 - p_r.val = q_r.val := by dsimp only [p_r, q_r]; omega
          simp only [↓reduceIte, hcond1, hsub]
        · by_cases hb2 : b = q_r.val
          · subst hb2
            have hcond1 : (lo ≤ q_r.val ∧ q_r.val < lo + (r + 1)) ∨
                (hi - (r + 1) ≤ q_r.val ∧ q_r.val < hi) := by
              right; dsimp only [q_r]; omega
            have hsub : lo + hi - 1 - q_r.val = p_r.val := by dsimp only [p_r, q_r]; omega
            simp only [hb1, ↓reduceIte, hcond1, hsub]
          · have hcond1 : ¬ ((lo ≤ b ∧ b < lo + (r + 1)) ∨ (hi - (r + 1) ≤ b ∧ b < hi)) := by
              dsimp only [p_r, q_r] at hb1 hb2; omega
            simp only [hb1, hb2, hcond1, ↓reduceIte]

/-- Bit characterization of `applySwaps (reverseSliceSwaps lo hi hhi).reverse`:
reverses bit positions in `[lo, hi)` and fixes all bits outside `[lo, hi)`. -/
theorem testBit_applySwaps_reverseSlice_rev {m : ℕ} (lo hi : ℕ) (hhi : hi ≤ m) (addr b : ℕ) :
    (applySwaps (reverseSliceSwaps lo hi hhi).reverse addr).testBit b =
      if lo ≤ b ∧ b < hi then addr.testBit (lo + hi - 1 - b) else addr.testBit b := by
  have h := (testBit_foldl_reverseSlice_prefix lo hi hhi ((hi - lo) / 2) le_rfl).2 addr b
  change (applySwaps (reverseSliceSwaps lo hi hhi).reverse addr).testBit b = _ at h
  rw [h]
  by_cases hmid : lo ≤ b ∧ b < hi
  · by_cases houter : (lo ≤ b ∧ b < lo + (hi - lo) / 2) ∨ (hi - (hi - lo) / 2 ≤ b ∧ b < hi)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true houter), ite_eq_left_of_eq_true _ _ (eq_true hmid)]
    · have heq : lo + hi - 1 - b = b := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false houter),
        ite_eq_left_of_eq_true _ _ (eq_true hmid), heq]
  · have houter : ¬ ((lo ≤ b ∧ b < lo + (hi - lo) / 2) ∨ (hi - (hi - lo) / 2 ≤ b ∧ b < hi)) := by
      omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false houter),
      ite_eq_right_of_eq_false _ _ (eq_false hmid)]

/-- 3-reversal schedule in execution order for Case 2 (`2^a × 2^c` matrix transposition):
running these swaps sequentially on packed words transforms `h(x)` into `h(x)ᵀ`. -/
def rotateAddrSwaps (a c : ℕ) : List (Fin (a + c) × Fin (a + c)) :=
  reverseSliceSwaps c (a + c) le_rfl ++
  reverseSliceSwaps 0 c (by omega) ++
  reverseSliceSwaps 0 (a + c) le_rfl

/-- `rotateAddrSwaps a c` uses at most `a + c` single-bit transpositions. -/
theorem length_rotateAddrSwaps_le (a c : ℕ) :
    (rotateAddrSwaps a c).length ≤ a + c := by
  unfold rotateAddrSwaps reverseSliceSwaps
  simp only [List.length_append, List.length_map, List.length_attach, List.length_range]
  omega

/-- Every swap `(p, q)` in `rotateAddrSwaps a c` has `p.val < q.val`. -/
theorem rotateAddrSwaps_lt {a c : ℕ} {pq : Fin (a + c) × Fin (a + c)}
    (hmem : pq ∈ rotateAddrSwaps a c) : pq.1.val < pq.2.val := by
  unfold rotateAddrSwaps at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with (h1 | h2) | h3
  · exact reverseSliceSwaps_lt c (a + c) le_rfl h1
  · exact reverseSliceSwaps_lt 0 c (by omega) h2
  · exact reverseSliceSwaps_lt 0 (a + c) le_rfl h3

/-- Helper: bit `b` of `q * 2 ^ k + r` when `r < 2 ^ k`. -/
theorem testBit_mul_two_pow_add {k q r : ℕ} (hr : r < 2 ^ k) (b : ℕ) :
    (q * 2 ^ k + r).testBit b = if b < k then r.testBit b else q.testBit (b - k) := by
  rw [Nat.mul_comm q (2 ^ k), Nat.testBit_two_pow_mul_add q hr]

/-- **3-reversal rotation correctness**:
Applying `(rotateAddrSwaps a c).reverse` maps flat transposed address `j * 2^a + r`
(`j < 2^c`, `r < 2^a`) to flat original address `r * 2^c + j`. -/
theorem applySwaps_rotateAddrSwaps_reverse {a c j r : ℕ} (hj : j < 2 ^ c) (hr : r < 2 ^ a) :
    applySwaps (rotateAddrSwaps a c).reverse (j * 2 ^ a + r) = r * 2 ^ c + j := by
  have hrev : (rotateAddrSwaps a c).reverse =
      (reverseSliceSwaps 0 (a + c) le_rfl).reverse ++
      (reverseSliceSwaps 0 c (by omega)).reverse ++
      (reverseSliceSwaps c (a + c) le_rfl).reverse := by
    unfold rotateAddrSwaps
    simp [List.reverse_append, List.append_assoc]
  rw [hrev, applySwaps_append, applySwaps_append]
  apply Nat.eq_of_testBit_eq
  intro b
  rw [testBit_applySwaps_reverseSlice_rev, testBit_mul_two_pow_add hj]
  by_cases hbc : b < c
  · have hnot : ¬ (c ≤ b ∧ b < a + c) := by omega
    simp only [hnot, hbc, ↓reduceIte]
    rw [testBit_applySwaps_reverseSlice_rev]
    have h0c : 0 ≤ b ∧ b < c := ⟨Nat.zero_le _, hbc⟩
    simp only [h0c.1, h0c.2, and_self, ↓reduceIte]
    rw [testBit_applySwaps_reverseSlice_rev]
    have h0ac : 0 ≤ 0 + c - 1 - b ∧ 0 + c - 1 - b < a + c := by omega
    simp only [h0ac.1, h0ac.2, and_self, ↓reduceIte, testBit_mul_two_pow_add hr]
    have hge_a : ¬ (0 + (a + c) - 1 - (0 + c - 1 - b) < a) := by omega
    have hidx : 0 + (a + c) - 1 - (0 + c - 1 - b) - a = b := by omega
    simp only [hge_a, ↓reduceIte, hidx]
  · simp only [hbc, ↓reduceIte]
    by_cases hbac : b < a + c
    · have hcac : c ≤ b ∧ b < a + c := ⟨not_lt.mp hbc, hbac⟩
      simp only [hcac.1, hcac.2, and_self, ↓reduceIte]
      rw [testBit_applySwaps_reverseSlice_rev]
      have hnot0c : ¬ (0 ≤ c + (a + c) - 1 - b ∧ c + (a + c) - 1 - b < c) := by omega
      simp only [hnot0c, ↓reduceIte]
      rw [testBit_applySwaps_reverseSlice_rev]
      have h0ac : 0 ≤ c + (a + c) - 1 - b ∧ c + (a + c) - 1 - b < a + c := by omega
      simp only [h0ac.1, h0ac.2, and_self, ↓reduceIte, testBit_mul_two_pow_add hr]
      have hidx : 0 + (a + c) - 1 - (c + (a + c) - 1 - b) = b - c := by omega
      rw [hidx]
      have hlt_a : b - c < a := by omega
      simp only [hlt_a, ↓reduceIte]
    · have hnot : ¬ (c ≤ b ∧ b < a + c) := by omega
      simp only [hnot, ↓reduceIte]
      rw [testBit_applySwaps_reverseSlice_rev]
      have hnot0c : ¬ (0 ≤ b ∧ b < c) := by omega
      simp only [hnot0c, ↓reduceIte]
      rw [testBit_applySwaps_reverseSlice_rev]
      have hnot0ac : ¬ (0 ≤ b ∧ b < a + c) := by omega
      simp only [hnot0ac, ↓reduceIte, testBit_mul_two_pow_add hr]
      have hna : ¬ b < a := by omega
      simp only [hna, ↓reduceIte]
      have h1 : j.testBit (b - a) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have h2 : r.testBit (b - c) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [h1, h2]

/-! ### Packed-Word Representation `unpackWords` -/

/-- Unpack an array of `2^a` words (each of `2^c` bits, MSB-first) into a flat `(2^a * 2^c)`-bit
string: bit `r * 2^c + j` (`r < 2^a`, `j < 2^c`) is bit `2^c - 1 - j` of word `W r`. -/
def unpackWords (a c : ℕ) (W : Fin (2 ^ a) → ℕ) (idx : Fin (2 ^ a * 2 ^ c)) : Bool :=
  (W ⟨idx.val / 2 ^ c,
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))⟩).testBit
    (2 ^ c - 1 - idx.val % 2 ^ c)

/-- Evaluation of `unpackWords` at `r * 2^c + j` (`r < 2^a`, `j < 2^c`). -/
theorem unpackWords_apply {a c r j : ℕ} (W : Fin (2 ^ a) → ℕ) (hr : r < 2 ^ a) (hj : j < 2 ^ c) :
    unpackWords a c W
        ⟨r * 2 ^ c + j, by
          have h1 : (r + 1) * 2 ^ c ≤ 2 ^ a * 2 ^ c := Nat.mul_le_mul_right _ hr
          rw [add_mul, one_mul] at h1; omega⟩ =
      (W ⟨r, hr⟩).testBit (2 ^ c - 1 - j) := by
  unfold unpackWords
  have hc : 0 < 2 ^ c := Nat.two_pow_pos c
  have hdiv : (r * 2 ^ c + j) / 2 ^ c = r := by
    rw [Nat.mul_comm r (2 ^ c), Nat.mul_add_div hc, Nat.div_eq_of_lt hj, add_zero]
  have hmod : (r * 2 ^ c + j) % 2 ^ c = j := by
    rw [Nat.mul_comm r (2 ^ c), Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  dsimp only
  rw [hmod]
  congr 2
  ext
  exact hdiv

/-- On initial array `h : Fin (2^a) → ℕ`, applying the reversed `rotateAddrSwaps a c` permutation
to `unpackWords a c h` recovers `quadHashTransposeString (2^c) h` identically. -/
theorem unpackWords_rotate_eq_quadHashTransposeString {a c : ℕ} (h W : Fin (2 ^ a) → ℕ)
    (hW : ∀ idx : Fin (2 ^ a * 2 ^ c),
      unpackWords a c W idx =
        unpackWords a c h
          ⟨applySwaps (rotateAddrSwaps a c).reverse idx.val,
            lt_of_lt_of_eq
              (applySwaps_lt _ (lt_of_lt_of_eq idx.isLt (pow_add 2 a c).symm))
              (pow_add 2 a c)⟩) :
    unpackWords a c W = quadHashTransposeString (2 ^ c) h := by
  funext idx
  rw [hW idx]
  have ha_pos : 0 < 2 ^ a := Nat.two_pow_pos a
  set j := idx.val / 2 ^ a
  set r := idx.val % 2 ^ a
  have hr : r < 2 ^ a := Nat.mod_lt _ ha_pos
  have hj : j < 2 ^ c := Nat.div_lt_of_lt_mul idx.isLt
  have hidx_val : idx.val = j * 2 ^ a + r := by
    have hdm := Nat.div_add_mod idx.val (2 ^ a)
    dsimp only [j, r]; linarith
  have hrot : applySwaps (rotateAddrSwaps a c).reverse idx.val = r * 2 ^ c + j := by
    rw [hidx_val]; exact applySwaps_rotateAddrSwaps_reverse hj hr
  have hidx_eq : idx = ⟨j * 2 ^ a + r, by
      have hi := idx.isLt; omega⟩ := by ext; exact hidx_val
  have hfin_eq : (⟨applySwaps (rotateAddrSwaps a c).reverse idx.val,
      lt_of_lt_of_eq
        (applySwaps_lt _ (lt_of_lt_of_eq idx.isLt (pow_add 2 a c).symm))
        (pow_add 2 a c)⟩ : Fin (2 ^ a * 2 ^ c)) =
      ⟨r * 2 ^ c + j, by
        have h1 : (r + 1) * 2 ^ c ≤ 2 ^ a * 2 ^ c := Nat.mul_le_mul_right _ hr
        rw [add_mul, one_mul] at h1; omega⟩ := by
    ext; exact hrot
  rw [hfin_eq, unpackWords_apply h hr hj]
  conv_rhs => rw [hidx_eq]
  rw [quadHashTransposeString_apply h hj hr]

/-! ### Bit-Level Word-RAM Formulae for All 3 Single-Bit Swap Cases -/

/-- When bit `k` of `y` is `false`, `y ^^^ (1 <<< k) = y + 2 ^ k`. -/
theorem xor_one_shl_eq_add {y k : ℕ} (hy : y.testBit k = false) :
    y ^^^ (1 <<< k) = y + 2 ^ k := by
  have hdm := Nat.div_add_mod y (2 ^ k)
  have hrem : y % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have heven : y / 2 ^ k % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at hy
    rcases Nat.mod_two_eq_zero_or_one (y / 2 ^ k) with h0 | h1
    · exact h0
    · simp [h1] at hy
  have hdm2 := Nat.div_add_mod (y / 2 ^ k) 2
  set q := y / 2 ^ k / 2
  have hy_eq : y = (2 * q) * 2 ^ k + y % 2 ^ k := by
    have hmul : 2 ^ k * (2 * q) = 2 ^ k * (y / 2 ^ k) := congrArg (2 ^ k * ·) (by omega)
    linarith
  have hadd_eq : y + 2 ^ k = (2 * q + 1) * 2 ^ k + y % 2 ^ k := by
    conv_lhs => rw [hy_eq]
    ring
  apply Nat.eq_of_testBit_eq; intro b
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft, hadd_eq, testBit_mul_two_pow_add hrem, hy_eq,
    testBit_mul_two_pow_add hrem]
  by_cases hbk : b < k
  · have hnot : ¬ k ≤ b := by omega
    simp [hbk, hnot]
  · simp only [hbk, ↓reduceIte]
    have hle : k ≤ b := not_lt.mp hbk
    by_cases hbeq : b = k
    · subst hbeq
      simp [Nat.testBit_zero]
    · have hgt : 1 < 2 ^ (b - k) := by
        calc 1 < 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (b - k) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp only [hle, decide_true, Bool.true_and, Nat.testBit_lt_two_pow hgt, Bool.bne_false]
      obtain ⟨m, hm⟩ : ∃ m, b - k = m + 1 := ⟨b - k - 1, by omega⟩
      rw [hm, Nat.testBit_succ, Nat.testBit_succ]
      have hdiv1 : (2 * q) / 2 = q := Nat.mul_div_right q (by norm_num)
      have hdiv2 : (2 * q + 1) / 2 = q := by
        rw [Nat.mul_add_div (by norm_num : 0 < 2)]; simp
      rw [hdiv1, hdiv2]

/-- When bit `k` of `y` is `true`, `(y ^^^ (1 <<< k)) + 2 ^ k = y`. -/
theorem xor_one_shl_add_eq {y k : ℕ} (hy : y.testBit k = true) :
    (y ^^^ (1 <<< k)) + 2 ^ k = y := by
  have hfalse : (y ^^^ (1 <<< k)).testBit k = false := by
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
    simp [hy]
  have h1 := xor_one_shl_eq_add hfalse
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h1
  exact h1.symm

/-- Helper: bit `k` of `n` is `true` iff `2^k ≤ n % 2^(k+1)`. -/
private theorem testBit_eq_decide_mod_ge (n k : ℕ) :
    n.testBit k = decide (2 ^ k ≤ n % 2 ^ (k + 1)) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h1 : n / 2 ^ k % 2 = 1 ↔ 2 ^ k ≤ n % 2 ^ (k + 1) := by
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
    have hdm := Nat.div_add_mod n (2 ^ k)
    have hdm2 := Nat.div_add_mod (n / 2 ^ k) 2
    have hrem : n % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have hmul : 2 ^ k * (2 * (n / 2 ^ k / 2) + n / 2 ^ k % 2) = 2 ^ k * (n / 2 ^ k) :=
      congrArg (2 ^ k * ·) hdm2
    have hn_eq : n = 2 ^ (k + 1) * (n / 2 ^ k / 2) +
        (2 ^ k * (n / 2 ^ k % 2) + n % 2 ^ k) := by
      rw [hpow]; linarith
    have hrem2 : 2 ^ k * (n / 2 ^ k % 2) + n % 2 ^ k < 2 ^ (k + 1) := by
      rw [hpow]
      rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ k) with h0 | h1'
      · rw [h0]; omega
      · rw [h1']; omega
    have hmod_eq : n % 2 ^ (k + 1) = 2 ^ k * (n / 2 ^ k % 2) + n % 2 ^ k := by
      conv_lhs => rw [hn_eq]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem2]
    rw [hmod_eq]
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ k) with h0 | h1'
    · rw [h0]; simp only [zero_ne_one, mul_zero, zero_add, false_iff, not_le]; exact hrem
    · rw [h1']; simp only [mul_one, true_iff]; omega
  exact decide_eq_decide.mpr h1

/-- Helper: for `b < 2^c` and `p < c`, bit `p` of `2^c - 1 - b` is `!(b.testBit p)`. -/
theorem testBit_two_pow_sub_one_sub {c p b : ℕ} (hp : p < c) (hb : b < 2 ^ c) :
    (2 ^ c - 1 - b).testBit p = !b.testBit p := by
  have hpow : 2 ^ (p + 1) ∣ 2 ^ c := Nat.pow_dvd_pow 2 hp
  obtain ⟨q, hq⟩ := hpow
  have h2p : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ, mul_comm]
  have hq_lt : b / 2 ^ (p + 1) < q := Nat.div_lt_of_lt_mul (hq ▸ hb)
  have hdm := Nat.div_add_mod b (2 ^ (p + 1))
  have hrem : b % 2 ^ (p + 1) < 2 ^ (p + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hsub : 2 ^ c - 1 - b = 2 ^ (p + 1) * (q - 1 - b / 2 ^ (p + 1)) +
      (2 ^ (p + 1) - 1 - b % 2 ^ (p + 1)) := by
    have h1 : 2 ^ (p + 1) * (q - 1 - b / 2 ^ (p + 1)) +
        2 ^ (p + 1) * (b / 2 ^ (p + 1)) + 2 ^ (p + 1) = 2 ^ c := by
      rw [← mul_add, ← mul_add_one, hq]; congr 1; omega
    omega
  have hmod : (2 ^ c - 1 - b) % 2 ^ (p + 1) = 2 ^ (p + 1) - 1 - b % 2 ^ (p + 1) := by
    rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [testBit_eq_decide_mod_ge, testBit_eq_decide_mod_ge, hmod]
  by_cases hge : 2 ^ p ≤ b % 2 ^ (p + 1) <;> simp [hge] <;> omega

/-- Helper: `periodicMask (2^c) (2^p)` tests `b < 2^c ∧ !b.testBit p`. -/
private theorem testBit_periodicMask_two_pow {c p : ℕ} (hp : p < c) (b : ℕ) :
    (periodicMask (2 ^ c) (2 ^ p)).testBit b = decide (b < 2 ^ c ∧ b.testBit p = false) := by
  have h2p : 2 * 2 ^ p = 2 ^ (p + 1) := by rw [pow_succ, mul_comm]
  have hdvd : 2 * 2 ^ p ∣ 2 ^ c := h2p ▸ Nat.pow_dvd_pow 2 hp
  rw [testBit_periodicMask Nat.one_le_two_pow hdvd, h2p, testBit_eq_decide_mod_ge]
  by_cases h1 : b < 2 ^ c <;> by_cases h2 : 2 ^ p ≤ b % 2 ^ (p + 1) <;> simp [h1, h2]
  omega

/-- Helper: `periodicMask (2^c) (2^p) <<< 2^p` tests `b < 2^c ∧ b.testBit p`. -/
private theorem testBit_periodicMask_two_pow_shl {c p : ℕ} (hp : p < c) (b : ℕ) :
    (periodicMask (2 ^ c) (2 ^ p) <<< 2 ^ p).testBit b =
      decide (b < 2 ^ c ∧ b.testBit p = true) := by
  have h2p : 2 * 2 ^ p = 2 ^ (p + 1) := by rw [pow_succ, mul_comm]
  have hdvd : 2 * 2 ^ p ∣ 2 ^ c := h2p ▸ Nat.pow_dvd_pow 2 hp
  rw [testBit_periodicMask_shiftLeft Nat.one_le_two_pow hdvd, h2p, testBit_eq_decide_mod_ge]
  by_cases h1 : b < 2 ^ c <;> by_cases h2 : 2 ^ p ≤ b % 2 ^ (p + 1) <;> simp [h1, h2]

/-- Within-word column-bit swap word expression for `p < q < c` (Case B). -/
def colSwapWord (c p q x : ℕ) : ℕ :=
  let J := 2 ^ c
  let hp := 2 ^ p
  let hq := 2 ^ q
  let mP0 := periodicMask J hp
  let mP1 := mP0 <<< hp
  let mQ0 := periodicMask J hq
  let mQ1 := mQ0 <<< hq
  let m10 := mP1 &&& mQ0
  let m01 := mP0 &&& mQ1
  let mKeep := (2 ^ J - 1) ^^^ (m10 ||| m01)
  (x &&& mKeep) ||| ((x &&& m10) <<< (hq - hp)) ||| ((x &&& m01) >>> (hq - hp))

/-- Bitwise correctness of `colSwapWord c p q x` (`p < q < c`):
bit `b` of `colSwapWord c p q x` is `x.testBit (swapAddrBits p q b)` for `b < 2^c` and `false`
for `b ≥ 2^c`. -/
theorem testBit_colSwapWord {c p q : ℕ} (hpq : p < q) (hq : q < c) (x b : ℕ) :
    (colSwapWord c p q x).testBit b =
      if b < 2 ^ c then x.testBit (swapAddrBits (⟨p, by omega⟩ : Fin c) ⟨q, hq⟩ b) else false := by
  have hp : p < c := lt_trans hpq hq
  have hlt_pow : 2 ^ p < 2 ^ q := Nat.pow_lt_pow_right (by norm_num) hpq
  have h2p_dvd : 2 * 2 ^ p ∣ 2 ^ c := (by rw [pow_succ, mul_comm] : 2 * 2 ^ p = 2 ^ (p + 1)) ▸
    Nat.pow_dvd_pow 2 hp
  have h2q_dvd : 2 * 2 ^ q ∣ 2 ^ c := (by rw [pow_succ, mul_comm] : 2 * 2 ^ q = 2 ^ (q + 1)) ▸
    Nat.pow_dvd_pow 2 hq
  -- Key arithmetic facts when bit p ≠ bit q
  have hadd_sub_bits : ∀ y : ℕ, y.testBit p = false → y.testBit q = true →
      2 ^ q - 2 ^ p ≤ y ∧
      y - (2 ^ q - 2 ^ p) = swapAddrBits (⟨p, hp⟩ : Fin c) ⟨q, hq⟩ y := by
    intro y hyp hyq
    have hge : 2 ^ q ≤ y := by
      by_contra hlt; push Not at hlt
      have := Nat.testBit_lt_two_pow hlt; rw [this] at hyq; cases hyq
    have hge_sub : 2 ^ q - 2 ^ p ≤ y := le_trans (Nat.sub_le _ _) hge
    refine ⟨hge_sub, ?_⟩
    have h1 : y = (y ^^^ ((1 <<< p) ||| (1 <<< q))) + (2 ^ q - 2 ^ p) := by
      have hy_xor_p : y ^^^ (1 <<< p) = y + 2 ^ p := xor_one_shl_eq_add hyp
      have hy_and_q : (y + 2 ^ p).testBit q = true := by
        rw [← hy_xor_p, Nat.testBit_xor, Nat.testBit_shiftLeft]
        have hgt : 1 < 2 ^ (q - p) := by
          calc 1 < 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (q - p) := Nat.pow_le_pow_right (by norm_num) (by omega)
        simp [hpq.le, Nat.testBit_lt_two_pow hgt, hyq]
      have hz_eq : (y ^^^ ((1 <<< p) ||| (1 <<< q))) = (y + 2 ^ p) ^^^ (1 <<< q) := by
        rw [← hy_xor_p]
        apply Nat.eq_of_testBit_eq; intro k
        simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft]
        by_cases hkp : k = p <;> by_cases hkq : k = q
        · omega
        · rw [hkp]
          have : ¬ q ≤ p := by omega
          simp [this]
        · rw [hkq]
          have hgt : 1 < 2 ^ (q - p) := by
            calc 1 < 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (q - p) := Nat.pow_le_pow_right (by norm_num) (by omega)
          simp [hpq.le, Nat.testBit_lt_two_pow hgt]
        · have hf : ∀ r : ℕ, k ≠ r → (decide (r ≤ k) && (1 : ℕ).testBit (k - r)) = false := by
            intro r hkr
            by_cases hle : r ≤ k
            · have hgt : 1 < 2 ^ (k - r) := by
                calc 1 < 2 ^ 1 := by norm_num
                  _ ≤ 2 ^ (k - r) := Nat.pow_le_pow_right (by norm_num) (by omega)
              simp [hle, Nat.testBit_lt_two_pow hgt]
            · simp [hle]
          simp [hf p hkp, hf q hkq]
      have hz_add : ((y + 2 ^ p) ^^^ (1 <<< q)) + 2 ^ q = y + 2 ^ p :=
        xor_one_shl_add_eq hy_and_q
      rw [hz_eq]
      omega
    have hsw : swapAddrBits (⟨p, hp⟩ : Fin c) ⟨q, hq⟩ y = y ^^^ ((1 <<< p) ||| (1 <<< q)) := by
      unfold swapAddrBits; dsimp only; rw [hyp, hyq]; simp
    rw [hsw]; omega
  have hadd_bits : ∀ y : ℕ, y.testBit p = true → y.testBit q = false →
      y + (2 ^ q - 2 ^ p) = swapAddrBits (⟨p, hp⟩ : Fin c) ⟨q, hq⟩ y := by
    intro y hyp hyq
    set z := swapAddrBits (⟨p, hp⟩ : Fin c) ⟨q, hq⟩ y
    have hzp : z.testBit p = false := by rw [testBit_swapAddrBits]; simp [hyq]
    have hzq : z.testBit q = true := by rw [testBit_swapAddrBits]; simp [hpq.ne', hyp]
    have ⟨hge, hsub⟩ := hadd_sub_bits z hzp hzq
    rw [swapAddrBits_involutive] at hsub
    omega
  unfold colSwapWord
  dsimp only
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    testBit_periodicMask_two_pow hp, testBit_periodicMask_two_pow_shl hp,
    testBit_periodicMask_two_pow hq, testBit_periodicMask_two_pow_shl hq]
  by_cases hbc : b < 2 ^ c
  · simp only [hbc, ↓reduceIte, decide_true]
    cases hbp : b.testBit p <;> cases hbq : b.testBit q
    · -- p = 0, q = 0: stay in mKeep
      have hsw : swapAddrBits (⟨p, hp⟩ : Fin c) ⟨q, hq⟩ b = b := by
        unfold swapAddrBits; dsimp only; rw [hbp, hbq]; simp
      have h1 : ∀ hle : 2 ^ q - 2 ^ p ≤ b,
          ¬ ((b - (2 ^ q - 2 ^ p)).testBit p = true ∧ (b - (2 ^ q - 2 ^ p)).testBit q = false) := by
        intro hle ⟨hp', hq'⟩
        have hadd := hadd_bits (b - (2 ^ q - 2 ^ p)) hp' hq'
        have hb_eq : b = swapAddrBits (⟨p, hp⟩ : Fin c) ⟨q, hq⟩ (b - (2 ^ q - 2 ^ p)) := by omega
        have hq_b : b.testBit q = true := by
          rw [hb_eq, testBit_swapAddrBits]; simp [hpq.ne', hp']
        rw [hbq] at hq_b; cases hq_b
      have h2 : ¬ ((2 ^ q - 2 ^ p + b).testBit p = false ∧
          (2 ^ q - 2 ^ p + b).testBit q = true) := by
        intro ⟨hp', hq'⟩
        have ⟨_, hsub⟩ := hadd_sub_bits (2 ^ q - 2 ^ p + b) hp' hq'
        have hb_eq : b = swapAddrBits (⟨p, hp⟩ : Fin c) ⟨q, hq⟩ (2 ^ q - 2 ^ p + b) := by omega
        have hp_b : b.testBit p = true := by
          rw [hb_eq, testBit_swapAddrBits]; simp [hq']
        rw [hbp] at hp_b; cases hp_b
      rw [hsw]
      by_cases hle : 2 ^ q - 2 ^ p ≤ b
      · have h1' := h1 hle
        cases ht1 : (b - (2 ^ q - 2 ^ p)).testBit p <;>
          cases ht2 : (b - (2 ^ q - 2 ^ p)).testBit q <;>
          cases ht3 : (2 ^ q - 2 ^ p + b).testBit p <;>
          cases ht4 : (2 ^ q - 2 ^ p + b).testBit q <;> simp_all
      · cases ht3 : (2 ^ q - 2 ^ p + b).testBit p <;>
          cases ht4 : (2 ^ q - 2 ^ p + b).testBit q <;> simp_all
    · -- p = 0, q = 1: comes from shiftLeft of b - (2^q - 2^p)
      have ⟨hle, hsub⟩ := hadd_sub_bits b hbp hbq
      have hsub_lt : b - (2 ^ q - 2 ^ p) < 2 ^ c := by omega
      have hsp : (b - (2 ^ q - 2 ^ p)).testBit p = true := by
        rw [hsub, testBit_swapAddrBits]; simp [hbq]
      have hsq : (b - (2 ^ q - 2 ^ p)).testBit q = false := by
        rw [hsub, testBit_swapAddrBits]; simp [hpq.ne', hbp]
      have h2 : ¬ ((2 ^ q - 2 ^ p + b).testBit p = false ∧
          (2 ^ q - 2 ^ p + b).testBit q = true) := by
        intro ⟨hp', hq'⟩
        have ⟨_, hsub'⟩ := hadd_sub_bits (2 ^ q - 2 ^ p + b) hp' hq'
        have hb_eq : b = swapAddrBits (⟨p, hp⟩ : Fin c) ⟨q, hq⟩ (2 ^ q - 2 ^ p + b) := by omega
        have hp_b : b.testBit p = true := by rw [hb_eq, testBit_swapAddrBits]; simp [hq']
        rw [hbp] at hp_b; cases hp_b
      rw [← hsub]
      cases ht3 : (2 ^ q - 2 ^ p + b).testBit p <;>
        cases ht4 : (2 ^ q - 2 ^ p + b).testBit q <;> simp_all
    · -- p = 1, q = 0: comes from shiftRight of (2^q - 2^p) + b
      have hadd := hadd_bits b hbp hbq
      have hadd_eq : 2 ^ q - 2 ^ p + b = swapAddrBits (⟨p, hp⟩ : Fin c) ⟨q, hq⟩ b := by omega
      have hadd_lt : 2 ^ q - 2 ^ p + b < 2 ^ c := hadd_eq ▸ swapAddrBits_lt _ _ hbc
      have hap : (2 ^ q - 2 ^ p + b).testBit p = false := by
        rw [hadd_eq, testBit_swapAddrBits]; simp [hbq]
      have haq : (2 ^ q - 2 ^ p + b).testBit q = true := by
        rw [hadd_eq, testBit_swapAddrBits]; simp [hpq.ne', hbp]
      have h1 : ∀ hle : 2 ^ q - 2 ^ p ≤ b,
          ¬ ((b - (2 ^ q - 2 ^ p)).testBit p = true ∧ (b - (2 ^ q - 2 ^ p)).testBit q = false) := by
        intro hle ⟨hp', hq'⟩
        have hadd' := hadd_bits (b - (2 ^ q - 2 ^ p)) hp' hq'
        have hb_eq : b = swapAddrBits (⟨p, hp⟩ : Fin c) ⟨q, hq⟩ (b - (2 ^ q - 2 ^ p)) := by omega
        have hq_b : b.testBit q = true := by rw [hb_eq, testBit_swapAddrBits]; simp [hpq.ne', hp']
        rw [hbq] at hq_b; cases hq_b
      rw [← hadd_eq]
      by_cases hle : 2 ^ q - 2 ^ p ≤ b
      · have h1' := h1 hle
        cases ht1 : (b - (2 ^ q - 2 ^ p)).testBit p <;>
          cases ht2 : (b - (2 ^ q - 2 ^ p)).testBit q <;> simp_all
      · simp_all
    · -- p = 1, q = 1: stay in mKeep
      have hsw : swapAddrBits (⟨p, hp⟩ : Fin c) ⟨q, hq⟩ b = b := by
        unfold swapAddrBits; dsimp only; rw [hbp, hbq]; simp
      have h1 : ∀ hle : 2 ^ q - 2 ^ p ≤ b,
          ¬ ((b - (2 ^ q - 2 ^ p)).testBit p = true ∧ (b - (2 ^ q - 2 ^ p)).testBit q = false) := by
        intro hle ⟨hp', hq'⟩
        have hadd' := hadd_bits (b - (2 ^ q - 2 ^ p)) hp' hq'
        have hb_eq : b = swapAddrBits (⟨p, hp⟩ : Fin c) ⟨q, hq⟩ (b - (2 ^ q - 2 ^ p)) := by omega
        have hp_b : b.testBit p = false := by rw [hb_eq, testBit_swapAddrBits]; simp [hq']
        rw [hbp] at hp_b; cases hp_b
      have h2 : ¬ ((2 ^ q - 2 ^ p + b).testBit p = false ∧
          (2 ^ q - 2 ^ p + b).testBit q = true) := by
        intro ⟨hp', hq'⟩
        have ⟨_, hsub'⟩ := hadd_sub_bits (2 ^ q - 2 ^ p + b) hp' hq'
        have hb_eq : b = swapAddrBits (⟨p, hp⟩ : Fin c) ⟨q, hq⟩ (2 ^ q - 2 ^ p + b) := by omega
        have hq_b : b.testBit q = false := by rw [hb_eq, testBit_swapAddrBits]; simp [hpq.ne', hp']
        rw [hbq] at hq_b; cases hq_b
      rw [hsw]
      by_cases hle : 2 ^ q - 2 ^ p ≤ b
      · have h1' := h1 hle
        cases ht1 : (b - (2 ^ q - 2 ^ p)).testBit p <;>
          cases ht2 : (b - (2 ^ q - 2 ^ p)).testBit q <;>
          cases ht3 : (2 ^ q - 2 ^ p + b).testBit p <;>
          cases ht4 : (2 ^ q - 2 ^ p + b).testBit q <;> simp_all
      · cases ht3 : (2 ^ q - 2 ^ p + b).testBit p <;>
          cases ht4 : (2 ^ q - 2 ^ p + b).testBit q <;> simp_all
  · -- b ≥ 2^c: all 3 terms are false
    have hge_add : ¬ (2 ^ q - 2 ^ p + b < 2 ^ c) := by omega
    have hnot_sub : ∀ hle : 2 ^ q - 2 ^ p ≤ b,
        ¬ (b - (2 ^ q - 2 ^ p) < 2 ^ c ∧
          (b - (2 ^ q - 2 ^ p)).testBit p = true ∧ (b - (2 ^ q - 2 ^ p)).testBit q = false) := by
      intro hle ⟨hlt', hp', hq'⟩
      have hadd := hadd_bits (b - (2 ^ q - 2 ^ p)) hp' hq'
      have hb_eq : b = swapAddrBits (⟨p, hp⟩ : Fin c) ⟨q, hq⟩ (b - (2 ^ q - 2 ^ p)) := by omega
      have hlt_b : b < 2 ^ c := hb_eq ▸ swapAddrBits_lt _ _ hlt'
      exact hbc hlt_b
    simp only [hbc, hge_add, ↓reduceIte, decide_false]
    by_cases hle : 2 ^ q - 2 ^ p ≤ b
    · have h := hnot_sub hle
      by_cases hlt' : b - (2 ^ q - 2 ^ p) < 2 ^ c
      · cases ht1 : (b - (2 ^ q - 2 ^ p)).testBit p <;>
          cases ht2 : (b - (2 ^ q - 2 ^ p)).testBit q <;> simp_all
      · simp [hle, hlt']
    · simp [hle]

/-- `colSwapWord c p q x < 2 ^ (2 ^ c)` when `p < q < c`. -/
theorem colSwapWord_lt {c p q : ℕ} (hpq : p < q) (hq : q < c) (x : ℕ) :
    colSwapWord c p q x < 2 ^ (2 ^ c) := by
  by_contra hge; push Not at hge
  have hpos : 0 < colSwapWord c p q x / 2 ^ (2 ^ c) := Nat.div_pos hge (Nat.two_pow_pos _)
  obtain ⟨m, hm⟩ : ∃ m, (colSwapWord c p q x / 2 ^ (2 ^ c)).testBit m = true := by
    by_contra hall; push Not at hall
    have : colSwapWord c p q x / 2 ^ (2 ^ c) = 0 :=
      Nat.eq_of_testBit_eq fun m ↦ by
        simp only [Nat.zero_testBit]; exact Bool.eq_false_iff.mpr (hall m)
    omega
  have htb : (colSwapWord c p q x).testBit (m + 2 ^ c) = true := by
    rwa [← Nat.testBit_div_two_pow]
  rw [testBit_colSwapWord hpq hq] at htb
  have : ¬ (m + 2 ^ c < 2 ^ c) := by omega
  simp [this] at htb

/-- Cross-swap word expression for row `r` swapping column bit `p < c` and row bit `q' < a`. -/
def crossSwapWord (c p : ℕ) (rq : Bool) (wSame wPartner : ℕ) : ℕ :=
  let J := 2 ^ c
  let hp := 2 ^ p
  let mP0 := periodicMask J hp
  let mP1 := mP0 <<< hp
  if rq = false then
    (wSame &&& mP1) ||| ((wPartner &&& mP1) >>> hp)
  else
    (wSame &&& mP0) ||| ((wPartner &&& mP0) <<< hp)

/-- Bitwise correctness of `crossSwapWord` (`p < c`, `wSame, wPartner < 2^(2^c)`):
swaps column bit `p` of `j = 2^c - 1 - b` with row bit `rq`. -/
theorem testBit_crossSwapWord {c p : ℕ} (hp : p < c) (rq : Bool) (wSame wPartner : ℕ)
    (b : ℕ) :
    (crossSwapWord c p rq wSame wPartner).testBit b =
      if b < 2 ^ c then
        if (!b.testBit p) = rq then wSame.testBit b
        else if rq = false then wPartner.testBit (b + 2 ^ p)
        else wPartner.testBit (b - 2 ^ p)
      else false := by
  have hsub_add : ∀ y : ℕ, y.testBit p = false → (y + 2 ^ p).testBit p = true := fun y hy ↦ by
    have h2p : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ, mul_comm]
    rw [testBit_eq_decide_mod_ge] at hy ⊢
    have hlt : y % 2 ^ (p + 1) < 2 ^ p := by
      simp only [decide_eq_false_iff_not, not_le] at hy; exact hy
    have hdm := Nat.div_add_mod y (2 ^ (p + 1))
    have heq : y + 2 ^ p = 2 ^ (p + 1) * (y / 2 ^ (p + 1)) + (y % 2 ^ (p + 1) + 2 ^ p) := by omega
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp
  have hsub_sub : ∀ y : ℕ, y.testBit p = true → 2 ^ p ≤ y ∧ (y - 2 ^ p).testBit p = false := by
    intro y hy
    have h2p : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ, mul_comm]
    rw [testBit_eq_decide_mod_ge] at hy ⊢
    have hge : 2 ^ p ≤ y % 2 ^ (p + 1) := of_decide_eq_true hy
    have hrem : y % 2 ^ (p + 1) < 2 ^ (p + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hdm := Nat.div_add_mod y (2 ^ (p + 1))
    have hge_y : 2 ^ p ≤ y := by omega
    refine ⟨hge_y, ?_⟩
    have heq : y - 2 ^ p = 2 ^ (p + 1) * (y / 2 ^ (p + 1)) + (y % 2 ^ (p + 1) - 2 ^ p) := by omega
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [decide_eq_false_iff_not, not_le]
    omega
  have hlt_add : ∀ y : ℕ, y < 2 ^ c → y.testBit p = false → y + 2 ^ p < 2 ^ c := fun y hy hbp ↦ by
    obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 hp
    have h2p : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ, mul_comm]
    rw [testBit_eq_decide_mod_ge] at hbp
    have hlt : y % 2 ^ (p + 1) < 2 ^ p := by
      simp only [decide_eq_false_iff_not, not_le] at hbp; exact hbp
    have hq_lt : y / 2 ^ (p + 1) < q := Nat.div_lt_of_lt_mul (hq ▸ hy)
    have hdm := Nat.div_add_mod y (2 ^ (p + 1))
    have hm : 2 ^ (p + 1) * (y / 2 ^ (p + 1) + 1) ≤ 2 ^ c := hq ▸ Nat.mul_le_mul_left _ hq_lt
    rw [mul_add, mul_one] at hm
    omega
  unfold crossSwapWord
  dsimp only
  cases rq
  · simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
      testBit_periodicMask_two_pow_shl hp]
    by_cases hbc : b < 2 ^ c
    · simp only [hbc, ↓reduceIte]
      cases hbp : b.testBit p
      · have hlt' : b + 2 ^ p < 2 ^ c := hlt_add b hbc hbp
        have hbp' : (b + 2 ^ p).testBit p = true := hsub_add b hbp
        rw [Nat.add_comm (2 ^ p) b]
        simp [hlt', hbp']
      · have hbp' : (2 ^ p + b).testBit p = false := by
          have ⟨_, hs⟩ := hsub_sub b hbp
          have h2p : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ, mul_comm]
          rw [testBit_eq_decide_mod_ge] at hbp ⊢
          have hge : 2 ^ p ≤ b % 2 ^ (p + 1) := of_decide_eq_true hbp
          have hrem : b % 2 ^ (p + 1) < 2 ^ (p + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
          have hdm := Nat.div_add_mod b (2 ^ (p + 1))
          have heq : 2 ^ p + b = 2 ^ (p + 1) * (b / 2 ^ (p + 1) + 1) +
              (b % 2 ^ (p + 1) - 2 ^ p) := by rw [mul_add, mul_one]; omega
          rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          simp only [decide_eq_false_iff_not, not_le]; omega
        simp [hbp']
    · have hge' : ¬ 2 ^ p + b < 2 ^ c := by
        have := Nat.zero_le (2 ^ p); omega
      simp [hbc, hge']
  · simp only [Bool.true_eq_false, ↓reduceIte, Nat.testBit_or, Nat.testBit_and,
      Nat.testBit_shiftLeft, testBit_periodicMask_two_pow hp]
    by_cases hbc : b < 2 ^ c
    · simp only [hbc, ↓reduceIte]
      cases hbp : b.testBit p
      · by_cases hle : 2 ^ p ≤ b
        · have hbp' : (b - 2 ^ p).testBit p = true := by
            have h2p : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ, mul_comm]
            rw [testBit_eq_decide_mod_ge] at hbp ⊢
            have hlt : b % 2 ^ (p + 1) < 2 ^ p := by
              simp only [decide_eq_false_iff_not, not_le] at hbp; exact hbp
            have hdm := Nat.div_add_mod b (2 ^ (p + 1))
            have hdiv_pos : 1 ≤ b / 2 ^ (p + 1) := by
              by_contra h0
              have h0' : b / 2 ^ (p + 1) = 0 := Nat.eq_zero_of_not_pos (fun hp0 ↦ h0 hp0)
              rw [h0', mul_zero, zero_add] at hdm; omega
            have heq : b - 2 ^ p = 2 ^ (p + 1) * (b / 2 ^ (p + 1) - 1) +
                (b % 2 ^ (p + 1) + 2 ^ p) := by
              have : 2 ^ (p + 1) * (b / 2 ^ (p + 1) - 1) + 2 ^ (p + 1) =
                  2 ^ (p + 1) * (b / 2 ^ (p + 1)) := by
                rw [← mul_add_one, Nat.sub_add_cancel hdiv_pos]
              omega
            rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            simp
          simp [hle, hbp']
        · simp [hle]
      · have ⟨hle, hs⟩ := hsub_sub b hbp
        have hlt' : b - 2 ^ p < 2 ^ c := lt_of_le_of_lt (Nat.sub_le _ _) hbc
        simp [hle, hlt', hs]
    · by_cases hle : 2 ^ p ≤ b
      · have hnot : ¬ (b - 2 ^ p < 2 ^ c ∧ (b - 2 ^ p).testBit p = false) := by
          intro ⟨hlt', hbp'⟩
          have := hlt_add (b - 2 ^ p) hlt' hbp'
          omega
        simp only [hbc, ↓reduceIte, hle, decide_true, Bool.true_and]
        by_cases hlt' : b - 2 ^ p < 2 ^ c
        · cases ht : (b - 2 ^ p).testBit p <;> simp_all
        · simp [hlt']
      · simp [hbc, hle]

/-- `crossSwapWord c p rq wSame wPartner < 2 ^ (2 ^ c)` when `p < c`. -/
theorem crossSwapWord_lt {c p : ℕ} (hp : p < c) (rq : Bool) (wSame wPartner : ℕ) :
    crossSwapWord c p rq wSame wPartner < 2 ^ (2 ^ c) := by
  by_contra hge; push Not at hge
  have hpos : 0 < crossSwapWord c p rq wSame wPartner / 2 ^ (2 ^ c) :=
    Nat.div_pos hge (Nat.two_pow_pos _)
  obtain ⟨m, hm⟩ : ∃ m, (crossSwapWord c p rq wSame wPartner / 2 ^ (2 ^ c)).testBit m = true := by
    by_contra hall; push Not at hall
    have : crossSwapWord c p rq wSame wPartner / 2 ^ (2 ^ c) = 0 :=
      Nat.eq_of_testBit_eq fun m ↦ by
        simp only [Nat.zero_testBit]; exact Bool.eq_false_iff.mpr (hall m)
    omega
  have htb : (crossSwapWord c p rq wSame wPartner).testBit (m + 2 ^ c) = true := by
    rwa [← Nat.testBit_div_two_pow]
  rw [testBit_crossSwapWord hp] at htb
  have : ¬ (m + 2 ^ c < 2 ^ c) := by omega
  simp [this] at htb

/-- Evaluation equation for `colSwapWord`. -/
theorem colSwapWord_eq (c p q x : ℕ) :
    colSwapWord c p q x =
      let J := 2 ^ c
      let hp := 2 ^ p
      let hq := 2 ^ q
      let mP0 := periodicMask J hp
      let mP1 := mP0 <<< hp
      let mQ0 := periodicMask J hq
      let mQ1 := mQ0 <<< hq
      let m10 := mP1 &&& mQ0
      let m01 := mP0 &&& mQ1
      let mKeep := (2 ^ J - 1) ^^^ (m10 ||| m01)
      (x &&& mKeep) ||| ((x &&& m10) <<< (hq - hp)) ||| ((x &&& m01) >>> (hq - hp)) := by rfl

/-- Evaluation equation for `crossSwapWord`. -/
theorem crossSwapWord_eq (c p : ℕ) (rq : Bool) (wSame wPartner : ℕ) :
    crossSwapWord c p rq wSame wPartner =
      let J := 2 ^ c
      let hp := 2 ^ p
      let mP0 := periodicMask J hp
      let mP1 := mP0 <<< hp
      if rq = false then (wSame &&& mP1) ||| ((wPartner &&& mP1) >>> hp)
      else (wSame &&& mP0) ||| ((wPartner &&& mP0) <<< hp) := by rfl

end Papers.arxiv_2505_08957

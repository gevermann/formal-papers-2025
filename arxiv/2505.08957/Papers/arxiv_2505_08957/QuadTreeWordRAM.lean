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

public import CslibFrontier.Computability.WordRAM.ListArray
public import Papers.arxiv_2505_08957.QuadTreeBitRotate
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Verified Word-RAM Transposition (Lemma 3.6) & QuadTree Runtime (Theorem 3.9)

Verified `Cslib.WordRAM.Code .standard` programs and `ExecWithin` instruction bounds for:
- **Lemma 3.6, Case 1** (`lemma_transpose_hx_case1_wordram`): `d = m * 2^k`, `t = 2^k`.
- **Lemma 3.6, Case 2** (`lemma_transpose_hx_case2_wordram`): `d = 2^a ≤ t = 2^c` via
  3-reversal cyclic bit-address rotation (`BitSwapWRAM.transposeCase2Code`).
- **Theorem 3.9** (`theorem_quadtree_runtime`): `O(n d log log n)` total `QuadTree` runtime.

## Main definitions

* `Papers.arxiv_2505_08957.BitSwapWRAM`: Word-RAM programs for row-row, column-column,
  and column-row bit swaps, composed into `BitSwapWRAM.transposeCase2Code`.
* `Papers.arxiv_2505_08957.quadTreeTotalCost`: end-to-end `QuadTree` runtime accounting.

## Main results

* `Papers.arxiv_2505_08957.lemma_transpose_hx_case1_wordram` (Lemma 3.6, Case 1).
* `Papers.arxiv_2505_08957.lemma_transpose_hx_case2_wordram` (Lemma 3.6, Case 2).
* `Papers.arxiv_2505_08957.theorem_quadtree_runtime` (Theorem 3.9).
-/

public section

namespace Papers.arxiv_2505_08957

open Cslib.WordRAM Finset

/-! ### Real `Cslib.WordRAM` Programs for All 3 Bit-Swap Passes (`BitSwapWRAM`) -/

namespace BitSwapWRAM

/-- Number of rows `I = 2^a`. -/
abbrev rI : Fin 22 := 0
/-- Number of columns `J = 2^c`. -/
abbrev rJ : Fin 22 := 1
/-- Source base address. -/
abbrev rSrc : Fin 22 := 2
/-- Destination scratch base address. -/
abbrev rDst : Fin 22 := 3
/-- Constant `1`. -/
abbrev rOne : Fin 22 := 4
/-- Constant `2`. -/
abbrev rTwo : Fin 22 := 5
/-- Constant `2^J - 1`. -/
abbrev rAllJ : Fin 22 := 6
/-- Row loop counter `i`. -/
abbrev rIdx : Fin 22 := 7
/-- Temporary `t1`. -/
abbrev rT1 : Fin 22 := 8
/-- Temporary `t2`. -/
abbrev rT2 : Fin 22 := 9
/-- Temporary `t3`. -/
abbrev rT3 : Fin 22 := 10
/-- Temporary `t4`. -/
abbrev rT4 : Fin 22 := 11
/-- Temporary `t5`. -/
abbrev rT5 : Fin 22 := 12
/-- Temporary `t6`. -/
abbrev rT6 : Fin 22 := 13
/-- Temporary `t7`. -/
abbrev rT7 : Fin 22 := 14
/-- Temporary `t8`. -/
abbrev rT8 : Fin 22 := 15
/-- Mask / bit-index register `m1`. -/
abbrev rM1 : Fin 22 := 16
/-- Mask / bit-index register `m2`. -/
abbrev rM2 : Fin 22 := 17
/-- Mask register `m3`. -/
abbrev rM3 : Fin 22 := 18
/-- Shift amount register. -/
abbrev rShift : Fin 22 := 19
/-- Bit-mask register. -/
abbrev rMask : Fin 22 := 20
/-- Pointer swap temporary. -/
abbrev rSwap : Fin 22 := 21

/-- Initialization prologue setting `rOne = 1, rTwo = 2, rAllJ = 2^J - 1`. -/
def initCode : Code .standard 22 := ram[
  rOne ← #1; rTwo ← #2;
  rT1 ← rOne <<< rJ; rAllJ ← rT1 - rOne ]

/-- Epilogue swapping `rSrc` and `rDst`. -/
def swapPtrs : Code .standard 22 := ram[
  rSwap ← rSrc; rSrc ← rDst; rDst ← rSwap ]

/-- Setup for Case A (row-row bit swap `p', q' < a`). -/
def rowSwapSetup (p' q' : ℕ) : Code .standard 22 := ram[
  rM1 ← #p'; rM2 ← #q';
  rT1 ← rOne <<< rM1; rT2 ← rOne <<< rM2;
  rMask ← rT1 ||| rT2;
  rIdx ← #0 ]

/-- Branchless loop body for Case A (row-row bit swap). -/
def rowSwapBody : Code .standard 22 := ram[
  rT1 ← rIdx >>> rM1; rT1 ← rT1 &&& rOne;
  rT2 ← rIdx >>> rM2; rT2 ← rT2 &&& rOne;
  rT1 ← rT1 ^^^ rT2; rT1 ← rT1 * rMask;
  rT1 ← rIdx ^^^ rT1;
  rT2 ← rSrc + rT1; rT2 ← *rT2;
  rT3 ← rDst + rIdx; *rT3 ← rT2;
  rIdx ← rIdx + rOne ]

/-- Full Word-RAM pass for Case A (swapping two row-index bits). -/
def rowSwapCode (p' q' : ℕ) : Code .standard 22 :=
  (rowSwapSetup p' q').seq ((Code.loop (Cond.lt rIdx rI) rowSwapBody).seq swapPtrs)

/-- Setup for Case B (column-column bit swap `p < q < c`). -/
def colSwapSetup (p q : ℕ) : Code .standard 22 := ram[
  rT1 ← #p; rM1 ← rOne <<< rT1;
  rT2 ← #q; rM2 ← rOne <<< rT2;
  rShift ← rM2 - rM1;
  rT3 ← rTwo * rM1; rT4 ← rOne <<< rM1; rT4 ← rT4 - rOne;
  rT5 ← rOne <<< rT3; rT5 ← rT5 - rOne; rT6 ← rAllJ / rT5;
  rT7 ← rT4 * rT6; rT8 ← rT7 <<< rM1;
  rT3 ← rTwo * rM2; rT4 ← rOne <<< rM2; rT4 ← rT4 - rOne;
  rT5 ← rOne <<< rT3; rT5 ← rT5 - rOne; rT6 ← rAllJ / rT5;
  rM3 ← rT4 * rT6; rMask ← rM3 <<< rM2;
  rM1 ← rT8 &&& rM3; rM2 ← rT7 &&& rMask;
  rT1 ← rM1 ||| rM2; rM3 ← rAllJ ^^^ rT1;
  rIdx ← #0 ]

/-- Branchless loop body for Case B (column-column bit swap). -/
def colSwapBody : Code .standard 22 := ram[
  rT1 ← rSrc + rIdx; rT1 ← *rT1;
  rT2 ← rT1 &&& rM3;
  rT3 ← rT1 &&& rM1; rT3 ← rT3 <<< rShift;
  rT4 ← rT1 &&& rM2; rT4 ← rT4 >>> rShift;
  rT2 ← rT2 ||| rT3; rT2 ← rT2 ||| rT4;
  rT5 ← rDst + rIdx; *rT5 ← rT2;
  rIdx ← rIdx + rOne ]

/-- Full Word-RAM pass for Case B (swapping two column-index bits). -/
def colSwapCode (p q : ℕ) : Code .standard 22 :=
  (colSwapSetup p q).seq ((Code.loop (Cond.lt rIdx rI) colSwapBody).seq swapPtrs)

/-- Setup for Case C (column bit `p < c` and row bit `q' < a`). -/
def crossSwapSetup (p q' : ℕ) : Code .standard 22 := ram[
  rT1 ← #p; rShift ← rOne <<< rT1;
  rT2 ← #q'; rMask ← rOne <<< rT2;
  rT3 ← rTwo * rShift; rT4 ← rOne <<< rShift; rT4 ← rT4 - rOne;
  rT5 ← rOne <<< rT3; rT5 ← rT5 - rOne; rT6 ← rAllJ / rT5;
  rM1 ← rT4 * rT6; rM2 ← rM1 <<< rShift;
  rIdx ← #0 ]

/-- Loop body for Case C (column bit `p` and row bit `q'`). -/
def crossSwapBody : Code .standard 22 := ram[
  rT1 ← rIdx &&& rMask;
  if rT1 < rOne then [
    rT2 ← rSrc + rIdx; rT2 ← *rT2; rT2 ← rT2 &&& rM2;
    rT3 ← rIdx ^^^ rMask; rT3 ← rSrc + rT3; rT3 ← *rT3;
    rT3 ← rT3 &&& rM2; rT3 ← rT3 >>> rShift;
    rT2 ← rT2 ||| rT3;
    rT4 ← rDst + rIdx; *rT4 ← rT2
  ] else [
    rT2 ← rSrc + rIdx; rT2 ← *rT2; rT2 ← rT2 &&& rM1;
    rT3 ← rIdx ^^^ rMask; rT3 ← rSrc + rT3; rT3 ← *rT3;
    rT3 ← rT3 &&& rM1; rT3 ← rT3 <<< rShift;
    rT2 ← rT2 ||| rT3;
    rT4 ← rDst + rIdx; *rT4 ← rT2
  ];
  rIdx ← rIdx + rOne ]

/-- Full Word-RAM pass for Case C (swapping column bit `p` and row bit `q'`). -/
def crossSwapCode (p q' : ℕ) : Code .standard 22 :=
  (crossSwapSetup p q').seq ((Code.loop (Cond.lt rIdx rI) crossSwapBody).seq swapPtrs)

/-- Dispatcher selecting the Word-RAM pass for any bit-swap `(p, q)` with `p < q < a + c`. -/
def singleSwapCode (c : ℕ) (p q : ℕ) : Code .standard 22 :=
  if q < c then colSwapCode p q
  else if p < c then crossSwapCode p (q - c)
  else rowSwapCode (p - c) (q - c)

/-- Sequential composition of a list of bit-swap passes. -/
def swapListCode {m : ℕ} (c : ℕ) : List (Fin m × Fin m) → Code .standard 22
  | [] => ram[ rSwap ← rSrc ]
  | (p, q) :: rest => (singleSwapCode c p.val q.val).seq (swapListCode c rest)

/-- Complete `Cslib.WordRAM.Code .standard` program for Case 2 (`d = 2^a ≤ t = 2^c`). -/
def transposeCase2Code (a c : ℕ) : Code .standard 22 :=
  initCode.seq (swapListCode c (rotateAddrSwaps a c))

/-- Uniform per-pass instruction budget (`17 * I + 34`). -/
def passBudget (I : ℕ) : ℕ := 17 * I + 34

/-- Helper: Case A branchless expression computes `swapAddrBits p' q' i`. -/
private theorem rowSwap_expr_eq {a : ℕ} (p' q' : Fin a) (i : ℕ) :
    i ^^^ ((((i >>> p'.val) &&& 1) ^^^ ((i >>> q'.val) &&& 1)) *
      ((1 <<< p'.val) ||| (1 <<< q'.val))) = swapAddrBits p' q' i := by
  have hbit : ∀ k : ℕ, (i >>> k) &&& 1 = if i.testBit k then 1 else 0 := fun k ↦ by
    apply Nat.eq_of_testBit_eq; intro b
    rw [Nat.testBit_and, Nat.testBit_shiftRight]
    cases b with
    | zero =>
      simp only [add_zero, Nat.testBit_zero]
      cases h : i.testBit k <;> simp
    | succ b =>
      have h1 : (1 : ℕ).testBit (b + 1) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1)
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
      cases h : i.testBit k <;> simp [h1]
  rw [hbit p'.val, hbit q'.val]
  rw [swapAddrBits_eq]
  cases hp : i.testBit p'.val <;> cases hq : i.testBit q'.val <;> simp

/-- Shared postcondition for a single bit-address swap pass (`rowSwapCode`, `colSwapCode`,
`crossSwapCode`): destination memory holds `W'`, frame outside `[dst, dst + 2^a)` is preserved,
`rSrc`/`rDst` are swapped, constants are preserved, `W'` fits in `2^c` bits, and `unpackWords`
equals `unpackWords` composed with `swapAddrBits p q`. -/
private def passPost (a c src dst : ℕ) (p q : Fin (a + c))
    (W W' : Fin (2 ^ a) → ℕ) (x y : Data 22) : Prop :=
  (∀ r : Fin (2 ^ a), y.mem (dst + r.val) = W' r) ∧
  (∀ addr, ¬ (dst ≤ addr ∧ addr < dst + 2 ^ a) → y.mem addr = x.mem addr) ∧
  y.regs rI = 2 ^ a ∧ y.regs rJ = 2 ^ c ∧
  y.regs rSrc = dst ∧ y.regs rDst = src ∧
  y.regs rOne = 1 ∧ y.regs rTwo = 2 ∧ y.regs rAllJ = 2 ^ (2 ^ c) - 1 ∧
  (∀ r, W' r < 2 ^ (2 ^ c)) ∧
  (∀ idx : Fin (2 ^ a * 2 ^ c), unpackWords a c W' idx =
    unpackWords a c W ⟨swapAddrBits p q idx.val,
      lt_of_lt_of_eq (swapAddrBits_lt p q (lt_of_lt_of_eq idx.isLt (pow_add 2 a c).symm))
        (pow_add 2 a c)⟩)

private theorem mem_update_pref {N dst i : ℕ} {hi : i < N} {mem₁ mem₂ : ℕ → ℕ} {W' : Fin N → ℕ}
    (hmem : mem₂ = Function.update mem₁ (dst + i) (W' ⟨i, hi⟩))
    (hpref : ∀ k < i, ∀ hk : k < N, mem₁ (dst + k) = W' ⟨k, hk⟩) :
    ∀ k < i + 1, ∀ hk : k < N, mem₂ (dst + k) = W' ⟨k, hk⟩ := by
  intro k hk hklt
  rw [hmem]
  by_cases heq : k = i
  · subst heq; exact Function.update_self _ _ _
  · rw [Function.update_of_ne (by omega)]; exact hpref k (by omega) hklt

private theorem mem_update_frame {dst i v : ℕ} {mem₀ mem₁ mem₂ : ℕ → ℕ}
    (hmem : mem₂ = Function.update mem₁ (dst + i) v)
    (hframe : ∀ addr, ¬ (dst ≤ addr ∧ addr < dst + i) → mem₁ addr = mem₀ addr) :
    ∀ addr, ¬ (dst ≤ addr ∧ addr < dst + (i + 1)) → mem₂ addr = mem₀ addr := by
  intro addr ha
  rw [hmem, Function.update_of_ne (by omega)]
  exact hframe addr (by omega)

private theorem swapPtrs_exec {w I J src dst : ℕ} {x₂ : Data 22}
    (hxI : x₂.regs rI = I) (hxJ : x₂.regs rJ = J)
    (hxSrc : x₂.regs rSrc = src) (hxDst : x₂.regs rDst = dst)
    (hxOne : x₂.regs rOne = 1) (hxTwo : x₂.regs rTwo = 2)
    (hxAllJ : x₂.regs rAllJ = 2 ^ J - 1) :
    ∃ y, ExecWithin w swapPtrs x₂ y 3 ∧ y.mem = x₂.mem ∧
      y.regs rI = I ∧ y.regs rJ = J ∧
      y.regs rSrc = dst ∧ y.regs rDst = src ∧
      y.regs rOne = 1 ∧ y.regs rTwo = 2 ∧ y.regs rAllJ = 2 ^ J - 1 := by
  apply WP.exists_execWithin
  unfold swapPtrs
  wram_exec *
  wram_simp *

private theorem forall_unpackWords_eq {a c : ℕ} {P : Fin (2 ^ a * 2 ^ c) → Prop}
    (h : ∀ (r : ℕ) (hr : r < 2 ^ a) (j : ℕ) (hj : j < 2 ^ c),
      P ⟨r * 2 ^ c + j, by
        have h1 : (r + 1) * 2 ^ c ≤ 2 ^ a * 2 ^ c := Nat.mul_le_mul_right _ hr
        rw [add_mul, one_mul] at h1; omega⟩) :
    ∀ idx : Fin (2 ^ a * 2 ^ c), P idx := by
  intro idx
  have hc_pos : 0 < 2 ^ c := Nat.two_pow_pos c
  have hj : idx.val % 2 ^ c < 2 ^ c := Nat.mod_lt _ hc_pos
  have hr : idx.val / 2 ^ c < 2 ^ a :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))
  have hfin : idx = ⟨idx.val / 2 ^ c * 2 ^ c + idx.val % 2 ^ c, by
      have h1 : (idx.val / 2 ^ c + 1) * 2 ^ c ≤ 2 ^ a * 2 ^ c := Nat.mul_le_mul_right _ hr
      rw [add_mul, one_mul] at h1; omega⟩ := by
    ext; have := Nat.div_add_mod idx.val (2 ^ c); linarith
  rw [hfin]; exact h _ hr _ hj

/-- Verification of Case A (`rowSwapCode`): executes in `≤ 17 * 2^a + 34` instructions and
applies `swapAddrBits p q` (where `c ≤ p < q < a + c`) to `unpackWords a c`. -/
private theorem rowSwapCode_exec {w a c src dst : ℕ} {p q : Fin (a + c)}
    (hpc : c ≤ p.val) (hpq : p.val < q.val) (W : Fin (2 ^ a) → ℕ)
    (hW_lt : ∀ r, W r < 2 ^ (2 ^ c)) (x : Data 22)
    (hrI : x.regs rI = 2 ^ a) (hrJ : x.regs rJ = 2 ^ c)
    (hrSrc : x.regs rSrc = src) (hrDst : x.regs rDst = dst)
    (hrOne : x.regs rOne = 1) (hrTwo : x.regs rTwo = 2)
    (hrAllJ : x.regs rAllJ = 2 ^ (2 ^ c) - 1)
    (hsrc_mem : ∀ r : Fin (2 ^ a), x.mem (src + r.val) = W r)
    (hdisj : src + 2 ^ a ≤ dst ∨ dst + 2 ^ a ≤ src)
    (hsrc_fit : Fits w (src + 2 ^ a)) (hdst_fit : Fits w (dst + 2 ^ a))
    (h2_fit : Fits w 2) (hI_fit : Fits w (2 ^ a)) :
    let p' : Fin a := ⟨p.val - c, by omega⟩
    let q' : Fin a := ⟨q.val - c, by omega⟩
    let W' : Fin (2 ^ a) → ℕ := fun r ↦ W ⟨swapAddrBits p' q' r.val, swapAddrBits_lt _ _ r.isLt⟩
    ∃ y, ExecWithin w (rowSwapCode p'.val q'.val) x y (passBudget (2 ^ a)) ∧
      passPost a c src dst p q W W' x y := by
  intro p' q' W'
  have h1 : Fits w 1 := h2_fit.of_le (by norm_num)
  have hp'_lt : 2 ^ p'.val < 2 ^ a := Nat.pow_lt_pow_right (by norm_num) p'.isLt
  have hq'_lt : 2 ^ q'.val < 2 ^ a := Nat.pow_lt_pow_right (by norm_num) q'.isLt
  have hp'_fit : Fits w p'.val := hI_fit.of_le (le_trans Nat.lt_two_pow_self.le hp'_lt.le)
  have hq'_fit : Fits w q'.val := hI_fit.of_le (le_trans Nat.lt_two_pow_self.le hq'_lt.le)
  have hsh1_fit : Fits w (1 <<< p'.val) := by
    rw [Nat.shiftLeft_eq, one_mul]; exact hI_fit.of_le hp'_lt.le
  have hsh2_fit : Fits w (1 <<< q'.val) := by
    rw [Nat.shiftLeft_eq, one_mul]; exact hI_fit.of_le hq'_lt.le
  have hmask_lt : (1 <<< p'.val) ||| (1 <<< q'.val) < 2 ^ a := by
    have hle : (1 <<< p'.val) ||| (1 <<< q'.val) ≤ (1 <<< p'.val) + (1 <<< q'.val) :=
      Nat.or_le_add
    have hpq' : p'.val < q'.val := by dsimp only [p', q']; omega
    have h1 : (1 <<< p'.val) + (1 <<< q'.val) < 2 ^ (q'.val + 1) := by
      simp only [Nat.shiftLeft_eq, one_mul, pow_succ]
      have : 2 ^ p'.val < 2 ^ q'.val := Nat.pow_lt_pow_right (by norm_num) hpq'
      omega
    have h2 : 2 ^ (q'.val + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) q'.isLt
    omega
  have hmask_fit : Fits w ((1 <<< p'.val) ||| (1 <<< q'.val)) := hI_fit.of_le hmask_lt.le
  have hsetup : ∃ x₁, ExecWithin w (rowSwapSetup p'.val q'.val) x x₁ 6 ∧
      x₁.mem = x.mem ∧
      x₁.regs rI = 2 ^ a ∧ x₁.regs rJ = 2 ^ c ∧
      x₁.regs rSrc = src ∧ x₁.regs rDst = dst ∧
      x₁.regs rOne = 1 ∧ x₁.regs rTwo = 2 ∧ x₁.regs rAllJ = 2 ^ (2 ^ c) - 1 ∧
      x₁.regs rM1 = p'.val ∧ x₁.regs rM2 = q'.val ∧
      x₁.regs rMask = (1 <<< p'.val) ||| (1 <<< q'.val) ∧ x₁.regs rIdx = 0 := by
    apply WP.exists_execWithin
    unfold rowSwapSetup
    wram_exec *
    wram_simp *
  obtain ⟨x₁, hsetup_exec, hx₁_mem, hx₁_I, hx₁_J, hx₁_src, hx₁_dst, hx₁_one, hx₁_two, hx₁_allJ,
    hx₁_m1, hx₁_m2, hx₁_mask, hx₁_idx⟩ := hsetup
  let P (k : ℕ) (y : Data 22) : Prop :=
    y.regs rI = 2 ^ a ∧ y.regs rJ = 2 ^ c ∧
    y.regs rSrc = src ∧ y.regs rDst = dst ∧
    y.regs rOne = 1 ∧ y.regs rTwo = 2 ∧ y.regs rAllJ = 2 ^ (2 ^ c) - 1 ∧
    y.regs rM1 = p'.val ∧ y.regs rM2 = q'.val ∧
    y.regs rMask = (1 <<< p'.val) ||| (1 <<< q'.val) ∧
    (∀ i < k, ∀ hi : i < 2 ^ a, y.mem (dst + i) = W' ⟨i, hi⟩) ∧
    (∀ addr, ¬ (dst ≤ addr ∧ addr < dst + k) → y.mem addr = x.mem addr)
  have hbody : ∀ y : Data 22, P (y.regs rIdx) y → y.regs rIdx < 2 ^ a →
      ∃ z, ExecWithin w rowSwapBody y z 12 ∧ P (y.regs rIdx + 1) z ∧
        z.regs rIdx = y.regs rIdx + 1 := by
    intro y hy hi
    obtain ⟨hyI, hyJ, hySrc, hyDst, hyOne, hyTwo, hyAllJ, hyM1, hyM2, hyMask, hyPref, hyFrame⟩ := hy
    set i := y.regs rIdx
    have hi_reg : y.regs rIdx = i := rfl
    have hj_eq : i ^^^ ((((i >>> p'.val) &&& 1) ^^^ ((i >>> q'.val) &&& 1)) *
        ((1 <<< p'.val) ||| (1 <<< q'.val))) = swapAddrBits p' q' i := rowSwap_expr_eq p' q' i
    have hj_lt : swapAddrBits p' q' i < 2 ^ a := swapAddrBits_lt p' q' hi
    have hread : y.mem (src + swapAddrBits p' q' i) = W' ⟨i, hi⟩ := by
      rw [hyFrame _ (by rcases hdisj with hd | hd <;> omega)]
      exact hsrc_mem ⟨swapAddrBits p' q' i, hj_lt⟩
    have hi_fit : Fits w i := hI_fit.of_le hi.le
    have hsh1_i : Fits w (i >>> p'.val) := hi_fit.of_le (Nat.shiftRight_le _ _)
    have hsh2_i : Fits w (i >>> q'.val) := hi_fit.of_le (Nat.shiftRight_le _ _)
    have hb1_le : (i >>> p'.val) &&& 1 ≤ 1 := Nat.and_le_right
    have hb2_le : (i >>> q'.val) &&& 1 ≤ 1 := Nat.and_le_right
    have hb1_fit : Fits w ((i >>> p'.val) &&& 1) := h1.of_le hb1_le
    have hb2_fit : Fits w ((i >>> q'.val) &&& 1) := h1.of_le hb2_le
    have hxor_le : ((i >>> p'.val) &&& 1) ^^^ ((i >>> q'.val) &&& 1) ≤ 1 := by
      have h01 : ((i >>> p'.val) &&& 1) = 0 ∨ ((i >>> p'.val) &&& 1) = 1 := by omega
      have h02 : ((i >>> q'.val) &&& 1) = 0 ∨ ((i >>> q'.val) &&& 1) = 1 := by omega
      rcases h01 with h0 | h0 <;> rcases h02 with h1' | h1' <;>
        rw [h0, h1'] <;> decide
    have hxor_fit : Fits w (((i >>> p'.val) &&& 1) ^^^ ((i >>> q'.val) &&& 1)) := h1.of_le hxor_le
    have hmul_fit : Fits w ((((i >>> p'.val) &&& 1) ^^^ ((i >>> q'.val) &&& 1)) *
        ((1 <<< p'.val) ||| (1 <<< q'.val))) :=
      hmask_fit.of_le (by
        have := Nat.mul_le_mul_right ((1 <<< p'.val) ||| (1 <<< q'.val)) hxor_le
        simpa using this)
    have hj_fit : Fits w (i ^^^ ((((i >>> p'.val) &&& 1) ^^^ ((i >>> q'.val) &&& 1)) *
        ((1 <<< p'.val) ||| (1 <<< q'.val)))) := hj_eq.symm ▸ hI_fit.of_le hj_lt.le
    have hsrcj_fit : Fits w (src + (i ^^^ ((((i >>> p'.val) &&& 1) ^^^ ((i >>> q'.val) &&& 1)) *
        ((1 <<< p'.val) ||| (1 <<< q'.val))))) :=
      hj_eq.symm ▸ hsrc_fit.of_le (by omega)
    have hdsti_fit : Fits w (dst + i) := hdst_fit.of_le (by omega)
    have hi1_fit : Fits w (i + 1) := hI_fit.of_le hi
    have hread' : y.mem (src + (i ^^^ ((((i >>> p'.val) &&& 1) ^^^ ((i >>> q'.val) &&& 1)) *
        ((1 <<< p'.val) ||| (1 <<< q'.val))))) = W' ⟨i, hi⟩ := hj_eq.symm ▸ hread
    have hstep : ∃ z, ExecWithin w rowSwapBody y z 12 ∧
        z.mem = Function.update y.mem (dst + i) (W' ⟨i, hi⟩) ∧
        z.regs rIdx = i + 1 ∧
        ∀ reg : Fin 22, reg ≠ rIdx → reg ≠ rT1 → reg ≠ rT2 → reg ≠ rT3 →
          z.regs reg = y.regs reg := by
      apply WP.exists_execWithin
      unfold rowSwapBody
      wram_exec * [hread']
      wram_simp *
      intro reg h0 h1' h2 h3
      wram_simp
    obtain ⟨z, hz_exec, hz_mem, hz_idx, hz_regs⟩ := hstep
    refine ⟨z, hz_exec, ⟨
      (hz_regs rI (by decide) (by decide) (by decide) (by decide)).trans hyI,
      (hz_regs rJ (by decide) (by decide) (by decide) (by decide)).trans hyJ,
      (hz_regs rSrc (by decide) (by decide) (by decide) (by decide)).trans hySrc,
      (hz_regs rDst (by decide) (by decide) (by decide) (by decide)).trans hyDst,
      (hz_regs rOne (by decide) (by decide) (by decide) (by decide)).trans hyOne,
      (hz_regs rTwo (by decide) (by decide) (by decide) (by decide)).trans hyTwo,
      (hz_regs rAllJ (by decide) (by decide) (by decide) (by decide)).trans hyAllJ,
      (hz_regs rM1 (by decide) (by decide) (by decide) (by decide)).trans hyM1,
      (hz_regs rM2 (by decide) (by decide) (by decide) (by decide)).trans hyM2,
      (hz_regs rMask (by decide) (by decide) (by decide) (by decide)).trans hyMask,
      mem_update_pref hz_mem hyPref, mem_update_frame hz_mem hyFrame⟩, hz_idx⟩
  have hx₁_P : P (x₁.regs rIdx) x₁ := by
    rw [hx₁_idx]
    exact ⟨hx₁_I, hx₁_J, hx₁_src, hx₁_dst, hx₁_one, hx₁_two, hx₁_allJ, hx₁_m1, hx₁_m2, hx₁_mask,
      fun i hi _ ↦ absurd hi (Nat.not_lt_zero i), fun a _ ↦ hx₁_mem ▸ rfl⟩
  obtain ⟨x₂, hloop_exec, hx₂_P, _⟩ := ExecWithin.loop_count P (fun y hy ↦ hy.1) hbody
    (by omega) hx₁_P
  obtain ⟨hx₂_I, hx₂_J, hx₂_src, hx₂_dst, hx₂_one, hx₂_two, hx₂_allJ, _, _, _, hx₂_pref,
    hx₂_frame⟩ := hx₂_P
  obtain ⟨y, hswp_exec, hy_mem, hyI, hyJ, hySrc, hyDst, hyOne, hyTwo, hyAllJ⟩ :=
    swapPtrs_exec (w := w) hx₂_I hx₂_J hx₂_src hx₂_dst hx₂_one hx₂_two hx₂_allJ
  have hcomb : ExecWithin w (rowSwapCode p'.val q'.val) x y (passBudget (2 ^ a)) := by
    have hseq := hsetup_exec.seq (hloop_exec.seq hswp_exec)
    have hle : 6 + (((2 ^ a - x₁.regs rIdx) * (12 + 2) + 2) + 3) ≤ passBudget (2 ^ a) := by
      rw [hx₁_idx, Nat.sub_zero, passBudget]; omega
    exact hseq.mono hle
  refine ⟨y, hcomb, fun r ↦ ?_, fun addr ha ↦ ?_, hyI, hyJ, hySrc, hyDst, hyOne, hyTwo, hyAllJ,
    fun r ↦ hW_lt _, forall_unpackWords_eq fun r hr j hj ↦ ?_⟩
  · rw [hy_mem]; exact hx₂_pref r.val r.isLt r.isLt
  · rw [hy_mem]; exact hx₂_frame addr ha
  · -- Verify unpackWords semantic action
    have hsw_val : swapAddrBits p q (r * 2 ^ c + j) = swapAddrBits p' q' r * 2 ^ c + j := by
      apply Nat.eq_of_testBit_eq; intro b
      rw [testBit_swapAddrBits, testBit_mul_two_pow_add hj]
      simp only [testBit_mul_two_pow_add hj]
      by_cases hbc : b < c
      · have hne1 : b ≠ p.val := by omega
        have hne2 : b ≠ q.val := by omega
        simp [hbc, hne1, hne2]
      · simp only [hbc, ↓reduceIte, testBit_swapAddrBits]
        by_cases hb1 : b = p.val
        · subst hb1
          have h1 : p.val - c = p'.val := rfl
          have h2 : ¬ q.val < c := by omega
          have h3 : q.val - c = q'.val := rfl
          simp [h1, h2, h3]
        · by_cases hb2 : b = q.val
          · subst hb2
            have h1 : q'.val ≠ p'.val := by dsimp only [p', q']; omega
            have h2 : q.val - c = q'.val := rfl
            have h3 : ¬ p.val < c := by omega
            have h4 : p.val - c = p'.val := rfl
            simp [hb1, h1, h2, h3, h4]
          · have h1 : b - c ≠ p'.val := by dsimp only [p']; omega
            have h2 : b - c ≠ q'.val := by dsimp only [q']; omega
            simp [hb1, hb2, h1, h2]
    have hfin2 : ∀ hlt, (⟨swapAddrBits p q (r * 2 ^ c + j), hlt⟩ : Fin (2 ^ a * 2 ^ c)) =
        ⟨swapAddrBits p' q' r * 2 ^ c + j, by
          have hlt' := swapAddrBits_lt p' q' hr
          have h1 : (swapAddrBits p' q' r + 1) * 2 ^ c ≤ 2 ^ a * 2 ^ c :=
            Nat.mul_le_mul_right _ hlt'
          rw [add_mul, one_mul] at h1; omega⟩ := fun _ ↦ by ext; exact hsw_val
    rw [hfin2, unpackWords_apply W' hr hj, unpackWords_apply W (swapAddrBits_lt p' q' hr) hj]

/-- Verification of Case B (`colSwapCode`): executes in `≤ 17 * 2^a + 34` instructions and
applies `swapAddrBits p q` (`p < q < c`) to `unpackWords a c`. -/
private theorem colSwapCode_exec {w a c src dst : ℕ} {p q : Fin (a + c)}
    (hpq : p.val < q.val) (hqc : q.val < c) (W : Fin (2 ^ a) → ℕ)
    (hW_lt : ∀ r, W r < 2 ^ (2 ^ c)) (x : Data 22)
    (hrI : x.regs rI = 2 ^ a) (hrJ : x.regs rJ = 2 ^ c)
    (hrSrc : x.regs rSrc = src) (hrDst : x.regs rDst = dst)
    (hrOne : x.regs rOne = 1) (hrTwo : x.regs rTwo = 2)
    (hrAllJ : x.regs rAllJ = 2 ^ (2 ^ c) - 1)
    (hsrc_mem : ∀ r : Fin (2 ^ a), x.mem (src + r.val) = W r)
    (hdisj : src + 2 ^ a ≤ dst ∨ dst + 2 ^ a ≤ src)
    (hsrc_fit : Fits w (src + 2 ^ a)) (hdst_fit : Fits w (dst + 2 ^ a))
    (hJ_fit : Fits w (2 ^ (2 ^ c))) (h2_fit : Fits w 2) (hI_fit : Fits w (2 ^ a)) :
    let W' : Fin (2 ^ a) → ℕ := fun r ↦ colSwapWord c p.val q.val (W r)
    ∃ y, ExecWithin w (colSwapCode p.val q.val) x y (passBudget (2 ^ a)) ∧
      passPost a c src dst p q W W' x y := by
  intro W'
  set J := 2 ^ c
  set hp := 2 ^ p.val
  set hq := 2 ^ q.val
  have hpc : p.val < c := lt_trans hpq hqc
  have hhp_pos : 1 ≤ hp := Nat.one_le_two_pow
  have hhq_pos : 1 ≤ hq := Nat.one_le_two_pow
  have h2p_eq : 2 * hp = 2 ^ (p.val + 1) := by dsimp only [hp]; rw [pow_succ, mul_comm]
  have h2q_eq : 2 * hq = 2 ^ (q.val + 1) := by dsimp only [hq]; rw [pow_succ, mul_comm]
  have h2p_dvd : 2 * hp ∣ J := h2p_eq ▸ Nat.pow_dvd_pow 2 hpc
  have h2q_dvd : 2 * hq ∣ J := h2q_eq ▸ Nat.pow_dvd_pow 2 hqc
  have h2p_le : 2 * hp ≤ J := h2p_eq ▸ Nat.pow_le_pow_right (by norm_num) hpc
  have h2q_le : 2 * hq ≤ J := h2q_eq ▸ Nat.pow_le_pow_right (by norm_num) hqc
  have h1 : Fits w 1 := h2_fit.of_le (by norm_num)
  have hJ_le_pow : J ≤ 2 ^ J := Nat.lt_two_pow_self.le
  have hp_fit : Fits w p.val := hJ_fit.of_le (le_trans Nat.lt_two_pow_self.le
    (le_trans (Nat.pow_le_pow_right (by norm_num) hpc.le) hJ_le_pow))
  have hq_fit : Fits w q.val := hJ_fit.of_le (le_trans Nat.lt_two_pow_self.le
    (le_trans (Nat.pow_le_pow_right (by norm_num) hqc.le) hJ_le_pow))
  have hhp_fit : Fits w (1 <<< p.val) := by
    rw [Nat.shiftLeft_eq, one_mul]; exact hJ_fit.of_le (le_trans (by omega : 2 ^ p.val ≤
      J) hJ_le_pow)
  have hhq_fit : Fits w (1 <<< q.val) := by
    rw [Nat.shiftLeft_eq, one_mul]; exact hJ_fit.of_le (le_trans (by omega : 2 ^ q.val ≤
      J) hJ_le_pow)
  have hd_fit : Fits w (hq - hp) := hJ_fit.of_le (le_trans (by omega : hq - hp ≤ J) hJ_le_pow)
  have h2hp_fit : Fits w (2 * hp) := hJ_fit.of_le (le_trans h2p_le hJ_le_pow)
  have h2hq_fit : Fits w (2 * hq) := hJ_fit.of_le (le_trans h2q_le hJ_le_pow)
  have h1p_fit : Fits w (1 <<< hp) := by
    rw [Nat.shiftLeft_eq,
      one_mul]; exact hJ_fit.of_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h1_2p_fit : Fits w (1 <<< (2 * hp)) := by
    rw [Nat.shiftLeft_eq, one_mul]; exact hJ_fit.of_le (Nat.pow_le_pow_right (by norm_num) h2p_le)
  have h1q_fit : Fits w (1 <<< hq) := by
    rw [Nat.shiftLeft_eq,
      one_mul]; exact hJ_fit.of_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h1_2q_fit : Fits w (1 <<< (2 * hq)) := by
    rw [Nat.shiftLeft_eq, one_mul]; exact hJ_fit.of_le (Nat.pow_le_pow_right (by norm_num) h2q_le)
  have hmP0_eq : ((1 <<< hp) - 1) * ((2 ^ J - 1) / ((1 <<< (2 * hp)) - 1)) = periodicMask J hp := by
    rw [periodicMask_eq]; simp only [Nat.shiftLeft_eq, one_mul]
  have hmQ0_eq : ((1 <<< hq) - 1) * ((2 ^ J - 1) / ((1 <<< (2 * hq)) - 1)) = periodicMask J hq := by
    rw [periodicMask_eq]; simp only [Nat.shiftLeft_eq, one_mul]
  set mP0 := periodicMask J hp
  set mP1 := mP0 <<< hp
  set mQ0 := periodicMask J hq
  set mQ1 := mQ0 <<< hq
  set m10 := mP1 &&& mQ0
  set m01 := mP0 &&& mQ1
  set mKeep := (2 ^ J - 1) ^^^ (m10 ||| m01)
  have hmP0_lt : mP0 < 2 ^ J := periodicMask_lt hhp_pos h2p_dvd
  have hmP1_lt : mP1 < 2 ^ J := periodicMask_shiftLeft_lt hhp_pos h2p_dvd
  have hmQ0_lt : mQ0 < 2 ^ J := periodicMask_lt hhq_pos h2q_dvd
  have hmQ1_lt : mQ1 < 2 ^ J := periodicMask_shiftLeft_lt hhq_pos h2q_dvd
  have hm10_lt : m10 < 2 ^ J := lt_of_le_of_lt Nat.and_le_left hmP1_lt
  have hm01_lt : m01 < 2 ^ J := lt_of_le_of_lt Nat.and_le_left hmP0_lt
  have hor_lt : m10 ||| m01 < 2 ^ J := Nat.or_lt_two_pow hm10_lt hm01_lt
  have hmKeep_lt : mKeep < 2 ^ J :=
    Nat.xor_lt_two_pow (by have : 1 ≤ 2 ^ J := Nat.one_le_two_pow; omega) hor_lt
  have h1p1_fit : Fits w ((1 <<< hp) - 1) := h1p_fit.of_le (Nat.sub_le _ _)
  have h1_2p1_fit : Fits w ((1 <<< (2 * hp)) - 1) := h1_2p_fit.of_le (Nat.sub_le _ _)
  have hdivp_fit : Fits w ((2 ^ J - 1) / ((1 <<< (2 * hp)) - 1)) :=
    (hJ_fit.of_le (Nat.sub_le _ _)).of_le (Nat.div_le_self _ _)
  have hmP0_fit' : Fits w (((1 <<< hp) - 1) * ((2 ^ J - 1) / ((1 <<< (2 * hp)) - 1))) :=
    hmP0_eq.symm ▸ hJ_fit.of_le hmP0_lt.le
  have hmP1_fit' : Fits w ((((1 <<< hp) - 1) * ((2 ^ J - 1) / ((1 <<< (2 * hp)) - 1))) <<< hp) :=
    hmP0_eq.symm ▸ hJ_fit.of_le hmP1_lt.le
  have h1q1_fit : Fits w ((1 <<< hq) - 1) := h1q_fit.of_le (Nat.sub_le _ _)
  have h1_2q1_fit : Fits w ((1 <<< (2 * hq)) - 1) := h1_2q_fit.of_le (Nat.sub_le _ _)
  have hdivq_fit : Fits w ((2 ^ J - 1) / ((1 <<< (2 * hq)) - 1)) :=
    (hJ_fit.of_le (Nat.sub_le _ _)).of_le (Nat.div_le_self _ _)
  have hmQ0_fit' : Fits w (((1 <<< hq) - 1) * ((2 ^ J - 1) / ((1 <<< (2 * hq)) - 1))) :=
    hmQ0_eq.symm ▸ hJ_fit.of_le hmQ0_lt.le
  have hmQ1_fit' : Fits w ((((1 <<< hq) - 1) * ((2 ^ J - 1) / ((1 <<< (2 * hq)) - 1))) <<< hq) :=
    hmQ0_eq.symm ▸ hJ_fit.of_le hmQ1_lt.le
  have hsh_p_eq : 1 <<< p.val = hp := by rw [Nat.shiftLeft_eq, one_mul]
  have hsh_q_eq : 1 <<< q.val = hq := by rw [Nat.shiftLeft_eq, one_mul]
  have hm10_fit : Fits w (mP1 &&& mQ0) := hJ_fit.of_le hm10_lt.le
  have hm01_fit : Fits w (mP0 &&& mQ1) := hJ_fit.of_le hm01_lt.le
  have hor_fit : Fits w (m10 ||| m01) := hJ_fit.of_le hor_lt.le
  have hmKeep_fit : Fits w mKeep := hJ_fit.of_le hmKeep_lt.le
  have hsetup : ∃ x₁, ExecWithin w (colSwapSetup p.val q.val) x x₁ 26 ∧
      x₁.mem = x.mem ∧
      x₁.regs rI = 2 ^ a ∧ x₁.regs rJ = J ∧
      x₁.regs rSrc = src ∧ x₁.regs rDst = dst ∧
      x₁.regs rOne = 1 ∧ x₁.regs rTwo = 2 ∧ x₁.regs rAllJ = 2 ^ J - 1 ∧
      x₁.regs rShift = hq - hp ∧ x₁.regs rM1 = m10 ∧ x₁.regs rM2 = m01 ∧
      x₁.regs rM3 = mKeep ∧ x₁.regs rIdx = 0 := by
    apply WP.exists_execWithin
    unfold colSwapSetup
    wram_exec * [hsh_p_eq, hsh_q_eq, hmP0_eq, hmQ0_eq]
    wram_simp * [hsh_p_eq, hsh_q_eq, hmP0_eq, hmQ0_eq, mP1, mQ1, m10, m01, mKeep]
  obtain ⟨x₁, hsetup_exec, hx₁_mem, hx₁_I, hx₁_J, hx₁_src, hx₁_dst, hx₁_one, hx₁_two, hx₁_allJ,
    hx₁_sh, hx₁_m1, hx₁_m2, hx₁_m3, hx₁_idx⟩ := hsetup
  let P (k : ℕ) (y : Data 22) : Prop :=
    y.regs rI = 2 ^ a ∧ y.regs rJ = J ∧
    y.regs rSrc = src ∧ y.regs rDst = dst ∧
    y.regs rOne = 1 ∧ y.regs rTwo = 2 ∧ y.regs rAllJ = 2 ^ J - 1 ∧
    y.regs rShift = hq - hp ∧ y.regs rM1 = m10 ∧ y.regs rM2 = m01 ∧
    y.regs rM3 = mKeep ∧
    (∀ i < k, ∀ hi : i < 2 ^ a, y.mem (dst + i) = W' ⟨i, hi⟩) ∧
    (∀ addr, ¬ (dst ≤ addr ∧ addr < dst + k) → y.mem addr = x.mem addr)
  have hbody : ∀ y : Data 22, P (y.regs rIdx) y → y.regs rIdx < 2 ^ a →
      ∃ z, ExecWithin w colSwapBody y z 12 ∧ P (y.regs rIdx + 1) z ∧
        z.regs rIdx = y.regs rIdx + 1 := by
    intro y hy hi
    obtain ⟨hyI, hyJ, hySrc, hyDst, hyOne, hyTwo, hyAllJ, hySh, hyM1, hyM2, hyM3, hyPref,
      hyFrame⟩ := hy
    set i := y.regs rIdx
    have hi_reg : y.regs rIdx = i := rfl
    set v := W ⟨i, hi⟩
    have hv_lt : v < 2 ^ J := hW_lt ⟨i, hi⟩
    have hread : y.mem (src + i) = v := by
      rw [hyFrame _ (by rcases hdisj with hd | hd <;> omega)]; exact hsrc_mem ⟨i, hi⟩
    have hsrci_fit : Fits w (src + i) := hsrc_fit.of_le (by omega)
    have hdsti_fit : Fits w (dst + i) := hdst_fit.of_le (by omega)
    have hi1_fit : Fits w (i + 1) := hI_fit.of_le hi
    have ht2_lt : v &&& mKeep < 2 ^ J := lt_of_le_of_lt Nat.and_le_left hv_lt
    have ht3_lt : v &&& m10 < 2 ^ J := lt_of_le_of_lt Nat.and_le_left hv_lt
    have ht4_lt : v &&& m01 < 2 ^ J := lt_of_le_of_lt Nat.and_le_left hv_lt
    have hres_eq : ((v &&& mKeep) ||| ((v &&& m10) <<< (hq - hp))) |||
        ((v &&& m01) >>> (hq - hp)) = W' ⟨i, hi⟩ := (colSwapWord_eq c p.val q.val v).symm
    have hres_lt : W' ⟨i, hi⟩ < 2 ^ J := colSwapWord_lt hpq hqc v
    have hshl_lt : (v &&& m10) <<< (hq - hp) < 2 ^ J := by
      have hle : (v &&& m10) <<< (hq - hp) ≤ W' ⟨i, hi⟩ := by
        rw [← hres_eq]
        exact le_trans Nat.right_le_or Nat.left_le_or
      exact lt_of_le_of_lt hle hres_lt
    have hshr_lt : (v &&& m01) >>> (hq - hp) < 2 ^ J :=
      lt_of_le_of_lt (Nat.shiftRight_le _ _) ht4_lt
    have hor1_lt : (v &&& mKeep) ||| ((v &&& m10) <<< (hq - hp)) < 2 ^ J :=
      Nat.or_lt_two_pow ht2_lt hshl_lt
    have ht2_fit : Fits w (v &&& mKeep) := hJ_fit.of_le ht2_lt.le
    have ht3_fit : Fits w (v &&& m10) := hJ_fit.of_le ht3_lt.le
    have ht4_fit : Fits w (v &&& m01) := hJ_fit.of_le ht4_lt.le
    have hshl_fit : Fits w ((v &&& m10) <<< (hq - hp)) := hJ_fit.of_le hshl_lt.le
    have hshr_fit : Fits w ((v &&& m01) >>> (hq - hp)) := hJ_fit.of_le hshr_lt.le
    have hor1_fit : Fits w ((v &&& mKeep) ||| ((v &&& m10) <<< (hq - hp))) :=
      hJ_fit.of_le hor1_lt.le
    have hor2_fit : Fits w (((v &&& mKeep) ||| ((v &&& m10) <<< (hq - hp))) |||
        ((v &&& m01) >>> (hq - hp))) := hres_eq.symm ▸ hJ_fit.of_le hres_lt.le
    have hstep : ∃ z, ExecWithin w colSwapBody y z 12 ∧
        z.mem = Function.update y.mem (dst + i) (W' ⟨i, hi⟩) ∧
        z.regs rIdx = i + 1 ∧
        ∀ reg : Fin 22, reg ≠ rIdx → reg ≠ rT1 → reg ≠ rT2 → reg ≠ rT3 → reg ≠ rT4 → reg ≠ rT5 →
          z.regs reg = y.regs reg := by
      apply WP.exists_execWithin
      unfold colSwapBody
      wram_exec * [hread]
      wram_simp * [hres_eq]
      intro reg h0 h1' h2 h3 h4 h5
      wram_simp
    obtain ⟨z, hz_exec, hz_mem, hz_idx, hz_regs⟩ := hstep
    refine ⟨z, hz_exec, ⟨
      (hz_regs rI (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hyI,
      (hz_regs rJ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hyJ,
      (hz_regs rSrc (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hySrc,
      (hz_regs rDst (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hyDst,
      (hz_regs rOne (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hyOne,
      (hz_regs rTwo (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hyTwo,
      (hz_regs rAllJ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hyAllJ,
      (hz_regs rShift (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hySh,
      (hz_regs rM1 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hyM1,
      (hz_regs rM2 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hyM2,
      (hz_regs rM3 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hyM3,
      mem_update_pref hz_mem hyPref, mem_update_frame hz_mem hyFrame⟩, hz_idx⟩
  have hx₁_P : P (x₁.regs rIdx) x₁ := by
    rw [hx₁_idx]
    exact ⟨hx₁_I, hx₁_J, hx₁_src, hx₁_dst, hx₁_one, hx₁_two, hx₁_allJ, hx₁_sh, hx₁_m1, hx₁_m2,
      hx₁_m3, fun i hi _ ↦ absurd hi (Nat.not_lt_zero i), fun a _ ↦ hx₁_mem ▸ rfl⟩
  obtain ⟨x₂, hloop_exec, hx₂_P, _⟩ := ExecWithin.loop_count P (fun y hy ↦ hy.1) hbody
    (by omega) hx₁_P
  obtain ⟨hx₂_I, hx₂_J, hx₂_src, hx₂_dst, hx₂_one, hx₂_two, hx₂_allJ, _, _, _, _, hx₂_pref,
    hx₂_frame⟩ := hx₂_P
  obtain ⟨y, hswp_exec, hy_mem, hyI, hyJ, hySrc, hyDst, hyOne, hyTwo, hyAllJ⟩ :=
    swapPtrs_exec (w := w) hx₂_I hx₂_J hx₂_src hx₂_dst hx₂_one hx₂_two hx₂_allJ
  have hcomb : ExecWithin w (colSwapCode p.val q.val) x y (passBudget (2 ^ a)) := by
    have hseq := hsetup_exec.seq (hloop_exec.seq hswp_exec)
    have hle : 26 + (((2 ^ a - x₁.regs rIdx) * (12 + 2) + 2) + 3) ≤ passBudget (2 ^ a) := by
      rw [hx₁_idx, Nat.sub_zero, passBudget]; omega
    exact hseq.mono hle
  refine ⟨y, hcomb, fun r ↦ ?_, fun addr ha ↦ ?_, hyI, hyJ, hySrc, hyDst, hyOne, hyTwo, hyAllJ,
    fun r ↦ colSwapWord_lt hpq hqc (W r), forall_unpackWords_eq fun r hr j hj ↦ ?_⟩
  · rw [hy_mem]; exact hx₂_pref r.val r.isLt r.isLt
  · rw [hy_mem]; exact hx₂_frame addr ha
  · -- Verify unpackWords semantic action
    set pc : Fin c := ⟨p.val, hpc⟩
    set qc : Fin c := ⟨q.val, hqc⟩
    have hj'_lt : swapAddrBits pc qc j < 2 ^ c := swapAddrBits_lt pc qc hj
    have hsw_val : swapAddrBits p q (r * 2 ^ c + j) = r * 2 ^ c + swapAddrBits pc qc j := by
      apply Nat.eq_of_testBit_eq; intro b
      rw [testBit_swapAddrBits, testBit_mul_two_pow_add hj'_lt]
      simp only [testBit_mul_two_pow_add hj]
      by_cases hbc : b < c
      · simp only [hbc, ↓reduceIte, testBit_swapAddrBits]
        by_cases hb1 : b = p.val
        · subst hb1; simp [hqc, pc, qc]
        · by_cases hb2 : b = q.val
          · subst hb2; simp [hb1, hpc, pc, qc]
          · simp [hb1, hb2, pc, qc]
      · have hne1 : b ≠ p.val := by omega
        have hne2 : b ≠ q.val := by omega
        simp [hbc, hne1, hne2]
    have hrev_sw : swapAddrBits pc qc (2 ^ c - 1 - j) = 2 ^ c - 1 - swapAddrBits pc qc j := by
      apply Nat.eq_of_testBit_eq; intro b
      by_cases hbc : b < c
      · rw [testBit_swapAddrBits, testBit_two_pow_sub_one_sub hbc hj'_lt, testBit_swapAddrBits]
        by_cases hb1 : b = p.val
        · subst hb1; simp [testBit_two_pow_sub_one_sub hqc hj, pc, qc]
        · by_cases hb2 : b = q.val
          · subst hb2; simp [hb1, testBit_two_pow_sub_one_sub hpc hj, pc, qc]
          · simp [hb1, hb2, testBit_two_pow_sub_one_sub hbc hj, pc, qc]
      · have hlt1 : swapAddrBits pc qc (2 ^ c - 1 - j) < 2 ^ c :=
          swapAddrBits_lt pc qc (by omega)
        have hlt2 : 2 ^ c - 1 - swapAddrBits pc qc j < 2 ^ c := by omega
        have hpow : 2 ^ c ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt1 hpow),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt2 hpow)]
    have hfin2 : ∀ hlt, (⟨swapAddrBits p q (r * 2 ^ c + j), hlt⟩ : Fin (2 ^ a * 2 ^ c)) =
        ⟨r * 2 ^ c + swapAddrBits pc qc j, by
          have h1 : (r + 1) * 2 ^ c ≤ 2 ^ a * 2 ^ c := Nat.mul_le_mul_right _ hr
          rw [add_mul, one_mul] at h1; omega⟩ := fun _ ↦ by ext; exact hsw_val
    rw [hfin2, unpackWords_apply W' hr hj, unpackWords_apply W hr hj'_lt]
    dsimp only [W']
    rw [testBit_colSwapWord hpq hqc _]
    have hlt_b : 2 ^ c - 1 - j < 2 ^ c := by omega
    simp only [hlt_b, ↓reduceIte]
    exact congrArg (W ⟨r, hr⟩).testBit hrev_sw

/-- Verification of Case C (`crossSwapCode`): executes in `≤ 17 * 2^a + 34` instructions and
applies `swapAddrBits p q` (`p < c ≤ q < a + c`) to `unpackWords a c`. -/
private theorem crossSwapCode_exec {w a c src dst : ℕ} {p q : Fin (a + c)}
    (hpc : p.val < c) (hqc : c ≤ q.val) (W : Fin (2 ^ a) → ℕ)
    (hW_lt : ∀ r, W r < 2 ^ (2 ^ c)) (x : Data 22)
    (hrI : x.regs rI = 2 ^ a) (hrJ : x.regs rJ = 2 ^ c)
    (hrSrc : x.regs rSrc = src) (hrDst : x.regs rDst = dst)
    (hrOne : x.regs rOne = 1) (hrTwo : x.regs rTwo = 2)
    (hrAllJ : x.regs rAllJ = 2 ^ (2 ^ c) - 1)
    (hsrc_mem : ∀ r : Fin (2 ^ a), x.mem (src + r.val) = W r)
    (hdisj : src + 2 ^ a ≤ dst ∨ dst + 2 ^ a ≤ src)
    (hsrc_fit : Fits w (src + 2 ^ a)) (hdst_fit : Fits w (dst + 2 ^ a))
    (hJ_fit : Fits w (2 ^ (2 ^ c))) (h2_fit : Fits w 2) (hI_fit : Fits w (2 ^ a)) :
    let q' : Fin a := ⟨q.val - c, by omega⟩
    let W' : Fin (2 ^ a) → ℕ := fun r ↦
      crossSwapWord c p.val (r.val.testBit q'.val) (W r)
        (W ⟨r.val ^^^ (1 <<< q'.val), by
          have hbit : 1 <<< q'.val < 2 ^ a := by
            rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by norm_num) q'.isLt
          exact Nat.xor_lt_two_pow r.isLt hbit⟩)
    ∃ y, ExecWithin w (crossSwapCode p.val q'.val) x y (passBudget (2 ^ a)) ∧
      passPost a c src dst p q W W' x y := by
  intro q' W'
  set J := 2 ^ c
  set hp := 2 ^ p.val
  set bitQ := 2 ^ q'.val
  have hhp_pos : 1 ≤ hp := Nat.one_le_two_pow
  have h2p_eq : 2 * hp = 2 ^ (p.val + 1) := by dsimp only [hp]; rw [pow_succ, mul_comm]
  have h2p_dvd : 2 * hp ∣ J := h2p_eq ▸ Nat.pow_dvd_pow 2 hpc
  have h2p_le : 2 * hp ≤ J := h2p_eq ▸ Nat.pow_le_pow_right (by norm_num) hpc
  have h1 : Fits w 1 := h2_fit.of_le (by norm_num)
  have hJ_le_pow : J ≤ 2 ^ J := Nat.lt_two_pow_self.le
  have hp_fit : Fits w p.val := hJ_fit.of_le (le_trans Nat.lt_two_pow_self.le
    (le_trans (Nat.pow_le_pow_right (by norm_num) hpc.le) hJ_le_pow))
  have hbitQ_lt : bitQ < 2 ^ a := Nat.pow_lt_pow_right (by norm_num) q'.isLt
  have hq'_fit : Fits w q'.val := hI_fit.of_le (le_trans Nat.lt_two_pow_self.le hbitQ_lt.le)
  have hsh_p_eq : 1 <<< p.val = hp := by rw [Nat.shiftLeft_eq, one_mul]
  have hsh_q_eq : 1 <<< q'.val = bitQ := by rw [Nat.shiftLeft_eq, one_mul]
  have hhp_fit : Fits w (1 <<< p.val) :=
    hsh_p_eq.symm ▸ hJ_fit.of_le (le_trans (by omega : hp ≤ J) hJ_le_pow)
  have hbitQ_fit : Fits w (1 <<< q'.val) := hsh_q_eq.symm ▸ hI_fit.of_le hbitQ_lt.le
  have h2hp_fit : Fits w (2 * hp) := hJ_fit.of_le (le_trans h2p_le hJ_le_pow)
  have h1p_fit : Fits w (1 <<< hp) := by
    rw [Nat.shiftLeft_eq,
      one_mul]; exact hJ_fit.of_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h1_2p_fit : Fits w (1 <<< (2 * hp)) := by
    rw [Nat.shiftLeft_eq, one_mul]; exact hJ_fit.of_le (Nat.pow_le_pow_right (by norm_num) h2p_le)
  have h1p1_fit : Fits w ((1 <<< hp) - 1) := h1p_fit.of_le (Nat.sub_le _ _)
  have h1_2p1_fit : Fits w ((1 <<< (2 * hp)) - 1) := h1_2p_fit.of_le (Nat.sub_le _ _)
  have hdivp_fit : Fits w ((2 ^ J - 1) / ((1 <<< (2 * hp)) - 1)) :=
    (hJ_fit.of_le (Nat.sub_le _ _)).of_le (Nat.div_le_self _ _)
  have hmP0_eq : ((1 <<< hp) - 1) * ((2 ^ J - 1) / ((1 <<< (2 * hp)) - 1)) = periodicMask J hp := by
    rw [periodicMask_eq]; simp only [Nat.shiftLeft_eq, one_mul]
  set mP0 := periodicMask J hp
  set mP1 := mP0 <<< hp
  have hmP0_lt : mP0 < 2 ^ J := periodicMask_lt hhp_pos h2p_dvd
  have hmP1_lt : mP1 < 2 ^ J := periodicMask_shiftLeft_lt hhp_pos h2p_dvd
  have hmP0_fit' : Fits w (((1 <<< hp) - 1) * ((2 ^ J - 1) / ((1 <<< (2 * hp)) - 1))) :=
    hmP0_eq.symm ▸ hJ_fit.of_le hmP0_lt.le
  have hmP1_fit' : Fits w ((((1 <<< hp) - 1) * ((2 ^ J - 1) / ((1 <<< (2 * hp)) - 1))) <<< hp) :=
    hmP0_eq.symm ▸ hJ_fit.of_le hmP1_lt.le
  have hsetup : ∃ x₁, ExecWithin w (crossSwapSetup p.val q'.val) x x₁ 13 ∧
      x₁.mem = x.mem ∧
      x₁.regs rI = 2 ^ a ∧ x₁.regs rJ = J ∧
      x₁.regs rSrc = src ∧ x₁.regs rDst = dst ∧
      x₁.regs rOne = 1 ∧ x₁.regs rTwo = 2 ∧ x₁.regs rAllJ = 2 ^ J - 1 ∧
      x₁.regs rShift = hp ∧ x₁.regs rMask = bitQ ∧
      x₁.regs rM1 = mP0 ∧ x₁.regs rM2 = mP1 ∧ x₁.regs rIdx = 0 := by
    apply WP.exists_execWithin
    unfold crossSwapSetup
    wram_exec * [hsh_p_eq, hsh_q_eq, hmP0_eq]
    wram_simp * [hsh_p_eq, hsh_q_eq, hmP0_eq, mP1]
  obtain ⟨x₁, hsetup_exec, hx₁_mem, hx₁_I, hx₁_J, hx₁_src, hx₁_dst, hx₁_one, hx₁_two, hx₁_allJ,
    hx₁_sh, hx₁_mask, hx₁_m1, hx₁_m2, hx₁_idx⟩ := hsetup
  let P (k : ℕ) (y : Data 22) : Prop :=
    y.regs rI = 2 ^ a ∧ y.regs rJ = J ∧
    y.regs rSrc = src ∧ y.regs rDst = dst ∧
    y.regs rOne = 1 ∧ y.regs rTwo = 2 ∧ y.regs rAllJ = 2 ^ J - 1 ∧
    y.regs rShift = hp ∧ y.regs rMask = bitQ ∧
    y.regs rM1 = mP0 ∧ y.regs rM2 = mP1 ∧
    (∀ i < k, ∀ hi : i < 2 ^ a, y.mem (dst + i) = W' ⟨i, hi⟩) ∧
    (∀ addr, ¬ (dst ≤ addr ∧ addr < dst + k) → y.mem addr = x.mem addr)
  have hbody : ∀ y : Data 22, P (y.regs rIdx) y → y.regs rIdx < 2 ^ a →
      ∃ z, ExecWithin w crossSwapBody y z 15 ∧ P (y.regs rIdx + 1) z ∧
        z.regs rIdx = y.regs rIdx + 1 := by
    intro y hy hi
    obtain ⟨hyI, hyJ, hySrc, hyDst, hyOne, hyTwo, hyAllJ, hySh, hyMask, hyM1, hyM2, hyPref,
      hyFrame⟩ := hy
    set i := y.regs rIdx
    have hi_reg : y.regs rIdx = i := rfl
    have hi_xor_lt : i ^^^ bitQ < 2 ^ a := Nat.xor_lt_two_pow hi hbitQ_lt
    have hread1 : y.mem (src + i) = W ⟨i, hi⟩ := by
      rw [hyFrame _ (by rcases hdisj with hd | hd <;> omega)]; exact hsrc_mem ⟨i, hi⟩
    have hread2 : y.mem (src + (i ^^^ bitQ)) = W ⟨i ^^^ bitQ, hi_xor_lt⟩ := by
      rw [hyFrame _ (by rcases hdisj with hd | hd <;> omega)]; exact hsrc_mem ⟨i ^^^ bitQ,
        hi_xor_lt⟩
    have hand_bitQ : i &&& bitQ = if i.testBit q'.val then bitQ else 0 := by
      apply Nat.eq_of_testBit_eq; intro b
      rw [Nat.testBit_and]
      have htb_q : bitQ.testBit b = decide (b = q'.val) := by
        dsimp only [bitQ]; rw [Nat.testBit_two_pow]; exact decide_eq_decide.mpr eq_comm
      rw [htb_q]
      by_cases hbq : b = q'.val
      · subst hbq; cases h : i.testBit q'.val <;> simp [htb_q]
      · cases h : i.testBit q'.val <;> simp [hbq, htb_q]
    have hand_fit : Fits w (i &&& bitQ) := (hI_fit.of_le hi.le).of_le Nat.and_le_left
    have hxor_fit : Fits w (i ^^^ bitQ) := hI_fit.of_le hi_xor_lt.le
    have hsrci_fit : Fits w (src + i) := hsrc_fit.of_le (by omega)
    have hsrcx_fit : Fits w (src + (i ^^^ bitQ)) := hsrc_fit.of_le (by omega)
    have hdsti_fit : Fits w (dst + i) := hdst_fit.of_le (by omega)
    have hi1_fit : Fits w (i + 1) := hI_fit.of_le hi
    have hw1_fit : Fits w (W ⟨i, hi⟩) := hJ_fit.of_le (hW_lt _).le
    have hw2_fit : Fits w (W ⟨i ^^^ bitQ, hi_xor_lt⟩) := hJ_fit.of_le (hW_lt _).le
    have hfin_xor : (⟨i ^^^ (1 <<< q'.val), by
        have hbit : 1 <<< q'.val < 2 ^ a := hsh_q_eq.symm ▸ hbitQ_lt
        exact Nat.xor_lt_two_pow hi hbit⟩ : Fin (2 ^ a)) = ⟨i ^^^ bitQ, hi_xor_lt⟩ := by
      ext; exact congrArg (i ^^^ ·) hsh_q_eq
    have hstep : ∃ z, ExecWithin w crossSwapBody y z 15 ∧
        z.mem = Function.update y.mem (dst + i) (W' ⟨i, hi⟩) ∧
        z.regs rIdx = i + 1 ∧
        ∀ reg : Fin 22, reg ≠ rIdx → reg ≠ rT1 → reg ≠ rT2 → reg ≠ rT3 → reg ≠ rT4 →
          z.regs reg = y.regs reg := by
      apply WP.exists_execWithin
      unfold crossSwapBody
      cases hbit : i.testBit q'.val
      · have hlt : i &&& bitQ < 1 := by rw [hand_bitQ, hbit]; simp
        have hres_eq : (W ⟨i, hi⟩ &&& mP1) ||| ((W ⟨i ^^^ bitQ, hi_xor_lt⟩ &&& mP1) >>> hp) =
            W' ⟨i, hi⟩ := by
          dsimp only [W']; rw [crossSwapWord_eq, hbit, hfin_xor]; simp [mP1, mP0, hp, J]
        have ha1 : Fits w (W ⟨i, hi⟩ &&& mP1) := hw1_fit.of_le Nat.and_le_left
        have ha2 : Fits w (W ⟨i ^^^ bitQ, hi_xor_lt⟩ &&& mP1) := hw2_fit.of_le Nat.and_le_left
        have hsh : Fits w ((W ⟨i ^^^ bitQ, hi_xor_lt⟩ &&& mP1) >>> hp) :=
          ha2.of_le (Nat.shiftRight_le _ _)
        have hor : Fits w ((W ⟨i, hi⟩ &&& mP1) |||
            ((W ⟨i ^^^ bitQ, hi_xor_lt⟩ &&& mP1) >>> hp)) :=
          hres_eq.symm ▸ hJ_fit.of_le (crossSwapWord_lt hpc _ _ _).le
        wram_exec * [hread1, hread2]
        wram_simp * [hres_eq]
        intro reg h0 h1' h2 h3 h4
        wram_simp
      · have hge : ¬ (i &&& bitQ < 1) := by
          rw [hand_bitQ, hbit]; simp only [↓reduceIte, not_lt]; exact Nat.one_le_two_pow
        have hres_eq : (W ⟨i, hi⟩ &&& mP0) ||| ((W ⟨i ^^^ bitQ, hi_xor_lt⟩ &&& mP0) <<< hp) =
            W' ⟨i, hi⟩ := by
          dsimp only [W']; rw [crossSwapWord_eq, hbit, hfin_xor]; simp [mP0, hp, J]
        have ha1 : Fits w (W ⟨i, hi⟩ &&& mP0) := hw1_fit.of_le Nat.and_le_left
        have ha2 : Fits w (W ⟨i ^^^ bitQ, hi_xor_lt⟩ &&& mP0) := hw2_fit.of_le Nat.and_le_left
        have hsh_le : (W ⟨i ^^^ bitQ, hi_xor_lt⟩ &&& mP0) <<< hp ≤ mP1 := by
          simp only [mP1, Nat.shiftLeft_eq]
          exact Nat.mul_le_mul_right _ Nat.and_le_right
        have hsh : Fits w ((W ⟨i ^^^ bitQ, hi_xor_lt⟩ &&& mP0) <<< hp) :=
          hJ_fit.of_le (le_trans hsh_le hmP1_lt.le)
        have hor : Fits w ((W ⟨i, hi⟩ &&& mP0) |||
            ((W ⟨i ^^^ bitQ, hi_xor_lt⟩ &&& mP0) <<< hp)) :=
          hres_eq.symm ▸ hJ_fit.of_le (crossSwapWord_lt hpc _ _ _).le
        wram_exec * [hread1, hread2]
        wram_simp * [hres_eq]
        intro reg h0 h1' h2 h3 h4
        wram_simp
    obtain ⟨z, hz_exec, hz_mem, hz_idx, hz_regs⟩ := hstep
    refine ⟨z, hz_exec, ⟨
      (hz_regs rI (by decide) (by decide) (by decide) (by decide) (by decide)).trans hyI,
      (hz_regs rJ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hyJ,
      (hz_regs rSrc (by decide) (by decide) (by decide) (by decide) (by decide)).trans hySrc,
      (hz_regs rDst (by decide) (by decide) (by decide) (by decide) (by decide)).trans hyDst,
      (hz_regs rOne (by decide) (by decide) (by decide) (by decide) (by decide)).trans hyOne,
      (hz_regs rTwo (by decide) (by decide) (by decide) (by decide) (by decide)).trans hyTwo,
      (hz_regs rAllJ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hyAllJ,
      (hz_regs rShift (by decide) (by decide) (by decide) (by decide) (by decide)).trans hySh,
      (hz_regs rMask (by decide) (by decide) (by decide) (by decide) (by decide)).trans hyMask,
      (hz_regs rM1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hyM1,
      (hz_regs rM2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hyM2,
      mem_update_pref hz_mem hyPref, mem_update_frame hz_mem hyFrame⟩, hz_idx⟩
  have hx₁_P : P (x₁.regs rIdx) x₁ := by
    rw [hx₁_idx]
    exact ⟨hx₁_I, hx₁_J, hx₁_src, hx₁_dst, hx₁_one, hx₁_two, hx₁_allJ, hx₁_sh, hx₁_mask, hx₁_m1,
      hx₁_m2, fun i hi _ ↦ absurd hi (Nat.not_lt_zero i), fun a _ ↦ hx₁_mem ▸ rfl⟩
  obtain ⟨x₂, hloop_exec, hx₂_P, _⟩ := ExecWithin.loop_count P (fun y hy ↦ hy.1) hbody
    (by omega) hx₁_P
  obtain ⟨hx₂_I, hx₂_J, hx₂_src, hx₂_dst, hx₂_one, hx₂_two, hx₂_allJ, _, _, _, _, hx₂_pref,
    hx₂_frame⟩ := hx₂_P
  obtain ⟨y, hswp_exec, hy_mem, hyI, hyJ, hySrc, hyDst, hyOne, hyTwo, hyAllJ⟩ :=
    swapPtrs_exec (w := w) hx₂_I hx₂_J hx₂_src hx₂_dst hx₂_one hx₂_two hx₂_allJ
  have hcomb : ExecWithin w (crossSwapCode p.val q'.val) x y (passBudget (2 ^ a)) := by
    have hseq := hsetup_exec.seq (hloop_exec.seq hswp_exec)
    have hle : 13 + (((2 ^ a - x₁.regs rIdx) * (15 + 2) + 2) + 3) ≤ passBudget (2 ^ a) := by
      rw [hx₁_idx, Nat.sub_zero, passBudget]; omega
    exact hseq.mono hle
  refine ⟨y, hcomb, fun r ↦ ?_, fun addr ha ↦ ?_, hyI, hyJ, hySrc, hyDst, hyOne, hyTwo, hyAllJ,
    fun r ↦ crossSwapWord_lt hpc _ _ _, forall_unpackWords_eq fun r hr j hj ↦ ?_⟩
  · rw [hy_mem]; exact hx₂_pref r.val r.isLt r.isLt
  · rw [hy_mem]; exact hx₂_frame addr ha
  · -- Verify unpackWords semantic action
    have hb_lt : 2 ^ c - 1 - j < 2 ^ c := by omega
    have hnot_b : (!(2 ^ c - 1 - j).testBit p.val) = j.testBit p.val := by
      rw [testBit_two_pow_sub_one_sub hpc hj]; simp
    have hidx_bp : (r * 2 ^ c + j).testBit p.val = j.testBit p.val := by
      rw [testBit_mul_two_pow_add hj]; simp [hpc]
    have hidx_bq : (r * 2 ^ c + j).testBit q.val = r.testBit q'.val := by
      rw [testBit_mul_two_pow_add hj]
      have hnc : ¬ q.val < c := by omega
      simp [hnc, q']
    rw [unpackWords_apply W' hr hj]
    dsimp only [W']
    rw [testBit_crossSwapWord hpc]
    simp only [hb_lt, ↓reduceIte, hnot_b]
    by_cases heq : j.testBit p.val = r.testBit q'.val
    · have hsw_id : swapAddrBits p q (r * 2 ^ c + j) = r * 2 ^ c + j := by
        rw [swapAddrBits_eq, hidx_bp, hidx_bq, heq]; simp
      have hfin2 : ∀ hlt, (⟨swapAddrBits p q (r * 2 ^ c + j), hlt⟩ : Fin (2 ^ a * 2 ^ c)) =
          ⟨r * 2 ^ c + j, by
            have h1 : (r + 1) * 2 ^ c ≤ 2 ^ a * 2 ^ c := Nat.mul_le_mul_right _ hr
            rw [add_mul, one_mul] at h1; omega⟩ := fun _ ↦ by ext; exact hsw_id
      rw [hfin2, unpackWords_apply W hr hj]
      simp [heq]
    · simp only [heq, ↓reduceIte]
      have hr'_lt : r ^^^ (1 <<< q'.val) < 2 ^ a :=
        Nat.xor_lt_two_pow hr (hsh_q_eq.symm ▸ hbitQ_lt)
      have hj'_lt : j ^^^ (1 <<< p.val) < 2 ^ c :=
        Nat.xor_lt_two_pow hj (by
          rw [Nat.shiftLeft_eq, one_mul]
          exact Nat.pow_lt_pow_right (by norm_num) hpc)
      have hsw_val : swapAddrBits p q (r * 2 ^ c + j) =
          (r ^^^ (1 <<< q'.val)) * 2 ^ c + (j ^^^ (1 <<< p.val)) := by
        apply Nat.eq_of_testBit_eq; intro b
        rw [testBit_swapAddrBits, testBit_mul_two_pow_add hj'_lt]
        simp only [testBit_mul_two_pow_add hj]
        by_cases hbc : b < c
        · simp only [hbc, ↓reduceIte, Nat.testBit_xor, Nat.testBit_shiftLeft]
          by_cases hbp : b = p.val
          · subst hbp
            have h1 : (1 : ℕ).testBit (p.val - p.val) = true := by simp
            have hnc : ¬ q.val < c := by omega
            simp only [↓reduceIte, hnc, le_refl, decide_true, Bool.true_and, h1, Bool.bne_true]
            cases hrq : r.testBit q'.val <;> cases hjp : j.testBit p.val <;> simp_all [q']
          · have hneq : b ≠ q.val := by omega
            have hf : (decide (p.val ≤ b) && (1 : ℕ).testBit (b - p.val)) = false := by
              by_cases hle : p.val ≤ b
              · have hgt : 1 < 2 ^ (b - p.val) := by
                  calc 1 < 2 ^ 1 := by norm_num
                    _ ≤ 2 ^ (b - p.val) := Nat.pow_le_pow_right (by norm_num) (by omega)
                simp [hle, Nat.testBit_lt_two_pow hgt]
              · simp [hle]
            simp [hbp, hneq, hf]
        · simp only [hbc, ↓reduceIte, Nat.testBit_xor, Nat.testBit_shiftLeft]
          have hnep : b ≠ p.val := by omega
          by_cases hbq : b = q.val
          · subst hbq
            have h1 : (1 : ℕ).testBit (q'.val - q'.val) = true := by simp
            have hqc' : q.val - c = q'.val := rfl
            simp only [hnep, ↓reduceIte, hpc, hqc', le_refl, decide_true, Bool.true_and, h1,
              Bool.bne_true]
            cases hrq : r.testBit q'.val <;> cases hjp : j.testBit p.val <;> simp_all
          · have hneq' : b - c ≠ q'.val := by dsimp only [q']; omega
            have hf : (decide (q'.val ≤ b - c) && (1 : ℕ).testBit (b - c - q'.val)) = false := by
              by_cases hle : q'.val ≤ b - c
              · have hgt : 1 < 2 ^ (b - c - q'.val) := by
                  calc 1 < 2 ^ 1 := by norm_num
                    _ ≤ 2 ^ (b - c - q'.val) := Nat.pow_le_pow_right (by norm_num) (by omega)
                simp [hle, Nat.testBit_lt_two_pow hgt]
              · simp [hle]
            simp [hnep, hbq, hf]
      have hfin2 : ∀ hlt, (⟨swapAddrBits p q (r * 2 ^ c + j), hlt⟩ : Fin (2 ^ a * 2 ^ c)) =
          ⟨(r ^^^ (1 <<< q'.val)) * 2 ^ c + (j ^^^ (1 <<< p.val)), by
            have h1 : ((r ^^^ (1 <<< q'.val)) + 1) * 2 ^ c ≤ 2 ^ a * 2 ^ c :=
              Nat.mul_le_mul_right _ hr'_lt
            rw [add_mul, one_mul] at h1; omega⟩ := fun _ ↦ by ext; exact hsw_val
      rw [hfin2, unpackWords_apply W hr'_lt hj'_lt]
      cases hrq : r.testBit q'.val
      · -- rq = false, j.testBit p = true, so (2^c - 1 - j).testBit p = false
        have hjp : j.testBit p.val = true := by cases h : j.testBit p.val <;> simp_all
        have hbp0 : (2 ^ c - 1 - j).testBit p.val = false := by
          rw [testBit_two_pow_sub_one_sub hpc hj, hjp]; rfl
        have hadd_eq : 2 ^ c - 1 - j + 2 ^ p.val = 2 ^ c - 1 - (j ^^^ (1 <<< p.val)) := by
          have hj_xor : (j ^^^ (1 <<< p.val)) + 2 ^ p.val = j := xor_one_shl_add_eq hjp
          omega
        simp only [↓reduceIte, hadd_eq]
      · -- rq = true, j.testBit p = false, so (2^c - 1 - j).testBit p = true
        have hjp : j.testBit p.val = false := by cases h : j.testBit p.val <;> simp_all
        have hsub_eq : 2 ^ c - 1 - j - 2 ^ p.val = 2 ^ c - 1 - (j ^^^ (1 <<< p.val)) := by
          have hj_xor : j ^^^ (1 <<< p.val) = j + 2 ^ p.val := xor_one_shl_eq_add hjp
          omega
        simp only [Bool.true_eq_false, ↓reduceIte, hsub_eq]

/-- Uniform execution theorem for `swapListCode c swaps` over any list of bit swaps with `p < q`. -/
private theorem swapListCode_exec {w a c base : ℕ} (swaps : List (Fin (a + c) × Fin (a + c)))
    (hlt : ∀ pq ∈ swaps, pq.1.val < pq.2.val)
    (W : Fin (2 ^ a) → ℕ) (hW_lt : ∀ r, W r < 2 ^ (2 ^ c))
    (x : Data 22) (hrI : x.regs rI = 2 ^ a) (hrJ : x.regs rJ = 2 ^ c)
    (hptrs : (x.regs rSrc = base ∧ x.regs rDst = base + 2 ^ a) ∨
      (x.regs rSrc = base + 2 ^ a ∧ x.regs rDst = base))
    (hrOne : x.regs rOne = 1) (hrTwo : x.regs rTwo = 2)
    (hrAllJ : x.regs rAllJ = 2 ^ (2 ^ c) - 1)
    (hmem : ∀ r : Fin (2 ^ a), x.mem (x.regs rSrc + r.val) = W r)
    (hfit_mem : Fits w (base + 2 * 2 ^ a)) (hJ_fit : Fits w (2 ^ (2 ^ c)))
    (h2_fit : Fits w 2) (hI_fit : Fits w (2 ^ a)) :
    ∃ (y : Data 22) (W' : Fin (2 ^ a) → ℕ),
      ExecWithin w (swapListCode c swaps) x y (swaps.length * passBudget (2 ^ a) + 1) ∧
      (y.regs rSrc = base ∨ y.regs rSrc = base + 2 ^ a) ∧
      (∀ r : Fin (2 ^ a), y.mem (y.regs rSrc + r.val) = W' r) ∧
      (∀ r, W' r < 2 ^ (2 ^ c)) ∧
      (∀ addr, ¬ (base ≤ addr ∧ addr < base + 2 * 2 ^ a) → y.mem addr = x.mem addr) ∧
      (∀ idx : Fin (2 ^ a * 2 ^ c), unpackWords a c W' idx =
        unpackWords a c W ⟨applySwaps swaps.reverse idx.val, by
          exact lt_of_lt_of_eq (applySwaps_lt _ (lt_of_lt_of_eq idx.isLt (pow_add 2 a c).symm))
            (pow_add 2 a c)⟩) := by
  induction swaps generalizing W x with
  | nil =>
    have hnop : ∃ y, ExecWithin w (swapListCode c ([] : List (Fin (a + c) × Fin (a + c)))) x y 1 ∧
        y.mem = x.mem ∧ y.regs rSrc = x.regs rSrc := by
      apply WP.exists_execWithin
      unfold swapListCode
      wram_exec *
      wram_simp *
    obtain ⟨y, hy_exec, hy_mem, hy_src⟩ := hnop
    refine ⟨y, W, by simpa using hy_exec, hy_src ▸ hptrs.imp And.left And.left,
      fun r ↦ by rw [hy_src, hy_mem]; exact hmem r, hW_lt, fun _ _ ↦ hy_mem ▸ rfl, fun idx ↦ ?_⟩
    simp [applySwaps_nil]
  | cons pq tl ih =>
    rcases pq with ⟨p, q⟩
    have hpq : p.val < q.val := hlt (p, q) (List.mem_cons_self ..)
    have htl : ∀ pq' ∈ tl, pq'.1.val < pq'.2.val := fun pq' h ↦ hlt pq' (List.mem_cons_of_mem _ h)
    have hdisj : x.regs rSrc + 2 ^ a ≤ x.regs rDst ∨ x.regs rDst + 2 ^ a ≤ x.regs rSrc := by
      rcases hptrs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hsrc_fit : Fits w (x.regs rSrc + 2 ^ a) := hfit_mem.of_le (by
      rcases hptrs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega)
    have hdst_fit : Fits w (x.regs rDst + 2 ^ a) := hfit_mem.of_le (by
      rcases hptrs with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega)
    have hstep : ∃ (x₁ : Data 22) (W₁ : Fin (2 ^ a) → ℕ),
        ExecWithin w (singleSwapCode c p.val q.val) x x₁ (passBudget (2 ^ a)) ∧
        (∀ r : Fin (2 ^ a), x₁.mem (x₁.regs rSrc + r.val) = W₁ r) ∧
        (∀ addr, ¬ (base ≤ addr ∧ addr < base + 2 * 2 ^ a) → x₁.mem addr = x.mem addr) ∧
        x₁.regs rI = 2 ^ a ∧ x₁.regs rJ = 2 ^ c ∧
        ((x₁.regs rSrc = base ∧ x₁.regs rDst = base + 2 ^ a) ∨
          (x₁.regs rSrc = base + 2 ^ a ∧ x₁.regs rDst = base)) ∧
        x₁.regs rOne = 1 ∧ x₁.regs rTwo = 2 ∧ x₁.regs rAllJ = 2 ^ (2 ^ c) - 1 ∧
        (∀ r, W₁ r < 2 ^ (2 ^ c)) ∧
        (∀ idx : Fin (2 ^ a * 2 ^ c), unpackWords a c W₁ idx =
          unpackWords a c W ⟨swapAddrBits p q idx.val,
            lt_of_lt_of_eq (swapAddrBits_lt p q (lt_of_lt_of_eq idx.isLt (pow_add 2 a c).symm))
              (pow_add 2 a c)⟩) := by
      unfold singleSwapCode
      split_ifs with hqc hpc
      · obtain ⟨x₁, hex, hm, hfr, hI, hJ, hS, hD, hO, hT, hA, hlt1, hunp⟩ :=
          colSwapCode_exec hpq hqc W hW_lt x hrI hrJ rfl rfl hrOne hrTwo hrAllJ hmem hdisj
            hsrc_fit hdst_fit hJ_fit h2_fit hI_fit
        refine ⟨x₁, _, hex, fun r ↦ by rw [hS]; exact hm r, fun addr ha ↦ hfr addr (by
          rcases hptrs with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega),
          hI, hJ, by rw [hS, hD]; exact hptrs.symm.imp And.symm And.symm, hO, hT, hA, hlt1, hunp⟩
      · obtain ⟨x₁, hex, hm, hfr, hI, hJ, hS, hD, hO, hT, hA, hlt1, hunp⟩ :=
          crossSwapCode_exec hpc (not_lt.mp hqc) W hW_lt x hrI hrJ rfl rfl hrOne hrTwo hrAllJ hmem
            hdisj hsrc_fit hdst_fit hJ_fit h2_fit hI_fit
        refine ⟨x₁, _, hex, fun r ↦ by rw [hS]; exact hm r, fun addr ha ↦ hfr addr (by
          rcases hptrs with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega),
          hI, hJ, by rw [hS, hD]; exact hptrs.symm.imp And.symm And.symm, hO, hT, hA, hlt1, hunp⟩
      · obtain ⟨x₁, hex, hm, hfr, hI, hJ, hS, hD, hO, hT, hA, hlt1, hunp⟩ :=
          rowSwapCode_exec (not_lt.mp hpc) hpq W hW_lt x hrI hrJ rfl rfl hrOne hrTwo hrAllJ hmem
            hdisj hsrc_fit hdst_fit h2_fit hI_fit
        refine ⟨x₁, _, hex, fun r ↦ by rw [hS]; exact hm r, fun addr ha ↦ hfr addr (by
          rcases hptrs with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega),
          hI, hJ, by rw [hS, hD]; exact hptrs.symm.imp And.symm And.symm, hO, hT, hA, hlt1, hunp⟩
    obtain ⟨x₁, W₁, hx₁_exec, hx₁_mem, hx₁_frame, hx₁_I, hx₁_J, hx₁_ptrs, hx₁_one, hx₁_two,
      hx₁_allJ, hW₁_lt, hW₁_unp⟩ := hstep
    obtain ⟨y, W', hy_exec, hy_src, hy_mem, hW'_lt, hy_frame, hW'_unp⟩ :=
      ih htl W₁ hW₁_lt x₁ hx₁_I hx₁_J hx₁_ptrs hx₁_one hx₁_two hx₁_allJ hx₁_mem
    refine ⟨y, W', ?_, hy_src, hy_mem, hW'_lt,
      fun addr ha ↦ (hy_frame addr ha).trans (hx₁_frame addr ha),
      fun idx ↦ ?_⟩
    · have hseq := hx₁_exec.seq hy_exec
      have hle : passBudget (2 ^ a) + (tl.length * passBudget (2 ^ a) + 1) ≤
          (List.cons (p, q) tl).length * passBudget (2 ^ a) + 1 := by
        simp [Nat.succ_mul]; omega
      exact hseq.mono hle
    · rw [hW'_unp idx, hW₁_unp]
      congr 1
      ext
      simp only [List.reverse_cons, applySwaps_append, applySwaps_singleton]

end BitSwapWRAM

/-! ### Lemma 3.6: Both Cases Verified on `Cslib.WordRAM` -/

/-- **Lemma 3.6, Case 1 (`d = m * 2^k`, `t = 2^k`, Section 3, L561–657)**:
Given `h : Fin (m * 2^k) → ℕ` with `∀ i, h i < 2^(2^k)` partitioned into `m` square `t × t`
blocks `M_q` stored in memory, `m` runs of `TransposeWRAM.code` transpose every block into exact
`t`-bit words of `quadHashTransposeString (2^k) h` in total `m * (k * (17 * 2^k + 18) + 8)`
(`= O(d log t) = O(d log log n)`) Word-RAM instructions. -/
theorem lemma_transpose_hx_case1_wordram {w m k : ℕ} (h : Fin (m * 2 ^ k) → ℕ)
    (hlt : ∀ i, h i < 2 ^ (2 ^ k)) (bases : Fin m → ℕ)
    (hfit_mem : ∀ q : Fin m, Fits w (bases q + 2 * 2 ^ k))
    (hfit_t : Fits w (2 ^ (2 ^ k))) (hfit_2 : Fits w 2)
    (states : Fin m → Data 20)
    (hregs : ∀ q : Fin m,
      (states q).regs TransposeWRAM.rI = 2 ^ k ∧
      (states q).regs TransposeWRAM.rJ = 2 ^ k ∧
      (states q).regs TransposeWRAM.rK = k ∧
      (states q).regs TransposeWRAM.rSrc = bases q ∧
      (states q).regs TransposeWRAM.rDst = bases q + 2 ^ k)
    (hmem : ∀ (q : Fin m) (r : Fin (2 ^ k)),
      (states q).mem (bases q + r.val) =
        h ⟨q.val * 2 ^ k + r.val, by
          have h1 : (q.val + 1) * 2 ^ k ≤ m * 2 ^ k := Nat.mul_le_mul_right _ q.isLt
          rw [add_mul, one_mul] at h1; omega⟩) :
    ∃ outs : Fin m → Data 20,
      (∀ q : Fin m,
        ExecWithin w TransposeWRAM.code (states q) (outs q) (k * (17 * 2 ^ k + 18) + 8)) ∧
      (∀ (c : Fin (2 ^ k)) (q : Fin m) (r : Fin (2 ^ k)),
        ((outs q).mem ((outs q).regs TransposeWRAM.rSrc + c.val)).testBit (2 ^ k - 1 - r.val) =
          quadHashTransposeString (2 ^ k) h
            ⟨c.val * (m * 2 ^ k) + (q.val * 2 ^ k + r.val), by
              have h1 : q.val * 2 ^ k + r.val < m * 2 ^ k := by
                have h2 : (q.val + 1) * 2 ^ k ≤ m * 2 ^ k := Nat.mul_le_mul_right _ q.isLt
                rw [add_mul, one_mul] at h2; omega
              have h3 : (c.val + 1) * (m * 2 ^ k) ≤ 2 ^ k * (m * 2 ^ k) :=
                Nat.mul_le_mul_right _ c.isLt
              rw [add_mul, one_mul] at h3
              rw [Nat.mul_comm (m * 2 ^ k) (2 ^ k)]
              omega⟩) := by
  have hblk : ∀ q : Fin m, ∃ y,
      ExecWithin w TransposeWRAM.code (states q) y (k * (17 * 2 ^ k + 18) + 8) ∧
      (∀ c : Fin (2 ^ k), y.mem (y.regs TransposeWRAM.rSrc + c.val) =
        packRow (fun r : Fin (2 ^ k) ↦
          quadHashMatrix (2 ^ k) h ⟨q.val * 2 ^ k + r.val, by
            have h1 : (q.val + 1) * 2 ^ k ≤ m * 2 ^ k := Nat.mul_le_mul_right _ q.isLt
            rw [add_mul, one_mul] at h1; omega⟩ c)) := by
    intro q
    let Mq : Fin (2 ^ k) → Fin (2 ^ k) → Bool := fun r c ↦
      quadHashMatrix (2 ^ k) h ⟨q.val * 2 ^ k + r.val, by
        have h1 : (q.val + 1) * 2 ^ k ≤ m * 2 ^ k := Nat.mul_le_mul_right _ q.isLt
        rw [add_mul, one_mul] at h1; omega⟩ c
    obtain ⟨hI, hJ, hK, hS, hD⟩ := hregs q
    have hmem_q : ∀ r : Fin (2 ^ k), (states q).mem (bases q + r.val) = packRow (Mq r) := by
      intro r
      rw [hmem q r]
      exact (packRow_quadHashMatrix h _ (hlt _)).symm
    exact claim_transpose_square_time Mq (states q) hI hJ hK hS hD hmem_q
      (hfit_mem q) hfit_t hfit_2
  choose outs hexec hout using hblk
  refine ⟨outs, hexec, fun c q r ↦ ?_⟩
  rw [hout q c, testBit_packRow]
  have hlt_b : 2 ^ k - 1 - r.val < 2 ^ k := by omega
  have hidx_r : 2 ^ k - 1 - (2 ^ k - 1 - r.val) = r.val := by omega
  simp only [hlt_b, ↓reduceDIte, quadHashMatrix_apply]
  have hr_lt : q.val * 2 ^ k + r.val < m * 2 ^ k := by
    have h1 : (q.val + 1) * 2 ^ k ≤ m * 2 ^ k := Nat.mul_le_mul_right _ q.isLt
    rw [add_mul, one_mul] at h1; omega
  rw [quadHashTransposeString_apply h c.isLt hr_lt]
  congr 2
  ext; dsimp only; rw [hidx_r]

/-- **Lemma 3.6, Case 2 (`d = 2^a ≤ t = 2^c`, Section 3, L561–565 & L660–725)**:
Given `h : Fin (2^a) → ℕ` with `∀ i, h i < 2^(2^c)` stored as `d = 2^a` words of `t = 2^c` bits
at `base .. base + d - 1` (with `d`-word scratch at `base + d`), the single `Cslib.WordRAM` program
`BitSwapWRAM.transposeCase2Code a c` computes `d` packed words whose concatenated bit string is
**identically** `quadHashTransposeString (2^c) h`, in at most `(a + c) * (17 * 2^a + 34) + 5`
(`≤ 2 * c * (17 * d + 34) + 5 = O(d log t) = O(d log log n)`) Word-RAM instructions. -/
theorem lemma_transpose_hx_case2_wordram {w base a c : ℕ} (h : Fin (2 ^ a) → ℕ)
    (hlt : ∀ r, h r < 2 ^ (2 ^ c)) (x : Data 22)
    (hrI : x.regs BitSwapWRAM.rI = 2 ^ a) (hrJ : x.regs BitSwapWRAM.rJ = 2 ^ c)
    (hrSrc : x.regs BitSwapWRAM.rSrc = base) (hrDst : x.regs BitSwapWRAM.rDst = base + 2 ^ a)
    (hmem : ∀ r : Fin (2 ^ a), x.mem (base + r.val) = h r)
    (hfit_mem : Fits w (base + 2 * 2 ^ a)) (hfit_t : Fits w (2 ^ (2 ^ c)))
    (hfit_2 : Fits w 2) (hfit_d : Fits w (2 ^ a)) :
    ∃ (y : Data 22) (W : Fin (2 ^ a) → ℕ),
      ExecWithin w (BitSwapWRAM.transposeCase2Code a c) x y
        ((a + c) * (17 * 2 ^ a + 34) + 5) ∧
      (y.regs BitSwapWRAM.rSrc = base ∨ y.regs BitSwapWRAM.rSrc = base + 2 ^ a) ∧
      (∀ r : Fin (2 ^ a), y.mem (y.regs BitSwapWRAM.rSrc + r.val) = W r) ∧
      (∀ r, W r < 2 ^ (2 ^ c)) ∧
      unpackWords a c W = quadHashTransposeString (2 ^ c) h := by
  have h1 : Fits w 1 := hfit_2.of_le (by norm_num)
  have h1shJ : Fits w (1 <<< 2 ^ c) := by rwa [Nat.shiftLeft_eq, one_mul]
  have hallJ : Fits w ((1 <<< 2 ^ c) - 1) := h1shJ.of_le (Nat.sub_le _ _)
  have hinit : ∃ x₀, ExecWithin w BitSwapWRAM.initCode x x₀ 4 ∧
      x₀.mem = x.mem ∧
      x₀.regs BitSwapWRAM.rI = 2 ^ a ∧ x₀.regs BitSwapWRAM.rJ = 2 ^ c ∧
      x₀.regs BitSwapWRAM.rSrc = base ∧ x₀.regs BitSwapWRAM.rDst = base + 2 ^ a ∧
      x₀.regs BitSwapWRAM.rOne = 1 ∧ x₀.regs BitSwapWRAM.rTwo = 2 ∧
      x₀.regs BitSwapWRAM.rAllJ = 2 ^ (2 ^ c) - 1 := by
    apply WP.exists_execWithin
    unfold BitSwapWRAM.initCode
    wram_exec *
    wram_simp * [Nat.shiftLeft_eq, one_mul]
  obtain ⟨x₀, hinit_exec, hx₀_mem, hx₀_I, hx₀_J, hx₀_src, hx₀_dst, hx₀_one, hx₀_two, hx₀_allJ⟩ :=
    hinit
  have hx₀_mem' : ∀ r : Fin (2 ^ a), x₀.mem (x₀.regs BitSwapWRAM.rSrc + r.val) = h r := by
    intro r; rw [hx₀_src, hx₀_mem]; exact hmem r
  obtain ⟨y, W, hsw_exec, hy_src, hy_mem, hW_lt, _, hW_unp⟩ :=
    BitSwapWRAM.swapListCode_exec (rotateAddrSwaps a c) (fun _ hm ↦ rotateAddrSwaps_lt hm)
      h hlt x₀ hx₀_I hx₀_J (Or.inl ⟨hx₀_src, hx₀_dst⟩) hx₀_one hx₀_two hx₀_allJ hx₀_mem'
      hfit_mem hfit_t hfit_2 hfit_d
  have hcomb : ExecWithin w (BitSwapWRAM.transposeCase2Code a c) x y
      ((a + c) * (17 * 2 ^ a + 34) + 5) := by
    have hseq := hinit_exec.seq hsw_exec
    have hlen : (rotateAddrSwaps a c).length ≤ a + c := length_rotateAddrSwaps_le a c
    have hle : 4 + ((rotateAddrSwaps a c).length * BitSwapWRAM.passBudget (2 ^ a) + 1) ≤
        (a + c) * (17 * 2 ^ a + 34) + 5 := by
      rw [BitSwapWRAM.passBudget]
      have := Nat.mul_le_mul_right (17 * 2 ^ a + 34) hlen
      omega
    exact hseq.mono hle
  exact ⟨y, W, hcomb, hy_src, hy_mem, hW_lt,
    unpackWords_rotate_eq_quadHashTransposeString h W hW_unp⟩

/-! ### Theorem 3.9: `QuadTree` Total Runtime Bound (`O(n d log log n)`) -/

/-- Exact operation-count model for one run of `QuadTree(Q, P)` (two shifted hashes `h, h'` on
`n` points in `P` and `n` queries in `Q`, each in `{1, ..., α}^d` with bit-length `t` and
radix-sort chunk width `b = ⌈log₂(2n)⌉` so radix sort takes `⌈(d * t) / b⌉` passes of `O(n)`). -/
def quadTreeTotalCost (n d t k b : ℕ) : ℕ :=
  let hashCost := 2 * (2 * n) * d
  let transposeCost := 2 * (2 * n) * (2 * k * (17 * d + 34) + 8)
  let radixPasses := (d * t + b - 1) / b
  let radixCost := 2 * radixPasses * (2 * n + 2 ^ b)
  let scanCost := 2 * (2 * n * d)
  hashCost + transposeCost + radixCost + scanCost

/-- **Theorem 3.9 (Section 3, L727–734)**:
When `t ≤ C_t * b` (representing `t = O(log n)` with radix chunk `b = ⌈log₂(2n)⌉`, `2^b ≤ 4 n`),
`k = ⌈log₂ t⌉ ≥ 1` (`k = O(log log n)`), and `d ≥ 1`, `n ≥ 2`, the total `QuadTree` runtime
`quadTreeTotalCost n d t k b` is at most `(448 + 12 * C_t) * n * d * k` (`= O(n d log log n)`). -/
theorem theorem_quadtree_runtime {n d t k b C_t : ℕ}
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hb : 1 ≤ b) (h2b : 2 ^ b ≤ 4 * n)
    (ht_le : t ≤ C_t * b) :
    quadTreeTotalCost n d t k b ≤ (448 + 12 * C_t) * n * d * k := by
  unfold quadTreeTotalCost
  dsimp only
  have hradix_passes : (d * t + b - 1) / b ≤ C_t * d := by
    have hmul : d * t ≤ (C_t * d) * b := by
      calc d * t ≤ d * (C_t * b) := Nat.mul_le_mul_left d ht_le
        _ = (C_t * d) * b := by ring
    have hlt : d * t + b - 1 < (C_t * d + 1) * b := by
      rw [add_mul, one_mul]; omega
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm (C_t * d + 1) b] at hlt))
  have hradix : 2 * ((d * t + b - 1) / b) * (2 * n + 2 ^ b) ≤ 12 * C_t * n * d := by
    have h1 : 2 * n + 2 ^ b ≤ 6 * n := by omega
    calc 2 * ((d * t + b - 1) / b) * (2 * n + 2 ^ b)
        ≤ 2 * (C_t * d) * (6 * n) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hradix_passes) h1
      _ = 12 * C_t * n * d := by ring
  have hradix_k : 12 * C_t * n * d ≤ 12 * C_t * n * d * k :=
    Nat.le_mul_of_pos_right _ hk
  have htrans : 2 * (2 * n) * (2 * k * (17 * d + 34) + 8) ≤ 440 * n * d * k := by
    have h1 : 17 * d + 34 ≤ 51 * d := by omega
    have h2 : 8 ≤ 8 * d * k := by
      calc 8 = 8 * 1 * 1 := by norm_num
        _ ≤ 8 * d * k := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hd) hk
    have h3 : 2 * k * (17 * d + 34) ≤ 2 * k * (51 * d) := Nat.mul_le_mul_left _ h1
    have h4 : 2 * k * (17 * d + 34) + 8 ≤ 110 * d * k := by
      have h102 : 2 * k * (51 * d) = 102 * d * k := by ring
      have h110 : 102 * d * k + 8 * d * k = 110 * d * k := by ring
      linarith
    calc 2 * (2 * n) * (2 * k * (17 * d + 34) + 8)
        ≤ 4 * n * (110 * d * k) := by
          have : 2 * (2 * n) = 4 * n := by ring
          rw [this]; exact Nat.mul_le_mul_left _ h4
      _ = 440 * n * d * k := by ring
  have hhash_scan : 2 * (2 * n) * d + 2 * (2 * n * d) ≤ 8 * n * d * k := by
    have h1 : 2 * (2 * n) * d + 2 * (2 * n * d) = 8 * n * d := by ring
    rw [h1]
    exact Nat.le_mul_of_pos_right _ hk
  have hrhs : (448 + 12 * C_t) * n * d * k =
      8 * n * d * k + 440 * n * d * k + 12 * C_t * n * d * k := by ring
  linarith

end Papers.arxiv_2505_08957

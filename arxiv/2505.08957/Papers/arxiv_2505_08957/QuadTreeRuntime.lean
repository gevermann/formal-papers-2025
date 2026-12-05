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
public import Papers.arxiv_2505_08957.Defs
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.MemoryView
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: QuadTree Runtime, Functional Transposition, and Word-RAM `Transpose`

Formalization of the Section 3 functional transposition algorithms and verified `Cslib.WordRAM`
`Transpose` procedure from Ying Feng and Piotr Indyk, *Even Faster Algorithm for the Chamfer
Distance* (`arXiv:2505.08957`):
- Functional specification and inductive correctness of `Transpose` (Figure at L605–650) and
  repaired `Concatenate` (Figure at L690–715, base case `I = 1`).
- Lexicographic sorted-list longest-common-prefix property (`lcp_max_at_adjacent_in_sorted`)
  verifying Line 4 of `QuadTree` (Figure 1, L432; Theorem 3.9 proof, L732).
- Real `Cslib.WordRAM.Code .standard` program `TransposeWRAM.code` and verified
  `Cslib.WordRAM.ExecWithin` instruction bounds for Claims 3.7 and 3.8 (L653–672).

## Main definitions

* `Papers.arxiv_2505_08957.packRow`, `Papers.arxiv_2505_08957.periodicMask`: MSB-first word
  packing of bit-matrix rows and constant-time periodic Word-RAM bitmasks.
* `Papers.arxiv_2505_08957.transposeStep`, `Papers.arxiv_2505_08957.transposeRec`: functional
  `Transpose` algorithm.
* `Papers.arxiv_2505_08957.concatenateRec`: repaired functional `Concatenate` algorithm.
* `Papers.arxiv_2505_08957.TransposeWRAM.code`: real `Cslib.WordRAM.Code .standard` program.

## Main results

* `Papers.arxiv_2505_08957.transposeRec_correct`, `concatenateRec_correct`,
  `concatenateRec_of_transposeRec_eq_quadHashTransposeString`.
* `Papers.arxiv_2505_08957.lcp_max_at_adjacent_in_sorted`.
* `Papers.arxiv_2505_08957.TransposeWRAM.exec`, `claim_transpose_square_time` (Claim 3.7),
  `claim_transpose_rect_time` (Claim 3.8).
-/

public section

namespace Papers.arxiv_2505_08957

open Cslib.WordRAM Finset

/-! ### Bit-Matrix Word Packing and Constant-Time Periodic Masks -/

/-- Pack a `J`-bit row (`0`-indexed from MSB to LSB) into a single unsigned word `< 2^J`. -/
def packRow {J : ℕ} (row : Fin J → Bool) : ℕ :=
  ∑ j : Fin J, if row j then 2 ^ (J - 1 - j.val) else 0

/-- `packRow row < 2 ^ J`. -/
theorem packRow_lt {J : ℕ} (row : Fin J → Bool) : packRow row < 2 ^ J := by
  unfold packRow
  have hle : ∑ j : Fin J, (if row j then 2 ^ (J - 1 - j.val) else 0) ≤
      ∑ j : Fin J, 2 ^ (J - 1 - j.val) :=
    Finset.sum_le_sum fun j _ ↦ by split_ifs <;> simp
  have hsum : ∑ j : Fin J, 2 ^ (J - 1 - j.val) = 2 ^ J - 1 := by
    have hbij : ∑ j : Fin J, 2 ^ (J - 1 - j.val) = ∑ b ∈ Finset.range J, 2 ^ b := by
      refine Finset.sum_bij (fun j _ ↦ J - 1 - j.val) ?_ ?_ ?_ ?_
      · intro j _; rw [Finset.mem_range]; omega
      · intro j₁ _ j₂ _ h; ext; omega
      · intro b hb; rw [Finset.mem_range] at hb
        exact ⟨⟨J - 1 - b, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · intro j _; rfl
    rw [hbij]
    clear hle hbij row
    induction J with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
  have : 1 ≤ 2 ^ J := Nat.one_le_two_pow
  omega

/-- Helper: bit `b` of a sum of distinct powers of `2` over a subset of `Finset.range J`. -/
private theorem testBit_sum_pow_two_ite (J : ℕ) (f : ℕ → Bool) (b : ℕ) :
    (∑ k ∈ Finset.range J, if f k then 2 ^ k else 0).testBit b =
      if b < J then f b else false := by
  induction J with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    set S := ∑ k ∈ Finset.range m, if f k then 2 ^ k else 0
    have hS_lt : S < 2 ^ m := by
      have hle : S ≤ ∑ k ∈ Finset.range m, 2 ^ k :=
        Finset.sum_le_sum fun k _ ↦ by split_ifs <;> simp
      have hpow : ∑ k ∈ Finset.range m, 2 ^ k = 2 ^ m - 1 := by
        clear hle S ih
        induction m with
        | zero => simp
        | succ r ihr =>
          rw [Finset.sum_range_succ, ihr, pow_succ]
          have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
          omega
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    cases hfm : f m with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, ih]
      by_cases hbm : b < m
      · have hbm1 : b < m + 1 := by omega
        simp [hbm, hbm1]
      · by_cases hbe : b = m
        · subst hbe; simp [hfm]
        · have h1 : ¬ b < m + 1 := by omega
          simp [hbm, h1]
    | true =>
      simp only [↓reduceIte]
      have hadd : S + 2 ^ m = 2 ^ m * 1 + S := by ring
      rw [hadd, Nat.testBit_two_pow_mul_add 1 hS_lt]
      by_cases hbm : b < m
      · have hbm1 : b < m + 1 := by omega
        simp only [hbm, hbm1, ↓reduceIte, ih]
      · simp only [hbm, ↓reduceIte]
        by_cases hbe : b = m
        · subst hbe
          simp [hfm]
        · have h1 : ¬ b < m + 1 := by omega
          have hsub : b - m ≠ 0 := by omega
          have hlt : 1 < 2 ^ (b - m) := by
            have : 1 ≤ b - m := by omega
            calc 1 < 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (b - m) := Nat.pow_le_pow_right (by norm_num) this
          simp only [h1, ↓reduceIte]
          exact Nat.testBit_lt_two_pow hlt

/-- Bit `b` of `packRow row` is `row (J - 1 - b)` for `b < J` and `false` otherwise. -/
theorem testBit_packRow {J : ℕ} (row : Fin J → Bool) (b : ℕ) :
    (packRow row).testBit b = if h : b < J then row ⟨J - 1 - b, by omega⟩ else false := by
  unfold packRow
  have hbij : ∑ j : Fin J, (if row j then 2 ^ (J - 1 - j.val) else 0) =
      ∑ k ∈ Finset.range J,
        if (if hk : k < J then row ⟨J - 1 - k, by omega⟩ else false) then 2 ^ k else 0 := by
    refine Finset.sum_bij (fun j _ ↦ J - 1 - j.val) ?_ ?_ ?_ ?_
    · intro j _; rw [Finset.mem_range]; omega
    · intro j₁ _ j₂ _ h; ext; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨⟨J - 1 - k, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    · intro j _
      have hlt : J - 1 - j.val < J := by omega
      have heq : (⟨J - 1 - (J - 1 - j.val), by omega⟩ : Fin J) = j := by ext; dsimp only; omega
      simp [hlt, heq]
  rw [hbij, testBit_sum_pow_two_ite]
  by_cases hb : b < J <;> simp [hb]

/-- Packing a bit-matrix row of `quadHashMatrix t h` recovers `h i` when `h i < 2 ^ t`. -/
theorem packRow_quadHashMatrix {d t : ℕ} (h : Fin d → ℕ) (i : Fin d) (hlt : h i < 2 ^ t) :
    packRow (quadHashMatrix t h i) = h i := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [testBit_packRow]
  by_cases hb : b < t
  · simp only [hb, ↓reduceDIte, quadHashMatrix_apply]
    have hidx : t - 1 - (t - 1 - b) = b := by omega
    rw [hidx]
  · simp only [hb, ↓reduceDIte]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm

/-- Constant-time periodic Word-RAM bitmask:
`((1 <<< h) - 1) * (((1 <<< J) - 1) / ((1 <<< (2 * h)) - 1))`.
When `1 ≤ h` and `2 * h ∣ J`, bit `b < J` is `1` iff `b % (2 * h) < h`. -/
def periodicMask (J h : ℕ) : ℕ :=
  ((1 <<< h) - 1) * (((1 <<< J) - 1) / ((1 <<< (2 * h)) - 1))

/-- Evaluation equation for `periodicMask`. -/
theorem periodicMask_eq (J h : ℕ) :
    periodicMask J h = ((1 <<< h) - 1) * (((1 <<< J) - 1) / ((1 <<< (2 * h)) - 1)) := by rfl

/-- Telescoping identity: `(2^(2h) - 1) * ∑_{r < q} 2^(2hr) = 2^(2hq) - 1`. -/
private theorem mul_geom_two_pow (h q : ℕ) :
    (2 ^ (2 * h) - 1) * (∑ r ∈ Finset.range q, 2 ^ (2 * h * r)) = 2 ^ (2 * h * q) - 1 := by
  induction q with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : 1 ≤ 2 ^ (2 * h) := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (2 * h * m) := Nat.one_le_two_pow
    have hpow : 2 ^ (2 * h) * 2 ^ (2 * h * m) = 2 ^ (2 * h * (m + 1)) := by
      rw [← pow_add]; congr 1; ring
    have hpowZ : ((2 : ℤ) ^ (2 * h)) * (2 : ℤ) ^ (2 * h * m) = (2 : ℤ) ^ (2 * h * (m + 1)) := by
      exact_mod_cast hpow
    zify [h1, h2, Nat.one_le_two_pow (n := 2 * h * (m + 1))]
    rw [← hpowZ]
    ring

/-- Explicit bit characterization of `periodicMask J h` when `1 ≤ h` and `2 * h ∣ J`. -/
theorem testBit_periodicMask {J h : ℕ} (hh : 1 ≤ h) (hdvd : 2 * h ∣ J) (b : ℕ) :
    (periodicMask J h).testBit b = decide (b < J ∧ b % (2 * h) < h) := by
  obtain ⟨q, rfl⟩ := hdvd
  have hden_pos : 0 < 2 ^ (2 * h) - 1 := by
    have : 2 ≤ 2 ^ (2 * h) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hmask_eq : periodicMask (2 * h * q) h =
      ∑ r ∈ Finset.range q, (2 ^ h - 1) * 2 ^ (2 * h * r) := by
    unfold periodicMask
    simp only [Nat.shiftLeft_eq, one_mul]
    rw [← mul_geom_two_pow h q, Nat.mul_div_cancel_left _ hden_pos, Finset.mul_sum]
  rw [hmask_eq]
  clear hmask_eq
  induction q with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    set S := ∑ r ∈ Finset.range m, (2 ^ h - 1) * 2 ^ (2 * h * r)
    have hS_lt : S < 2 ^ (2 * h * m) := by
      have hle : S ≤ (2 ^ (2 * h) - 1) * ∑ r ∈ Finset.range m, 2 ^ (2 * h * r) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r _ ↦ Nat.mul_le_mul_right _ ?_
        have : 2 ^ h ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      rw [mul_geom_two_pow] at hle
      have : 1 ≤ 2 ^ (2 * h * m) := Nat.one_le_two_pow
      omega
    have hadd : S + (2 ^ h - 1) * 2 ^ (2 * h * m) = 2 ^ (2 * h * m) * (2 ^ h - 1) + S := by ring
    rw [hadd, Nat.testBit_two_pow_mul_add (2 ^ h - 1) hS_lt]
    by_cases hbm : b < 2 * h * m
    · rw [ite_eq_left hbm, ih]
      have hbm1 : b < 2 * h * (m + 1) := by
        have : 2 * h * m ≤ 2 * h * (m + 1) := Nat.mul_le_mul_left _ (Nat.le_succ m)
        omega
      simp [hbm, hbm1]
    · rw [ite_eq_right hbm]
      have hmod_sub : (b - 2 * h * m) % (2 * h) = b % (2 * h) := by
        have h1 : b = (b - 2 * h * m) + (2 * h) * m := by omega
        conv_rhs => rw [h1, Nat.add_mul_mod_self_left]
      have htb : (2 ^ h - 1).testBit (b - 2 * h * m) = decide (b - 2 * h * m < h) :=
        Nat.testBit_two_pow_sub_one h (b - 2 * h * m)
      rw [htb]
      by_cases hlt : b - 2 * h * m < h
      · have hb1 : b < 2 * h * (m + 1) := by rw [mul_add, mul_one]; omega
        have hmod : b % (2 * h) < h := by
          rw [← hmod_sub, Nat.mod_eq_of_lt (by omega)]; exact hlt
        simp [hlt, hb1, hmod]
      · have hnot : ¬ (b < 2 * h * (m + 1) ∧ b % (2 * h) < h) := by
          intro ⟨hb1, hmod⟩
          have hlt2 : b - 2 * h * m < 2 * h := by rw [mul_add, mul_one] at hb1; omega
          rw [← hmod_sub, Nat.mod_eq_of_lt hlt2] at hmod
          omega
        simp [hlt, hnot]

/-- `periodicMask J h < 2 ^ J` when `1 ≤ h` and `2 * h ∣ J`. -/
theorem periodicMask_lt {J h : ℕ} (hh : 1 ≤ h) (hdvd : 2 * h ∣ J) :
    periodicMask J h < 2 ^ J := by
  obtain ⟨q, rfl⟩ := hdvd
  have hden_pos : 0 < 2 ^ (2 * h) - 1 := by
    have : 2 ≤ 2 ^ (2 * h) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  unfold periodicMask
  simp only [Nat.shiftLeft_eq, one_mul]
  rw [← mul_geom_two_pow h q, Nat.mul_div_cancel_left _ hden_pos]
  have hle : (2 ^ h - 1) * ∑ r ∈ Finset.range q, 2 ^ (2 * h * r) ≤
      (2 ^ (2 * h) - 1) * ∑ r ∈ Finset.range q, 2 ^ (2 * h * r) :=
    Nat.mul_le_mul_right _ (by
      have : 2 ^ h ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) (by omega); omega)
  rw [mul_geom_two_pow] at hle
  have : 1 ≤ 2 ^ (2 * h * q) := Nat.one_le_two_pow
  omega

/-- Complement periodic mask `periodicMask J h <<< h`: bit `b < J` is `1` iff
`h ≤ b % (2 * h)` (equivalently, MSB-first column index `j = J - 1 - b` satisfies
`j % (2 * h) < h`). -/
theorem testBit_periodicMask_shiftLeft {J h : ℕ} (hh : 1 ≤ h) (hdvd : 2 * h ∣ J) (b : ℕ) :
    (periodicMask J h <<< h).testBit b = decide (b < J ∧ h ≤ b % (2 * h)) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hhb : h ≤ b
  · simp only [hhb, decide_true, Bool.true_and, testBit_periodicMask hh hdvd]
    have hmod : (b - h) % (2 * h) < h ↔ h ≤ b % (2 * h) := by
      have h1 : b = (b - h) + h := by omega
      have h2 := Nat.div_add_mod (b - h) (2 * h)
      set r := (b - h) % (2 * h)
      have hr : r < 2 * h := Nat.mod_lt _ (by omega)
      by_cases hrh : r < h
      · have hbmod : b % (2 * h) = r + h := by
          have hb_eq : b = (2 * h) * ((b - h) / (2 * h)) + (r + h) := by omega
          rw [hb_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        omega
      · have hbmod : b % (2 * h) = r - h := by
          have hb_eq : b = (2 * h) * ((b - h) / (2 * h) + 1) + (r - h) := by
            rw [mul_add, mul_one]; omega
          rw [hb_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        omega
    have hlt : b - h < J ∧ (b - h) % (2 * h) < h ↔ b < J ∧ h ≤ b % (2 * h) := by
      obtain ⟨q, rfl⟩ := hdvd
      constructor
      · intro ⟨h1, h2⟩
        have h3 := hmod.mp h2
        refine ⟨?_, h3⟩
        have hdiv : (b - h) / (2 * h) < q := Nat.div_lt_of_lt_mul (by omega)
        have hdm := Nat.div_add_mod (b - h) (2 * h)
        have hmul_le : 2 * h * ((b - h) / (2 * h) + 1) ≤ 2 * h * q :=
          Nat.mul_le_mul_left _ hdiv
        rw [mul_add, mul_one] at hmul_le
        omega
      · intro ⟨h1, h2⟩
        exact ⟨by omega, hmod.mpr h2⟩
    exact decide_eq_decide.mpr hlt
  · simp only [hhb, decide_false, Bool.false_and]
    have hnot : ¬ (b < J ∧ h ≤ b % (2 * h)) := by
      intro ⟨_, hm⟩
      rw [Nat.mod_eq_of_lt (by omega)] at hm
      omega
    simp [hnot]

/-- `periodicMask J h <<< h < 2 ^ J` when `1 ≤ h` and `2 * h ∣ J`. -/
theorem periodicMask_shiftLeft_lt {J h : ℕ} (hh : 1 ≤ h) (hdvd : 2 * h ∣ J) :
    periodicMask J h <<< h < 2 ^ J := by
  by_contra hge
  push Not at hge
  have hex : ∃ b, J ≤ b ∧ (periodicMask J h <<< h).testBit b = true := by
    have hpos : 0 < (periodicMask J h <<< h) / 2 ^ J := Nat.div_pos hge (Nat.two_pow_pos J)
    obtain ⟨m, hm⟩ : ∃ m, ((periodicMask J h <<< h) / 2 ^ J).testBit m = true := by
      by_contra hall
      push Not at hall
      have h0 : (periodicMask J h <<< h) / 2 ^ J = 0 :=
        Nat.eq_of_testBit_eq fun m ↦ by
          simp only [Nat.zero_testBit]
          exact Bool.eq_false_iff.mpr (hall m)
      omega
    refine ⟨m + J, by omega, ?_⟩
    rwa [← Nat.testBit_div_two_pow]
  obtain ⟨b, hb, htb⟩ := hex
  rw [testBit_periodicMask_shiftLeft hh hdvd] at htb
  simp only [decide_eq_true_eq] at htb
  omega

/-! ### Functional `Transpose` (L605–650) and Repaired `Concatenate` (L690–715) -/

/-- One recursive combining stage of `Transpose` (Figure at L605–650) with half-block width `h`
(block width `w = 2 * h`, assuming `2 * h ∣ I` and `2 * h ∣ J`). -/
def transposeStep (I J h : ℕ) (M : Fin I → Fin J → Bool) (i : Fin I) (j : Fin J) : Bool :=
  if h1 : i.val % (2 * h) < h then
    if h2 : j.val % (2 * h) < h then
      M i j
    else if hi : i.val + h < I then
      M ⟨i.val + h, hi⟩ ⟨j.val - h, by omega⟩
    else
      false
  else
    if h2 : j.val % (2 * h) < h then
      if hj : j.val + h < J then
        M ⟨i.val - h, by omega⟩ ⟨j.val + h, hj⟩
      else
        false
    else
      M i j

/-- Functional recursion of `Transpose(M, 2^k)`: base case `k = 0` (`1 × 1` blocks = identity),
step `k + 1` applies `transposeStep` at half-block width `2^k`. -/
def transposeRec (I J : ℕ) : ℕ → (Fin I → Fin J → Bool) → (Fin I → Fin J → Bool)
  | 0, M => M
  | k + 1, M => transposeStep I J (2 ^ k) (transposeRec I J k M)

/-- Correctness of `transposeRec`: when `2^k ∣ I` and `2^k ∣ J`, `transposeRec I J k M`
transposes every `2^k × 2^k` block of `M` in place (Section 3, L610 & L651). -/
theorem transposeRec_correct {I J k : ℕ} (hI : 2 ^ k ∣ I) (hJ : 2 ^ k ∣ J)
    (M : Fin I → Fin J → Bool) (i : Fin I) (j : Fin J) :
    transposeRec I J k M i j =
      M ⟨(i.val / 2 ^ k) * 2 ^ k + j.val % 2 ^ k, by
          obtain ⟨q, rfl⟩ := hI
          have hq : i.val / 2 ^ k < q := Nat.div_lt_of_lt_mul i.isLt
          have hm : j.val % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
          have h1 : (i.val / 2 ^ k + 1) * 2 ^ k ≤ q * 2 ^ k := Nat.mul_le_mul_right _ hq
          rw [add_mul, one_mul] at h1
          have hcomm : q * 2 ^ k = 2 ^ k * q := Nat.mul_comm _ _
          omega⟩
        ⟨(j.val / 2 ^ k) * 2 ^ k + i.val % 2 ^ k, by
          obtain ⟨q, rfl⟩ := hJ
          have hq : j.val / 2 ^ k < q := Nat.div_lt_of_lt_mul j.isLt
          have hm : i.val % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
          have h1 : (j.val / 2 ^ k + 1) * 2 ^ k ≤ q * 2 ^ k := Nat.mul_le_mul_right _ hq
          rw [add_mul, one_mul] at h1
          have hcomm : q * 2 ^ k = 2 ^ k * q := Nat.mul_comm _ _
          omega⟩ := by
  induction k generalizing i j with
  | zero =>
    simp [transposeRec, Nat.mod_one]
  | succ k ih =>
    set h := 2 ^ k
    have hh : 0 < h := Nat.two_pow_pos k
    have h2h : 2 ^ (k + 1) = 2 * h := by rw [pow_succ, mul_comm]
    have hI' : h ∣ I := dvd_trans (⟨2, by rw [pow_succ]⟩) hI
    have hJ' : h ∣ J := dvd_trans (⟨2, by rw [pow_succ]⟩) hJ
    obtain ⟨qI, hqI⟩ := hI
    obtain ⟨qJ, hqJ⟩ := hJ
    unfold transposeRec transposeStep
    have hdiv_mod_2 : ∀ n : ℕ, n % (2 * h) < h →
        n / h = 2 * (n / (2 * h)) ∧ n % h = n % (2 * h) := fun n hn ↦ by
      have hdm := Nat.div_add_mod n (2 * h)
      have h1 : n = h * (2 * (n / (2 * h))) + n % (2 * h) := by linarith
      refine ⟨?_, ?_⟩
      · conv_lhs => rw [h1]
        rw [Nat.mul_add_div hh, Nat.div_eq_of_lt hn, add_zero]
      · conv_lhs => rw [h1]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hn]
    have hdiv_mod_2_ge : ∀ n : ℕ, h ≤ n % (2 * h) →
        n / h = 2 * (n / (2 * h)) + 1 ∧ n % h = n % (2 * h) - h := fun n hn ↦ by
      have hlt : n % (2 * h) < 2 * h := Nat.mod_lt _ (by omega)
      have hrem_lt : n % (2 * h) - h < h := by omega
      have hdm := Nat.div_add_mod n (2 * h)
      have h1 : n = h * (2 * (n / (2 * h)) + 1) + (n % (2 * h) - h) := by
        have hsub : n % (2 * h) = h + (n % (2 * h) - h) := by omega
        linarith
      refine ⟨?_, ?_⟩
      · conv_lhs => rw [h1]
        rw [Nat.mul_add_div hh, Nat.div_eq_of_lt hrem_lt, add_zero]
      · conv_lhs => rw [h1]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
    split_ifs with hi1 hj1 hi2 hj2
    · rw [ih hI' hJ']
      have ⟨hdi, hmi⟩ := hdiv_mod_2 i.val hi1
      have ⟨hdj, hmj⟩ := hdiv_mod_2 j.val hj1
      congr 1
      · ext; dsimp only; change i.val / h * h + j.val % h = _
        rw [hdi, hmj, h2h]; ring
      · ext; dsimp only; change j.val / h * h + i.val % h = _
        rw [hdj, hmi, h2h]; ring
    · rw [ih hI' hJ']
      have hjge : h ≤ j.val % (2 * h) := not_lt.mp hj1
      have ⟨hdi, hmi⟩ := hdiv_mod_2 i.val hi1
      have ⟨hdj, hmj⟩ := hdiv_mod_2_ge j.val hjge
      have hdi' : (i.val + h) / h = 2 * (i.val / (2 * h)) + 1 := by
        rw [Nat.add_div_right _ hh, hdi]
      have hmi' : (i.val + h) % h = i.val % (2 * h) := by
        rw [Nat.add_mod_right, hmi]
      have hj_ge_h : h ≤ j.val := le_trans hjge (Nat.mod_le _ _)
      have hdj' : (j.val - h) / h = 2 * (j.val / (2 * h)) := by
        have h1 : j.val = (j.val - h) + h := by omega
        have h2 := Nat.add_div_right (j.val - h) hh
        rw [← h1, hdj] at h2
        omega
      have hmj' : (j.val - h) % h = j.val % (2 * h) - h := by
        have h1 : j.val = (j.val - h) + h := by omega
        have h2 := Nat.add_mod_right (j.val - h) h
        rw [← h1, hmj] at h2
        exact h2.symm
      congr 1
      · ext; dsimp only; change (i.val + h) / h * h + (j.val - h) % h = _
        rw [hdi', hmj', h2h]
        have : j.val % (2 * h) = h + (j.val % (2 * h) - h) := by omega
        linarith
      · ext; dsimp only; change (j.val - h) / h * h + (i.val + h) % h = _
        rw [hdj', hmi', h2h]; ring
    · exfalso
      have hq : i.val / (2 * h) < qI := by
        have hlt : i.val < (2 * h) * qI := by rw [← h2h, ← hqI]; exact i.isLt
        exact Nat.div_lt_of_lt_mul hlt
      have hdm := Nat.div_add_mod i.val (2 * h)
      have hmul : (2 * h) * (i.val / (2 * h) + 1) ≤ I :=
        calc (2 * h) * (i.val / (2 * h) + 1) ≤ (2 * h) * qI := Nat.mul_le_mul_left _ hq
          _ = I := by rw [hqI, h2h]
      have hi1' : i.val % (2 * h) < h := hi1
      have hi2' : ¬ i.val + h < I := hi2
      rw [mul_add, mul_one] at hmul
      omega
    · rw [ih hI' hJ']
      have hige : h ≤ i.val % (2 * h) := not_lt.mp hi1
      have ⟨hdi, hmi⟩ := hdiv_mod_2_ge i.val hige
      have ⟨hdj, hmj⟩ := hdiv_mod_2 j.val hj2
      have hi_ge_h : h ≤ i.val := le_trans hige (Nat.mod_le _ _)
      have hdi' : (i.val - h) / h = 2 * (i.val / (2 * h)) := by
        have h1 : i.val = (i.val - h) + h := by omega
        have h2 := Nat.add_div_right (i.val - h) hh
        rw [← h1, hdi] at h2
        omega
      have hmi' : (i.val - h) % h = i.val % (2 * h) - h := by
        have h1 : i.val = (i.val - h) + h := by omega
        have h2 := Nat.add_mod_right (i.val - h) h
        rw [← h1, hmi] at h2
        exact h2.symm
      have hdj' : (j.val + h) / h = 2 * (j.val / (2 * h)) + 1 := by
        rw [Nat.add_div_right _ hh, hdj]
      have hmj' : (j.val + h) % h = j.val % (2 * h) := by
        rw [Nat.add_mod_right, hmj]
      congr 1
      · ext; dsimp only; change (i.val - h) / h * h + (j.val + h) % h = _
        rw [hdi', hmj', h2h]; ring
      · ext; dsimp only; change (j.val + h) / h * h + (i.val - h) % h = _
        rw [hdj', hmi', h2h]
        have : i.val % (2 * h) = h + (i.val % (2 * h) - h) := by omega
        linarith
    · exfalso
      have hq : j.val / (2 * h) < qJ := by
        have hlt : j.val < (2 * h) * qJ := by rw [← h2h, ← hqJ]; exact j.isLt
        exact Nat.div_lt_of_lt_mul hlt
      have hdm := Nat.div_add_mod j.val (2 * h)
      have hmul : (2 * h) * (j.val / (2 * h) + 1) ≤ J :=
        calc (2 * h) * (j.val / (2 * h) + 1) ≤ (2 * h) * qJ := Nat.mul_le_mul_left _ hq
          _ = J := by rw [hqJ, h2h]
      have hj2' : j.val % (2 * h) < h := hj2
      rw [mul_add, mul_one] at hmul
      change ¬ j.val + h < J at *
      omega
    · rw [ih hI' hJ']
      have hige : h ≤ i.val % (2 * h) := not_lt.mp hi1
      have hjge : h ≤ j.val % (2 * h) := not_lt.mp hj2
      have ⟨hdi, hmi⟩ := hdiv_mod_2_ge i.val hige
      have ⟨hdj, hmj⟩ := hdiv_mod_2_ge j.val hjge
      congr 1
      · ext; dsimp only; change i.val / h * h + j.val % h = _
        rw [hdi, hmj, h2h]
        have : j.val % (2 * h) = h + (j.val % (2 * h) - h) := by omega
        linarith
      · ext; dsimp only; change j.val / h * h + i.val % h = _
        rw [hdj, hmi, h2h]
        have : i.val % (2 * h) = h + (i.val % (2 * h) - h) := by omega
        linarith

/-- Word-level identity connecting `packRow (transposeStep I J h M i)` to a single bitwise
Word-RAM update using `periodicMask J h`. -/
theorem packRow_transposeStep {I J h : ℕ} (hh : 1 ≤ h) (hI : 2 * h ∣ I) (hJ : 2 * h ∣ J)
    (M : Fin I → Fin J → Bool) (i : Fin I) :
    let mHi := periodicMask J h
    let mLo := mHi <<< h
    packRow (transposeStep I J h M i) =
      if hi : i.val % (2 * h) < h then
        let hi' : i.val + h < I := by
          obtain ⟨q, rfl⟩ := hI
          have hq : i.val / (2 * h) < q := Nat.div_lt_of_lt_mul i.isLt
          have hdm := Nat.div_add_mod i.val (2 * h)
          have hm : 2 * h * (i.val / (2 * h) + 1) ≤ 2 * h * q := Nat.mul_le_mul_left _ hq
          rw [mul_add, mul_one] at hm
          omega
        (packRow (M i) &&& mLo) ||| ((packRow (M ⟨i.val + h, hi'⟩) &&& mLo) >>> h)
      else
        (packRow (M i) &&& mHi) |||
          ((packRow (M ⟨i.val - h, by omega⟩) &&& mHi) <<< h) := by
  intro mHi mLo
  have hmod_rev : ∀ b : ℕ, b < J → (J - 1 - b) % (2 * h) = (2 * h - 1) - b % (2 * h) := by
    intro b hb
    obtain ⟨q, rfl⟩ := hJ
    have hq : b / (2 * h) < q := Nat.div_lt_of_lt_mul hb
    have hdm := Nat.div_add_mod b (2 * h)
    have hrem : b % (2 * h) < 2 * h := Nat.mod_lt _ (by omega)
    have hsub : 2 * h * q - 1 - b =
        2 * h * (q - 1 - b / (2 * h)) + (2 * h - 1 - b % (2 * h)) := by
      have h1 : 2 * h * (q - 1 - b / (2 * h)) + 2 * h * (b / (2 * h)) + 2 * h = 2 * h * q := by
        rw [← mul_add, ← mul_add_one]
        congr 1; omega
      omega
    rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  apply Nat.eq_of_testBit_eq
  intro b
  rw [testBit_packRow]
  by_cases hi : i.val % (2 * h) < h
  · simp only [hi, ↓reduceDIte]
    have hi' : i.val + h < I := by
      obtain ⟨q, rfl⟩ := hI
      have hq : i.val / (2 * h) < q := Nat.div_lt_of_lt_mul i.isLt
      have hdm := Nat.div_add_mod i.val (2 * h)
      have hm : 2 * h * (i.val / (2 * h) + 1) ≤ 2 * h * q := Nat.mul_le_mul_left _ hq
      rw [mul_add, mul_one] at hm
      omega
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_and,
      testBit_periodicMask_shiftLeft hh hJ, testBit_periodicMask_shiftLeft hh hJ]
    by_cases hb : b < J
    · simp only [hb, ↓reduceDIte, transposeStep, hi, hi']
      have hrev := hmod_rev b hb
      have hrem : b % (2 * h) < 2 * h := Nat.mod_lt _ (by omega)
      by_cases hbh : h ≤ b % (2 * h)
      · have hjlt : (J - 1 - b) % (2 * h) < h := by omega
        have hbh_plus : ¬ h ≤ (h + b) % (2 * h) := by
          have h1 : b = 2 * h * (b / (2 * h)) + b % (2 * h) := (Nat.div_add_mod b (2 * h)).symm
          have h2 : h + b = 2 * h * (b / (2 * h) + 1) + (b % (2 * h) - h) := by
            rw [mul_add, mul_one]; omega
          rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          omega
        simp [hjlt, hb, hbh, hbh_plus, testBit_packRow]
      · have hjge : ¬ (J - 1 - b) % (2 * h) < h := by omega
        have hbh_plus : h ≤ (h + b) % (2 * h) := by
          have h1 : b = 2 * h * (b / (2 * h)) + b % (2 * h) := (Nat.div_add_mod b (2 * h)).symm
          have h2 : h + b = 2 * h * (b / (2 * h)) + (b % (2 * h) + h) := by omega
          rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          omega
        have hbh_ltJ : h + b < J := by
          obtain ⟨q, rfl⟩ := hJ
          have hq : b / (2 * h) < q := Nat.div_lt_of_lt_mul hb
          have hdm := Nat.div_add_mod b (2 * h)
          have hm : 2 * h * (b / (2 * h) + 1) ≤ 2 * h * q := Nat.mul_le_mul_left _ hq
          rw [mul_add, mul_one] at hm
          omega
        have hidx : J - 1 - (h + b) = J - 1 - b - h := by omega
        simp [hjge, hb, hbh, hbh_plus, hbh_ltJ, testBit_packRow, hidx]
    · have hbh_nlt : ¬ h + b < J := by omega
      simp [hb, hbh_nlt]
  · simp only [hi, ↓reduceDIte]
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_and,
      testBit_periodicMask hh hJ, testBit_periodicMask hh hJ]
    by_cases hb : b < J
    · simp only [hb, ↓reduceDIte, transposeStep, hi]
      have hrev := hmod_rev b hb
      have hrem : b % (2 * h) < 2 * h := Nat.mod_lt _ (by omega)
      by_cases hbh : b % (2 * h) < h
      · have hjge : ¬ (J - 1 - b) % (2 * h) < h := by omega
        have hbh_sub : h ≤ b → ¬ (b - h) % (2 * h) < h := fun hge ↦ by
          have h1 : b = 2 * h * (b / (2 * h)) + b % (2 * h) := (Nat.div_add_mod b (2 * h)).symm
          have hdiv_pos : 1 ≤ b / (2 * h) := by
            by_contra h0
            have h0' : b / (2 * h) = 0 := Nat.eq_zero_of_not_pos (fun hp ↦ h0 hp)
            rw [h0', mul_zero, zero_add] at h1
            omega
          have h2 : b - h = 2 * h * (b / (2 * h) - 1) + (b % (2 * h) + h) := by
            have : 2 * h * (b / (2 * h) - 1) + 2 * h = 2 * h * (b / (2 * h)) := by
              rw [← mul_add_one, Nat.sub_add_cancel hdiv_pos]
            omega
          rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          omega
        by_cases hle : h ≤ b
        · simp [hjge, hb, hbh, hle, hbh_sub hle, testBit_packRow]
        · simp [hjge, hb, hbh, hle, testBit_packRow]
      · have hjlt : (J - 1 - b) % (2 * h) < h := by omega
        have hle : h ≤ b := le_trans (not_lt.mp hbh) (Nat.mod_le _ _)
        have hbh_sub : (b - h) % (2 * h) < h := by
          have h1 : b = 2 * h * (b / (2 * h)) + b % (2 * h) := (Nat.div_add_mod b (2 * h)).symm
          have h2 : b - h = 2 * h * (b / (2 * h)) + (b % (2 * h) - h) := by omega
          rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          omega
        have hj_plus : J - 1 - b + h < J := by omega
        have hidx : J - 1 - (b - h) = J - 1 - b + h := by omega
        simp [hjlt, hb, hbh, hle, hbh_sub, hj_plus, show b - h < J by omega, testBit_packRow, hidx]
    · have hnot_sub : h ≤ b → ¬ (b - h < J ∧ (b - h) % (2 * h) < h) := fun hge ⟨h1, h2⟩ ↦ by
        obtain ⟨q, rfl⟩ := hJ
        have hq : (b - h) / (2 * h) < q := Nat.div_lt_of_lt_mul h1
        have hdm := Nat.div_add_mod (b - h) (2 * h)
        have hm : 2 * h * ((b - h) / (2 * h) + 1) ≤ 2 * h * q := Nat.mul_le_mul_left _ hq
        rw [mul_add, mul_one] at hm
        omega
      by_cases hle : h ≤ b
      · simp [hb, hle, hnot_sub hle]
      · simp [hb, hle]

/-- Repaired functional `Concatenate` recursion (Figure at L690–715, base case `I = 1`, i.e.
`s = 0` for `I = 2^s` rows of length `J` with block width `w`). -/
def concatenateRec : (s J w : ℕ) → (Fin (2 ^ s) → Fin J → Bool) → Fin (2 ^ s * J) → Bool
  | 0, J, _, M, idx => M ⟨0, by norm_num⟩ ⟨idx.val, by simpa using idx.isLt⟩
  | s + 1, J, w, M, idx =>
    let M' : Fin (2 ^ s) → Fin (2 * J) → Bool := fun i j ↦
      let blk := j.val / w
      let off := j.val % w
      if blk % 2 = 0 then
        if hj : (blk / 2) * w + off < J then
          M ⟨2 * i.val, by rw [pow_succ, mul_comm]; omega⟩ ⟨(blk / 2) * w + off, hj⟩
        else
          false
      else
        if hj : (blk / 2) * w + off < J then
          M ⟨2 * i.val + 1, by rw [pow_succ, mul_comm]; omega⟩ ⟨(blk / 2) * w + off, hj⟩
        else
          false
    concatenateRec s (2 * J) (2 * w) M'
      ⟨idx.val, by
        have h := idx.isLt
        have hpow : 2 ^ (s + 1) * J = 2 ^ s * (2 * J) := by rw [pow_succ]; ring
        omega⟩

/-- Correctness of repaired `concatenateRec` (matches the Output specification on L695):
when `1 ≤ w` and `w ∣ J`, the `u`-th `w`-bit block (`0 ≤ u < 2^s * (J / w)`) at offset `r < w`
is bit `w * (u / 2^s) + r` of row `u % 2^s` of `M`. -/
theorem concatenateRec_correct {s J w : ℕ} (hw : 1 ≤ w) (hdvd : w ∣ J)
    (M : Fin (2 ^ s) → Fin J → Bool) (u r : ℕ) (hr : r < w)
    (hu : u * w + r < 2 ^ s * J) :
    concatenateRec s J w M ⟨u * w + r, hu⟩ =
      M ⟨u % 2 ^ s, Nat.mod_lt u (Nat.two_pow_pos s)⟩
        ⟨w * (u / 2 ^ s) + r, by
          obtain ⟨q, rfl⟩ := hdvd
          have hlt : u < 2 ^ s * q := by
            by_contra hge
            push Not at hge
            have : 2 ^ s * q * w ≤ u * w := Nat.mul_le_mul_right w hge
            have : 2 ^ s * (w * q) ≤ u * w := by linarith
            omega
          have hdiv : u / 2 ^ s < q := Nat.div_lt_of_lt_mul hlt
          have hm : w * (u / 2 ^ s + 1) ≤ w * q := Nat.mul_le_mul_left w hdiv
          rw [mul_add, mul_one] at hm
          omega⟩ := by
  induction s generalizing J w u r with
  | zero =>
    simp [concatenateRec, Nat.mod_one, Nat.mul_comm]
  | succ s ih =>
    have hw2 : 1 ≤ 2 * w := by omega
    have hdvd2 : 2 * w ∣ 2 * J := Nat.mul_dvd_mul_left 2 hdvd
    have hpow : 2 ^ (s + 1) * J = 2 ^ s * (2 * J) := by rw [pow_succ]; ring
    set u' := u / 2
    set r' := (u % 2) * w + r
    have hr' : r' < 2 * w := by
      have : u % 2 < 2 := Nat.mod_lt u (by norm_num)
      have h1 : (u % 2) * w ≤ 1 * w := Nat.mul_le_mul_right w (by omega)
      omega
    have heq_idx : u * w + r = u' * (2 * w) + r' := by
      have hdm := Nat.div_add_mod u 2
      have h1 : (2 * (u / 2) + u % 2) * w = u * w := congrArg (· * w) hdm
      dsimp only [u', r']
      linarith
    have hu' : u' * (2 * w) + r' < 2 ^ s * (2 * J) := by omega
    unfold concatenateRec
    dsimp only
    have hfin_eq : (⟨u * w + r, by omega⟩ : Fin (2 ^ s * (2 * J))) = ⟨u' * (2 * w) + r', hu'⟩ := by
      ext; exact heq_idx
    rw [hfin_eq, ih hw2 hdvd2 _ u' r' hr' hu']
    dsimp only
    have hblk : (2 * w * (u' / 2 ^ s) + r') / w = 2 * (u' / 2 ^ s) + u % 2 := by
      have h1 : 2 * w * (u' / 2 ^ s) + r' = w * (2 * (u' / 2 ^ s) + u % 2) + r := by
        dsimp only [r']; ring
      rw [h1, Nat.mul_add_div hw, Nat.div_eq_of_lt hr, add_zero]
    have hoff : (2 * w * (u' / 2 ^ s) + r') % w = r := by
      have h1 : 2 * w * (u' / 2 ^ s) + r' = w * (2 * (u' / 2 ^ s) + u % 2) + r := by
        dsimp only [r']; ring
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hblk_div : (2 * (u' / 2 ^ s) + u % 2) / 2 = u / 2 ^ (s + 1) := by
      rw [Nat.mul_add_div (by norm_num : 0 < 2), Nat.div_eq_of_lt (Nat.mod_lt u (by norm_num)),
        add_zero]
      dsimp only [u']
      rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    have hblk_mod : (2 * (u' / 2 ^ s) + u % 2) % 2 = u % 2 := by
      rw [Nat.mul_add_mod, Nat.mod_mod]
    have hrow_eq : 2 * (u' % 2 ^ s) + u % 2 = u % 2 ^ (s + 1) := by
      dsimp only [u']
      have h1 := Nat.div_add_mod u 2
      have h2 := Nat.div_add_mod (u / 2) (2 ^ s)
      have hrem : 2 * ((u / 2) % 2 ^ s) + u % 2 < 2 ^ (s + 1) := by
        have hlt1 : (u / 2) % 2 ^ s < 2 ^ s := Nat.mod_lt _ (Nat.two_pow_pos s)
        have hlt2 : u % 2 < 2 := Nat.mod_lt u (by norm_num)
        rw [pow_succ, mul_comm]; omega
      have hu_eq : u = 2 ^ (s + 1) * (u / 2 / 2 ^ s) + (2 * ((u / 2) % 2 ^ s) + u % 2) := by
        rw [pow_succ, mul_comm (2 ^ s) 2]; linarith
      conv_rhs => rw [hu_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
    have hcol_lt : u / 2 ^ (s + 1) * w + r < J := by
      obtain ⟨q, rfl⟩ := hdvd
      have hlt : u < 2 ^ (s + 1) * q := by
        by_contra hge
        push Not at hge
        have : 2 ^ (s + 1) * q * w ≤ u * w := Nat.mul_le_mul_right w hge
        have : 2 ^ (s + 1) * (w * q) ≤ u * w := by linarith
        omega
      have hdiv : u / 2 ^ (s + 1) < q := Nat.div_lt_of_lt_mul hlt
      have hm : (u / 2 ^ (s + 1) + 1) * w ≤ q * w := Nat.mul_le_mul_right w hdiv
      rw [add_mul, one_mul, mul_comm q w] at hm
      omega
    rw [hblk, hoff, hblk_mod, hblk_div]
    rcases Nat.mod_two_eq_zero_or_one u with h0 | h1
    · simp only [h0, ↓reduceIte, hcol_lt, ↓reduceDIte]
      have hmul_c : u / 2 ^ (s + 1) * w = w * (u / 2 ^ (s + 1)) := Nat.mul_comm _ _
      congr 1 <;> (ext; dsimp only; omega)
    · simp only [h1, one_ne_zero, ↓reduceIte, hcol_lt, ↓reduceDIte]
      have hmul_c : u / 2 ^ (s + 1) * w = w * (u / 2 ^ (s + 1)) := Nat.mul_comm _ _
      congr 1 <;> (ext; dsimp only; omega)

/-- Combining `transposeRec` and repaired `concatenateRec` in Case 2 (`d = 2^a ≤ t = 2^c`)
produces the exact transposed bit string `quadHashTransposeString t h`. -/
theorem concatenateRec_of_transposeRec_eq_quadHashTransposeString {a c : ℕ} (hac : a ≤ c)
    (h : Fin (2 ^ a) → ℕ) :
    concatenateRec a (2 ^ c) (2 ^ a)
        (transposeRec (2 ^ a) (2 ^ c) a (quadHashMatrix (2 ^ c) h)) =
      quadHashTransposeString (2 ^ c) h := by
  have hdvd : 2 ^ a ∣ 2 ^ c := Nat.pow_dvd_pow 2 hac
  funext idx
  have hd : 0 < 2 ^ a := Nat.two_pow_pos a
  set u := idx.val / 2 ^ a
  set r := idx.val % 2 ^ a
  have hr : r < 2 ^ a := Nat.mod_lt _ hd
  have hidx_eq : idx = ⟨u * 2 ^ a + r, by
      have hdm := Nat.div_add_mod idx.val (2 ^ a)
      have hi : idx.val < 2 ^ a * 2 ^ c := idx.isLt
      dsimp only [u, r]
      linarith⟩ := by
    ext; dsimp only [u, r]
    have hdm := Nat.div_add_mod idx.val (2 ^ a)
    linarith
  rw [hidx_eq, concatenateRec_correct (Nat.one_le_two_pow) hdvd _ u r hr]
  rw [transposeRec_correct dvd_rfl hdvd]
  have hu_lt : u < 2 ^ c := Nat.div_lt_of_lt_mul idx.isLt
  have hrow_val : u % 2 ^ a / 2 ^ a * 2 ^ a + (2 ^ a * (u / 2 ^ a) + r) % 2 ^ a = r := by
    rw [Nat.div_eq_of_lt (Nat.mod_lt u hd), zero_mul, zero_add,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hcol_val : (2 ^ a * (u / 2 ^ a) + r) / 2 ^ a * 2 ^ a + u % 2 ^ a % 2 ^ a = u := by
    rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hr, add_zero, Nat.mod_mod,
      Nat.mul_comm (u / 2 ^ a) (2 ^ a), Nat.div_add_mod]
  rw [quadHashTransposeString_apply h hu_lt hr]
  have hq : quadHashMatrix (2 ^ c) h ⟨r, hr⟩ ⟨u, hu_lt⟩ = (h ⟨r, hr⟩).testBit (2 ^ c - 1 - u) :=
    quadHashMatrix_apply (2 ^ c) h ⟨r, hr⟩ ⟨u, hu_lt⟩
  rw [← hq]
  congr 1 <;> (ext; dsimp only; assumption)

/-! ### Lexicographic Sorting & Adjacent-Neighbor Longest Common Prefix (QuadTree Line 4) -/

/-- Lexicographic order on `m`-bit strings (`Fin m → Bool`). -/
def bitStrLe {m : ℕ} (u v : Fin m → Bool) : Prop :=
  u = v ∨ ∃ i : Fin m, (∀ j : Fin m, j < i → u j = v j) ∧ u i = false ∧ v i = true

/-- Monotonicity of `lcpLen` along lexicographically ordered bit strings:
if `u ≤ v ≤ w` lexicographically, then `lcpLen u w = min (lcpLen u v) (lcpLen v w)`. -/
theorem lcpLen_le_of_bitStrLe {m : ℕ} {u v w : Fin m → Bool}
    (huv : bitStrLe u v) (hvw : bitStrLe v w) :
    lcpLen u w ≤ lcpLen u v ∧ lcpLen u w ≤ lcpLen v w := by
  have hmono : ∀ a b c : Fin m → Bool, bitStrLe a b → bitStrLe b c →
      ∀ L ≤ m, L ≤ lcpLen a c → L ≤ lcpLen a b ∧ L ≤ lcpLen b c := by
    intro a b c hab hbc L hLm hL
    have hac : ∀ i : Fin m, i.val < L → a i = c i := (le_lcpLen_iff a c hLm).mp hL
    have hab_agree : ∀ i : Fin m, i.val < L → a i = b i := by
      intro i hi
      rcases hab with rfl | ⟨k, hlt, hak, hbk⟩
      · rfl
      · by_cases hik : i < k
        · exact hlt i hik
        · exfalso
          have hk_lt : k.val < L := lt_of_le_of_lt (not_lt.mp hik) hi
          have hck : a k = c k := hac k hk_lt
          rw [hak] at hck
          rcases hbc with rfl | ⟨r, hr_lt, hbr, hcr⟩
          · rw [hbk] at hck; cases hck
          · rcases lt_trichotomy k r with hkr | rfl | hrk
            · have := hr_lt k hkr; rw [hbk, ← hck] at this; cases this
            · rw [hbk] at hbr; cases hbr
            · have hr_ltL : r.val < L := lt_trans hrk hk_lt
              have har : a r = c r := hac r hr_ltL
              have habr : a r = b r := hlt r hrk
              rw [habr, hbr, hcr] at har
              cases har
    rw [le_lcpLen_iff a b hLm, le_lcpLen_iff b c hLm]
    refine ⟨hab_agree, fun i hi ↦ (hab_agree i hi).symm.trans (hac i hi)⟩
  exact hmono u v w huv hvw (lcpLen u w) (lcpLen_le u w) le_rfl

/-- **QuadTree Line 4 correctness (`lcp_max_at_adjacent_in_sorted`)**:
Given a lexicographically sorted array `arr : Fin N → (Fin m → Bool)` containing query `q = arr iq`
and target indices `Pidx : Finset (Fin N)`, for every `ip ∈ Pidx` there is an adjacent `Pidx`-member
(either the rightmost member `≤ iq` or the leftmost member `≥ iq`) whose LCP with `q` is at least
`lcpLen q (arr ip)`. -/
theorem lcp_max_at_adjacent_in_sorted {N m : ℕ} (arr : Fin N → (Fin m → Bool))
    (hsorted : ∀ i j : Fin N, i ≤ j → bitStrLe (arr i) (arr j))
    (iq : Fin N) (Pidx : Finset (Fin N)) (ip : Fin N) (hip : ip ∈ Pidx) :
    (∃ il ∈ Pidx, il ≤ iq ∧ (∀ j ∈ Pidx, j ≤ iq → j ≤ il) ∧
      lcpLen (arr iq) (arr ip) ≤ lcpLen (arr iq) (arr il)) ∨
    (∃ ir ∈ Pidx, iq ≤ ir ∧ (∀ j ∈ Pidx, iq ≤ j → ir ≤ j) ∧
      lcpLen (arr iq) (arr ip) ≤ lcpLen (arr iq) (arr ir)) := by
  rcases le_total ip iq with hle | hge
  · left
    let L := Pidx.filter (· ≤ iq)
    have hL : L.Nonempty := ⟨ip, Finset.mem_filter.mpr ⟨hip, hle⟩⟩
    set il := L.max' hL
    have hil_mem := Finset.mem_filter.mp (Finset.max'_mem L hL)
    have hip_le_il : ip ≤ il := Finset.le_max' L ip (Finset.mem_filter.mpr ⟨hip, hle⟩)
    refine ⟨il, hil_mem.1, hil_mem.2,
      fun j hj hjq ↦ Finset.le_max' L j (Finset.mem_filter.mpr ⟨hj, hjq⟩), ?_⟩
    have h1 := (lcpLen_le_of_bitStrLe (hsorted ip il hip_le_il) (hsorted il iq hil_mem.2)).2
    simpa only [lcpLen_comm] using h1
  · right
    let R := Pidx.filter (iq ≤ ·)
    have hR : R.Nonempty := ⟨ip, Finset.mem_filter.mpr ⟨hip, hge⟩⟩
    set ir := R.min' hR
    have hir_mem := Finset.mem_filter.mp (Finset.min'_mem R hR)
    have hir_le_ip : ir ≤ ip := Finset.min'_le R ip (Finset.mem_filter.mpr ⟨hip, hge⟩)
    refine ⟨ir, hir_mem.1, hir_mem.2,
      fun j hj hjq ↦ Finset.min'_le R j (Finset.mem_filter.mpr ⟨hj, hjq⟩), ?_⟩
    exact (lcpLen_le_of_bitStrLe (hsorted iq ir hir_mem.2) (hsorted ir ip hir_le_ip)).1

/-! ### Real `Cslib.WordRAM` Implementation of `Transpose` (Claims 3.7 & 3.8) -/

namespace TransposeWRAM

/-- Number of rows `I`. -/
abbrev rI : Fin 20 := 0
/-- Number of columns (word bit-width) `J`. -/
abbrev rJ : Fin 20 := 1
/-- Number of levels `k` (`w = 2^k`). -/
abbrev rK : Fin 20 := 2
/-- Source base address (points to output on exit). -/
abbrev rSrc : Fin 20 := 3
/-- Scratch base address. -/
abbrev rDst : Fin 20 := 4
/-- Constant `1`. -/
abbrev rOne : Fin 20 := 5
/-- Current level `s`. -/
abbrev rS : Fin 20 := 6
/-- Current half-block width `h = 2^s`. -/
abbrev rH : Fin 20 := 7
/-- Current block width `w = 2 * h`. -/
abbrev rW : Fin 20 := 8
/-- Periodic mask `mHi` (bits with `b % (2h) < h`). -/
abbrev rMHi : Fin 20 := 9
/-- Periodic mask `mLo = mHi <<< h` (bits with `b % (2h) ≥ h`). -/
abbrev rMLo : Fin 20 := 10
/-- Row loop counter `i`. -/
abbrev rIdx : Fin 20 := 11
/-- Temporary `t1`. -/
abbrev rT1 : Fin 20 := 12
/-- Temporary `t2`. -/
abbrev rT2 : Fin 20 := 13
/-- Temporary `t3`. -/
abbrev rT3 : Fin 20 := 14
/-- Temporary `t4`. -/
abbrev rT4 : Fin 20 := 15
/-- Temporary `t5`. -/
abbrev rT5 : Fin 20 := 16
/-- Swap temporary. -/
abbrev rSwap : Fin 20 := 17
/-- Constant `2^J - 1` (all-ones `J`-bit mask). -/
abbrev rAllJ : Fin 20 := 18
/-- Constant `2`. -/
abbrev rTwo : Fin 20 := 19

/-- One row-update iteration of `Transpose` (Lines 621–639) in `Cslib.WordRAM`. -/
def rowBody : Code .standard 20 := ram[
  rT1 ← rIdx % rW;
  if rT1 < rH then [
    rT2 ← rSrc + rIdx; rT2 ← *rT2; rT2 ← rT2 &&& rMLo;
    rT3 ← rIdx + rH; rT3 ← rSrc + rT3; rT3 ← *rT3;
    rT3 ← rT3 &&& rMLo; rT3 ← rT3 >>> rH;
    rT2 ← rT2 ||| rT3;
    rT4 ← rDst + rIdx; *rT4 ← rT2
  ] else [
    rT2 ← rSrc + rIdx; rT2 ← *rT2; rT2 ← rT2 &&& rMHi;
    rT3 ← rIdx - rH; rT3 ← rSrc + rT3; rT3 ← *rT3;
    rT3 ← rT3 &&& rMHi; rT3 ← rT3 <<< rH;
    rT2 ← rT2 ||| rT3;
    rT4 ← rDst + rIdx; *rT4 ← rT2
  ];
  rIdx ← rIdx + rOne ]

/-- Setup instructions for one level pass: compute `mHi`, `mLo` in constant time and zero `rIdx`. -/
def levelSetup : Code .standard 20 := ram[
  rW ← rTwo * rH;
  rT1 ← rOne <<< rH; rT1 ← rT1 - rOne;
  rT2 ← rOne <<< rW; rT2 ← rT2 - rOne;
  rT3 ← rAllJ / rT2;
  rMHi ← rT1 * rT3;
  rMLo ← rMHi <<< rH;
  rIdx ← #0 ]

/-- Epilogue instructions for one level pass: swap `src`/`dst`, advance `h` and `s`. -/
def levelEpilogue : Code .standard 20 := ram[
  rSwap ← rSrc; rSrc ← rDst; rDst ← rSwap;
  rH ← rW;
  rS ← rS + rOne ]

/-- One complete level pass of `Transpose`. -/
def levelPass : Code .standard 20 :=
  levelSetup.seq ((Code.loop (Cond.lt rIdx rI) rowBody).seq levelEpilogue)

/-- Initialization prologue for `TransposeWRAM.code`. -/
def initCode : Code .standard 20 := ram[
  rOne ← #1; rTwo ← #2; rS ← #0; rH ← #1;
  rT1 ← rOne <<< rJ; rAllJ ← rT1 - rOne ]

/-- Complete `Cslib.WordRAM` program for `Transpose(M, 2^k)`. -/
def code : Code .standard 20 :=
  initCode.seq (Code.loop (Cond.lt rS rK) levelPass)

/-- Exact instruction bound for `TransposeWRAM.code`: `k * (17 * I + 18) + 8`. -/
def timeBound (I k : ℕ) : ℕ := k * (17 * I + 18) + 8

/-- One row iteration updates cell `dst + i` to `packRow (transposeStep I J h M i)` in `≤ 15`
Word-RAM instructions. -/
private theorem rowBody_exec {w I J h src dst : ℕ} (hh : 1 ≤ h) (hI : 2 * h ∣ I) (hJ : 2 * h ∣ J)
    (M : Fin I → Fin J → Bool) (y : Data 20) (i : ℕ) (hi : i < I)
    (hIdx : y.regs rIdx = i) (hrI : y.regs rI = I) (hrSrc : y.regs rSrc = src)
    (hrDst : y.regs rDst = dst) (hrH : y.regs rH = h) (hrW : y.regs rW = 2 * h)
    (hrOne : y.regs rOne = 1) (hrMHi : y.regs rMHi = periodicMask J h)
    (hrMLo : y.regs rMLo = periodicMask J h <<< h)
    (hsrc_mem : ∀ r : Fin I, y.mem (src + r.val) = packRow (M r))
    (hdst_fit : Fits w (dst + I)) (hsrc_fit : Fits w (src + I)) (hJ_fit : Fits w (2 ^ J)) :
    ∃ z, ExecWithin w rowBody y z 15 ∧
      z.mem = Function.update y.mem (dst + i) (packRow (transposeStep I J h M ⟨i, hi⟩)) ∧
      z.regs rIdx = i + 1 ∧
      ∀ reg : Fin 20, reg ≠ rIdx → reg ≠ rT1 → reg ≠ rT2 → reg ≠ rT3 → reg ≠ rT4 →
        z.regs reg = y.regs reg := by
  have h1 : Fits w 1 := hJ_fit.of_le (Nat.one_le_two_pow)
  have hmod_fit : Fits w (i % (2 * h)) :=
    (hsrc_fit.of_le (by omega : i ≤ src + I)).of_le (Nat.mod_le _ _)
  have hread_i : y.mem (src + i) = packRow (M ⟨i, hi⟩) := hsrc_mem ⟨i, hi⟩
  have hpack_lt : ∀ r : Fin I, packRow (M r) < 2 ^ J := fun r ↦ packRow_lt (M r)
  have hpack_fit : ∀ r : Fin I, Fits w (packRow (M r)) := fun r ↦
    hJ_fit.of_le (hpack_lt r).le
  have hmLo_lt : periodicMask J h <<< h < 2 ^ J := periodicMask_shiftLeft_lt hh hJ
  have hmHi_lt : periodicMask J h < 2 ^ J := periodicMask_lt hh hJ
  have hstep := packRow_transposeStep hh hI hJ M ⟨i, hi⟩
  dsimp only at hstep
  apply WP.exists_execWithin
  unfold rowBody
  by_cases hlt : i % (2 * h) < h
  · have hi' : i + h < I := by
      obtain ⟨q, rfl⟩ := hI
      have hq : i / (2 * h) < q := Nat.div_lt_of_lt_mul hi
      have hdm := Nat.div_add_mod i (2 * h)
      have hm : 2 * h * (i / (2 * h) + 1) ≤ 2 * h * q := Nat.mul_le_mul_left _ hq
      rw [mul_add, mul_one] at hm
      omega
    have hread_i' : y.mem (src + (i + h)) = packRow (M ⟨i + h, hi'⟩) := hsrc_mem ⟨i + h, hi'⟩
    have hand1_fit : Fits w (packRow (M ⟨i, hi⟩) &&& (periodicMask J h <<< h)) :=
      (hpack_fit ⟨i, hi⟩).of_le Nat.and_le_left
    have hand2_fit : Fits w (packRow (M ⟨i + h, hi'⟩) &&& (periodicMask J h <<< h)) :=
      (hpack_fit ⟨i + h, hi'⟩).of_le Nat.and_le_left
    have hsh_fit : Fits w ((packRow (M ⟨i + h, hi'⟩) &&& (periodicMask J h <<< h)) >>> h) :=
      hand2_fit.of_le (Nat.shiftRight_le _ _)
    have hor_eq : (packRow (M ⟨i, hi⟩) &&& (periodicMask J h <<< h)) |||
        ((packRow (M ⟨i + h, hi'⟩) &&& (periodicMask J h <<< h)) >>> h) =
        packRow (transposeStep I J h M ⟨i, hi⟩) := by
      rw [hstep]
      simp only [hlt, ↓reduceDIte]
    have hor_fit : Fits w ((packRow (M ⟨i, hi⟩) &&& (periodicMask J h <<< h)) |||
        ((packRow (M ⟨i + h, hi'⟩) &&& (periodicMask J h <<< h)) >>> h)) := by
      rw [hor_eq]; exact hJ_fit.of_le (packRow_lt _).le
    wram_exec * [hread_i, hread_i']
    wram_simp * [hor_eq]
    intro reg h0 h1 h2 h3 h4
    wram_simp
  · have hige : h ≤ i := le_trans (not_lt.mp hlt) (Nat.mod_le _ _)
    have hi' : i - h < I := by omega
    have hread_i' : y.mem (src + (i - h)) = packRow (M ⟨i - h, hi'⟩) := hsrc_mem ⟨i - h, hi'⟩
    have hand1_fit : Fits w (packRow (M ⟨i, hi⟩) &&& periodicMask J h) :=
      (hpack_fit ⟨i, hi⟩).of_le Nat.and_le_left
    have hand2_fit : Fits w (packRow (M ⟨i - h, hi'⟩) &&& periodicMask J h) :=
      (hpack_fit ⟨i - h, hi'⟩).of_le Nat.and_le_left
    have hsh_le : (packRow (M ⟨i - h, hi'⟩) &&& periodicMask J h) <<< h ≤
        periodicMask J h <<< h := by
      simp only [Nat.shiftLeft_eq]
      exact Nat.mul_le_mul_right _ Nat.and_le_right
    have hsh_fit : Fits w ((packRow (M ⟨i - h, hi'⟩) &&& periodicMask J h) <<< h) :=
      hJ_fit.of_le (le_trans hsh_le hmLo_lt.le)
    have hor_eq : (packRow (M ⟨i, hi⟩) &&& periodicMask J h) |||
        ((packRow (M ⟨i - h, hi'⟩) &&& periodicMask J h) <<< h) =
        packRow (transposeStep I J h M ⟨i, hi⟩) := by
      rw [hstep]
      simp only [hlt, ↓reduceDIte]
    have hor_fit : Fits w ((packRow (M ⟨i, hi⟩) &&& periodicMask J h) |||
        ((packRow (M ⟨i - h, hi'⟩) &&& periodicMask J h) <<< h)) := by
      rw [hor_eq]; exact hJ_fit.of_le (packRow_lt _).le
    wram_exec * [hread_i, hread_i']
    wram_simp * [hor_eq]
    intro reg h0 h1 h2 h3 h4
    wram_simp

/-- One level pass computes `transposeStep I J h M` across all `I` rows into `dst` and swaps
`src` and `dst`, in `≤ 17 * I + 16` Word-RAM instructions. -/
private theorem levelPass_exec {w I J k s src dst : ℕ}
    (hJ_pos : 0 < J) (hs : s < k) (hI : 2 ^ k ∣ I) (hJ : 2 ^ k ∣ J)
    (M : Fin I → Fin J → Bool) (x : Data 20)
    (hrI : x.regs rI = I) (hrJ : x.regs rJ = J) (hrK : x.regs rK = k)
    (hrSrc : x.regs rSrc = src) (hrDst : x.regs rDst = dst)
    (hrOne : x.regs rOne = 1) (hrTwo : x.regs rTwo = 2)
    (hrS : x.regs rS = s) (hrH : x.regs rH = 2 ^ s) (hrAllJ : x.regs rAllJ = 2 ^ J - 1)
    (hsrc_mem : ∀ r : Fin I, x.mem (src + r.val) = packRow (M r))
    (hdisj : src + I ≤ dst ∨ dst + I ≤ src)
    (hsrc_fit : Fits w (src + I)) (hdst_fit : Fits w (dst + I))
    (hJ_fit : Fits w (2 ^ J)) (hk_fit : Fits w k) :
    ∃ y, ExecWithin w levelPass x y (17 * I + 16) ∧
      (∀ r : Fin I, y.mem (dst + r.val) = packRow (transposeStep I J (2 ^ s) M r)) ∧
      (∀ a, ¬ (dst ≤ a ∧ a < dst + I) → y.mem a = x.mem a) ∧
      y.regs rI = I ∧ y.regs rJ = J ∧ y.regs rK = k ∧
      y.regs rSrc = dst ∧ y.regs rDst = src ∧
      y.regs rOne = 1 ∧ y.regs rTwo = 2 ∧
      y.regs rS = s + 1 ∧ y.regs rH = 2 ^ (s + 1) ∧ y.regs rAllJ = 2 ^ J - 1 := by
  set h := 2 ^ s
  have hh : 1 ≤ h := Nat.one_le_two_pow
  have h2s1_le : s + 1 ≤ k := hs
  have h2h_eq : 2 * h = 2 ^ (s + 1) := by dsimp only [h]; rw [pow_succ, mul_comm]
  have hI' : 2 * h ∣ I := h2h_eq ▸ dvd_trans (Nat.pow_dvd_pow 2 h2s1_le) hI
  have hJ' : 2 * h ∣ J := h2h_eq ▸ dvd_trans (Nat.pow_dvd_pow 2 h2s1_le) hJ
  have h2h_le_J : 2 * h ≤ J := by
    obtain ⟨q, hq⟩ := hJ'
    have hq0 : q ≠ 0 := by intro h0; subst h0; omega
    exact hq ▸ Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hq0)
  have h1shH_fit : Fits w (1 <<< h) := by
    rw [Nat.shiftLeft_eq, one_mul]
    exact hJ_fit.of_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h1shW_fit : Fits w (1 <<< (2 * h)) := by
    rw [Nat.shiftLeft_eq, one_mul]
    exact hJ_fit.of_le (Nat.pow_le_pow_right (by norm_num) h2h_le_J)
  have hW_fit : Fits w (2 * h) :=
    h1shW_fit.of_le (by rw [Nat.shiftLeft_eq, one_mul]; exact (Nat.lt_two_pow_self).le)
  have ht1_fit : Fits w ((1 <<< h) - 1) := h1shH_fit.of_le (Nat.sub_le _ _)
  have ht2_fit : Fits w ((1 <<< (2 * h)) - 1) := h1shW_fit.of_le (Nat.sub_le _ _)
  have ht3_fit : Fits w ((2 ^ J - 1) / ((1 <<< (2 * h)) - 1)) :=
    (hJ_fit.of_le (Nat.sub_le _ _)).of_le (Nat.div_le_self _ _)
  have hmHi_eq : ((1 <<< h) - 1) * ((2 ^ J - 1) / ((1 <<< (2 * h)) - 1)) = periodicMask J h := by
    unfold periodicMask
    simp only [Nat.shiftLeft_eq, one_mul]
  have hmHi_fit : Fits w (periodicMask J h) := hJ_fit.of_le (periodicMask_lt hh hJ').le
  have hmLo_fit : Fits w (periodicMask J h <<< h) :=
    hJ_fit.of_le (periodicMask_shiftLeft_lt hh hJ').le
  have hmHi_fit' : Fits w (((1 <<< h) - 1) * ((2 ^ J - 1) / ((1 <<< (2 * h)) - 1))) :=
    hmHi_eq.symm ▸ hmHi_fit
  have hmLo_fit' : Fits w ((((1 <<< h) - 1) * ((2 ^ J - 1) / ((1 <<< (2 * h)) - 1))) <<< h) :=
    hmHi_eq.symm ▸ hmLo_fit
  have hsetup : ∃ x₁, ExecWithin w levelSetup x x₁ 9 ∧
      x₁.mem = x.mem ∧
      x₁.regs rI = I ∧ x₁.regs rJ = J ∧ x₁.regs rK = k ∧
      x₁.regs rSrc = src ∧ x₁.regs rDst = dst ∧
      x₁.regs rOne = 1 ∧ x₁.regs rTwo = 2 ∧
      x₁.regs rS = s ∧ x₁.regs rH = h ∧ x₁.regs rW = 2 * h ∧
      x₁.regs rAllJ = 2 ^ J - 1 ∧
      x₁.regs rMHi = periodicMask J h ∧ x₁.regs rMLo = periodicMask J h <<< h ∧
      x₁.regs rIdx = 0 := by
    apply WP.exists_execWithin
    unfold levelSetup
    wram_exec *
    wram_simp * [hmHi_eq]
  obtain ⟨x₁, hsetup_exec, hx₁_mem, hx₁_I, hx₁_J, hx₁_K, hx₁_src, hx₁_dst, hx₁_one, hx₁_two,
    hx₁_s, hx₁_h, hx₁_w, hx₁_allJ, hx₁_mHi, hx₁_mLo, hx₁_idx⟩ := hsetup
  -- Inner loop over i = 0 .. I - 1
  let P (j : ℕ) (y : Data 20) : Prop :=
    y.regs rI = I ∧ y.regs rJ = J ∧ y.regs rK = k ∧
    y.regs rSrc = src ∧ y.regs rDst = dst ∧
    y.regs rOne = 1 ∧ y.regs rTwo = 2 ∧
    y.regs rS = s ∧ y.regs rH = h ∧ y.regs rW = 2 * h ∧
    y.regs rAllJ = 2 ^ J - 1 ∧
    y.regs rMHi = periodicMask J h ∧ y.regs rMLo = periodicMask J h <<< h ∧
    (∀ i < j, ∀ hi : i < I, y.mem (dst + i) = packRow (transposeStep I J h M ⟨i, hi⟩)) ∧
    (∀ a, ¬ (dst ≤ a ∧ a < dst + j) → y.mem a = x.mem a)
  have hloop_body : ∀ y : Data 20, P (y.regs rIdx) y → y.regs rIdx < I →
      ∃ z, ExecWithin w rowBody y z 15 ∧ P (y.regs rIdx + 1) z ∧ z.regs rIdx = y.regs rIdx + 1 := by
    intro y hy hi
    obtain ⟨hyI, hyJ, hyK, hySrc, hyDst, hyOne, hyTwo, hyS, hyH, hyW, hyAllJ, hyMHi, hyMLo,
      hyPref, hyFrame⟩ := hy
    have hySrcMem : ∀ r : Fin I, y.mem (src + r.val) = packRow (M r) := fun r ↦ by
      rw [hyFrame (src + r.val) (by rcases hdisj with hd | hd <;> omega)]
      exact hsrc_mem r
    obtain ⟨z, hz_exec, hz_mem, hz_idx, hz_regs⟩ := rowBody_exec hh hI' hJ' M y (y.regs rIdx) hi
      rfl hyI hySrc hyDst hyH hyW hyOne hyMHi hyMLo hySrcMem hdst_fit hsrc_fit hJ_fit
    refine ⟨z, hz_exec, ?_, hz_idx⟩
    have hreg : ∀ reg : Fin 20, reg ≠ rIdx → reg ≠ rT1 → reg ≠ rT2 → reg ≠ rT3 → reg ≠ rT4 →
        z.regs reg = y.regs reg := hz_regs
    refine ⟨(hreg rI (by decide) (by decide) (by decide) (by decide) (by decide)).trans hyI,
      (hreg rJ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hyJ,
      (hreg rK (by decide) (by decide) (by decide) (by decide) (by decide)).trans hyK,
      (hreg rSrc (by decide) (by decide) (by decide) (by decide) (by decide)).trans hySrc,
      (hreg rDst (by decide) (by decide) (by decide) (by decide) (by decide)).trans hyDst,
      (hreg rOne (by decide) (by decide) (by decide) (by decide) (by decide)).trans hyOne,
      (hreg rTwo (by decide) (by decide) (by decide) (by decide) (by decide)).trans hyTwo,
      (hreg rS (by decide) (by decide) (by decide) (by decide) (by decide)).trans hyS,
      (hreg rH (by decide) (by decide) (by decide) (by decide) (by decide)).trans hyH,
      (hreg rW (by decide) (by decide) (by decide) (by decide) (by decide)).trans hyW,
      (hreg rAllJ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hyAllJ,
      (hreg rMHi (by decide) (by decide) (by decide) (by decide) (by decide)).trans hyMHi,
      (hreg rMLo (by decide) (by decide) (by decide) (by decide) (by decide)).trans hyMLo,
      ?_, ?_⟩
    · intro i' hi' hi'I
      rw [hz_mem]
      by_cases heq : i' = y.regs rIdx
      · subst heq; exact Function.update_self _ _ _
      · rw [Function.update_of_ne (by omega)]; exact hyPref i' (by omega) hi'I
    · intro a ha
      rw [hz_mem, Function.update_of_ne (by omega)]
      exact hyFrame a (by omega)
  have hx₁_P : P (x₁.regs rIdx) x₁ := by
    rw [hx₁_idx]
    exact ⟨hx₁_I, hx₁_J, hx₁_K, hx₁_src, hx₁_dst, hx₁_one, hx₁_two, hx₁_s, hx₁_h, hx₁_w,
      hx₁_allJ, hx₁_mHi, hx₁_mLo, fun i hi _ ↦ absurd hi (Nat.not_lt_zero i),
      fun a _ ↦ hx₁_mem ▸ rfl⟩
  obtain ⟨x₂, hloop_exec, hx₂_P, _⟩ := ExecWithin.loop_count P
    (fun y hy ↦ hy.1) hloop_body (by omega) hx₁_P
  obtain ⟨hx₂_I, hx₂_J, hx₂_K, hx₂_src, hx₂_dst, hx₂_one, hx₂_two, hx₂_s, hx₂_h, hx₂_w,
    hx₂_allJ, _, _, hx₂_pref, hx₂_frame⟩ := hx₂_P
  have hs1_fit : Fits w (s + 1) := hk_fit.of_le hs
  have hepi : ∃ y, ExecWithin w levelEpilogue x₂ y 5 ∧
      y.mem = x₂.mem ∧
      y.regs rI = I ∧ y.regs rJ = J ∧ y.regs rK = k ∧
      y.regs rSrc = dst ∧ y.regs rDst = src ∧
      y.regs rOne = 1 ∧ y.regs rTwo = 2 ∧
      y.regs rS = s + 1 ∧ y.regs rH = 2 ^ (s + 1) ∧ y.regs rAllJ = 2 ^ J - 1 := by
    apply WP.exists_execWithin
    unfold levelEpilogue
    wram_exec *
    wram_simp * [h2h_eq]
  obtain ⟨y, hepi_exec, hy_mem, hy_regs⟩ := hepi
  have hcomb : ExecWithin w levelPass x y (17 * I + 16) := by
    have hseq := hsetup_exec.seq (hloop_exec.seq hepi_exec)
    have hstep_le : 9 + (((I - x₁.regs rIdx) * (15 + 2) + 2) + 5) ≤ 17 * I + 16 := by
      rw [hx₁_idx, Nat.sub_zero]; omega
    exact hseq.mono hstep_le
  refine ⟨y, hcomb, fun r ↦ ?_, fun a ha ↦ ?_, hy_regs⟩
  · rw [hy_mem]; exact hx₂_pref r.val r.isLt r.isLt
  · rw [hy_mem]; exact hx₂_frame a ha

/-- **Main `Cslib.WordRAM` execution theorem for `Transpose` (`TransposeWRAM.code`)**:
On any `I × J` bit matrix `M` stored as `I` words of `J` bits (`J > 0`, `2^k ∣ I`, `2^k ∣ J`,
`2^J < 2^w`, with `I`-word scratch adjacent at `base + I`), `TransposeWRAM.code` computes
`transposeRec I J k M` in `≤ k * (17 * I + 18) + 8` Word-RAM instructions. -/
theorem exec {w base I J k : ℕ} (hJ_pos : 0 < J) (hI : 2 ^ k ∣ I) (hJ : 2 ^ k ∣ J)
    (M : Fin I → Fin J → Bool) (x : Data 20)
    (hrI : x.regs rI = I) (hrJ : x.regs rJ = J) (hrK : x.regs rK = k)
    (hrSrc : x.regs rSrc = base) (hrDst : x.regs rDst = base + I)
    (hmem : ∀ r : Fin I, x.mem (base + r.val) = packRow (M r))
    (hfit_mem : Fits w (base + 2 * I)) (hfit_J : Fits w (2 ^ J)) (hfit_2 : Fits w 2) :
    ∃ y, ExecWithin w code x y (timeBound I k) ∧
      (y.regs rSrc = base ∨ y.regs rSrc = base + I) ∧
      (∀ r : Fin I, y.mem (y.regs rSrc + r.val) = packRow (transposeRec I J k M r)) ∧
      (∀ a, ¬ (base ≤ a ∧ a < base + 2 * I) → y.mem a = x.mem a) := by
  have h1 : Fits w 1 := hfit_2.of_le (by norm_num)
  have hk_le_J : k ≤ J := by
    obtain ⟨q, hq⟩ := hJ
    have hq0 : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; omega
    have hpow_le : 2 ^ k ≤ J := hq ▸ Nat.le_mul_of_pos_right _ hq0
    exact le_trans (Nat.lt_two_pow_self.le) hpow_le
  have hk_fit : Fits w k := hfit_J.of_le (le_trans (Nat.lt_two_pow_self.le)
    (Nat.pow_le_pow_right (by norm_num) hk_le_J))
  have h1shJ_fit : Fits w (1 <<< J) := by rwa [Nat.shiftLeft_eq, one_mul]
  have hallJ_fit : Fits w ((1 <<< J) - 1) := h1shJ_fit.of_le (Nat.sub_le _ _)
  have hinit : ∃ x₀, ExecWithin w initCode x x₀ 6 ∧
      x₀.mem = x.mem ∧
      x₀.regs rI = I ∧ x₀.regs rJ = J ∧ x₀.regs rK = k ∧
      x₀.regs rSrc = base ∧ x₀.regs rDst = base + I ∧
      x₀.regs rOne = 1 ∧ x₀.regs rTwo = 2 ∧
      x₀.regs rS = 0 ∧ x₀.regs rH = 1 ∧ x₀.regs rAllJ = 2 ^ J - 1 := by
    apply WP.exists_execWithin
    unfold initCode
    wram_exec *
    wram_simp * [Nat.shiftLeft_eq, one_mul]
  obtain ⟨x₀, hinit_exec, hx₀_mem, hx₀_I, hx₀_J, hx₀_K, hx₀_src, hx₀_dst, hx₀_one, hx₀_two,
    hx₀_s, hx₀_h, hx₀_allJ⟩ := hinit
  let P (s : ℕ) (y : Data 20) : Prop :=
    y.regs rI = I ∧ y.regs rJ = J ∧ y.regs rK = k ∧
    ((y.regs rSrc = base ∧ y.regs rDst = base + I) ∨
      (y.regs rSrc = base + I ∧ y.regs rDst = base)) ∧
    y.regs rOne = 1 ∧ y.regs rTwo = 2 ∧
    y.regs rH = 2 ^ s ∧ y.regs rAllJ = 2 ^ J - 1 ∧
    (∀ r : Fin I, y.mem (y.regs rSrc + r.val) = packRow (transposeRec I J s M r)) ∧
    (∀ a, ¬ (base ≤ a ∧ a < base + 2 * I) → y.mem a = x.mem a)
  have hbody : ∀ y : Data 20, P (y.regs rS) y → y.regs rS < k →
      ∃ z, ExecWithin w levelPass y z (17 * I + 16) ∧ P (y.regs rS + 1) z ∧
        z.regs rS = y.regs rS + 1 := by
    intro y hy hs
    obtain ⟨hyI, hyJ, hyK, hyPtrs, hyOne, hyTwo, hyH, hyAllJ, hyMem, hyFrame⟩ := hy
    have hdisj : y.regs rSrc + I ≤ y.regs rDst ∨ y.regs rDst + I ≤ y.regs rSrc := by
      rcases hyPtrs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hsrc_fit : Fits w (y.regs rSrc + I) := hfit_mem.of_le (by
      rcases hyPtrs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega)
    have hdst_fit : Fits w (y.regs rDst + I) := hfit_mem.of_le (by
      rcases hyPtrs with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega)
    obtain ⟨z, hz_exec, hz_mem, hz_frame, hzI, hzJ, hzK, hzSrc, hzDst, hzOne, hzTwo,
      hzS, hzH, hzAllJ⟩ := levelPass_exec hJ_pos hs hI hJ (transposeRec I J (y.regs rS) M) y
      hyI hyJ hyK rfl rfl hyOne hyTwo rfl hyH hyAllJ hyMem hdisj hsrc_fit hdst_fit hfit_J hk_fit
    refine ⟨z, hz_exec, ⟨hzI, hzJ, hzK, ?_, hzOne, hzTwo, hzH, hzAllJ, ?_, ?_⟩, hzS⟩
    · rw [hzSrc, hzDst]; exact hyPtrs.symm.imp And.symm And.symm
    · intro r; rw [hzSrc]; exact hz_mem r
    · intro a ha
      have hnot_dst : ¬ (y.regs rDst ≤ a ∧ a < y.regs rDst + I) := by
        rcases hyPtrs with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
      exact (hz_frame a hnot_dst).trans (hyFrame a ha)
  have hx₀_P : P (x₀.regs rS) x₀ := by
    rw [hx₀_s]
    refine ⟨hx₀_I, hx₀_J, hx₀_K, Or.inl ⟨hx₀_src, hx₀_dst⟩, hx₀_one, hx₀_two,
      by simpa using hx₀_h, hx₀_allJ, fun r ↦ ?_, fun a _ ↦ hx₀_mem ▸ rfl⟩
    rw [hx₀_src, hx₀_mem]; exact hmem r
  obtain ⟨y, hloop_exec, hy_P, _⟩ := ExecWithin.loop_count P
    (fun y hy ↦ hy.2.2.1) hbody (by omega) hx₀_P
  have hcomb : ExecWithin w code x y (timeBound I k) := by
    have hseq := hinit_exec.seq hloop_exec
    have hle : 6 + ((k - x₀.regs rS) * (17 * I + 16 + 2) + 2) ≤ timeBound I k := by
      rw [hx₀_s, timeBound, Nat.sub_zero]
      have h18 : 17 * I + 16 + 2 = 17 * I + 18 := by omega
      rw [h18]; omega
    exact hseq.mono hle
  obtain ⟨_, _, _, hyPtrs, _, _, _, _, hyMem, hyFrame⟩ := hy_P
  exact ⟨y, hcomb, hyPtrs.imp And.left And.left, hyMem, hyFrame⟩

end TransposeWRAM

/-! ### Claims 3.7 & 3.8: Verified Word-RAM Runtime Bounds for `Transpose` -/

/-- **Claim 3.7 (Section 3, L653–655)**:
For a `t × t` square bit matrix `M` with `t = 2^k` and `2^t < 2^w`, the Word-RAM procedure
`Transpose(M, t)` computes the exact matrix transpose `Mᵀ` in at most `k * (17 * t + 18) + 8`
(`= O(t log t)`) Word-RAM instructions. -/
theorem claim_transpose_square_time {w base k : ℕ} (M : Fin (2 ^ k) → Fin (2 ^ k) → Bool)
    (x : Data 20)
    (hrI : x.regs TransposeWRAM.rI = 2 ^ k) (hrJ : x.regs TransposeWRAM.rJ = 2 ^ k)
    (hrK : x.regs TransposeWRAM.rK = k)
    (hrSrc : x.regs TransposeWRAM.rSrc = base) (hrDst : x.regs TransposeWRAM.rDst = base + 2 ^ k)
    (hmem : ∀ r : Fin (2 ^ k), x.mem (base + r.val) = packRow (M r))
    (hfit_mem : Fits w (base + 2 * 2 ^ k)) (hfit_t : Fits w (2 ^ (2 ^ k))) (hfit_2 : Fits w 2) :
    ∃ y, ExecWithin w TransposeWRAM.code x y (k * (17 * 2 ^ k + 18) + 8) ∧
      (∀ r : Fin (2 ^ k), y.mem (y.regs TransposeWRAM.rSrc + r.val) =
        packRow (fun j : Fin (2 ^ k) ↦ M j r)) := by
  obtain ⟨y, hexec, _, hymem, _⟩ := TransposeWRAM.exec (Nat.two_pow_pos k) dvd_rfl dvd_rfl M x
    hrI hrJ hrK hrSrc hrDst hmem hfit_mem hfit_t hfit_2
  refine ⟨y, hexec, fun r ↦ ?_⟩
  rw [hymem r]
  congr 1
  funext j
  rw [transposeRec_correct dvd_rfl dvd_rfl]
  have h1 : r.val / 2 ^ k * 2 ^ k + j.val % 2 ^ k = j.val := by
    rw [Nat.div_eq_of_lt r.isLt, zero_mul, zero_add, Nat.mod_eq_of_lt j.isLt]
  have h2 : j.val / 2 ^ k * 2 ^ k + r.val % 2 ^ k = r.val := by
    rw [Nat.div_eq_of_lt j.isLt, zero_mul, zero_add, Nat.mod_eq_of_lt r.isLt]
  congr 1 <;> (ext; dsimp only; assumption)

/-- **Claim 3.8 (Section 3, L670–672)**:
For a `d × t` rectangular bit matrix `M` with `d = 2^a ≤ t = 2^c` and `2^t < 2^w`,
`Transpose(M, d)` transposes each `d × d` block in at most `a * (17 * d + 18) + 8`
(`= O(d log d) ≤ O(d log t)`) Word-RAM instructions. -/
theorem claim_transpose_rect_time {w base a c : ℕ} (hac : a ≤ c)
    (M : Fin (2 ^ a) → Fin (2 ^ c) → Bool) (x : Data 20)
    (hrI : x.regs TransposeWRAM.rI = 2 ^ a) (hrJ : x.regs TransposeWRAM.rJ = 2 ^ c)
    (hrK : x.regs TransposeWRAM.rK = a)
    (hrSrc : x.regs TransposeWRAM.rSrc = base) (hrDst : x.regs TransposeWRAM.rDst = base + 2 ^ a)
    (hmem : ∀ r : Fin (2 ^ a), x.mem (base + r.val) = packRow (M r))
    (hfit_mem : Fits w (base + 2 * 2 ^ a)) (hfit_t : Fits w (2 ^ (2 ^ c))) (hfit_2 : Fits w 2) :
    ∃ y, ExecWithin w TransposeWRAM.code x y (a * (17 * 2 ^ a + 18) + 8) ∧
      (∀ r : Fin (2 ^ a), y.mem (y.regs TransposeWRAM.rSrc + r.val) =
        packRow (transposeRec (2 ^ a) (2 ^ c) a M r)) := by
  obtain ⟨y, hexec, _, hymem, _⟩ := TransposeWRAM.exec (Nat.two_pow_pos c) dvd_rfl
    (Nat.pow_dvd_pow 2 hac) M x hrI hrJ hrK hrSrc hrDst hmem hfit_mem hfit_t hfit_2
  exact ⟨y, hexec, hymem⟩

end Papers.arxiv_2505_08957

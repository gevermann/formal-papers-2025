module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory D. Kahanamoku-Meyer, John Blue,
   Thiago Bergamaschi, Craig Gidney, Isaac L. Chuang, "A log-depth in-place quantum Fourier
   transform that rarely needs ancillas", arXiv:2505.00701, https://arxiv.org/abs/2505.00701.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00701.LayeredCircuit
public import Papers.arxiv_2505_00701.OptimisticCircuits

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2505_00701.CommutationLemma

/-!
# Linear-Depth Blocked Approximate QFT (Appendix C, Algorithm 3 & Lemma 4)

Formalization of Algorithm 3 (`alg:aqft`, lines 926–940) and Lemma 4 (`lem:aqft-error`,
lines 943–1005) of `arXiv:2505.00701`.

An `n`-qubit register is partitioned into `B = ⌈n / m⌉` contiguous blocks of size `m` (with the
final block having size `n - (B - 1) * m ∈ [1, m]`). Algorithm 3 iterates `i = 0, ..., B - 1`,
applying `qftBitRev` on block `i` followed by `blockPhaseRot` between blocks `i` and `i + 1`.

## Main definitions

* `Papers.arxiv_2505_00701.numBlocks`, `blockOffset`, `blockSize`, `blockSliceEmb`,
  `adjPairEmb`: contiguous `m`-qubit block decomposition of `Fin n`.
* `Papers.arxiv_2505_00701.blockQftUnitary`, `blockPhaseUnitary`: local QFT and
  adjacent-block phase rotation unitaries embedded in `Fin n → Bool`.
* `Papers.arxiv_2505_00701.linearApproxQftUnitary`: the unitary `QFT'` induced by Algorithm 3
  (`alg:aqft`).

## Main results

* `Papers.arxiv_2505_00701.linearApproxQft_frobenius_sq_sharp`: sharper bound
  `frobeniusErrorSq (qftBitRev n) (linearApproxQftUnitary n m) ≤ (4π² / 3) · (B / 2^m)²`.
* `Papers.arxiv_2505_00701.linearApproxQft_frobenius_error`: Lemma 4 (`lem:aqft-error`),
  `frobeniusErrorSq (qftBitRev n) (linearApproxQftUnitary n m) ≤ (4π² / 3) · ⌈n / m⌉ / 2^m`
  for all `n ≥ 1`, `m ≥ 1`.
-/

public section

namespace Papers.arxiv_2505_00701

open Matrix Finset Cslib.Quantum
open scoped Real

/-! ### Contiguous Block Partition of `Fin n` -/

section BlockPartition

/-- Number of blocks `⌈n / m⌉` needed to partition `n` qubits into blocks of size `m`. -/
@[expose] def numBlocks (n m : ℕ) : ℕ :=
  (n + m - 1) / m

/-- Explicit division formula for `numBlocks`. -/
theorem numBlocks_eq_div (n m : ℕ) : numBlocks n m = (n + m - 1) / m := by rfl

/-- Start wire index of block `i` in `Fin n`. -/
@[expose] def blockOffset (n m i : ℕ) : ℕ :=
  min (i * m) n

/-- Explicit formula for `blockOffset`. -/
theorem blockOffset_eq_min (n m i : ℕ) : blockOffset n m i = min (i * m) n := by rfl

/-- Number of qubits in block `i` (`m` for all interior blocks, and `n - (B - 1) * m ∈ [1, m]`
for the last block when `n ≥ 1, m ≥ 1`). -/
@[expose] def blockSize (n m i : ℕ) : ℕ :=
  min ((i + 1) * m) n - min (i * m) n

/-- Explicit formula for `blockSize`. -/
theorem blockSize_eq_sub (n m i : ℕ) :
    blockSize n m i = min ((i + 1) * m) n - min (i * m) n := by rfl

theorem numBlocks_eq_ceil {n m : ℕ} (hm : 1 ≤ m) :
    (numBlocks n m : ℝ) = (Nat.ceil ((n : ℝ) / (m : ℝ)) : ℝ) := by
  congr 1
  unfold numBlocks
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  by_cases hn : n = 0
  · subst hn
    have h0 : (0 + m - 1) / m = 0 := Nat.div_eq_of_lt (by omega)
    rw [h0]; simp
  · have hpos : 1 ≤ (n + m - 1) / m := by
      rw [Nat.le_div_iff_mul_le hm0]; omega
    symm
    rw [Nat.ceil_eq_iff (by omega)]
    constructor
    · rw [Nat.cast_sub hpos, Nat.cast_one, lt_div_iff₀ hmR]
      have h3 : ((n + m - 1) / m - 1) * m < n := by
        have hle := Nat.div_mul_le_self (n + m - 1) m
        rw [Nat.sub_mul, one_mul]
        omega
      have h3' : ((((n + m - 1) / m : ℕ) : ℝ) - 1) * (m : ℝ) < (n : ℝ) := by
        have hsub : (((n + m - 1) / m - 1 : ℕ) : ℝ) = (((n + m - 1) / m : ℕ) : ℝ) - 1 := by
          rw [Nat.cast_sub hpos, Nat.cast_one]
        rw [← hsub]
        exact_mod_cast h3
      exact h3'
    · rw [div_le_iff₀ hmR]
      have hle : n ≤ ((n + m - 1) / m) * m := by
        have hmod := Nat.div_add_mod (n + m - 1) m
        have hlt := Nat.mod_lt (n + m - 1) hm0
        have hcomm : ((n + m - 1) / m) * m = m * ((n + m - 1) / m) := mul_comm _ _
        omega
      exact_mod_cast hle

theorem blockOffset_add_blockSize (n m i : ℕ) :
    blockOffset n m i + blockSize n m i = blockOffset n m (i + 1) := by
  unfold blockOffset blockSize
  have hle : min (i * m) n ≤ min ((i + 1) * m) n := by
    refine min_le_min ?_ le_rfl
    nlinarith
  omega

theorem blockOffset_le (n m i : ℕ) : blockOffset n m i ≤ n :=
  min_le_right _ _

theorem blockOffset_add_blockSize_le (n m i : ℕ) :
    blockOffset n m i + blockSize n m i ≤ n := by
  rw [blockOffset_add_blockSize]
  exact blockOffset_le n m (i + 1)

theorem blockOffset_numBlocks {n m : ℕ} (hm : 1 ≤ m) :
    blockOffset n m (numBlocks n m) = n := by
  unfold blockOffset numBlocks
  refine min_eq_right ?_
  have hm0 : 0 < m := by omega
  have hmod := Nat.div_add_mod (n + m - 1) m
  have hlt := Nat.mod_lt (n + m - 1) hm0
  have hcomm : ((n + m - 1) / m) * m = m * ((n + m - 1) / m) := mul_comm _ _
  omega

theorem blockSize_eq_of_lt_pred {n m i : ℕ} (hm : 1 ≤ m) (hi : i + 1 < numBlocks n m) :
    blockSize n m i = m := by
  unfold blockSize
  have hlt : (i + 1) * m < n := by
    unfold numBlocks at hi
    have hm0 : 0 < m := by omega
    have h1 : i + 2 ≤ (n + m - 1) / m := hi
    have h2 : (i + 2) * m ≤ n + m - 1 := by
      have := Nat.mul_le_mul_right m h1
      exact this.trans (Nat.div_mul_le_self _ _)
    have hmul : (i + 2) * m = (i + 1) * m + m := by ring
    omega
  have h1 : min ((i + 1) * m) n = (i + 1) * m := min_eq_left hlt.le
  have h2 : min (i * m) n = i * m := min_eq_left (by nlinarith)
  rw [h1, h2]
  have : (i + 1) * m = i * m + m := by ring
  omega

theorem blockSize_pos {n m i : ℕ} (hm : 1 ≤ m) (hi : i < numBlocks n m) :
    1 ≤ blockSize n m i := by
  unfold blockSize
  have hlt : i * m < n := by
    unfold numBlocks at hi
    have hm0 : 0 < m := by omega
    have h1 : i + 1 ≤ (n + m - 1) / m := hi
    have h2 : (i + 1) * m ≤ n + m - 1 :=
      (Nat.mul_le_mul_right m h1).trans (Nat.div_mul_le_self _ _)
    have hmul : (i + 1) * m = i * m + m := by ring
    omega
  have h2 : min (i * m) n = i * m := min_eq_left hlt.le
  rw [h2]
  have h3 : i * m + 1 ≤ (i + 1) * m := by nlinarith
  have h4 : i * m + 1 ≤ n := by omega
  have h5 : i * m + 1 ≤ min ((i + 1) * m) n := le_min h3 h4
  omega

theorem blockSize_le (n m i : ℕ) : blockSize n m i ≤ m := by
  unfold blockSize
  have h1 : min ((i + 1) * m) n ≤ min (i * m) n + m := by
    by_cases h : i * m ≤ n
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (by rw [add_mul, one_mul])
    · rw [min_eq_right (le_of_not_ge h)]
      exact (min_le_right _ _).trans (Nat.le_add_right _ _)
  omega

/-- Wire embedding of block `i` (`blockSize n m i` qubits) into `Fin n`. -/
@[expose] def blockSliceEmb (n m i : ℕ) : Fin (blockSize n m i) ↪ Fin n :=
  blockEmb (blockOffset n m i) (blockOffset_add_blockSize_le n m i)

/-- Wire index of `blockSliceEmb n m i`. -/
theorem blockSliceEmb_val (n m i : ℕ) (j : Fin (blockSize n m i)) :
    (blockSliceEmb n m i j : ℕ) = blockOffset n m i + j.val := by
  simp [blockSliceEmb, blockEmb_apply_val, Nat.add_comm]

/-- Combined size of adjacent blocks `i` and `i + 1`. -/
@[expose] def adjPairSize (n m i : ℕ) : ℕ :=
  blockSize n m i + blockSize n m (i + 1)

/-- Explicit sum formula for `adjPairSize`. -/
theorem adjPairSize_eq_add (n m i : ℕ) :
    adjPairSize n m i = blockSize n m i + blockSize n m (i + 1) := by rfl

theorem blockOffset_add_adjPairSize_le (n m i : ℕ) :
    blockOffset n m i + adjPairSize n m i ≤ n := by
  unfold adjPairSize
  rw [← add_assoc, blockOffset_add_blockSize, blockOffset_add_blockSize]
  exact blockOffset_le n m (i + 2)

/-- Wire embedding of adjacent blocks `(i, i + 1)` into `Fin n`. -/
@[expose] def adjPairEmb (n m i : ℕ) : Fin (adjPairSize n m i) ↪ Fin n :=
  blockEmb (blockOffset n m i) (blockOffset_add_adjPairSize_le n m i)

/-- Wire index of `adjPairEmb n m i`. -/
theorem adjPairEmb_val (n m i : ℕ) (j : Fin (adjPairSize n m i)) :
    (adjPairEmb n m i j : ℕ) = blockOffset n m i + j.val := by
  simp [adjPairEmb, blockEmb_apply_val, Nat.add_comm]

/-- Distinct blocks have disjoint wire embeddings. -/
theorem blockSliceEmb_disjoint {n m i j : ℕ} (hij : i ≠ j)
    (a : Fin (blockSize n m i)) (b : Fin (blockSize n m j)) :
    blockSliceEmb n m i a ≠ blockSliceEmb n m j b := by
  intro heq
  have hv := congrArg Fin.val heq
  simp only [blockSliceEmb, blockEmb_apply_val] at hv
  have ha := a.isLt
  have hb := b.isLt
  have hmono : ∀ u v : ℕ, u < v → blockOffset n m (u + 1) ≤ blockOffset n m v := fun u v huv => by
    unfold blockOffset
    exact min_le_min (Nat.mul_le_mul_right m huv) le_rfl
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h1 := blockOffset_add_blockSize n m i
    have h2 := hmono i j hlt
    omega
  · have h1 := blockOffset_add_blockSize n m j
    have h2 := hmono j i hgt
    omega

/-- Local `qftBitRev` unitary on block `i`, embedded into `n` qubits. -/
@[expose] noncomputable def blockQftUnitary (n m i : ℕ) : unitaryGroup (Fin n → Bool) ℂ :=
  place (blockSliceEmb n m i) (qftBitRev (blockSize n m i))

/-- Characterization of `blockQftUnitary` via `place`. -/
theorem blockQftUnitary_eq_place (n m i : ℕ) :
    blockQftUnitary n m i = place (blockSliceEmb n m i) (qftBitRev (blockSize n m i)) := by rfl

/-- Adjacent-block phase rotation `blockPhaseRot` between blocks `i` and `i + 1`, embedded into
`n` qubits. -/
@[expose] noncomputable def blockPhaseUnitary (n m i : ℕ) : unitaryGroup (Fin n → Bool) ℂ :=
  place (adjPairEmb n m i) (blockPhaseRot (blockSize n m i) (blockSize n m (i + 1)))

/-- Characterization of `blockPhaseUnitary` via `place`. -/
theorem blockPhaseUnitary_eq_place (n m i : ℕ) :
    blockPhaseUnitary n m i =
      place (adjPairEmb n m i) (blockPhaseRot (blockSize n m i) (blockSize n m (i + 1))) := by rfl

/-- **Algorithm 3 prefix (`alg:aqft`)**: applies local QFT on block `k` and phase rotation
between blocks `k` and `k + 1` sequentially for `k = 0, ..., j - 1`. -/
@[expose] noncomputable def linearApproxQftPrefix (n m : ℕ) : ℕ → unitaryGroup (Fin n → Bool) ℂ
  | 0 => 1
  | k + 1 =>
      (if k + 1 < numBlocks n m then blockPhaseUnitary n m k else 1) *
        blockQftUnitary n m k *
        linearApproxQftPrefix n m k

/-- Base case of `linearApproxQftPrefix`. -/
theorem linearApproxQftPrefix_zero (n m : ℕ) : linearApproxQftPrefix n m 0 = 1 := by rfl

/-- Step recurrence of `linearApproxQftPrefix`. -/
theorem linearApproxQftPrefix_succ (n m k : ℕ) :
    linearApproxQftPrefix n m (k + 1) =
      (if k + 1 < numBlocks n m then blockPhaseUnitary n m k else 1) *
        blockQftUnitary n m k * linearApproxQftPrefix n m k := by rfl

/-- **Algorithm 3 (`alg:aqft`)**: the linear-depth blocked approximate QFT unitary `QFT'` on
`n` qubits with block size `m`. -/
@[expose] noncomputable def linearApproxQftUnitary (n m : ℕ) : unitaryGroup (Fin n → Bool) ℂ :=
  linearApproxQftPrefix n m (numBlocks n m)

/-- Characterization of `linearApproxQftUnitary` via `linearApproxQftPrefix`. -/
theorem linearApproxQftUnitary_eq_prefix (n m : ℕ) :
    linearApproxQftUnitary n m = linearApproxQftPrefix n m (numBlocks n m) := by rfl

end BlockPartition

/-! ### Exact Action of Algorithm 3 vs Exact QFT -/

section ActionFormulas

/-- Sum of squares identity `6 * ∑_{k < M} k² = (M - 1) * M * (2 * M - 1)`, yielding
`∑_{k < M} k² ≤ M³ / 3` in `ℝ`. -/
private theorem sum_range_sq_le_cube_div_three (M : ℕ) :
    ∑ k ∈ Finset.range M, ((k : ℝ) ^ 2) ≤ ((M : ℝ) ^ 3) / 3 := by
  have h6 : 6 * ∑ k ∈ Finset.range M, ((k : ℝ) ^ 2) ≤ 2 * (M : ℝ) ^ 3 := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, mul_add]
      push_cast
      have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      nlinarith [sq_nonneg (M : ℝ)]
  linarith

/-- Extract the integer value `X_i` (big-endian) of block `i` from `x : Fin n → Bool`. -/
def blockBigVal (n m i : ℕ) (x : Fin n → Bool) : ℕ :=
  bitsToNatBig (x ∘ blockSliceEmb n m i)

/-- Extract the integer value `Y_i` (little-endian) of block `i` from `y : Fin n → Bool`. -/
def blockLittleVal (n m i : ℕ) (y : Fin n → Bool) : ℕ :=
  bitsToNatLittle (y ∘ blockSliceEmb n m i)

/-- Single-block amplitude of `linearApproxQftUnitary` on block `i`:
`(2^{s_i})^{-1/2} exp(2πi (X_i / 2^{s_i} + [i+1 < B] X_{i+1} / 2^{s_i + s_{i+1}}) Y_i)`. -/
private noncomputable def approxBlockAmp (n m i : ℕ) (y x : Fin n → Bool) : ℂ :=
  ((Real.sqrt ((2 ^ blockSize n m i : ℕ) : ℝ) : ℂ))⁻¹ *
    Complex.exp (2 * π * Complex.I *
      ((blockBigVal n m i x : ℂ) / ((2 ^ blockSize n m i : ℕ) : ℂ) +
        if i + 1 < numBlocks n m then
          (blockBigVal n m (i + 1) x : ℂ) /
            ((2 ^ adjPairSize n m i : ℕ) : ℂ)
        else 0) *
      (blockLittleVal n m i y : ℂ))

/-- Exact prefix matrix entry formula for `linearApproxQftPrefix n m k`:
blocks `< k` have been transformed by `approxBlockAmp`, and blocks `≥ k` remain unchanged! -/
private theorem linearApproxQftPrefix_apply (n m : ℕ) :
    ∀ k ≤ numBlocks n m, ∀ y x : Fin n → Bool,
      (linearApproxQftPrefix n m k : Matrix _ _ ℂ) y x =
        if ∀ j : Fin n, blockOffset n m k ≤ j.val → y j = x j then
          ∏ i ∈ Finset.range k, approxBlockAmp n m i y x
        else 0 := by
  intro k hk
  induction k with
  | zero =>
    intro y x
    have h0 : blockOffset n m 0 = 0 := by simp [blockOffset]
    simp only [linearApproxQftPrefix, Submonoid.coe_one, Matrix.one_apply, h0, Nat.zero_le,
      forall_const, Finset.range_zero, Finset.prod_empty]
    have hiff : y = x ↔ ∀ j : Fin n, y j = x j := funext_iff
    by_cases h : y = x
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
  | succ k ih =>
    intro y x
    have hk' : k ≤ numBlocks n m := by omega
    simp only [linearApproxQftPrefix, mul_assoc, Submonoid.coe_mul]
    -- First compute the effect of the diagonal phase gate (if `k + 1 < numBlocks n m`) on the left.
    have hP_diag : ∀ u v : Fin n → Bool,
        ((if k + 1 < numBlocks n m then blockPhaseUnitary n m k else 1 : unitaryGroup _ ℂ) :
            Matrix _ _ ℂ) u v =
          if u = v then
            if k + 1 < numBlocks n m then
              Complex.exp (2 * π * Complex.I * (blockLittleVal n m k u : ℂ) *
                (blockBigVal n m (k + 1) u : ℂ) / ((2 ^ adjPairSize n m k : ℕ) : ℂ))
            else 1
          else 0 := fun u v => by
      by_cases hlt : k + 1 < numBlocks n m
      · rw [ite_eq_left hlt]
        let e : Fin (blockSize n m k + blockSize n m (k + 1)) ↪ Fin n := adjPairEmb n m k
        have he_val : ∀ x : Fin (blockSize n m k + blockSize n m (k + 1)),
            (e x : ℕ) = x.val + blockOffset n m k := fun x =>
          blockEmb_apply_val (blockOffset n m k) (blockOffset_add_adjPairSize_le n m k) x
        have hP : (blockPhaseUnitary n m k : Matrix _ _ ℂ) u v =
            (place e (blockPhaseRot (blockSize n m k) (blockSize n m (k + 1))) :
              Matrix _ _ ℂ) u v := rfl
        rw [hP, place_apply, blockPhaseRot_apply]
        by_cases huv : u = v
        · subst huv
          rw [ite_eq_left (fun _ _ => rfl), ite_eq_left rfl, ite_eq_left rfl, ite_eq_left hlt]
          have hL : (fun i : Fin (blockSize n m k) =>
              (u ∘ e) (Fin.castAdd (blockSize n m (k + 1)) i)) =
              u ∘ blockSliceEmb n m k := by
            funext i; apply congrArg u; apply Fin.ext
            simp [he_val, blockSliceEmb, blockEmb_apply_val]
          have hR : (fun j : Fin (blockSize n m (k + 1)) =>
              (u ∘ e) (Fin.natAdd (blockSize n m k) j)) =
              u ∘ blockSliceEmb n m (k + 1) := by
            funext j; apply congrArg u; apply Fin.ext
            have hbo := blockOffset_add_blockSize n m k
            simp only [he_val, blockSliceEmb, blockEmb_apply_val, Fin.val_natAdd]
            omega
          rw [hL, hR]
          rfl
        · rw [ite_eq_right huv]
          by_cases h1 : ∀ j, (¬∃ i, e i = j) → u j = v j
          · rw [ite_eq_left h1]
            by_cases h2 : u ∘ e = v ∘ e
            · exfalso; apply huv; funext j
              by_cases hj :
                  blockOffset n m k ≤ j.val ∧ j.val < blockOffset n m k + adjPairSize n m k
              · have hj' : j.val - blockOffset n m k <
                    blockSize n m k + blockSize n m (k + 1) := by
                  unfold adjPairSize at hj; omega
                have h := congrFun h2 ⟨j.val - blockOffset n m k, hj'⟩
                have hidx : e ⟨j.val - blockOffset n m k, hj'⟩ = j := by
                  apply Fin.ext; simp only [he_val]; omega
                simpa only [Function.comp_apply, hidx] using h
              · refine h1 j fun ⟨i, hi⟩ => hj ?_
                have hv := congrArg Fin.val hi
                simp only [he_val] at hv
                have hi_lt := i.isLt
                unfold adjPairSize; omega
            · exact ite_eq_right h2
          · exact ite_eq_right h1
      · rw [ite_eq_right hlt, Submonoid.coe_one, Matrix.one_apply]
        by_cases huv : u = v
        · rw [ite_eq_left huv, ite_eq_left huv, ite_eq_right hlt]
        · rw [ite_eq_right huv, ite_eq_right huv]
    -- Apply diagonal left multiplication by `P`.
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single y
        (fun w _ hw => by rw [hP_diag y w, ite_eq_right (Ne.symm hw), zero_mul])
        (fun h => absurd (Finset.mem_univ y) h)]
    rw [hP_diag y y, ite_eq_left rfl]
    -- Now compute `(Q_k * prefix_k) y x`: unique intermediate `z₀` agrees with `y` on `< off(k)`
    -- and with `x` on `≥ off(k)`.
    rw [Matrix.mul_apply]
    let z₀ : Fin n → Bool := fun j => if j.val < blockOffset n m k then y j else x j
    have hz₀_offk : ∀ j : Fin n, (¬∃ i, blockSliceEmb n m k i = j) ↔
        j.val < blockOffset n m k ∨ blockOffset n m (k + 1) ≤ j.val := fun j => by
      have hbo := blockOffset_add_blockSize n m k
      constructor
      · intro h
        by_contra hnot
        push Not at hnot
        refine h ⟨⟨j.val - blockOffset n m k, by omega⟩, ?_⟩
        ext; simp only [blockSliceEmb, blockEmb_apply_val]; omega
      · rintro (h1 | h2) ⟨i, hi⟩
        · have hv := congrArg Fin.val hi
          simp only [blockSliceEmb, blockEmb_apply_val] at hv; omega
        · have hv := congrArg Fin.val hi
          simp only [blockSliceEmb, blockEmb_apply_val] at hv
          have hi_lt := i.isLt; omega
    have hsum_single : ∑ z : Fin n → Bool,
        ((blockQftUnitary n m k : unitaryGroup _ ℂ) : Matrix _ _ ℂ) y z *
        ((linearApproxQftPrefix n m k : unitaryGroup _ ℂ) : Matrix _ _ ℂ) z x =
        ((blockQftUnitary n m k : unitaryGroup _ ℂ) : Matrix _ _ ℂ) y z₀ *
        ((linearApproxQftPrefix n m k : unitaryGroup _ ℂ) : Matrix _ _ ℂ) z₀ x := by
      refine Finset.sum_eq_single z₀ ?_ (fun h => absurd (Finset.mem_univ z₀) h)
      intro z _ hz
      rw [blockQftUnitary, place_apply, ih hk' z x]
      split_ifs with h1 h2
      · exfalso; apply hz; funext j
        dsimp only [z₀]
        by_cases hlt : j.val < blockOffset n m k
        · rw [ite_eq_left hlt]
          exact (h1 j ((hz₀_offk j).mpr (Or.inl hlt))).symm
        · rw [ite_eq_right hlt]
          exact h2 j (by omega)
      · simp
      · simp
      · simp
    rw [hsum_single, blockQftUnitary, place_apply, ih hk' z₀ x]
    have hz₀_ge : ∀ j : Fin n, blockOffset n m k ≤ j.val → z₀ j = x j := fun j hj => by
      dsimp only [z₀]; exact ite_eq_right (by omega)
    rw [ite_eq_left hz₀_ge]
    have hcond_iff : (∀ j : Fin n, (¬∃ i, blockSliceEmb n m k i = j) → y j = z₀ j) ↔
        (∀ j : Fin n, blockOffset n m (k + 1) ≤ j.val → y j = x j) := by
      constructor
      · intro h j hj
        have := h j ((hz₀_offk j).mpr (Or.inr hj))
        have hge : blockOffset n m k ≤ j.val := by
          have := blockOffset_add_blockSize n m k; omega
        rwa [hz₀_ge j hge] at this
      · intro h j hj
        rcases (hz₀_offk j).mp hj with h1 | h2
        · dsimp only [z₀]; rw [ite_eq_left h1]
        · have hge : blockOffset n m k ≤ j.val := by
            have := blockOffset_add_blockSize n m k; omega
          rw [hz₀_ge j hge]
          exact h j h2
    by_cases hcond : ∀ j : Fin n, blockOffset n m (k + 1) ≤ j.val → y j = x j
    · rw [ite_eq_left (hcond_iff.mpr hcond), ite_eq_left hcond]
      -- On `i < k`, `z₀` agrees with `y` on block `i`, and on block `k`, `z₀` agrees with `x`!
      have hz₀_block : ∀ i < k, z₀ ∘ blockSliceEmb n m i = y ∘ blockSliceEmb n m i := fun i hi => by
        funext a
        have hlt : (blockSliceEmb n m i a).val < blockOffset n m k := by
          simp only [blockSliceEmb, blockEmb_apply_val]
          have h1 := blockOffset_add_blockSize n m i
          have h2 : blockOffset n m (i + 1) ≤ blockOffset n m k :=
            min_le_min (Nat.mul_le_mul_right m hi) le_rfl
          have ha := a.isLt; omega
        simp only [Function.comp_apply, z₀, ite_eq_left hlt]
      have hz₀_k : z₀ ∘ blockSliceEmb n m k = x ∘ blockSliceEmb n m k := by
        funext a
        have hge : blockOffset n m k ≤ (blockSliceEmb n m k a).val := by
          simp only [blockSliceEmb, blockEmb_apply_val]; omega
        simp only [Function.comp_apply, hz₀_ge _ hge]
      have hy_k1 : k + 1 < numBlocks n m → y ∘ blockSliceEmb n m (k + 1) =
          x ∘ blockSliceEmb n m (k + 1) := fun _ => by
        funext a
        have hge : blockOffset n m (k + 1) ≤ (blockSliceEmb n m (k + 1) a).val := by
          simp only [blockSliceEmb, blockEmb_apply_val]; omega
        exact hcond _ hge
      have hprod_eq : ∏ i ∈ Finset.range k, approxBlockAmp n m i z₀ x =
          ∏ i ∈ Finset.range k, approxBlockAmp n m i y x := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hlt := Finset.mem_range.mp hi
        unfold approxBlockAmp blockLittleVal
        rw [hz₀_block i hlt]
      rw [hprod_eq, Finset.prod_range_succ, hz₀_k, qftBitRev_apply]
      -- Match the `k`-th factor!
      have hfac_k :
          (if k + 1 < numBlocks n m then
            Complex.exp (2 * π * Complex.I * (blockLittleVal n m k y : ℂ) *
              (blockBigVal n m (k + 1) y : ℂ) / ((2 ^ adjPairSize n m k : ℕ) : ℂ))
          else 1) *
          (Complex.exp (2 * π * Complex.I * (bitsToNatBig (x ∘ blockSliceEmb n m k) : ℂ) *
              (bitsToNatLittle (y ∘ blockSliceEmb n m k) : ℂ) /
              ((2 ^ blockSize n m k : ℕ) : ℂ)) /
            (Real.sqrt ((2 ^ blockSize n m k : ℕ) : ℝ) : ℂ)) =
          approxBlockAmp n m k y x := by
        unfold approxBlockAmp blockBigVal blockLittleVal
        by_cases hlt : k + 1 < numBlocks n m
        · rw [ite_eq_left hlt, ite_eq_left hlt, hy_k1 hlt]
          have hrearr : ∀ a b c : ℂ, a * (b / c) = c⁻¹ * (a * b) := fun _ _ _ => by ring
          rw [hrearr, ← Complex.exp_add]
          congr 2; ring
        · rw [ite_eq_right hlt, ite_eq_right hlt, one_mul, add_zero, div_eq_mul_inv, mul_comm]
          congr 2; ring
      calc _ = ((if k + 1 < numBlocks n m then
              Complex.exp (2 * π * Complex.I * (blockLittleVal n m k y : ℂ) *
                (blockBigVal n m (k + 1) y : ℂ) / ((2 ^ adjPairSize n m k : ℕ) : ℂ))
            else 1) *
            (Complex.exp (2 * π * Complex.I * (bitsToNatBig (x ∘ blockSliceEmb n m k) : ℂ) *
                (bitsToNatLittle (y ∘ blockSliceEmb n m k) : ℂ) /
                ((2 ^ blockSize n m k : ℕ) : ℂ)) /
              (Real.sqrt ((2 ^ blockSize n m k : ℕ) : ℝ) : ℂ))) *
            ∏ i ∈ Finset.range k, approxBlockAmp n m i y x := by ring
        _ = (∏ i ∈ Finset.range k, approxBlockAmp n m i y x) * approxBlockAmp n m k y x := by
            rw [hfac_k, mul_comm]
    · rw [ite_eq_right (fun h => hcond (hcond_iff.mp h)), ite_eq_right hcond, zero_mul, mul_zero]

/-- Exact blockwise amplitude of `qftBitRev n` on block `i`. -/
private noncomputable def exactBlockAmp (n m i : ℕ) (y x : Fin n → Bool) : ℂ :=
  ((Real.sqrt ((2 ^ blockSize n m i : ℕ) : ℝ) : ℂ))⁻¹ *
    Complex.exp (2 * π * Complex.I *
      ((∑ j ∈ Finset.Ico i (numBlocks n m),
          (blockBigVal n m j x : ℂ) /
            ((2 ^ (blockOffset n m (j + 1) - blockOffset n m i) : ℕ) : ℂ))) *
      (blockLittleVal n m i y : ℂ))

/-- Exact blockwise decomposition of `bitsToNatBig x` and `bitsToNatLittle y`. -/
private theorem bitsToNatBig_eq_sum_blocks {n m : ℕ} (hm : 1 ≤ m) (x : Fin n → Bool) :
    bitsToNatBig x =
      ∑ j ∈ Finset.range (numBlocks n m),
        2 ^ (n - blockOffset n m (j + 1)) * blockBigVal n m j x := by
  -- Partition `Fin n` into the `B` contiguous blocks `[blockOffset j, blockOffset (j+1))`.
  unfold blockBigVal
  simp_rw [bitsToNatBig_eq_sum]
  simp only [Function.comp_apply]
  have hpart : ∀ j ∈ Finset.range (numBlocks n m),
      2 ^ (n - blockOffset n m (j + 1)) *
        ∑ a : Fin (blockSize n m j), (if x (blockSliceEmb n m j a) then
          2 ^ (blockSize n m j - 1 - a.val) else 0) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n =>
          blockOffset n m j ≤ k.val ∧ k.val < blockOffset n m (j + 1)),
        if x k then 2 ^ (n - 1 - k.val) else 0 := by
    intro j _
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun a _ => blockSliceEmb n m j a)
      (fun a _ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, blockSliceEmb,
          blockEmb_apply_val]
        have hbo := blockOffset_add_blockSize n m j
        have ha := a.isLt; omega)
      (fun a₁ _ a₂ _ h => (blockSliceEmb n m j).injective h)
      (fun k hk => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hbo := blockOffset_add_blockSize n m j
        refine ⟨⟨k.val - blockOffset n m j, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; simp only [blockSliceEmb, blockEmb_apply_val]; omega)
      (fun a _ => by
        simp only [mul_ite, mul_zero]
        split_ifs
        · rw [← pow_add]
          congr 1
          have hbo := blockOffset_add_blockSize n m j
          have hle := blockOffset_le n m (j + 1)
          have ha := a.isLt
          simp only [blockSliceEmb, blockEmb_apply_val]; omega
        · rfl)
  rw [Finset.sum_congr rfl hpart, ← Finset.sum_biUnion]
  · congr 1
    ext k
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
      true_and, true_iff]
    refine ⟨k.val / m, ?_, ?_, ?_⟩
    · unfold numBlocks
      have hm0 : 0 < m := by omega
      have h1 : k.val < n := k.isLt
      have h2 : k.val / m * m ≤ k.val := Nat.div_mul_le_self k.val m
      have h3 : k.val / m * m + m ≤ n + m - 1 := by omega
      have h4 : (k.val / m + 1) * m ≤ n + m - 1 := by linarith
      have := (Nat.le_div_iff_mul_le hm0).mpr h4
      omega
    · unfold blockOffset
      exact min_le_of_left_le (Nat.div_mul_le_self k.val m)
    · unfold blockOffset
      exact lt_min (by
        have hm0 : 0 < m := by omega
        have := Nat.lt_mul_div_succ k.val hm0
        linarith) k.isLt
  · intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    simp only [Finset.mem_filter] at hk₁ hk₂
    have hmono : ∀ u v : ℕ, u < v → blockOffset n m (u + 1) ≤ blockOffset n m v := fun u v huv =>
      min_le_min (Nat.mul_le_mul_right m huv) le_rfl
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hmono j₁ j₂ hlt; omega
    · have := hmono j₂ j₁ hgt; omega

private theorem bitsToNatLittle_eq_sum_blocks {n m : ℕ} (hm : 1 ≤ m) (y : Fin n → Bool) :
    bitsToNatLittle y =
      ∑ i ∈ Finset.range (numBlocks n m),
        2 ^ (blockOffset n m i) * blockLittleVal n m i y := by
  unfold blockLittleVal
  simp_rw [bitsToNatLittle_eq_sum]
  simp only [Function.comp_apply]
  have hpart : ∀ i ∈ Finset.range (numBlocks n m),
      2 ^ (blockOffset n m i) *
        ∑ a : Fin (blockSize n m i), (if y (blockSliceEmb n m i a) then 2 ^ a.val else 0) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n =>
          blockOffset n m i ≤ k.val ∧ k.val < blockOffset n m (i + 1)),
        if y k then 2 ^ k.val else 0 := by
    intro i _
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun a _ => blockSliceEmb n m i a)
      (fun a _ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, blockSliceEmb,
          blockEmb_apply_val]
        have hbo := blockOffset_add_blockSize n m i
        have ha := a.isLt; omega)
      (fun a₁ _ a₂ _ h => (blockSliceEmb n m i).injective h)
      (fun k hk => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hbo := blockOffset_add_blockSize n m i
        refine ⟨⟨k.val - blockOffset n m i, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; simp only [blockSliceEmb, blockEmb_apply_val]; omega)
      (fun a _ => by
        simp only [mul_ite, mul_zero]
        split_ifs
        · rw [← pow_add]
          congr 1; simp only [blockSliceEmb, blockEmb_apply_val]; omega
        · rfl)
  rw [Finset.sum_congr rfl hpart, ← Finset.sum_biUnion]
  · congr 1
    ext k
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
      true_and, true_iff]
    refine ⟨k.val / m, ?_, ?_, ?_⟩
    · unfold numBlocks
      have hm0 : 0 < m := by omega
      have h1 : k.val < n := k.isLt
      have h2 : k.val / m * m ≤ k.val := Nat.div_mul_le_self k.val m
      have hmul : (k.val / m + 1) * m = k.val / m * m + m := by ring
      have h4 : (k.val / m + 1) * m ≤ n + m - 1 := by omega
      have := (Nat.le_div_iff_mul_le hm0).mpr h4
      omega
    · unfold blockOffset
      exact min_le_of_left_le (Nat.div_mul_le_self k.val m)
    · unfold blockOffset
      exact lt_min (by
        have hm0 : 0 < m := by omega
        have := Nat.lt_mul_div_succ k.val hm0
        linarith) k.isLt
  · intro i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    simp only [Finset.mem_filter] at hk₁ hk₂
    have hmono : ∀ u v : ℕ, u < v → blockOffset n m (u + 1) ≤ blockOffset n m v := fun u v huv =>
      min_le_min (Nat.mul_le_mul_right m huv) le_rfl
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hmono i₁ i₂ hlt; omega
    · have := hmono i₂ i₁ hgt; omega

/-- **Equation 5 (`eq:block-exact`)**: Exact blockwise product-state formula for `qftBitRev n`. -/
private theorem qftBitRev_eq_prod_exactBlockAmp {n m : ℕ} (hm : 1 ≤ m) (y x : Fin n → Bool) :
    (qftBitRev n : Matrix _ _ ℂ) y x =
      ∏ i ∈ Finset.range (numBlocks n m), exactBlockAmp n m i y x := by
  rw [qftBitRev_apply]
  unfold exactBlockAmp
  rw [Finset.prod_mul_distrib]
  -- Match the normalization `∏ √(2^{s_i})⁻¹ = (√(2^n))⁻¹`.
  have hsum_sz : ∑ i ∈ Finset.range (numBlocks n m), blockSize n m i = n := by
    have htele : ∀ k : ℕ, ∑ i ∈ Finset.range k, blockSize n m i = blockOffset n m k := by
      intro k
      induction k with
      | zero => simp [blockOffset]
      | succ k ih => rw [Finset.sum_range_succ, ih, blockOffset_add_blockSize]
    rw [htele, blockOffset_numBlocks hm]
  have hsqrt : ∏ i ∈ Finset.range (numBlocks n m),
      ((Real.sqrt ((2 ^ blockSize n m i : ℕ) : ℝ) : ℂ))⁻¹ =
      ((Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℂ))⁻¹ := by
    rw [Finset.prod_inv_distrib]
    congr 1
    have hprod_r : ∏ i ∈ Finset.range (numBlocks n m),
        Real.sqrt ((2 ^ blockSize n m i : ℕ) : ℝ) = Real.sqrt ((2 ^ n : ℕ) : ℝ) := by
      have hsq : (∏ i ∈ Finset.range (numBlocks n m),
          Real.sqrt ((2 ^ blockSize n m i : ℕ) : ℝ)) ^ 2 = ((2 ^ n : ℕ) : ℝ) := by
        rw [← Finset.prod_pow]
        have h1 : ∀ i ∈ Finset.range (numBlocks n m),
            (Real.sqrt ((2 ^ blockSize n m i : ℕ) : ℝ)) ^ 2 = (2 : ℝ) ^ blockSize n m i :=
          fun i _ => by rw [Real.sq_sqrt (by positivity)]; push_cast; rfl
        rw [Finset.prod_congr rfl h1, Finset.prod_pow_eq_pow_sum, hsum_sz]
        push_cast; rfl
      have hnn : 0 ≤ ∏ i ∈ Finset.range (numBlocks n m),
          Real.sqrt ((2 ^ blockSize n m i : ℕ) : ℝ) :=
        Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
      rw [← Real.sqrt_sq hnn, hsq]
    rw [← Complex.ofReal_prod, hprod_r]
  rw [hsqrt, div_eq_mul_inv, mul_comm]
  congr 1
  -- Match exponential via `bitsToNatBig_eq_sum_blocks` / `bitsToNatLittle_eq_sum_blocks`.
  rw [bitsToNatBig_eq_sum_blocks hm x, bitsToNatLittle_eq_sum_blocks hm y]
  rw [Nat.cast_sum, Nat.cast_sum]
  have hexp_lhs :
      2 * π * Complex.I *
        (∑ j ∈ Finset.range (numBlocks n m),
          ((2 ^ (n - blockOffset n m (j + 1)) * blockBigVal n m j x : ℕ) : ℂ)) *
        (∑ i ∈ Finset.range (numBlocks n m),
          ((2 ^ blockOffset n m i * blockLittleVal n m i y : ℕ) : ℂ)) /
        ((2 ^ n : ℕ) : ℂ) =
      ∑ i ∈ Finset.range (numBlocks n m), ∑ j ∈ Finset.range (numBlocks n m),
        2 * π * Complex.I *
          (((2 ^ (n - blockOffset n m (j + 1)) : ℕ) : ℂ) * (blockBigVal n m j x : ℂ) *
            ((2 ^ blockOffset n m i : ℕ) : ℂ) * (blockLittleVal n m i y : ℂ) /
            ((2 ^ n : ℕ) : ℂ)) := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  rw [hexp_lhs, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hilt : i < numBlocks n m := Finset.mem_range.mp hi
  rw [Complex.exp_sum, Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
  -- Terms with `j < i` are integer multiples of `2πi` and vanish under `Complex.exp`!
  have hsplit : Finset.range (numBlocks n m) =
      Finset.range i ∪ Finset.Ico i (numBlocks n m) := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range i) (Finset.Ico i (numBlocks n m)) := by
    rw [Finset.disjoint_left]; intro j hj₁ hj₂
    simp only [Finset.mem_range, Finset.mem_Ico] at hj₁ hj₂; omega
  rw [hsplit, Finset.prod_union hdisj]
  have hlow : ∏ j ∈ Finset.range i,
      Complex.exp (2 * π * Complex.I *
        (((2 ^ (n - blockOffset n m (j + 1)) : ℕ) : ℂ) * (blockBigVal n m j x : ℂ) *
          ((2 ^ blockOffset n m i : ℕ) : ℂ) * (blockLittleVal n m i y : ℂ) /
          ((2 ^ n : ℕ) : ℂ))) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    have hjlt : j < i := Finset.mem_range.mp hj
    have hbo_le : blockOffset n m (j + 1) ≤ blockOffset n m i :=
      min_le_min (Nat.mul_le_mul_right m hjlt) le_rfl
    have hbo_n : blockOffset n m (j + 1) ≤ n := blockOffset_le n m (j + 1)
    have hpow_eq : (n - blockOffset n m (j + 1)) + blockOffset n m i =
        n + (blockOffset n m i - blockOffset n m (j + 1)) := by omega
    have h2n : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have hrat :
        ((2 ^ (n - blockOffset n m (j + 1)) : ℕ) : ℂ) * (blockBigVal n m j x : ℂ) *
          ((2 ^ blockOffset n m i : ℕ) : ℂ) * (blockLittleVal n m i y : ℂ) /
          ((2 ^ n : ℕ) : ℂ) =
        ((2 ^ (blockOffset n m i - blockOffset n m (j + 1)) *
          blockBigVal n m j x * blockLittleVal n m i y : ℕ) : ℂ) := by
      push_cast
      have hmul : (2 : ℂ) ^ (n - blockOffset n m (j + 1)) * (2 : ℂ) ^ blockOffset n m i =
          (2 : ℂ) ^ n * (2 : ℂ) ^ (blockOffset n m i - blockOffset n m (j + 1)) := by
        rw [← pow_add, ← pow_add, hpow_eq]
      have h2n' : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
      calc (2 : ℂ) ^ (n - blockOffset n m (j + 1)) * (blockBigVal n m j x : ℂ) *
            (2 : ℂ) ^ blockOffset n m i * (blockLittleVal n m i y : ℂ) / (2 : ℂ) ^ n
          = ((2 : ℂ) ^ (n - blockOffset n m (j + 1)) * (2 : ℂ) ^ blockOffset n m i) *
            (blockBigVal n m j x : ℂ) * (blockLittleVal n m i y : ℂ) / (2 : ℂ) ^ n := by ring
        _ = (2 : ℂ) ^ n * (2 : ℂ) ^ (blockOffset n m i - blockOffset n m (j + 1)) *
            (blockBigVal n m j x : ℂ) * (blockLittleVal n m i y : ℂ) / (2 : ℂ) ^ n := by
            rw [hmul]
        _ = (2 : ℂ) ^ (blockOffset n m i - blockOffset n m (j + 1)) *
            (blockBigVal n m j x : ℂ) * (blockLittleVal n m i y : ℂ) := by
            field_simp [h2n']
    rw [hrat, exp_two_pi_I_nat]
  rw [hlow, one_mul]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hge : i ≤ j := (Finset.mem_Ico.mp hj).1
  have hbo_le : blockOffset n m i ≤ blockOffset n m (j + 1) :=
    min_le_min (Nat.mul_le_mul_right m (by omega)) le_rfl
  have hbo_n : blockOffset n m (j + 1) ≤ n := blockOffset_le n m (j + 1)
  have hpow_eq : (n - blockOffset n m (j + 1)) + blockOffset n m i +
      (blockOffset n m (j + 1) - blockOffset n m i) = n := by omega
  congr 1
  push_cast
  have h2n : (2 : ℂ) ^ n =
      (2 : ℂ) ^ (n - blockOffset n m (j + 1)) * (2 : ℂ) ^ blockOffset n m i *
        (2 : ℂ) ^ (blockOffset n m (j + 1) - blockOffset n m i) := by
    rw [← pow_add, ← pow_add, hpow_eq]
  rw [h2n]
  have ha : (2 : ℂ) ^ (n - blockOffset n m (j + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hb : (2 : ℂ) ^ blockOffset n m i ≠ 0 := pow_ne_zero _ (by norm_num)
  have hc : (2 : ℂ) ^ (blockOffset n m (j + 1) - blockOffset n m i) ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  field_simp [ha, hb, hc]

/-! ### Tensor-Product Norm Telescoping & Lemma 4 (`lem:aqft-error`) -/

/-- Tensor-product telescoping bound on `Fin B`: if `u_i, v_i : α i → ℂ` are unit vectors
(`∑ y, ‖u_i y‖² = 1`, `∑ y, ‖v_i y‖² = 1`), then
`√(∑ y, ‖∏_i u_i (y i) - ∏_i v_i (y i)‖²) ≤ ∑_i √(∑ a, ‖u_i a - v_i a‖²)`. -/
private theorem sqrt_sum_prod_sub_le {B : ℕ} {α : Fin B → Type*} [∀ i, Fintype (α i)]
    (u v : ∀ i : Fin B, α i → ℂ)
    (hu : ∀ i, ∑ a : α i, ‖u i a‖ ^ 2 = 1) (hv : ∀ i, ∑ a : α i, ‖v i a‖ ^ 2 = 1) :
    Real.sqrt (∑ y : ∀ i : Fin B, α i, ‖(∏ i, u i (y i)) - (∏ i, v i (y i))‖ ^ 2) ≤
      ∑ i : Fin B, Real.sqrt (∑ a : α i, ‖u i a - v i a‖ ^ 2) := by
  induction B with
  | zero =>
    simp
  | succ B ih =>
    -- Split `∀ i : Fin (B + 1), α i` as `α 0 × (∀ i : Fin B, α i.succ)`.
    let e : (∀ i : Fin (B + 1), α i) ≃ α 0 × (∀ i : Fin B, α i.succ) :=
      { toFun := fun y => (y 0, fun i => y i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun y => by funext i; cases i using Fin.cases <;> rfl
        right_inv := fun ⟨a, r⟩ => by ext <;> rfl }
    have hsplit : ∑ y : ∀ i : Fin (B + 1), α i, ‖(∏ i, u i (y i)) - (∏ i, v i (y i))‖ ^ 2 =
        ∑ p : α 0 × (∀ i : Fin B, α i.succ),
          ‖u 0 p.1 * (∏ i : Fin B, u i.succ (p.2 i)) -
            v 0 p.1 * (∏ i : Fin B, v i.succ (p.2 i))‖ ^ 2 := by
      refine Fintype.sum_equiv e _ _ fun y => ?_
      simp [e, Fin.prod_univ_succ]
    rw [hsplit, Fin.sum_univ_succ]
    -- Use Minkowski (`norm_add_le`) on `EuclideanSpace ℂ (α 0 × (∀ i, α i.succ))`.
    let w₁ : EuclideanSpace ℂ (α 0 × (∀ i : Fin B, α i.succ)) :=
      WithLp.toLp 2 fun p => (u 0 p.1 - v 0 p.1) * (∏ i : Fin B, u i.succ (p.2 i))
    let w₂ : EuclideanSpace ℂ (α 0 × (∀ i : Fin B, α i.succ)) :=
      WithLp.toLp 2 fun p => v 0 p.1 * ((∏ i : Fin B, u i.succ (p.2 i)) -
        (∏ i : Fin B, v i.succ (p.2 i)))
    have hsum_eq : Real.sqrt (∑ p : α 0 × (∀ i : Fin B, α i.succ),
        ‖u 0 p.1 * (∏ i : Fin B, u i.succ (p.2 i)) -
          v 0 p.1 * (∏ i : Fin B, v i.succ (p.2 i))‖ ^ 2) = ‖w₁ + w₂‖ := by
      rw [EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      have halg : (w₁ + w₂).ofLp p = u 0 p.1 * (∏ i : Fin B, u i.succ (p.2 i)) -
          v 0 p.1 * (∏ i : Fin B, v i.succ (p.2 i)) := by
        simp only [PiLp.add_apply, w₁, w₂]; ring
      rw [halg]
    have hprod_u : ∑ r : ∀ i : Fin B, α i.succ, ‖∏ i : Fin B, u i.succ (r i)‖ ^ 2 = 1 := by
      have hterm : ∀ r : ∀ i : Fin B, α i.succ,
          ‖∏ i : Fin B, u i.succ (r i)‖ ^ 2 = ∏ i : Fin B, ‖u i.succ (r i)‖ ^ 2 := fun r => by
        rw [norm_prod, Finset.prod_pow]
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun (i : Fin B) (a : α i.succ) => ‖u i.succ a‖ ^ 2)]
      exact Finset.prod_eq_one fun i _ => hu i.succ
    have hw₁ : ‖w₁‖ = Real.sqrt (∑ a : α 0, ‖u 0 a - v 0 a‖ ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
      congr 1
      simp only [w₁, norm_mul, mul_pow, ← Finset.mul_sum, hprod_u, mul_one]
    have hw₂ : ‖w₂‖ = Real.sqrt (∑ r : ∀ i : Fin B, α i.succ,
        ‖(∏ i : Fin B, u i.succ (r i)) - (∏ i : Fin B, v i.succ (r i))‖ ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
      congr 1
      simp only [w₂, norm_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, hv 0, one_mul]
    calc Real.sqrt (∑ p : α 0 × (∀ i : Fin B, α i.succ), _)
        = ‖w₁ + w₂‖ := hsum_eq
      _ ≤ ‖w₁‖ + ‖w₂‖ := norm_add_le w₁ w₂
      _ = Real.sqrt (∑ a : α 0, ‖u 0 a - v 0 a‖ ^ 2) +
          Real.sqrt (∑ r : ∀ i : Fin B, α i.succ,
            ‖(∏ i : Fin B, u i.succ (r i)) - (∏ i : Fin B, v i.succ (r i))‖ ^ 2) := by
          rw [hw₁, hw₂]
      _ ≤ Real.sqrt (∑ a : α 0, ‖u 0 a - v 0 a‖ ^ 2) +
          ∑ i : Fin B, Real.sqrt (∑ a : α i.succ, ‖u i.succ a - v i.succ a‖ ^ 2) := by
          gcongr
          exact ih (fun i => u i.succ) (fun i => v i.succ)
            (fun i => hu i.succ) (fun i => hv i.succ)

/-- Equivalence splitting `Fin n → Bool` into the tuple of `B = numBlocks n m` contiguous blocks. -/
private def blocksPiEquiv {n m : ℕ} (hm : 1 ≤ m) :
    (Fin n → Bool) ≃ ∀ i : Fin (numBlocks n m), Fin (blockSize n m i.val) → Bool where
  toFun y i := y ∘ blockSliceEmb n m i.val
  invFun f k :=
    let i : ℕ := k.val / m
    have hi : i < numBlocks n m := by
      unfold numBlocks
      have hm0 : 0 < m := by omega
      have h1 : k.val < n := k.isLt
      have h2 : i * m ≤ k.val := Nat.div_mul_le_self k.val m
      have hmul : (i + 1) * m = i * m + m := by ring
      have h4 : (i + 1) * m ≤ n + m - 1 := by omega
      have := (Nat.le_div_iff_mul_le hm0).mpr h4
      omega
    have hbo : blockOffset n m i = i * m := by
      unfold blockOffset; exact min_eq_left ((Nat.div_mul_le_self k.val m).trans k.isLt.le)
    have ha : k.val - blockOffset n m i < blockSize n m i := by
      have h1 := blockOffset_add_blockSize n m i
      have hle : blockOffset n m i ≤ k.val := by rw [hbo]; exact Nat.div_mul_le_self k.val m
      have h2 : k.val < blockOffset n m (i + 1) := by
        unfold blockOffset
        refine lt_min ?_ k.isLt
        have hm0 : 0 < m := by omega
        have hlt := Nat.lt_mul_div_succ k.val hm0
        have hcomm : (i + 1) * m = m * (k.val / m + 1) := by dsimp only [i]; ring
        omega
      omega
    f ⟨i, hi⟩ ⟨k.val - blockOffset n m i, ha⟩
  left_inv y := by
    funext k
    dsimp only [Function.comp_apply]
    congr 1; ext
    simp only [blockSliceEmb, blockEmb_apply_val]
    have hle : blockOffset n m (k.val / m) ≤ k.val :=
      (min_le_left _ _).trans (Nat.div_mul_le_self k.val m)
    omega
  right_inv f := by
    funext i a
    dsimp only [Function.comp_apply]
    have hi_lt : i.val < numBlocks n m := i.isLt
    have hbo : blockOffset n m i.val = i.val * m := by
      unfold blockOffset
      have : i.val * m < n := by
        unfold numBlocks at hi_lt
        have hm0 : 0 < m := by omega
        have h1 : i.val + 1 ≤ (n + m - 1) / m := hi_lt
        have h2 : (i.val + 1) * m ≤ n + m - 1 :=
          (Nat.mul_le_mul_right m h1).trans (Nat.div_mul_le_self _ _)
        have hmul : (i.val + 1) * m = i.val * m + m := by ring
        omega
      exact min_eq_left this.le
    have ha_lt : a.val < m := lt_of_lt_of_le a.isLt (blockSize_le n m i.val)
    have hdiv : (blockSliceEmb n m i.val a).val / m = i.val := by
      simp only [blockSliceEmb, blockEmb_apply_val, hbo]
      rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ha_lt, zero_add]
    have hval : (blockSliceEmb n m i.val a).val -
        blockOffset n m ((blockSliceEmb n m i.val a).val / m) = a.val := by
      rw [hdiv]
      simp only [blockSliceEmb, blockEmb_apply_val]
      omega
    have hlt' : (blockSliceEmb n m i.val a).val -
        blockOffset n m ((blockSliceEmb n m i.val a).val / m) <
        blockSize n m ((blockSliceEmb n m i.val a).val / m) := by
      rw [hval, hdiv]; exact a.isLt
    have hpair : (⟨⟨(blockSliceEmb n m i.val a).val / m, by rw [hdiv]; exact i.isLt⟩,
        ⟨(blockSliceEmb n m i.val a).val - blockOffset n m ((blockSliceEmb n m i.val a).val / m),
          hlt'⟩⟩ : Σ j : Fin (numBlocks n m), Fin (blockSize n m j.val)) =
        ⟨i, a⟩ := by
      refine Sigma.ext (Fin.ext hdiv) ?_
      refine (Fin.heq_ext_iff (by dsimp only; rw [hdiv])).mpr hval
    exact congrArg (fun p : Σ j : Fin (numBlocks n m), Fin (blockSize n m j.val) => f p.1 p.2) hpair

/-- **Sharper Frobenius bound for Algorithm 3 (`alg:aqft`)**:
`frobeniusErrorSq (qftBitRev n) (linearApproxQftUnitary n m) ≤ (4π² / 3) · (B / 2^m)²`
where `B = numBlocks n m = ⌈n / m⌉`. -/
theorem linearApproxQft_frobenius_sq_sharp {n m : ℕ} (hm : 1 ≤ m) :
    frobeniusErrorSq (unitaryEquiv (qftBitRev n))
        (unitaryEquiv (linearApproxQftUnitary n m)) ≤
      (4 * π ^ 2 / 3) * ((numBlocks n m : ℝ) / (2 : ℝ) ^ m) ^ 2 := by
  by_cases hn : n = 0
  · subst hn
    have hB : numBlocks 0 m = 0 := by unfold numBlocks; exact Nat.div_eq_of_lt (by omega)
    have heq : linearApproxQftUnitary 0 m = qftBitRev 0 := by
      apply Subtype.ext; ext y x
      rw [linearApproxQftUnitary, hB, linearApproxQftPrefix, Submonoid.coe_one, Matrix.one_apply,
        qftBitRev_apply]
      have hyx : y = x := funext fun i => i.elim0
      simp [hyx, bitsToNatBig_eq_sum, bitsToNatLittle_eq_sum]
    rw [heq, frobeniusErrorSq_self]
    positivity
  · rw [frobeniusErrorSq_unitaryEquiv_eq_sum]
    set B := numBlocks n m
    have hpos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hpos]
    -- Show that for every `x : Fin n → Bool`, `∑ y, ‖QFT' y x - QFT y x‖² ≤ (4π²/3) * (B / 2^m)²`.
    have hcol : ∀ x : Fin n → Bool,
        ∑ y : Fin n → Bool,
          ‖(linearApproxQftUnitary n m : Matrix _ _ ℂ) y x - (qftBitRev n : Matrix _ _ ℂ) y x‖ ^ 2 ≤
          (4 * π ^ 2 / 3) * ((B : ℝ) / (2 : ℝ) ^ m) ^ 2 := by
      intro x
      -- Express each column as a tensor product over `i : Fin B`.
      let u : ∀ i : Fin B, (Fin (blockSize n m i.val) → Bool) → ℂ := fun i yᵢ =>
        ((Real.sqrt ((2 ^ blockSize n m i.val : ℕ) : ℝ) : ℂ))⁻¹ *
          Complex.exp (2 * π * Complex.I *
            ((blockBigVal n m i.val x : ℂ) / ((2 ^ blockSize n m i.val : ℕ) : ℂ) +
              if i.val + 1 < B then
                (blockBigVal n m (i.val + 1) x : ℂ) / ((2 ^ adjPairSize n m i.val : ℕ) : ℂ)
              else 0) *
            (bitsToNatLittle yᵢ : ℂ))
      let v : ∀ i : Fin B, (Fin (blockSize n m i.val) → Bool) → ℂ := fun i yᵢ =>
        ((Real.sqrt ((2 ^ blockSize n m i.val : ℕ) : ℝ) : ℂ))⁻¹ *
          Complex.exp (2 * π * Complex.I *
            (∑ j ∈ Finset.Ico i.val B,
              (blockBigVal n m j x : ℂ) /
                ((2 ^ (blockOffset n m (j + 1) - blockOffset n m i.val) : ℕ) : ℂ)) *
            (bitsToNatLittle yᵢ : ℂ))
      have hcol_eq : ∑ y : Fin n → Bool,
          ‖(linearApproxQftUnitary n m : Matrix _ _ ℂ) y x - (qftBitRev n : Matrix _ _ ℂ) y x‖ ^ 2 =
          ∑ f : ∀ i : Fin B, Fin (blockSize n m i.val) → Bool,
            ‖(∏ i : Fin B, u i (f i)) - (∏ i : Fin B, v i (f i))‖ ^ 2 := by
        refine Fintype.sum_equiv (blocksPiEquiv hm) _ _ fun y => ?_
        rw [linearApproxQftUnitary, linearApproxQftPrefix_apply n m B le_rfl y x,
          blockOffset_numBlocks hm, ite_eq_left (fun j hj => absurd hj (not_le.mpr j.isLt)),
          qftBitRev_eq_prod_exactBlockAmp hm y x]
        rw [← Fin.prod_univ_eq_prod_range (fun i => approxBlockAmp n m i y x),
          ← Fin.prod_univ_eq_prod_range (fun i => exactBlockAmp n m i y x)]
        rfl
      rw [hcol_eq]
      have hunit_u : ∀ i : Fin B, ∑ a : Fin (blockSize n m i.val) → Bool, ‖u i a‖ ^ 2 = 1 := by
        intro i
        have h1 : ∀ a : Fin (blockSize n m i.val) → Bool,
            ‖u i a‖ ^ 2 = ((2 ^ blockSize n m i.val : ℕ) : ℝ)⁻¹ := fun a => by
          unfold u
          set θ : ℝ := 2 * π *
            ((blockBigVal n m i.val x : ℝ) / ((2 ^ blockSize n m i.val : ℕ) : ℝ) +
              if i.val + 1 < B then
                (blockBigVal n m (i.val + 1) x : ℝ) / ((2 ^ adjPairSize n m i.val : ℕ) : ℝ)
              else 0) * (bitsToNatLittle a : ℝ)
          have harg : 2 * π * Complex.I *
              ((blockBigVal n m i.val x : ℂ) / ((2 ^ blockSize n m i.val : ℕ) : ℂ) +
                if i.val + 1 < B then
                  (blockBigVal n m (i.val + 1) x : ℂ) / ((2 ^ adjPairSize n m i.val : ℕ) : ℂ)
                else 0) * (bitsToNatLittle a : ℂ) = (θ : ℂ) * Complex.I := by
            simp only [θ]; split_ifs <;> push_cast <;> ring
          rw [harg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_inv,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
            Real.sq_sqrt (by positivity)]
        simp_rw [h1]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_inv_cancel₀ (by positivity)
      have hunit_v : ∀ i : Fin B, ∑ a : Fin (blockSize n m i.val) → Bool, ‖v i a‖ ^ 2 = 1 := by
        intro i
        have h1 : ∀ a : Fin (blockSize n m i.val) → Bool,
            ‖v i a‖ ^ 2 = ((2 ^ blockSize n m i.val : ℕ) : ℝ)⁻¹ := fun a => by
          unfold v
          set θ : ℝ := 2 * π *
            (∑ j ∈ Finset.Ico i.val B,
              (blockBigVal n m j x : ℝ) /
                ((2 ^ (blockOffset n m (j + 1) - blockOffset n m i.val) : ℕ) : ℝ)) *
            (bitsToNatLittle a : ℝ)
          have harg : 2 * π * Complex.I *
              (∑ j ∈ Finset.Ico i.val B,
                (blockBigVal n m j x : ℂ) /
                  ((2 ^ (blockOffset n m (j + 1) - blockOffset n m i.val) : ℕ) : ℂ)) *
              (bitsToNatLittle a : ℂ) = (θ : ℂ) * Complex.I := by
            simp only [θ]; push_cast; ring
          rw [harg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_inv,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
            Real.sq_sqrt (by positivity)]
        simp_rw [h1]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_inv_cancel₀ (by positivity)
      -- Bound each single-block error `∑ a, ‖u i a - v i a‖² ≤ (4π² / 3) / 2^{2m}`.
      have hblock_err : ∀ i : Fin B,
          Real.sqrt (∑ a : Fin (blockSize n m i.val) → Bool, ‖u i a - v i a‖ ^ 2) ≤
            Real.sqrt (4 * π ^ 2 / 3) / (2 : ℝ) ^ m := by
        intro i
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [div_pow, Real.sq_sqrt (by positivity)]
        by_cases hi2 : i.val + 2 < B
        · -- Interior block with `i + 2 < B`, so `blockSize i = m`, `blockSize (i + 1) = m`.
          have hsi : blockSize n m i.val = m := blockSize_eq_of_lt_pred hm (by omega)
          have hsi1 : blockSize n m (i.val + 1) = m := blockSize_eq_of_lt_pred hm hi2
          -- Difference in exponent is the tail sum over `j ∈ Ico (i + 2) B`.
          let tail : ℝ := ∑ j ∈ Finset.Ico (i.val + 2) B,
            (blockBigVal n m j x : ℝ) /
              ((2 ^ (blockOffset n m (j + 1) - blockOffset n m i.val) : ℕ) : ℝ)
          have htail_nn : 0 ≤ tail := Finset.sum_nonneg fun _ _ => by positivity
          have htail_le : tail ≤ ((2 ^ (2 * m) : ℕ) : ℝ)⁻¹ := by
            -- The tail bits form a natural number `< 2^{n - off(i + 2)}`, divided by
            -- `2^{n - off(i)}`, giving `< 2^{-(off(i+2) - off(i))} = 2^{-2m}`!
            have hbo2 : blockOffset n m (i.val + 2) - blockOffset n m i.val = 2 * m := by
              have h1 := blockOffset_add_blockSize n m i.val
              have h2 : blockOffset n m (i.val + 1) + blockSize n m (i.val + 1) =
                  blockOffset n m (i.val + 2) := blockOffset_add_blockSize n m (i.val + 1)
              omega
            have hbound_nat :
                ∑ j ∈ Finset.Ico (i.val + 2) B,
                  2 ^ (n - blockOffset n m (j + 1)) * blockBigVal n m j x <
                2 ^ (n - blockOffset n m (i.val + 2)) := by
              -- Bounded by the big-endian value of the tail slice `[off(i+2), n)`.
              let tailLen := n - blockOffset n m (i.val + 2)
              let tailBits : Fin tailLen → Bool := fun a =>
                x ⟨blockOffset n m (i.val + 2) + a.val, by
                  have := blockOffset_le n m (i.val + 2); have := a.isLt; omega⟩
              have hlt := bitsToNatBig_lt tailBits
              refine lt_of_le_of_lt ?_ hlt
              -- Compare with `bitsToNatBig_eq_sum_blocks`!
              have hsum_tail : ∑ j ∈ Finset.Ico (i.val + 2) B,
                  2 ^ (n - blockOffset n m (j + 1)) * blockBigVal n m j x =
                  bitsToNatBig tailBits := by
                have hpart : ∀ j ∈ Finset.Ico (i.val + 2) B,
                    2 ^ (n - blockOffset n m (j + 1)) * blockBigVal n m j x =
                    ∑ a ∈ Finset.univ.filter (fun a : Fin tailLen =>
                        blockOffset n m j ≤ blockOffset n m (i.val + 2) + a.val ∧
                        blockOffset n m (i.val + 2) + a.val < blockOffset n m (j + 1)),
                      if tailBits a then 2 ^ (tailLen - 1 - a.val) else 0 := by
                  intro j hj
                  have hge : i.val + 2 ≤ j := (Finset.mem_Ico.mp hj).1
                  have hbo_ge : blockOffset n m (i.val + 2) ≤ blockOffset n m j :=
                    min_le_min (Nat.mul_le_mul_right m hge) le_rfl
                  unfold blockBigVal; rw [bitsToNatBig_eq_sum]
                  rw [Finset.mul_sum]
                  refine Finset.sum_bij
                    (fun b _ => ⟨blockOffset n m j + b.val - blockOffset n m (i.val + 2), by
                      have h1 := blockOffset_add_blockSize n m j
                      have h2 := blockOffset_le n m (j + 1)
                      have hb := b.isLt; omega⟩)
                    (fun b _ => by
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                      have h1 := blockOffset_add_blockSize n m j
                      have hb := b.isLt; omega)
                    (fun b₁ _ b₂ _ h => by
                      have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
                    (fun a ha => by
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
                      have h1 := blockOffset_add_blockSize n m j
                      refine ⟨⟨blockOffset n m (i.val + 2) + a.val - blockOffset n m j, by omega⟩,
                        Finset.mem_univ _, ?_⟩
                      ext; dsimp; omega)
                    (fun b _ => by
                      have hltb : blockOffset n m j + b.val - blockOffset n m (i.val + 2) <
                          tailLen := by
                        have h1 := blockOffset_add_blockSize n m j
                        have h2 := blockOffset_le n m (j + 1)
                        have hb := b.isLt; omega
                      have hbit :
                          tailBits
                              ⟨blockOffset n m j + b.val - blockOffset n m (i.val + 2), hltb⟩ =
                            x (blockSliceEmb n m j b) := by
                        dsimp only [tailBits]
                        congr 1; ext; rw [blockSliceEmb, blockEmb_apply_val]; dsimp; omega
                      rw [hbit]
                      simp only [Function.comp_apply, mul_ite, mul_zero]
                      split_ifs
                      · rw [← pow_add]
                        congr 1
                        have h1 := blockOffset_add_blockSize n m j
                        have h2 := blockOffset_le n m (j + 1)
                        have hb := b.isLt; omega
                      · rfl)
                rw [Finset.sum_congr rfl hpart, ← Finset.sum_biUnion]
                · rw [bitsToNatBig_eq_sum]
                  congr 1
                  ext a
                  simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter,
                    Finset.mem_univ, true_and, iff_true]
                  let pos := blockOffset n m (i.val + 2) + a.val
                  have hpos_lt : pos < n := by
                    have := blockOffset_le n m (i.val + 2); have := a.isLt; omega
                  refine ⟨pos / m, ⟨?_, ?_⟩, ?_, ?_⟩
                  · have hbo_i2 : blockOffset n m (i.val + 2) = (i.val + 2) * m := by
                      unfold blockOffset
                      have h1 := blockOffset_le n m (i.val + 2)
                      have h2 : (i.val + 2) * m < n := by
                        have hm0 : 0 < m := by omega
                        have hle : i.val + 3 ≤ (n + m - 1) / m := hi2
                        have h3 := (Nat.mul_le_mul_right m hle).trans (Nat.div_mul_le_self _ _)
                        have hmul : (i.val + 3) * m = (i.val + 2) * m + m := by ring
                        omega
                      exact min_eq_left h2.le
                    have hge : (i.val + 2) * m ≤ pos := by omega
                    exact (Nat.le_div_iff_mul_le (by omega)).mpr hge
                  · unfold B numBlocks
                    have hm0 : 0 < m := by omega
                    have h2 : pos / m * m ≤ pos := Nat.div_mul_le_self pos m
                    have hmul : (pos / m + 1) * m = pos / m * m + m := by ring
                    have h4 : (pos / m + 1) * m ≤ n + m - 1 := by omega
                    have := (Nat.le_div_iff_mul_le hm0).mpr h4
                    omega
                  · unfold blockOffset
                    exact min_le_of_left_le (Nat.div_mul_le_self pos m)
                  · unfold blockOffset
                    exact lt_min (by
                      have hm0 : 0 < m := by omega
                      have hlt := Nat.lt_mul_div_succ pos hm0
                      have hcomm : (pos / m + 1) * m = m * (pos / m + 1) := mul_comm _ _
                      exact hcomm ▸ hlt) hpos_lt
                · intro j₁ _ j₂ _ hne
                  exact Finset.disjoint_left.mpr fun a ha₁ ha₂ => by
                    simp only [Finset.mem_filter] at ha₁ ha₂
                    have hmono : ∀ u v : ℕ, u < v → blockOffset n m (u + 1) ≤ blockOffset n m v :=
                      fun u v huv => min_le_min (Nat.mul_le_mul_right m huv) le_rfl
                    rcases lt_or_gt_of_ne hne with hlt | hgt
                    · have := hmono j₁ j₂ hlt; omega
                    · have := hmono j₂ j₁ hgt; omega
              rw [hsum_tail]
            have htail_eq : tail =
                ((∑ j ∈ Finset.Ico (i.val + 2) B,
                    2 ^ (n - blockOffset n m (j + 1)) * blockBigVal n m j x : ℕ) : ℝ) /
                  ((2 ^ (n - blockOffset n m i.val) : ℕ) : ℝ) := by
              unfold tail
              rw [Nat.cast_sum, Finset.sum_div]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hge : i.val + 2 ≤ j := (Finset.mem_Ico.mp hj).1
              have hbo1 : blockOffset n m i.val ≤ blockOffset n m (j + 1) :=
                min_le_min (Nat.mul_le_mul_right m (by omega)) le_rfl
              have hbo2' : blockOffset n m (j + 1) ≤ n := blockOffset_le n m (j + 1)
              have hexp : (n - blockOffset n m (j + 1)) +
                  (blockOffset n m (j + 1) - blockOffset n m i.val) =
                  n - blockOffset n m i.val := by
                omega
              push_cast
              have hpow : (2 : ℝ) ^ (n - blockOffset n m i.val) =
                  (2 : ℝ) ^ (n - blockOffset n m (j + 1)) *
                    (2 : ℝ) ^ (blockOffset n m (j + 1) - blockOffset n m i.val) := by
                rw [← pow_add, hexp]
              rw [hpow]
              have ha : (2 : ℝ) ^ (n - blockOffset n m (j + 1)) ≠ 0 := by positivity
              have hb : (2 : ℝ) ^ (blockOffset n m (j + 1) - blockOffset n m i.val) ≠ 0 := by
                positivity
              field_simp [ha, hb]
            rw [htail_eq]
            have hnum_le : ((∑ j ∈ Finset.Ico (i.val + 2) B,
                2 ^ (n - blockOffset n m (j + 1)) * blockBigVal n m j x : ℕ) : ℝ) ≤
                ((2 ^ (n - blockOffset n m (i.val + 2)) : ℕ) : ℝ) :=
              Nat.cast_le.mpr hbound_nat.le
            have hden_eq : ((2 ^ (n - blockOffset n m i.val) : ℕ) : ℝ) =
                ((2 ^ (n - blockOffset n m (i.val + 2)) : ℕ) : ℝ) * ((2 ^ (2 * m) : ℕ) : ℝ) := by
              have hbo_le : blockOffset n m (i.val + 2) ≤ n := blockOffset_le n m (i.val + 2)
              have hbo_le2 : blockOffset n m i.val ≤ blockOffset n m (i.val + 2) :=
                min_le_min (Nat.mul_le_mul_right m (by omega)) le_rfl
              have hexp : (n - blockOffset n m (i.val + 2)) + 2 * m =
                  n - blockOffset n m i.val := by omega
              rw [← Nat.cast_mul, ← pow_add, hexp]
            rw [hden_eq]
            have ha : (0 : ℝ) < ((2 ^ (n - blockOffset n m (i.val + 2)) : ℕ) : ℝ) := by positivity
            have hb : (0 : ℝ) < ((2 ^ (2 * m) : ℕ) : ℝ) := by positivity
            calc _ ≤ ((2 ^ (n - blockOffset n m (i.val + 2)) : ℕ) : ℝ) /
                  (((2 ^ (n - blockOffset n m (i.val + 2)) : ℕ) : ℝ) *
                    ((2 ^ (2 * m) : ℕ) : ℝ)) := by
                  gcongr
              _ = ((2 ^ (2 * m) : ℕ) : ℝ)⁻¹ := by field_simp [ha.ne', hb.ne']
          -- Compute `‖u i a - v i a‖² ≤ (1 / 2^m) * (2π * tail * Y_i)²`.
          have hdiff : ∀ a : Fin (blockSize n m i.val) → Bool,
              ‖u i a - v i a‖ ^ 2 ≤
                ((2 ^ m : ℕ) : ℝ)⁻¹ *
                  ((2 * π / ((2 ^ (2 * m) : ℕ) : ℝ)) ^ 2 * ((bitsToNatLittle a : ℝ) ^ 2)) := by
            intro a
            unfold u v
            rw [ite_eq_left (by omega : i.val + 1 < B)]
            -- Factor out `u i a` (which has norm `1 / √(2^m)`).
            have hsum_split :
                ∑ j ∈ Finset.Ico i.val B,
                  (blockBigVal n m j x : ℂ) /
                    ((2 ^ (blockOffset n m (j + 1) - blockOffset n m i.val) : ℕ) : ℂ) =
                ((blockBigVal n m i.val x : ℂ) / ((2 ^ blockSize n m i.val : ℕ) : ℂ) +
                  (blockBigVal n m (i.val + 1) x : ℂ) / ((2 ^ adjPairSize n m i.val : ℕ) : ℂ)) +
                (tail : ℂ) := by
              have hsp : Finset.Ico i.val B =
                  {i.val, i.val + 1} ∪ Finset.Ico (i.val + 2) B := by
                ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert,
                  Finset.mem_singleton]; omega
              have hdj : Disjoint ({i.val, i.val + 1} : Finset ℕ) (Finset.Ico (i.val + 2) B) := by
                rw [Finset.disjoint_left]; intro j hj₁ hj₂
                simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at hj₁ hj₂
                omega
              rw [hsp, Finset.sum_union hdj,
                Finset.sum_pair (by omega : i.val ≠ i.val + 1)]
              have hd0 : blockOffset n m (i.val + 1) - blockOffset n m i.val =
                  blockSize n m i.val := by
                have := blockOffset_add_blockSize n m i.val; omega
              have hd1 : blockOffset n m (i.val + 2) - blockOffset n m i.val =
                  adjPairSize n m i.val := by
                unfold adjPairSize
                have h1 := blockOffset_add_blockSize n m i.val
                have h2 : blockOffset n m (i.val + 1) + blockSize n m (i.val + 1) =
                    blockOffset n m (i.val + 2) := blockOffset_add_blockSize n m (i.val + 1)
                omega
              rw [hd0, hd1]
              congr 1
              simp only [tail, Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_natCast]
            rw [hsum_split]
            set α_r : ℝ := 2 * π *
              ((blockBigVal n m i.val x : ℝ) / ((2 ^ blockSize n m i.val : ℕ) : ℝ) +
                (blockBigVal n m (i.val + 1) x : ℝ) / ((2 ^ adjPairSize n m i.val : ℕ) : ℝ)) *
              (bitsToNatLittle a : ℝ)
            set β_r : ℝ := 2 * π * tail * (bitsToNatLittle a : ℝ)
            have hfac :
                ((Real.sqrt ((2 ^ blockSize n m i.val : ℕ) : ℝ) : ℂ))⁻¹ *
                  Complex.exp (2 * π * Complex.I *
                    ((blockBigVal n m i.val x : ℂ) / ((2 ^ blockSize n m i.val : ℕ) : ℂ) +
                      (blockBigVal n m (i.val + 1) x : ℂ) / ((2 ^ adjPairSize n m i.val : ℕ) : ℂ)) *
                    (bitsToNatLittle a : ℂ)) -
                ((Real.sqrt ((2 ^ blockSize n m i.val : ℕ) : ℝ) : ℂ))⁻¹ *
                  Complex.exp (2 * π * Complex.I *
                    ((blockBigVal n m i.val x : ℂ) / ((2 ^ blockSize n m i.val : ℕ) : ℂ) +
                      (blockBigVal n m (i.val + 1) x : ℂ) / ((2 ^ adjPairSize n m i.val : ℕ) : ℂ) +
                      (tail : ℂ)) * (bitsToNatLittle a : ℂ)) =
                ((Real.sqrt ((2 ^ blockSize n m i.val : ℕ) : ℝ) : ℂ))⁻¹ *
                  Complex.exp ((α_r : ℂ) * Complex.I) *
                  ((1 : ℂ) - Complex.exp (Complex.I * (β_r : ℂ))) := by
              have h1 : 2 * π * Complex.I *
                  ((blockBigVal n m i.val x : ℂ) / ((2 ^ blockSize n m i.val : ℕ) : ℂ) +
                    (blockBigVal n m (i.val + 1) x : ℂ) / ((2 ^ adjPairSize n m i.val : ℕ) : ℂ)) *
                  (bitsToNatLittle a : ℂ) = (α_r : ℂ) * Complex.I := by
                simp only [α_r]; push_cast; ring
              have h2 : 2 * π * Complex.I *
                  ((blockBigVal n m i.val x : ℂ) / ((2 ^ blockSize n m i.val : ℕ) : ℂ) +
                    (blockBigVal n m (i.val + 1) x : ℂ) / ((2 ^ adjPairSize n m i.val : ℕ) : ℂ) +
                    (tail : ℂ)) * (bitsToNatLittle a : ℂ) =
                  (α_r : ℂ) * Complex.I + Complex.I * (β_r : ℂ) := by
                simp only [α_r, β_r]; push_cast; ring
              rw [h1, h2, Complex.exp_add]
              ring
            have hpow_si : ((2 ^ blockSize n m i.val : ℕ) : ℝ) = ((2 ^ m : ℕ) : ℝ) := by rw [hsi]
            rw [hfac, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow,
              norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
              inv_pow, Real.sq_sqrt (by positivity), hpow_si]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hchord : ‖(1 : ℂ) - Complex.exp (Complex.I * (β_r : ℂ))‖ ≤ |β_r| :=
              norm_one_sub_exp_I_mul_le β_r
            have hβ_nn : 0 ≤ β_r := by positivity
            have hβ_le : β_r ≤ 2 * π / ((2 ^ (2 * m) : ℕ) : ℝ) * (bitsToNatLittle a : ℝ) := by
              simp only [β_r]
              have := mul_le_mul_of_nonneg_left htail_le (by positivity : 0 ≤ 2 * π)
              have := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (bitsToNatLittle a))
              linarith [show 2 * π * ((2 ^ (2 * m) : ℕ) : ℝ)⁻¹ * (bitsToNatLittle a : ℝ) =
                2 * π / ((2 ^ (2 * m) : ℕ) : ℝ) * (bitsToNatLittle a : ℝ) by ring]
            have hsq : ‖(1 : ℂ) - Complex.exp (Complex.I * (β_r : ℂ))‖ ^ 2 ≤
                (2 * π / ((2 ^ (2 * m) : ℕ) : ℝ) * (bitsToNatLittle a : ℝ)) ^ 2 := by
              have hle : ‖(1 : ℂ) - Complex.exp (Complex.I * (β_r : ℂ))‖ ≤
                  2 * π / ((2 ^ (2 * m) : ℕ) : ℝ) * (bitsToNatLittle a : ℝ) := by
                calc ‖(1 : ℂ) - Complex.exp (Complex.I * (β_r : ℂ))‖
                    ≤ |β_r| := hchord
                  _ = β_r := abs_of_nonneg hβ_nn
                  _ ≤ _ := hβ_le
              exact pow_le_pow_left₀ (norm_nonneg _) hle 2
            simpa only [mul_pow] using hsq
          -- Sum over `a : Fin (blockSize i) → Bool` (`bitsToNatLittle` ranges over `0..2^m - 1`).
          have hsum_sq : ∑ a : Fin (blockSize n m i.val) → Bool, ((bitsToNatLittle a : ℝ) ^ 2) =
              ∑ k ∈ Finset.range (2 ^ m), ((k : ℝ) ^ 2) := by
            have hrange : Finset.range (2 ^ m) = Finset.range (2 ^ blockSize n m i.val) := by
              rw [hsi]
            rw [hrange]
            refine Finset.sum_bij (fun a _ => bitsToNatLittle a)
              (fun a _ => Finset.mem_range.mpr (bitsToNatLittle_lt a))
              (fun a _ b _ h => by
                rw [← natToBitsLittle_bitsToNatLittle a, ← natToBitsLittle_bitsToNatLittle b, h])
              (fun k hk => ⟨natToBitsLittle (blockSize n m i.val) k, Finset.mem_univ _,
                bitsToNatLittle_natToBitsLittle _ (Finset.mem_range.mp hk)⟩)
              (fun _ _ => rfl)
          calc ∑ a : Fin (blockSize n m i.val) → Bool, ‖u i a - v i a‖ ^ 2
              ≤ ∑ a : Fin (blockSize n m i.val) → Bool,
                  ((2 ^ m : ℕ) : ℝ)⁻¹ *
                    ((2 * π / ((2 ^ (2 * m) : ℕ) : ℝ)) ^ 2 * ((bitsToNatLittle a : ℝ) ^ 2)) :=
                Finset.sum_le_sum fun a _ => hdiff a
            _ = ((2 ^ m : ℕ) : ℝ)⁻¹ * (2 * π / ((2 ^ (2 * m) : ℕ) : ℝ)) ^ 2 *
                  ∑ a : Fin (blockSize n m i.val) → Bool, ((bitsToNatLittle a : ℝ) ^ 2) := by
                rw [← Finset.mul_sum, ← Finset.mul_sum, mul_assoc]
            _ = ((2 ^ m : ℕ) : ℝ)⁻¹ * (2 * π / ((2 ^ (2 * m) : ℕ) : ℝ)) ^ 2 *
                  ∑ k ∈ Finset.range (2 ^ m), ((k : ℝ) ^ 2) := by rw [hsum_sq]
            _ ≤ ((2 ^ m : ℕ) : ℝ)⁻¹ * (2 * π / ((2 ^ (2 * m) : ℕ) : ℝ)) ^ 2 *
                  (((2 ^ m : ℕ) : ℝ) ^ 3 / 3) := by
                gcongr
                exact sum_range_sq_le_cube_div_three (2 ^ m)
            _ = 4 * π ^ 2 / 3 / ((2 : ℝ) ^ m) ^ 2 := by
                have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
                have h22m : ((2 ^ (2 * m) : ℕ) : ℝ) = ((2 : ℝ) ^ m) ^ 2 := by
                  rw [Nat.cast_pow, Nat.cast_ofNat, mul_comm 2 m, pow_mul]
                rw [h22m]
                push_cast
                field_simp [h2m]
                ring
        · -- `i + 2 ≥ B`: no tail blocks after `i + 1`, so `u i = v i` and error is `0`!
          have heq_uv : ∀ a : Fin (blockSize n m i.val) → Bool, u i a = v i a := by
            intro a
            unfold u v
            congr 3
            by_cases hi1 : i.val + 1 < B
            · rw [ite_eq_left hi1]
              have hset : Finset.Ico i.val B = {i.val, i.val + 1} := by
                ext j; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
              rw [hset, Finset.sum_pair (by omega : i.val ≠ i.val + 1)]
              have hd0 : blockOffset n m (i.val + 1) - blockOffset n m i.val =
                  blockSize n m i.val := by
                have := blockOffset_add_blockSize n m i.val; omega
              have hd1 : blockOffset n m (i.val + 2) - blockOffset n m i.val =
                  adjPairSize n m i.val := by
                unfold adjPairSize
                have h1 := blockOffset_add_blockSize n m i.val
                have h2 : blockOffset n m (i.val + 1) + blockSize n m (i.val + 1) =
                    blockOffset n m (i.val + 2) := blockOffset_add_blockSize n m (i.val + 1)
                omega
              rw [hd0, hd1]
            · rw [ite_eq_right hi1, add_zero]
              have hset : Finset.Ico i.val B = {i.val} := by
                ext j; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
              rw [hset, Finset.sum_singleton]
              have hd0 : blockOffset n m (i.val + 1) - blockOffset n m i.val =
                  blockSize n m i.val := by
                have := blockOffset_add_blockSize n m i.val; omega
              rw [hd0]
          simp only [heq_uv, sub_self, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero]
          positivity
      -- Combine via tensor-product telescoping!
      have htele := sqrt_sum_prod_sub_le u v hunit_u hunit_v
      have hsum_le : Real.sqrt (∑ f : ∀ i : Fin B, Fin (blockSize n m i.val) → Bool,
          ‖(∏ i : Fin B, u i (f i)) - (∏ i : Fin B, v i (f i))‖ ^ 2) ≤
          (B : ℝ) * (Real.sqrt (4 * π ^ 2 / 3) / (2 : ℝ) ^ m) := by
        calc _ ≤ ∑ i : Fin B, Real.sqrt (∑ a, ‖u i a - v i a‖ ^ 2) := htele
          _ ≤ ∑ _i : Fin B, (Real.sqrt (4 * π ^ 2 / 3) / (2 : ℝ) ^ m) :=
              Finset.sum_le_sum fun i _ => hblock_err i
          _ = (B : ℝ) * (Real.sqrt (4 * π ^ 2 / 3) / (2 : ℝ) ^ m) := by simp
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsum_le 2
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow, div_pow,
        Real.sq_sqrt (by positivity)] at hsq
      calc ∑ f : ∀ i : Fin B, Fin (blockSize n m i.val) → Bool, _
          ≤ (B : ℝ) ^ 2 * (4 * π ^ 2 / 3 / ((2 : ℝ) ^ m) ^ 2) := hsq
        _ = (4 * π ^ 2 / 3) * ((B : ℝ) / (2 : ℝ) ^ m) ^ 2 := by ring
    calc ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          ‖(linearApproxQftUnitary n m : Matrix _ _ ℂ) y x - (qftBitRev n : Matrix _ _ ℂ) y x‖ ^ 2
        ≤ ∑ _x : Fin n → Bool, ((4 * π ^ 2 / 3) * ((B : ℝ) / (2 : ℝ) ^ m) ^ 2) :=
          Finset.sum_le_sum fun x _ => hcol x
      _ = (4 * π ^ 2 / 3) * ((B : ℝ) / (2 : ℝ) ^ m) ^ 2 * ((2 ^ n : ℕ) : ℝ) := by
          simp [Fintype.card_pi, mul_comm]

/-- **Lemma 4 (Frobenius error of linear-depth approximate QFT, `lem:aqft-error`)**:
For all `n ≥ 1` and `m ≥ 1`, letting `QFT'` be the unitary induced by Algorithm 3 (`alg:aqft`)
with block size `m`,
`(2^n)⁻¹ ‖QFT' - QFT‖_F² ≤ (4π² / 3) · ⌈n / m⌉ / 2^m`. -/
theorem linearApproxQft_frobenius_error {n m : ℕ} (hm : 1 ≤ m) :
    frobeniusErrorSq (unitaryEquiv (qftBitRev n))
        (unitaryEquiv (linearApproxQftUnitary n m)) ≤
      (4 * π ^ 2 / 3) * (Nat.ceil ((n : ℝ) / (m : ℝ)) : ℝ) / (2 : ℝ) ^ m := by
  rw [← numBlocks_eq_ceil hm]
  set r : ℝ := (numBlocks n m : ℝ) / (2 : ℝ) ^ m
  have hr_nn : 0 ≤ r := by positivity
  by_cases hr1 : r ≤ 1
  · -- When `B / 2^m ≤ 1`, `(B / 2^m)² ≤ B / 2^m`, so the sharper bound implies Lemma 4!
    have hsq : r ^ 2 ≤ r := by nlinarith
    calc frobeniusErrorSq (unitaryEquiv (qftBitRev n)) (unitaryEquiv (linearApproxQftUnitary n m))
        ≤ (4 * π ^ 2 / 3) * r ^ 2 := linearApproxQft_frobenius_sq_sharp hm
      _ ≤ (4 * π ^ 2 / 3) * r := by gcongr
      _ = (4 * π ^ 2 / 3) * (numBlocks n m : ℝ) / (2 : ℝ) ^ m := by simp only [r]; ring
  · -- When `B / 2^m > 1`, unitarity gives `frobeniusErrorSq ≤ 4 < 4π² / 3 < (4π² / 3) · (B / 2^m)`!
    push Not at hr1
    have h4 := frobeniusErrorSq_le_four (unitaryEquiv (qftBitRev n))
      (unitaryEquiv (linearApproxQftUnitary n m))
    have hpi : (3 : ℝ) < π := Real.pi_gt_three
    have hconst : (4 : ℝ) ≤ 4 * π ^ 2 / 3 := by nlinarith
    calc frobeniusErrorSq (unitaryEquiv (qftBitRev n)) (unitaryEquiv (linearApproxQftUnitary n m))
        ≤ 4 := h4
      _ ≤ 4 * π ^ 2 / 3 := hconst
      _ ≤ (4 * π ^ 2 / 3) * r := le_mul_of_one_le_right (by positivity) hr1.le
      _ = (4 * π ^ 2 / 3) * (numBlocks n m : ℝ) / (2 : ℝ) ^ m := by simp only [r]; ring

end ActionFormulas

end Papers.arxiv_2505_00701

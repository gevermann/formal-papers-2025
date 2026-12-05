module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Garimella, Negar Neda, Austin Ebel,
   Nandan Kumar Jha, Brandon Reagen, "Network and Compiler Optimizations for Efficient Linear
   Algebra Kernels in Private Transformer Inference", arXiv:2512.11135,
   https://arxiv.org/abs/2512.11135. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2512_11135.CKKS

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ciphertext-Ciphertext Matrix-Matrix Multiplication in Self-Attention

Formalizes Section 4 (`main.tex:378-413`, Figure 4) of Garimella, Neda, Ebel, Jha, and Reagen,
*Network and Compiler Optimizations for Efficient Linear Algebra Kernels in Private Transformer
Inference* (`arXiv:2512.11135`):

- **Outer-product decomposition (`main.tex:389`)**: proves `mul_eq_sum_outerProduct` expressing
  `A * B` for `A ∈ R^{n × m}`, `B ∈ R^{m × p}` as `∑ i : Fin m, Matrix.vecMulVec (col A i) (B i)`.
  Includes compiling counterexample `outerProduct_sum_p_counterexample` to the paper's printed
  upper limit `p - 1` (`main.tex:389`) when `m ≠ p`.
- **Row-major encoding, binary extraction masks, alignment rotations, and iterative recursive
  doubling (`main.tex:391-405`)**: proves exact alignment (`alignedCol_apply`, `alignedRow_apply`),
  exact iterative doubling replication (`repCol_alignedCol_apply`, `repRow_alignedRow_apply`) over
  `k = log₂ d` steps (`i = 0, ..., k - 1`), and full algebraic correctness
  `ctMatMulVec_eq_rowMajorEncode` for every power of two `d = 2^k` and slot count `n ≥ d²`.
- **Compiled-source replication counterexamples (`main.tex:398-399`)**: proves concrete `d = 4`,
  `n = 16` counterexamples showing that both the printed non-iterative flat sum
  `v + ∑_{i=0}^{log₂ d} roll(v, 2^i)` (`literal_flat_sum_col_counterexample`,
  `literal_flat_sum_row_counterexample`) and an extra `(log₂ d + 1)`-th doubling iteration
  (`extra_iteration_doubling_counterexample`) fail to replicate a column/row correctly.
- **Compiled straight-line CKKS program (`ctMatMulProg`)**: proves exact evaluation to
  `rowMajorEncode (A * B)` (`evalProg_ctMatMulProg`) with exact operation counts matching
  `main.tex:384, 405-406`: `2 * d` PT-CT multiplications, `d` CT-CT multiplications,
  `2 * d * (1 + log₂ d) - 2` rotations, and multiplicative depth `2`.
-/

public section

namespace Papers.arxiv_2512_11135

open scoped BigOperators Matrix

/-! ### Section 4: Outer-Product Matrix Multiplication Identity and Summation-Limit Note -/

/-- Outer-product matrix multiplication identity (`main.tex:389`, repaired upper limit `m - 1`):
for `A ∈ R^{n × m}` and `B ∈ R^{m × p}`, `A * B = ∑_{i=0}^{m-1} A_i ⊗ B_i` using Mathlib's
canonical `Matrix.vecMulVec`. -/
theorem mul_eq_sum_outerProduct {n m p : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin m) R) (B : Matrix (Fin m) (Fin p) R) :
    A * B = ∑ i : Fin m, Matrix.vecMulVec (fun r ↦ A r i) (B i) := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Counterexample to the printed summation limit `∑_{i=0}^{p-1} A_i ⊗ B_i` in `main.tex:389`
for rectangular matrices `A ∈ ℝ^{n × m}`, `B ∈ ℝ^{m × p}` when `p < m`: for `n = 1, m = 2, p = 1`,
`A = [1, 1]`, `B = [1, 1]ᵀ`, summing only `i < p = 1` gives `[1] ≠ [2] = A * B`. -/
theorem outerProduct_sum_p_counterexample :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℤ) (B : Matrix (Fin 2) (Fin 1) ℤ),
      (∑ i : Fin 1,
        Matrix.vecMulVec (fun r ↦ A r ⟨i.val, by omega⟩) (B ⟨i.val, by omega⟩)) ≠ A * B := by
  refine ⟨Matrix.of fun _ _ ↦ 1, Matrix.of fun _ _ ↦ 1, ?_⟩
  intro h
  have h0 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℤ ↦ M 0 0) h
  revert h0
  decide

/-! ### Section 4: Row-Major Encoding, Binary Extraction Masks, and Alignment -/

/-- Row-major packing of a `d × d` matrix into the first `d²` slots of an `n`-slot vector
(`main.tex:391`). -/
@[expose] def rowMajorEncode {d n : ℕ} {R : Type*} [Zero R]
    (M : Matrix (Fin d) (Fin d) R) (hd : 0 < d) : Fin n → R :=
  fun s ↦
    if hs : s.val < d * d then
      M ⟨s.val / d, Nat.div_lt_of_lt_mul hs⟩ ⟨s.val % d, Nat.mod_lt _ hd⟩
    else 0

/-- Binary plaintext mask extracting column `j` of a row-major `d × d` matrix packed into `n`
slots (`main.tex:393`): `1` at slots `r * d + j` (`0 ≤ r < d`) and `0` elsewhere. -/
@[expose] def colMask {d n : ℕ} {R : Type*} [Zero R] [One R] (j : Fin d) : Fin n → R :=
  fun s ↦ if s.val < d * d ∧ s.val % d = j.val then 1 else 0

/-- Binary plaintext mask extracting row `j` of a row-major `d × d` matrix packed into `n` slots
(`main.tex:393`): `1` at slots `j * d + c` (`0 ≤ c < d`) and `0` elsewhere. -/
@[expose] def rowMask {d n : ℕ} {R : Type*} [Zero R] [One R] (j : Fin d) : Fin n → R :=
  fun s ↦ if s.val < d * d ∧ s.val / d = j.val then 1 else 0

/-- Extracted and aligned column `j` of `A` (`main.tex:393, 404`): mask column `j` and left-rotate
by `j` so column entries sit at slot indices `0, d, 2d, ..., (d - 1)d`. -/
@[expose] def alignedCol {d n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin d) (Fin d) R) (hd : 0 < d) (j : Fin d) : Fin n → R :=
  cyclicRot (colMask (n := n) j * rowMajorEncode (n := n) A hd) (j.val : ℤ)

/-- Extracted and aligned row `j` of `B` (`main.tex:393, 404`): mask row `j` and left-rotate by
`d * j` so row entries sit at slot indices `0, 1, ..., d - 1`. -/
@[expose] def alignedRow {d n : ℕ} {R : Type*} [Semiring R]
    (B : Matrix (Fin d) (Fin d) R) (hd : 0 < d) (j : Fin d) : Fin n → R :=
  cyclicRot (rowMask (n := n) j * rowMajorEncode (n := n) B hd) ((d * j.val : ℕ) : ℤ)

/-- Exact slot characterization of `alignedCol`: for `n ≥ d²`, slot `s` holds `A (s / d) j` iff
`s < d²` and `s % d = 0`, and `0` everywhere else (`main.tex:393, 404`). -/
theorem alignedCol_apply {d n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin d) (Fin d) R) (hd : 0 < d) (hn : d * d ≤ n) (j : Fin d) (s : Fin n) :
    alignedCol (n := n) A hd j s =
      if hs : s.val < d * d ∧ s.val % d = 0 then
        A ⟨s.val / d, Nat.div_lt_of_lt_mul hs.1⟩ j
      else 0 := by
  unfold alignedCol
  rw [cyclicRot_nat_apply, Pi.mul_apply]
  have hdd : d ≤ d * d := Nat.le_mul_of_pos_right d hd
  by_cases hs : s.val < d * d ∧ s.val % d = 0
  · simp only [hs]
    have hq : s.val / d < d := Nat.div_lt_of_lt_mul hs.1
    have hmul_eq : s.val = d * (s.val / d) := by
      have hdiv := Nat.div_add_mod s.val d
      omega
    have hsum_lt_dd : s.val + j.val < d * d := by
      have h1 : d * (s.val / d) + j.val < d * (s.val / d + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        exact Nat.add_lt_add_left j.isLt _
      have h2 : d * (s.val / d + 1) ≤ d * d := Nat.mul_le_mul_left d hq
      omega
    have ht_eq : (s.val + j.val) % n = s.val + j.val :=
      Nat.mod_eq_of_lt (lt_of_lt_of_le hsum_lt_dd hn)
    have ht_div : (s.val + j.val) / d = s.val / d := by
      conv_lhs => rw [hmul_eq]
      rw [Nat.mul_add_div hd, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have ht_mod : (s.val + j.val) % d = j.val := by
      conv_lhs => rw [hmul_eq]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    simp only [colMask, rowMajorEncode, ht_eq, hsum_lt_dd, ht_mod, ht_div, and_self, ite_true,
      dite_true, one_mul]
  · simp only [hs, dite_false]
    suffices hnot : ¬((s.val + j.val) % n < d * d ∧ (s.val + j.val) % n % d = j.val) by
      simp [colMask, hnot]
    intro ⟨ht_lt, ht_mod⟩
    by_cases hwrap : s.val + j.val < n
    · have ht_eq : (s.val + j.val) % n = s.val + j.val := Nat.mod_eq_of_lt hwrap
      rw [ht_eq] at ht_lt ht_mod
      have hs_lt : s.val < d * d := by omega
      have hmod0 : s.val % d = 0 := by
        have h1 : (s.val % d + j.val % d) % d = j.val := by
          rw [← Nat.add_mod, ht_mod]
        rw [Nat.mod_eq_of_lt j.isLt] at h1
        have hlt_s : s.val % d < d := Nat.mod_lt _ hd
        have hlt_j : j.val < d := j.isLt
        by_cases hsum : s.val % d + j.val < d
        · rw [Nat.mod_eq_of_lt hsum] at h1
          omega
        · have hge : d ≤ s.val % d + j.val := by omega
          have hsub : (s.val % d + j.val) % d = s.val % d + j.val - d := by
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at h1
          omega
      exact hs ⟨hs_lt, hmod0⟩
    · have hge : n ≤ s.val + j.val := by omega
      have hs_lt_n : s.val < n := s.isLt
      have hj_lt_n : j.val < n := lt_of_lt_of_le (lt_of_lt_of_le j.isLt hdd) hn
      have ht_eq : (s.val + j.val) % n = s.val + j.val - n := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [ht_eq] at ht_mod
      have ht_lt_j : s.val + j.val - n < j.val := by omega
      have ht_mod_eq : (s.val + j.val - n) % d = s.val + j.val - n :=
        Nat.mod_eq_of_lt (lt_trans ht_lt_j j.isLt)
      omega

/-- Exact slot characterization of `alignedRow`: for `n ≥ d²`, slot `s` holds `B j s` iff
`s < d`, and `0` everywhere else (`main.tex:393, 404`). -/
theorem alignedRow_apply {d n : ℕ} {R : Type*} [Semiring R]
    (B : Matrix (Fin d) (Fin d) R) (hd : 0 < d) (hn : d * d ≤ n) (j : Fin d) (s : Fin n) :
    alignedRow (n := n) B hd j s =
      if hs : s.val < d then B j ⟨s.val, hs⟩ else 0 := by
  unfold alignedRow
  rw [cyclicRot_nat_apply, Pi.mul_apply]
  by_cases hs : s.val < d
  · simp only [hs, dite_true]
    have hsum_lt_dd : s.val + d * j.val < d * d := by
      have h1 : d * j.val + s.val < d * (j.val + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        exact Nat.add_lt_add_left hs _
      have h2 : d * (j.val + 1) ≤ d * d := Nat.mul_le_mul_left d j.isLt
      omega
    have ht_eq : (s.val + d * j.val) % n = s.val + d * j.val :=
      Nat.mod_eq_of_lt (lt_of_lt_of_le hsum_lt_dd hn)
    have ht_div : (s.val + d * j.val) / d = j.val := by
      rw [Nat.add_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt hs, Nat.add_zero]
    have ht_mod : (s.val + d * j.val) % d = s.val := by
      rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
    simp only [rowMask, rowMajorEncode, ht_eq, hsum_lt_dd, ht_div, ht_mod, and_self, ite_true,
      dite_true, one_mul]
  · simp only [hs, dite_false]
    suffices hnot : ¬((s.val + d * j.val) % n < d * d ∧ (s.val + d * j.val) % n / d = j.val) by
      simp [rowMask, hnot]
    intro ⟨ht_lt, ht_div⟩
    have ht_bounds : d * j.val ≤ (s.val + d * j.val) % n ∧
        (s.val + d * j.val) % n < d * j.val + d := by
      have hdm := Nat.div_add_mod ((s.val + d * j.val) % n) d
      have hmod_lt : (s.val + d * j.val) % n % d < d := Nat.mod_lt _ hd
      rw [ht_div] at hdm
      omega
    by_cases hwrap : s.val + d * j.val < n
    · have ht_eq : (s.val + d * j.val) % n = s.val + d * j.val := Nat.mod_eq_of_lt hwrap
      rw [ht_eq] at ht_bounds
      omega
    · have hge : n ≤ s.val + d * j.val := by omega
      have hdj_lt : d * j.val < d * d := Nat.mul_lt_mul_of_pos_left j.isLt hd
      have hs_lt : s.val < n := s.isLt
      have ht_eq : (s.val + d * j.val) % n = s.val + d * j.val - n := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [ht_eq] at ht_bounds
      omega

/-! ### Section 4: Iterative Recursive-Doubling Replication and Source-Formula Counterexamples -/

/-- Iterative recursive-doubling replication (`main.tex:394-401`, repaired from flat sum to
sequential doubling over `t = 0, ..., k - 1`): step `i` adds `v` to its right-roll by
`stride * 2^i` (`cyclicRot v (-(stride * 2^i))`). -/
@[expose] def repDouble {n : ℕ} {R : Type*} [Add R] (stride : ℕ) (v : Fin n → R) :
    ℕ → (Fin n → R)
  | 0 => v
  | t + 1 => repDouble stride v t + cyclicRot (repDouble stride v t) (-((stride * 2 ^ t : ℕ) : ℤ))

/-- Helper for right-shift index arithmetic: for `s < n` and `shift < n`, the right-rotated index
`((s - shift) mod n).toNat` equals `s - shift` if `shift ≤ s`, and `n + s - shift` otherwise. -/
private theorem cyclicIndex_neg_nat_val {n : ℕ} (s : Fin n) {shift : ℕ} (hshift : shift < n) :
    (cyclicIndex s (-(shift : ℤ))).val =
      if shift ≤ s.val then s.val - shift else n + s.val - shift := by
  rw [cyclicIndex_val]
  split_ifs with hle
  · have hnonneg : 0 ≤ (s.val : ℤ) + -(shift : ℤ) := by omega
    have hlt : (s.val : ℤ) + -(shift : ℤ) < (n : ℤ) := by have := s.isLt; omega
    rw [Int.emod_eq_of_lt hnonneg hlt]
    omega
  · have hge : 0 ≤ (n : ℤ) + ((s.val : ℤ) + -(shift : ℤ)) := by omega
    have hlt : (n : ℤ) + ((s.val : ℤ) + -(shift : ℤ)) < (n : ℤ) := by omega
    have hmod : ((s.val : ℤ) + -(shift : ℤ)) % (n : ℤ) =
        (n : ℤ) + ((s.val : ℤ) + -(shift : ℤ)) := by
      have hadd := Int.add_emod_left (n : ℤ) ((s.val : ℤ) + -(shift : ℤ))
      rw [← hadd]
      exact Int.emod_eq_of_lt hge hlt
    rw [hmod]
    omega

/-- Column-replication invariant (`main.tex:398`): after `t ≤ k` doubling steps with stride `1`,
each row `r < 2^k` has `A r j` replicated into its first `2^t` columns and `0` elsewhere
(for all slot counts `n ≥ (2^k)²`). -/
theorem repDouble_col_apply {k n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) (hn : 2 ^ k * 2 ^ k ≤ n)
    (j : Fin (2 ^ k)) {t : ℕ} (ht : t ≤ k) (s : Fin n) :
    repDouble 1 (alignedCol (n := n) A (Nat.two_pow_pos k) j) t s =
      if hs : s.val < 2 ^ k * 2 ^ k ∧ s.val % 2 ^ k < 2 ^ t then
        A ⟨s.val / 2 ^ k, Nat.div_lt_of_lt_mul hs.1⟩ j
      else 0 := by
  have hd : 0 < 2 ^ k := Nat.two_pow_pos k
  induction t generalizing s with
  | zero =>
    simp only [repDouble, pow_zero, Nat.lt_one_iff]
    exact alignedCol_apply A hd hn j s
  | succ t ih =>
    simp only [repDouble, Pi.add_apply, cyclicRot_apply_index, Nat.one_mul]
    have hpow_le : 2 ^ (t + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) ht
    have h2t_le : 2 ^ t + 2 ^ t ≤ 2 ^ k := by
      have h : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
      omega
    have hshift_lt : 2 ^ t < n := by
      have hdd : 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.le_mul_of_pos_right (2 ^ k) hd
      omega
    rw [ih (by omega) s, ih (by omega) (cyclicIndex s (-((2 ^ t : ℕ) : ℤ)))]
    set s' := cyclicIndex s (-((2 ^ t : ℕ) : ℤ))
    have hs'_val : s'.val = if 2 ^ t ≤ s.val then s.val - 2 ^ t else n + s.val - 2 ^ t :=
      cyclicIndex_neg_nat_val s hshift_lt
    have hdiv_mod := Nat.div_add_mod s.val (2 ^ k)
    have hmod_lt : s.val % 2 ^ k < 2 ^ k := Nat.mod_lt _ hd
    have hdd_split : 2 ^ k * 2 ^ k = 2 ^ k * (2 ^ k - 1) + 2 ^ k := by
      zify [hd]
      ring
    by_cases h1 : s.val < 2 ^ k * 2 ^ k ∧ s.val % 2 ^ k < 2 ^ t
    · have h1' : s.val < 2 ^ k * 2 ^ k ∧ s.val % 2 ^ k < 2 ^ (t + 1) := ⟨h1.1, by omega⟩
      simp only [h1, h1']
      have hs'_zero : ¬(s'.val < 2 ^ k * 2 ^ k ∧ s'.val % 2 ^ k < 2 ^ t) := by
        intro ⟨hlo, hmo⟩
        by_cases hle : 2 ^ t ≤ s.val
        · simp only [hle, ite_true] at hs'_val
          have hqpos : 1 ≤ s.val / 2 ^ k := by
            cases hq : s.val / 2 ^ k with
            | zero =>
              rw [hq, Nat.mul_zero, Nat.zero_add] at hdiv_mod
              omega
            | succ _ => exact Nat.succ_pos _
          have hmul : 2 ^ k * (s.val / 2 ^ k) = 2 ^ k * (s.val / 2 ^ k - 1) + 2 ^ k := by
            zify [hqpos]
            ring
          have hs'_eq : s'.val = 2 ^ k * (s.val / 2 ^ k - 1) + (2 ^ k + s.val % 2 ^ k - 2 ^ t) := by
            omega
          have hrem_lt : 2 ^ k + s.val % 2 ^ k - 2 ^ t < 2 ^ k := by omega
          have hmod_s' : s'.val % 2 ^ k = 2 ^ k + s.val % 2 ^ k - 2 ^ t := by
            rw [hs'_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
          omega
        · simp only [hle, ite_false] at hs'_val
          have hs'_ge : 2 ^ k * (2 ^ k - 1) + 2 ^ t ≤ s'.val := by omega
          have hq_ge : 2 ^ k - 1 ≤ s'.val / 2 ^ k :=
            (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; omega)
          have hq_lt : s'.val / 2 ^ k < 2 ^ k := Nat.div_lt_of_lt_mul hlo
          have hq_eq : s'.val / 2 ^ k = 2 ^ k - 1 := by omega
          have hdm' := Nat.div_add_mod s'.val (2 ^ k)
          rw [hq_eq] at hdm'
          omega
      simp only [hs'_zero, dite_false, add_zero]
    · simp only [h1, dite_false, zero_add]
      by_cases h2 : s.val < 2 ^ k * 2 ^ k ∧ s.val % 2 ^ k < 2 ^ (t + 1)
      · simp only [h2]
        have hmod_ge : 2 ^ t ≤ s.val % 2 ^ k := by omega
        have hle : 2 ^ t ≤ s.val := by omega
        simp only [hle, ite_true] at hs'_val
        have hs'_eq : s'.val = 2 ^ k * (s.val / 2 ^ k) + (s.val % 2 ^ k - 2 ^ t) := by omega
        have hrem_lt : s.val % 2 ^ k - 2 ^ t < 2 ^ k := by omega
        have hs'_div : s'.val / 2 ^ k = s.val / 2 ^ k := by
          rw [hs'_eq, Nat.mul_add_div hd, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
        have hs'_mod : s'.val % 2 ^ k = s.val % 2 ^ k - 2 ^ t := by
          rw [hs'_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
        have hcond : s'.val < 2 ^ k * 2 ^ k ∧ s'.val % 2 ^ k < 2 ^ t := ⟨by omega, by omega⟩
        simp only [hcond, hs'_div]
      · simp only [h2, dite_false]
        have hs'_zero : ¬(s'.val < 2 ^ k * 2 ^ k ∧ s'.val % 2 ^ k < 2 ^ t) := by
          intro ⟨hlo, hmo⟩
          by_cases hsd : s.val < 2 ^ k * 2 ^ k
          · have hmod_ge : 2 ^ (t + 1) ≤ s.val % 2 ^ k := by omega
            have hle : 2 ^ t ≤ s.val := by omega
            simp only [hle, ite_true] at hs'_val
            have hs'_eq : s'.val = 2 ^ k * (s.val / 2 ^ k) + (s.val % 2 ^ k - 2 ^ t) := by omega
            have hrem_lt : s.val % 2 ^ k - 2 ^ t < 2 ^ k := by omega
            have hs'_mod : s'.val % 2 ^ k = s.val % 2 ^ k - 2 ^ t := by
              rw [hs'_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
            omega
          · have hle : 2 ^ t ≤ s.val := by
              have hdd : 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.le_mul_of_pos_right (2 ^ k) hd
              omega
            simp only [hle, ite_true] at hs'_val
            have hs'_ge : 2 ^ k * (2 ^ k - 1) + 2 ^ t ≤ s'.val := by omega
            have hq_ge : 2 ^ k - 1 ≤ s'.val / 2 ^ k :=
              (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; omega)
            have hq_lt : s'.val / 2 ^ k < 2 ^ k := Nat.div_lt_of_lt_mul hlo
            have hq_eq : s'.val / 2 ^ k = 2 ^ k - 1 := by omega
            have hdm' := Nat.div_add_mod s'.val (2 ^ k)
            rw [hq_eq] at hdm'
            omega
        simp only [hs'_zero, dite_false]

/-- Row-replication invariant (`main.tex:399`): after `t ≤ k` doubling steps with stride `d = 2^k`,
row `j` of `B` is replicated into the first `2^t` rows (`s < 2^t * d`) and `0` elsewhere
(for all slot counts `n ≥ d²`). -/
theorem repDouble_row_apply {k n : ℕ} {R : Type*} [Semiring R]
    (B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) (hn : 2 ^ k * 2 ^ k ≤ n)
    (j : Fin (2 ^ k)) {t : ℕ} (ht : t ≤ k) (s : Fin n) :
    repDouble (2 ^ k) (alignedRow (n := n) B (Nat.two_pow_pos k) j) t s =
      if s.val < 2 ^ t * 2 ^ k then
        B j ⟨s.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
      else 0 := by
  have hd : 0 < 2 ^ k := Nat.two_pow_pos k
  induction t generalizing s with
  | zero =>
    simp only [repDouble, pow_zero, Nat.one_mul]
    rw [alignedRow_apply B hd hn j s]
    by_cases hs : s.val < 2 ^ k
    · simp only [hs, dite_true, ite_true]
      congr 1
      exact Fin.ext (Nat.mod_eq_of_lt hs).symm
    · simp only [hs, dite_false, ite_false]
  | succ t ih =>
    simp only [repDouble, Pi.add_apply, cyclicRot_apply_index]
    have hpow_le : 2 ^ (t + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) ht
    have h2t_le : 2 ^ t + 2 ^ t ≤ 2 ^ k := by
      have h : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
      omega
    have hshift_lt : 2 ^ k * 2 ^ t < n := by
      have h1 : 2 ^ k * 2 ^ t < 2 ^ k * 2 ^ k := Nat.mul_lt_mul_of_pos_left (by omega) hd
      exact lt_of_lt_of_le h1 hn
    rw [ih (by omega) s, ih (by omega) (cyclicIndex s (-((2 ^ k * 2 ^ t : ℕ) : ℤ)))]
    set s' := cyclicIndex s (-((2 ^ k * 2 ^ t : ℕ) : ℤ))
    have hs'_val : s'.val = if 2 ^ k * 2 ^ t ≤ s.val then s.val - 2 ^ k * 2 ^ t
        else n + s.val - 2 ^ k * 2 ^ t :=
      cyclicIndex_neg_nat_val s hshift_lt
    have h2mul : 2 ^ (t + 1) * 2 ^ k = 2 ^ t * 2 ^ k + 2 ^ t * 2 ^ k := by ring
    have hcomm : 2 ^ k * 2 ^ t = 2 ^ t * 2 ^ k := Nat.mul_comm (2 ^ k) (2 ^ t)
    by_cases h1 : s.val < 2 ^ t * 2 ^ k
    · have h1' : s.val < 2 ^ (t + 1) * 2 ^ k := by omega
      simp only [h1, h1', ite_true]
      have hnot_le : ¬(2 ^ k * 2 ^ t ≤ s.val) := by omega
      simp only [hnot_le, ite_false] at hs'_val
      have hs'_ge : 2 ^ t * 2 ^ k ≤ s'.val := by
        have hdd : 2 ^ t * 2 ^ k + 2 ^ t * 2 ^ k ≤ 2 ^ k * 2 ^ k := by
          have : (2 ^ t + 2 ^ t) * 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) h2t_le
          linarith
        omega
      have hnot' : ¬(s'.val < 2 ^ t * 2 ^ k) := by omega
      simp only [hnot', ite_false, add_zero]
    · simp only [h1, ite_false, zero_add]
      have hle : 2 ^ k * 2 ^ t ≤ s.val := by omega
      simp only [hle, ite_true] at hs'_val
      by_cases h2 : s.val < 2 ^ (t + 1) * 2 ^ k
      · simp only [h2, ite_true]
        have hs'_lt : s'.val < 2 ^ t * 2 ^ k := by omega
        simp only [hs'_lt, ite_true]
        have hmod_eq : s'.val % 2 ^ k = s.val % 2 ^ k := by
          have hs_eq : s.val = 2 ^ k * 2 ^ t + s'.val := by omega
          rw [hs_eq, Nat.mul_add_mod]
        congr 1
        exact Fin.ext hmod_eq
      · simp only [h2, ite_false]
        have hnot' : ¬(s'.val < 2 ^ t * 2 ^ k) := by omega
        simp only [hnot', ite_false]

/-- Ciphertext-ciphertext matrix-matrix multiplication via `d = 2^k` aligned outer products
(`main.tex:384, 391-405`). -/
@[expose] def ctMatMulVec {k n : ℕ} {R : Type*} [Semiring R]
    (A B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) : Fin n → R :=
  ∑ j : Fin (2 ^ k),
    repDouble 1 (alignedCol (n := n) A (Nat.two_pow_pos k) j) k *
      repDouble (2 ^ k) (alignedRow (n := n) B (Nat.two_pow_pos k) j) k

/-- Exact algebraic correctness of Section 4's ciphertext-ciphertext matrix-matrix multiplication
(`main.tex:384, 391-405`): for any power of two `d = 2^k` and slot count `n ≥ d²`,
`ctMatMulVec A B = rowMajorEncode (A * B)`. -/
theorem ctMatMulVec_eq_rowMajorEncode {k n : ℕ} {R : Type*} [Semiring R]
    (A B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) (hn : 2 ^ k * 2 ^ k ≤ n) :
    ctMatMulVec (n := n) A B = rowMajorEncode (n := n) (A * B) (Nat.two_pow_pos k) := by
  have hd : 0 < 2 ^ k := Nat.two_pow_pos k
  funext s
  unfold ctMatMulVec rowMajorEncode
  rw [Finset.sum_apply]
  by_cases hs : s.val < 2 ^ k * 2 ^ k
  · simp only [hs, dite_true, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Pi.mul_apply, repDouble_col_apply A hn j (le_refl k) s,
      repDouble_row_apply B hn j (le_refl k) s]
    have hmod_lt : s.val % 2 ^ k < 2 ^ k := Nat.mod_lt _ hd
    simp only [hs, hmod_lt, and_self, dite_true, ite_true]
  · simp only [hs, dite_false]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Pi.mul_apply, repDouble_col_apply A hn j (le_refl k) s,
      repDouble_row_apply B hn j (le_refl k) s]
    have hnot : ¬(s.val < 2 ^ k * 2 ^ k ∧ s.val % 2 ^ k < 2 ^ k) := fun h ↦ hs h.1
    simp only [hnot, dite_false, zero_mul]

/-! ### Case-1 Compiled-Source Counterexamples for Replication Equations (`main.tex:398-399`) -/

/-- Literal non-iterative flat sum printed in `main.tex:398`:
`v + ∑_{i=0}^{log₂ d} v.roll(2^i)` (with right-roll `cyclicRot v (-(2^i))`). -/
@[expose] def literalFlatSumCol {n : ℕ} {R : Type*} [AddCommMonoid R] (k : ℕ) (v : Fin n → R) :
    Fin n → R :=
  v + ∑ i ∈ Finset.range (k + 1), cyclicRot v (-((2 ^ i : ℕ) : ℤ))

/-- Literal non-iterative flat sum printed in `main.tex:399`:
`w + ∑_{i=0}^{log₂ d} w.roll(d * 2^i)`. -/
@[expose] def literalFlatSumRow {n : ℕ} {R : Type*} [AddCommMonoid R] (d k : ℕ) (w : Fin n → R) :
    Fin n → R :=
  w + ∑ i ∈ Finset.range (k + 1), cyclicRot w (-((d * 2 ^ i : ℕ) : ℤ))

/-- Counterexample to the printed flat-sum column replication formula (`main.tex:398`) at `d = 4`
(`k = 2`), `n = 16`, `A = all-ones`, `j = 0`: slot `3` (`row 0, col 3`) receives `0` instead of
`1` (missing offset `3`), and slot `4` (`row 1, col 0`) receives `2` instead of `1` (overflowing
from `i = 2`, `2² = 4`). -/
theorem literal_flat_sum_col_counterexample :
    let A : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℤ := Matrix.of fun _ _ ↦ 1
    let v : Fin 16 → ℤ := alignedCol (n := 16) A (Nat.two_pow_pos 2) 0
    literalFlatSumCol 2 v ⟨3, by omega⟩ = 0 ∧
      literalFlatSumCol 2 v ⟨4, by omega⟩ = 2 ∧
      repDouble 1 v 2 ⟨3, by omega⟩ = 1 ∧
      repDouble 1 v 2 ⟨4, by omega⟩ = 1 ∧
      literalFlatSumCol 2 v ≠ repDouble 1 v 2 := by
  intro A v
  have h3 : literalFlatSumCol 2 v ⟨3, by omega⟩ = 0 := by decide
  have h4 : literalFlatSumCol 2 v ⟨4, by omega⟩ = 2 := by decide
  have hr3 : repDouble 1 v 2 ⟨3, by omega⟩ = 1 := by decide
  have hr4 : repDouble 1 v 2 ⟨4, by omega⟩ = 1 := by decide
  refine ⟨h3, h4, hr3, hr4, ?_⟩
  intro heq
  have hval := congrFun heq ⟨3, by omega⟩
  omega

/-- Counterexample to the printed flat-sum row replication formula (`main.tex:399`) at `d = 4`
(`k = 2`), `n = 16`, `B = all-ones`, `j = 0`: slot `12` (`row 3, col 0`) receives `0` instead of
`1`, and slot `0` receives `2` instead of `1`. -/
theorem literal_flat_sum_row_counterexample :
    let B : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℤ := Matrix.of fun _ _ ↦ 1
    let w : Fin 16 → ℤ := alignedRow (n := 16) B (Nat.two_pow_pos 2) 0
    literalFlatSumRow 4 2 w ⟨12, by omega⟩ = 0 ∧
      literalFlatSumRow 4 2 w ⟨0, by omega⟩ = 2 ∧
      repDouble 4 w 2 ⟨12, by omega⟩ = 1 ∧
      literalFlatSumRow 4 2 w ≠ repDouble 4 w 2 := by
  intro B w
  have h12 : literalFlatSumRow 4 2 w ⟨12, by omega⟩ = 0 := by decide
  have h0 : literalFlatSumRow 4 2 w ⟨0, by omega⟩ = 2 := by decide
  have hr12 : repDouble 4 w 2 ⟨12, by omega⟩ = 1 := by decide
  refine ⟨h12, h0, hr12, ?_⟩
  intro heq
  have hval := congrFun heq ⟨12, by omega⟩
  omega

/-- Counterexample showing that even with iterative recursive doubling, using `k + 1` iterations
(`i = 0, ..., log₂ d`, as printed in the upper limit of `main.tex:398-399`) instead of `k`
iterations (`i = 0, ..., log₂ d - 1`) doubles every entry (`2 ≠ 1`) at `d = 4, n = 16`. -/
theorem extra_iteration_doubling_counterexample :
    let A : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℤ := Matrix.of fun _ _ ↦ 1
    let v : Fin 16 → ℤ := alignedCol (n := 16) A (Nat.two_pow_pos 2) 0
    repDouble 1 v 3 ⟨0, by omega⟩ = 2 ∧
      repDouble 1 v 2 ⟨0, by omega⟩ = 1 ∧
      repDouble 1 v 3 ≠ repDouble 1 v 2 := by
  intro A v
  have h3 : repDouble 1 v 3 ⟨0, by omega⟩ = 2 := by decide
  have h2 : repDouble 1 v 2 ⟨0, by omega⟩ = 1 := by decide
  refine ⟨h3, h2, ?_⟩
  intro heq
  have hval := congrFun heq ⟨0, by omega⟩
  omega

/-! ### Compiled Straight-Line CKKS Program for CT-CT Matrix-Matrix Multiplication -/

/-- Straight-line CKKS subprogram performing `t` recursive-doubling replication steps with stride
`stride` starting from register `startReg` (length `2 * t`, `t` rotations, depth-preserving). -/
@[expose] def repDoubleProg {R : Type*} {n numInputs : ℕ} (stride startReg : ℕ) :
    ℕ → SimdProg R n numInputs
  | 0 => []
  | t + 1 =>
    repDoubleProg stride startReg t ++
      [SimdInst.rot (-((stride * 2 ^ t : ℕ) : ℤ)) (startReg + 2 * t),
       SimdInst.add (startReg + 2 * t) (startReg + 2 * t + 1)]

private theorem repDoubleProg_length {R : Type*} {n numInputs : ℕ} (stride startReg t : ℕ) :
    (repDoubleProg (R := R) (n := n) (numInputs := numInputs) stride startReg t).length =
      2 * t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [repDoubleProg, List.length_append, List.length_cons, List.length_nil, ih]
    omega

private theorem rotCount_repDoubleProg {R : Type*} {n numInputs : ℕ} (stride startReg t : ℕ) :
    rotCount (repDoubleProg (R := R) (n := n) (numInputs := numInputs) stride startReg t) = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [repDoubleProg, ih]

private theorem ptMulCount_repDoubleProg {R : Type*} {n numInputs : ℕ} (stride startReg t : ℕ) :
    ptMulCount (repDoubleProg (R := R) (n := n) (numInputs := numInputs) stride startReg t) =
      0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [repDoubleProg, ih]

private theorem ctMulCount_repDoubleProg {R : Type*} {n numInputs : ℕ} (stride startReg t : ℕ) :
    ctMulCount (repDoubleProg (R := R) (n := n) (numInputs := numInputs) stride startReg t) =
      0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [repDoubleProg, ih]

private theorem simdProgWF_repDoubleProg {R : Type*} {n numInputs : ℕ} (stride startReg t : ℕ) :
    SimdProgWF (startReg + 1)
      (repDoubleProg (R := R) (n := n) (numInputs := numInputs) stride startReg t) := by
  induction t with
  | zero => exact simdProgWF_nil _
  | succ t ih =>
    rw [repDoubleProg, simdProgWF_append]
    refine ⟨ih, ?_⟩
    rw [repDoubleProg_length]
    exact SimdProgWF.cons_rot (by omega)
      (SimdProgWF.cons_add (by omega) (by omega) (simdProgWF_nil _))

private theorem execFrom_repDoubleProg {R : Type*} [Add R] [Mul R] {n numInputs : ℕ}
    (inputs : Fin numInputs → Fin n → R) (regs : ℕ → Fin n → R) (stride startReg t : ℕ) :
    execFrom inputs (startReg + 1) regs (repDoubleProg stride startReg t) (startReg + 2 * t) =
      repDouble stride (regs startReg) t := by
  induction t with
  | zero => simp [repDoubleProg, repDouble]
  | succ t ih =>
    rw [repDoubleProg, execFrom_append, repDoubleProg_length]
    have hidx1 : startReg + 1 + 2 * t = startReg + 2 * t + 1 := by omega
    have hidx2 : startReg + 2 * (t + 1) = startReg + 2 * t + 2 := by omega
    rw [hidx1, hidx2]
    simp only [execFrom_cons, execFrom_nil, execInst_rot, execInst_add]
    have hne : startReg + 2 * t ≠ startReg + 2 * t + 1 := by omega
    rw [Function.update_self, Function.update_of_ne hne, Function.update_self, ih]
    rfl

private theorem depthFrom_repDoubleProg {R : Type*} {n numInputs : ℕ}
    (depths : ℕ → ℕ) (stride startReg t : ℕ) :
    depthFrom (startReg + 1) depths
      (repDoubleProg (R := R) (n := n) (numInputs := numInputs) stride startReg t)
      (startReg + 2 * t) = depths startReg := by
  induction t with
  | zero => simp [repDoubleProg]
  | succ t ih =>
    rw [repDoubleProg, depthFrom_append, repDoubleProg_length]
    have hidx1 : startReg + 1 + 2 * t = startReg + 2 * t + 1 := by omega
    have hidx2 : startReg + 2 * (t + 1) = startReg + 2 * t + 2 := by omega
    rw [hidx1, hidx2]
    simp only [depthFrom_cons, depthFrom_nil, depthInst_rot, depthInst_add]
    have hne : startReg + 2 * t ≠ startReg + 2 * t + 1 := by omega
    rw [Function.update_self, Function.update_of_ne hne, Function.update_self, ih, max_self]

/-- Outer-product subprogram for iteration `j = 0` (no alignment rotations needed): `2` PT-CT muls,
`2 * k` replication rotations, `1` CT-CT mul, length `4 * k + 3`, depth `2`. -/
@[expose] def outerProdZeroProg {R : Type*} [Zero R] [One R] (k n base : ℕ) :
    SimdProg R n 2 :=
  let aMask := [SimdInst.ptMul (colMask (d := 2 ^ k) (n := n) ⟨0, Nat.two_pow_pos k⟩) 0]
  let aRep := repDoubleProg (R := R) (n := n) (numInputs := 2) 1 base k
  let bBase := base + 1 + 2 * k
  let bMask := [SimdInst.ptMul (rowMask (d := 2 ^ k) (n := n) ⟨0, Nat.two_pow_pos k⟩) 1]
  let bRep := repDoubleProg (R := R) (n := n) (numInputs := 2) (2 ^ k) bBase k
  aMask ++ aRep ++ bMask ++ bRep ++ [SimdInst.ctMul (base + 2 * k) (bBase + 2 * k)]

/-- Outer-product subprogram for iteration `j > 0` (`1 ≤ j < 2^k`): `2` PT-CT muls, `2` alignment
rotations (`j` and `d * j`), `2 * k` replication rotations, `1` CT-CT mul, length `4 * k + 5`,
depth `2`. -/
@[expose] def outerProdStepProg {R : Type*} [Zero R] [One R] (k n base : ℕ) (j : Fin (2 ^ k)) :
    SimdProg R n 2 :=
  let aExt := [SimdInst.ptMul (colMask (d := 2 ^ k) (n := n) j) 0,
               SimdInst.rot (j.val : ℤ) base]
  let aRep := repDoubleProg (R := R) (n := n) (numInputs := 2) 1 (base + 1) k
  let bBase := base + 2 + 2 * k
  let bExt := [SimdInst.ptMul (rowMask (d := 2 ^ k) (n := n) j) 1,
               SimdInst.rot ((2 ^ k * j.val : ℕ) : ℤ) bBase]
  let bRep := repDoubleProg (R := R) (n := n) (numInputs := 2) (2 ^ k) (bBase + 1) k
  aExt ++ aRep ++ bExt ++ bRep ++ [SimdInst.ctMul (base + 1 + 2 * k) (bBase + 1 + 2 * k)]

/-- Accumulating subprogram computing the sum of outer products `j = 0, ..., m`. -/
@[expose] def ctMatMulAccumProg {R : Type*} [Zero R] [One R] (k n : ℕ) :
    (m : ℕ) → m < 2 ^ k → SimdProg R n 2
  | 0, _ => outerProdZeroProg k n 2
  | m + 1, hm =>
    let prev := ctMatMulAccumProg k n m (by omega)
    let base := 2 + prev.length
    let step := outerProdStepProg k n base ⟨m + 1, hm⟩
    prev ++ step ++ [SimdInst.add (base - 1) (base + step.length - 1)]

/-- Full compiled straight-line CKKS program for ciphertext-ciphertext matrix-matrix multiplication
of `2^k × 2^k` matrices packed row-major in `n` slots (`main.tex:384, 391-406`). -/
@[expose] def ctMatMulProg {R : Type*} [Zero R] [One R] (k n : ℕ) : SimdProg R n 2 :=
  [SimdInst.input 0, SimdInst.input 1] ++
    ctMatMulAccumProg k n (2 ^ k - 1) (Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos)

private theorem outerProdZeroProg_length {R : Type*} [Zero R] [One R] (k n base : ℕ) :
    (outerProdZeroProg (R := R) k n base).length = 4 * k + 3 := by
  simp only [outerProdZeroProg, List.length_append, List.length_singleton, repDoubleProg_length]
  omega

private theorem outerProdStepProg_length {R : Type*} [Zero R] [One R] (k n base : ℕ)
    (j : Fin (2 ^ k)) :
    (outerProdStepProg (R := R) k n base j).length = 4 * k + 5 := by
  simp only [outerProdStepProg, List.length_append, List.length_cons, List.length_nil,
    repDoubleProg_length]
  omega

private theorem ctMatMulAccumProg_pos {R : Type*} [Zero R] [One R] (k n m : ℕ) (hm : m < 2 ^ k) :
    0 < (ctMatMulAccumProg (R := R) k n m hm).length := by
  cases m with
  | zero =>
    simp only [ctMatMulAccumProg, outerProdZeroProg_length]
    omega
  | succ m =>
    simp only [ctMatMulAccumProg, List.length_append, List.length_singleton]
    omega

private theorem ctMatMulAccumProg_rotCount {R : Type*} [Zero R] [One R] (k n m : ℕ)
    (hm : m < 2 ^ k) :
    rotCount (ctMatMulAccumProg (R := R) k n m hm) = 2 * (m + 1) * (1 + k) - 2 := by
  induction m with
  | zero =>
    simp only [ctMatMulAccumProg, outerProdZeroProg, rotCount_append, rotCount_cons_ptMul,
      rotCount_cons_ctMul, rotCount_nil, rotCount_repDoubleProg]
    omega
  | succ m ih =>
    simp only [ctMatMulAccumProg, rotCount_append, outerProdStepProg, rotCount_cons_ptMul,
      rotCount_cons_rot, rotCount_cons_ctMul, rotCount_cons_add, rotCount_nil,
      rotCount_repDoubleProg, ih (by omega)]
    have hge1 : 2 ≤ 2 * (m + 1) * (1 + k) := by nlinarith
    have hge2 : 2 ≤ 2 * (m + 1 + 1) * (1 + k) := by nlinarith
    zify [hge1, hge2]
    ring

private theorem ctMatMulAccumProg_ptMulCount {R : Type*} [Zero R] [One R] (k n m : ℕ)
    (hm : m < 2 ^ k) :
    ptMulCount (ctMatMulAccumProg (R := R) k n m hm) = 2 * (m + 1) := by
  induction m with
  | zero =>
    simp [ctMatMulAccumProg, outerProdZeroProg, ptMulCount_repDoubleProg]
  | succ m ih =>
    simp only [ctMatMulAccumProg, ptMulCount_append, outerProdStepProg, ptMulCount_cons_ptMul,
      ptMulCount_cons_rot, ptMulCount_cons_ctMul, ptMulCount_cons_add, ptMulCount_nil,
      ptMulCount_repDoubleProg, ih (by omega)]
    omega

private theorem ctMatMulAccumProg_ctMulCount {R : Type*} [Zero R] [One R] (k n m : ℕ)
    (hm : m < 2 ^ k) :
    ctMulCount (ctMatMulAccumProg (R := R) k n m hm) = m + 1 := by
  induction m with
  | zero =>
    simp [ctMatMulAccumProg, outerProdZeroProg, ctMulCount_repDoubleProg]
  | succ m ih =>
    simp [ctMatMulAccumProg, outerProdStepProg, ctMulCount_repDoubleProg, ih (by omega)]

private theorem simdProgWF_outerProdZeroProg {R : Type*} [Zero R] [One R] (k n : ℕ) {base : ℕ}
    (hb : 2 ≤ base) : SimdProgWF base (outerProdZeroProg (R := R) k n base) := by
  unfold outerProdZeroProg
  rw [simdProgWF_append, simdProgWF_append, simdProgWF_append, simdProgWF_append]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact SimdProgWF.cons_ptMul (by omega) (simdProgWF_nil _)
  · simpa [List.length_singleton] using
      simdProgWF_repDoubleProg (R := R) (n := n) (numInputs := 2) 1 base k
  · simp only [List.length_append, List.length_singleton, repDoubleProg_length]
    exact SimdProgWF.cons_ptMul (by omega) (simdProgWF_nil _)
  · simp only [List.length_append, List.length_singleton, repDoubleProg_length]
    have hidx : base + (1 + 2 * k + 1) = (base + 1 + 2 * k) + 1 := by omega
    rw [hidx]
    exact simdProgWF_repDoubleProg (R := R) (n := n) (numInputs := 2) (2 ^ k) (base + 1 + 2 * k) k
  · simp only [List.length_append, List.length_singleton, repDoubleProg_length]
    exact SimdProgWF.cons_ctMul (by omega) (by omega) (simdProgWF_nil _)

private theorem simdProgWF_outerProdStepProg {R : Type*} [Zero R] [One R] (k n : ℕ) {base : ℕ}
    (hb : 2 ≤ base) (j : Fin (2 ^ k)) :
    SimdProgWF base (outerProdStepProg (R := R) k n base j) := by
  unfold outerProdStepProg
  rw [simdProgWF_append, simdProgWF_append, simdProgWF_append, simdProgWF_append]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact SimdProgWF.cons_ptMul (by omega)
      (SimdProgWF.cons_rot (by omega) (simdProgWF_nil _))
  · simp only [List.length_cons, List.length_nil]
    have hidx : base + 2 = (base + 1) + 1 := by omega
    rw [hidx]
    exact simdProgWF_repDoubleProg (R := R) (n := n) (numInputs := 2) 1 (base + 1) k
  · simp only [List.length_append, List.length_cons, List.length_nil, repDoubleProg_length]
    exact SimdProgWF.cons_ptMul (by omega)
      (SimdProgWF.cons_rot (by omega) (simdProgWF_nil _))
  · simp only [List.length_append, List.length_cons, List.length_nil, repDoubleProg_length]
    have hidx : base + (2 + 2 * k + 2) = (base + 2 + 2 * k + 1) + 1 := by omega
    rw [hidx]
    exact simdProgWF_repDoubleProg (R := R) (n := n) (numInputs := 2) (2 ^ k)
      (base + 2 + 2 * k + 1) k
  · simp only [List.length_append, List.length_cons, List.length_nil, repDoubleProg_length]
    exact SimdProgWF.cons_ctMul (by omega) (by omega) (simdProgWF_nil _)

private theorem simdProgWF_ctMatMulAccumProg {R : Type*} [Zero R] [One R] (k n m : ℕ)
    (hm : m < 2 ^ k) : SimdProgWF 2 (ctMatMulAccumProg (R := R) k n m hm) := by
  induction m with
  | zero => exact simdProgWF_outerProdZeroProg k n (le_refl 2)
  | succ m ih =>
    simp only [ctMatMulAccumProg]
    rw [simdProgWF_append, simdProgWF_append]
    have hpos := ctMatMulAccumProg_pos (R := R) k n m (by omega)
    refine ⟨⟨ih (by omega), simdProgWF_outerProdStepProg k n (by omega) ⟨m + 1, hm⟩⟩, ?_⟩
    simp only [List.length_append, outerProdStepProg_length]
    exact SimdProgWF.cons_add (by omega) (by omega) (simdProgWF_nil _)

private theorem execFrom_outerProdZeroProg {R : Type*} [Semiring R] {k n : ℕ}
    (A B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R)
    (inputs : Fin 2 → Fin n → R)
    (h0 : inputs 0 = rowMajorEncode (n := n) A (Nat.two_pow_pos k))
    (h1 : inputs 1 = rowMajorEncode (n := n) B (Nat.two_pow_pos k))
    {base : ℕ} (hb : 2 ≤ base) (regs : ℕ → Fin n → R)
    (hr0 : regs 0 = inputs 0) (hr1 : regs 1 = inputs 1) :
    execFrom inputs base regs (outerProdZeroProg k n base) (base + 4 * k + 2) =
      repDouble 1 (alignedCol (n := n) A (Nat.two_pow_pos k) ⟨0, Nat.two_pow_pos k⟩) k *
        repDouble (2 ^ k) (alignedRow (n := n) B (Nat.two_pow_pos k) ⟨0, Nat.two_pow_pos k⟩) k := by
  unfold outerProdZeroProg
  rw [execFrom_append, execFrom_append, execFrom_append, execFrom_append]
  simp only [List.length_append, List.length_singleton, repDoubleProg_length]
  set rA0 := execFrom inputs base regs
    [SimdInst.ptMul (colMask (d := 2 ^ k) (n := n) ⟨0, Nat.two_pow_pos k⟩) 0]
  have hrA0_val : rA0 base = colMask (d := 2 ^ k) (n := n) ⟨0, Nat.two_pow_pos k⟩ * inputs 0 := by
    simp [rA0, hr0]
  have hrA0_1 : rA0 1 = inputs 1 := by
    simp only [rA0, execFrom_cons, execFrom_nil]
    rw [Function.update_of_ne (by omega), hr1]
  set rA := execFrom inputs (base + 1) rA0
    (repDoubleProg (R := R) (n := n) (numInputs := 2) 1 base k)
  have hrA_val : rA (base + 2 * k) =
      repDouble 1 (alignedCol (n := n) A (Nat.two_pow_pos k) ⟨0, Nat.two_pow_pos k⟩) k := by
    dsimp only [rA]
    rw [execFrom_repDoubleProg, hrA0_val, h0]
    unfold alignedCol
    simp
  have hrA_1 : rA 1 = inputs 1 := by
    dsimp only [rA]
    rw [execFrom_eq_of_lt inputs (base + 1) rA0 _ (by omega), hrA0_1]
  set bBase := base + 1 + 2 * k
  have hbBase_eq : base + (1 + 2 * k) = bBase := by omega
  rw [hbBase_eq]
  set rB0 := execFrom inputs bBase rA
    [SimdInst.ptMul (rowMask (d := 2 ^ k) (n := n) ⟨0, Nat.two_pow_pos k⟩) 1]
  have hrB0_val : rB0 bBase = rowMask (d := 2 ^ k) (n := n) ⟨0, Nat.two_pow_pos k⟩ * inputs 1 := by
    simp [rB0, hrA_1]
  have hrB0_A : rB0 (base + 2 * k) = rA (base + 2 * k) := by
    simp only [rB0, execFrom_cons, execFrom_nil]
    rw [Function.update_of_ne (by omega)]
  have hnext1 : base + (1 + 2 * k + 1) = bBase + 1 := by omega
  have hnext2 : base + (1 + 2 * k + 1 + 2 * k) = base + 4 * k + 2 := by omega
  rw [hnext1, hnext2]
  set rB := execFrom inputs (bBase + 1) rB0
    (repDoubleProg (R := R) (n := n) (numInputs := 2) (2 ^ k) bBase k)
  have hrB_val : rB (bBase + 2 * k) =
      repDouble (2 ^ k) (alignedRow (n := n) B (Nat.two_pow_pos k) ⟨0, Nat.two_pow_pos k⟩) k := by
    dsimp only [rB]
    rw [execFrom_repDoubleProg, hrB0_val, h1]
    unfold alignedRow
    simp
  have hrB_A : rB (base + 2 * k) = rA (base + 2 * k) := by
    dsimp only [rB]
    rw [execFrom_eq_of_lt inputs (bBase + 1) rB0 _ (by omega), hrB0_A]
  simp only [execFrom_cons, execFrom_nil, execInst_ctMul, Function.update_self, hrB_A, hrB_val,
    hrA_val]

private theorem depthFrom_outerProdZeroProg {R : Type*} [Zero R] [One R] {k n base : ℕ}
    (hb : 2 ≤ base) (depths : ℕ → ℕ) (hd0 : depths 0 = 0) (hd1 : depths 1 = 0) :
    depthFrom base depths (outerProdZeroProg (R := R) k n base) (base + 4 * k + 2) = 2 := by
  unfold outerProdZeroProg
  rw [depthFrom_append, depthFrom_append, depthFrom_append, depthFrom_append]
  simp only [List.length_append, List.length_singleton, repDoubleProg_length]
  set dA0 := depthFrom base depths
    ([SimdInst.ptMul (colMask (d := 2 ^ k) (n := n) ⟨0, Nat.two_pow_pos k⟩) 0] : SimdProg R n 2)
  have hdA0_val : dA0 base = 1 := by simp [dA0, hd0]
  have hdA0_1 : dA0 1 = 0 := by
    simp only [dA0, depthFrom_cons, depthFrom_nil]
    rw [Function.update_of_ne (by omega), hd1]
  set dA := depthFrom (base + 1) dA0
    (repDoubleProg (R := R) (n := n) (numInputs := 2) 1 base k)
  have hdA_val : dA (base + 2 * k) = 1 := by
    dsimp only [dA]
    rw [depthFrom_repDoubleProg, hdA0_val]
  have hdA_1 : dA 1 = 0 := by
    dsimp only [dA]
    rw [depthFrom_eq_of_lt (base + 1) dA0 _ (by omega), hdA0_1]
  set bBase := base + 1 + 2 * k
  have hbBase_eq : base + (1 + 2 * k) = bBase := by omega
  rw [hbBase_eq]
  set dB0 := depthFrom bBase dA
    ([SimdInst.ptMul (rowMask (d := 2 ^ k) (n := n) ⟨0, Nat.two_pow_pos k⟩) 1] : SimdProg R n 2)
  have hdB0_val : dB0 bBase = 1 := by simp [dB0, hdA_1]
  have hdB0_A : dB0 (base + 2 * k) = 1 := by
    simp only [dB0, depthFrom_cons, depthFrom_nil]
    rw [Function.update_of_ne (by omega), hdA_val]
  have hnext1 : base + (1 + 2 * k + 1) = bBase + 1 := by omega
  have hnext2 : base + (1 + 2 * k + 1 + 2 * k) = base + 4 * k + 2 := by omega
  rw [hnext1, hnext2]
  set dB := depthFrom (bBase + 1) dB0
    (repDoubleProg (R := R) (n := n) (numInputs := 2) (2 ^ k) bBase k)
  have hdB_val : dB (bBase + 2 * k) = 1 := by
    dsimp only [dB]
    rw [depthFrom_repDoubleProg, hdB0_val]
  have hdB_A : dB (base + 2 * k) = 1 := by
    dsimp only [dB]
    rw [depthFrom_eq_of_lt (bBase + 1) dB0 _ (by omega), hdB0_A]
  simp only [depthFrom_cons, depthFrom_nil, depthInst_ctMul, Function.update_self, hdB_A, hdB_val,
    max_self]

private theorem execFrom_outerProdStepProg {R : Type*} [Semiring R] {k n : ℕ}
    (A B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R)
    (inputs : Fin 2 → Fin n → R)
    (h0 : inputs 0 = rowMajorEncode (n := n) A (Nat.two_pow_pos k))
    (h1 : inputs 1 = rowMajorEncode (n := n) B (Nat.two_pow_pos k))
    {base : ℕ} (hb : 2 ≤ base) (regs : ℕ → Fin n → R)
    (hr0 : regs 0 = inputs 0) (hr1 : regs 1 = inputs 1) (j : Fin (2 ^ k)) :
    execFrom inputs base regs (outerProdStepProg k n base j) (base + 4 * k + 4) =
      repDouble 1 (alignedCol (n := n) A (Nat.two_pow_pos k) j) k *
        repDouble (2 ^ k) (alignedRow (n := n) B (Nat.two_pow_pos k) j) k := by
  unfold outerProdStepProg
  rw [execFrom_append, execFrom_append, execFrom_append, execFrom_append]
  simp only [List.length_append, List.length_cons, List.length_nil, repDoubleProg_length]
  set rA0 := execFrom inputs base regs
    [SimdInst.ptMul (colMask (d := 2 ^ k) (n := n) j) 0, SimdInst.rot (j.val : ℤ) base]
  have hrA0_val : rA0 (base + 1) = alignedCol (n := n) A (Nat.two_pow_pos k) j := by
    simp only [rA0, execFrom_cons, execFrom_nil, execInst_ptMul, execInst_rot,
      Function.update_self, hr0, h0]
    rfl
  have hrA0_1 : rA0 1 = inputs 1 := by
    simp only [rA0, execFrom_cons, execFrom_nil]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hr1]
  have h1idx : base + 2 = (base + 1) + 1 := by omega
  rw [h1idx]
  set rA := execFrom inputs ((base + 1) + 1) rA0
    (repDoubleProg (R := R) (n := n) (numInputs := 2) 1 (base + 1) k)
  have hrA_val : rA (base + 1 + 2 * k) =
      repDouble 1 (alignedCol (n := n) A (Nat.two_pow_pos k) j) k := by
    dsimp only [rA]
    rw [execFrom_repDoubleProg, hrA0_val]
  have hrA_1 : rA 1 = inputs 1 := by
    dsimp only [rA]
    rw [execFrom_eq_of_lt inputs ((base + 1) + 1) rA0 _ (by omega), hrA0_1]
  set bBase := base + 2 + 2 * k
  have hbBase_eq : base + (2 + 2 * k) = bBase := by omega
  rw [hbBase_eq]
  set rB0 := execFrom inputs bBase rA
    [SimdInst.ptMul (rowMask (d := 2 ^ k) (n := n) j) 1,
     SimdInst.rot ((2 ^ k * j.val : ℕ) : ℤ) bBase]
  have hrB0_val : rB0 (bBase + 1) = alignedRow (n := n) B (Nat.two_pow_pos k) j := by
    simp only [rB0, execFrom_cons, execFrom_nil, execInst_ptMul, execInst_rot,
      Function.update_self, hrA_1, h1]
    rfl
  have hrB0_A : rB0 (base + 1 + 2 * k) = rA (base + 1 + 2 * k) := by
    simp only [rB0, execFrom_cons, execFrom_nil]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hnext1 : base + (2 + 2 * k + 2) = (bBase + 1) + 1 := by omega
  have hnext2 : base + (2 + 2 * k + 2 + 2 * k) = base + 4 * k + 4 := by omega
  rw [hnext1, hnext2]
  set rB := execFrom inputs ((bBase + 1) + 1) rB0
    (repDoubleProg (R := R) (n := n) (numInputs := 2) (2 ^ k) (bBase + 1) k)
  have hrB_val : rB (bBase + 1 + 2 * k) =
      repDouble (2 ^ k) (alignedRow (n := n) B (Nat.two_pow_pos k) j) k := by
    dsimp only [rB]
    rw [execFrom_repDoubleProg, hrB0_val]
  have hrB_A : rB (base + 1 + 2 * k) = rA (base + 1 + 2 * k) := by
    dsimp only [rB]
    rw [execFrom_eq_of_lt inputs ((bBase + 1) + 1) rB0 _ (by omega), hrB0_A]
  simp only [execFrom_cons, execFrom_nil, execInst_ctMul, Function.update_self, hrB_A, hrB_val,
    hrA_val]

private theorem depthFrom_outerProdStepProg {R : Type*} [Zero R] [One R] {k n base : ℕ}
    (hb : 2 ≤ base) (depths : ℕ → ℕ) (hd0 : depths 0 = 0) (hd1 : depths 1 = 0)
    (j : Fin (2 ^ k)) :
    depthFrom base depths (outerProdStepProg (R := R) k n base j) (base + 4 * k + 4) = 2 := by
  unfold outerProdStepProg
  rw [depthFrom_append, depthFrom_append, depthFrom_append, depthFrom_append]
  simp only [List.length_append, List.length_cons, List.length_nil, repDoubleProg_length]
  set dA0 := depthFrom base depths
    ([SimdInst.ptMul (colMask (d := 2 ^ k) (n := n) j) 0,
      SimdInst.rot (j.val : ℤ) base] : SimdProg R n 2)
  have hdA0_val : dA0 (base + 1) = 1 := by
    simp [dA0, hd0]
  have hdA0_1 : dA0 1 = 0 := by
    simp only [dA0, depthFrom_cons, depthFrom_nil]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hd1]
  have h1idx : base + 2 = (base + 1) + 1 := by omega
  rw [h1idx]
  set dA := depthFrom ((base + 1) + 1) dA0
    (repDoubleProg (R := R) (n := n) (numInputs := 2) 1 (base + 1) k)
  have hdA_val : dA (base + 1 + 2 * k) = 1 := by
    dsimp only [dA]
    rw [depthFrom_repDoubleProg, hdA0_val]
  have hdA_1 : dA 1 = 0 := by
    dsimp only [dA]
    rw [depthFrom_eq_of_lt ((base + 1) + 1) dA0 _ (by omega), hdA0_1]
  set bBase := base + 2 + 2 * k
  have hbBase_eq : base + (2 + 2 * k) = bBase := by omega
  rw [hbBase_eq]
  set dB0 := depthFrom bBase dA
    ([SimdInst.ptMul (rowMask (d := 2 ^ k) (n := n) j) 1,
      SimdInst.rot ((2 ^ k * j.val : ℕ) : ℤ) bBase] : SimdProg R n 2)
  have hdB0_val : dB0 (bBase + 1) = 1 := by
    simp [dB0, hdA_1]
  have hdB0_A : dB0 (base + 1 + 2 * k) = 1 := by
    simp only [dB0, depthFrom_cons, depthFrom_nil]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hdA_val]
  have hnext1 : base + (2 + 2 * k + 2) = (bBase + 1) + 1 := by omega
  have hnext2 : base + (2 + 2 * k + 2 + 2 * k) = base + 4 * k + 4 := by omega
  rw [hnext1, hnext2]
  set dB := depthFrom ((bBase + 1) + 1) dB0
    (repDoubleProg (R := R) (n := n) (numInputs := 2) (2 ^ k) (bBase + 1) k)
  have hdB_val : dB (bBase + 1 + 2 * k) = 1 := by
    dsimp only [dB]
    rw [depthFrom_repDoubleProg, hdB0_val]
  have hdB_A : dB (base + 1 + 2 * k) = 1 := by
    dsimp only [dB]
    rw [depthFrom_eq_of_lt ((bBase + 1) + 1) dB0 _ (by omega), hdB0_A]
  simp only [depthFrom_cons, depthFrom_nil, depthInst_ctMul, Function.update_self, hdB_A, hdB_val,
    max_self]

private theorem execFrom_ctMatMulAccumProg {R : Type*} [Semiring R] {k n : ℕ}
    (A B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R)
    (inputs : Fin 2 → Fin n → R)
    (h0 : inputs 0 = rowMajorEncode (n := n) A (Nat.two_pow_pos k))
    (h1 : inputs 1 = rowMajorEncode (n := n) B (Nat.two_pow_pos k))
    (regs : ℕ → Fin n → R) (hr0 : regs 0 = inputs 0) (hr1 : regs 1 = inputs 1)
    (m : ℕ) (hm : m < 2 ^ k) :
    execFrom inputs 2 regs (ctMatMulAccumProg k n m hm)
      (2 + (ctMatMulAccumProg (R := R) k n m hm).length - 1) =
      ∑ j : Fin (m + 1),
        repDouble 1 (alignedCol (n := n) A (Nat.two_pow_pos k) ⟨j.val, by omega⟩) k *
          repDouble (2 ^ k) (alignedRow (n := n) B (Nat.two_pow_pos k) ⟨j.val, by omega⟩) k := by
  induction m with
  | zero =>
    simp only [ctMatMulAccumProg, outerProdZeroProg_length]
    rw [Fin.sum_univ_one]
    have hidx : 2 + (4 * k + 3) - 1 = 2 + 4 * k + 2 := by omega
    rw [hidx]
    exact execFrom_outerProdZeroProg A B inputs h0 h1 (le_refl 2) regs hr0 hr1
  | succ m ih =>
    simp only [ctMatMulAccumProg]
    set prev := ctMatMulAccumProg (R := R) k n m (by omega)
    set base := 2 + prev.length
    set step := outerProdStepProg (R := R) k n base ⟨m + 1, hm⟩
    have hpos : 0 < prev.length := ctMatMulAccumProg_pos (R := R) k n m (by omega)
    have hstep_len : step.length = 4 * k + 5 := outerProdStepProg_length k n base ⟨m + 1, hm⟩
    have hlen : 2 +
        (prev ++ step ++ [SimdInst.add (base - 1) (base + step.length - 1)]).length - 1 =
        base + step.length := by
      simp only [List.length_append, List.length_singleton, base]
      omega
    rw [hlen, execFrom_append, execFrom_append]
    set r₁ := execFrom inputs 2 regs prev
    have hr₁0 : r₁ 0 = inputs 0 := by
      dsimp only [r₁]
      rw [execFrom_eq_of_lt inputs 2 regs prev (by omega), hr0]
    have hr₁1 : r₁ 1 = inputs 1 := by
      dsimp only [r₁]
      rw [execFrom_eq_of_lt inputs 2 regs prev (by omega), hr1]
    have hr₁_prev : r₁ (base - 1) =
        ∑ j : Fin (m + 1),
          repDouble 1 (alignedCol (n := n) A (Nat.two_pow_pos k) ⟨j.val, by omega⟩) k *
            repDouble (2 ^ k)
              (alignedRow (n := n) B (Nat.two_pow_pos k) ⟨j.val, by omega⟩) k :=
      ih (by omega)
    have hmid_len : 2 + (prev ++ step).length = base + step.length := by
      simp only [List.length_append, base]
      omega
    rw [hmid_len]
    set r₂ := execFrom inputs base r₁ step
    have hr₂_prev : r₂ (base - 1) = r₁ (base - 1) := by
      dsimp only [r₂]
      exact execFrom_eq_of_lt inputs base r₁ step (by omega)
    have hr₂_cur : r₂ (base + step.length - 1) =
        repDouble 1 (alignedCol (n := n) A (Nat.two_pow_pos k) ⟨m + 1, hm⟩) k *
          repDouble (2 ^ k) (alignedRow (n := n) B (Nat.two_pow_pos k) ⟨m + 1, hm⟩) k := by
      have hidx : base + step.length - 1 = base + 4 * k + 4 := by omega
      rw [hidx]
      exact execFrom_outerProdStepProg A B inputs h0 h1 (by omega) r₁ hr₁0 hr₁1 ⟨m + 1, hm⟩
    simp only [execFrom_cons, execFrom_nil, execInst_add, Function.update_self, hr₂_prev, hr₂_cur,
      hr₁_prev]
    symm
    rw [Fin.sum_univ_castSucc]
    rfl

private theorem depthFrom_ctMatMulAccumProg {R : Type*} [Zero R] [One R] {k n : ℕ}
    (depths : ℕ → ℕ) (hd0 : depths 0 = 0) (hd1 : depths 1 = 0)
    (m : ℕ) (hm : m < 2 ^ k) :
    depthFrom 2 depths (ctMatMulAccumProg (R := R) k n m hm)
      (2 + (ctMatMulAccumProg (R := R) k n m hm).length - 1) = 2 := by
  induction m with
  | zero =>
    simp only [ctMatMulAccumProg, outerProdZeroProg_length]
    have hidx : 2 + (4 * k + 3) - 1 = 2 + 4 * k + 2 := by omega
    rw [hidx]
    exact depthFrom_outerProdZeroProg (le_refl 2) depths hd0 hd1
  | succ m ih =>
    simp only [ctMatMulAccumProg]
    set prev := ctMatMulAccumProg (R := R) k n m (by omega)
    set base := 2 + prev.length
    set step := outerProdStepProg (R := R) k n base ⟨m + 1, hm⟩
    have hpos : 0 < prev.length := ctMatMulAccumProg_pos (R := R) k n m (by omega)
    have hstep_len : step.length = 4 * k + 5 := outerProdStepProg_length k n base ⟨m + 1, hm⟩
    have hlen : 2 +
        (prev ++ step ++ [SimdInst.add (base - 1) (base + step.length - 1)]).length - 1 =
        base + step.length := by
      simp only [List.length_append, List.length_singleton, base]
      omega
    rw [hlen, depthFrom_append, depthFrom_append]
    set d₁ := depthFrom 2 depths prev
    have hd₁0 : d₁ 0 = 0 := by
      dsimp only [d₁]
      rw [depthFrom_eq_of_lt 2 depths prev (by omega), hd0]
    have hd₁1 : d₁ 1 = 0 := by
      dsimp only [d₁]
      rw [depthFrom_eq_of_lt 2 depths prev (by omega), hd1]
    have hd₁_prev : d₁ (base - 1) = 2 := ih (by omega)
    have hmid_len : 2 + (prev ++ step).length = base + step.length := by
      simp only [List.length_append, base]
      omega
    rw [hmid_len]
    set d₂ := depthFrom base d₁ step
    have hd₂_prev : d₂ (base - 1) = 2 := by
      dsimp only [d₂]
      rw [depthFrom_eq_of_lt base d₁ step (by omega), hd₁_prev]
    have hd₂_cur : d₂ (base + step.length - 1) = 2 := by
      have hidx : base + step.length - 1 = base + 4 * k + 4 := by omega
      rw [hidx]
      exact depthFrom_outerProdStepProg (by omega) d₁ hd₁0 hd₁1 ⟨m + 1, hm⟩
    simp only [depthFrom_cons, depthFrom_nil, depthInst_add, Function.update_self, hd₂_prev,
      hd₂_cur, max_self]

/-- `ctMatMulProg` is well-formed. -/
theorem simdProgWF_ctMatMulProg {R : Type*} [Zero R] [One R] (k n : ℕ) :
    SimdProgWF 0 (ctMatMulProg (R := R) k n) := by
  unfold ctMatMulProg
  rw [simdProgWF_append]
  exact ⟨SimdProgWF.cons_input (SimdProgWF.cons_input (simdProgWF_nil _)),
    simdProgWF_ctMatMulAccumProg k n _ _⟩

/-- Exact semantic correctness of the compiled CT-CT matrix-matrix multiplication CKKS program
(`main.tex:384, 391-405`): evaluating `ctMatMulProg k n` on row-major packed `A` and `B` yields
row-major packed `A * B`. -/
theorem evalProg_ctMatMulProg {k n : ℕ} {R : Type*} [Semiring R]
    (A B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) (hn : 2 ^ k * 2 ^ k ≤ n) :
    evalProg ![rowMajorEncode (n := n) A (Nat.two_pow_pos k),
               rowMajorEncode (n := n) B (Nat.two_pow_pos k)]
      (ctMatMulProg k n) =
      rowMajorEncode (n := n) (A * B) (Nat.two_pow_pos k) := by
  rw [evalProg_eq_execFrom]
  unfold ctMatMulProg
  rw [execFrom_append]
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
  have hr0 : execFrom ![rowMajorEncode (n := n) A (Nat.two_pow_pos k),
        rowMajorEncode (n := n) B (Nat.two_pow_pos k)] 0 (fun _ ↦ 0)
      [SimdInst.input 0, SimdInst.input 1] 0 =
      (![rowMajorEncode (n := n) A (Nat.two_pow_pos k),
         rowMajorEncode (n := n) B (Nat.two_pow_pos k)] : Fin 2 → Fin n → R) 0 := by
    simp
  have hr1 : execFrom ![rowMajorEncode (n := n) A (Nat.two_pow_pos k),
        rowMajorEncode (n := n) B (Nat.two_pow_pos k)] 0 (fun _ ↦ 0)
      [SimdInst.input 0, SimdInst.input 1] 1 =
      (![rowMajorEncode (n := n) A (Nat.two_pow_pos k),
         rowMajorEncode (n := n) B (Nat.two_pow_pos k)] : Fin 2 → Fin n → R) 1 := by
    simp
  rw [execFrom_ctMatMulAccumProg A B _ rfl rfl _ hr0 hr1]
  rw [← ctMatMulVec_eq_rowMajorEncode A B hn]
  unfold ctMatMulVec
  let e : Fin (2 ^ k - 1 + 1) ≃ Fin (2 ^ k) := finCongr (Nat.sub_add_cancel (Nat.two_pow_pos k))
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Exact PT-CT multiplication count (`main.tex:405`): `2 * d = 2 * 2^k`. -/
theorem ptMulCount_ctMatMulProg {R : Type*} [Zero R] [One R] (k n : ℕ) :
    ptMulCount (ctMatMulProg (R := R) k n) = 2 * 2 ^ k := by
  unfold ctMatMulProg
  rw [ptMulCount_append, ctMatMulAccumProg_ptMulCount]
  simp [Nat.sub_add_cancel (Nat.two_pow_pos k)]

/-- Exact CT-CT multiplication count (`main.tex:405`): `d = 2^k`. -/
theorem ctMulCount_ctMatMulProg {R : Type*} [Zero R] [One R] (k n : ℕ) :
    ctMulCount (ctMatMulProg (R := R) k n) = 2 ^ k := by
  unfold ctMatMulProg
  rw [ctMulCount_append, ctMatMulAccumProg_ctMulCount]
  simp [Nat.sub_add_cancel (Nat.two_pow_pos k)]

/-- Exact rotation count (`main.tex:405`): `2 * d * (1 + log₂ d) - 2 = 2 * 2^k * (1 + k) - 2`. -/
theorem rotCount_ctMatMulProg {R : Type*} [Zero R] [One R] (k n : ℕ) :
    rotCount (ctMatMulProg (R := R) k n) = 2 * 2 ^ k * (1 + k) - 2 := by
  unfold ctMatMulProg
  rw [rotCount_append, ctMatMulAccumProg_rotCount]
  simp [Nat.sub_add_cancel (Nat.two_pow_pos k)]

/-- Exact multiplicative level consumption (`main.tex:384, 406`): requires a multiplicative level
of `2`. -/
theorem multDepth_ctMatMulProg {R : Type*} [Zero R] [One R] (k n : ℕ) :
    multDepth (ctMatMulProg (R := R) k n) = 2 := by
  rw [multDepth_eq_depthFrom]
  unfold ctMatMulProg
  rw [depthFrom_append]
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
  have hd0 : depthFrom 0 (fun _ ↦ 0)
      ([SimdInst.input 0, SimdInst.input 1] : SimdProg R n 2) 0 = 0 := by
    simp
  have hd1 : depthFrom 0 (fun _ ↦ 0)
      ([SimdInst.input 0, SimdInst.input 1] : SimdProg R n 2) 1 = 0 := by
    simp
  exact depthFrom_ctMatMulAccumProg _ hd0 hd1 _ _

/-- Paper packing capacity and Figure 4 concrete counts (`main.tex:384, 391, 405`):
(1) `d ≤ 128` fits in a single `n = 2^15`-slot CKKS ciphertext (`128² ≤ 2^15`);
(2) for Figure 4's `4 × 4` (`k = 2, n = 16`) example, `ctMatMulProg` uses `8` PT-CT muls, `4`
CT-CT muls, `22` rotations, and multiplicative depth `2`. -/
theorem ctMatMul_paper_parameters_witness :
    (∀ d : ℕ, d ≤ 128 → d * d ≤ 2 ^ 15) ∧
      ptMulCount (ctMatMulProg (R := ℤ) 2 16) = 8 ∧
      ctMulCount (ctMatMulProg (R := ℤ) 2 16) = 4 ∧
      rotCount (ctMatMulProg (R := ℤ) 2 16) = 22 ∧
      multDepth (ctMatMulProg (R := ℤ) 2 16) = 2 := by
  refine ⟨fun d hd ↦ by nlinarith, ?_, ?_, ?_, ?_⟩
  · rw [ptMulCount_ctMatMulProg]; norm_num
  · rw [ctMulCount_ctMatMulProg]; norm_num
  · rw [rotCount_ctMatMulProg]; norm_num
  · exact multDepth_ctMatMulProg 2 16

end Papers.arxiv_2512_11135

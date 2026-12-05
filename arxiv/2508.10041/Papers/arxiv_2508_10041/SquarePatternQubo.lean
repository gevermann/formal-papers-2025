module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Mellaerts, "Quantum Prime
   Factorization: A Novel Approach Based on Fermat Method", arXiv:2508.10041,
   https://arxiv.org/abs/2508.10041. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10041.Defs
public import Papers.arxiv_2508_10041.FermatClassical
public import Papers.arxiv_2508_10041.IsingQubo
public import Papers.arxiv_2508_10041.SumOfOddsQubo
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Square-Pattern QUBO Encoding, 24-Bit Example, and Logarithmic Space Complexity (§4.2)

Formalizes Subsection 4.2 of Julien Mellaerts, *Quantum Prime Factorization: A Novel Approach
Based on Fermat Method* (`arXiv:2508.10041`, `main.tex:415-454`):

- Binary ending patterns of perfect squares (`main.tex:416`): even squares end in `00`, odd
  squares end in `01`, even integers ending in `1 + k·0` have squares ending in `1 + 2k·0`, odd
  integers ending in `1 + k·0 + 1` (`k ≥ 1`) have squares ending in `1 + (k + 1)·0 + 1` (with
  sharpness at `k = 0`), plus the Section 3 mod-8 / mod-16 ending-pattern extensions.
- Exact QUBO compilation (degree `≤ 2`, zero ancillary variables), exact expansion
  (`pattern_exact_expansion`), and completeness for Fermat solutions matching fixed ending
  patterns (`main.tex:419-431`).
- Verification of the 24-bit quantum annealer factorization `8,689,739 = 2958^2 - 245^2 =
  3203 * 2713` (`main.tex:434`).
- Exact logarithmic space-complexity identities and `O(log₂ N)` asymptotic bounds
  (`main.tex:437-453`).
-/

public section

namespace Papers.arxiv_2508_10041

/-! ### Binary Ending Patterns of Perfect Squares (`main.tex:416`) -/

private lemma div_two_pow_mod_two (x j : ℕ) :
    (x / 2 ^ j) % 2 = (x % 2 ^ (j + 1)) / 2 ^ j := by
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  have hdiv_eq : x = 2 ^ j * 2 * (x / (2 ^ j * 2)) + x % (2 ^ j * 2) :=
    (Nat.div_add_mod x (2 ^ j * 2)).symm
  have hq : x / 2 ^ j = 2 * (x / (2 ^ j * 2)) + (x % (2 ^ j * 2)) / 2 ^ j := by
    have h1 : x / 2 ^ j = (2 ^ j * (2 * (x / (2 ^ j * 2))) + x % (2 ^ j * 2)) / 2 ^ j := by
      conv_lhs => rw [hdiv_eq]
      congr 1
      ring
    rw [h1, Nat.mul_add_div hpos]
  rw [pow_succ, hq, Nat.mul_add_mod]
  have hlt : (x % (2 ^ j * 2)) / 2 ^ j < 2 := by
    rw [Nat.div_lt_iff_lt_mul hpos]
    simpa [mul_comm] using Nat.mod_lt x (by positivity : 0 < 2 ^ j * 2)
  exact Nat.mod_eq_of_lt hlt

private lemma testBit_eq_of_mod_two_pow {a b m j : ℕ} (hj : j < m)
    (h : a % 2 ^ m = b % 2 ^ m) :
    a.testBit j = b.testBit j := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : (a / 2 ^ j) % 2 = (b / 2 ^ j) % 2 := by
    have hsplit : 2 ^ m = 2 ^ (j + 1) * 2 ^ (m - (j + 1)) := by
      rw [← pow_add]
      congr 1
      omega
    have hmod : a % 2 ^ (j + 1) = b % 2 ^ (j + 1) := by
      have ha : a % 2 ^ (j + 1) = (a % 2 ^ m) % 2 ^ (j + 1) := by
        rw [hsplit, Nat.mod_mul_right_mod]
      have hb : b % 2 ^ (j + 1) = (b % 2 ^ m) % 2 ^ (j + 1) := by
        rw [hsplit, Nat.mod_mul_right_mod]
      rw [ha, hb, h]
    rw [div_two_pow_mod_two, div_two_pow_mod_two, hmod]
  rw [hdiv]

/-- The binary representation of the square of an even number ends in `00`
(`main.tex:416`). -/
theorem even_sq_ends_00 {n : ℕ} (hn : Even n) :
    n ^ 2 % 4 = 0 ∧ (n ^ 2).testBit 0 = false ∧ (n ^ 2).testBit 1 = false := by
  have h4 : n ^ 2 % 4 = 0 := (even_iff_sq_mod_four n).1 hn
  refine ⟨h4, ?_, ?_⟩
  · have h := testBit_eq_of_mod_two_pow (a := n ^ 2) (b := 0) (m := 2) (j := 0) (by omega)
      (by simpa using h4)
    simpa using h
  · have h := testBit_eq_of_mod_two_pow (a := n ^ 2) (b := 0) (m := 2) (j := 1) (by omega)
      (by simpa using h4)
    simpa using h

/-- The binary representation of the square of an odd number ends in `01`
(`main.tex:416`). -/
theorem odd_sq_ends_01 {n : ℕ} (hn : Odd n) :
    n ^ 2 % 4 = 1 ∧ (n ^ 2).testBit 0 = true ∧ (n ^ 2).testBit 1 = false := by
  have h4 : n ^ 2 % 4 = 1 := (odd_iff_sq_mod_four n).1 hn
  refine ⟨h4, ?_, ?_⟩
  · have h := testBit_eq_of_mod_two_pow (a := n ^ 2) (b := 1) (m := 2) (j := 0) (by omega)
      (by simpa using h4)
    simpa using h
  · have h := testBit_eq_of_mod_two_pow (a := n ^ 2) (b := 1) (m := 2) (j := 1) (by omega)
      (by simpa using h4)
    rw [h]
    decide

/-- Square ending pattern for even numbers ending in `1 + k·0` (`main.tex:416`): if
`n ≡ 2^k (mod 2^(k + 1))` (`k ≥ 1`), then `n^2 ≡ 2^(2k) (mod 2^(2k + 1))`. -/
theorem even_pattern_sq_mod {n k : ℕ} (hn : n % 2 ^ (k + 1) = 2 ^ k) :
    n ^ 2 % 2 ^ (2 * k + 1) = 2 ^ (2 * k) := by
  set q := n / 2 ^ (k + 1) with hq
  have hdecomp : n = 2 ^ k * (2 * q + 1) := by
    have hdiv : n = 2 ^ (k + 1) * q + 2 ^ k := by
      rw [← hn, hq]
      exact (Nat.div_add_mod n (2 ^ (k + 1))).symm
    rw [pow_succ] at hdiv
    linarith
  have hsq : n ^ 2 = 2 ^ (2 * k + 1) * (2 * q ^ 2 + 2 * q) + 2 ^ (2 * k) := by
    rw [hdecomp, mul_pow, ← pow_mul]
    have hmul : k * 2 = 2 * k := mul_comm k 2
    rw [hmul, pow_succ]
    ring
  rw [hsq, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by rw [pow_succ]; have := Nat.two_pow_pos (2 * k); omega)

/-- Bit-level form of `even_pattern_sq_mod` (`main.tex:416`): `n^2` ends in `1` followed by `2k`
zeros (`testBit (2k) = true` and `testBit j = false` for all `j < 2k`). -/
theorem even_pattern_sq_testBit {n k : ℕ} (hn : n % 2 ^ (k + 1) = 2 ^ k) :
    (n ^ 2).testBit (2 * k) = true ∧ ∀ j < 2 * k, (n ^ 2).testBit j = false := by
  have hmod := even_pattern_sq_mod hn
  have hlt : 2 ^ (2 * k) < 2 ^ (2 * k + 1) := by
    rw [pow_succ]
    have := Nat.two_pow_pos (2 * k)
    omega
  have hmeq : n ^ 2 % 2 ^ (2 * k + 1) = 2 ^ (2 * k) % 2 ^ (2 * k + 1) := by
    rw [hmod, Nat.mod_eq_of_lt hlt]
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [testBit_eq_of_mod_two_pow (by omega) hmeq, Nat.testBit_two_pow_self]
  · rw [testBit_eq_of_mod_two_pow (by omega) hmeq, Nat.testBit_two_pow]
    simp [Nat.ne_of_gt hj]

/-- Square ending pattern for odd numbers ending in `1 + k·0 + 1` with `k ≥ 1` (`main.tex:416`):
if `n ≡ 2^(k + 1) + 1 (mod 2^(k + 2))` and `1 ≤ k`, then
`n^2 ≡ 2^(k + 2) + 1 (mod 2^(k + 3))`. -/
theorem odd_pattern_sq_mod {n k : ℕ} (hk : 1 ≤ k) (hn : n % 2 ^ (k + 2) = 2 ^ (k + 1) + 1) :
    n ^ 2 % 2 ^ (k + 3) = 2 ^ (k + 2) + 1 := by
  set q := n / 2 ^ (k + 2)
  have hdecomp : n = 2 ^ (k + 2) * q + 2 ^ (k + 1) + 1 := by
    have hdiv := (Nat.div_add_mod n (2 ^ (k + 2))).symm
    rw [hn] at hdiv
    omega
  have hpow1 : 2 ^ (2 * k + 2) = 2 ^ (k + 3) * 2 ^ (k - 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow2 : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by
    rw [pow_succ, mul_comm]
  have hpow3 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by
    rw [pow_succ, mul_comm]
  have hsq :
      n ^ 2 =
        2 ^ (k + 3) * (2 ^ (k + 1) * q ^ 2 + 2 ^ (k + 1) * q + q + 2 ^ (k - 1)) +
          (2 ^ (k + 2) + 1) := by
    have h2 : (2 ^ (k + 1)) ^ 2 = 2 ^ (2 * k + 2) := by
      rw [← pow_mul]
      congr 1
      ring
    have h3 : (2 ^ (k + 2)) ^ 2 = 2 ^ (k + 3) * 2 ^ (k + 1) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have h4 : 2 * 2 ^ (k + 2) * 2 ^ (k + 1) = 2 ^ (k + 3) * 2 ^ (k + 1) := by
      rw [hpow2]
    calc
      n ^ 2 = (2 ^ (k + 2) * q + 2 ^ (k + 1) + 1) ^ 2 := by rw [hdecomp]
      _ = (2 ^ (k + 2)) ^ 2 * q ^ 2 + (2 * 2 ^ (k + 2) * 2 ^ (k + 1)) * q +
            (2 * 2 ^ (k + 2)) * q + (2 ^ (k + 1)) ^ 2 + 2 * 2 ^ (k + 1) + 1 := by ring
      _ = 2 ^ (k + 3) * 2 ^ (k + 1) * q ^ 2 + 2 ^ (k + 3) * 2 ^ (k + 1) * q +
            2 ^ (k + 3) * q + 2 ^ (k + 3) * 2 ^ (k - 1) + 2 ^ (k + 2) + 1 := by
          rw [h3, h4, ← hpow2, h2, hpow1, ← hpow3]
      _ = 2 ^ (k + 3) * (2 ^ (k + 1) * q ^ 2 + 2 ^ (k + 1) * q + q + 2 ^ (k - 1)) +
            (2 ^ (k + 2) + 1) := by ring
  rw [hsq, Nat.mul_add_mod]
  refine Nat.mod_eq_of_lt ?_
  have hge : 2 ≤ 2 ^ (k + 2) := by
    have : 2 ^ 1 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  omega

/-- Bit-level form of `odd_pattern_sq_mod` (`main.tex:416`): for `k ≥ 1`, `n^2` ends in `1`
followed by `k + 1` zeros followed by `1` (`testBit 0 = true`, `testBit j = false` for
`1 ≤ j ≤ k + 1`, and `testBit (k + 2) = true`). -/
theorem odd_pattern_sq_testBit {n k : ℕ} (hk : 1 ≤ k)
    (hn : n % 2 ^ (k + 2) = 2 ^ (k + 1) + 1) :
    (n ^ 2).testBit 0 = true ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k + 1 → (n ^ 2).testBit j = false) ∧
      (n ^ 2).testBit (k + 2) = true := by
  have hmod := odd_pattern_sq_mod hk hn
  have hlt : 2 ^ (k + 2) + 1 < 2 ^ (k + 3) := by
    have hpow2 : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by rw [pow_succ, mul_comm]
    have hge : 2 ≤ 2 ^ (k + 2) := by
      have : 2 ^ 1 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    omega
  have hmeq : n ^ 2 % 2 ^ (k + 3) = (2 ^ (k + 2) + 1) % 2 ^ (k + 3) := by
    rw [hmod, Nat.mod_eq_of_lt hlt]
  have hbit0 : (2 ^ (k + 2) + 1).testBit 0 = true := by
    rw [Nat.testBit_zero]
    have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
    rw [hpow, Nat.mul_add_mod]
    rfl
  have hbit_mid : ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 → (2 ^ (k + 2) + 1).testBit j = false := by
    intro j hj1 hj2
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hsplit : 2 ^ (k + 2) = 2 ^ j * (2 * 2 ^ (k + 1 - j)) := by
      have : 2 * 2 ^ (k + 1 - j) = 2 ^ (k + 2 - j) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [this, ← pow_add]
      congr 1
      omega
    have hdiv : (2 ^ (k + 2) + 1) / 2 ^ j = 2 * 2 ^ (k + 1 - j) := by
      rw [hsplit, Nat.mul_add_div (Nat.two_pow_pos j)]
      have hlt : 1 < 2 ^ j := by
        have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj1
        omega
      rw [Nat.div_eq_of_lt hlt, add_zero]
    rw [hdiv, Nat.mul_mod_right]
    rfl
  have hbit_top : (2 ^ (k + 2) + 1).testBit (k + 2) = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : (2 ^ (k + 2) + 1) / 2 ^ (k + 2) = 1 := by
      have h1 : 2 ^ (k + 2) + 1 = 2 ^ (k + 2) * 1 + 1 := by ring
      rw [h1, Nat.mul_add_div (Nat.two_pow_pos (k + 2))]
      have hlt : 1 < 2 ^ (k + 2) := by
        have : 2 ^ 1 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [Nat.div_eq_of_lt hlt, add_zero]
    rw [hdiv]
    rfl
  refine ⟨?_, fun j hj1 hj2 ↦ ?_, ?_⟩
  · rw [testBit_eq_of_mod_two_pow (by omega) hmeq, hbit0]
  · rw [testBit_eq_of_mod_two_pow (by omega) hmeq, hbit_mid j hj1 hj2]
  · rw [testBit_eq_of_mod_two_pow (by omega) hmeq, hbit_top]

/-- Sharpness of `1 ≤ k` in `odd_pattern_sq_mod` (`main.tex:416`): at `k = 0`, `n = 3 = (11)_2`
satisfies `3 % 4 = 3` yet `3^2 % 8 = 1 ≠ 5`; in fact no perfect square satisfies `n^2 % 8 = 5`. -/
theorem odd_pattern_k_zero_sharp :
    3 % 2 ^ (0 + 2) = 2 ^ (0 + 1) + 1 ∧ 3 ^ 2 % 2 ^ (0 + 3) ≠ 2 ^ (0 + 2) + 1 ∧
      ∀ n : ℕ, n ^ 2 % 8 ≠ 5 := by
  refine ⟨by norm_num, by norm_num, fun n ↦ ?_⟩
  rcases Nat.even_or_odd n with he | ho
  · have := (even_iff_sq_mod_eight n).1 he
    omega
  · have := (odd_iff_sq_mod_eight n).1 ho
    omega

/-- Section 3 extension of square ending patterns (`main.tex:416`): for `N ≡ 3 (mod 4)`,
`x^2` ends in `000` (`N % 8 = 7`) or `100` (`N % 8 = 3`) and `y^2` ends in `001`. -/
theorem sec3_ending_patterns_mod_eight {N x y : ℕ} (hN : N % 4 = 3) (h : IsFermatRep N x y) :
    y ^ 2 % 8 = 1 ∧ (N % 8 = 7 → x ^ 2 % 8 = 0) ∧ (N % 8 = 3 → x ^ 2 % 8 = 4) := by
  obtain ⟨hy8, hx8⟩ := fermatRep_sq_mod_eight_of_mod_four_three hN h
  have hk := four_mul_fermatParamK_of_mod_four_three hN
  refine ⟨hy8, fun h7 ↦ ?_, fun h3 ↦ ?_⟩ <;> omega

/-- Section 3 extension of square ending patterns (`main.tex:416`): for `N ≡ 1 (mod 4)`,
exact 4-bit ending patterns (`% 16`) of `x^2` and `y^2` determined by `N % 16`. -/
theorem sec3_ending_patterns_mod_sixteen {N x y : ℕ} (hN : N % 4 = 1) (h : IsFermatRep N x y) :
    (N % 16 = 1 → x ^ 2 % 16 = 1 ∧ y ^ 2 % 16 = 0) ∧
      (N % 16 = 5 → x ^ 2 % 16 = 9 ∧ y ^ 2 % 16 = 4) ∧
      (N % 16 = 9 → x ^ 2 % 16 = 9 ∧ y ^ 2 % 16 = 0) ∧
      (N % 16 = 13 → x ^ 2 % 16 = 1 ∧ y ^ 2 % 16 = 4) := by
  obtain ⟨hy16, hx16⟩ := fermatRep_sq_mod_sixteen_of_mod_four_one hN h
  have hk := four_mul_fermatParamK_of_mod_four_one hN
  refine ⟨fun h1 ↦ ⟨by omega, by omega⟩, fun h5 ↦ ⟨by omega, by omega⟩,
    fun h9 ↦ ⟨by omega, by omega⟩, fun h13 ↦ ⟨by omega, by omega⟩⟩

/-! ### Binary-Pattern QUBO Compilation and Completeness (`main.tex:419-431`) -/

/-- Exact algebraic expansion of `(x' - y' - N)^2` matching `main.tex:428`. -/
theorem pattern_exact_expansion (x' y' N : ℝ) :
    (x' - y' - N) ^ 2 = x' ^ 2 + y' ^ 2 - 2 * x' * y' - 2 * x' * N + 2 * y' * N + N ^ 2 := by
  ring

/-- Linear weight vector for the §4.2 binary-pattern QUBO on `Fin (m_x + m_y)`. -/
def patternWeights (l_px m_x l_py m_y : ℕ) : Fin (m_x + m_y) → ℝ :=
  Fin.append (fun i : Fin m_x ↦ (2 : ℝ) ^ (l_px + i.1))
    (fun j : Fin m_y ↦ -((2 : ℝ) ^ (l_py + j.1)))

/-- Explicit QUBO model of size `m_x + m_y` encoding the §4.2 pattern objective
`(X(b) - Y(c) - N)^2` with degree `≤ 2` and zero ancillary variables (`main.tex:424-431`). -/
def patternQubo (N l_px p_x m_x l_py p_y m_y : ℕ) : QuboModel (m_x + m_y) :=
  QuboModel.ofAffineSq ((p_x : ℝ) - (p_y : ℝ) - (N : ℝ)) (patternWeights l_px m_x l_py m_y)

/-- Exact QUBO representation of `patternObjective` (`main.tex:424-431`): for all binary `b, c`,
`patternObjective N l_px p_x l_py p_y b c` equals the QUBO energy plus `(p_x - p_y - N)^2`. -/
theorem patternObjective_eq_qubo_add_const (N l_px p_x l_py p_y : ℕ) {m_x m_y : ℕ}
    {b : Fin m_x → ℝ} {c : Fin m_y → ℝ} (hb : IsBinaryConfig b) (hc : IsBinaryConfig c) :
    patternObjective N l_px p_x l_py p_y b c =
      (patternQubo N l_px p_x m_x l_py p_y m_y).energy (Fin.append b c) +
        ((p_x : ℝ) - (p_y : ℝ) - (N : ℝ)) ^ 2 := by
  have haff :
      ((p_x : ℝ) - (p_y : ℝ) - (N : ℝ)) +
        ∑ i : Fin (m_x + m_y), patternWeights l_px m_x l_py m_y i * Fin.append b c i =
      patternVal l_px p_x b - patternVal l_py p_y c - (N : ℝ) := by
    rw [Fin.sum_univ_add, patternVal_eq, patternVal_eq]
    simp only [patternWeights, Fin.append_left, Fin.append_right, neg_mul, Finset.sum_neg_distrib]
    ring
  rw [patternObjective_eq, patternQubo]
  have hsq := affineSq_eq_quboEnergy_add_const ((p_x : ℝ) - (p_y : ℝ) - (N : ℝ))
    (patternWeights l_px m_x l_py m_y) (isBinaryConfig_append hb hc)
  rw [haff] at hsq
  exact hsq

/-- Zero-energy characterization of `patternObjective`: objective vanishes iff
`X(b) - Y(c) = N` (`main.tex:424`). -/
theorem patternObjective_eq_zero_iff (N l_px p_x l_py p_y : ℕ) {m_x m_y : ℕ}
    (b : Fin m_x → ℝ) (c : Fin m_y → ℝ) :
    patternObjective N l_px p_x l_py p_y b c = 0 ↔
      patternVal l_px p_x b - patternVal l_py p_y c = (N : ℝ) := by
  rw [patternObjective_eq, sq_eq_zero_iff, sub_eq_zero]

/-- Extract the `m` binary bits of `a` starting at bit position `l_p`. -/
def natUpperBits (l_p m a : ℕ) : Fin m → ℝ :=
  fun i ↦ if a.testBit (l_p + i.1) then 1 else 0

/-- `natUpperBits l_p m a` is a binary configuration. -/
theorem isBinaryConfig_natUpperBits (l_p m a : ℕ) : IsBinaryConfig (natUpperBits l_p m a) := by
  rw [isBinaryConfig_iff]
  intro i
  simp only [natUpperBits]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

private lemma sum_two_pow_testBit_eq (m : ℕ) :
    ∀ q : ℕ, q < 2 ^ m →
      ∑ i : Fin m, (2 : ℕ) ^ i.1 * (if q.testBit i.1 then 1 else 0) = q := by
  induction m with
  | zero =>
    intro q hq
    simp at hq ⊢
    omega
  | succ m ih =>
    intro q hq
    rw [Fin.sum_univ_succ]
    have hq2 : q / 2 < 2 ^ m := by
      rw [pow_succ, mul_comm] at hq
      omega
    have htail :
        (∑ i : Fin m, (2 : ℕ) ^ (i.succ : ℕ) * (if q.testBit (i.succ : ℕ) then 1 else 0)) =
          2 * ∑ i : Fin m, (2 : ℕ) ^ i.1 * (if (q / 2).testBit i.1 then 1 else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.val_succ, pow_succ, Nat.testBit_succ]
      ring
    rw [htail, ih (q / 2) hq2]
    have h0 : (if q.testBit 0 then (1 : ℕ) else 0) = q % 2 := by
      rw [Nat.testBit_zero]
      have : q % 2 = 0 ∨ q % 2 = 1 := by omega
      rcases this with h | h <;> simp [h]
    change 2 ^ 0 * (if q.testBit 0 then 1 else 0) + 2 * (q / 2) = q
    rw [pow_zero, one_mul, h0]
    omega

/-- Evaluating `patternVal l_p p` on `natUpperBits l_p m a` recovers `a` whenever
`a < 2^(l_p + m)` and `a % 2^l_p = p`. -/
theorem patternVal_natUpperBits {l_p p m a : ℕ} (ha : a < 2 ^ (l_p + m))
    (hmod : a % 2 ^ l_p = p) :
    patternVal l_p p (natUpperBits l_p m a) = (a : ℝ) := by
  rw [patternVal_eq]
  have hq_lt : a / 2 ^ l_p < 2 ^ m := by
    rw [pow_add] at ha
    exact Nat.div_lt_of_lt_mul ha
  have hnat :
      p + ∑ i : Fin m, (2 : ℕ) ^ (l_p + i.1) * (if a.testBit (l_p + i.1) then 1 else 0) = a := by
    have hsum :
        (∑ i : Fin m, (2 : ℕ) ^ (l_p + i.1) * (if a.testBit (l_p + i.1) then 1 else 0)) =
          2 ^ l_p * ∑ i : Fin m, (2 : ℕ) ^ i.1 * (if (a / 2 ^ l_p).testBit i.1 then 1 else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_add, Nat.testBit_div_two_pow, add_comm i.1 l_p]
      ring
    rw [hsum, sum_two_pow_testBit_eq m (a / 2 ^ l_p) hq_lt, ← hmod]
    have hdiv := Nat.div_add_mod a (2 ^ l_p)
    omega
  have hcast :
      ((p + ∑ i : Fin m, (2 : ℕ) ^ (l_p + i.1) * (if a.testBit (l_p +
        i.1) then 1 else 0) : ℕ) : ℝ) =
        (a : ℝ) := by
    exact_mod_cast hnat
  push_cast at hcast
  exact hcast

/-- Completeness of the §4.2 binary-pattern QUBO (`main.tex:419-431`): every Fermat
representation `(x, y)` whose squares fit in `l_px + m_x` and `l_py + m_y` bits and match the
ending patterns `p_x, p_y` yields a binary global minimum attaining objective `0`. -/
theorem patternObjective_exists_zero_of_isFermatRep {N l_px p_x m_x l_py p_y m_y x y : ℕ}
    (hrep : IsFermatRep N x y)
    (hx_lt : x ^ 2 < 2 ^ (l_px + m_x)) (hx_mod : x ^ 2 % 2 ^ l_px = p_x)
    (hy_lt : y ^ 2 < 2 ^ (l_py + m_y)) (hy_mod : y ^ 2 % 2 ^ l_py = p_y) :
    ∃ b : Fin m_x → ℝ, ∃ c : Fin m_y → ℝ,
      IsBinaryConfig b ∧ IsBinaryConfig c ∧ patternObjective N l_px p_x l_py p_y b c = 0 := by
  refine ⟨natUpperBits l_px m_x (x ^ 2), natUpperBits l_py m_y (y ^ 2),
    isBinaryConfig_natUpperBits _ _ _, isBinaryConfig_natUpperBits _ _ _, ?_⟩
  rw [patternObjective_eq_zero_iff, patternVal_natUpperBits hx_lt hx_mod,
    patternVal_natUpperBits hy_lt hy_mod]
  simpa using hrep.real_eq

/-- Precision remark for §4.2: fixing low-bit square ending patterns is necessary for Fermat
solutions but not sufficient alone; e.g., for `N = 15` with ending patterns `00` (`p_x = 0`) and
`01` (`p_y = 1`), `X = 20` and `Y = 5` attain `patternObjective = 0` while neither `20` nor `5`
is a perfect square. -/
theorem patternObjective_nonSquare_zero_example :
    let b := natUpperBits 2 3 20
    let c := natUpperBits 2 2 5
    IsBinaryConfig b ∧ IsBinaryConfig c ∧
      patternObjective 15 2 0 2 1 b c = 0 ∧ ¬ IsSquare (20 : ℕ) ∧ ¬ IsSquare (5 : ℕ) := by
  intro b c
  refine ⟨isBinaryConfig_natUpperBits _ _ _, isBinaryConfig_natUpperBits _ _ _, ?_, ?_, ?_⟩
  · rw [patternObjective_eq_zero_iff,
      patternVal_natUpperBits (a := 20) (by norm_num) (by norm_num),
      patternVal_natUpperBits (a := 5) (by norm_num) (by norm_num)]
    norm_num
  · rintro ⟨k, hk⟩
    have : k ≤ 5 := by nlinarith
    interval_cases k <;> omega
  · rintro ⟨k, hk⟩
    have : k ≤ 3 := by nlinarith
    interval_cases k <;> omega

/-! ### Concrete 24-Bit Quantum Annealer Factorization (`main.tex:434`) -/

/-- Complete verification of the paper's 24-bit quantum annealer factorization (`main.tex:434`):
`N = 8,689,739 = 2958^2 - 245^2 = 3203 * 2713`, with `3203` and `2713` prime, `2^23 ≤ N < 2^24`,
matching Section 3's mod-8 ending patterns `100` (`4`) and `001` (`1`), and attaining exact
zero energy in the 34-variable §4.2 pattern QUBO. -/
theorem factor_8689739_verified :
    (2 ^ 23 ≤ 8689739 ∧ 8689739 < 2 ^ 24) ∧
      IsFermatRep 8689739 2958 245 ∧
      3203 * 2713 = 8689739 ∧ Nat.Prime 3203 ∧ Nat.Prime 2713 ∧
      (8689739 % 8 = 3 ∧ 2958 ^ 2 % 8 = 4 ∧ 245 ^ 2 % 8 = 1) ∧
      (∃ b : Fin 21 → ℝ, ∃ c : Fin 13 → ℝ,
        IsBinaryConfig b ∧ IsBinaryConfig c ∧
          patternObjective 8689739 3 4 3 1 b c = 0) := by
  have hrep : IsFermatRep 8689739 2958 245 := IsFermatRep.mk (by omega) (by norm_num)
  refine ⟨⟨by norm_num, by norm_num⟩, hrep, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
  exact patternObjective_exists_zero_of_isFermatRep hrep
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### §4.2 Space Complexity Analysis (`main.tex:437-453`) -/

/-- Exact `x_max^2` bit-complexity identity (`main.tex:440`): for all `N > 0`,
`log₂(2^(2 log₂ √N)) = 2 log₂(√N) = log₂(N)`. -/
theorem pattern_log2_xMaxSq_eq {N : ℝ} (hN : 0 < N) :
    Real.logb 2 ((2 : ℝ) ^ (2 * Real.logb 2 (Real.sqrt N))) = 2 * Real.logb 2 (Real.sqrt N) ∧
      2 * Real.logb 2 (Real.sqrt N) = Real.logb 2 N := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h2ne1 : (2 : ℝ) ≠ 1 := by norm_num
  have h1 : Real.logb 2 ((2 : ℝ) ^ (2 * Real.logb 2 (Real.sqrt N))) =
      2 * Real.logb 2 (Real.sqrt N) := by
    rw [Real.logb_rpow h2pos h2ne1]
  have h2 : 2 * Real.logb 2 (Real.sqrt N) = Real.logb 2 N := by
    have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt (le_of_lt hN)
    conv_rhs => rw [← hsq]
    rw [Real.logb_pow]
    norm_num
  exact ⟨h1, h2⟩

/-- Exact `y_max^2` algebraic identity (`main.tex:444`): for `N > 0`, setting
`p_max = 2^(log₂ √N) - 1` and `q_min = 2^(log₂ √N - 1) + 1`, we have
`((p_max - q_min) / 2)^2 = (√N / 4 - 1)^2 = N / 16 - √N / 2 + 1`. -/
theorem pattern_yMaxSq_eq {N : ℝ} (hN : 0 < N) :
    let p_max := (2 : ℝ) ^ (Real.logb 2 (Real.sqrt N)) - 1
    let q_min := (2 : ℝ) ^ (Real.logb 2 (Real.sqrt N) - 1) + 1
    ((p_max - q_min) / 2) ^ 2 = (Real.sqrt N / 4 - 1) ^ 2 ∧
      (Real.sqrt N / 4 - 1) ^ 2 = N / 16 - Real.sqrt N / 2 + 1 := by
  intro p_max q_min
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h2ne1 : (2 : ℝ) ≠ 1 := by norm_num
  have hp : (2 : ℝ) ^ (Real.logb 2 (Real.sqrt N)) = Real.sqrt N :=
    Real.rpow_logb h2pos h2ne1 hsqrt_pos
  have hq : (2 : ℝ) ^ (Real.logb 2 (Real.sqrt N) - 1) = Real.sqrt N / 2 := by
    rw [Real.rpow_sub h2pos, Real.rpow_one, hp]
  have h1 : ((p_max - q_min) / 2) ^ 2 = (Real.sqrt N / 4 - 1) ^ 2 := by
    dsimp only [p_max, q_min]
    rw [hp, hq]
    ring
  have h2 : (Real.sqrt N / 4 - 1) ^ 2 = N / 16 - Real.sqrt N / 2 + 1 := by
    have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt (le_of_lt hN)
    calc
      (Real.sqrt N / 4 - 1) ^ 2 = Real.sqrt N ^ 2 / 16 - Real.sqrt N / 2 + 1 := by ring
      _ = N / 16 - Real.sqrt N / 2 + 1 := by rw [hsq]
  exact ⟨h1, h2⟩

/-- Exact total space-complexity logarithm identity (`main.tex:452`): for all `N > 16`,
`log₂(N) + log₂(N / 16 - √N / 2 + 1) = log₂(N^2 / 16 - N^(3/2) / 2 + N)`. -/
theorem pattern_total_log2_eq {N : ℝ} (hN : 16 < N) :
    Real.logb 2 N + Real.logb 2 (N / 16 - Real.sqrt N / 2 + 1) =
      Real.logb 2 (N ^ 2 / 16 - N ^ ((3 : ℝ) / 2) / 2 + N) := by
  have hNpos : 0 < N := by linarith
  have hsqrt_gt : 4 < Real.sqrt N := by
    have h16 : (4 : ℝ) = Real.sqrt 16 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h16]
    exact Real.sqrt_lt_sqrt (by norm_num) hN
  have hquad_pos : 0 < N / 16 - Real.sqrt N / 2 + 1 := by
    have hsq := (pattern_yMaxSq_eq hNpos).2
    rw [← hsq]
    have hsub : 0 < Real.sqrt N / 4 - 1 := by linarith
    positivity
  rw [← Real.logb_mul (ne_of_gt hNpos) (ne_of_gt hquad_pos)]
  congr 1
  have hrpow : N ^ ((3 : ℝ) / 2) = N * Real.sqrt N := by
    rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hNpos,
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hrpow]
  ring

/-- Concrete finite bit-encoding bound for §4.2: for an odd product `N = p * q` with `p, q < 2^m`,
both `x^2` and `y^2` fit in `2 m` bits (`x^2 < 2^(2m)` and `y^2 < 2^(2m)`), so encoding both uses
at most `4 m` binary variables (linear in the bitlength `2m ≈ log₂ N`). -/
theorem pattern_rsa_bitlength_bound {N p q m : ℕ} (hN : N = p * q) (hp : Odd p) (hq : Odd q)
    (hqp : q ≤ p) (hp_lt : p < 2 ^ m) :
    let x := (p + q) / 2
    let y := (p - q) / 2
    IsFermatRep N x y ∧ x ^ 2 < 2 ^ (2 * m) ∧ y ^ 2 < 2 ^ (2 * m) := by
  intro x y
  obtain ⟨hrep, _, _⟩ := exists_isFermatRep_of_odd_mul hN hp hq hqp
  have hx_lt : x < 2 ^ m := by omega
  have hy_lt : y < 2 ^ m := by omega
  have hpow : (2 ^ m) ^ 2 = 2 ^ (2 * m) := by
    rw [← pow_mul, mul_comm]
  refine ⟨hrep, ?_, ?_⟩
  · rw [← hpow]
    exact Nat.pow_lt_pow_left hx_lt (by norm_num)
  · rw [← hpow]
    exact Nat.pow_lt_pow_left hy_lt (by norm_num)

/-- Asymptotic `y^2` space complexity of §4.2 (`main.tex:446`):
`log₂(N / 16 - √N / 2 + 1) = O(log₂ N)` as `N → ∞`. -/
theorem pattern_y_space_isBigO :
    (fun N : ℝ ↦ Real.logb 2 (N / 16 - Real.sqrt N / 2 + 1)) =O[Filter.atTop]
      (fun N : ℝ ↦ Real.logb 2 N) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Filter.eventually_ge_atTop (64 : ℝ)] with N hN
  have hNpos : 0 < N := by linarith
  have hsqrt_ge : 8 ≤ Real.sqrt N := by
    have h64 : (8 : ℝ) = Real.sqrt 64 := by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h64]
    exact Real.sqrt_le_sqrt hN
  have hquad_ge1 : 1 ≤ N / 16 - Real.sqrt N / 2 + 1 := by
    have hsq := (pattern_yMaxSq_eq hNpos).2
    rw [← hsq]
    have hsub : 1 ≤ Real.sqrt N / 4 - 1 := by linarith
    nlinarith
  have hquad_le : N / 16 - Real.sqrt N / 2 + 1 ≤ N := by
    have hsqrt_nn : 0 ≤ Real.sqrt N := Real.sqrt_nonneg N
    linarith
  have hlogN_nonneg : 0 ≤ Real.logb 2 N :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hlogQ_nonneg : 0 ≤ Real.logb 2 (N / 16 - Real.sqrt N / 2 + 1) :=
    Real.logb_nonneg (by norm_num) hquad_ge1
  have hlog_le : Real.logb 2 (N / 16 - Real.sqrt N / 2 + 1) ≤ Real.logb 2 N :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) hquad_le
  rw [Real.norm_of_nonneg hlogQ_nonneg, Real.norm_of_nonneg hlogN_nonneg, one_mul]
  exact hlog_le

/-- Asymptotic total space complexity of §4.2 (`main.tex:452`):
`log₂(N) + log₂(N / 16 - √N / 2 + 1) = O(log₂ N)` as `N → ∞`. -/
theorem pattern_total_space_isBigO :
    (fun N : ℝ ↦ Real.logb 2 N + Real.logb 2 (N / 16 - Real.sqrt N / 2 + 1)) =O[Filter.atTop]
      (fun N : ℝ ↦ Real.logb 2 N) := by
  exact (Asymptotics.isBigO_refl (fun N : ℝ ↦ Real.logb 2 N) Filter.atTop).add
    pattern_y_space_isBigO

/-- Asymptotic combined space complexity of §4.2 (`main.tex:452`):
`log₂(N^2 / 16 - N^(3/2) / 2 + N) = O(log₂ N)` as `N → ∞`. -/
theorem pattern_combined_log2_isBigO :
    (fun N : ℝ ↦ Real.logb 2 (N ^ 2 / 16 - N ^ ((3 : ℝ) / 2) / 2 + N)) =O[Filter.atTop]
      (fun N : ℝ ↦ Real.logb 2 N) := by
  refine pattern_total_space_isBigO.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [Filter.eventually_gt_atTop (16 : ℝ)] with N hN
  exact pattern_total_log2_eq hN

end Papers.arxiv_2508_10041

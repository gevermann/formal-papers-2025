module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rayan Trabelsi, "From Symmetric Toeplitz
   Hamiltonians to Quantum Circuits", arXiv:2508.10167, https://arxiv.org/abs/2508.10167.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10167.Defs

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Decomposition Theorems for Symmetric Toeplitz Hamiltonians (`arXiv:2508.10167`)

Formalization of Section 2.2 (`main.tex:129-200`) of Rayan Trabelsi,
*"From Symmetric Toeplitz Hamiltonians to Quantum Circuits"* (`arXiv:2508.10167`).

## Main definitions

* `diagComponentEven`, `diagComponentOdd`: parity partition $M_k = M_k^{\text{even}} +
  M_k^{\text{odd}}$ according to the parity of $\lfloor i / k \rfloor$ (`main.tex:157-165`).
* `cyclicIncMat`: cyclic increment operator $P_{\mathrm{inc}} = P^{-1}$ acting as
  $P_{\mathrm{inc}} \ket{i} = \ket{(i + 1) \bmod 2^n}$.
* `truncOpLiteralZeroBased`: literal 0-based `>` truncation from `main.tex:143-144` (used only
  to document the 1-based vs 0-based indexing convention).
* `correctionTerm`: the correction matrix $\mathcal{C}_k$ in the decomposition
  $M_k = a_k (T'_k + \mathcal{C}_k)$ (`main.tex:182-195`).

## Main results

* `theorem1_top_bit`: Case 1 of Theorem 1 (`\label{theorem:1}`, `main.tex:136, 149-153`):
  $M_{2^{n-1}} = a_{2^{n-1}} T_{2^{n-1}}$.
* `diagComponent_eq_even_add_odd`, `diagComponentEven_eq_smul_pauliXAt`,
  `diagComponentOdd_eq_smul_conj_truncOp`: the even/odd decomposition steps (`main.tex:155-175`).
* `theorem1_sub_top_bit`, `theorem1`, `theorem1_cyclicInc`: repaired Case 2 and combined
  Theorem 1 (`\label{theorem:1}`, `main.tex:129-147`):
  $M_{2^m} = a_{2^m} (T_{2^m} + P^{-2^m} E_{2^m} P^{2^m})$ for $m < n - 1$ with cyclic decrement
  $P\ket{i} = \ket{(i - 1) \bmod 2^n}$ (equivalently $T_k + P_{\mathrm{inc}}^k E_k
  P_{\mathrm{inc}}^{-k}$ with cyclic increment $P_{\mathrm{inc}} = P^{-1}$).
* `theorem1_literal_conj_ne`, `theorem1_literal_conj_counterexample_n2`: counterexample showing
  that the literal conjugation $P^k E_k P^{-k}$ with cyclic decrement $P$ fails for every
  $n \ge 2$, $m < n - 1$, $a_{2^m} \neq 0$.
* `not_commute_pauliXAt_conj_truncOp`: non-commutativity $[T_k, P^{-k} E_k P^k] \neq 0$ for all
  $m < n - 1$ (`main.tex:220`).
* `nat_dist_mod_pow_iff_xor`: bitwise equivalence $|r - c| \equiv 2^{j-1} \pmod{2^j} \iff
  (r \oplus c) \equiv 2^{j-1} \pmod{2^j}$.
* `theorem2`, `sum_correctionTerm_eq_zero`: Theorem 2 (`main.tex:178-200`) proving
  $\sum_{k \in C_j} M_k = a_{2^{j-1}} \sum_{k \in C_j} \bigotimes_{i=1}^n X^{b_i(k)}$ and exact
  cancellation of correction terms $\sum_{k \in C_j} \mathcal{C}_k = 0$.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2508_10167

/-! ### 1. Elementary Bitwise Lemmas -/

section BitwiseHelpers

private lemma testBit_eq_false_iff_div_mod_eq_zero (x m : ℕ) :
    x.testBit m = false ↔ (x / 2 ^ m) % 2 = 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hlt : (x / 2 ^ m) % 2 < 2 := Nat.mod_lt _ (by omega)
  by_cases h : (x / 2 ^ m) % 2 = 1
  · simp [h]
  · simp [h]; omega

private lemma testBit_eq_true_iff_div_mod_eq_one (x m : ℕ) :
    x.testBit m = true ↔ (x / 2 ^ m) % 2 = 1 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp

private lemma xor_two_pow_of_testBit_false {x m : ℕ} (h : x.testBit m = false) :
    x ^^^ 2 ^ m = x + 2 ^ m := by
  induction m generalizing x with
  | zero =>
    rw [testBit_eq_false_iff_div_mod_eq_zero] at h
    simp only [pow_zero, Nat.div_one] at h
    have hq : x = 2 * (x / 2) := by omega
    rw [hq, pow_zero]
    have h1 : (2 * (x / 2)) ^^^ 1 = 2 * (x / 2) + 1 := by
      apply Nat.eq_of_testBit_eq
      intro b
      cases b with
      | zero =>
        rw [Nat.testBit_xor]
        simp [Nat.testBit_zero]
      | succ b =>
        rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
        have h1d : (1 : ℕ) / 2 = 0 := by omega
        have h2d : (2 * (x / 2) + 1) / 2 = x / 2 := by omega
        have h3d : (2 * (x / 2)) / 2 = x / 2 := by omega
        rw [h1d, h2d, h3d]
        simp
    exact h1
  | succ m ih =>
    have hdiv : (x / 2).testBit m = false := by
      simpa [Nat.testBit_succ] using h
    have hstep := ih hdiv
    apply Nat.eq_of_testBit_eq
    intro b
    cases b with
    | zero =>
      rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
      have hpow : 2 ^ (m + 1) % 2 = 0 := by rw [pow_succ]; omega
      have hadd : (x + 2 ^ (m + 1)) % 2 = x % 2 := by
        rw [Nat.add_mod, hpow, add_zero, Nat.mod_mod]
      simp [hpow, hadd]
    | succ b =>
      rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      have hpow2 : 2 ^ (m + 1) / 2 = 2 ^ m := by rw [pow_succ]; omega
      have hadd2 : (x + 2 ^ (m + 1)) / 2 = x / 2 + 2 ^ m := by
        rw [pow_succ]
        omega
      rw [hpow2, hadd2, ← Nat.testBit_xor, hstep]

private lemma xor_two_pow_of_testBit_true {x m : ℕ} (h : x.testBit m = true) :
    2 ^ m ≤ x ∧ x ^^^ 2 ^ m = x - 2 ^ m ∧ (x - 2 ^ m).testBit m = false := by
  have hmod : (x / 2 ^ m) % 2 = 1 := (testBit_eq_true_iff_div_mod_eq_one x m).mp h
  have hdiv_pos : 1 ≤ x / 2 ^ m := by
    by_contra h0
    have h0' : x / 2 ^ m = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0'] at hmod
    omega
  have hle : 2 ^ m ≤ x := by
    have := Nat.div_mul_le_self x (2 ^ m)
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    nlinarith
  have hsub_div : (x - 2 ^ m) / 2 ^ m = x / 2 ^ m - 1 := by
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    have hx : x = (x - 2 ^ m) + 2 ^ m := (Nat.sub_add_cancel hle).symm
    have h1 : ((x - 2 ^ m) + 2 ^ m) / 2 ^ m = (x - 2 ^ m) / 2 ^ m + 1 :=
      Nat.add_div_right (x - 2 ^ m) hpos
    rw [← hx] at h1
    omega
  have hsub_false : (x - 2 ^ m).testBit m = false := by
    rw [testBit_eq_false_iff_div_mod_eq_zero, hsub_div]
    omega
  have hxor : (x - 2 ^ m) ^^^ 2 ^ m = x := by
    rw [xor_two_pow_of_testBit_false hsub_false, Nat.sub_add_cancel hle]
  refine ⟨hle, ?_, hsub_false⟩
  calc
    x ^^^ 2 ^ m = ((x - 2 ^ m) ^^^ 2 ^ m) ^^^ 2 ^ m := by rw [hxor]
    _ = x - 2 ^ m := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- Exact characterization of when `r ^^^ c = 2 ^ m`: either `c = r + 2 ^ m` with
`⌊r / 2 ^ m⌋` even, or `r = c + 2 ^ m` with `⌊c / 2 ^ m⌋` even. -/
theorem xor_eq_two_pow_iff (r c m : ℕ) :
    r ^^^ c = 2 ^ m ↔
      (c = r + 2 ^ m ∧ (r / 2 ^ m) % 2 = 0) ∨ (r = c + 2 ^ m ∧ (c / 2 ^ m) % 2 = 0) := by
  constructor
  · intro h
    have hc : c = r ^^^ 2 ^ m := by
      calc
        c = r ^^^ (r ^^^ c) := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        _ = r ^^^ 2 ^ m := by rw [h]
    cases hb : r.testBit m
    · left
      refine ⟨?_, (testBit_eq_false_iff_div_mod_eq_zero r m).mp hb⟩
      rw [hc, xor_two_pow_of_testBit_false hb]
    · right
      obtain ⟨hle, hsub, hfalse⟩ := xor_two_pow_of_testBit_true hb
      have hc' : c = r - 2 ^ m := hc.trans hsub
      refine ⟨by omega, ?_⟩
      rw [hc']
      exact (testBit_eq_false_iff_div_mod_eq_zero _ m).mp hfalse
  · rintro (⟨rfl, heven⟩ | ⟨rfl, heven⟩)
    · have hf : r.testBit m = false := (testBit_eq_false_iff_div_mod_eq_zero r m).mpr heven
      rw [← xor_two_pow_of_testBit_false hf, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    · have hf : c.testBit m = false := (testBit_eq_false_iff_div_mod_eq_zero c m).mpr heven
      rw [← xor_two_pow_of_testBit_false hf, Nat.xor_comm (c ^^^ 2 ^ m) c, ← Nat.xor_assoc,
        Nat.xor_self, Nat.zero_xor]

private lemma mod_two_pow_succ_eq_two_pow_iff (x d : ℕ) :
    x % 2 ^ (d + 1) = 2 ^ d ↔ x % 2 ^ d = 0 ∧ (x / 2 ^ d) % 2 = 1 := by
  have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
  have hpow : 2 ^ (d + 1) = 2 ^ d * 2 := by rw [pow_succ]
  have hrem_lt : x % 2 ^ d < 2 ^ d := Nat.mod_lt x hpos
  have hbit_lt : (x / 2 ^ d) % 2 < 2 := Nat.mod_lt _ (by omega)
  have hmod_split : x % (2 ^ d * 2) = x % 2 ^ d + 2 ^ d * ((x / 2 ^ d) % 2) := by
    have hdiv1 := Nat.div_add_mod x (2 ^ d)
    have hdiv2 := Nat.div_add_mod (x / 2 ^ d) 2
    have hx : x = (x % 2 ^ d + 2 ^ d * ((x / 2 ^ d) % 2)) +
        (2 ^ d * 2) * (x / 2 ^ d / 2) := by nlinarith
    have hlt : x % 2 ^ d + 2 ^ d * ((x / 2 ^ d) % 2) < 2 ^ d * 2 := by nlinarith
    conv_lhs => rw [hx]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [hpow, hmod_split]
  constructor
  · intro h
    have hbit : (x / 2 ^ d) % 2 = 0 ∨ (x / 2 ^ d) % 2 = 1 := by omega
    rcases hbit with h0 | h1
    · exfalso; nlinarith
    · exact ⟨by nlinarith, h1⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    ring

private lemma mod_two_pow_eq_iff_testBit (r c d : ℕ) :
    r % 2 ^ d = c % 2 ^ d ↔ ∀ b : ℕ, b < d → r.testBit b = c.testBit b := by
  constructor
  · intro h b hbd
    have hr := Nat.testBit_mod_two_pow r d b
    have hc := Nat.testBit_mod_two_pow c d b
    simp only [decide_eq_true hbd, Bool.true_and] at hr hc
    rw [← hr, h, hc]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hbd : b < d
    · simp [hbd, h b hbd]
    · simp [hbd]

/-- Core bitwise equivalence behind Theorem 2: for every `r, c : ℕ` and `j ≥ 1`,
`|r - c| ≡ 2 ^ (j - 1) (mod 2 ^ j)` if and only if `(r ^^^ c) ≡ 2 ^ (j - 1) (mod 2 ^ j)`. -/
theorem nat_dist_mod_pow_iff_xor (r c : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    Nat.dist r c % 2 ^ j = 2 ^ (j - 1) ↔ (r ^^^ c) % 2 ^ j = 2 ^ (j - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  simp only [Nat.succ_sub_one]
  rw [mod_two_pow_succ_eq_two_pow_iff, mod_two_pow_succ_eq_two_pow_iff]
  have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
  have hdist_char :
      (Nat.dist r c % 2 ^ d = 0 ∧ (Nat.dist r c / 2 ^ d) % 2 = 1) ↔
        (r % 2 ^ d = c % 2 ^ d ∧ (r / 2 ^ d) % 2 ≠ (c / 2 ^ d) % 2) := by
    have hle_case : ∀ a b : ℕ, b ≤ a →
        ((a - b) % 2 ^ d = 0 ∧ ((a - b) / 2 ^ d) % 2 = 1 ↔
          a % 2 ^ d = b % 2 ^ d ∧ (a / 2 ^ d) % 2 ≠ (b / 2 ^ d) % 2) := by
      intro a b hba
      have hdiva := Nat.div_add_mod a (2 ^ d)
      have hdivb := Nat.div_add_mod b (2 ^ d)
      have hmoda : a % 2 ^ d < 2 ^ d := Nat.mod_lt a hpos
      have hmodb : b % 2 ^ d < 2 ^ d := Nat.mod_lt b hpos
      have hdiv_le : b / 2 ^ d ≤ a / 2 ^ d := Nat.div_le_div_right hba
      constructor
      · rintro ⟨hrem0, hpar⟩
        have hsub : a - b = 2 ^ d * ((a - b) / 2 ^ d) := by
          have := Nat.div_add_mod (a - b) (2 ^ d)
          omega
        have ha_eq : a = b + 2 ^ d * ((a - b) / 2 ^ d) := by omega
        have hmod_eq : a % 2 ^ d = b % 2 ^ d := by
          rw [ha_eq, Nat.add_mul_mod_self_left]
        have hdiv_eq : a / 2 ^ d = b / 2 ^ d + (a - b) / 2 ^ d := by
          conv_lhs => rw [ha_eq, mul_comm (2 ^ d), Nat.add_mul_div_right _ _ hpos]
        refine ⟨hmod_eq, ?_⟩
        omega
      · rintro ⟨hmod_eq, hpar_ne⟩
        have hsub : a - b = 2 ^ d * (a / 2 ^ d - b / 2 ^ d) := by
          have h1 : 2 ^ d * (a / 2 ^ d) - 2 ^ d * (b / 2 ^ d) =
              2 ^ d * (a / 2 ^ d - b / 2 ^ d) := (Nat.mul_sub_left_distrib _ _ _).symm
          omega
        have hrem0 : (a - b) % 2 ^ d = 0 := by
          rw [hsub, Nat.mul_mod_right]
        have hdiv_eq : (a - b) / 2 ^ d = a / 2 ^ d - b / 2 ^ d := by
          rw [hsub, Nat.mul_div_cancel_left _ hpos]
        refine ⟨hrem0, ?_⟩
        rw [hdiv_eq]
        omega
    rcases le_total c r with hcr | hrc
    · rw [Nat.dist, Nat.sub_eq_zero_of_le hcr, add_zero]
      exact hle_case r c hcr
    · rw [Nat.dist, Nat.sub_eq_zero_of_le hrc, zero_add]
      simpa [eq_comm, ne_comm] using hle_case c r hrc
  have hxor_char :
      ((r ^^^ c) % 2 ^ d = 0 ∧ ((r ^^^ c) / 2 ^ d) % 2 = 1) ↔
        (r % 2 ^ d = c % 2 ^ d ∧ (r / 2 ^ d) % 2 ≠ (c / 2 ^ d) % 2) := by
    have hlow : (r ^^^ c) % 2 ^ d = 0 ↔ r % 2 ^ d = c % 2 ^ d := by
      have hzero : (0 : ℕ) % 2 ^ d = 0 := Nat.zero_mod _
      rw [← hzero, mod_two_pow_eq_iff_testBit (r ^^^ c) 0 d, mod_two_pow_eq_iff_testBit r c d]
      constructor
      · intro h b hbd
        have hb := h b hbd
        rw [Nat.testBit_xor, Nat.zero_testBit] at hb
        cases h1 : r.testBit b <;> cases h2 : c.testBit b <;> simp_all
      · intro h b hbd
        rw [Nat.testBit_xor, Nat.zero_testBit, h b hbd, Bool.xor_self]
    have hhi : ((r ^^^ c) / 2 ^ d) % 2 = 1 ↔ (r / 2 ^ d) % 2 ≠ (c / 2 ^ d) % 2 := by
      rw [← testBit_eq_true_iff_div_mod_eq_one, Nat.testBit_xor]
      have hr_lt : (r / 2 ^ d) % 2 < 2 := Nat.mod_lt _ (by omega)
      have hc_lt : (c / 2 ^ d) % 2 < 2 := Nat.mod_lt _ (by omega)
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      by_cases hr1 : (r / 2 ^ d) % 2 = 1
      · by_cases hc1 : (c / 2 ^ d) % 2 = 1
        · simp [hr1, hc1]
        · simp [hr1, hc1]; omega
      · by_cases hc1 : (c / 2 ^ d) % 2 = 1
        · simp [hr1, hc1]
        · simp [hr1, hc1]; omega
    exact and_congr hlow hhi
  exact hdist_char.trans hxor_char.symm

end BitwiseHelpers

/-! ### 2. Theorem 1: Power-of-Two Diagonal Decomposition -/

section Theorem1

/-- The even-parity part $M_k^{\text{even}}$ of $M_k$ (`main.tex:161`) for $k = 2^m$, retaining
pairs $\{i, i + k\}$ with $\lfloor i / k \rfloor$ even. -/
def diagComponentEven (n : ℕ) (a : ℕ → ℝ) (m : ℕ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun r c ↦
    if Nat.dist r.val c.val = 2 ^ m ∧ (min r.val c.val / 2 ^ m) % 2 = 0 then (a (2 ^ m) : ℂ) else 0

/-- The odd-parity part $M_k^{\text{odd}}$ of $M_k$ (`main.tex:164`) for $k = 2^m$, retaining
pairs $\{i, i + k\}$ with $\lfloor i / k \rfloor$ odd. -/
def diagComponentOdd (n : ℕ) (a : ℕ → ℝ) (m : ℕ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun r c ↦
    if Nat.dist r.val c.val = 2 ^ m ∧ (min r.val c.val / 2 ^ m) % 2 = 1 then (a (2 ^ m) : ℂ) else 0

/-- Partition $M_k = M_k^{\text{even}} + M_k^{\text{odd}}$ (`main.tex:157`). -/
theorem diagComponent_eq_even_add_odd (n : ℕ) (a : ℕ → ℝ) (m : ℕ) :
    diagComponent n a (2 ^ m) = diagComponentEven n a m + diagComponentOdd n a m := by
  ext r c
  simp only [diagComponent_apply, Matrix.add_apply, diagComponentEven, diagComponentOdd,
    Matrix.of_apply]
  have hmod : (min r.val c.val / 2 ^ m) % 2 = 0 ∨ (min r.val c.val / 2 ^ m) % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · by_cases hd : Nat.dist r.val c.val = 2 ^ m <;> simp [hd, h0]
  · by_cases hd : Nat.dist r.val c.val = 2 ^ m <;> simp [hd, h1]

/-- Even-part identity $M_k^{\text{even}} = a_k T_k$ for all $m < n$ (`main.tex:170`). -/
theorem diagComponentEven_eq_smul_pauliXAt {n m : ℕ} (hm : m < n) (a : ℕ → ℝ) :
    diagComponentEven n a m = (a (2 ^ m) : ℂ) • pauliXAt n m := by
  ext r c
  simp only [diagComponentEven, Matrix.of_apply, Matrix.smul_apply, pauliXAt_apply hm, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  have hiff :
      (Nat.dist r.val c.val = 2 ^ m ∧ (min r.val c.val / 2 ^ m) % 2 = 0) ↔
        r.val ^^^ c.val = 2 ^ m := by
    rw [xor_eq_two_pow_iff]
    constructor
    · rintro ⟨hd, heven⟩
      rcases le_total r.val c.val with hle | hle
      · left
        have hmin : min r.val c.val = r.val := min_eq_left hle
        rw [hmin] at heven
        rw [Nat.dist, Nat.sub_eq_zero_of_le hle, zero_add] at hd
        exact ⟨by omega, heven⟩
      · right
        have hmin : min r.val c.val = c.val := min_eq_right hle
        rw [hmin] at heven
        rw [Nat.dist, Nat.sub_eq_zero_of_le hle, add_zero] at hd
        exact ⟨by omega, heven⟩
    · rintro (⟨hc, heven⟩ | ⟨hr, heven⟩)
      · have hle : r.val ≤ c.val := by rw [hc]; exact Nat.le_add_right _ _
        refine ⟨by rw [Nat.dist, Nat.sub_eq_zero_of_le hle, zero_add]; omega, ?_⟩
        rwa [min_eq_left hle]
      · have hle : c.val ≤ r.val := by rw [hr]; exact Nat.le_add_right _ _
        refine ⟨by rw [Nat.dist, Nat.sub_eq_zero_of_le hle, add_zero]; omega, ?_⟩
        rwa [min_eq_right hle]
  by_cases h : r.val ^^^ c.val = 2 ^ m
  · have h' := hiff.mpr h
    simp only [h', h, and_self, ↓reduceIte]
  · have h' : ¬ (Nat.dist r.val c.val = 2 ^ m ∧ (min r.val c.val / 2 ^ m) % 2 = 0) :=
      fun h' ↦ h (hiff.mp h')
    simp only [h', h, ↓reduceIte]

/-- Theorem 1, Case 1 (`\label{theorem:1}`, `main.tex:136, 149-153`): when $m = n - 1$ (so
$k = 2^{n-1} = N/2$ with $n \ge 1$), $M_{2^{n-1}} = a_{2^{n-1}} T_{2^{n-1}}$. -/
theorem theorem1_top_bit {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℝ) :
    diagComponent n a (2 ^ (n - 1)) = (a (2 ^ (n - 1)) : ℂ) • pauliXAt n (n - 1) := by
  have hm : n - 1 < n := by omega
  rw [diagComponent_eq_even_add_odd, diagComponentEven_eq_smul_pauliXAt hm]
  suffices hodd : diagComponentOdd n a (n - 1) = 0 by rw [hodd, add_zero]
  ext r c
  simp only [diagComponentOdd, Matrix.of_apply, Matrix.zero_apply]
  refine ite_eq_right fun ⟨hd, hodd⟩ ↦ False.elim ?_
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    ring
  have hmin_lt : min r.val c.val < 2 ^ (n - 1) := by
    have hr := r.isLt
    have hc := c.isLt
    rcases le_total r.val c.val with hle | hle
    · rw [min_eq_left hle]
      rw [Nat.dist, Nat.sub_eq_zero_of_le hle, zero_add] at hd
      omega
    · rw [min_eq_right hle]
      rw [Nat.dist, Nat.sub_eq_zero_of_le hle, add_zero] at hd
      omega
  rw [Nat.div_eq_of_lt hmin_lt] at hodd
  omega

private lemma cyclicDecPerm_pow_val_sub {n k : ℕ} (hk : k ≤ 2 ^ n) (i : Fin (2 ^ n)) :
    ((cyclicDecPerm n ^ k) i : ℕ) = if k ≤ i.val then i.val - k else i.val + (2 ^ n - k) := by
  rw [cyclicDecPerm_pow_val]
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hi : i.val < 2 ^ n := i.isLt
  have hsplit : i.val + k * (2 ^ n - 1) + k = i.val + k * 2 ^ n := by
    have : k * (2 ^ n - 1) + k = k * 2 ^ n := by
      calc
        k * (2 ^ n - 1) + k = k * (2 ^ n - 1) + k * 1 := by ring
        _ = k * ((2 ^ n - 1) + 1) := by rw [← mul_add]
        _ = k * 2 ^ n := by rw [Nat.sub_add_cancel hpos]
    omega
  by_cases hki : k ≤ i.val
  · simp only [hki, ↓reduceIte]
    have heq : i.val + k * (2 ^ n - 1) = (i.val - k) + k * 2 ^ n := by omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  · simp only [hki, ↓reduceIte]
    have hk_pos : 1 ≤ k := by omega
    have heq : i.val + k * (2 ^ n - 1) = (i.val + (2 ^ n - k)) + (k - 1) * 2 ^ n := by
      have : (k - 1) * 2 ^ n + 2 ^ n = k * 2 ^ n := by
        calc
          (k - 1) * 2 ^ n + 2 ^ n = (k - 1 + 1) * 2 ^ n := by ring
          _ = k * 2 ^ n := by rw [Nat.sub_add_cancel hk_pos]
      omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- Odd-part identity (repaired conjugation direction): for $m < n - 1$ and $k = 2^m$,
$M_k^{\text{odd}} = a_k P^{-k} E_k P^k$ with cyclic decrement $P\ket{i} = \ket{(i - 1) \bmod 2^n}$.
-/
theorem diagComponentOdd_eq_smul_conj_truncOp {n m : ℕ} (hm : m + 1 < n) (a : ℕ → ℝ) :
    diagComponentOdd n a m =
      (a (2 ^ m) : ℂ) •
        ((cyclicDecMat n ^ (2 ^ m))⁻¹ * truncOp n m * cyclicDecMat n ^ (2 ^ m)) := by
  have hm_lt : m < n := by omega
  have hk_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  have h2k_le : 2 * 2 ^ m ≤ 2 ^ n := by
    calc
      2 * 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ, mul_comm]
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  have h4k_le : 4 * 2 ^ m ≤ 2 ^ n := by
    calc
      4 * 2 ^ m = 2 ^ (m + 2) := by rw [pow_succ, pow_succ]; ring
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  have hk_le : 2 ^ m ≤ 2 ^ n := by omega
  have hN_mul : 2 ^ n = 2 ^ (n - m) * 2 ^ m := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hquot_even : 2 ^ (n - m) % 2 = 0 := by
    have : n - m = (n - m - 1) + 1 := by omega
    rw [this, pow_succ]
    omega
  ext r c
  simp only [diagComponentOdd, Matrix.of_apply, Matrix.smul_apply,
    cyclicDecMat_inv_conj_apply, truncOp_apply, pauliXAt_apply hm_lt, smul_eq_mul]
  set r' := (cyclicDecPerm n ^ (2 ^ m)) r
  set c' := (cyclicDecPerm n ^ (2 ^ m)) c
  have hr' : r'.val = if 2 ^ m ≤ r.val then r.val - 2 ^ m else r.val + (2 ^ n - 2 ^ m) :=
    cyclicDecPerm_pow_val_sub hk_le r
  have hc' : c'.val = if 2 ^ m ≤ c.val then c.val - 2 ^ m else c.val + (2 ^ n - 2 ^ m) :=
    cyclicDecPerm_pow_val_sub hk_le c
  -- Show that `truncOp` is nonzero iff `r' < N - 2k ∧ c' < N - 2k ∧ r' ^^^ c' = k`,
  -- which matches the odd-parity condition on `(r, c)`.
  have htrunc_iff :
      (¬ (2 ^ n - 2 * 2 ^ m ≤ r'.val ∧ 2 ^ n - 2 * 2 ^ m ≤ c'.val) ∧ r'.val ^^^ c'.val = 2 ^ m) ↔
        (Nat.dist r.val c.val = 2 ^ m ∧ (min r.val c.val / 2 ^ m) % 2 = 1) := by
    constructor
    · rintro ⟨hnot, hxor⟩
      rw [xor_eq_two_pow_iff] at hxor
      -- First prove both `r'.val < 2 ^ n - 2 * 2 ^ m` and `c'.val < 2 ^ n - 2 * 2 ^ m`.
      have hboth_lt : r'.val < 2 ^ n - 2 * 2 ^ m ∧ c'.val < 2 ^ n - 2 * 2 ^ m := by
        rcases hxor with ⟨hc_eq, heven⟩ | ⟨hr_eq, heven⟩
        · by_cases hr_ge : 2 ^ n - 2 * 2 ^ m ≤ r'.val
          · exfalso; apply hnot; exact ⟨hr_ge, by omega⟩
          · refine ⟨by omega, ?_⟩
            -- `r' < N - 2k` with `⌊r'/k⌋` even gives `⌊r'/k⌋ ≤ 2^(n-m) - 4`,
            -- so `r' + k < N - 2k`.
            have hq_lt : r'.val / 2 ^ m < 2 ^ (n - m) - 2 := by
              have hdiv_bound : (2 ^ n - 2 * 2 ^ m) = (2 ^ (n - m) - 2) * 2 ^ m := by
                rw [Nat.sub_mul, ← hN_mul]
              rw [hdiv_bound] at hr_ge
              have hlt : r'.val < (2 ^ (n - m) - 2) * 2 ^ m := by omega
              exact (Nat.div_lt_iff_lt_mul hk_pos).mpr hlt
            have hq_le : r'.val / 2 ^ m + 1 < 2 ^ (n - m) - 2 := by omega
            have hrem : r'.val % 2 ^ m < 2 ^ m := Nat.mod_lt _ hk_pos
            have hdiv_add := Nat.div_add_mod r'.val (2 ^ m)
            have : (r'.val / 2 ^ m + 1) * 2 ^ m + r'.val % 2 ^ m <
                (2 ^ (n - m) - 2) * 2 ^ m := by
              have hstep : (r'.val / 2 ^ m + 1 + 1) * 2 ^ m ≤ (2 ^ (n - m) - 2) * 2 ^ m :=
                Nat.mul_le_mul_right (2 ^ m) (by omega)
              nlinarith
            have hdiv_bound : (2 ^ n - 2 * 2 ^ m) = (2 ^ (n - m) - 2) * 2 ^ m := by
              rw [Nat.sub_mul, ← hN_mul]
            rw [hdiv_bound]
            nlinarith
        · by_cases hc_ge : 2 ^ n - 2 * 2 ^ m ≤ c'.val
          · exfalso; apply hnot; exact ⟨by omega, hc_ge⟩
          · refine ⟨?_, by omega⟩
            have hq_lt : c'.val / 2 ^ m < 2 ^ (n - m) - 2 := by
              have hdiv_bound : (2 ^ n - 2 * 2 ^ m) = (2 ^ (n - m) - 2) * 2 ^ m := by
                rw [Nat.sub_mul, ← hN_mul]
              rw [hdiv_bound] at hc_ge
              exact (Nat.div_lt_iff_lt_mul hk_pos).mpr (by omega)
            have hq_le : c'.val / 2 ^ m + 1 < 2 ^ (n - m) - 2 := by omega
            have hrem : c'.val % 2 ^ m < 2 ^ m := Nat.mod_lt _ hk_pos
            have hdiv_add := Nat.div_add_mod c'.val (2 ^ m)
            have hstep : (c'.val / 2 ^ m + 1 + 1) * 2 ^ m ≤ (2 ^ (n - m) - 2) * 2 ^ m :=
              Nat.mul_le_mul_right (2 ^ m) (by omega)
            have hdiv_bound : (2 ^ n - 2 * 2 ^ m) = (2 ^ (n - m) - 2) * 2 ^ m := by
              rw [Nat.sub_mul, ← hN_mul]
            rw [hdiv_bound]
            nlinarith
      -- Since `r' < N - 2k`, we have `k ≤ r.val` (else `r' ≥ N - k`), and similarly `k ≤ c.val`.
      have hkr : 2 ^ m ≤ r.val := by
        by_contra hlt
        simp only [hlt, ↓reduceIte] at hr'
        omega
      have hkc : 2 ^ m ≤ c.val := by
        by_contra hlt
        simp only [hlt, ↓reduceIte] at hc'
        omega
      simp only [hkr, ↓reduceIte] at hr'
      simp only [hkc, ↓reduceIte] at hc'
      rcases hxor with ⟨hc_eq, heven⟩ | ⟨hr_eq, heven⟩
      · have hrc : c.val = r.val + 2 ^ m := by omega
        have hle : r.val ≤ c.val := by omega
        refine ⟨by rw [Nat.dist, Nat.sub_eq_zero_of_le hle, zero_add]; omega, ?_⟩
        rw [min_eq_left hle]
        have hdiv_sub : r'.val / 2 ^ m + 1 = r.val / 2 ^ m := by
          have : r.val = r'.val + 2 ^ m := by omega
          rw [this, Nat.add_div_right _ hk_pos]
        omega
      · have hcr : r.val = c.val + 2 ^ m := by omega
        have hle : c.val ≤ r.val := by omega
        refine ⟨by rw [Nat.dist, Nat.sub_eq_zero_of_le hle, add_zero]; omega, ?_⟩
        rw [min_eq_right hle]
        have hdiv_sub : c'.val / 2 ^ m + 1 = c.val / 2 ^ m := by
          have : c.val = c'.val + 2 ^ m := by omega
          rw [this, Nat.add_div_right _ hk_pos]
        omega
    · rintro ⟨hd, hodd⟩
      rcases le_total r.val c.val with hle | hle
      · rw [min_eq_left hle] at hodd
        rw [Nat.dist, Nat.sub_eq_zero_of_le hle, zero_add] at hd
        have hkr : 2 ^ m ≤ r.val := by
          by_contra hlt
          rw [Nat.div_eq_of_lt (by omega)] at hodd
          omega
        have hkc : 2 ^ m ≤ c.val := by omega
        simp only [hkr, ↓reduceIte] at hr'
        simp only [hkc, ↓reduceIte] at hc'
        have hr_lt : r.val < 2 ^ n - 2 * 2 ^ m + 2 ^ m := by
          have hc_lt : c.val < 2 ^ n := c.isLt
          have hq_lt : r.val / 2 ^ m < 2 ^ (n - m) - 1 := by
            have : r.val < (2 ^ (n - m) - 1) * 2 ^ m := by
              rw [Nat.sub_mul, one_mul, ← hN_mul]
              omega
            exact (Nat.div_lt_iff_lt_mul hk_pos).mpr this
          -- `2^(n-m)` is even, so `2^(n-m) - 1` is odd; `r.val / k` is odd and `< 2^(n-m) - 1`,
          -- hence `r.val / k ≤ 2^(n-m) - 3`, i.e., `r.val < (2^(n-m) - 2) * k = N - 2k`!
          have h4 : 4 ≤ 2 ^ (n - m) := by nlinarith
          have hq_le : r.val / 2 ^ m + 1 < 2 ^ (n - m) - 1 := by omega
          have hrem : r.val % 2 ^ m < 2 ^ m := Nat.mod_lt _ hk_pos
          have hdiv_add := Nat.div_add_mod r.val (2 ^ m)
          have hstep : (r.val / 2 ^ m + 1) * 2 ^ m ≤ (2 ^ (n - m) - 2) * 2 ^ m :=
            Nat.mul_le_mul_right (2 ^ m) (by omega)
          have hdiv_bound : (2 ^ n - 2 * 2 ^ m) = (2 ^ (n - m) - 2) * 2 ^ m := by
            rw [Nat.sub_mul, ← hN_mul]
          nlinarith
        have hr'_lt : r'.val < 2 ^ n - 2 * 2 ^ m := by omega
        have hdiv_sub : r'.val / 2 ^ m + 1 = r.val / 2 ^ m := by
          have : r.val = r'.val + 2 ^ m := by omega
          rw [this, Nat.add_div_right _ hk_pos]
        refine ⟨fun ⟨h1, _⟩ ↦ by omega, ?_⟩
        rw [xor_eq_two_pow_iff]
        left
        exact ⟨by omega, by omega⟩
      · rw [min_eq_right hle] at hodd
        rw [Nat.dist, Nat.sub_eq_zero_of_le hle, add_zero] at hd
        have hkc : 2 ^ m ≤ c.val := by
          by_contra hlt
          rw [Nat.div_eq_of_lt (by omega)] at hodd
          omega
        have hkr : 2 ^ m ≤ r.val := by omega
        simp only [hkr, ↓reduceIte] at hr'
        simp only [hkc, ↓reduceIte] at hc'
        have hc_lt_bound : c.val < 2 ^ n - 2 * 2 ^ m + 2 ^ m := by
          have hr_lt : r.val < 2 ^ n := r.isLt
          have hq_lt : c.val / 2 ^ m < 2 ^ (n - m) - 1 := by
            have : c.val < (2 ^ (n - m) - 1) * 2 ^ m := by
              rw [Nat.sub_mul, one_mul, ← hN_mul]
              omega
            exact (Nat.div_lt_iff_lt_mul hk_pos).mpr this
          have hrem : c.val % 2 ^ m < 2 ^ m := Nat.mod_lt _ hk_pos
          have hdiv_add := Nat.div_add_mod c.val (2 ^ m)
          have hstep : (c.val / 2 ^ m + 1) * 2 ^ m ≤ (2 ^ (n - m) - 2) * 2 ^ m :=
            Nat.mul_le_mul_right (2 ^ m) (by omega)
          have hdiv_bound : (2 ^ n - 2 * 2 ^ m) = (2 ^ (n - m) - 2) * 2 ^ m := by
            rw [Nat.sub_mul, ← hN_mul]
          nlinarith
        have hc'_lt : c'.val < 2 ^ n - 2 * 2 ^ m := by omega
        have hdiv_sub : c'.val / 2 ^ m + 1 = c.val / 2 ^ m := by
          have : c.val = c'.val + 2 ^ m := by omega
          rw [this, Nat.add_div_right _ hk_pos]
        refine ⟨fun ⟨_, h2⟩ ↦ by omega, ?_⟩
        rw [xor_eq_two_pow_iff]
        right
        exact ⟨by omega, by omega⟩
  by_cases hcond : Nat.dist r.val c.val = 2 ^ m ∧ (min r.val c.val / 2 ^ m) % 2 = 1
  · simp only [hcond, and_self, ↓reduceIte]
    obtain ⟨hnot, hxor⟩ := htrunc_iff.mpr hcond
    simp only [hnot, hxor, ↓reduceIte, mul_one]
  · simp only [hcond, ↓reduceIte]
    by_cases hcut : 2 ^ n - 2 * 2 ^ m ≤ r'.val ∧ 2 ^ n - 2 * 2 ^ m ≤ c'.val
    · simp only [hcut, and_self, ↓reduceIte, mul_zero]
    · have hnotxor : r'.val ^^^ c'.val ≠ 2 ^ m := fun hxor ↦ hcond (htrunc_iff.mp ⟨hcut, hxor⟩)
      simp only [hcut, hnotxor, ↓reduceIte, mul_zero]

/-- Theorem 1, Case 2 (repaired conjugation direction, `main.tex:135`):
for $m < n - 1$ and $k = 2^m$,
$M_k = a_k (T_k + P^{-k} E_k P^k)$ where $P$ is the cyclic decrement operator
$P\ket{i} = \ket{(i - 1) \bmod 2^n}$. -/
theorem theorem1_sub_top_bit {n m : ℕ} (hm : m + 1 < n) (a : ℕ → ℝ) :
    diagComponent n a (2 ^ m) =
      (a (2 ^ m) : ℂ) •
        (pauliXAt n m + (cyclicDecMat n ^ (2 ^ m))⁻¹ * truncOp n m * cyclicDecMat n ^ (2 ^ m)) := by
  rw [diagComponent_eq_even_add_odd, diagComponentEven_eq_smul_pauliXAt (by omega),
    diagComponentOdd_eq_smul_conj_truncOp hm, smul_add]

/-- Combined Theorem 1 (`\label{theorem:1}`, `main.tex:129-147`, with repaired conjugation
$P^{-k} E_k P^k$ for cyclic decrement $P$): for $m < n$ and $k = 2^m$,
$M_k = a_k (T_k + P^{-k} E_k P^k)$ if $m < n - 1$, and $M_k = a_k T_k$ if $m = n - 1$. -/
theorem theorem1 {n m : ℕ} (hm : m < n) (a : ℕ → ℝ) :
    diagComponent n a (2 ^ m) =
      if m < n - 1 then
        (a (2 ^ m) : ℂ) •
          (pauliXAt n m + (cyclicDecMat n ^ (2 ^ m))⁻¹ * truncOp n m * cyclicDecMat n ^ (2 ^ m))
      else
        (a (2 ^ m) : ℂ) • pauliXAt n m := by
  by_cases hlt : m < n - 1
  · simp only [hlt, ↓reduceIte]
    exact theorem1_sub_top_bit (by omega) a
  · simp only [hlt, ↓reduceIte]
    have hmeq : m = n - 1 := by omega
    subst hmeq
    exact theorem1_top_bit (by omega) a

/-- The cyclic increment permutation matrix $P_{\mathrm{inc}} = P^{-1} = P^T$ acting as
$P_{\mathrm{inc}} \ket{i} = \ket{(i + 1) \bmod 2^n}$. -/
noncomputable def cyclicIncMat (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (cyclicDecMat n)⁻¹

/-- Equivalent formulation of Theorem 1 (Case 2) using the cyclic increment matrix
$P_{\mathrm{inc}} = P^{-1}$: $M_k = a_k (T_k + P_{\mathrm{inc}}^k E_k P_{\mathrm{inc}}^{-k})$.
-/
theorem theorem1_cyclicInc {n m : ℕ} (hm : m + 1 < n) (a : ℕ → ℝ) :
    diagComponent n a (2 ^ m) =
      (a (2 ^ m) : ℂ) •
        (pauliXAt n m + cyclicIncMat n ^ (2 ^ m) * truncOp n m * (cyclicIncMat n ^ (2 ^ m))⁻¹) := by
  have hpow : cyclicIncMat n ^ (2 ^ m) = (cyclicDecMat n ^ (2 ^ m))⁻¹ := by
    rw [cyclicIncMat, cyclicDecMat_inv_eq_transpose, cyclicDecMat_pow_inv]
  have hpow_inv : (cyclicIncMat n ^ (2 ^ m))⁻¹ = cyclicDecMat n ^ (2 ^ m) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hpow, cyclicDecMat_pow_inv, cyclicDecMat_transpose_pow_eq_permMatrixHom,
      cyclicDecMat_pow_eq_permMatrixHom, ← map_mul, inv_pow, inv_mul_cancel, map_one]
  rw [hpow_inv, hpow]
  exact theorem1_sub_top_bit hm a

/-- Counterexample for the literal conjugation direction in Theorem 1 (`\label{theorem:1}`,
`main.tex:135, 139, 174`): for every $n \ge 2$, every $m < n - 1$, and every $a_{2^m} \neq 0$,
the literal expression $a_k (T_k + P^k E_k P^{-k})$ with cyclic decrement
$P\ket{i} = \ket{(i - 1) \bmod 2^n}$ differs from $M_k$ at entry $(2^n - 2^m, 0)$. -/
theorem theorem1_literal_conj_ne {n m : ℕ} (hm : m + 1 < n) (a : ℕ → ℝ) (ha : a (2 ^ m) ≠ 0) :
    diagComponent n a (2 ^ m) ≠
      (a (2 ^ m) : ℂ) •
        (pauliXAt n m + cyclicDecMat n ^ (2 ^ m) * truncOp n m * (cyclicDecMat n ^ (2 ^ m))⁻¹) := by
  intro heq
  have hm_lt : m < n := by omega
  have hk_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  have h4k_le : 4 * 2 ^ m ≤ 2 ^ n := by
    calc
      4 * 2 ^ m = 2 ^ (m + 2) := by rw [pow_succ, pow_succ]; ring
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  let r : Fin (2 ^ n) := ⟨2 ^ n - 2 ^ m, by omega⟩
  let c : Fin (2 ^ n) := ⟨0, Nat.two_pow_pos n⟩
  have hrc := congr_fun (congr_fun heq r) c
  simp only [diagComponent_apply, Matrix.smul_apply, Matrix.add_apply, pauliXAt_apply hm_lt,
    cyclicDecMat_conj_apply, truncOp_apply, smul_eq_mul] at hrc
  have hdist_ne : Nat.dist r.val c.val ≠ 2 ^ m := by
    dsimp [r, c]; rw [Nat.dist]; omega
  have hxor_ne : r.val ^^^ c.val ≠ 2 ^ m := by
    dsimp [r, c]; rw [Nat.xor_zero]; omega
  have hr_shift : (((cyclicDecPerm n)⁻¹ ^ (2 ^ m)) r : ℕ) = 0 := by
    rw [cyclicDecPerm_inv_pow_val]
    dsimp [r]
    rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  have hc_shift : (((cyclicDecPerm n)⁻¹ ^ (2 ^ m)) c : ℕ) = 2 ^ m := by
    rw [cyclicDecPerm_inv_pow_val]
    dsimp [c]
    rw [zero_add, Nat.mod_eq_of_lt (by omega)]
  simp only [hdist_ne, hxor_ne, hr_shift, hc_shift, ↓reduceIte] at hrc
  have hnot_cut : ¬ (2 ^ n - 2 * 2 ^ m ≤ 0 ∧ 2 ^ n - 2 * 2 ^ m ≤ 2 ^ m) := by omega
  simp only [hnot_cut, Nat.zero_xor, ↓reduceIte, zero_add, mul_one] at hrc
  exact Complex.ofReal_ne_zero.mpr ha hrc.symm

/-- Concrete ground witness of `theorem1_literal_conj_ne` at `n = 2, m = 0, k = 1, a_1 = 1`. -/
theorem theorem1_literal_conj_counterexample_n2 :
    diagComponent 2 (fun _ ↦ 1) (2 ^ 0) ≠
      ((1 : ℝ) : ℂ) •
        (pauliXAt 2 0 + cyclicDecMat 2 ^ (2 ^ 0) * truncOp 2 0 * (cyclicDecMat 2 ^ (2 ^ 0))⁻¹) :=
  theorem1_literal_conj_ne (n := 2) (m := 0) (by omega) (fun _ ↦ 1) one_ne_zero

/-- Literal 0-based strict-inequality truncation (`i > 2^n - 2k ∧ j > 2^n - 2k`) from
`main.tex:143-144` (intended for 1-based matrix indices `1, ..., 2^n`). -/
def truncOpLiteralZeroBased (n m : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun r c ↦
    if 2 ^ n - 2 * 2 ^ m < r.val ∧ 2 ^ n - 2 * 2 ^ m < c.val then 0 else pauliXAt n m r c

/-- Indexing-convention witness: interpreting `i > 2^n - 2k ∧ j > 2^n - 2k` (`main.tex:143-144`)
on 0-based `Fin (2^n)` indices fails to zero the bottom-right `2k × 2k` block at `n = 2, m = 0`,
differing from `truncOp 2 0` at entry `(2, 3)`. -/
theorem truncOpLiteralZeroBased_ne_truncOp_n2 :
    truncOpLiteralZeroBased 2 0 ≠ truncOp 2 0 := by
  intro h
  have h23 := congr_fun (congr_fun h ⟨2, by omega⟩) ⟨3, by omega⟩
  simp [truncOpLiteralZeroBased, truncOp_apply, pauliXAt_apply (show 0 < 2 by omega)] at h23

/-- Non-commutativity claim (`main.tex:220`): for every $m < n - 1$ and $k = 2^m$,
`T_k` and `P^{-k} E_k P^k` do not commute. -/
theorem not_commute_pauliXAt_conj_truncOp {n m : ℕ} (hm : m + 1 < n) :
    ¬ Commute (pauliXAt n m)
        ((cyclicDecMat n ^ (2 ^ m))⁻¹ * truncOp n m * cyclicDecMat n ^ (2 ^ m)) := by
  intro hcomm
  have hm_lt : m < n := by omega
  have hk_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  have h4k_le : 4 * 2 ^ m ≤ 2 ^ n := by
    calc
      4 * 2 ^ m = 2 ^ (m + 2) := by rw [pow_succ, pow_succ]; ring
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  have hk_le : 2 ^ m ≤ 2 ^ n := by omega
  -- Evaluate `(T_k * (P^{-k} E_k P^k))` vs `((P^{-k} E_k P^k) * T_k)` at `(3k, k)`.
  let r : Fin (2 ^ n) := ⟨3 * 2 ^ m, by omega⟩
  let c : Fin (2 ^ n) := ⟨2 ^ m, by omega⟩
  have hent := congr_fun (congr_fun hcomm.eq r) c
  rw [Matrix.mul_apply, Matrix.mul_apply] at hent
  -- On the LHS, only `j = 2k` contributes: `T_k (3k, 2k) = 1` and `(P^{-k} E_k P^k) (2k, k) = 1`.
  have hlhs :
      (∑ j : Fin (2 ^ n),
        pauliXAt n m r j * ((cyclicDecMat n ^ (2 ^ m))⁻¹ * truncOp n m * cyclicDecMat n ^ (2 ^ m))
          j c) = 1 := by
    let j0 : Fin (2 ^ n) := ⟨2 * 2 ^ m, by omega⟩
    rw [Finset.sum_eq_single j0]
    · have h1 : pauliXAt n m r j0 = 1 := by
        rw [pauliXAt_apply hm_lt]
        have hxor : r.val ^^^ j0.val = 2 ^ m := by
          rw [xor_eq_two_pow_iff]
          right
          refine ⟨by dsimp [r, j0]; omega, ?_⟩
          dsimp [j0]
          rw [Nat.mul_div_cancel _ hk_pos]
        simp only [hxor, ↓reduceIte]
      have h2 : ((cyclicDecMat n ^ (2 ^ m))⁻¹ * truncOp n m * cyclicDecMat n ^ (2 ^ m)) j0 c =
          1 := by
        rw [cyclicDecMat_inv_conj_apply, truncOp_apply, pauliXAt_apply hm_lt]
        have hj0' : ((cyclicDecPerm n ^ (2 ^ m)) j0 : ℕ) = 2 ^ m := by
          rw [cyclicDecPerm_pow_val_sub hk_le]
          dsimp [j0]
          have hle : 2 ^ m ≤ 2 * 2 ^ m := by omega
          simp only [hle, ↓reduceIte]
          omega
        have hc' : ((cyclicDecPerm n ^ (2 ^ m)) c : ℕ) = 0 := by
          rw [cyclicDecPerm_pow_val_sub hk_le]
          dsimp [c]
          simp only [le_refl, ↓reduceIte, Nat.sub_self]
        have hnotcut : ¬ (2 ^ n - 2 * 2 ^ m ≤ 2 ^ m ∧ 2 ^ n - 2 * 2 ^ m ≤ 0) := by omega
        simp only [hj0', hc', hnotcut, Nat.xor_zero, ↓reduceIte]
      rw [h1, h2, mul_one]
    · intro j _ hj
      have h0 : pauliXAt n m r j = 0 := by
        rw [pauliXAt_apply hm_lt]
        refine ite_eq_right fun hxor ↦ False.elim (hj (Fin.ext ?_))
        have hr_xor : r.val ^^^ 2 ^ m = 2 * 2 ^ m := by
          have : r.val ^^^ (2 * 2 ^ m) = 2 ^ m := by
            rw [xor_eq_two_pow_iff]
            right
            refine ⟨by dsimp [r]; omega, ?_⟩
            rw [Nat.mul_div_cancel _ hk_pos]
          calc
            r.val ^^^ 2 ^ m = r.val ^^^ (r.val ^^^ (2 * 2 ^ m)) := by rw [this]
            _ = 2 * 2 ^ m := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        calc
          j.val = r.val ^^^ (r.val ^^^ j.val) := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
          _ = r.val ^^^ 2 ^ m := by rw [hxor]
          _ = 2 * 2 ^ m := hr_xor
      rw [h0, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- On the RHS, `T_k j c ≠ 0` forces `j = 0`, where `(P^{-k} E_k P^k) (3k, 0) = 0`.
  have hrhs :
      (∑ j : Fin (2 ^ n),
        ((cyclicDecMat n ^ (2 ^ m))⁻¹ * truncOp n m * cyclicDecMat n ^ (2 ^ m)) r j *
          pauliXAt n m j c) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj0 : j.val = 0
    · have h0 :
          ((cyclicDecMat n ^ (2 ^ m))⁻¹ * truncOp n m * cyclicDecMat n ^ (2 ^ m)) r j = 0 := by
        rw [cyclicDecMat_inv_conj_apply, truncOp_apply, pauliXAt_apply hm_lt]
        have hr' : ((cyclicDecPerm n ^ (2 ^ m)) r : ℕ) = 2 * 2 ^ m := by
          rw [cyclicDecPerm_pow_val_sub hk_le]
          dsimp [r]
          have hle : 2 ^ m ≤ 3 * 2 ^ m := by omega
          simp only [hle, ↓reduceIte]
          omega
        have hj' : ((cyclicDecPerm n ^ (2 ^ m)) j : ℕ) = 2 ^ n - 2 ^ m := by
          have hnot : ¬ (2 ^ m ≤ 0) := by omega
          rw [cyclicDecPerm_pow_val_sub hk_le, hj0]
          simp only [hnot, ↓reduceIte, zero_add]
        rw [hr', hj']
        split_ifs with hcut hxor
        · rfl
        · exfalso
          -- `r' = 2k`, `j' = N - k`, so `r' ^^^ j' = k` would give `N - k = 3k` or `N - k = k`,
          --Wait: if `N = 4k` (`n = m + 2`), `r' = 2k`, `j' = 3k`, BOTH `≥ N - 2k = 2k`!
          -- So `hcut` ALREADY fired! Let's check: `r' = 2k` and `j' = N - k` with `r' ^^^ j' = k`
          -- forces `j' ≤ 3k`, hence `N ≤ 4k`, hence `N = 4k`, so `N - 2k = 2k ≤ r'` and `≤ j'`!
          rw [xor_eq_two_pow_iff] at hxor
          rcases hxor with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact hcut ⟨by omega, by omega⟩
          · omega
        · rfl
      rw [h0, zero_mul]
    · have h0 : pauliXAt n m j c = 0 := by
        rw [pauliXAt_apply hm_lt]
        refine ite_eq_right fun hxor ↦ False.elim (hj0 ?_)
        calc
          j.val = (j.val ^^^ c.val) ^^^ c.val := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
          _ = 2 ^ m ^^^ 2 ^ m := by rw [hxor]
          _ = 0 := Nat.xor_self _
      rw [h0, mul_zero]
  rw [hlhs, hrhs] at hent
  exact one_ne_zero hent

end Theorem1

/-! ### 3. Theorem 2: Congruence-Class Cancellation (`main.tex:178-200`) -/

section Theorem2

/-- The correction term $\mathcal{C}_k = \frac{1}{a_k} M_k - T'_k$ (defined with unit coefficient
so that $M_k = a_k (T'_k + \mathcal{C}_k)$ for all $a_k$, `main.tex:182-185`). -/
def correctionTerm (n k : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  diagComponent n (fun _ ↦ 1) k - pauliXString n k

/-- Decomposition $M_k = a_k (T'_k + \mathcal{C}_k)$ (`main.tex:184`). -/
theorem diagComponent_eq_smul_pauliXString_add_correctionTerm (n : ℕ) (a : ℕ → ℝ) (k : ℕ) :
    diagComponent n a k = (a k : ℂ) • (pauliXString n k + correctionTerm n k) := by
  rw [correctionTerm, add_sub_cancel]
  ext r c
  simp only [diagComponent_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Exact cancellation of correction terms over a complete congruence class (`main.tex:193`):
for every $1 \le j \le n$, $\sum_{k \in C_j} \mathcal{C}_k = 0$. -/
theorem sum_correctionTerm_eq_zero {n j : ℕ} (hj1 : 1 ≤ j) :
    ∑ k ∈ congruenceClass n j, correctionTerm n k = 0 := by
  ext r c
  rw [Matrix.sum_apply, Matrix.zero_apply]
  have hsum : (∑ k ∈ congruenceClass n j, correctionTerm n k r c) =
      (∑ k ∈ congruenceClass n j, diagComponent n (fun _ ↦ 1) k r c) -
        ∑ k ∈ congruenceClass n j, pauliXString n k r c := by
    rw [← Finset.sum_sub_distrib]
    rfl
  rw [hsum, sub_eq_zero]
  have h1 : (∑ k ∈ congruenceClass n j, diagComponent n (fun _ ↦ 1) k r c) =
      if Nat.dist r.val c.val ∈ congruenceClass n j then 1 else 0 := by
    by_cases hmem : Nat.dist r.val c.val ∈ congruenceClass n j
    · simp only [hmem, ↓reduceIte]
      rw [Finset.sum_eq_single (Nat.dist r.val c.val)]
      · simp [diagComponent_apply]
      · intro k _ hk; simp [diagComponent_apply, Ne.symm hk]
      · intro h; exact (h hmem).elim
    · simp only [hmem, ↓reduceIte]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [diagComponent_apply]
      refine ite_eq_right fun heq ↦ False.elim ?_
      exact hmem (heq ▸ hk)
  have h2 : (∑ k ∈ congruenceClass n j, pauliXString n k r c) =
      if (r.val ^^^ c.val) ∈ congruenceClass n j then 1 else 0 := by
    by_cases hmem : (r.val ^^^ c.val) ∈ congruenceClass n j
    · simp only [hmem, ↓reduceIte]
      rw [Finset.sum_eq_single (r.val ^^^ c.val)]
      · have hlt : r.val ^^^ c.val < 2 ^ n := (mem_congruenceClass.mp hmem).2.1
        simp [pauliXString_apply hlt]
      · intro k hk hne
        have hlt : k < 2 ^ n := (mem_congruenceClass.mp hk).2.1
        simp [pauliXString_apply hlt, Ne.symm hne]
      · intro h; exact (h hmem).elim
    · simp only [hmem, ↓reduceIte]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hlt : k < 2 ^ n := (mem_congruenceClass.mp hk).2.1
      rw [pauliXString_apply hlt]
      refine ite_eq_right fun heq ↦ False.elim ?_
      exact hmem (heq ▸ hk)
  rw [h1, h2]
  have hmem_iff : Nat.dist r.val c.val ∈ congruenceClass n j ↔
      (r.val ^^^ c.val) ∈ congruenceClass n j := by
    rw [mem_congruenceClass, mem_congruenceClass]
    have hdist_lt : Nat.dist r.val c.val < 2 ^ n := by
      have := r.isLt; have := c.isLt; rw [Nat.dist]; omega
    have hxor_lt : r.val ^^^ c.val < 2 ^ n := Nat.xor_lt_two_pow r.isLt c.isLt
    have hmod := nat_dist_mod_pow_iff_xor r.val c.val hj1
    have hpow_pos : 1 ≤ 2 ^ (j - 1) := Nat.one_le_two_pow
    constructor
    · rintro ⟨_, _, hm⟩
      have hxm : (r.val ^^^ c.val) % 2 ^ j = 2 ^ (j - 1) := hmod.mp hm
      have hx_pos : 1 ≤ r.val ^^^ c.val := by
        by_contra h0
        have h0' : r.val ^^^ c.val = 0 := by omega
        rw [h0', Nat.zero_mod] at hxm
        omega
      exact ⟨hx_pos, hxor_lt, hxm⟩
    · rintro ⟨_, _, hm⟩
      have hdm : Nat.dist r.val c.val % 2 ^ j = 2 ^ (j - 1) := hmod.mpr hm
      have hd_pos : 1 ≤ Nat.dist r.val c.val := by
        by_contra h0
        have h0' : Nat.dist r.val c.val = 0 := by omega
        rw [h0', Nat.zero_mod] at hdm
        omega
      exact ⟨hd_pos, hdist_lt, hdm⟩
  simp [hmem_iff]

/-- Membership of the base representative `2 ^ (j - 1)` in `congruenceClass n j` for
`1 ≤ j ≤ n` (`main.tex:179, 186`). -/
theorem two_pow_pred_mem_congruenceClass {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    2 ^ (j - 1) ∈ congruenceClass n j := by
  rw [mem_congruenceClass]
  have hlt1 : 2 ^ (j - 1) < 2 ^ j := Nat.pow_lt_pow_right (by omega) (by omega)
  have hlt2 : 2 ^ (j - 1) < 2 ^ n := Nat.pow_lt_pow_right (by omega) (by omega)
  exact ⟨Nat.one_le_two_pow, hlt2, Nat.mod_eq_of_lt hlt1⟩

/-- Theorem 2 (`main.tex:178-200`): for any integer `j ≥ 1` (in particular `1 ≤ j < n` as stated
in `main.tex:179`), if the coefficients `a k` are constant on `C_j` (equal to `a (2 ^ (j - 1))`),
then $\sum_{k \in C_j} M_k = a_{2^{j-1}} \sum_{k \in C_j} \bigotimes_{i=1}^n X^{b_i(k)}$. -/
theorem theorem2 {n j : ℕ} (hj1 : 1 ≤ j) (a : ℕ → ℝ)
    (hconst : ∀ k ∈ congruenceClass n j, a k = a (2 ^ (j - 1))) :
    ∑ k ∈ congruenceClass n j, diagComponent n a k =
      (a (2 ^ (j - 1)) : ℂ) • ∑ k ∈ congruenceClass n j, pauliXString n k := by
  have hterm :
      ∑ k ∈ congruenceClass n j, diagComponent n a k =
        (a (2 ^ (j - 1)) : ℂ) •
          ((∑ k ∈ congruenceClass n j, pauliXString n k) +
            ∑ k ∈ congruenceClass n j, correctionTerm n k) := by
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [diagComponent_eq_smul_pauliXString_add_correctionTerm, hconst k hk]
  rw [hterm, sum_correctionTerm_eq_zero hj1, add_zero]

end Theorem2

end Papers.arxiv_2508_10167

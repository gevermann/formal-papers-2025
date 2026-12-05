module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Volkov, Magnus Wiktorsson, "First
   to reach $n$ game", arXiv:2506.08782 (v4), https://arxiv.org/abs/2506.08782v4. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08782.Defs
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Exact Expectation Formula and Catalan Identities for the Constant Model

This module formalizes Section 2.2 (Theorem 2.1, the Catalan generating function remark, and the
iterated limit corollary) together with the combinatorial proofs in Section 5 of Volkov and
Wiktorsson, *First to reach $n$ game* (`arXiv:2506.08782v4`).

## Main declarations

- `Papers.arxiv_2506_08782.catalanNum`: the $j$-th Catalan number
  $C_j = \frac{1}{j+1}\binom{2j}{j}$, with identities relating $C_j$ to $\binom{2j}{j}$,
  $\frac{(2j)!}{j!(j+1)!}$, $\binom{2j}{j} - \binom{2j}{j-1}$, and explicit initial values.
- `Papers.arxiv_2506_08782.alternating_sum_choose_mul_choose`: the alternating binomial identity
  $\sum_{k=0}^m (-1)^k \binom{a+k}{a} \binom{b}{m-k} = (-1)^m \binom{a-b+m}{m}$ for $a \ge b + m$.
- `Papers.arxiv_2506_08782.alternating_sum_choose_mul_sub_eq_catalan`: the main combinatorial
  summation identity evaluating $\sum_{k=0}^j \binom{n-1+k}{k}\binom{n-1-j}{j-k}(-1)^k(n-k)$
  as $(-1)^j n C_j$.
- `Papers.arxiv_2506_08782.pow_sub_pow_eq_sub_mul_sum`: the polynomial expansion of $p^m - q^m$
  in powers of $-pq$ when $p + q = 1$.
- `Papers.arxiv_2506_08782.expected_netProfit_eq_catalan_sum`: exact formula
  $\mathbb{E}[Z_{n,p}] = n(2p - 1)\sum_{j=0}^{n-1} C_j (p(1-p))^j$.
- `Papers.arxiv_2506_08782.sum_catalanNum_mul_quarter_pow_eq`,
  `Papers.arxiv_2506_08782.hasSum_catalanNum_mul_quarter_pow`,
  `Papers.arxiv_2506_08782.hasSum_catalanNum_mul_pow_of_mem_Ioo`,
  `Papers.arxiv_2506_08782.hasSum_catalanNum_mul_pow_of_mem_Ioc`: closed-form partial sums at
  $z = 1/4$ and the generating function $\sum_{j=0}^\infty C_j z^j = (1 - \sqrt{1 - 4z})/(2z)$.
- `Papers.arxiv_2506_08782.tendsto_expected_netProfit_div_nhdsGT_half`,
  `Papers.arxiv_2506_08782.tendsto_sum_catalanNum_mul_quarter_pow_atTop`,
  `Papers.arxiv_2506_08782.tendsto_limUnder_expected_netProfit_div_atTop`: the inner limit
  $p \downarrow 1/2$, outer limit $n \to \infty$, and combined iterated limit
  $\lim_{n\to\infty}\lim_{p\downarrow 1/2} \mathbb{E}[Z_{n,p}]/(n\mu) = 2$.
- `Papers.arxiv_2506_08782.exists_nondegenerate_constantExact_witness`: non-vacuity witness.

## Axioms

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2506_08782

open Filter Topology
open scoped BigOperators

/-! ### Catalan numbers and basic identities -/

section CatalanIdentities

/-- The $j$-th Catalan number $C_j = \frac{1}{j+1}\binom{2j}{j}$. -/
abbrev catalanNum (j : ℕ) : ℕ := _root_.catalan j

/-- Definitional expansion of `catalanNum`. -/
theorem catalanNum_def (j : ℕ) : catalanNum j = _root_.catalan j := rfl

/-- Multiplicative relation $(j + 1) C_j = \binom{2j}{j}$. -/
theorem succ_mul_catalanNum (j : ℕ) : (j + 1) * catalanNum j = Nat.choose (2 * j) j :=
  succ_mul_catalan_eq_centralBinom j

/-- Explicit division formula $C_j = \binom{2j}{j} / (j + 1)$. -/
theorem catalanNum_eq_centralBinom_div (j : ℕ) :
    catalanNum j = Nat.choose (2 * j) j / (j + 1) :=
  catalan_eq_centralBinom_div j

/-- Difference formula $C_j = \binom{2j}{j} - \binom{2j}{j - 1}$ for $j \ge 1$. -/
theorem catalanNum_eq_choose_sub {j : ℕ} (hj : 1 ≤ j) :
    catalanNum j = Nat.choose (2 * j) j - Nat.choose (2 * j) (j - 1) := by
  have hrel : (j + 1) * Nat.choose (2 * j) (j - 1) = j * Nat.choose (2 * j) j := by
    have h := Nat.choose_succ_right_eq (2 * j) (j - 1)
    have hj1 : j - 1 + 1 = j := Nat.sub_add_cancel hj
    have hj2 : 2 * j - (j - 1) = j + 1 := by omega
    rw [hj1, hj2] at h
    linarith
  have hmul :
      (j + 1) * (Nat.choose (2 * j) j - Nat.choose (2 * j) (j - 1)) =
        (j + 1) * catalanNum j := by
    rw [Nat.mul_sub, succ_mul_catalanNum, hrel, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos j) hmul.symm

/-- Integer difference formula $C_j = \binom{2j}{j} - \binom{2j}{j - 1}$ for $j \ge 1$. -/
theorem cast_catalanNum_eq_choose_sub {j : ℕ} (hj : 1 ≤ j) :
    (catalanNum j : ℤ) = (Nat.choose (2 * j) j : ℤ) - (Nat.choose (2 * j) (j - 1) : ℤ) := by
  have hle : Nat.choose (2 * j) (j - 1) ≤ Nat.choose (2 * j) j := by
    have h := Nat.choose_succ_right_eq (2 * j) (j - 1)
    have hj1 : j - 1 + 1 = j := Nat.sub_add_cancel hj
    have hj2 : 2 * j - (j - 1) = j + 1 := by omega
    rw [hj1, hj2] at h
    nlinarith
  rw [catalanNum_eq_choose_sub hj, Int.ofNat_sub hle]

/-- Explicit factorial formula $C_j = \frac{(2j)!}{j!(j + 1)!}$. -/
theorem catalanNum_eq_factorial_div (j : ℕ) :
    (catalanNum j : ℝ) =
      ((2 * j).factorial : ℝ) / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)) := by
  have hchoose : Nat.choose (2 * j) j * j.factorial * (2 * j - j).factorial = (2 * j).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ 2 * j)
  have hsub : 2 * j - j = j := by omega
  rw [hsub] at hchoose
  have hcat_nat : catalanNum j * j.factorial * (j + 1).factorial = (2 * j).factorial := by
    calc
      catalanNum j * j.factorial * (j + 1).factorial
        = catalanNum j * j.factorial * ((j + 1) * j.factorial) := by rw [Nat.factorial_succ]
      _ = ((j + 1) * catalanNum j) * j.factorial * j.factorial := by ring
      _ = Nat.choose (2 * j) j * j.factorial * j.factorial := by rw [succ_mul_catalanNum]
      _ = (2 * j).factorial := hchoose
  have hcat_real :
      (catalanNum j : ℝ) * ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)) =
        ((2 * j).factorial : ℝ) := by
    have hcast :
        (catalanNum j : ℝ) * (j.factorial : ℝ) * ((j + 1).factorial : ℝ) =
          ((2 * j).factorial : ℝ) := by
      exact_mod_cast hcat_nat
    linarith
  have hdenom : (j.factorial : ℝ) * ((j + 1).factorial : ℝ) ≠ 0 := by
    have h1 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have h2 : ((j + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + 1))
    exact mul_ne_zero h1 h2
  exact (eq_div_iff hdenom).mpr hcat_real

/-- Initial values $C_0 = 1, C_1 = 1, C_2 = 2, C_3 = 5, C_4 = 14, C_5 = 42, C_6 = 132$ of the
Catalan sequence. -/
theorem catalanNum_small_values :
    catalanNum 0 = 1 ∧ catalanNum 1 = 1 ∧ catalanNum 2 = 2 ∧ catalanNum 3 = 5 ∧
      catalanNum 4 = 14 ∧ catalanNum 5 = 42 ∧ catalanNum 6 = 132 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [catalanNum_eq_centralBinom_div]; decide)

end CatalanIdentities

/-! ### Alternating binomial identities -/

section BinomialIdentities

/-- Alternating binomial convolution identity: for $a \ge b + m$,
$$\sum_{k=0}^m (-1)^k \binom{a + k}{a} \binom{b}{m - k} = (-1)^m \binom{a - b + m}{m}.$$ -/
theorem alternating_sum_choose_mul_choose {a b m : ℕ} (habm : b + m ≤ a) :
    ∑ k ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ k * (Nat.choose (a + k) a : ℤ) * (Nat.choose b (m - k) : ℤ) =
      (-1 : ℤ) ^ m * (Nat.choose (a - b + m) m : ℤ) := by
  induction b generalizing m with
  | zero =>
    rw [Finset.sum_range_succ]
    have hzero :
        ∑ k ∈ Finset.range m,
          (-1 : ℤ) ^ k * (Nat.choose (a + k) a : ℤ) * (Nat.choose 0 (m - k) : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hlt : 0 < m - k := Nat.sub_pos_of_lt (Finset.mem_range.mp hk)
      rw [Nat.choose_eq_zero_of_lt hlt]
      simp
    rw [hzero, zero_add, Nat.sub_self, Nat.choose_zero_right, Nat.sub_zero,
      Nat.choose_symm_add]
    ring
  | succ b ih =>
    cases m with
    | zero =>
      simp
    | succ m =>
      rw [Finset.sum_range_succ]
      have hsplit :
          ∑ k ∈ Finset.range (m + 1),
            (-1 : ℤ) ^ k * (Nat.choose (a + k) a : ℤ) *
              (Nat.choose (b + 1) (m + 1 - k) : ℤ) =
          (∑ k ∈ Finset.range (m + 1),
            (-1 : ℤ) ^ k * (Nat.choose (a + k) a : ℤ) *
              (Nat.choose b (m + 1 - k) : ℤ)) +
          (∑ k ∈ Finset.range (m + 1),
            (-1 : ℤ) ^ k * (Nat.choose (a + k) a : ℤ) *
              (Nat.choose b (m - k) : ℤ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        have hsub : m + 1 - k = (m - k) + 1 := by omega
        rw [hsub, Nat.choose_succ_succ b (m - k)]
        push_cast
        ring
      rw [hsplit]
      have hlast :
          (-1 : ℤ) ^ (m + 1) * (Nat.choose (a + (m + 1)) a : ℤ) *
              (Nat.choose (b + 1) (m + 1 - (m + 1)) : ℤ) =
            (-1 : ℤ) ^ (m + 1) * (Nat.choose (a + (m + 1)) a : ℤ) *
              (Nat.choose b (m + 1 - (m + 1)) : ℤ) := by
        simp
      rw [hlast, add_assoc, add_comm
        (∑ k ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ k * (Nat.choose (a + k) a : ℤ) * (Nat.choose b (m - k) : ℤ)),
        ← add_assoc, ← Finset.sum_range_succ]
      rw [ih (by omega : b + (m + 1) ≤ a), ih (by omega : b + m ≤ a)]
      have hpascal :
          (Nat.choose (a - b + (m + 1)) (m + 1) : ℤ) =
            (Nat.choose (a - (b + 1) + (m + 1)) (m + 1) : ℤ) +
              (Nat.choose (a - b + m) m : ℤ) := by
        have h1 : a - b + (m + 1) = (a - (b + 1) + (m + 1)) + 1 := by omega
        have h2 : a - b + m = a - (b + 1) + (m + 1) := by omega
        rw [h1, h2, Nat.choose_succ_succ]
        push_cast
        ring
      rw [hpascal, pow_succ (-1 : ℤ) m]
      ring

/-- Symmetric form of `alternating_sum_choose_mul_choose` with lower index $k$ in
$\binom{a+k}{k}$. -/
theorem alternating_sum_choose_add_mul_choose {a b m : ℕ} (habm : b + m ≤ a) :
    ∑ k ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ k * (Nat.choose (a + k) k : ℤ) * (Nat.choose b (m - k) : ℤ) =
      (-1 : ℤ) ^ m * (Nat.choose (a - b + m) m : ℤ) := by
  have hcongr :
      ∑ k ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ k * (Nat.choose (a + k) k : ℤ) * (Nat.choose b (m - k) : ℤ) =
      ∑ k ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ k * (Nat.choose (a + k) a : ℤ) * (Nat.choose b (m - k) : ℤ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.choose_symm_add]
  rw [hcongr, alternating_sum_choose_mul_choose habm]

/-- Main Catalan binomial identity: for $n \ge 1$ and $j < n$,
$$\sum_{k=0}^j \binom{n - 1 + k}{k} \binom{n - 1 - j}{j - k} (-1)^k (n - k) = (-1)^j n C_j.$$ -/
theorem alternating_sum_choose_mul_sub_eq_catalan {n j : ℕ} (hn : 1 ≤ n) (hj : j < n) :
    ∑ k ∈ Finset.range (j + 1),
      (Nat.choose (n - 1 + k) k : ℤ) * (Nat.choose (n - 1 - j) (j - k) : ℤ) *
        (-1 : ℤ) ^ k * ((n : ℤ) - (k : ℤ)) =
      (-1 : ℤ) ^ j * (n : ℤ) * (catalanNum j : ℤ) := by
  cases j with
  | zero =>
    simp [catalanNum_def]
  | succ m =>
    have hsplit :
        ∑ k ∈ Finset.range (m + 2),
          (Nat.choose (n - 1 + k) k : ℤ) * (Nat.choose (n - 1 - (m + 1)) (m + 1 - k) : ℤ) *
            (-1 : ℤ) ^ k * ((n : ℤ) - (k : ℤ)) =
        (n : ℤ) * (∑ k ∈ Finset.range (m + 2),
          (-1 : ℤ) ^ k * (Nat.choose (n - 1 + k) k : ℤ) *
            (Nat.choose (n - 1 - (m + 1)) (m + 1 - k) : ℤ)) -
        (∑ k ∈ Finset.range (m + 2),
          (Nat.choose (n - 1 + k) k : ℤ) * (Nat.choose (n - 1 - (m + 1)) (m + 1 - k) : ℤ) *
            (-1 : ℤ) ^ k * (k : ℤ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hfirst :
        ∑ k ∈ Finset.range (m + 2),
          (-1 : ℤ) ^ k * (Nat.choose (n - 1 + k) k : ℤ) *
            (Nat.choose (n - 1 - (m + 1)) (m + 1 - k) : ℤ) =
          (-1 : ℤ) ^ (m + 1) * (Nat.choose (2 * (m + 1)) (m + 1) : ℤ) := by
      have hid := alternating_sum_choose_add_mul_choose
        (a := n - 1) (b := n - 1 - (m + 1)) (m := m + 1) (by omega)
      have harg : n - 1 - (n - 1 - (m + 1)) + (m + 1) = 2 * (m + 1) := by omega
      rwa [harg] at hid
    have hsecond :
        ∑ k ∈ Finset.range (m + 2),
          (Nat.choose (n - 1 + k) k : ℤ) * (Nat.choose (n - 1 - (m + 1)) (m + 1 - k) : ℤ) *
            (-1 : ℤ) ^ k * (k : ℤ) =
          -(n : ℤ) * ((-1 : ℤ) ^ m * (Nat.choose (2 * (m + 1)) m : ℤ)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, add_zero]
      have hterm :
          ∑ k ∈ Finset.range (m + 1),
            (Nat.choose (n - 1 + (k + 1)) (k + 1) : ℤ) *
              (Nat.choose (n - 1 - (m + 1)) (m + 1 - (k + 1)) : ℤ) *
              (-1 : ℤ) ^ (k + 1) * ((k + 1 : ℕ) : ℤ) =
          -(n : ℤ) * ∑ k ∈ Finset.range (m + 1),
            (-1 : ℤ) ^ k * (Nat.choose (n + k) k : ℤ) *
              (Nat.choose (n - 1 - (m + 1)) (m - k) : ℤ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have habs :
            (k + 1) * Nat.choose (n - 1 + (k + 1)) (k + 1) =
              Nat.choose (n + k) k * n := by
          have h1 : n - 1 + (k + 1) = n + k := by omega
          rw [h1]
          have h2 := Nat.choose_succ_right_eq (n + k) k
          have h3 : n + k - k = n := Nat.add_sub_cancel n k
          rw [h3] at h2
          linarith
        have habsZ :
            ((k + 1 : ℕ) : ℤ) * (Nat.choose (n - 1 + (k + 1)) (k + 1) : ℤ) =
              (Nat.choose (n + k) k : ℤ) * (n : ℤ) := by
          exact_mod_cast habs
        have hsub : m + 1 - (k + 1) = m - k := by omega
        rw [hsub, pow_succ (-1 : ℤ) k]
        calc
          (Nat.choose (n - 1 + (k + 1)) (k + 1) : ℤ) *
              (Nat.choose (n - 1 - (m + 1)) (m - k) : ℤ) *
              ((-1 : ℤ) ^ k * -1) * ((k + 1 : ℕ) : ℤ)
            = (((k + 1 : ℕ) : ℤ) * (Nat.choose (n - 1 + (k + 1)) (k + 1) : ℤ)) *
                (Nat.choose (n - 1 - (m + 1)) (m - k) : ℤ) * ((-1 : ℤ) ^ k * -1) := by ring
          _ = ((Nat.choose (n + k) k : ℤ) * (n : ℤ)) *
                (Nat.choose (n - 1 - (m + 1)) (m - k) : ℤ) * ((-1 : ℤ) ^ k * -1) := by
              rw [habsZ]
          _ = -(n : ℤ) * ((-1 : ℤ) ^ k * (Nat.choose (n + k) k : ℤ) *
                (Nat.choose (n - 1 - (m + 1)) (m - k) : ℤ)) := by ring
      rw [hterm]
      have hid := alternating_sum_choose_add_mul_choose
        (a := n) (b := n - 1 - (m + 1)) (m := m) (by omega)
      have harg : n - (n - 1 - (m + 1)) + m = 2 * (m + 1) := by omega
      rw [harg] at hid
      rw [hid]
    rw [hsplit, hfirst, hsecond, cast_catalanNum_eq_choose_sub (by omega : 1 ≤ m + 1)]
    have hm1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hm1, pow_succ (-1 : ℤ) m]
    ring

end BinomialIdentities

/-! ### Polynomial expansion of $p^m - q^m$ and Theorem 2.1 -/

section ExactExpectation

private noncomputable def chebyshevPolySum (z : ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range ((m - 1) / 2 + 1),
    (Nat.choose (m - 1 - i) i : ℝ) * (-z) ^ i

private lemma chebyshevPolySum_one (z : ℝ) : chebyshevPolySum z 1 = 1 := by
  simp [chebyshevPolySum]

private lemma chebyshevPolySum_two (z : ℝ) : chebyshevPolySum z 2 = 1 := by
  simp [chebyshevPolySum]

private lemma chebyshevPolySum_rec (z : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    chebyshevPolySum z (m + 2) =
      chebyshevPolySum z (m + 1) - z * chebyshevPolySum z m := by
  rcases Nat.even_or_odd (m - 1) with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hm_eq : m = 2 * r + 1 := by omega
    subst hm_eq
    have hd1 : (2 * r + 1 - 1) / 2 = r := by omega
    have hd2 : (2 * r + 1 + 1 - 1) / 2 = r := by omega
    have hd3 : (2 * r + 1 + 2 - 1) / 2 = r + 1 := by omega
    simp only [chebyshevPolySum, hd1, hd2, hd3]
    have hsplit :
        ∑ k ∈ Finset.range (r + 1),
          (Nat.choose (2 * r + 1 + 2 - 1 - (k + 1)) (k + 1) : ℝ) * (-z) ^ (k + 1) =
        (∑ k ∈ Finset.range (r + 1),
          (Nat.choose (2 * r - k) (k + 1) : ℝ) * (-z) ^ (k + 1)) +
        (∑ k ∈ Finset.range (r + 1),
          (Nat.choose (2 * r - k) k : ℝ) * (-z) ^ (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have harg : 2 * r + 1 + 2 - 1 - (k + 1) = (2 * r - k) + 1 := by omega
      rw [harg, Nat.choose_succ_succ]
      push_cast
      ring
    rw [Finset.sum_range_succ'
        (fun i ↦ (Nat.choose (2 * r + 1 + 2 - 1 - i) i : ℝ) * (-z) ^ i) (r + 1),
      Finset.sum_range_succ'
        (fun i ↦ (Nat.choose (2 * r + 1 + 1 - 1 - i) i : ℝ) * (-z) ^ i) r,
      hsplit]
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
    rw [Finset.sum_range_succ _ r]
    have hvanish :
        (Nat.choose (2 * r - r) (r + 1) : ℝ) * (-z) ^ (r + 1) = 0 := by
      rw [Nat.choose_eq_zero_of_lt (by omega : 2 * r - r < r + 1)]
      simp
    rw [hvanish, add_zero]
    have hterm1 :
        ∑ k ∈ Finset.range r,
          (Nat.choose (2 * r - k) (k + 1) : ℝ) * (-z) ^ (k + 1) =
        ∑ k ∈ Finset.range r,
          (Nat.choose (2 * r + 1 + 1 - 1 - (k + 1)) (k + 1) : ℝ) * (-z) ^ (k + 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have harg : 2 * r - k = 2 * r + 1 + 1 - 1 - (k + 1) := by omega
      rw [harg]
    have hterm2 :
        ∑ k ∈ Finset.range (r + 1),
          (Nat.choose (2 * r - k) k : ℝ) * (-z) ^ (k + 1) =
        -z * ∑ k ∈ Finset.range (r + 1),
          (Nat.choose (2 * r + 1 - 1 - k) k : ℝ) * (-z) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have harg : 2 * r - k = 2 * r + 1 - 1 - k := by omega
      rw [harg, pow_succ (-z) k]
      ring
    rw [hterm1, hterm2]
    ring
  · have hm_eq : m = 2 * r + 2 := by omega
    subst hm_eq
    have hd1 : (2 * r + 2 - 1) / 2 = r := by omega
    have hd2 : (2 * r + 2 + 1 - 1) / 2 = r + 1 := by omega
    have hd3 : (2 * r + 2 + 2 - 1) / 2 = r + 1 := by omega
    simp only [chebyshevPolySum, hd1, hd2, hd3]
    have hsplit :
        ∑ k ∈ Finset.range (r + 1),
          (Nat.choose (2 * r + 2 + 2 - 1 - (k + 1)) (k + 1) : ℝ) * (-z) ^ (k + 1) =
        (∑ k ∈ Finset.range (r + 1),
          (Nat.choose (2 * r + 1 - k) (k + 1) : ℝ) * (-z) ^ (k + 1)) +
        (∑ k ∈ Finset.range (r + 1),
          (Nat.choose (2 * r + 1 - k) k : ℝ) * (-z) ^ (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have harg : 2 * r + 2 + 2 - 1 - (k + 1) = (2 * r + 1 - k) + 1 := by omega
      rw [harg, Nat.choose_succ_succ]
      push_cast
      ring
    rw [Finset.sum_range_succ' _ (r + 1), Finset.sum_range_succ' _ (r + 1), hsplit]
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
    have hterm1 :
        ∑ k ∈ Finset.range (r + 1),
          (Nat.choose (2 * r + 1 - k) (k + 1) : ℝ) * (-z) ^ (k + 1) =
        ∑ k ∈ Finset.range (r + 1),
          (Nat.choose (2 * r + 2 + 1 - 1 - (k + 1)) (k + 1) : ℝ) * (-z) ^ (k + 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have harg : 2 * r + 1 - k = 2 * r + 2 + 1 - 1 - (k + 1) := by omega
      rw [harg]
    have hterm2 :
        ∑ k ∈ Finset.range (r + 1),
          (Nat.choose (2 * r + 1 - k) k : ℝ) * (-z) ^ (k + 1) =
        -z * ∑ k ∈ Finset.range (r + 1),
          (Nat.choose (2 * r + 2 - 1 - k) k : ℝ) * (-z) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have harg : 2 * r + 1 - k = 2 * r + 2 - 1 - k := by omega
      rw [harg, pow_succ (-z) k]
      ring
    rw [hterm1, hterm2]
    ring

/-- Polynomial identity for $p^m - q^m$ when $p + q = 1$ and $m \ge 1$:
$$p^m - q^m = (p - q) \sum_{i=0}^{(m - 1) / 2} \binom{m - 1 - i}{i} (-p q)^i.$$ -/
theorem pow_sub_pow_eq_sub_mul_sum {p q : ℝ} (hpq : p + q = 1) {m : ℕ} (hm : 1 ≤ m) :
    p ^ m - q ^ m =
      (p - q) * ∑ i ∈ Finset.range ((m - 1) / 2 + 1),
        (Nat.choose (m - 1 - i) i : ℝ) * (-(p * q)) ^ i := by
  change p ^ m - q ^ m = (p - q) * chebyshevPolySum (p * q) m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases eq_or_lt_of_le hm with rfl | hgt
    · rw [chebyshevPolySum_one]
      ring
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hgt2
      · rw [chebyshevPolySum_two]
        calc
          p ^ 2 - q ^ 2 = (p - q) * (p + q) := by ring
          _ = (p - q) * 1 := by rw [hpq]
      · obtain ⟨d, rfl⟩ : ∃ d, m = d + 2 := ⟨m - 2, by omega⟩
        have hd1 : 1 ≤ d := by omega
        rw [chebyshevPolySum_rec (p * q) hd1]
        have halg :
            p ^ (d + 2) - q ^ (d + 2) =
              (p + q) * (p ^ (d + 1) - q ^ (d + 1)) - (p * q) * (p ^ d - q ^ d) := by
          ring
        rw [halg, hpq, one_mul, ih (d + 1) (by omega) (by omega), ih d (by omega) hd1]
        ring

/-- Exact expectation formula: for $n \ge 1$ and $p \in [0, 1]$, with $\mu = 2p - 1$ and
$z = p(1 - p)$,
$$\mathbb{E}[Z_{n,p}] = n (2p - 1) \sum_{j=0}^{n - 1} C_j (p(1 - p))^j.$$ -/
theorem expected_netProfit_eq_catalan_sum {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, (netProfit n ω : ℝ) ∂constRoundMeasure p n =
      (n : ℝ) * (2 * p - 1) *
        ∑ j ∈ Finset.range n, (catalanNum j : ℝ) * (p * (1 - p)) ^ j := by
  rw [expected_netProfit_eq_sum hp0 hp1 hn]
  set q : ℝ := 1 - p
  set z : ℝ := p * q
  have hpq : p + q = 1 := by simp [q]
  have hsub : p - q = 2 * p - 1 := by simp [q]; ring
  have hstep1 :
      (∑ k ∈ Finset.range n,
        ((n : ℝ) - (k : ℝ)) * (Nat.choose (n + k - 1) k : ℝ) *
          (p ^ n * q ^ k - q ^ n * p ^ k)) =
      (p - q) * ∑ k ∈ Finset.range n,
        ∑ j ∈ Finset.range n,
          if k ≤ j then
            ((n : ℝ) - (k : ℝ)) * (Nat.choose (n - 1 + k) k : ℝ) *
              (Nat.choose (n - 1 - j) (j - k) : ℝ) * (-1 : ℝ) ^ (j - k) * z ^ j
          else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hpow :
        p ^ n * q ^ k - q ^ n * p ^ k = z ^ k * (p ^ (n - k) - q ^ (n - k)) := by
      have hnk : k + (n - k) = n := Nat.add_sub_of_le (le_of_lt hk_lt)
      have hp : p ^ n = p ^ k * p ^ (n - k) := by rw [← pow_add, hnk]
      have hq : q ^ n = q ^ k * q ^ (n - k) := by rw [← pow_add, hnk]
      rw [hp, hq]
      change p ^ k * p ^ (n - k) * q ^ k - q ^ k * q ^ (n - k) * p ^ k =
        (p * q) ^ k * (p ^ (n - k) - q ^ (n - k))
      rw [mul_pow]
      ring
    rw [hpow, pow_sub_pow_eq_sub_mul_sum hpq (by omega : 1 ≤ n - k)]
    have hinner :
        (∑ i ∈ Finset.range ((n - k - 1) / 2 + 1),
          (Nat.choose (n - k - 1 - i) i : ℝ) * (-z) ^ i) =
        ∑ j ∈ Finset.range n,
          if k ≤ j then
            (Nat.choose (n - 1 - j) (j - k) : ℝ) * (-1 : ℝ) ^ (j - k) * z ^ (j - k)
          else 0 := by
      have hguard :
          (∑ j ∈ Finset.range n,
            if k ≤ j then
              (Nat.choose (n - 1 - j) (j - k) : ℝ) * (-1 : ℝ) ^ (j - k) * z ^ (j - k)
            else 0) =
          ∑ j ∈ Finset.range n,
            if k ≤ j ∧ j - k ≤ n - 1 - j then
              (Nat.choose (n - 1 - j) (j - k) : ℝ) * (-1 : ℝ) ^ (j - k) * z ^ (j - k)
            else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hkj : k ≤ j
        · by_cases hle : j - k ≤ n - 1 - j
          · simp [hkj, hle]
          · have hzero : Nat.choose (n - 1 - j) (j - k) = 0 :=
              Nat.choose_eq_zero_of_lt (by omega)
            simp [hkj, hle, hzero]
        · simp [hkj]
      rw [hguard, ← Finset.sum_filter]
      refine Finset.sum_bij (fun i _ ↦ k + i) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
        omega
      · intro i₁ _ i₂ _ h
        omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        refine ⟨j - k, ?_, by omega⟩
        simp only [Finset.mem_range]
        omega
      · intro i _
        have harg1 : n - k - 1 - i = n - 1 - (k + i) := by omega
        have harg2 : k + i - k = i := Nat.add_sub_cancel_left k i
        rw [harg1, harg2, neg_eq_neg_one_mul, mul_pow]
        ring
    rw [hinner]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hkj
    · have hchoose : n + k - 1 = n - 1 + k := by omega
      have hpow_z : z ^ k * z ^ (j - k) = z ^ j := by
        rw [← pow_add, Nat.add_sub_of_le hkj]
      rw [hchoose]
      calc
        ((n : ℝ) - (k : ℝ)) * (Nat.choose (n - 1 + k) k : ℝ) *
            (z ^ k * ((p - q) * ((Nat.choose (n - 1 - j) (j - k) : ℝ) *
              (-1 : ℝ) ^ (j - k) * z ^ (j - k))))
          = (p - q) * (((n : ℝ) - (k : ℝ)) * (Nat.choose (n - 1 + k) k : ℝ) *
              (Nat.choose (n - 1 - j) (j - k) : ℝ) * (-1 : ℝ) ^ (j - k) *
              (z ^ k * z ^ (j - k))) := by ring
        _ = (p - q) * (((n : ℝ) - (k : ℝ)) * (Nat.choose (n - 1 + k) k : ℝ) *
              (Nat.choose (n - 1 - j) (j - k) : ℝ) * (-1 : ℝ) ^ (j - k) * z ^ j) := by
            rw [hpow_z]
    · ring
  rw [hstep1, Finset.sum_comm, hsub, mul_comm (2 * p - 1), Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < n := Finset.mem_range.mp hj
  have hfilt :
      (∑ k ∈ Finset.range n,
        if k ≤ j then
          ((n : ℝ) - (k : ℝ)) * (Nat.choose (n - 1 + k) k : ℝ) *
            (Nat.choose (n - 1 - j) (j - k) : ℝ) * (-1 : ℝ) ^ (j - k) * z ^ j
        else 0) =
      (-1 : ℝ) ^ j * z ^ j *
        ∑ k ∈ Finset.range (j + 1),
          (Nat.choose (n - 1 + k) k : ℝ) * (Nat.choose (n - 1 - j) (j - k) : ℝ) *
            (-1 : ℝ) ^ k * ((n : ℝ) - (k : ℝ)) := by
    rw [← Finset.sum_filter]
    have hset : (Finset.range n).filter (fun k ↦ k ≤ j) = Finset.range (j + 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hsign : (-1 : ℝ) ^ (j - k) = (-1 : ℝ) ^ j * (-1 : ℝ) ^ k := by
      have hjk : (j - k) + k = j := Nat.sub_add_cancel hkj
      calc
        (-1 : ℝ) ^ (j - k) = (-1 : ℝ) ^ (j - k) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by
          rw [← pow_add, ← two_mul, pow_mul]
          norm_num
        _ = ((-1 : ℝ) ^ (j - k) * (-1 : ℝ) ^ k) * (-1 : ℝ) ^ k := by ring
        _ = (-1 : ℝ) ^ ((j - k) + k) * (-1 : ℝ) ^ k := by rw [← pow_add]
        _ = (-1 : ℝ) ^ j * (-1 : ℝ) ^ k := by rw [hjk]
    rw [hsign]
    ring
  have hcat_real :
      (∑ k ∈ Finset.range (j + 1),
        (Nat.choose (n - 1 + k) k : ℝ) * (Nat.choose (n - 1 - j) (j - k) : ℝ) *
          (-1 : ℝ) ^ k * ((n : ℝ) - (k : ℝ))) =
        (-1 : ℝ) ^ j * (n : ℝ) * (catalanNum j : ℝ) := by
    exact_mod_cast alternating_sum_choose_mul_sub_eq_catalan hn hj_lt
  rw [hfilt, hcat_real]
  have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    (-1 : ℝ) ^ j * z ^ j * ((-1 : ℝ) ^ j * (n : ℝ) * (catalanNum j : ℝ)) * (2 * p - 1)
      = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) *
          ((n : ℝ) * (2 * p - 1) * ((catalanNum j : ℝ) * z ^ j)) := by ring
    _ = (n : ℝ) * (2 * p - 1) * ((catalanNum j : ℝ) * z ^ j) := by rw [hsq, one_mul]

end ExactExpectation

/-! ### Generating function of Catalan numbers and asymptotic limits -/

section CatalanGeneratingFunction

/-- Closed-form partial sum at $z = 1/4$: for $n \ge 1$,
$$\sum_{j=0}^{n-1} C_j \left(\frac{1}{4}\right)^j = 2 - \frac{\binom{2n}{n}}{2^{2n - 1}}.$$ -/
theorem sum_catalanNum_mul_quarter_pow_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range n, (catalanNum j : ℝ) * (1 / 4 : ℝ) ^ j =
      2 - (Nat.choose (2 * n) n : ℝ) / (2 : ℝ) ^ (2 * n - 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Finset.range_one, Finset.sum_singleton, catalanNum_def, catalan_zero, Nat.cast_one,
      pow_zero, mul_one, Nat.choose_succ_self_right, Nat.reduceSubDiff, pow_one]
    norm_num
  | succ k hk ih =>
    rw [Finset.sum_range_succ, ih]
    have hrec :
        ((k + 1 : ℕ) : ℝ) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
          2 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    have hcat : ((k + 1 : ℕ) : ℝ) * (catalanNum k : ℝ) = (Nat.choose (2 * k) k : ℝ) := by
      exact_mod_cast succ_mul_catalanNum k
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpow1 : (2 : ℝ) ^ (2 * k - 1) ≠ 0 := by positivity
    have hpow2 : (2 : ℝ) ^ (2 * (k + 1) - 1) = 4 * (2 : ℝ) ^ (2 * k - 1) := by
      have hexp : 2 * (k + 1) - 1 = (2 * k - 1) + 2 := by omega
      rw [hexp, pow_add]
      ring
    have hpow3 : (1 / 4 : ℝ) ^ k = 1 / (2 * (2 : ℝ) ^ (2 * k - 1)) := by
      have hexp : 2 * k = (2 * k - 1) + 1 := by omega
      have h4 : (4 : ℝ) ^ k = 2 * (2 : ℝ) ^ (2 * k - 1) := by
        calc
          (4 : ℝ) ^ k = ((2 : ℝ) ^ 2) ^ k := by norm_num
          _ = (2 : ℝ) ^ (2 * k) := by rw [← pow_mul]
          _ = (2 : ℝ) ^ ((2 * k - 1) + 1) := by conv_lhs => rw [hexp]
          _ = 2 * (2 : ℝ) ^ (2 * k - 1) := by rw [pow_succ, mul_comm]
      rw [one_div, inv_pow, h4, one_div]
    rw [hpow2, hpow3]
    apply mul_left_cancel₀ hk1_ne
    calc
      ((k + 1 : ℕ) : ℝ) *
          (2 - (Nat.choose (2 * k) k : ℝ) / (2 : ℝ) ^ (2 * k - 1) +
            (catalanNum k : ℝ) * (1 / (2 * (2 : ℝ) ^ (2 * k - 1))))
        = 2 * ((k + 1 : ℕ) : ℝ) -
            ((k + 1 : ℕ) : ℝ) * (Nat.choose (2 * k) k : ℝ) / (2 : ℝ) ^ (2 * k - 1) +
            (((k + 1 : ℕ) : ℝ) * (catalanNum k : ℝ)) / (2 * (2 : ℝ) ^ (2 * k - 1)) := by
          ring
      _ = 2 * ((k + 1 : ℕ) : ℝ) -
            ((k + 1 : ℕ) : ℝ) * (Nat.choose (2 * k) k : ℝ) / (2 : ℝ) ^ (2 * k - 1) +
            (Nat.choose (2 * k) k : ℝ) / (2 * (2 : ℝ) ^ (2 * k - 1)) := by rw [hcat]
      _ = 2 * ((k + 1 : ℕ) : ℝ) -
            (2 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ)) /
              (4 * (2 : ℝ) ^ (2 * k - 1)) := by
          push_cast
          field_simp
          ring
      _ = 2 * ((k + 1 : ℕ) : ℝ) -
            (((k + 1 : ℕ) : ℝ) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ)) /
              (4 * (2 : ℝ) ^ (2 * k - 1)) := by rw [← hrec]
      _ = ((k + 1 : ℕ) : ℝ) *
            (2 - (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) / (4 * (2 : ℝ) ^ (2 * k - 1))) := by
          ring

private lemma centralBinom_div_four_pow_sq_le (n : ℕ) :
    ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) ^ 2 ≤ 1 / (2 * (n : ℝ) + 1) := by
  induction n with
  | zero =>
    norm_num
  | succ k ih =>
    have hrec :
        ((k + 1 : ℕ) : ℝ) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
          2 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hstep :
        (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) / (4 : ℝ) ^ (k + 1) =
          (2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1)) *
            ((Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k) := by
      rw [pow_succ']
      apply mul_left_cancel₀ hk1_ne
      calc
        ((k + 1 : ℕ) : ℝ) *
            ((Nat.choose (2 * (k + 1)) (k + 1) : ℝ) / (4 * (4 : ℝ) ^ k))
          = (((k + 1 : ℕ) : ℝ) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ)) /
              (4 * (4 : ℝ) ^ k) := by ring
        _ = (2 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ)) /
              (4 * (4 : ℝ) ^ k) := by rw [hrec]
        _ = ((k + 1 : ℕ) : ℝ) *
              ((2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1)) *
                ((Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k)) := by
            push_cast
            field_simp
            ring
    rw [hstep, mul_pow]
    have hfac_nonneg : 0 ≤ ((2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1))) ^ 2 := sq_nonneg _
    calc
      ((2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1))) ^ 2 *
          ((Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k) ^ 2
        ≤ ((2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1))) ^ 2 * (1 / (2 * (k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left ih hfac_nonneg
      _ ≤ 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) := by
          push_cast
          rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith

private lemma tendsto_centralBinom_div_two_pow_atTop :
    Tendsto (fun n : ℕ ↦ (Nat.choose (2 * n) n : ℝ) / (2 : ℝ) ^ (2 * n - 1))
      atTop (𝓝 0) := by
  have hsq :
      Tendsto (fun n : ℕ ↦ ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) ^ 2)
        atTop (𝓝 0) := by
    have hupper : Tendsto (fun n : ℕ ↦ 1 / (2 * (n : ℝ) + 1)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1
          (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
      exact (tendsto_inv_atTop_zero.comp hlin).congr fun n ↦ (one_div _).symm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n ↦ sq_nonneg _) centralBinom_div_four_pow_sq_le
  have hsqrt :
      Tendsto (fun n : ℕ ↦ (Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n)
        atTop (𝓝 0) := by
    have h1 := hsq.sqrt
    rw [Real.sqrt_zero] at h1
    refine h1.congr fun n ↦ ?_
    exact Real.sqrt_sq (by positivity)
  have h2 := hsqrt.const_mul 2
  rw [mul_zero] at h2
  refine Filter.Tendsto.congr' ?_ h2
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hexp : 2 * n = (2 * n - 1) + 1 := by omega
  have h4 : (4 : ℝ) ^ n = 2 * (2 : ℝ) ^ (2 * n - 1) := by
    calc
      (4 : ℝ) ^ n = ((2 : ℝ) ^ 2) ^ n := by norm_num
      _ = (2 : ℝ) ^ (2 * n) := by rw [← pow_mul]
      _ = (2 : ℝ) ^ ((2 * n - 1) + 1) := by conv_lhs => rw [hexp]
      _ = 2 * (2 : ℝ) ^ (2 * n - 1) := by rw [pow_succ, mul_comm]
  rw [h4]
  field_simp

/-- At $z = 1/4$, the Catalan power series sums to $2$:
$$\sum_{j=0}^\infty C_j \left(\frac{1}{4}\right)^j = 2.$$ -/
theorem hasSum_catalanNum_mul_quarter_pow :
    HasSum (fun j ↦ (catalanNum j : ℝ) * (1 / 4 : ℝ) ^ j) 2 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ by positivity)]
  have hlim :
      Tendsto (fun n : ℕ ↦ 2 - (Nat.choose (2 * n) n : ℝ) / (2 : ℝ) ^ (2 * n - 1))
        atTop (𝓝 (2 - 0)) :=
    tendsto_const_nhds.sub tendsto_centralBinom_div_two_pow_atTop
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (sum_catalanNum_mul_quarter_pow_eq hn).symm

/-- Summability of $\sum_{j=0}^\infty C_j z^j$ on $[0, 1/4]$. -/
theorem summable_catalanNum_mul_pow {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 4) :
    Summable (fun j ↦ (catalanNum j : ℝ) * z ^ j) := by
  refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_)
    hasSum_catalanNum_mul_quarter_pow.summable
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0 hz1 j) (Nat.cast_nonneg _)

/-- Generating function of Catalan numbers for $z \in (0, 1/4)$:
$$\sum_{j=0}^\infty C_j z^j = \frac{1 - \sqrt{1 - 4z}}{2z}.$$ -/
theorem hasSum_catalanNum_mul_pow_of_mem_Ioo {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1 / 4) :
    HasSum (fun j ↦ (catalanNum j : ℝ) * z ^ j)
      ((1 - Real.sqrt (1 - 4 * z)) / (2 * z)) := by
  have hsum : Summable (fun j ↦ (catalanNum j : ℝ) * z ^ j) :=
    summable_catalanNum_mul_pow (le_of_lt hz0) (le_of_lt hz1)
  set S : ℝ := ∑' j, (catalanNum j : ℝ) * z ^ j
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun j ↦ by positivity
  have hS_le_two : S ≤ 2 := by
    calc
      S ≤ ∑' j, (catalanNum j : ℝ) * (1 / 4 : ℝ) ^ j :=
        hsum.tsum_le_tsum
          (fun j ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_of_lt hz0) (le_of_lt hz1) j) (Nat.cast_nonneg _))
          hasSum_catalanNum_mul_quarter_pow.summable
      _ = 2 := hasSum_catalanNum_mul_quarter_pow.tsum_eq
  have hnorm : Summable (fun j ↦ ‖(catalanNum j : ℝ) * z ^ j‖) := hsum.norm
  have hcauchy :
      S * S = ∑' n, (catalanNum (n + 1) : ℝ) * z ^ n := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnorm hnorm]
    refine tsum_congr fun n ↦ ?_
    have hanti :
        (∑ ij ∈ Finset.antidiagonal n,
          ((catalanNum ij.1 : ℝ) * z ^ ij.1) * ((catalanNum ij.2 : ℝ) * z ^ ij.2)) =
        (∑ ij ∈ Finset.antidiagonal n,
          (catalanNum ij.1 : ℝ) * (catalanNum ij.2 : ℝ)) * z ^ n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      have hadd : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
      calc
        ((catalanNum ij.1 : ℝ) * z ^ ij.1) * ((catalanNum ij.2 : ℝ) * z ^ ij.2)
          = (catalanNum ij.1 : ℝ) * (catalanNum ij.2 : ℝ) * (z ^ ij.1 * z ^ ij.2) := by ring
        _ = (catalanNum ij.1 : ℝ) * (catalanNum ij.2 : ℝ) * z ^ n := by
            rw [← pow_add, hadd]
    rw [hanti]
    congr 1
    exact_mod_cast (catalan_succ' n).symm
  have hquad : S = 1 + z * (S * S) := by
    rw [hcauchy, ← tsum_mul_left]
    conv_lhs =>
      dsimp only [S]
      rw [hsum.tsum_eq_zero_add]
    simp only [catalanNum_def, catalan_zero, Nat.cast_one, pow_zero, mul_one]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [pow_succ]
    ring
  have hdisc : (1 - 2 * z * S) ^ 2 = 1 - 4 * z := by
    calc
      (1 - 2 * z * S) ^ 2 = 1 - 4 * z * (S - z * (S * S)) := by ring
      _ = 1 - 4 * z * 1 := by rw [show S - z * (S * S) = 1 by linarith]
      _ = 1 - 4 * z := by ring
  have hnonneg : 0 ≤ 1 - 2 * z * S := by nlinarith
  have hsqrt : 1 - 2 * z * S = Real.sqrt (1 - 4 * z) := by
    rw [← hdisc, Real.sqrt_sq hnonneg]
  have h2z_ne : 2 * z ≠ 0 := by positivity
  have hval : S = (1 - Real.sqrt (1 - 4 * z)) / (2 * z) := by
    apply mul_left_cancel₀ h2z_ne
    calc
      2 * z * S = 1 - (1 - 2 * z * S) := by ring
      _ = 1 - Real.sqrt (1 - 4 * z) := by rw [hsqrt]
      _ = 2 * z * ((1 - Real.sqrt (1 - 4 * z)) / (2 * z)) := by field_simp
  rw [← hval]
  exact hsum.hasSum

/-- Generating function of Catalan numbers on $(0, 1/4]$, including the boundary point $z = 1/4$:
$$\sum_{j=0}^\infty C_j z^j = \frac{1 - \sqrt{1 - 4z}}{2z}.$$ -/
theorem hasSum_catalanNum_mul_pow_of_mem_Ioc {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1 / 4) :
    HasSum (fun j ↦ (catalanNum j : ℝ) * z ^ j)
      ((1 - Real.sqrt (1 - 4 * z)) / (2 * z)) := by
  rcases lt_or_eq_of_le hz1 with hlt | rfl
  · exact hasSum_catalanNum_mul_pow_of_mem_Ioo hz0 hlt
  · convert hasSum_catalanNum_mul_quarter_pow using 1
    norm_num

/-- Generating function of Catalan numbers on $[0, 1/4)$. -/
theorem hasSum_catalanNum_mul_pow_of_nonneg_lt {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1 / 4) :
    HasSum (fun j ↦ (catalanNum j : ℝ) * z ^ j)
      (if z = 0 then 1 else (1 - Real.sqrt (1 - 4 * z)) / (2 * z)) := by
  rcases eq_or_lt_of_le hz0 with rfl | hpos
  · rw [ite_eq_left rfl]
    convert hasSum_single (f := fun j ↦ (catalanNum j : ℝ) * (0 : ℝ) ^ j) (0 : ℕ)
      (fun j hj ↦ by rw [zero_pow hj, mul_zero])
    simp [catalanNum_def]
  · rw [ite_eq_right (ne_of_gt hpos)]
    exact hasSum_catalanNum_mul_pow_of_mem_Ioo hpos hz1

/-- Inner limit for normalized expected net profit: for each fixed $n \ge 1$,
$$\lim_{p \downarrow 1/2} \frac{\mathbb{E}[Z_{n,p}]}{n(2p - 1)} =
  \sum_{j=0}^{n-1} C_j \left(\frac{1}{4}\right)^j.$$ -/
theorem tendsto_expected_netProfit_div_nhdsGT_half {n : ℕ} (hn : 1 ≤ n) :
    Tendsto
      (fun p ↦ (∫ ω, (netProfit n ω : ℝ) ∂constRoundMeasure p n) / ((n : ℝ) * (2 * p - 1)))
      (𝓝[>] (1 / 2))
      (𝓝 (∑ j ∈ Finset.range n, (catalanNum j : ℝ) * (1 / 4 : ℝ) ^ j)) := by
  have hcont :
      Tendsto
        (fun p : ℝ ↦ ∑ j ∈ Finset.range n, (catalanNum j : ℝ) * (p * (1 - p)) ^ j)
        (𝓝[>] (1 / 2))
        (𝓝 (∑ j ∈ Finset.range n, (catalanNum j : ℝ) * (1 / 4 : ℝ) ^ j)) := by
    have hc : Continuous
        (fun p : ℝ ↦ ∑ j ∈ Finset.range n, (catalanNum j : ℝ) * (p * (1 - p)) ^ j) := by
      fun_prop
    have hval :
        (∑ j ∈ Finset.range n, (catalanNum j : ℝ) * ((1 / 2 : ℝ) * (1 - 1 / 2)) ^ j) =
          ∑ j ∈ Finset.range n, (catalanNum j : ℝ) * (1 / 4 : ℝ) ^ j := by
      norm_num
    rw [← hval]
    exact hc.continuousWithinAt
  refine Filter.Tendsto.congr' ?_ hcont
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1)] with p hp
  have hp0 : 0 ≤ p := by linarith [hp.1]
  have hp1 : p ≤ 1 := le_of_lt hp.2
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hmu_ne : 2 * p - 1 ≠ 0 := by linarith [hp.1]
  rw [expected_netProfit_eq_catalan_sum hp0 hp1 hn]
  exact (mul_div_cancel_left₀ _ (mul_ne_zero hn_ne hmu_ne)).symm

/-- Outer limit for the Catalan quarter-power sum:
$$\lim_{n \to \infty} \sum_{j=0}^{n-1} C_j \left(\frac{1}{4}\right)^j = 2.$$ -/
theorem tendsto_sum_catalanNum_mul_quarter_pow_atTop :
    Tendsto (fun n ↦ ∑ j ∈ Finset.range n, (catalanNum j : ℝ) * (1 / 4 : ℝ) ^ j)
      atTop (𝓝 2) :=
  hasSum_catalanNum_mul_quarter_pow.tendsto_sum_nat

/-- Combined iterated limit for the normalized expected net profit:
$$\lim_{n \to \infty} \lim_{p \downarrow 1/2} \frac{\mathbb{E}[Z_{n,p}]}{n(2p - 1)} = 2.$$ -/
theorem tendsto_limUnder_expected_netProfit_div_atTop :
    Tendsto
      (fun n : ℕ ↦
        Filter.limUnder (𝓝[>] (1 / 2 : ℝ))
          (fun p ↦ (∫ ω, (netProfit n ω : ℝ) ∂constRoundMeasure p n) / ((n : ℝ) * (2 * p - 1))))
      atTop (𝓝 2) := by
  refine Filter.Tendsto.congr' ?_ tendsto_sum_catalanNum_mul_quarter_pow_atTop
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (tendsto_expected_netProfit_div_nhdsGT_half hn).limUnder_eq.symm

/-- Non-vacuity witness for the constant-model exact expectation formula at $n = 2$ and $p = 3/4$,
where $\mathbb{E}[Z_{2, 3/4}] = 19 / 16 > 0$. -/
theorem exists_nondegenerate_constantExact_witness :
    ∃ (n : ℕ) (p : ℝ),
      2 ≤ n ∧ 1 / 2 < p ∧ p < 1 ∧ 0 < ∫ ω, (netProfit n ω : ℝ) ∂constRoundMeasure p n := by
  refine ⟨2, 3 / 4, le_rfl, by norm_num, by norm_num, ?_⟩
  rw [expected_netProfit_eq_catalan_sum (by norm_num) (by norm_num) (by omega),
    Finset.sum_range_succ, Finset.sum_range_one,
    catalanNum_small_values.1, catalanNum_small_values.2.1]
  norm_num

end CatalanGeneratingFunction

end Papers.arxiv_2506_08782

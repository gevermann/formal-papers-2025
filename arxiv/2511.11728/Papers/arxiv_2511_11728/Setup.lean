module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Goto, Genki Shibukawa,
   "Monotonicity of solutions to second order linear difference equations with constant
   coefficients", arXiv:2511.11728 (v1), https://arxiv.org/abs/2511.11728. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Horadam
public import PaperLib.Algebra.LinearRecurrence.TwoSidedLucas
public import PaperLib.NumberTheory.LucasLehmer.LucasNumber
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Setup and Introductory Identities for Second-Order Difference Equations

Formalizes Section 1 of Goto and Shibukawa (`arXiv:2511.11728v1`,
`GS_monotone.tex`).

## Main declarations

* Symmetric polynomials: `completeHomog2`, `completeHomog2_natCast_eq_sum`,
  `sub_mul_completeHomog2`, `completeHomog2_eq_lucasU`, `powerSum2`, `powerSum2_eq_pow_add_pow`,
  `powerSum2_eq_lucasV`.
* Fibonacci & Lucas bridges and monotone properties: `neg_two_mul_cos_four_pi_div_five`,
  `neg_two_mul_cos_two_pi_div_five`, `fib_succ_eq_completeHomog2`, `lucas_eq_powerSum2`,
  `fib_monotone_prop1`, `fib_monotone_prop2`, `fib_monotone_prop3`, `lucas_not_monotone_prop1`,
  `lucas_not_monotone_prop2`, `lucas_monotone_prop3`.
* First-order and second-order sequences: `firstOrderSeq`, `firstOrderSeq_monotone_prop1_iff`,
  `firstOrderSeq_monotone_prop2`, `firstOrderSeq_monotone_prop3`, `seq`, `seqZ`,
  `seq_isSolution_orderTwo`, `eq_seq_of_isSolution`, `seqZ_natCast`, `seqZ_zero`, `seqZ_one`,
  `seqZ_neg_one`, `seqZ_add_two`, `seqZ_neg_one_eq_of_init`, `init_ne_zero_iff_neg_one_ne_zero`.
* Characteristic roots: `discriminant`, `alphaPlus`, `alphaMinus`, `alphaPlusC`, `alphaMinusC`,
  `domRoot`, `subRoot`, `domRootR`, `subRootR`, `alphaPlusC_ne_zero`, `alphaMinusC_ne_zero`,
  `alphaPlus_ne_zero`, `alphaMinus_ne_zero`, `domRoot_ne_zero`, `subRoot_ne_zero`,
  `abs_alphaPlus_eq_abs_alphaMinus_iff`.
* Introductory counterexamples: `example1_1_seq_eq`, `example1_1_not_monotone_prop1`,
  `example1_1_monotone_prop2`, `example1_1_monotone_prop3`, `example1_2_seq_eq`,
  `example1_2_monotone_prop1`, `example1_2_not_monotone_prop2`, `example1_2_not_monotone_prop3`.

## Source correspondence

* `GS_monotone.tex` (`arXiv:2511.11728v1`, Section 1):
  `\label{eq:monotonic 1}`--`\label{eq:monotonic 3}`, `\label{eq:eq cond char root}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_11728

/-! ### Symmetric polynomials in two variables -/

/-- Complete homogeneous symmetric polynomial `h_n(x, y)` in two variables, `0` on `ℤ_{<0}`. -/
noncomputable def completeHomog2 (x y : ℝ) : ℤ → ℝ
  | Int.ofNat m => (MvPolynomial.hsymm (Fin 2) ℝ m).eval ![x, y]
  | Int.negSucc _ => 0

/-- Definitional unfolding of `completeHomog2`. -/
theorem completeHomog2_def (x y : ℝ) (n : ℤ) :
    completeHomog2 x y n = match n with
      | Int.ofNat m => (MvPolynomial.hsymm (Fin 2) ℝ m).eval ![x, y]
      | Int.negSucc _ => 0 := by
  cases n <;> rfl

/-- Evaluation of `completeHomog2` at `-1`. -/
@[simp] theorem completeHomog2_neg_one (x y : ℝ) : completeHomog2 x y (-1) = 0 := by
  rw [completeHomog2_def]; rfl

/-- Evaluation of `completeHomog2` at `0`. -/
@[simp] theorem completeHomog2_zero (x y : ℝ) : completeHomog2 x y 0 = 1 := by
  rw [completeHomog2_def]
  simp

/-- Evaluation of `completeHomog2` at `1`. -/
@[simp] theorem completeHomog2_one (x y : ℝ) : completeHomog2 x y 1 = x + y := by
  rw [completeHomog2_def]
  simp [Fin.sum_univ_two]

/-- Evaluation of `completeHomog2` at natural indices `m : ℕ`. -/
@[simp] theorem completeHomog2_natCast (x y : ℝ) (m : ℕ) :
    completeHomog2 x y m = (MvPolynomial.hsymm (Fin 2) ℝ m).eval ![x, y] := by
  rw [completeHomog2_def]

private lemma multiset_fin2_count_add (m : Multiset (Fin 2)) :
    m.count 0 + m.count 1 = Multiset.card m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rcases a with ⟨_ | _ | i, hi⟩
    · simp; omega
    · simp; omega
    · omega

private def symFinTwoEquivFin (n : ℕ) : Sym (Fin 2) n ≃ Fin (n + 1) where
  toFun s := ⟨s.1.count 0, Nat.lt_succ_of_le <| by
    have hc := multiset_fin2_count_add s.1
    have hcard : Multiset.card s.1 = n := s.2
    rw [hcard] at hc; omega⟩
  invFun j := ⟨Multiset.replicate j.1 0 + Multiset.replicate (n - j.1) 1, by
    simp only [Multiset.card_add, Multiset.card_replicate]; omega⟩
  left_inv s := by
    ext a
    have hc := multiset_fin2_count_add (s : Multiset (Fin 2))
    have hcard : Multiset.card (s : Multiset (Fin 2)) = n := s.2
    rw [hcard] at hc
    rcases a with ⟨_ | _ | i, hi⟩
    · simp [Multiset.count_replicate]
    · simp [Multiset.count_replicate]; omega
    · omega
  right_inv j := by
    ext
    simp [Multiset.count_replicate]

/-- Explicit sum expansion `completeHomog2 x y n = ∑ j ∈ Finset.range (n + 1), x ^ j * y ^ (n - j)`.
-/
theorem completeHomog2_natCast_eq_sum (x y : ℝ) (n : ℕ) :
    completeHomog2 x y n = ∑ j ∈ Finset.range (n + 1), x ^ j * y ^ (n - j) := by
  rw [completeHomog2_natCast, MvPolynomial.hsymm, map_sum]
  have hterm (s : Sym (Fin 2) n) :
      (MvPolynomial.eval ![x, y]) ((s.1.map MvPolynomial.X).prod) =
        x ^ (symFinTwoEquivFin n s).1 * y ^ (n - (symFinTwoEquivFin n s).1) := by
    have hs : s = (symFinTwoEquivFin n).symm (symFinTwoEquivFin n s) :=
      ((symFinTwoEquivFin n).symm_apply_apply s).symm
    conv_lhs => rw [hs]
    change (MvPolynomial.eval ![x, y])
      ((Multiset.replicate (symFinTwoEquivFin n s).1 (0 : Fin 2) +
        Multiset.replicate (n - (symFinTwoEquivFin n s).1) (1 : Fin 2)).map
          MvPolynomial.X).prod = _
    simp [Multiset.map_add, Multiset.prod_add, Multiset.prod_replicate]
  simp_rw [hterm]
  rw [Fintype.sum_equiv (symFinTwoEquivFin n)
    (fun s ↦ x ^ (symFinTwoEquivFin n s).1 * y ^ (n - (symFinTwoEquivFin n s).1))
    (fun j ↦ x ^ j.1 * y ^ (n - j.1)) (fun _ ↦ rfl)]
  exact Fin.sum_univ_eq_sum_range (fun j ↦ x ^ j * y ^ (n - j)) (n + 1)

private lemma sum_range_succ_complete_left (x y : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 2), x ^ j * y ^ (n + 1 - j)) =
      x * (∑ j ∈ Finset.range (n + 1), x ^ j * y ^ (n - j)) + y ^ (n + 1) := by
  rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.succ_sub_succ_eq_sub, pow_succ']; ring

private lemma sum_range_succ_complete_right (x y : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 2), x ^ j * y ^ (n + 1 - j)) =
      y * (∑ j ∈ Finset.range (n + 1), x ^ j * y ^ (n - j)) + x ^ (n + 1) := by
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Nat.sub_add_comm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), pow_succ']; ring

/-- Division-free quotient identity `(x - y) * completeHomog2 x y n = x ^ (n + 1) - y ^ (n + 1)`.
-/
theorem sub_mul_completeHomog2 (x y : ℝ) (n : ℕ) :
    (x - y) * completeHomog2 x y n = x ^ (n + 1) - y ^ (n + 1) := by
  rw [completeHomog2_natCast_eq_sum]
  linarith [sum_range_succ_complete_left x y n, sum_range_succ_complete_right x y n]

/-- Identification of `completeHomog2 x y n` with `LinearRecurrence.lucasU (x + y) (x * y) (n + 1)`.
-/
theorem completeHomog2_eq_lucasU (x y : ℝ) (n : ℕ) :
    completeHomog2 x y n = LinearRecurrence.lucasU (x + y) (x * y) (n + 1) := by
  rw [completeHomog2_natCast_eq_sum]
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [Finset.sum_range_succ, Finset.sum_range_one]; simp; ring
  | more k ih0 ih1 =>
    have h1 := sum_range_succ_complete_left x y (k + 1)
    have h2 := sum_range_succ_complete_left x y k
    have hy : y * (∑ j ∈ Finset.range (k + 2), x ^ j * y ^ (k + 1 - j)) =
        x * y * (∑ j ∈ Finset.range (k + 1), x ^ j * y ^ (k - j)) + y ^ (k + 2) := by
      rw [h2]; ring
    rw [LinearRecurrence.lucasU_add_two, ← ih0, ← ih1]
    linarith

/-- Degree-`n` power sum symmetric polynomial `p_n(x, y)` in two variables. -/
noncomputable def powerSum2 (x y : ℝ) (n : ℕ) : ℝ :=
  (MvPolynomial.psum (Fin 2) ℝ n).eval ![x, y]

/-- Definitional unfolding of `powerSum2`. -/
theorem powerSum2_def (x y : ℝ) (n : ℕ) :
    powerSum2 x y n = (MvPolynomial.psum (Fin 2) ℝ n).eval ![x, y] := by
  rw [powerSum2]

/-- Evaluation of `powerSum2` at `0`. -/
@[simp] theorem powerSum2_zero (x y : ℝ) : powerSum2 x y 0 = 2 := by simp [powerSum2]

/-- Evaluation of `powerSum2` at `1`. -/
@[simp] theorem powerSum2_one (x y : ℝ) : powerSum2 x y 1 = x + y := by
  simp [powerSum2, Fin.sum_univ_two]

/-- Explicit power-sum formula `powerSum2 x y n = x ^ n + y ^ n`. -/
theorem powerSum2_eq_pow_add_pow (x y : ℝ) (n : ℕ) : powerSum2 x y n = x ^ n + y ^ n := by
  simp [powerSum2, MvPolynomial.psum, Fin.sum_univ_two]

/-- Identification of `powerSum2 x y n` with `LinearRecurrence.lucasV (x + y) (x * y) n`. -/
theorem powerSum2_eq_lucasV (x y : ℝ) (n : ℕ) :
    powerSum2 x y n = LinearRecurrence.lucasV (x + y) (x * y) n := by
  rw [powerSum2_eq_pow_add_pow, LinearRecurrence.lucasV_eq_add_pow]

/-! ### Fibonacci & Lucas identities and monotone properties 1--3 -/

/-- Trigonometric realization `-2 * cos (4 * π / 5) = φ`. -/
theorem neg_two_mul_cos_four_pi_div_five :
    -2 * Real.cos (4 * Real.pi / 5) = Real.goldenRatio := by
  rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_five, Real.goldenRatio]; ring

/-- Trigonometric realization `-2 * cos (2 * π / 5) = ψ`. -/
theorem neg_two_mul_cos_two_pi_div_five :
    -2 * Real.cos (2 * Real.pi / 5) = Real.goldenConj := by
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul,
    Real.cos_pi_div_five, Real.goldenConj]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ring_nf; rw [hsq]; ring

/-- Expression of `(Nat.fib (n + 1) : ℝ)` as a special value of `completeHomog2`. -/
theorem fib_succ_eq_completeHomog2 (n : ℕ) :
    (Nat.fib (n + 1) : ℝ) =
      completeHomog2 (-2 * Real.cos (4 * Real.pi / 5)) (-2 * Real.cos (2 * Real.pi / 5)) n := by
  rw [neg_two_mul_cos_four_pi_div_five, neg_two_mul_cos_two_pi_div_five, completeHomog2_eq_lucasU,
    Real.goldenRatio_add_goldenConj, Real.goldenRatio_mul_goldenConj,
    LinearRecurrence.lucasU_one_neg_one_eq_fib]

/-- Expression of `(Nat.lucas n : ℝ)` as a special value of `powerSum2`. -/
theorem lucas_eq_powerSum2 (n : ℕ) :
    (Nat.lucas n : ℝ) =
      powerSum2 (-2 * Real.cos (4 * Real.pi / 5)) (-2 * Real.cos (2 * Real.pi / 5)) n := by
  rw [neg_two_mul_cos_four_pi_div_five, neg_two_mul_cos_two_pi_div_five,
    powerSum2_eq_pow_add_pow, PaperLib.Real.coe_lucas_eq]

/-- Monotone property 1 for Fibonacci numbers: `F₀ < F_{n + 1} ≤ F_{n + 2}`. -/
theorem fib_monotone_prop1 (n : ℕ) :
    (Nat.fib 0 : ℝ) < Nat.fib (n + 1) ∧ (Nat.fib (n + 1) : ℝ) ≤ Nat.fib (n + 2) := by
  refine ⟨?_, ?_⟩
  · exact_mod_cast (by simp : 0 < Nat.fib (n + 1))
  · exact_mod_cast Nat.fib_le_fib_succ (n := n + 1)

private lemma abs_goldenConj_lt_one : |Real.goldenConj| < 1 := by
  rw [abs_of_neg Real.goldenConj_neg]
  linarith [Real.neg_one_lt_goldenConj]

/-- Monotone property 2 for Fibonacci numbers. -/
theorem fib_monotone_prop2 (n : ℕ) :
    |Real.goldenRatio - (Nat.fib (n + 1) : ℝ) / Nat.fib n| ≥
      |Real.goldenRatio - (Nat.fib (n + 2) : ℝ) / Nat.fib (n + 1)| := by
  cases n with
  | zero =>
    norm_num [Nat.fib_zero, Nat.fib_one, Nat.fib_two]
    rw [abs_of_pos Real.goldenRatio_pos,
      abs_of_nonneg (sub_nonneg.mpr Real.one_lt_goldenRatio.le)]
    linarith
  | succ k =>
    have hden1 : (0 : ℝ) < Nat.fib (k + 1) := by exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos k)
    have hle : (Nat.fib (k + 1) : ℝ) ≤ Nat.fib (k + 2) := by
      exact_mod_cast Nat.fib_le_fib_succ (n := k + 1)
    have hsub (m : ℕ) (hm : (0 : ℝ) < Nat.fib m) :
        |Real.goldenRatio - (Nat.fib (m + 1) : ℝ) / Nat.fib m| =
          |Real.goldenConj| ^ m / Nat.fib m := by
      have hrel := Real.fib_succ_sub_goldenRatio_mul_fib m
      have heq : Real.goldenRatio - (Nat.fib (m + 1) : ℝ) / Nat.fib m =
          -(Real.goldenConj ^ m / Nat.fib m) := by
        calc
          Real.goldenRatio - (Nat.fib (m + 1) : ℝ) / Nat.fib m
            = (Real.goldenRatio * Nat.fib m - Nat.fib (m + 1)) / Nat.fib m := by
                field_simp [hm.ne']
          _ = (-(Real.goldenConj ^ m)) / Nat.fib m := by congr 1; linarith
          _ = -(Real.goldenConj ^ m / Nat.fib m) := neg_div _ _
      rw [heq, abs_neg, abs_div, abs_pow, abs_of_pos hm]
    rw [hsub (k + 1) hden1, hsub (k + 2) (lt_of_lt_of_le hden1 hle), ge_iff_le]
    have hpow : |Real.goldenConj| ^ (k + 2) ≤ |Real.goldenConj| ^ (k + 1) := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) abs_goldenConj_lt_one.le
    exact div_le_div₀ (pow_nonneg (abs_nonneg _) _) hpow hden1 hle

/-- Monotone property 3 for Fibonacci numbers. -/
theorem fib_monotone_prop3 (n : ℕ) :
    |(Nat.fib n : ℝ) * Real.goldenRatio - Nat.fib (n + 1)| ≥
      |(Nat.fib (n + 1) : ℝ) * Real.goldenRatio - Nat.fib (n + 2)| := by
  have hterm (m : ℕ) : |(Nat.fib m : ℝ) * Real.goldenRatio - Nat.fib (m + 1)| =
      |Real.goldenConj| ^ m := by
    have hrel := Real.fib_succ_sub_goldenRatio_mul_fib m
    rw [show (Nat.fib m : ℝ) * Real.goldenRatio - Nat.fib (m + 1) = -(Real.goldenConj ^ m) by
      linarith, abs_neg, abs_pow]
  rw [hterm n, hterm (n + 1), ge_iff_le, pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) abs_goldenConj_lt_one.le

/-- Counterexample showing monotone property 1 fails for Lucas numbers (`L₀ > L₁`). -/
theorem lucas_not_monotone_prop1 : ¬ ((Nat.lucas 0 : ℝ) ≤ Nat.lucas 1) := by
  norm_num [Nat.lucas_zero, Nat.lucas_one]

/-- Counterexample showing monotone property 2 fails for Lucas numbers at `n = 0`. -/
theorem lucas_not_monotone_prop2 :
    ¬ (|Real.goldenRatio - (Nat.lucas 1 : ℝ) / Nat.lucas 0| ≥
      |Real.goldenRatio - (Nat.lucas 2 : ℝ) / Nat.lucas 1|) := by
  norm_num [Nat.lucas_zero, Nat.lucas_one, Nat.lucas_two]
  rw [abs_of_nonneg (by linarith [Real.one_lt_goldenRatio]),
    abs_of_nonpos (by linarith [Real.goldenRatio_lt_two])]
  have hsqrt5 : Real.sqrt 5 < 5 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [Real.goldenRatio]; linarith

/-- Monotone property 3 for Lucas numbers. -/
theorem lucas_monotone_prop3 (n : ℕ) :
    |(Nat.lucas n : ℝ) * Real.goldenRatio - Nat.lucas (n + 1)| ≥
      |(Nat.lucas (n + 1) : ℝ) * Real.goldenRatio - Nat.lucas (n + 2)| := by
  have hterm (m : ℕ) : |(Nat.lucas m : ℝ) * Real.goldenRatio - Nat.lucas (m + 1)| =
      Real.sqrt 5 * |Real.goldenConj| ^ m := by
    rw [PaperLib.Real.coe_lucas_eq m, PaperLib.Real.coe_lucas_eq (m + 1)]
    have heq :
        (Real.goldenRatio ^ m + Real.goldenConj ^ m) * Real.goldenRatio -
          (Real.goldenRatio ^ (m + 1) + Real.goldenConj ^ (m + 1)) =
        Real.goldenConj ^ m * (Real.goldenRatio - Real.goldenConj) := by ring
    rw [heq, Real.goldenRatio_sub_goldenConj, abs_mul, abs_pow,
      abs_of_nonneg (Real.sqrt_nonneg 5), mul_comm]
  rw [hterm n, hterm (n + 1), ge_iff_le, pow_succ]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 5)
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) abs_goldenConj_lt_one.le

/-! ### First-order linear difference equation -/

/-- Geometric solution `c₀ * a ^ n` to `a_{n+1} - a * a_n = 0`. -/
noncomputable def firstOrderSeq (a c₀ : ℝ) (n : ℕ) : ℝ := c₀ * a ^ n

/-- Definitional unfolding of `firstOrderSeq`. -/
theorem firstOrderSeq_def (a c₀ : ℝ) (n : ℕ) : firstOrderSeq a c₀ n = c₀ * a ^ n := by
  rw [firstOrderSeq]

/-- Recurrence relation satisfied by `firstOrderSeq a c₀`. -/
theorem firstOrderSeq_rec (a c₀ : ℝ) (n : ℕ) :
    firstOrderSeq a c₀ (n + 1) - a * firstOrderSeq a c₀ n = 0 := by
  simp only [firstOrderSeq, pow_succ]; ring

/-- Monotone property 2 for the first-order equation when `c₀ ≠ 0` and `a ≠ 0`. -/
theorem firstOrderSeq_monotone_prop2 {a c₀ : ℝ} (hc₀ : c₀ ≠ 0) (ha : a ≠ 0) (n : ℕ) :
    |a - firstOrderSeq a c₀ (n + 1) / firstOrderSeq a c₀ n| = 0 := by
  have hne : firstOrderSeq a c₀ n ≠ 0 := mul_ne_zero hc₀ (pow_ne_zero n ha)
  have hdiv : firstOrderSeq a c₀ (n + 1) / firstOrderSeq a c₀ n = a := by
    field_simp [hne]; rw [firstOrderSeq, firstOrderSeq, pow_succ]; ring
  rw [hdiv, sub_self, abs_zero]

/-- Characterization of monotone property 1 for the first-order equation with `c₀ ≠ 0`, `a ≠ 0`. -/
theorem firstOrderSeq_monotone_prop1_iff {a c₀ : ℝ} (hc₀ : c₀ ≠ 0) (ha : a ≠ 0) :
    (∀ n : ℕ, 0 < firstOrderSeq a c₀ n ∧ firstOrderSeq a c₀ n ≤ firstOrderSeq a c₀ (n + 1)) ↔
      0 < c₀ ∧ 1 ≤ a := by
  constructor
  · intro h
    obtain ⟨h0pos, h0le⟩ := h 0
    have hdiv := firstOrderSeq_monotone_prop2 hc₀ ha 0
    rw [abs_eq_zero, sub_eq_zero] at hdiv
    exact ⟨by simpa [firstOrderSeq] using h0pos, by rw [hdiv]; exact (one_le_div h0pos).mpr h0le⟩
  · rintro ⟨hcpos, h1a⟩ n
    have hpos : 0 < firstOrderSeq a c₀ n :=
      mul_pos hcpos (pow_pos (lt_of_lt_of_le zero_lt_one h1a) n)
    refine ⟨hpos, ?_⟩
    simp only [firstOrderSeq, pow_succ, ← mul_assoc]
    exact le_mul_of_one_le_right hpos.le h1a

/-- Monotone property 3 for the first-order equation. -/
theorem firstOrderSeq_monotone_prop3 (a c₀ : ℝ) (n : ℕ) :
    |firstOrderSeq a c₀ n * a - firstOrderSeq a c₀ (n + 1)| = 0 := by
  have h : firstOrderSeq a c₀ n * a - firstOrderSeq a c₀ (n + 1) = 0 := by
    simp only [firstOrderSeq, pow_succ]; ring
  rw [h, abs_zero]

/-! ### Second-order linear difference equation -/

/-- Solution `(a_n)_{n ∈ ℕ}` to `a_{n+2} - a * a_{n+1} + b * a_n = 0` with `a₀ = c₀`, `a₁ = c₁`. -/
noncomputable def seq (a b c₀ c₁ : ℝ) : ℕ → ℝ := LinearRecurrence.horadam c₀ c₁ a (-b)

/-- Definitional unfolding of `seq`. -/
theorem seq_def (a b c₀ c₁ : ℝ) : seq a b c₀ c₁ = LinearRecurrence.horadam c₀ c₁ a (-b) := by
  rw [seq]

/-- Two-sided extension `(a_n)_{n ∈ ℤ}` of `seq a b c₀ c₁` to integer indices. -/
noncomputable def seqZ (a b c₀ c₁ : ℝ) (n : ℤ) : ℝ :=
  c₀ * LinearRecurrence.lucasUZ a b (n + 1) + (c₁ - a * c₀) * LinearRecurrence.lucasUZ a b n

/-- Definitional unfolding of `seqZ`. -/
theorem seqZ_def (a b c₀ c₁ : ℝ) (n : ℤ) :
    seqZ a b c₀ c₁ n =
      c₀ * LinearRecurrence.lucasUZ a b (n + 1) +
        (c₁ - a * c₀) * LinearRecurrence.lucasUZ a b n := by
  rw [seqZ]

/-- Initial value `seq a b c₀ c₁ 0 = c₀`. -/
@[simp] theorem seq_zero (a b c₀ c₁ : ℝ) : seq a b c₀ c₁ 0 = c₀ := by
  simp [seq]

/-- Initial value `seq a b c₀ c₁ 1 = c₁`. -/
@[simp] theorem seq_one (a b c₀ c₁ : ℝ) : seq a b c₀ c₁ 1 = c₁ := by
  simp [seq]

/-- Recursive step `seq a b c₀ c₁ (n + 2) = a * seq a b c₀ c₁ (n + 1) - b * seq a b c₀ c₁ n`. -/
@[simp] theorem seq_add_two_eq (a b c₀ c₁ : ℝ) (n : ℕ) :
    seq a b c₀ c₁ (n + 2) = a * seq a b c₀ c₁ (n + 1) - b * seq a b c₀ c₁ n := by
  simp only [seq, LinearRecurrence.horadam_add_two]; ring

/-- Difference-equation form `a_{n + 2} - a * a_{n + 1} + b * a_n = 0` for `seq`. -/
theorem seq_add_two (a b c₀ c₁ : ℝ) (n : ℕ) :
    seq a b c₀ c₁ (n + 2) - a * seq a b c₀ c₁ (n + 1) + b * seq a b c₀ c₁ n = 0 := by
  rw [seq_add_two_eq]; ring

/-- `seq a b c₀ c₁` is a solution of `LinearRecurrence.orderTwo a b`. -/
theorem seq_isSolution_orderTwo (a b c₀ c₁ : ℝ) :
    (LinearRecurrence.orderTwo a b).IsSolution (seq a b c₀ c₁) := by
  rw [seq_def]
  simpa only [neg_neg] using LinearRecurrence.isSolution_orderTwo_horadam c₀ c₁ a (-b)

/-- Every solution `u` of `LinearRecurrence.orderTwo a b` agrees with `seq a b (u 0) (u 1)`. -/
theorem eq_seq_of_isSolution {a b : ℝ} {u : ℕ → ℝ}
    (hu : (LinearRecurrence.orderTwo a b).IsSolution u) (n : ℕ) :
    u n = seq a b (u 0) (u 1) n := by
  have hu' : (LinearRecurrence.orderTwo a (-(-b))).IsSolution u := by
    simpa only [neg_neg] using hu
  exact (LinearRecurrence.horadam_eq_of_isSolution hu' n).symm

/-- `seqZ a b c₀ c₁` agrees with `seq a b c₀ c₁` on nonnegative indices `n : ℕ`. -/
theorem seqZ_natCast (a b c₀ c₁ : ℝ) (n : ℕ) : seqZ a b c₀ c₁ n = seq a b c₀ c₁ n := by
  cases n with
  | zero => simp [seqZ]
  | succ m =>
    have hexp := LinearRecurrence.horadam_succ_eq_lucasU c₀ c₁ a (-b) m
    have hidx : ((m + 1 : ℕ) : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [seqZ, hidx, LinearRecurrence.lucasUZ_natCast, LinearRecurrence.lucasUZ_natCast,
      LinearRecurrence.lucasU_add_two, seq]
    rw [neg_neg] at hexp; rw [hexp]; ring

/-- Evaluation `seqZ a b c₀ c₁ 0 = c₀`. -/
@[simp] theorem seqZ_zero (a b c₀ c₁ : ℝ) : seqZ a b c₀ c₁ 0 = c₀ := by
  simpa using seqZ_natCast a b c₀ c₁ 0

/-- Evaluation `seqZ a b c₀ c₁ (-1) = (a * c₀ - c₁) / b` when `b ≠ 0`. -/
theorem seqZ_neg_one {a b c₀ c₁ : ℝ} (hb : b ≠ 0) :
    seqZ a b c₀ c₁ (-1) = (a * c₀ - c₁) / b := by
  rw [seqZ, neg_add_cancel, LinearRecurrence.lucasUZ_zero, mul_zero, zero_add,
    LinearRecurrence.lucasUZ_neg hb 1, LinearRecurrence.lucasUZ_one, zpow_one]
  ring

/-- Two-sided recurrence `a_{n + 2} - a * a_{n + 1} + b * a_n = 0` for `seqZ` when `b ≠ 0`. -/
theorem seqZ_add_two {a b c₀ c₁ : ℝ} (hb : b ≠ 0) (n : ℤ) :
    seqZ a b c₀ c₁ (n + 2) - a * seqZ a b c₀ c₁ (n + 1) + b * seqZ a b c₀ c₁ n = 0 := by
  have h1 := LinearRecurrence.lucasUZ_add_two (p := a) hb (n + 1)
  have h0 := LinearRecurrence.lucasUZ_add_two (p := a) hb n
  have hidx : n + 2 + 1 = n + 1 + 2 := by ring
  simp only [seqZ]
  rw [hidx, h1, h0]; ring

/-- Evaluation `seqZ a b c₀ c₁ 1 = c₁` when `b ≠ 0`. -/
theorem seqZ_one {a b c₀ c₁ : ℝ} (hb : b ≠ 0) : seqZ a b c₀ c₁ 1 = c₁ := by
  have hstep := seqZ_add_two (a := a) (c₀ := c₀) (c₁ := c₁) hb (-1)
  rw [show (-1 : ℤ) + 2 = 1 by ring, show (-1 : ℤ) + 1 = 0 by ring, seqZ_zero,
    seqZ_neg_one hb, mul_div_cancel₀ _ hb] at hstep
  linarith

/-- Compatibility at index `-1`: if `c₁ = a * c₀ - b * cm1` and `b ≠ 0`, then `a_{-1} = cm1`. -/
theorem seqZ_neg_one_eq_of_init {a b cm1 c₀ c₁ : ℝ} (hb : b ≠ 0)
    (hc₁ : c₁ = a * c₀ - b * cm1) : seqZ a b c₀ c₁ (-1) = cm1 := by
  rw [seqZ_neg_one hb, hc₁]; field_simp [hb]; ring

/-- Equivalence of nontrivial initial data `(c₀, c₁) ≠ (0, 0)` and `(cm1, c₀) ≠ (0, 0)` when
`b ≠ 0` and `c₁ = a * c₀ - b * cm1`. -/
theorem init_ne_zero_iff_neg_one_ne_zero {a b cm1 c₀ : ℝ} (hb : b ≠ 0) :
    (c₀ ≠ 0 ∨ a * c₀ - b * cm1 ≠ 0) ↔ (cm1 ≠ 0 ∨ c₀ ≠ 0) := by
  by_cases hc₀ : c₀ = 0
  · simp [hc₀, hb, or_comm]
  · simp [hc₀]

/-! ### Characteristic roots and modulus ordering -/

/-- Discriminant `a ^ 2 - 4 * b` of `x ^ 2 - a * x + b`. -/
noncomputable def discriminant (a b : ℝ) : ℝ := a ^ 2 - 4 * b

/-- Definitional unfolding of `discriminant`. -/
theorem discriminant_def (a b : ℝ) : discriminant a b = a ^ 2 - 4 * b := by
  rw [discriminant]

/-- Real upper characteristic root `(a + √(a ^ 2 - 4 * b)) / 2`. -/
noncomputable def alphaPlus (a b : ℝ) : ℝ := (a + Real.sqrt (a ^ 2 - 4 * b)) / 2

/-- Definitional unfolding of `alphaPlus`. -/
theorem alphaPlus_def (a b : ℝ) : alphaPlus a b = (a + Real.sqrt (a ^ 2 - 4 * b)) / 2 := by
  rw [alphaPlus]

/-- Real lower characteristic root `(a - √(a ^ 2 - 4 * b)) / 2`. -/
noncomputable def alphaMinus (a b : ℝ) : ℝ := (a - Real.sqrt (a ^ 2 - 4 * b)) / 2

/-- Definitional unfolding of `alphaMinus`. -/
theorem alphaMinus_def (a b : ℝ) : alphaMinus a b = (a - Real.sqrt (a ^ 2 - 4 * b)) / 2 := by
  rw [alphaMinus]

/-- Complex characteristic root `(a + √(a ^ 2 - 4 * b)) / 2`. -/
noncomputable def alphaPlusC (a b : ℝ) : ℂ :=
  ((a : ℂ) + Complex.sqrt ((a : ℂ) ^ 2 - 4 * (b : ℂ))) / 2

/-- Definitional unfolding of `alphaPlusC`. -/
theorem alphaPlusC_def (a b : ℝ) :
    alphaPlusC a b = ((a : ℂ) + Complex.sqrt ((a : ℂ) ^ 2 - 4 * (b : ℂ))) / 2 := by
  rw [alphaPlusC]

/-- Complex characteristic root `(a - √(a ^ 2 - 4 * b)) / 2`. -/
noncomputable def alphaMinusC (a b : ℝ) : ℂ :=
  ((a : ℂ) - Complex.sqrt ((a : ℂ) ^ 2 - 4 * (b : ℂ))) / 2

/-- Definitional unfolding of `alphaMinusC`. -/
theorem alphaMinusC_def (a b : ℝ) :
    alphaMinusC a b = ((a : ℂ) - Complex.sqrt ((a : ℂ) ^ 2 - 4 * (b : ℂ))) / 2 := by
  rw [alphaMinusC]

/-- Modulus-dominant complex characteristic root `α` with `‖β‖ ≤ ‖α‖`. -/
noncomputable def domRoot (a b : ℝ) : ℂ :=
  if ‖alphaMinusC a b‖ ≤ ‖alphaPlusC a b‖ then alphaPlusC a b else alphaMinusC a b

/-- Definitional unfolding of `domRoot`. -/
theorem domRoot_def (a b : ℝ) :
    domRoot a b =
      if ‖alphaMinusC a b‖ ≤ ‖alphaPlusC a b‖ then alphaPlusC a b else alphaMinusC a b := by
  rw [domRoot]

/-- Subdominant complex characteristic root `β` with `‖β‖ ≤ ‖α‖`. -/
noncomputable def subRoot (a b : ℝ) : ℂ :=
  if ‖alphaMinusC a b‖ ≤ ‖alphaPlusC a b‖ then alphaMinusC a b else alphaPlusC a b

/-- Definitional unfolding of `subRoot`. -/
theorem subRoot_def (a b : ℝ) :
    subRoot a b =
      if ‖alphaMinusC a b‖ ≤ ‖alphaPlusC a b‖ then alphaMinusC a b else alphaPlusC a b := by
  rw [subRoot]

/-- Modulus-dominant real characteristic root `α` with `|β| ≤ |α|`. -/
noncomputable def domRootR (a b : ℝ) : ℝ :=
  if |alphaMinus a b| ≤ |alphaPlus a b| then alphaPlus a b else alphaMinus a b

/-- Definitional unfolding of `domRootR`. -/
theorem domRootR_def (a b : ℝ) :
    domRootR a b =
      if |alphaMinus a b| ≤ |alphaPlus a b| then alphaPlus a b else alphaMinus a b := by
  rw [domRootR]

/-- Subdominant real characteristic root `β` with `|β| ≤ |α|`. -/
noncomputable def subRootR (a b : ℝ) : ℝ :=
  if |alphaMinus a b| ≤ |alphaPlus a b| then alphaMinus a b else alphaPlus a b

/-- Definitional unfolding of `subRootR`. -/
theorem subRootR_def (a b : ℝ) :
    subRootR a b =
      if |alphaMinus a b| ≤ |alphaPlus a b| then alphaMinus a b else alphaPlus a b := by
  rw [subRootR]

/-- Sum of real characteristic roots `alphaPlus a b + alphaMinus a b = a`. -/
theorem alphaPlus_add_alphaMinus (a b : ℝ) : alphaPlus a b + alphaMinus a b = a := by
  rw [alphaPlus, alphaMinus]; ring

/-- Product of real characteristic roots `alphaPlus a b * alphaMinus a b = b` when
`0 ≤ a ^ 2 - 4 * b`. -/
theorem alphaPlus_mul_alphaMinus {a b : ℝ} (hΔ : 0 ≤ a ^ 2 - 4 * b) :
    alphaPlus a b * alphaMinus a b = b := by
  rw [alphaPlus, alphaMinus]
  have hsq : Real.sqrt (a ^ 2 - 4 * b) ^ 2 = a ^ 2 - 4 * b := Real.sq_sqrt hΔ
  nlinarith

/-- Difference of real characteristic roots `alphaPlus a b - alphaMinus a b = √(a ^ 2 - 4 * b)`. -/
theorem alphaPlus_sub_alphaMinus (a b : ℝ) :
    alphaPlus a b - alphaMinus a b = Real.sqrt (a ^ 2 - 4 * b) := by
  rw [alphaPlus, alphaMinus]; ring

/-- Sum of complex characteristic roots `alphaPlusC a b + alphaMinusC a b = a`. -/
theorem alphaPlusC_add_alphaMinusC (a b : ℝ) : alphaPlusC a b + alphaMinusC a b = a := by
  rw [alphaPlusC, alphaMinusC]; ring

/-- Product of complex characteristic roots `alphaPlusC a b * alphaMinusC a b = b`. -/
theorem alphaPlusC_mul_alphaMinusC (a b : ℝ) : alphaPlusC a b * alphaMinusC a b = b := by
  rw [alphaPlusC, alphaMinusC]
  have hsq : Complex.sqrt ((a : ℂ) ^ 2 - 4 * (b : ℂ)) ^ 2 = (a : ℂ) ^ 2 - 4 * (b : ℂ) := by
    rw [Complex.sqrt]; exact Complex.cpow_ofNat_inv_pow _ 2
  linear_combination (-hsq) / 4

/-- Sum of modulus-ordered complex roots `domRoot a b + subRoot a b = a`. -/
theorem domRoot_add_subRoot (a b : ℝ) : domRoot a b + subRoot a b = a := by
  rw [domRoot, subRoot]
  split_ifs <;> [exact alphaPlusC_add_alphaMinusC a b;
    exact (add_comm _ _).trans (alphaPlusC_add_alphaMinusC a b)]

/-- Product of modulus-ordered complex roots `domRoot a b * subRoot a b = b`. -/
theorem domRoot_mul_subRoot (a b : ℝ) : domRoot a b * subRoot a b = b := by
  rw [domRoot, subRoot]
  split_ifs <;> [exact alphaPlusC_mul_alphaMinusC a b;
    exact (mul_comm _ _).trans (alphaPlusC_mul_alphaMinusC a b)]

/-- Modulus ordering `‖subRoot a b‖ ≤ ‖domRoot a b‖`. -/
theorem norm_subRoot_le_norm_domRoot (a b : ℝ) : ‖subRoot a b‖ ≤ ‖domRoot a b‖ := by
  rw [domRoot, subRoot]
  split_ifs with h
  · exact h
  · exact le_of_not_ge h

section ComplexOrderHelper
open scoped ComplexOrder

private lemma complex_sqrt_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    Complex.sqrt (r : ℂ) = Real.sqrt r := by
  apply Complex.ext
  · simp [Complex.re_sqrt_ofReal]
  · have h0 : (0 : ℂ) ≤ (r : ℂ) := by exact_mod_cast hr
    simp [Complex.sqrt_of_nonneg h0]

end ComplexOrderHelper

/-- Real-to-complex compatibility for `alphaPlusC` when `0 ≤ a ^ 2 - 4 * b`. -/
theorem alphaPlusC_of_nonneg {a b : ℝ} (hΔ : 0 ≤ a ^ 2 - 4 * b) :
    alphaPlusC a b = alphaPlus a b := by
  rw [alphaPlusC, alphaPlus, show ((a : ℂ) ^ 2 - 4 * (b : ℂ)) = ((a ^ 2 - 4 * b : ℝ) : ℂ) by
    push_cast; rfl, complex_sqrt_ofReal_of_nonneg hΔ]
  push_cast; rfl

/-- Real-to-complex compatibility for `alphaMinusC` when `0 ≤ a ^ 2 - 4 * b`. -/
theorem alphaMinusC_of_nonneg {a b : ℝ} (hΔ : 0 ≤ a ^ 2 - 4 * b) :
    alphaMinusC a b = alphaMinus a b := by
  rw [alphaMinusC, alphaMinus, show ((a : ℂ) ^ 2 - 4 * (b : ℂ)) = ((a ^ 2 - 4 * b : ℝ) : ℂ) by
    push_cast; rfl, complex_sqrt_ofReal_of_nonneg hΔ]
  push_cast; rfl

/-- Real-to-complex compatibility for `domRoot` when `0 ≤ a ^ 2 - 4 * b`. -/
theorem domRoot_of_nonneg {a b : ℝ} (hΔ : 0 ≤ a ^ 2 - 4 * b) :
    domRoot a b = domRootR a b := by
  rw [domRoot, domRootR, alphaPlusC_of_nonneg hΔ, alphaMinusC_of_nonneg hΔ,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  split_ifs <;> rfl

/-- Real-to-complex compatibility for `subRoot` when `0 ≤ a ^ 2 - 4 * b`. -/
theorem subRoot_of_nonneg {a b : ℝ} (hΔ : 0 ≤ a ^ 2 - 4 * b) :
    subRoot a b = subRootR a b := by
  rw [subRoot, subRootR, alphaPlusC_of_nonneg hΔ, alphaMinusC_of_nonneg hΔ,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  split_ifs <;> rfl

/-- Sum of modulus-ordered real roots `domRootR a b + subRootR a b = a`. -/
theorem domRootR_add_subRootR (a b : ℝ) : domRootR a b + subRootR a b = a := by
  rw [domRootR, subRootR]
  split_ifs <;> [exact alphaPlus_add_alphaMinus a b;
    exact (add_comm _ _).trans (alphaPlus_add_alphaMinus a b)]

/-- Product of modulus-ordered real roots `domRootR a b * subRootR a b = b` when
`0 ≤ a ^ 2 - 4 * b`. -/
theorem domRootR_mul_subRootR {a b : ℝ} (hΔ : 0 ≤ a ^ 2 - 4 * b) :
    domRootR a b * subRootR a b = b := by
  rw [domRootR, subRootR]
  split_ifs <;> [exact alphaPlus_mul_alphaMinus hΔ;
    exact (mul_comm _ _).trans (alphaPlus_mul_alphaMinus hΔ)]

/-- Absolute-value ordering `|subRootR a b| ≤ |domRootR a b|`. -/
theorem abs_subRootR_le_abs_domRootR (a b : ℝ) : |subRootR a b| ≤ |domRootR a b| := by
  rw [domRootR, subRootR]
  split_ifs with h
  · exact h
  · exact le_of_not_ge h

/-- Nonvanishing of `alphaPlusC a b` when `a * b ≠ 0`. -/
theorem alphaPlusC_ne_zero {a b : ℝ} (hab : a * b ≠ 0) : alphaPlusC a b ≠ 0 := by
  intro h0
  have hmul := alphaPlusC_mul_alphaMinusC a b
  rw [h0, zero_mul] at hmul
  exact Complex.ofReal_ne_zero.mpr (right_ne_zero_of_mul hab) hmul.symm

/-- Nonvanishing of `alphaMinusC a b` when `a * b ≠ 0`. -/
theorem alphaMinusC_ne_zero {a b : ℝ} (hab : a * b ≠ 0) : alphaMinusC a b ≠ 0 := by
  intro h0
  have hmul := alphaPlusC_mul_alphaMinusC a b
  rw [h0, mul_zero] at hmul
  exact Complex.ofReal_ne_zero.mpr (right_ne_zero_of_mul hab) hmul.symm

/-- Nonvanishing of `alphaPlus a b` when `a * b ≠ 0`. -/
theorem alphaPlus_ne_zero {a b : ℝ} (hab : a * b ≠ 0) : alphaPlus a b ≠ 0 := by
  by_cases hΔ : 0 ≤ a ^ 2 - 4 * b
  · intro h0
    have hmul := alphaPlus_mul_alphaMinus hΔ
    rw [h0, zero_mul] at hmul
    exact right_ne_zero_of_mul hab hmul.symm
  · rw [alphaPlus, Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hΔ), add_zero]
    exact div_ne_zero (left_ne_zero_of_mul hab) two_ne_zero

/-- Nonvanishing of `alphaMinus a b` when `a * b ≠ 0`. -/
theorem alphaMinus_ne_zero {a b : ℝ} (hab : a * b ≠ 0) : alphaMinus a b ≠ 0 := by
  by_cases hΔ : 0 ≤ a ^ 2 - 4 * b
  · intro h0
    have hmul := alphaPlus_mul_alphaMinus hΔ
    rw [h0, mul_zero] at hmul
    exact right_ne_zero_of_mul hab hmul.symm
  · rw [alphaMinus, Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hΔ), sub_zero]
    exact div_ne_zero (left_ne_zero_of_mul hab) two_ne_zero

/-- Nonvanishing of `domRoot a b` when `a * b ≠ 0`. -/
theorem domRoot_ne_zero {a b : ℝ} (hab : a * b ≠ 0) : domRoot a b ≠ 0 := by
  rw [domRoot]; split_ifs <;> [exact alphaPlusC_ne_zero hab; exact alphaMinusC_ne_zero hab]

/-- Nonvanishing of `subRoot a b` when `a * b ≠ 0`. -/
theorem subRoot_ne_zero {a b : ℝ} (hab : a * b ≠ 0) : subRoot a b ≠ 0 := by
  rw [subRoot]; split_ifs <;> [exact alphaMinusC_ne_zero hab; exact alphaPlusC_ne_zero hab]

/-- Equal-modulus equivalence `|α₊| = |α₋| ↔ α₊ = α₋` when `a * b ≠ 0` and `0 ≤ a ^ 2 - 4 * b`. -/
theorem abs_alphaPlus_eq_abs_alphaMinus_iff {a b : ℝ} (hab : a * b ≠ 0) (hΔ : 0 ≤ a ^ 2 - 4 * b) :
    |alphaPlus a b| = |alphaMinus a b| ↔ alphaPlus a b = alphaMinus a b := by
  have hdiff : alphaPlus a b ^ 2 - alphaMinus a b ^ 2 = a * Real.sqrt (a ^ 2 - 4 * b) := by
    rw [alphaPlus, alphaMinus]; ring
  have h1 : |alphaPlus a b| = |alphaMinus a b| ↔ a ^ 2 - 4 * b = 0 := by
    rw [← sq_eq_sq_iff_abs_eq_abs, ← sub_eq_zero, hdiff, mul_eq_zero,
      or_iff_right (left_ne_zero_of_mul hab), Real.sqrt_eq_zero hΔ]
  have h2 : alphaPlus a b = alphaMinus a b ↔ a ^ 2 - 4 * b = 0 := by
    rw [← sub_eq_zero, alphaPlus_sub_alphaMinus, Real.sqrt_eq_zero hΔ]
  exact h1.trans h2.symm

/-! ### Introductory examples -/

/-- Closed form `a_n = (n + 1) * (1 / 2) ^ n` for `seq 1 (1 / 4) 1 1`. -/
theorem example1_1_seq_eq (n : ℕ) : seq 1 (1 / 4) 1 1 n = (n + 1 : ℝ) * (1 / 2) ^ n := by
  have hpar := LinearRecurrence.horadam_real_parabolic_eq (1 : ℝ) 1 (s := 1) (t := -(1 / 4 : ℝ))
    (by norm_num) (by norm_num) n
  change LinearRecurrence.horadam (1 : ℝ) 1 1 (-(1 / 4 : ℝ)) n = _
  rw [hpar]; ring

/-- Counterexample showing monotone property 1 fails for `seq 1 (1 / 4) 1 1`. -/
theorem example1_1_not_monotone_prop1 :
    ¬ (∀ n : ℕ, seq 1 (1 / 4) 1 1 n ≤ seq 1 (1 / 4) 1 1 (n + 1)) := by
  intro h
  have h1 := h 1
  rw [example1_1_seq_eq, example1_1_seq_eq] at h1
  norm_num at h1

/-- Monotone property 2 for `seq 1 (1 / 4) 1 1` with limit `1 / 2`. -/
theorem example1_1_monotone_prop2 (n : ℕ) :
    |1 / 2 - seq 1 (1 / 4) 1 1 (n + 1) / seq 1 (1 / 4) 1 1 n| ≥
      |1 / 2 - seq 1 (1 / 4) 1 1 (n + 2) / seq 1 (1 / 4) 1 1 (n + 1)| := by
  have herr (m : ℕ) :
      |1 / 2 - seq 1 (1 / 4) 1 1 (m + 1) / seq 1 (1 / 4) 1 1 m| = 1 / (2 * (m + 1 : ℝ)) := by
    rw [example1_1_seq_eq, example1_1_seq_eq]
    have hm : (m + 1 : ℝ) ≠ 0 := by positivity
    have hpow : (1 / 2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    have hcalc : (1 / 2 : ℝ) - ((m + 1 : ℕ) + 1 : ℝ) * (1 / 2) ^ (m + 1) /
        ((m + 1 : ℝ) * (1 / 2) ^ m) = -(1 / (2 * (m + 1 : ℝ))) := by
      push_cast; rw [pow_succ]; field_simp [hm, hpow]; ring
    rw [hcalc, abs_neg, abs_of_pos (by positivity)]
  rw [herr n, herr (n + 1), ge_iff_le]; push_cast; gcongr; linarith

/-- Monotone property 3 for `seq 1 (1 / 4) 1 1` with root `1 / 2`. -/
theorem example1_1_monotone_prop3 (n : ℕ) :
    |seq 1 (1 / 4) 1 1 n * (1 / 2) - seq 1 (1 / 4) 1 1 (n + 1)| ≥
      |seq 1 (1 / 4) 1 1 (n + 1) * (1 / 2) - seq 1 (1 / 4) 1 1 (n + 2)| := by
  have herr (m : ℕ) :
      |seq 1 (1 / 4) 1 1 m * (1 / 2) - seq 1 (1 / 4) 1 1 (m + 1)| = (1 / 2 : ℝ) ^ (m + 1) := by
    rw [example1_1_seq_eq, example1_1_seq_eq]
    have hcalc : (m + 1 : ℝ) * (1 / 2) ^ m * (1 / 2) - ((m + 1 : ℕ) + 1 : ℝ) * (1 / 2) ^ (m + 1) =
        -((1 / 2 : ℝ) ^ (m + 1)) := by push_cast; rw [pow_succ]; ring
    rw [hcalc, abs_neg, abs_of_pos (by positivity)]
  rw [herr n, herr (n + 1), ge_iff_le, pow_succ]
  linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) by positivity]

/-- Closed form for the hyperbolic recurrence `seq 1 (-3) 1 1`. -/
theorem example1_2_seq_eq (n : ℕ) :
    seq 1 (-3) 1 1 n =
      (((1 + Real.sqrt 13) / 2) ^ (n + 1) - ((1 - Real.sqrt 13) / 2) ^ (n + 1)) /
        Real.sqrt 13 := by
  have hhyp := LinearRecurrence.horadam_real_hyperbolic (1 : ℝ) 1 (s := 1) (t := 3)
    (by norm_num) n
  have hseq : seq 1 (-3) 1 1 n = LinearRecurrence.horadam (1 : ℝ) 1 1 3 n := by
    simp only [seq, neg_neg]
  rw [hseq, hhyp, LinearRecurrence.horadamRootPlus_def, LinearRecurrence.horadamRootMinus_def]
  norm_num
  have hden : (1 + Real.sqrt 13) / 2 - (1 - Real.sqrt 13) / 2 = Real.sqrt 13 := by ring
  rw [hden]; congr 1; ring

private lemma example1_2_seq_pos (n : ℕ) : 0 < seq 1 (-3) 1 1 n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => norm_num
  | more k ih0 ih1 => rw [seq_add_two_eq]; linarith

/-- Monotone property 1 for `seq 1 (-3) 1 1`. -/
theorem example1_2_monotone_prop1 (n : ℕ) :
    0 < seq 1 (-3) 1 1 n ∧ seq 1 (-3) 1 1 n ≤ seq 1 (-3) 1 1 (n + 1) := by
  refine ⟨example1_2_seq_pos n, ?_⟩
  cases n with
  | zero => norm_num
  | succ k => rw [seq_add_two_eq]; linarith [example1_2_seq_pos k]

private lemma example1_2_init_bounds :
    seq 1 (-3) 1 1 2 = 4 ∧ (3 : ℝ) < Real.sqrt 13 ∧ Real.sqrt 13 < 4 := by
  refine ⟨by rw [seq_add_two_eq]; norm_num, ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Counterexample showing monotone property 2 fails for `seq 1 (-3) 1 1` at `n = 0`. -/
theorem example1_2_not_monotone_prop2 :
    ¬ (∀ n : ℕ,
      |(1 + Real.sqrt 13) / 2 - seq 1 (-3) 1 1 (n + 1) / seq 1 (-3) 1 1 n| ≥
        |(1 + Real.sqrt 13) / 2 - seq 1 (-3) 1 1 (n + 2) / seq 1 (-3) 1 1 (n + 1)|) := by
  intro h
  have h0 := h 0
  obtain ⟨ha2, h3, h4⟩ := example1_2_init_bounds
  rw [seq_zero, seq_one, ha2, div_one, div_one, ge_iff_le,
    abs_of_neg (by linarith), abs_of_pos (by linarith)] at h0
  linarith

/-- Counterexample showing monotone property 3 fails for `seq 1 (-3) 1 1` at `n = 0`. -/
theorem example1_2_not_monotone_prop3 :
    ¬ (∀ n : ℕ,
      |seq 1 (-3) 1 1 n * ((1 + Real.sqrt 13) / 2) - seq 1 (-3) 1 1 (n + 1)| ≥
        |seq 1 (-3) 1 1 (n + 1) * ((1 + Real.sqrt 13) / 2) - seq 1 (-3) 1 1 (n + 2)|) := by
  intro h
  have h0 := h 0
  obtain ⟨ha2, h3, h4⟩ := example1_2_init_bounds
  rw [seq_zero, seq_one, ha2, one_mul, ge_iff_le,
    abs_of_neg (by linarith), abs_of_pos (by linarith)] at h0
  linarith

end Papers.arxiv_2511_11728

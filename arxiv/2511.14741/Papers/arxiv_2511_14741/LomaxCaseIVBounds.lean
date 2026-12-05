module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared N. Lakhani, "Pseudo-Poisson
   Distributions with Nonlinear Conditional Rates", arXiv:2511.14741,
   https://arxiv.org/abs/2511.14741. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14741.LomaxBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Lomax Case IV (`β' = -1, γ' = 1`) Global Correlation Bounds and Witness

Formalizes the sharp global negative-correlation bounds `-(315 / 1000) < lomaxRho α' (-1) 1 δ' 1
< 0` and concrete Table 2 witness `lomaxRho (12345 / 10000) (-1) 1 1 1 < -(3146 / 10000)` from
Section 3.4 and Table 2 of `arXiv:2511.14741` (Jared N. Lakhani, "Pseudo-Poisson Distributions with
Nonlinear Conditional Rates") under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_14741

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Nat

/-! ### 1. Taylor and closed-form series helpers for Case IV (`β' = -1, γ' = 1`) -/

private def t6q (x : ℚ) : ℚ :=
  1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720

private def t7q (x : ℚ) : ℚ := t6q x + x ^ 7 / 4410

private lemma t6q_le_exp {x : ℚ} (hx : 0 ≤ x) : (t6q x : ℝ) ≤ Real.exp (x : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (x : ℝ) by exact_mod_cast hx) 7
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h
  push_cast [t6q]; linarith

private lemma exp_le_t7q {x : ℚ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp (x : ℝ) ≤ (t7q x : ℝ) := by
  have h := Real.exp_bound' (show (0 : ℝ) ≤ (x : ℝ) by exact_mod_cast h0)
    (show (x : ℝ) ≤ 1 by exact_mod_cast h1) (by norm_num : 0 < 7)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h
  push_cast [t7q, t6q]; linarith

private lemma t6q_pow4_le_exp {c : ℚ} (hc : 0 ≤ c) :
    ((t6q (c / 4) : ℝ) ^ 4) ≤ Real.exp (c : ℝ) := by
  have h0 : (0 : ℝ) ≤ (t6q (c / 4) : ℝ) := by dsimp [t6q]; push_cast; positivity
  have h := pow_le_pow_left₀ h0 (t6q_le_exp (div_nonneg hc (by norm_num))) 4
  rwa [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * ((c / 4 : ℚ) : ℝ) = (c : ℝ) by
    push_cast; ring] at h

private lemma exp_le_t7q_pow4 {c : ℚ} (h0 : 0 ≤ c) (h4 : c ≤ 4) :
    Real.exp (c : ℝ) ≤ (t7q (c / 4) : ℝ) ^ 4 := by
  have h := pow_le_pow_left₀ (Real.exp_pos _).le
    (exp_le_t7q (div_nonneg h0 (by norm_num)) (div_le_one_of_le₀ h4 (by norm_num))) 4
  rwa [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * ((c / 4 : ℚ) : ℝ) = (c : ℝ) by
    push_cast; ring] at h

private lemma lomaxSeries_one_one_closed {α' : ℝ} (hα : α' ≠ 0) :
    lomaxSeries 1 1 α' = (Real.exp α' - 1) / α' := by
  rw [lomaxSeries_def]
  have hsum := (hasSum_nat_add_iff' 1).mpr (Real.summable_pow_div_factorial α').hasSum
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hsum
  have hcongr : (fun i : ℕ ↦ (1 / ((i : ℝ) + 1)) ^ (1 : ℝ) * (α' ^ i / (i ! : ℝ))) =
      fun i : ℕ ↦ (α' ^ (i + 1) / ((i + 1).factorial : ℝ)) / α' := funext fun i ↦ by
    rw [Real.rpow_one, Nat.factorial_succ, pow_succ]; push_cast
    have hi : (i : ℝ) + 1 ≠ 0 := by positivity
    have hif : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    field_simp [hα, hi, hif]
  rw [hcongr, tsum_div_const, hsum.tsum_eq]
  have hexp : ∑' n : ℕ, α' ^ n / (n ! : ℝ) = Real.exp α' := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)]
  rw [hexp]

private lemma lomaxSeries_one_two_closed {α' : ℝ} (hα : α' ≠ 0) :
    lomaxSeries 1 2 α' = 2 * (Real.exp α' * (α' - 1) + 1) / α' ^ 2 := by
  rw [lomaxSeries_def]
  have hsum1 := (hasSum_nat_add_iff' 1).mpr (Real.summable_pow_div_factorial α').hasSum
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hsum1
  have hsum2 := (hasSum_nat_add_iff' 2).mpr (Real.summable_pow_div_factorial α').hasSum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one] at hsum2
  have hexp : ∑' n : ℕ, α' ^ n / (n ! : ℝ) = Real.exp α' := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)]
  rw [hexp] at hsum1 hsum2
  have hsplit : (fun i : ℕ ↦ (2 / ((i : ℝ) + 2)) ^ (1 : ℝ) * (α' ^ i / (i ! : ℝ))) =
      fun i : ℕ ↦ (2 / α' ^ 2) * (α' * (α' ^ (i + 1) / ((i + 1).factorial : ℝ)) -
        α' ^ (i + 2) / ((i + 2).factorial : ℝ)) := funext fun i ↦ by
    rw [Real.rpow_one, Nat.factorial_succ (i + 1), Nat.factorial_succ i, pow_succ, pow_succ]
    push_cast
    have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
    have hi2 : (i : ℝ) + 2 ≠ 0 := by positivity
    have hif : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    field_simp [hα, hi1, hi2, hif]; ring
  rw [hsplit, tsum_mul_left, ((hsum1.mul_left α').sub hsum2).tsum_eq]; ring

private lemma lomaxCov_caseIV_neg_eq {α' : ℝ} (hα : α' ≠ 0) :
    lomaxCov α' (-1) 1 1 = -(Real.exp α' - α' - 1) / (α' * Real.exp α') := by
  rw [lomaxCov_def, Real.rpow_one, lomaxSeries_one_one_closed hα,
    show (1 : ℝ) + 1 = 2 by norm_num, lomaxSeries_one_two_closed hα]
  have hexp : Real.exp α' ≠ 0 := Real.exp_ne_zero α'
  field_simp [hα, hexp]; ring

private lemma tsum_one_two_inv_closed {α' : ℝ} (hα : α' ≠ 0) :
    ∑' i : ℕ, (1 / (((i : ℝ) + 1) * ((i : ℝ) + 2))) * (α' ^ i / (i ! : ℝ)) =
      (Real.exp α' - 1 - α') / α' ^ 2 := by
  have hsum := (hasSum_nat_add_iff' 2).mpr (Real.summable_pow_div_factorial α').hasSum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one] at hsum
  have hexp : ∑' n : ℕ, α' ^ n / (n ! : ℝ) = Real.exp α' := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)]
  rw [hexp] at hsum
  have hcongr : (fun i : ℕ ↦ (1 / (((i : ℝ) + 1) * ((i : ℝ) + 2))) * (α' ^ i / (i ! : ℝ))) =
      fun i : ℕ ↦ (α' ^ (i + 2) / ((i + 2).factorial : ℝ)) / α' ^ 2 := funext fun i ↦ by
    rw [Nat.factorial_succ (i + 1), Nat.factorial_succ i, pow_succ, pow_succ]; push_cast
    have h1 : (i : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (i : ℝ) + 2 ≠ 0 := by positivity
    have hif : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    field_simp [hα, h1, h2, hif]; ring
  rw [hcongr, tsum_div_const, hsum.tsum_eq]; ring

private lemma lomaxSeries_two_one_ge {α' : ℝ} (hα : 0 < α') :
    (Real.exp α' - 1 - α') / α' ^ 2 + (1 / 2 + α' / 12 + α' ^ 2 / 72 + α' ^ 3 / 480) ≤
      lomaxSeries 2 1 α' := by
  let g : ℕ → ℝ := fun i ↦ (1 / (((i : ℝ) + 1) * ((i : ℝ) + 2))) * (α' ^ i / (i ! : ℝ))
  let h : ℕ → ℝ := fun i ↦ (1 / (((i : ℝ) + 1) ^ 2 * ((i : ℝ) + 2))) * (α' ^ i / (i ! : ℝ))
  have hg_sum : Summable g := (Real.summable_pow_div_factorial α').of_nonneg_of_le
    (fun _ ↦ by positivity) fun i ↦ mul_le_of_le_one_left (by positivity)
      ((div_le_one (by positivity)).mpr (by
        have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i; nlinarith))
  have hh_sum : Summable h := (Real.summable_pow_div_factorial α').of_nonneg_of_le
    (fun _ ↦ by positivity) fun i ↦ mul_le_of_le_one_left (by positivity)
      ((div_le_one (by positivity)).mpr (by
        have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
        have hi1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith
        have hi2 : (1 : ℝ) ≤ (i : ℝ) + 2 := by linarith
        nlinarith))
  have hde : lomaxSeries 2 1 α' = (∑' i, g i) + (∑' i, h i) := by
    rw [lomaxSeries_def, ← hg_sum.tsum_add hh_sum]
    refine tsum_congr fun i ↦ ?_
    dsimp [g, h]
    have h1 : (i : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (i : ℝ) + 2 ≠ 0 := by positivity
    rw [show (1 / ((i : ℝ) + 1)) ^ (2 : ℝ) = 1 / ((i : ℝ) + 1) ^ 2 by norm_num]
    field_simp [h1, h2]; ring
  have htail : 1 / 2 + α' / 12 + α' ^ 2 / 72 + α' ^ 3 / 480 ≤ ∑' i, h i := by
    have h4 := hh_sum.sum_le_tsum (Finset.range 4) (fun _ _ ↦ by positivity)
    have hsum4 : ∑ i ∈ Finset.range 4, h i = 1 / 2 + α' / 12 + α' ^ 2 / 72 + α' ^ 3 / 480 := by
      dsimp [h]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num [Nat.factorial]; ring
    linarith
  rw [hde, show ∑' i, g i = (Real.exp α' - 1 - α') / α' ^ 2 from tsum_one_two_inv_closed hα.ne']
  linarith

/-! ### 2. Certified polynomial interval arithmetic for `[2 / 5, 13 / 4]` -/

private structure Q where
  n : ℤ
  dm1 : ℕ

private def qmk (n : ℤ) (d : ℕ) : Q := ⟨n, d - 1⟩

private def Q.ofInt (k : ℤ) : Q := ⟨k, 0⟩

private noncomputable def Q.toReal (a : Q) : ℝ := (a.n : ℝ) / ((a.dm1 : ℝ) + 1)

private def Q.neg (a : Q) : Q := ⟨-a.n, a.dm1⟩

private def Q.add (a b : Q) : Q :=
  ⟨a.n * ((b.dm1 : ℤ) + 1) + b.n * ((a.dm1 : ℤ) + 1), a.dm1 * b.dm1 + a.dm1 + b.dm1⟩

private def Q.sub (a b : Q) : Q := Q.add a (Q.neg b)

private def Q.mul (a b : Q) : Q := ⟨a.n * b.n, a.dm1 * b.dm1 + a.dm1 + b.dm1⟩

private def Q.pow (a : Q) : ℕ → Q
  | 0 => Q.ofInt 1
  | k + 1 => Q.mul a (Q.pow a k)

private def Q.abs (a : Q) : Q := ⟨|a.n|, a.dm1⟩

private def Q.divFour (a : Q) : Q := ⟨a.n, a.dm1 * 4 + 3⟩

private def Q.le (a b : Q) : Bool :=
  decide (a.n * ((b.dm1 : ℤ) + 1) ≤ b.n * ((a.dm1 : ℤ) + 1))

private def Q.lt (a b : Q) : Bool :=
  decide (a.n * ((b.dm1 : ℤ) + 1) < b.n * ((a.dm1 : ℤ) + 1))

private def Q.qmax (a b : Q) : Q := if Q.le a b then b else a

private lemma Q.den_pos (a : Q) : (0 : ℝ) < (a.dm1 : ℝ) + 1 := by positivity

private lemma Q.toReal_ofInt (k : ℤ) : (Q.ofInt k).toReal = (k : ℝ) := by
  simp [Q.ofInt, Q.toReal]

private lemma Q.toReal_neg (a : Q) : (Q.neg a).toReal = -a.toReal := by
  simp [Q.neg, Q.toReal, neg_div]

private lemma Q.toReal_add (a b : Q) : (Q.add a b).toReal = a.toReal + b.toReal := by
  simp only [Q.add, Q.toReal]
  push_cast
  have ha : (a.dm1 : ℝ) + 1 ≠ 0 := (Q.den_pos a).ne'
  have hb : (b.dm1 : ℝ) + 1 ≠ 0 := (Q.den_pos b).ne'
  have hden : (a.dm1 : ℝ) * (b.dm1 : ℝ) + (a.dm1 : ℝ) + (b.dm1 : ℝ) + 1 =
      ((a.dm1 : ℝ) + 1) * ((b.dm1 : ℝ) + 1) := by ring
  rw [hden]; field_simp [ha, hb]

private lemma Q.toReal_sub (a b : Q) : (Q.sub a b).toReal = a.toReal - b.toReal := by
  rw [Q.sub, Q.toReal_add, Q.toReal_neg, sub_eq_add_neg]

private lemma Q.toReal_mul (a b : Q) : (Q.mul a b).toReal = a.toReal * b.toReal := by
  simp only [Q.mul, Q.toReal]
  push_cast
  have hden : (a.dm1 : ℝ) * (b.dm1 : ℝ) + (a.dm1 : ℝ) + (b.dm1 : ℝ) + 1 =
      ((a.dm1 : ℝ) + 1) * ((b.dm1 : ℝ) + 1) := by ring
  rw [hden, ← div_mul_div_comm]

private lemma Q.toReal_pow (a : Q) (k : ℕ) : (Q.pow a k).toReal = a.toReal ^ k := by
  induction k with
  | zero => simp [Q.pow, Q.toReal_ofInt]
  | succ k ih => simp [Q.pow, Q.toReal_mul, ih, pow_succ']

private lemma Q.toReal_abs (a : Q) : (Q.abs a).toReal = |a.toReal| := by
  simp only [Q.abs, Q.toReal, Int.cast_abs, abs_div, abs_of_pos (Q.den_pos a)]

private lemma Q.toReal_divFour (a : Q) : (Q.divFour a).toReal = a.toReal / 4 := by
  simp only [Q.divFour, Q.toReal]
  push_cast
  rw [show ((a.dm1 : ℝ) * 4 + 3) + 1 = ((a.dm1 : ℝ) + 1) * 4 by ring, div_div]

private lemma Q.le_iff (a b : Q) : Q.le a b = true ↔ a.toReal ≤ b.toReal := by
  simp only [Q.le, Q.toReal, decide_eq_true_eq, div_le_div_iff₀ (Q.den_pos a) (Q.den_pos b)]
  exact_mod_cast Iff.rfl

private lemma Q.lt_iff (a b : Q) : Q.lt a b = true ↔ a.toReal < b.toReal := by
  simp only [Q.lt, Q.toReal, decide_eq_true_eq, div_lt_div_iff₀ (Q.den_pos a) (Q.den_pos b)]
  exact_mod_cast Iff.rfl

private lemma Q.toReal_qmax (a b : Q) : (Q.qmax a b).toReal = max a.toReal b.toReal := by
  dsimp [Q.qmax]
  split_ifs with h
  · rw [max_eq_right ((Q.le_iff a b).mp h)]
  · have hlt : b.toReal < a.toReal := by
      have hn : ¬ (a.toReal ≤ b.toReal) := fun hle ↦ h ((Q.le_iff a b).mpr hle)
      linarith
    rw [max_eq_left hlt.le]

private lemma Q.nonneg_of_le {a : Q} (h : Q.le (Q.ofInt 0) a = true) : 0 ≤ a.toReal := by
  have := (Q.le_iff (Q.ofInt 0) a).mp h
  simpa [Q.toReal_ofInt] using this

private lemma Q.pos_of_lt {a : Q} (h : Q.lt (Q.ofInt 0) a = true) : 0 < a.toReal := by
  have := (Q.lt_iff (Q.ofInt 0) a).mp h
  simpa [Q.toReal_ofInt] using this

private def t6Q (x : Q) : Q :=
  let D : ℤ := (x.dm1 : ℤ) + 1
  let d1 : ℕ := x.dm1 + 1
  let num : ℤ := 720 * D ^ 6 + 720 * x.n * D ^ 5 + 360 * x.n ^ 2 * D ^ 4 +
    120 * x.n ^ 3 * D ^ 3 + 30 * x.n ^ 4 * D ^ 2 + 6 * x.n ^ 5 * D + x.n ^ 6
  ⟨num, 720 * d1 ^ 6 - 1⟩

private def t7Q (x : Q) : Q :=
  let D : ℤ := (x.dm1 : ℤ) + 1
  let d1 : ℕ := x.dm1 + 1
  let num6 : ℤ := 720 * D ^ 6 + 720 * x.n * D ^ 5 + 360 * x.n ^ 2 * D ^ 4 +
    120 * x.n ^ 3 * D ^ 3 + 30 * x.n ^ 4 * D ^ 2 + 6 * x.n ^ 5 * D + x.n ^ 6
  ⟨num6 * 49 * D + 8 * x.n ^ 7, 35280 * d1 ^ 7 - 1⟩

private lemma t6Q_toReal (x : Q) :
    (t6Q x).toReal = 1 + x.toReal + x.toReal ^ 2 / 2 + x.toReal ^ 3 / 6 +
      x.toReal ^ 4 / 24 + x.toReal ^ 5 / 120 + x.toReal ^ 6 / 720 := by
  have hd1 : 1 ≤ 720 * (x.dm1 + 1) ^ 6 :=
    Nat.mul_pos (by decide) (pow_pos (Nat.succ_pos _) _)
  have hd_cast : (((720 * (x.dm1 + 1) ^ 6 - 1 : ℕ) : ℝ) + 1) =
      720 * ((x.dm1 : ℝ) + 1) ^ 6 := by
    rw [Nat.cast_sub hd1, Nat.cast_one, sub_add_cancel]; push_cast; ring
  simp only [t6Q, Q.toReal]
  rw [hd_cast]
  have hD : (x.dm1 : ℝ) + 1 ≠ 0 := (Q.den_pos x).ne'
  push_cast
  field_simp [hD]; ring

private lemma t7Q_toReal (x : Q) :
    (t7Q x).toReal = (t6Q x).toReal + x.toReal ^ 7 / 4410 := by
  have hd1 : 1 ≤ 35280 * (x.dm1 + 1) ^ 7 :=
    Nat.mul_pos (by decide) (pow_pos (Nat.succ_pos _) _)
  have hd_cast : (((35280 * (x.dm1 + 1) ^ 7 - 1 : ℕ) : ℝ) + 1) =
      35280 * ((x.dm1 : ℝ) + 1) ^ 7 := by
    rw [Nat.cast_sub hd1, Nat.cast_one, sub_add_cancel]; push_cast; ring
  rw [t6Q_toReal]
  simp only [t7Q, Q.toReal]
  rw [hd_cast]
  have hD : (x.dm1 : ℝ) + 1 ≠ 0 := (Q.den_pos x).ne'
  push_cast
  field_simp [hD]; ring

private lemma t6Q_le_exp {x : Q} (hx : 0 ≤ x.toReal) : (t6Q x).toReal ≤ Real.exp x.toReal := by
  have h := Real.sum_le_exp_of_nonneg hx 7
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h
  rw [t6Q_toReal]; linarith

private lemma exp_le_t7Q {x : Q} (h0 : 0 ≤ x.toReal) (h1 : x.toReal ≤ 1) :
    Real.exp x.toReal ≤ (t7Q x).toReal := by
  have h := Real.exp_bound' h0 h1 (by norm_num : 0 < 7)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h
  rw [t7Q_toReal, t6Q_toReal]; linarith

private lemma t6Q_pow4_le_exp {c : Q} (hc : 0 ≤ c.toReal) :
    ((t6Q (Q.divFour c)).toReal ^ 4) ≤ Real.exp c.toReal := by
  have h0 : 0 ≤ (t6Q (Q.divFour c)).toReal := by
    rw [t6Q_toReal, Q.toReal_divFour]; positivity
  have hc4 : 0 ≤ (Q.divFour c).toReal := by rw [Q.toReal_divFour]; positivity
  have h := pow_le_pow_left₀ h0 (t6Q_le_exp hc4) 4
  rwa [← Real.exp_nat_mul, Q.toReal_divFour,
    show ((4 : ℕ) : ℝ) * (c.toReal / 4) = c.toReal by push_cast; ring] at h

private lemma exp_le_t7Q_pow4 {c : Q} (h0 : 0 ≤ c.toReal) (h4 : c.toReal ≤ 4) :
    Real.exp c.toReal ≤ (t7Q (Q.divFour c)).toReal ^ 4 := by
  have h := pow_le_pow_left₀ (Real.exp_pos _).le
    (@exp_le_t7Q (Q.divFour c) (by rw [Q.toReal_divFour]; linarith)
      (by rw [Q.toReal_divFour]; linarith)) 4
  rwa [← Real.exp_nat_mul, Q.toReal_divFour,
    show ((4 : ℕ) : ℝ) * (c.toReal / 4) = c.toReal by push_cast; ring] at h

private def polyAddQ : List Q → List Q → List Q
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => Q.add a b :: polyAddQ ps qs

private def polyScaleQ (s : Q) (p : List Q) : List Q := p.map (Q.mul s)

private def polyMulQ : List Q → List Q → List Q
  | [], _ => []
  | a :: ps, q => polyAddQ (polyScaleQ a q) (Q.ofInt 0 :: polyMulQ ps q)

private noncomputable def polyEval (p : List Q) (x : ℝ) : ℝ :=
  List.foldr (fun (c : Q) (acc : ℝ) ↦ c.toReal + x * acc) 0 p

private def polyTailAbsSum (p : List Q) (h : Q) : Q :=
  match p with
  | [] => Q.ofInt 0
  | _ :: ts => Q.mul (List.foldr (fun (c : Q) (acc : Q) ↦ Q.add (Q.abs c) (Q.mul h acc))
      (Q.ofInt 0) ts) h

private lemma polyEval_polyAddQ (p q : List Q) (x : ℝ) :
    polyEval (polyAddQ p q) x = polyEval p x + polyEval q x := by
  induction p generalizing q with
  | nil => simp [polyAddQ, polyEval]
  | cons a ps ih => cases q with
    | nil => simp [polyAddQ, polyEval]
    | cons b qs =>
      simp only [polyAddQ, polyEval, List.foldr_cons, Q.toReal_add] at ih ⊢
      rw [ih]; ring

private lemma polyEval_polyScaleQ (s : Q) (p : List Q) (x : ℝ) :
    polyEval (polyScaleQ s p) x = s.toReal * polyEval p x := by
  induction p with
  | nil => simp [polyScaleQ, polyEval]
  | cons a ps ih =>
    simp only [polyScaleQ, polyEval, List.map_cons, List.foldr_cons, Q.toReal_mul] at ih ⊢
    rw [ih]; ring

private lemma polyEval_polyMulQ (p q : List Q) (x : ℝ) :
    polyEval (polyMulQ p q) x = polyEval p x * polyEval q x := by
  induction p with
  | nil => simp [polyMulQ, polyEval]
  | cons a ps ih =>
    simp only [polyMulQ, polyEval_polyAddQ, polyEval_polyScaleQ]
    have h0 : polyEval (Q.ofInt 0 :: polyMulQ ps q) x = x * polyEval (polyMulQ ps q) x := by
      simp [polyEval, Q.toReal_ofInt]
    rw [h0, ih]; simp [polyEval]; ring

private lemma abs_foldr_le (ps : List Q) {h : Q} (hh : 0 ≤ h.toReal) {d : ℝ}
    (hd : |d| ≤ h.toReal) :
    |List.foldr (fun (c : Q) (acc : ℝ) ↦ c.toReal + d * acc) 0 ps| ≤
      (List.foldr (fun (c : Q) (acc : Q) ↦ Q.add (Q.abs c) (Q.mul h acc))
        (Q.ofInt 0) ps).toReal := by
  induction ps with
  | nil => simp [Q.toReal_ofInt]
  | cons a ts ih =>
    simp only [List.foldr_cons, Q.toReal_add, Q.toReal_mul, Q.toReal_abs] at ih ⊢
    calc |a.toReal + d * List.foldr (fun (c : Q) (acc : ℝ) ↦ c.toReal + d * acc) 0 ts|
        ≤ |a.toReal| + |d * List.foldr (fun (c : Q) (acc : ℝ) ↦ c.toReal + d * acc) 0 ts| :=
            abs_add_le _ _
      _ = |a.toReal| + |d| * |List.foldr (fun (c : Q) (acc : ℝ) ↦ c.toReal + d * acc) 0 ts| := by
            rw [abs_mul]
      _ ≤ |a.toReal| + h.toReal *
            (List.foldr (fun (c : Q) (acc : Q) ↦ Q.add (Q.abs c) (Q.mul h acc))
              (Q.ofInt 0) ts).toReal :=
          add_le_add_right (mul_le_mul hd ih (abs_nonneg _) hh) _

private lemma polyEval_lower {p : List Q} {h : Q} (hh : 0 ≤ h.toReal)
    {d : ℝ} (hd : |d| ≤ h.toReal) :
    (Q.sub (p.headD (Q.ofInt 0)) (polyTailAbsSum p h)).toReal ≤ polyEval p d := by
  cases p with
  | nil => simp [polyEval, polyTailAbsSum, Q.toReal_sub, Q.toReal_ofInt]
  | cons a ts =>
    simp only [List.headD_cons, polyTailAbsSum, Q.toReal_sub, Q.toReal_mul, polyEval,
      List.foldr_cons]
    have htail := abs_foldr_le ts hh hd
    have hnn : 0 ≤ (List.foldr (fun (c : Q) (acc : Q) ↦ Q.add (Q.abs c) (Q.mul h acc))
        (Q.ofInt 0) ts).toReal := (abs_nonneg _).trans htail
    have hmul : |d * List.foldr (fun (c : Q) (acc : ℝ) ↦ c.toReal + d * acc) 0 ts| ≤
        (List.foldr (fun (c : Q) (acc : Q) ↦ Q.add (Q.abs c) (Q.mul h acc))
          (Q.ofInt 0) ts).toReal * h.toReal := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul htail hd (abs_nonneg _) hnn
    linarith [(abs_le.mp hmul).1]

private def polyPowQ (p : List Q) : ℕ → List Q
  | 0 => [Q.ofInt 1]
  | k + 1 => polyMulQ p (polyPowQ p k)

private lemma polyEval_polyPowQ (p : List Q) (k : ℕ) (x : ℝ) :
    polyEval (polyPowQ p k) x = polyEval p x ^ k := by
  induction k with
  | zero => simp [polyPowQ, polyEval, Q.toReal_ofInt]
  | succ k ih => simp [polyPowQ, polyEval_polyMulQ, ih, pow_succ']

private def case4C2Poly (c : Q) : List Q :=
  let k4 := qmk 40000 3969
  let a := [c, Q.ofInt 1]
  polyAddQ (polyPowQ a 2) [Q.neg k4]

private def case4C1Poly (c : Q) : List Q :=
  let k4 := qmk 40000 3969
  let a := [c, Q.ofInt 1]
  let a2 := polyPowQ a 2
  let a3 := polyPowQ a 3
  let a4 := polyPowQ a 4
  let a5 := polyPowQ a 5
  let a6 := polyPowQ a 6
  polyAddQ (polyAddQ (polyAddQ (polyAddQ (polyAddQ (polyScaleQ (Q.ofInt (-2)) a2) a)
    (polyScaleQ (qmk 1 2) a3)) (polyScaleQ (qmk 1 12) a4))
    (polyScaleQ (qmk 1 72) a5))
    (polyAddQ (polyScaleQ (qmk 1 480) a6)
      (polyScaleQ (Q.mul (Q.ofInt 2) k4) (polyAddQ a [Q.ofInt 1])))

private def case4C0Poly (c : Q) : List Q :=
  let k4 := qmk 40000 3969
  let a := [c, Q.ofInt 1]
  polyAddQ (polyScaleQ (Q.ofInt (-1)) a)
    (polyScaleQ (Q.neg k4) (polyPowQ (polyAddQ a [Q.ofInt 1]) 2))

private def p31Q : List Q := [Q.ofInt 1, Q.ofInt 1, qmk 1 2, qmk 1 6]

private def p32Q : List Q := [Q.ofInt 1, Q.ofInt 2, Q.ofInt 2, qmk 4 3]

private def case4MidPoly (c lo : Q) : List Q :=
  polyAddQ (polyScaleQ (Q.pow lo 2) (polyMulQ p32Q (case4C2Poly c)))
    (polyAddQ (polyScaleQ lo (polyMulQ p31Q (case4C1Poly c))) (case4C0Poly c))

private def case4MinLhs (c h lo : Q) : Q :=
  Q.sub ((case4MidPoly c lo).headD (Q.ofInt 0)) (polyTailAbsSum (case4MidPoly c lo) h)

private lemma case4MinLhs_le (c h lo : Q) {d : ℝ} (hh : 0 ≤ h.toReal) (hd : |d| ≤ h.toReal) :
    (case4MinLhs c h lo).toReal ≤ polyEval (case4MidPoly c lo) d :=
  polyEval_lower hh hd

private def case4Rem (c h lo hi : Q) : Q :=
  let k4 := qmk 40000 3969
  let chi := Q.add c h
  let clo := Q.sub c h
  let c2abs := Q.qmax (Q.abs (Q.sub (Q.pow chi 2) k4)) (Q.abs (Q.sub (Q.pow clo 2) k4))
  let chi2 := Q.pow chi 2
  let chi3 := Q.pow chi 3
  let chi4 := Q.pow chi 4
  let chi5 := Q.pow chi 5
  let chi6 := Q.pow chi 6
  let c1abs :=
    Q.add (Q.add (Q.add (Q.add (Q.mul (Q.ofInt 2) chi2) chi) (Q.mul (qmk 1 2) chi3))
      (Q.mul (qmk 1 12) chi4))
      (Q.add (Q.add (Q.mul (qmk 1 72) chi5) (Q.mul (qmk 1 480) chi6))
        (Q.mul (Q.mul (Q.ofInt 2) k4) (Q.add chi (Q.ofInt 1))))
  let h2 := Q.pow h 2
  let h3 := Q.pow h 3
  let h4 := Q.pow h 4
  let p32m := Q.add (Q.add (Q.ofInt 1) (Q.mul (Q.ofInt 2) h))
    (Q.add (Q.mul (Q.ofInt 2) h2) (Q.mul (qmk 4 3) h3))
  let p31m := Q.add (Q.add (Q.ofInt 1) h) (Q.add (Q.mul (qmk 1 2) h2) (Q.mul (qmk 1 6) h3))
  let hi2 := Q.pow hi 2
  let lo2 := Q.pow lo 2
  Q.add
    (Q.mul c2abs (Q.add (Q.mul hi2 (Q.mul (qmk 5 6) h4)) (Q.mul (Q.sub hi2 lo2) p32m)))
    (Q.mul c1abs (Q.add (Q.mul hi (Q.mul (qmk 5 96) h4)) (Q.mul (Q.sub hi lo) p31m)))

private lemma case4C2Poly_eval (c : Q) (d : ℝ) :
    polyEval (case4C2Poly c) d = (c.toReal + d) ^ 2 - (1000 / 315 : ℝ) ^ 2 := by
  have hk4 : (qmk 40000 3969).toReal = (1000 / 315 : ℝ) ^ 2 := by simp [qmk, Q.toReal]; norm_num
  simp only [case4C2Poly, polyEval_polyAddQ, polyEval_polyPowQ]
  simp only [polyEval, List.foldr_cons, List.foldr_nil, mul_zero, add_zero, Q.toReal_ofInt,
    Q.toReal_neg, hk4]
  push_cast; ring

private lemma case4C1Poly_eval (c : Q) (d : ℝ) :
    polyEval (case4C1Poly c) d =
      -2 * (c.toReal + d) ^ 2 + (c.toReal + d) + (c.toReal + d) ^ 3 / 2 +
        (c.toReal + d) ^ 4 / 12 + (c.toReal + d) ^ 5 / 72 + (c.toReal + d) ^ 6 / 480 +
        2 * (1000 / 315 : ℝ) ^ 2 * ((c.toReal + d) + 1) := by
  have hk4 : (qmk 40000 3969).toReal = (1000 / 315 : ℝ) ^ 2 := by simp [qmk, Q.toReal]; norm_num
  have h12 : (qmk 1 2).toReal = 1 / 2 := by simp [qmk, Q.toReal]; norm_num
  have h112 : (qmk 1 12).toReal = 1 / 12 := by simp [qmk, Q.toReal]; norm_num
  have h172 : (qmk 1 72).toReal = 1 / 72 := by simp [qmk, Q.toReal]; norm_num
  have h1480 : (qmk 1 480).toReal = 1 / 480 := by simp [qmk, Q.toReal]; norm_num
  simp only [case4C1Poly, polyEval_polyAddQ, polyEval_polyScaleQ, polyEval_polyPowQ,
    Q.toReal_mul, Q.toReal_ofInt, h12, h112, h172, h1480, hk4]
  simp only [polyEval, List.foldr_cons, List.foldr_nil, mul_zero, add_zero, Q.toReal_ofInt]
  push_cast; ring

private lemma case4C0Poly_eval (c : Q) (d : ℝ) :
    polyEval (case4C0Poly c) d =
      -(c.toReal + d) - (1000 / 315 : ℝ) ^ 2 * ((c.toReal + d) + 1) ^ 2 := by
  have hk4 : (qmk 40000 3969).toReal = (1000 / 315 : ℝ) ^ 2 := by simp [qmk, Q.toReal]; norm_num
  simp only [case4C0Poly, polyEval_polyAddQ, polyEval_polyScaleQ, polyEval_polyPowQ,
    Q.toReal_neg, Q.toReal_ofInt, hk4]
  simp only [polyEval, List.foldr_cons, List.foldr_nil, mul_zero, add_zero, Q.toReal_ofInt]
  push_cast; ring

private lemma case4MidPoly_eval (c lo : Q) (d : ℝ) :
    polyEval (case4MidPoly c lo) d =
      lo.toReal ^ 2 * ((1 + 2 * d + 2 * d ^ 2 + 4 / 3 * d ^ 3) *
        ((c.toReal + d) ^ 2 - (1000 / 315 : ℝ) ^ 2)) +
      lo.toReal * ((1 + d + d ^ 2 / 2 + d ^ 3 / 6) *
        (-2 * (c.toReal + d) ^ 2 + (c.toReal + d) + (c.toReal + d) ^ 3 / 2 +
          (c.toReal + d) ^ 4 / 12 + (c.toReal + d) ^ 5 / 72 + (c.toReal + d) ^ 6 / 480 +
          2 * (1000 / 315 : ℝ) ^ 2 * ((c.toReal + d) + 1))) +
      (-(c.toReal + d) - (1000 / 315 : ℝ) ^ 2 * ((c.toReal + d) + 1) ^ 2) := by
  have h12 : (qmk 1 2).toReal = 1 / 2 := by simp [qmk, Q.toReal]; norm_num
  have h16 : (qmk 1 6).toReal = 1 / 6 := by simp [qmk, Q.toReal]; norm_num
  have h43 : (qmk 4 3).toReal = 4 / 3 := by simp [qmk, Q.toReal]; norm_num
  simp only [case4MidPoly, polyEval_polyAddQ, polyEval_polyScaleQ, polyEval_polyMulQ,
    Q.toReal_pow, case4C2Poly_eval, case4C1Poly_eval, case4C0Poly_eval]
  simp only [p31Q, p32Q, polyEval, List.foldr_cons, List.foldr_nil, mul_zero, add_zero,
    Q.toReal_ofInt, h12, h16, h43]
  push_cast; ring

private lemma case4Rem_toReal (c h lo hi : Q) :
    (case4Rem c h lo hi).toReal =
      max |(c.toReal + h.toReal) ^ 2 - (1000 / 315 : ℝ) ^ 2|
          |(c.toReal - h.toReal) ^ 2 - (1000 / 315 : ℝ) ^ 2| *
        (hi.toReal ^ 2 * (5 / 6 * h.toReal ^ 4) +
          (hi.toReal ^ 2 - lo.toReal ^ 2) *
            (1 + 2 * h.toReal + 2 * h.toReal ^ 2 + 4 / 3 * h.toReal ^ 3)) +
      (2 * (c.toReal + h.toReal) ^ 2 + (c.toReal + h.toReal) +
          (c.toReal + h.toReal) ^ 3 / 2 + (c.toReal + h.toReal) ^ 4 / 12 +
          (c.toReal + h.toReal) ^ 5 / 72 + (c.toReal + h.toReal) ^ 6 / 480 +
          2 * (1000 / 315 : ℝ) ^ 2 * ((c.toReal + h.toReal) + 1)) *
        (hi.toReal * (5 / 96 * h.toReal ^ 4) +
          (hi.toReal - lo.toReal) *
            (1 + h.toReal + h.toReal ^ 2 / 2 + h.toReal ^ 3 / 6)) := by
  have hk4 : (qmk 40000 3969).toReal = (1000 / 315 : ℝ) ^ 2 := by simp [qmk, Q.toReal]; norm_num
  have h12 : (qmk 1 2).toReal = 1 / 2 := by simp [qmk, Q.toReal]; norm_num
  have h16 : (qmk 1 6).toReal = 1 / 6 := by simp [qmk, Q.toReal]; norm_num
  have h43 : (qmk 4 3).toReal = 4 / 3 := by simp [qmk, Q.toReal]; norm_num
  have h112 : (qmk 1 12).toReal = 1 / 12 := by simp [qmk, Q.toReal]; norm_num
  have h172 : (qmk 1 72).toReal = 1 / 72 := by simp [qmk, Q.toReal]; norm_num
  have h1480 : (qmk 1 480).toReal = 1 / 480 := by simp [qmk, Q.toReal]; norm_num
  have h596 : (qmk 5 96).toReal = 5 / 96 := by simp [qmk, Q.toReal]; norm_num
  have h56 : (qmk 5 6).toReal = 5 / 6 := by simp [qmk, Q.toReal]; norm_num
  simp only [case4Rem, Q.toReal_add, Q.toReal_mul, Q.toReal_sub, Q.toReal_pow, Q.toReal_qmax,
    Q.toReal_abs, Q.toReal_ofInt, hk4, h12, h16, h43, h112, h172, h1480, h596, h56]
  push_cast; ring

private def checkCase4Iv (iv : Q × Q × Q × Q) : Bool :=
  let (c, h, lo, hi) := iv
  let chi := Q.add c h
  let clo := Q.sub c h
  Q.le (Q.ofInt 0) h && Q.lt (Q.ofInt 0) clo && Q.le chi (Q.ofInt 4) &&
    Q.le (Q.mul (Q.ofInt 2) h) (Q.ofInt 1) && Q.lt (Q.ofInt 0) lo && Q.le lo hi &&
    Q.le lo (Q.pow (t6Q (Q.divFour c)) 4) && Q.le (Q.pow (t7Q (Q.divFour c)) 4) hi &&
    Q.lt (case4Rem c h lo hi) (case4MinLhs c h lo)

private lemma case4_of_checkCase4Iv {iv : Q × Q × Q × Q} (hc : checkCase4Iv iv = true)
    {a : ℝ} (ha1 : (Q.sub iv.1 iv.2.1).toReal ≤ a) (ha2 : a ≤ (Q.add iv.1 iv.2.1).toReal) :
    0 < (a ^ 2 - (1000 / 315 : ℝ) ^ 2) * Real.exp (2 * a) +
        (-2 * a ^ 2 + a + a ^ 3 / 2 + a ^ 4 / 12 + a ^ 5 / 72 + a ^ 6 / 480 +
          2 * (1000 / 315 : ℝ) ^ 2 * (a + 1)) * Real.exp a +
        (-a - (1000 / 315 : ℝ) ^ 2 * (a + 1) ^ 2) := by
  rcases iv with ⟨c, h, lo, hi⟩
  unfold checkCase4Iv at hc
  simp only [Bool.and_eq_true] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨hh0, hclo⟩, hchi⟩, h2h⟩, hlo0⟩, hlohi⟩, hlo_t⟩, hhi_t⟩, hrem⟩
  have hh0_r : 0 ≤ h.toReal := Q.nonneg_of_le hh0
  have hclo_r : 0 < c.toReal - h.toReal := by
    rw [← Q.toReal_sub]; exact Q.pos_of_lt hclo
  have hchi_r : c.toReal + h.toReal ≤ 4 := by
    have := (Q.le_iff _ _).mp hchi
    simp only [Q.toReal_add, Q.toReal_ofInt, Int.cast_ofNat] at this
    exact this
  have h2h_r : 2 * h.toReal ≤ 1 := by
    have := (Q.le_iff _ _).mp h2h
    simp only [Q.toReal_mul, Q.toReal_ofInt, Int.cast_ofNat, Int.cast_one] at this
    exact this
  have hlo0_r : 0 < lo.toReal := Q.pos_of_lt hlo0
  have hlohi_r : lo.toReal ≤ hi.toReal := (Q.le_iff _ _).mp hlohi
  have hhi0_r : 0 ≤ hi.toReal := hlo0_r.le.trans hlohi_r
  have hlo_tr : lo.toReal ≤ (t6Q (Q.divFour c)).toReal ^ 4 := by
    have := (Q.le_iff _ _).mp hlo_t
    rwa [Q.toReal_pow] at this
  have hhi_tr : (t7Q (Q.divFour c)).toReal ^ 4 ≤ hi.toReal := by
    have := (Q.le_iff _ _).mp hhi_t
    rwa [Q.toReal_pow] at this
  have hclt : 0 ≤ c.toReal := by linarith
  have hcle4 : c.toReal ≤ 4 := by linarith
  have hec_lo : lo.toReal ≤ Real.exp c.toReal := hlo_tr.trans (t6Q_pow4_le_exp hclt)
  have hec_hi : Real.exp c.toReal ≤ hi.toReal := (exp_le_t7Q_pow4 hclt hcle4).trans hhi_tr
  let d : ℝ := a - c.toReal
  have ha1' : c.toReal - h.toReal ≤ a := by rwa [← Q.toReal_sub]
  have ha2' : a ≤ c.toReal + h.toReal := by rwa [← Q.toReal_add]
  have hd_abs : |d| ≤ h.toReal := abs_le.mpr ⟨by linarith, by linarith⟩
  have hd1 : |d| ≤ 1 := hd_abs.trans (by linarith)
  have hd2 : |2 * d| ≤ 1 := by
    rw [abs_mul, abs_of_pos zero_lt_two]; linarith
  have hb1 := Real.exp_bound hd1 (by norm_num : 0 < 4)
  have hb2 := Real.exp_bound hd2 (by norm_num : 0 < 4)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hb1 hb2
  norm_num [Nat.factorial] at hb1 hb2
  let p31_r : ℝ := 1 + d + d ^ 2 / 2 + d ^ 3 / 6
  let p32_r : ℝ := 1 + 2 * d + 2 * d ^ 2 + 4 / 3 * d ^ 3
  have hr1 : |Real.exp d - p31_r| ≤ 5 / 96 * h.toReal ^ 4 := by
    dsimp [p31_r]
    refine hb1.trans ?_
    have hpow := pow_le_pow_left₀ (abs_nonneg d) hd_abs 4
    rw [← abs_pow] at hpow ⊢; linarith
  have hr2 : |Real.exp (2 * d) - p32_r| ≤ 5 / 6 * h.toReal ^ 4 := by
    dsimp [p32_r]
    rw [show 1 + 2 * d + (2 * d) ^ 2 / 2 + (2 * d) ^ 3 / 6 =
      1 + 2 * d + 2 * d ^ 2 + 4 / 3 * d ^ 3 by ring] at hb2
    refine hb2.trans ?_
    have hpow : (2 * |d|) ^ 4 ≤ (2 * h.toReal) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 4
    calc (2 * |d|) ^ 4 * (5 / 96) ≤ (2 * h.toReal) ^ 4 * (5 / 96) :=
        mul_le_mul_of_nonneg_right hpow (by norm_num)
      _ = 5 / 6 * h.toReal ^ 4 := by ring
  have hmid_lb : (case4MinLhs c h lo).toReal ≤
      (a ^ 2 - (1000 / 315 : ℝ) ^ 2) * (lo.toReal ^ 2 * p32_r) +
        (-2 * a ^ 2 + a + a ^ 3 / 2 + a ^ 4 / 12 + a ^ 5 / 72 + a ^ 6 / 480 +
          2 * (1000 / 315 : ℝ) ^ 2 * (a + 1)) * (lo.toReal * p31_r) +
        (-a - (1000 / 315 : ℝ) ^ 2 * (a + 1) ^ 2) := by
    have hlow := case4MinLhs_le c h lo hh0_r hd_abs
    rw [case4MidPoly_eval, show c.toReal + d = a by dsimp [d]; ring] at hlow
    exact hlow.trans_eq (by dsimp [p31_r, p32_r]; ring)
  have hexp1 : Real.exp a = Real.exp c.toReal * Real.exp d := by
    rw [← Real.exp_add, show c.toReal + d = a by dsimp [d]; ring]
  have hexp2 : Real.exp (2 * a) = Real.exp c.toReal ^ 2 * Real.exp (2 * d) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add,
      show ((2 : ℕ) : ℝ) * c.toReal + 2 * d = 2 * a by dsimp [d]; ring]
  have h1_err : |Real.exp a - lo.toReal * p31_r| ≤
      hi.toReal * (5 / 96 * h.toReal ^ 4) +
        (hi.toReal - lo.toReal) * (1 + h.toReal + h.toReal ^ 2 / 2 + h.toReal ^ 3 / 6) := by
    have hp31_b : |p31_r| ≤ 1 + h.toReal + h.toReal ^ 2 / 2 + h.toReal ^ 3 / 6 := by
      dsimp [p31_r]
      have hd1b : |d| ≤ h.toReal := hd_abs
      have hd2b : |d ^ 2| ≤ h.toReal ^ 2 := by rw [abs_pow]; gcongr
      have hd3b : |d ^ 3| ≤ h.toReal ^ 3 := by rw [abs_pow]; gcongr
      have hd2d : |d ^ 2 / 2| = |d ^ 2| / 2 := by rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
      have hd3d : |d ^ 3 / 6| = |d ^ 3| / 6 := by rw [abs_div, show |(6 : ℝ)| = 6 by norm_num]
      calc |1 + d + d ^ 2 / 2 + d ^ 3 / 6|
          ≤ |1 + d + d ^ 2 / 2| + |d ^ 3 / 6| := abs_add_le _ _
        _ ≤ |1 + d| + |d ^ 2 / 2| + |d ^ 3 / 6| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ |1| + |d| + |d ^ 2 / 2| + |d ^ 3 / 6| :=
          add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
        _ ≤ 1 + h.toReal + h.toReal ^ 2 / 2 + h.toReal ^ 3 / 6 := by
          rw [abs_one, hd2d, hd3d]; gcongr
    have heq : Real.exp a - lo.toReal * p31_r =
        Real.exp c.toReal * (Real.exp d - p31_r) +
          (Real.exp c.toReal - lo.toReal) * p31_r := by rw [hexp1]; ring
    rw [heq]
    calc |Real.exp c.toReal * (Real.exp d - p31_r) +
          (Real.exp c.toReal - lo.toReal) * p31_r|
        ≤ Real.exp c.toReal * |Real.exp d - p31_r| +
            |Real.exp c.toReal - lo.toReal| * |p31_r| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          · rw [abs_mul]
      _ ≤ hi.toReal * (5 / 96 * h.toReal ^ 4) + (hi.toReal - lo.toReal) *
            (1 + h.toReal + h.toReal ^ 2 / 2 + h.toReal ^ 3 / 6) :=
          add_le_add (mul_le_mul hec_hi hr1 (abs_nonneg _) hhi0_r)
            (mul_le_mul (by rw [abs_of_nonneg (sub_nonneg.mpr hec_lo)]; linarith) hp31_b
              (abs_nonneg _) (sub_nonneg.mpr hlohi_r))
  have h2_err : |Real.exp (2 * a) - lo.toReal ^ 2 * p32_r| ≤
      hi.toReal ^ 2 * (5 / 6 * h.toReal ^ 4) +
        (hi.toReal ^ 2 - lo.toReal ^ 2) *
          (1 + 2 * h.toReal + 2 * h.toReal ^ 2 + 4 / 3 * h.toReal ^ 3) := by
    have hp32_b : |p32_r| ≤
        1 + 2 * h.toReal + 2 * h.toReal ^ 2 + 4 / 3 * h.toReal ^ 3 := by
      dsimp [p32_r]
      have hd1b : |d| ≤ h.toReal := hd_abs
      have hd2b : |d ^ 2| ≤ h.toReal ^ 2 := by rw [abs_pow]; gcongr
      have hd3b : |d ^ 3| ≤ h.toReal ^ 3 := by rw [abs_pow]; gcongr
      have hm1 : |2 * d| = 2 * |d| := by rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      have hm2 : |2 * d ^ 2| = 2 * |d ^ 2| := by rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      have hm3 : |4 / 3 * d ^ 3| = 4 / 3 * |d ^ 3| := by
        rw [abs_mul, show |(4 / 3 : ℝ)| = 4 / 3 by norm_num]
      calc |1 + 2 * d + 2 * d ^ 2 + 4 / 3 * d ^ 3|
          ≤ |1 + 2 * d + 2 * d ^ 2| + |4 / 3 * d ^ 3| := abs_add_le _ _
        _ ≤ |1 + 2 * d| + |2 * d ^ 2| + |4 / 3 * d ^ 3| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ |1| + |2 * d| + |2 * d ^ 2| + |4 / 3 * d ^ 3| :=
          add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
        _ ≤ 1 + 2 * h.toReal + 2 * h.toReal ^ 2 + 4 / 3 * h.toReal ^ 3 := by
          rw [abs_one, hm1, hm2, hm3]; gcongr
    have heq : Real.exp (2 * a) - lo.toReal ^ 2 * p32_r =
        Real.exp c.toReal ^ 2 * (Real.exp (2 * d) - p32_r) +
          (Real.exp c.toReal ^ 2 - lo.toReal ^ 2) * p32_r := by rw [hexp2]; ring
    rw [heq]
    have he2_lo : lo.toReal ^ 2 ≤ Real.exp c.toReal ^ 2 := pow_le_pow_left₀ hlo0_r.le hec_lo 2
    have he2_hi : Real.exp c.toReal ^ 2 ≤ hi.toReal ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hec_hi 2
    calc |Real.exp c.toReal ^ 2 * (Real.exp (2 * d) - p32_r) +
          (Real.exp c.toReal ^ 2 - lo.toReal ^ 2) * p32_r|
        ≤ Real.exp c.toReal ^ 2 * |Real.exp (2 * d) - p32_r| +
            |Real.exp c.toReal ^ 2 - lo.toReal ^ 2| * |p32_r| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_pos (pow_pos (Real.exp_pos _) 2)]
          · rw [abs_mul]
      _ ≤ hi.toReal ^ 2 * (5 / 6 * h.toReal ^ 4) + (hi.toReal ^ 2 - lo.toReal ^ 2) *
            (1 + 2 * h.toReal + 2 * h.toReal ^ 2 + 4 / 3 * h.toReal ^ 3) :=
          add_le_add (mul_le_mul he2_hi hr2 (abs_nonneg _) (sq_nonneg _))
            (mul_le_mul (by rw [abs_of_nonneg (sub_nonneg.mpr he2_lo)]; linarith) hp32_b
              (abs_nonneg _) (sub_nonneg.mpr (pow_le_pow_left₀ hlo0_r.le hlohi_r 2)))
  have ha_pos : 0 < a := lt_of_lt_of_le hclo_r ha1'
  let chi_r := c.toReal + h.toReal
  let clo_r := c.toReal - h.toReal
  have hc2_b : |a ^ 2 - (1000 / 315 : ℝ) ^ 2| ≤
      max |chi_r ^ 2 - (1000 / 315 : ℝ) ^ 2| |clo_r ^ 2 - (1000 / 315 : ℝ) ^ 2| := by
    have ha_sq : clo_r ^ 2 ≤ a ^ 2 ∧ a ^ 2 ≤ chi_r ^ 2 :=
      ⟨pow_le_pow_left₀ hclo_r.le ha1' 2, pow_le_pow_left₀ ha_pos.le ha2' 2⟩
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [neg_abs_le (clo_r ^ 2 - (1000 / 315 : ℝ) ^ 2),
        le_max_right |chi_r ^ 2 - (1000 / 315 : ℝ) ^ 2| |clo_r ^ 2 - (1000 / 315 : ℝ) ^ 2|]
    · linarith [le_abs_self (chi_r ^ 2 - (1000 / 315 : ℝ) ^ 2),
        le_max_left |chi_r ^ 2 - (1000 / 315 : ℝ) ^ 2| |clo_r ^ 2 - (1000 / 315 : ℝ) ^ 2|]
  have hc1_b : |-2 * a ^ 2 + a + a ^ 3 / 2 + a ^ 4 / 12 + a ^ 5 / 72 + a ^ 6 / 480 +
        2 * (1000 / 315 : ℝ) ^ 2 * (a + 1)| ≤
      2 * chi_r ^ 2 + chi_r + chi_r ^ 3 / 2 + chi_r ^ 4 / 12 + chi_r ^ 5 / 72 +
        chi_r ^ 6 / 480 + 2 * (1000 / 315 : ℝ) ^ 2 * (chi_r + 1) := by
    have ha2_sq : a ^ 2 ≤ chi_r ^ 2 := pow_le_pow_left₀ ha_pos.le ha2' 2
    have ha3 : a ^ 3 ≤ chi_r ^ 3 := pow_le_pow_left₀ ha_pos.le ha2' 3
    have ha4 : a ^ 4 ≤ chi_r ^ 4 := pow_le_pow_left₀ ha_pos.le ha2' 4
    have ha5 : a ^ 5 ≤ chi_r ^ 5 := pow_le_pow_left₀ ha_pos.le ha2' 5
    have ha6 : a ^ 6 ≤ chi_r ^ 6 := pow_le_pow_left₀ ha_pos.le ha2' 6
    have hpos_rest : 0 ≤ a + a ^ 3 / 2 + a ^ 4 / 12 + a ^ 5 / 72 + a ^ 6 / 480 +
        2 * (1000 / 315 : ℝ) ^ 2 * (a + 1) := by positivity
    have ha2_nn : 0 ≤ 2 * a ^ 2 := by positivity
    refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith
  have hdiff_b :
      |((a ^ 2 - (1000 / 315 : ℝ) ^ 2) * Real.exp (2 * a) +
          (-2 * a ^ 2 + a + a ^ 3 / 2 + a ^ 4 / 12 + a ^ 5 / 72 + a ^ 6 / 480 +
            2 * (1000 / 315 : ℝ) ^ 2 * (a + 1)) * Real.exp a +
          (-a - (1000 / 315 : ℝ) ^ 2 * (a + 1) ^ 2)) -
        ((a ^ 2 - (1000 / 315 : ℝ) ^ 2) * (lo.toReal ^ 2 * p32_r) +
          (-2 * a ^ 2 + a + a ^ 3 / 2 + a ^ 4 / 12 + a ^ 5 / 72 + a ^ 6 / 480 +
            2 * (1000 / 315 : ℝ) ^ 2 * (a + 1)) * (lo.toReal * p31_r) +
          (-a - (1000 / 315 : ℝ) ^ 2 * (a + 1) ^ 2))| ≤
      max |chi_r ^ 2 - (1000 / 315 : ℝ) ^ 2| |clo_r ^ 2 - (1000 / 315 : ℝ) ^ 2| *
        (hi.toReal ^ 2 * (5 / 6 * h.toReal ^ 4) +
          (hi.toReal ^ 2 - lo.toReal ^ 2) *
            (1 + 2 * h.toReal + 2 * h.toReal ^ 2 + 4 / 3 * h.toReal ^ 3)) +
      (2 * chi_r ^ 2 + chi_r + chi_r ^ 3 / 2 + chi_r ^ 4 / 12 + chi_r ^ 5 / 72 +
        chi_r ^ 6 / 480 + 2 * (1000 / 315 : ℝ) ^ 2 * (chi_r + 1)) *
        (hi.toReal * (5 / 96 * h.toReal ^ 4) +
          (hi.toReal - lo.toReal) * (1 + h.toReal + h.toReal ^ 2 / 2 + h.toReal ^ 3 / 6)) := by
    have heq :
        ((a ^ 2 - (1000 / 315 : ℝ) ^ 2) * Real.exp (2 * a) +
          (-2 * a ^ 2 + a + a ^ 3 / 2 + a ^ 4 / 12 + a ^ 5 / 72 + a ^ 6 / 480 +
            2 * (1000 / 315 : ℝ) ^ 2 * (a + 1)) * Real.exp a +
          (-a - (1000 / 315 : ℝ) ^ 2 * (a + 1) ^ 2)) -
        ((a ^ 2 - (1000 / 315 : ℝ) ^ 2) * (lo.toReal ^ 2 * p32_r) +
          (-2 * a ^ 2 + a + a ^ 3 / 2 + a ^ 4 / 12 + a ^ 5 / 72 + a ^ 6 / 480 +
            2 * (1000 / 315 : ℝ) ^ 2 * (a + 1)) * (lo.toReal * p31_r) +
          (-a - (1000 / 315 : ℝ) ^ 2 * (a + 1) ^ 2)) =
        (a ^ 2 - (1000 / 315 : ℝ) ^ 2) * (Real.exp (2 * a) - lo.toReal ^ 2 * p32_r) +
          (-2 * a ^ 2 + a + a ^ 3 / 2 + a ^ 4 / 12 + a ^ 5 / 72 + a ^ 6 / 480 +
            2 * (1000 / 315 : ℝ) ^ 2 * (a + 1)) * (Real.exp a - lo.toReal * p31_r) := by
      ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have hc2_nn : 0 ≤ max |chi_r ^ 2 - (1000 / 315 : ℝ) ^ 2| |clo_r ^ 2 - (1000 / 315 : ℝ) ^ 2| :=
      le_max_of_le_left (abs_nonneg _)
    have hc1_nn : 0 ≤ 2 * chi_r ^ 2 + chi_r + chi_r ^ 3 / 2 + chi_r ^ 4 / 12 + chi_r ^ 5 / 72 +
        chi_r ^ 6 / 480 + 2 * (1000 / 315 : ℝ) ^ 2 * (chi_r + 1) := by
      have hchi_nn : 0 ≤ chi_r := by dsimp [chi_r]; linarith
      positivity
    exact add_le_add (mul_le_mul hc2_b h2_err (abs_nonneg _) hc2_nn)
      (mul_le_mul hc1_b h1_err (abs_nonneg _) hc1_nn)
  have hrem_r := (Q.lt_iff _ _).mp hrem
  rw [case4Rem_toReal] at hrem_r
  dsimp [chi_r, clo_r] at hrem_r hdiff_b
  linarith [(abs_le.mp hdiff_b).1]

private def case4Intervals : List (Q × Q × Q × Q) := [
  (qmk 21 40, qmk 1 8, qmk 33809 20000, qmk 84523 50000),
  (qmk 31 40, qmk 1 8, qmk 217059 100000, qmk 10853 5000),
  (qmk 1 1, qmk 1 10, qmk 67957 25000, qmk 271829 100000),
  (qmk 93 80, qmk 1 16, qmk 319791 100000, qmk 19987 6250),
  (qmk 253 200, qmk 1 25, qmk 354309 100000, qmk 35431 10000),
  (qmk 271 200, qmk 1 20, qmk 15507 4000, qmk 387677 100000),
  (qmk 587 400, qmk 1 16, qmk 433837 100000, qmk 216919 50000),
  (qmk 637 400, qmk 1 16, qmk 491601 100000, qmk 491603 100000),
  (qmk 351 200, qmk 1 10, qmk 578343 100000, qmk 115669 20000),
  (qmk 99 50, qmk 1 8, qmk 724271 100000, qmk 28971 4000),
  (qmk 223 100, qmk 1 8, qmk 929979 100000, qmk 232497 25000),
  (qmk 62 25, qmk 1 8, qmk 597053 50000, qmk 74633 6250),
  (qmk 561 200, qmk 1 5, qmk 206581 12500, qmk 1652711 100000),
  (qmk 641 200, qmk 1 5, qmk 2465343 100000, qmk 2465557 100000)]

private lemma case4Intervals_ok : case4Intervals.all checkCase4Iv = true := by decide

private def checkCase4Chain (cur hiEnd : Q) : List (Q × Q × Q × Q) → Bool
  | [] => false
  | [iv] => Q.le (Q.sub iv.1 iv.2.1) cur && Q.le hiEnd (Q.add iv.1 iv.2.1)
  | iv :: rest =>
    Q.le (Q.sub iv.1 iv.2.1) cur && Q.le cur (Q.add iv.1 iv.2.1) &&
      checkCase4Chain (Q.add iv.1 iv.2.1) hiEnd rest

private lemma mem_of_checkCase4Chain {cur hiEnd : Q}
    {xs : List (Q × Q × Q × Q)} (hc : checkCase4Chain cur hiEnd xs = true)
    {a : ℝ} (ha1 : cur.toReal ≤ a) (ha2 : a ≤ hiEnd.toReal) :
    ∃ iv ∈ xs, (Q.sub iv.1 iv.2.1).toReal ≤ a ∧ a ≤ (Q.add iv.1 iv.2.1).toReal := by
  induction xs generalizing cur with
  | nil => simp [checkCase4Chain] at hc
  | cons iv rest ih =>
    cases rest with
    | nil =>
      simp only [checkCase4Chain, Bool.and_eq_true] at hc
      exact ⟨iv, List.mem_singleton.mpr rfl,
        le_trans ((Q.le_iff _ _).mp hc.1) ha1, le_trans ha2 ((Q.le_iff _ _).mp hc.2)⟩
    | cons iv2 rest2 =>
      change (Q.le (Q.sub iv.1 iv.2.1) cur && Q.le cur (Q.add iv.1 iv.2.1) &&
        checkCase4Chain (Q.add iv.1 iv.2.1) hiEnd (iv2 :: rest2)) = true at hc
      rw [Bool.and_eq_true, Bool.and_eq_true] at hc
      rcases le_or_gt a (Q.add iv.1 iv.2.1).toReal with hle | hgt
      · exact ⟨iv, List.mem_cons_self, le_trans ((Q.le_iff _ _).mp hc.1.1) ha1, hle⟩
      · obtain ⟨jw, hjw_mem, hjw1, hjw2⟩ := ih hc.2 hgt.le
        exact ⟨jw, List.mem_cons_of_mem iv hjw_mem, hjw1, hjw2⟩

private lemma case4Intervals_chain :
    checkCase4Chain (qmk 2 5) (qmk 13 4) case4Intervals = true := by
  decide

private lemma case4Intervals_cover {a : ℝ} (ha1 : (2 / 5 : ℝ) ≤ a) (ha2 : a ≤ (13 / 4 : ℝ)) :
    ∃ iv ∈ case4Intervals, (Q.sub iv.1 iv.2.1).toReal ≤ a ∧ a ≤ (Q.add iv.1 iv.2.1).toReal :=
  mem_of_checkCase4Chain case4Intervals_chain
    (by simp only [qmk, Q.toReal]; norm_num; exact ha1)
    (by simp only [qmk, Q.toReal]; norm_num; exact ha2)

/-! ### 3. Sharp Case IV (`β' = -1, γ' = 1`) global bounds and witness -/

/-- Sharp global Case IV (`β' = -1, γ' = 1`) correlation bounds (`main.tex:919`, Table 2):
`-(315 / 1000) < lomaxRho α' (-1) 1 δ' 1 < 0` for all `α' > 0`, `δ' ≥ 1`. -/
theorem lomaxRho_caseIV_neg_bounds {α' δ' : ℝ} (hα : 0 < α') (hδ : 1 ≤ δ') :
    -(315 / 1000) < lomaxRho α' (-1) 1 δ' 1 ∧ lomaxRho α' (-1) 1 δ' 1 < 0 := by
  have hp : IsLomaxParams α' (-1) 1 δ' 1 := by
    rw [isLomaxParams_iff]; refine ⟨hα, one_pos, one_pos, by norm_num, by linarith, by linarith⟩
  have hneg := lomaxRho_neg_of_beta_neg hp (by norm_num)
  have hv_pos := lomaxVarSnd_pos hp
  have hcov : lomaxCov α' (-1) 1 1 = -(Real.exp α' - α' - 1) / (α' * Real.exp α') :=
    lomaxCov_caseIV_neg_eq hα.ne'
  have hm1_eq : Real.exp (-α') * lomaxSeries 1 1 α' = (Real.exp α' - 1) / (α' * Real.exp α') := by
    rw [lomaxSeries_one_one_closed hα.ne', Real.exp_neg]; ring
  have hm2_ge : (1 - (1 + α') * Real.exp (-α')) / α' ^ 2 +
      Real.exp (-α') * (1 / 2 + α' / 12 + α' ^ 2 / 72 + α' ^ 3 / 480) ≤
      Real.exp (-α') * lomaxSeries 2 1 α' := by
    have h := mul_le_mul_of_nonneg_left (lomaxSeries_two_one_ge hα) (Real.exp_pos (-α')).le
    have heq : Real.exp (-α') * ((Real.exp α' - 1 - α') / α' ^ 2) =
        (1 - (1 + α') * Real.exp (-α')) / α' ^ 2 := by
      rw [Real.exp_neg]; field_simp [Real.exp_ne_zero α', hα.ne']; ring
    rw [mul_add, heq] at h
    exact h
  have hexp_m1_le : (Real.exp α' - 1) / (α' * Real.exp α') ≤ 1 := by
    rw [div_le_one (mul_pos hα (Real.exp_pos α'))]
    have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-α')) (Real.exp_pos α').le
    rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith
  have hvar_ge1 : (Real.exp α' - 1) / (α' * Real.exp α') ≤ lomaxVarSnd α' (-1) 1 δ' 1 := by
    have hdiff_nn : 0 ≤ Real.exp (-α') * lomaxSeries 2 1 α' -
        (Real.exp (-α') * lomaxSeries 1 1 α') ^ 2 := by
      have hvar_eq := lomax_varSnd_eq_mean_add_varRate hp
      have hm : ∫ x₁ : ℕ, (lomaxCondRateNN (-1) 1 δ' 1 x₁ : ℝ) ∂poissonMeasure α'.toNNReal =
          lomaxMeanSnd α' (-1) 1 δ' 1 := by
        rw [← integral_snd_lomaxMeasure hp, lomaxMeasure_def, integral_snd_pseudoPoissonMeasure _ _
          ((memLp_lomaxCondRateNN hp).integrable one_le_two)]
      rw [hm, lomaxVarSnd_def, lomaxMeanSnd_def] at hvar_eq
      simp only [neg_sq, one_mul, neg_mul] at hvar_eq
      have hv_eq : Var[fun x₁ : ℕ ↦ (lomaxCondRateNN (-1) 1 δ' 1 x₁ : ℝ);
          poissonMeasure α'.toNNReal] =
          Real.exp (-α') * lomaxSeries 2 1 α' - (Real.exp (-α') * lomaxSeries 1 1 α') ^ 2 := by
        norm_num at hvar_eq ⊢; linarith
      rw [← hv_eq]; exact variance_nonneg _ _
    rw [lomaxVarSnd_def, neg_sq, one_pow, one_mul, neg_one_mul, hm1_eq]
    norm_num
    have hm_nn : 0 ≤ (1 - (Real.exp α' - 1) / (α' * Real.exp α')) := by linarith
    nlinarith
  have hK : (1000 / 315 : ℝ) ^ 2 * lomaxCov α' (-1) 1 1 ^ 2 <
      α' * lomaxVarSnd α' (-1) 1 δ' 1 := by
    rcases le_or_gt α' (2 / 5 : ℝ) with ha_lo | ha_hi
    · have ha1 : |α'| ≤ 1 := by rw [abs_of_pos hα]; linarith
      have hb := Real.exp_bound ha1 (by norm_num : 0 < 4)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hb
      norm_num [Nat.factorial] at hb
      rw [abs_of_pos hα] at hb
      have hexp_ub : Real.exp α' - α' - 1 ≤ 58 / 100 * α' ^ 2 := by
        have hb1 := (abs_sub_le_iff.mp hb).1
        have hsq : α' ^ 2 ≤ (2 / 5 : ℝ) ^ 2 := by nlinarith
        have hpa : α' ^ 4 * (5 / 96) ≤ (2 / 5 : ℝ) ^ 2 * α' ^ 2 * (5 / 96) := by
          nlinarith [sq_nonneg α', hsq]
        have hpa3 : α' ^ 3 / 6 ≤ (2 / 5 : ℝ) * α' ^ 2 / 6 := by nlinarith [sq_nonneg α']
        linarith [sq_nonneg α']
      have hexp_nonneg : 0 ≤ Real.exp α' - α' - 1 := by linarith [Real.add_one_lt_exp hα.ne']
      have hsq_ub : (Real.exp α' - α' - 1) ^ 2 ≤ (58 / 100 * α' ^ 2) ^ 2 :=
        pow_le_pow_left₀ hexp_nonneg hexp_ub 2
      have he_lb : 1 + α' ≤ Real.exp α' := by linarith [Real.add_one_lt_exp hα.ne']
      have hm1_lb : α' * (1 + α') ≤ Real.exp α' * (Real.exp α' - 1) := by nlinarith
      have hpoly : (1000 / 315 : ℝ) ^ 2 * (58 / 100 * α' ^ 2) ^ 2 < α' ^ 3 * (1 + α') := by
        have hlin : (1000 / 315 : ℝ) ^ 2 * (58 / 100) ^ 2 * α' < 1 + α' := by nlinarith
        nlinarith [pow_pos hα 3]
      have hstep : (1000 / 315 : ℝ) ^ 2 * (Real.exp α' - α' - 1) ^ 2 <
          α' ^ 2 * (Real.exp α' * (Real.exp α' - 1)) := by nlinarith
      have hden_pos : 0 < α' ^ 2 * Real.exp α' ^ 2 := by positivity
      rw [hcov, show (-(Real.exp α' - α' - 1) / (α' * Real.exp α')) ^ 2 =
          (Real.exp α' - α' - 1) ^ 2 / (α' ^ 2 * Real.exp α' ^ 2) by ring]
      refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hvar_ge1 hα.le)
      rw [mul_div_assoc', div_lt_iff₀ hden_pos]
      have hid : α' * ((Real.exp α' - 1) / (α' * Real.exp α')) * (α' ^ 2 * Real.exp α' ^ 2) =
          α' ^ 2 * (Real.exp α' * (Real.exp α' - 1)) := by
        field_simp [hα.ne', Real.exp_ne_zero α']
      linarith
    · rcases le_or_gt α' (13 / 4 : ℝ) with ha_mid | ha_big
      · have hvar2 : (1 - (1 + α') * Real.exp (-α')) / α' ^ 2 +
            Real.exp (-α') * (1 / 2 + α' / 12 + α' ^ 2 / 72 + α' ^ 3 / 480) -
            ((Real.exp α' - 1) / (α' * Real.exp α')) ^ 2 +
            (Real.exp α' - 1) / (α' * Real.exp α') ≤ lomaxVarSnd α' (-1) 1 δ' 1 := by
          rw [lomaxVarSnd_def, neg_sq, one_pow, one_mul, neg_one_mul, hm1_eq]
          norm_num
          have hd_ge : 0 ≤ (δ' - 1) * (1 - (Real.exp α' - 1) / (α' * Real.exp α')) :=
            mul_nonneg (by linarith) (by linarith)
          linarith
        obtain ⟨iv, hiv_mem, ha1, ha2⟩ := case4Intervals_cover ha_hi.le ha_mid
        have hiv_ok : checkCase4Iv iv = true := List.all_eq_true.mp case4Intervals_ok iv hiv_mem
        have hpoly_pos := case4_of_checkCase4Iv hiv_ok ha1 ha2
        have hscaled : (1000 / 315 : ℝ) ^ 2 * (Real.exp α' - α' - 1) ^ 2 <
            α' ^ 3 * Real.exp (2 * α') * lomaxVarSnd α' (-1) 1 δ' 1 := by
          have hid : α' ^ 3 * Real.exp (2 * α') *
              ((1 - (1 + α') * Real.exp (-α')) / α' ^ 2 +
                Real.exp (-α') * (1 / 2 + α' / 12 + α' ^ 2 / 72 + α' ^ 3 / 480) -
                ((Real.exp α' - 1) / (α' * Real.exp α')) ^ 2 +
                (Real.exp α' - 1) / (α' * Real.exp α')) -
              (1000 / 315 : ℝ) ^ 2 * (Real.exp α' - α' - 1) ^ 2 =
              ((α' ^ 2 - (1000 / 315 : ℝ) ^ 2) * Real.exp (2 * α') +
                (-2 * α' ^ 2 + α' + α' ^ 3 / 2 + α' ^ 4 / 12 + α' ^ 5 / 72 + α' ^ 6 / 480 +
                  2 * (1000 / 315 : ℝ) ^ 2 * (α' + 1)) * Real.exp α' +
                (-α' - (1000 / 315 : ℝ) ^ 2 * (α' + 1) ^ 2)) := by
            have he2 : Real.exp (2 * α') = Real.exp α' ^ 2 := by rw [← Real.exp_nat_mul]; simp
            rw [he2, Real.exp_neg]
            field_simp [hα.ne', Real.exp_ne_zero α']; ring
          have hmul_le := mul_le_mul_of_nonneg_left hvar2
            (by positivity : 0 ≤ α' ^ 3 * Real.exp (2 * α'))
          linarith
        rw [hcov, show (-(Real.exp α' - α' - 1) / (α' * Real.exp α')) ^ 2 =
            (Real.exp α' - α' - 1) ^ 2 / (α' ^ 2 * Real.exp α' ^ 2) by ring,
          mul_div_assoc', div_lt_iff₀ (by positivity : 0 < α' ^ 2 * Real.exp α' ^ 2)]
        have he2 : Real.exp (2 * α') = Real.exp α' ^ 2 := by rw [← Real.exp_nat_mul]; simp
        linarith [show α' * lomaxVarSnd α' (-1) 1 δ' 1 * (α' ^ 2 * Real.exp α' ^ 2) =
          α' ^ 3 * Real.exp (2 * α') * lomaxVarSnd α' (-1) 1 δ' 1 by rw [he2]; ring]
      · have hα_sq : (1000 / 315 : ℝ) ^ 2 < α' ^ 2 := by nlinarith
        have he_ge : 1 + α' + α' ^ 2 / 2 ≤ Real.exp α' := by
          have h := Real.sum_le_exp_of_nonneg hα.le 3
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
          norm_num [Nat.factorial] at h; linarith
        have hdiff_exp : (Real.exp α' - α' - 1) ^ 2 < Real.exp α' * (Real.exp α' - 1) := by
          have hid : Real.exp α' * (Real.exp α' - 1) - (Real.exp α' - α' - 1) ^ 2 =
              (2 * α' + 1) * Real.exp α' - (α' + 1) ^ 2 := by ring
          have hpos_rhs : 0 < (2 * α' + 1) * (1 + α' + α' ^ 2 / 2) - (α' + 1) ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left he_ge (by positivity : 0 ≤ 2 * α' + 1)]
        have hstep : (1000 / 315 : ℝ) ^ 2 * (Real.exp α' - α' - 1) ^ 2 <
            α' ^ 2 * (Real.exp α' * (Real.exp α' - 1)) := by
          have hpos_e : 0 < Real.exp α' * (Real.exp α' - 1) :=
            mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hα))
          nlinarith [sq_nonneg (Real.exp α' - α' - 1)]
        rw [hcov, show (-(Real.exp α' - α' - 1) / (α' * Real.exp α')) ^ 2 =
            (Real.exp α' - α' - 1) ^ 2 / (α' ^ 2 * Real.exp α' ^ 2) by ring]
        refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hvar_ge1 hα.le)
        rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < α' ^ 2 * Real.exp α' ^ 2)]
        have hid : α' * ((Real.exp α' - 1) / (α' * Real.exp α')) * (α' ^ 2 * Real.exp α' ^ 2) =
            α' ^ 2 * (Real.exp α' * (Real.exp α' - 1)) := by
          field_simp [hα.ne', Real.exp_ne_zero α']
        linarith
  have hr2 : lomaxRho α' (-1) 1 δ' 1 ^ 2 < (315 / 1000 : ℝ) ^ 2 := by
    rw [lomaxRho_sq_eq hp, div_lt_iff₀ (mul_pos hα hv_pos)]
    nlinarith [show (315 / 1000 : ℝ) ^ 2 * (1000 / 315 : ℝ) ^ 2 = 1 by norm_num]
  exact ⟨(abs_lt.mp (by rw [← sq_lt_sq₀ (abs_nonneg _) (by norm_num), sq_abs]; exact hr2)).1,
    hneg⟩

private def t8q (x : ℚ) : ℚ :=
  1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 +
    x ^ 6 / 720 + x ^ 7 / 5040 + x ^ 8 / 40320

private def t9q (x : ℚ) : ℚ := t8q x + x ^ 9 / 326592

private lemma t8q_le_exp {x : ℚ} (hx : 0 ≤ x) : (t8q x : ℝ) ≤ Real.exp (x : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (x : ℝ) by exact_mod_cast hx) 9
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h; push_cast [t8q]; linarith

private lemma exp_le_t9q {x : ℚ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp (x : ℝ) ≤ (t9q x : ℝ) := by
  have h := Real.exp_bound' (show (0 : ℝ) ≤ (x : ℝ) by exact_mod_cast h0)
    (show (x : ℝ) ≤ 1 by exact_mod_cast h1) (by norm_num : 0 < 9)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h; push_cast [t9q, t8q]; linarith

/-- Concrete Case IV (`β' = -1, γ' = 1`) witness (`main.tex:919`):
`lomaxRho (12345 / 10000) (-1) 1 1 1 < -(3146 / 10000)`. -/
theorem lomaxRho_caseIV_neg_witness :
    lomaxRho (12345 / 10000) (-1) 1 1 1 < -(3146 / 10000) := by
  let a : ℚ := 12345 / 10000
  have ha_eq : (a : ℝ) = (12345 / 10000 : ℝ) := by norm_num [a]
  have ha_pos : (0 : ℝ) < (a : ℝ) := by norm_num [a]
  have hp : IsLomaxParams (a : ℝ) (-1) 1 1 1 := by
    rw [isLomaxParams_iff]; refine ⟨ha_pos, one_pos, one_pos, by norm_num, by norm_num, by norm_num⟩
  have hea_lo : ((t8q (a / 2) ^ 2 : ℚ) : ℝ) ≤ Real.exp (a : ℝ) := by
    have h := pow_le_pow_left₀ (by norm_num [a, t8q]) (t8q_le_exp (x := a / 2) (by norm_num [a])) 2
    rw [← Real.exp_nat_mul] at h
    push_cast; convert h using 2; push_cast; ring
  have hea_hi : Real.exp (a : ℝ) ≤ ((t9q (a / 2) ^ 2 : ℚ) : ℝ) := by
    have h := pow_le_pow_left₀ (Real.exp_pos _).le
      (exp_le_t9q (x := a / 2) (by norm_num [a]) (by norm_num [a])) 2
    rw [← Real.exp_nat_mul] at h
    push_cast; convert h using 2; push_cast; ring
  have hcov : lomaxCov (a : ℝ) (-1) 1 1 =
      -(1 - ((a : ℝ) + 1) / Real.exp (a : ℝ)) / (a : ℝ) := by
    rw [lomaxCov_caseIV_neg_eq ha_pos.ne']
    have := Real.exp_ne_zero (a : ℝ); field_simp [ha_pos.ne']; ring
  have hm1_eq : Real.exp (-(a : ℝ)) * lomaxSeries 1 1 (a : ℝ) =
      (1 - 1 / Real.exp (a : ℝ)) / (a : ℝ) := by
    rw [lomaxSeries_one_one_closed ha_pos.ne', Real.exp_neg]
    have := Real.exp_ne_zero (a : ℝ); field_simp [ha_pos.ne']
  have hm2_ub : Real.exp (-(a : ℝ)) * lomaxSeries 2 1 (a : ℝ) ≤
      (∑ i ∈ Finset.range 8, ((a ^ i / (i ! : ℚ) / ((i : ℚ) + 1) ^ 2 : ℚ) : ℝ)) /
        ((t8q (a / 2) ^ 2 : ℚ) : ℝ) +
      (1 - (∑ i ∈ Finset.range 8, ((a ^ i / (i ! : ℚ) : ℚ) : ℝ)) /
        ((t9q (a / 2) ^ 2 : ℚ) : ℝ)) / 81 := by
    have hs : Summable (fun i : ℕ ↦ (1 / ((i : ℝ) + 1) ^ 2) * ((a : ℝ) ^ i / (i ! : ℝ))) := by
      simpa [Real.rpow_two, div_pow] using summable_lomaxSeries zero_le_two one_pos (a : ℝ)
    have hsum_tail := (summable_nat_add_iff 8).mpr hs
    have hsum_exp := (summable_nat_add_iff 8).mpr (Real.summable_pow_div_factorial (a : ℝ))
    have hsplit : lomaxSeries 2 1 (a : ℝ) =
        (∑ i ∈ Finset.range 8, (1 / ((i : ℝ) + 1) ^ 2) * ((a : ℝ) ^ i / (i ! : ℝ))) +
          ∑' i : ℕ, (1 / (((i + 8 : ℕ) : ℝ) + 1) ^ 2) * ((a : ℝ) ^ (i + 8) / ((i + 8)! : ℝ)) := by
      have hcongr : lomaxSeries 2 1 (a : ℝ) =
          ∑' i : ℕ, (1 / ((i : ℝ) + 1) ^ 2) * ((a : ℝ) ^ i / (i ! : ℝ)) := by
        rw [lomaxSeries_def]
        exact tsum_congr fun i ↦ by
          rw [show (1 / ((i : ℝ) + 1)) ^ (2 : ℝ) = 1 / ((i : ℝ) + 1) ^ 2 by
            rw [Real.rpow_two, div_pow, one_pow]]
      rw [hcongr, ← hs.sum_add_tsum_nat_add 8]
    have hexp_split : Real.exp (a : ℝ) =
        (∑ i ∈ Finset.range 8, (a : ℝ) ^ i / (i ! : ℝ)) +
          ∑' i : ℕ, (a : ℝ) ^ (i + 8) / ((i + 8)! : ℝ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      dsimp only
      exact ((Real.summable_pow_div_factorial (a : ℝ)).sum_add_tsum_nat_add 8).symm
    have htail_le : ∑' i : ℕ, (1 / (((i + 8 : ℕ) : ℝ) + 1) ^ 2) *
          ((a : ℝ) ^ (i + 8) / ((i + 8)! : ℝ)) ≤
        (1 / 81 : ℝ) * ∑' i : ℕ, (a : ℝ) ^ (i + 8) / ((i + 8)! : ℝ) := by
      rw [← tsum_mul_left]
      refine hsum_tail.tsum_le_tsum (fun i ↦ ?_) (hsum_exp.mul_left (1 / 81))
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [one_div, one_div, inv_le_inv₀ (by positivity) (by norm_num)]
      have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      push_cast; nlinarith
    have h1 : Real.exp (-(a : ℝ)) * lomaxSeries 2 1 (a : ℝ) ≤
        Real.exp (-(a : ℝ)) * (∑ i ∈ Finset.range 8, (1 / ((i : ℝ) + 1) ^ 2) *
          ((a : ℝ) ^ i / (i ! : ℝ))) +
        (1 - Real.exp (-(a : ℝ)) * (∑ i ∈ Finset.range 8, (a : ℝ) ^ i / (i ! : ℝ))) / 81 := by
      have hexp_t : ∑' i : ℕ, (a : ℝ) ^ (i + 8) / ((i + 8)! : ℝ) =
          Real.exp (a : ℝ) - ∑ i ∈ Finset.range 8, (a : ℝ) ^ i / (i ! : ℝ) := by linarith
      have hm_e : Real.exp (-(a : ℝ)) * Real.exp (a : ℝ) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hl : Real.exp (-(a : ℝ)) * lomaxSeries 2 1 (a : ℝ) ≤
          Real.exp (-(a : ℝ)) * ((∑ i ∈ Finset.range 8, (1 / ((i : ℝ) + 1) ^ 2) *
            ((a : ℝ) ^ i / (i ! : ℝ))) +
            (1 / 81 : ℝ) * (Real.exp (a : ℝ) - ∑ i ∈ Finset.range 8, (a : ℝ) ^ i / (i ! : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      linear_combination hl + (1 / 81 : ℝ) * hm_e
    have hea_lo_pos : (0 : ℝ) < ((t8q (a / 2) ^ 2 : ℚ) : ℝ) := by norm_num [a, t8q]
    have hinv_le : Real.exp (-(a : ℝ)) ≤ (((t8q (a / 2) ^ 2 : ℚ) : ℝ))⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ hea_lo_pos hea_lo
    have hinv_ge : (((t9q (a / 2) ^ 2 : ℚ) : ℝ))⁻¹ ≤ Real.exp (-(a : ℝ)) := by
      rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) hea_hi
    have hs8_m2_nn : 0 ≤ ∑ i ∈ Finset.range 8, ((a ^ i / (i ! : ℚ) / ((i : ℚ) + 1) ^ 2 : ℚ) : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hs8_exp_nn : 0 ≤ ∑ i ∈ Finset.range 8, ((a ^ i / (i ! : ℚ) : ℚ) : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hs8_1 : (∑ i ∈ Finset.range 8, (1 / ((i : ℝ) + 1) ^ 2) * ((a : ℝ) ^ i / (i ! : ℝ))) =
        ∑ i ∈ Finset.range 8, ((a ^ i / (i ! : ℚ) / ((i : ℚ) + 1) ^ 2 : ℚ) : ℝ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_; push_cast; ring
    have hs8_2 : (∑ i ∈ Finset.range 8, (a : ℝ) ^ i / (i ! : ℝ)) =
        ∑ i ∈ Finset.range 8, ((a ^ i / (i ! : ℚ) : ℚ) : ℝ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_; push_cast; ring
    rw [hs8_1, hs8_2] at h1
    nlinarith [div_eq_mul_inv (∑ i ∈ Finset.range 8,
      ((a ^ i / (i ! : ℚ) / ((i : ℚ) + 1) ^ 2 : ℚ) : ℝ)) ((t8q (a / 2) ^ 2 : ℚ) : ℝ),
      div_eq_mul_inv (∑ i ∈ Finset.range 8, ((a ^ i / (i ! : ℚ) : ℚ) : ℝ))
        ((t9q (a / 2) ^ 2 : ℚ) : ℝ)]
  have hea_lo_pos : (0 : ℝ) < ((t8q (a / 2) ^ 2 : ℚ) : ℝ) := by norm_num [a, t8q]
  have hm1_lo : (1 - 1 / ((t8q (a / 2) ^ 2 : ℚ) : ℝ)) / (a : ℝ) ≤
      Real.exp (-(a : ℝ)) * lomaxSeries 1 1 (a : ℝ) := by
    rw [hm1_eq, div_le_div_iff_of_pos_right ha_pos]
    have := inv_anti₀ hea_lo_pos hea_lo
    rw [← one_div, ← one_div] at this; linarith
  have hm1_hi : Real.exp (-(a : ℝ)) * lomaxSeries 1 1 (a : ℝ) ≤
      (1 - 1 / ((t9q (a / 2) ^ 2 : ℚ) : ℝ)) / (a : ℝ) := by
    rw [hm1_eq, div_le_div_iff_of_pos_right ha_pos]
    have := inv_anti₀ (Real.exp_pos _) hea_hi
    rw [← one_div, ← one_div] at this; linarith
  have hvar_ub : lomaxVarSnd (a : ℝ) (-1) 1 1 1 ≤
      (1 - 1 / ((t9q (a / 2) ^ 2 : ℚ) : ℝ)) / (a : ℝ) +
      ((∑ i ∈ Finset.range 8, ((a ^ i / (i ! : ℚ) / ((i : ℚ) + 1) ^ 2 : ℚ) : ℝ)) /
          ((t8q (a / 2) ^ 2 : ℚ) : ℝ) +
        (1 - (∑ i ∈ Finset.range 8, ((a ^ i / (i ! : ℚ) : ℚ) : ℝ)) /
          ((t9q (a / 2) ^ 2 : ℚ) : ℝ)) / 81) -
      ((1 - 1 / ((t8q (a / 2) ^ 2 : ℚ) : ℝ)) / (a : ℝ)) ^ 2 := by
    have hm1_lb_nn : 0 ≤ (1 - 1 / ((t8q (a / 2) ^ 2 : ℚ) : ℝ)) / (a : ℝ) := by
      norm_num [a, t8q]
    have hsq_ge : ((1 - 1 / ((t8q (a / 2) ^ 2 : ℚ) : ℝ)) / (a : ℝ)) ^ 2 ≤
        (Real.exp (-(a : ℝ)) * lomaxSeries 1 1 (a : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hm1_lb_nn hm1_lo 2
    rw [lomaxVarSnd_def]; simp only [neg_sq, neg_one_mul]; linarith
  have hcov_lo : (1 - ((a : ℝ) + 1) / ((t8q (a / 2) ^ 2 : ℚ) : ℝ)) / (a : ℝ) ≤
      -lomaxCov (a : ℝ) (-1) 1 1 := by
    rw [hcov, neg_div, neg_neg, div_le_div_iff_of_pos_right ha_pos]
    have hinv := inv_anti₀ hea_lo_pos hea_lo
    rw [← one_div, ← one_div] at hinv
    have hmul := mul_le_mul_of_nonneg_left hinv (show (0 : ℝ) ≤ (a : ℝ) + 1 by positivity)
    rw [mul_one_div, mul_one_div] at hmul
    linarith
  have hcov_lo_nn : 0 ≤ (1 - ((a : ℝ) + 1) / ((t8q (a / 2) ^ 2 : ℚ) : ℝ)) / (a : ℝ) := by
    norm_num [a, t8q]
  have hcov_sq_lb : ((1 - ((a : ℝ) + 1) / ((t8q (a / 2) ^ 2 : ℚ) : ℝ)) / (a : ℝ)) ^ 2 ≤
      lomaxCov (a : ℝ) (-1) 1 1 ^ 2 := by
    rw [← neg_sq (lomaxCov (a : ℝ) (-1) 1 1)]
    exact pow_le_pow_left₀ hcov_lo_nn hcov_lo 2
  have hrat : (3146 / 10000 : ℝ) ^ 2 *
      ((1 - 1 / ((t9q (a / 2) ^ 2 : ℚ) : ℝ)) / (a : ℝ) +
        ((∑ i ∈ Finset.range 8, ((a ^ i / (i ! : ℚ) / ((i : ℚ) + 1) ^ 2 : ℚ) : ℝ)) /
            ((t8q (a / 2) ^ 2 : ℚ) : ℝ) +
          (1 - (∑ i ∈ Finset.range 8, ((a ^ i / (i ! : ℚ) : ℚ) : ℝ)) /
            ((t9q (a / 2) ^ 2 : ℚ) : ℝ)) / 81) -
        ((1 - 1 / ((t8q (a / 2) ^ 2 : ℚ) : ℝ)) / (a : ℝ)) ^ 2) <
      ((1 - ((a : ℝ) + 1) / ((t8q (a / 2) ^ 2 : ℚ) : ℝ)) / (a : ℝ)) ^ 2 / (a : ℝ) := by
    norm_num [a, t8q, t9q, Finset.sum_range_succ, Nat.factorial]
  have hv_pos := lomaxVarSnd_pos hp
  have hneg := lomaxRho_neg_of_beta_neg hp (by norm_num)
  have hsq : (3146 / 10000 : ℝ) ^ 2 < lomaxRho (a : ℝ) (-1) 1 1 1 ^ 2 := by
    rw [lomaxRho_sq_eq hp, lt_div_iff₀ (mul_pos ha_pos hv_pos)]
    have hmul1 : (3146 / 10000 : ℝ) ^ 2 * lomaxVarSnd (a : ℝ) (-1) 1 1 1 <
        ((1 - ((a : ℝ) + 1) / ((t8q (a / 2) ^ 2 : ℚ) : ℝ)) / (a : ℝ)) ^ 2 / (a : ℝ) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hvar_ub (by norm_num)) hrat
    have hmul2 : (3146 / 10000 : ℝ) ^ 2 * ((a : ℝ) * lomaxVarSnd (a : ℝ) (-1) 1 1 1) <
        ((1 - ((a : ℝ) + 1) / ((t8q (a / 2) ^ 2 : ℚ) : ℝ)) / (a : ℝ)) ^ 2 := by
      convert (lt_div_iff₀ ha_pos).mp hmul1 using 1; ring
    exact hmul2.trans_le hcov_sq_lb
  have hlt_abs : (3146 / 10000 : ℝ) < |lomaxRho (a : ℝ) (-1) 1 1 1| :=
    (sq_lt_sq₀ (by norm_num) (abs_nonneg (lomaxRho (a : ℝ) (-1) 1 1 1))).mp (by rwa [sq_abs])
  have hres : lomaxRho (a : ℝ) (-1) 1 1 1 < -(3146 / 10000) := by
    rwa [abs_of_neg hneg, lt_neg] at hlt_abs
  rwa [ha_eq] at hres

/-- Lifted Case IV (`β' = -1, γ' = 1`) bounds: `-(315 / 1000) < pearsonCorr < 0`
(`main.tex:919`, Table 2). -/
theorem IsLomaxPseudoPoisson.pearsonCorr_caseIV_neg_bounds
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X₁ X₂ : Ω → ℕ} {α' δ' : ℝ}
    (hlaw : IsLomaxPseudoPoisson P X₁ X₂ α' (-1) 1 δ' 1) (hα : 0 < α') (hδ : 1 ≤ δ') :
    -(315 / 1000) < pearsonCorr (fun ω ↦ (X₁ ω : ℝ)) (fun ω ↦ (X₂ ω : ℝ)) P ∧
      pearsonCorr (fun ω ↦ (X₁ ω : ℝ)) (fun ω ↦ (X₂ ω : ℝ)) P < 0 := by
  have hp : IsLomaxParams α' (-1) 1 δ' 1 := by
    rw [isLomaxParams_iff]; refine ⟨hα, one_pos, one_pos, by norm_num, by linarith, by linarith⟩
  rw [hlaw.pearsonCorr_eq hp]; exact lomaxRho_caseIV_neg_bounds hα hδ

end Papers.arxiv_2511_14741

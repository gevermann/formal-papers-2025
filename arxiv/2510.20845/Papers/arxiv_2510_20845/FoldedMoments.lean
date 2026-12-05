module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Arnold Bruna, "Schur-Convex
   Curvature on Dihedral Exponential Families and the Golden-Ratio Stationary Point",
   arXiv:2510.20845 (v1), https://arxiv.org/abs/2510.20845. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20845.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Folded Exponential Family Moments and Golden-Ratio Reduction

Formalizes the folded exponential family `x_r(q) = q^r / S_0(q)` on `{1, ..., N}`, folded sums
`S_k(q)`, folded moments `I_k(q)`, variance `Var(q) = I_2(q) - I_1(q)^2`, exponential-family
derivatives with respect to `θ = ln q`, Fibonacci power reduction at `q_⋆ = φ^(-2) = (3 - √5)/2`,
quadratic-field arithmetic in `ℚ(q_⋆) = ℚ(√5)`, three-cycle proportionality (Lemma A.1), and
exact closed-form evaluations at `N = 12` (Sections 2 and 5, Appendices A–D and G).
`foldedSum_three_eq` implements the repaired Eq. (17) (`eq:S3-closed`) from `Errata.lean`.
-/

public section

namespace Papers.arxiv_2510_20845

open scoped Real

/-! ### Folded Sums, Weights, Moments, and Variance -/

@[simp]
lemma foldedSum_zero_def (N : ℕ) (q : ℝ) :
    foldedSum N 0 q = ∑ s ∈ Finset.Icc 1 N, q ^ s := by
  simp [foldedSum_def]

lemma foldedSum_zero_pos {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq : 0 < q) :
    0 < foldedSum N 0 q := by
  rw [foldedSum_zero_def]
  exact Finset.sum_pos (fun s _ ↦ pow_pos hq s) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩

lemma foldedSum_zero_ne_zero {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq : 0 < q) :
    foldedSum N 0 q ≠ 0 :=
  (foldedSum_zero_pos hN hq).ne'

lemma foldedSum_pos {N : ℕ} (hN : 1 ≤ N) (k : ℕ) {q : ℝ} (hq : 0 < q) :
    0 < foldedSum N k q := by
  rw [foldedSum_def]
  refine Finset.sum_pos (fun s hs ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hs).1
  exact mul_pos (pow_pos (zero_lt_one.trans_le hs1) k) (pow_pos hq s)

lemma foldedWeight_nonneg (N : ℕ) {q : ℝ} (hq : 0 ≤ q) (r : ℕ) :
    0 ≤ foldedWeight N q r := by
  rw [foldedWeight_def]
  refine div_nonneg (pow_nonneg hq r) ?_
  rw [foldedSum_zero_def]
  exact Finset.sum_nonneg fun s _ ↦ pow_nonneg hq s

lemma sum_foldedWeight_eq_one {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq : 0 < q) :
    ∑ r ∈ Finset.Icc 1 N, foldedWeight N q r = 1 := by
  simp only [foldedWeight_def, div_eq_mul_inv, ← Finset.sum_mul, ← foldedSum_zero_def]
  exact mul_inv_cancel₀ (foldedSum_zero_ne_zero hN hq)

@[simp]
lemma foldedMoment_zero_eq_one {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq : 0 < q) :
    foldedMoment N 0 q = 1 := by
  rw [foldedMoment_def]
  exact div_self (foldedSum_zero_ne_zero hN hq)

lemma foldedMoment_one_pos {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq : 0 < q) :
    0 < foldedMoment N 1 q := by
  rw [foldedMoment_def]
  exact div_pos (foldedSum_pos hN 1 hq) (foldedSum_zero_pos hN hq)

/-- Simplex-expectation representation `I_k(q) = ∑_{r=1}^N r^k x_r(q)`. -/
theorem foldedMoment_eq_sum_foldedWeight (N k : ℕ) (q : ℝ) :
    foldedMoment N k q = ∑ r ∈ Finset.Icc 1 N, (r : ℝ) ^ k * foldedWeight N q r := by
  simp only [foldedMoment_def, foldedSum_def, foldedWeight_def, Finset.sum_div, mul_div_assoc]

/-- Simplex-variance representation `Var(q) = ∑_{r=1}^N (r - I_1(q))^2 x_r(q)`. -/
theorem foldedVariance_eq_sum_foldedWeight_sq {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq : 0 < q) :
    foldedVariance N q =
      ∑ r ∈ Finset.Icc 1 N, ((r : ℝ) - foldedMoment N 1 q) ^ 2 * foldedWeight N q r := by
  have hexp : ∀ r : ℕ, ((r : ℝ) - foldedMoment N 1 q) ^ 2 * foldedWeight N q r =
      (r : ℝ) ^ 2 * foldedWeight N q r -
        2 * foldedMoment N 1 q * ((r : ℝ) * foldedWeight N q r) +
        (foldedMoment N 1 q) ^ 2 * foldedWeight N q r := fun r ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : ∑ r ∈ Finset.Icc 1 N, (r : ℝ) * foldedWeight N q r = foldedMoment N 1 q := by
    simpa only [pow_one] using (foldedMoment_eq_sum_foldedWeight N 1 q).symm
  rw [← foldedMoment_eq_sum_foldedWeight N 2 q, h1, sum_foldedWeight_eq_one hN hq,
    foldedVariance_def]
  ring

/-! ### Closed-Form Finite Sums `S_0, S_1, S_2, S_3` -/

private lemma foldedSum_succ (n k : ℕ) (q : ℝ) :
    foldedSum (n + 1) k q = foldedSum n k q + ((n + 1 : ℕ) : ℝ) ^ k * q ^ (n + 1) := by
  simp only [foldedSum_def, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]

/-- Closed form for `S_0(q) = ∑_{s=1}^N q^s` when `q ≠ 1`. -/
theorem foldedSum_zero_eq (N : ℕ) {q : ℝ} (hq : q ≠ 1) :
    foldedSum N 0 q = q * (1 - q ^ N) / (1 - q) := by
  rw [eq_div_iff (sub_ne_zero.mpr hq.symm)]
  induction N with
  | zero => simp [foldedSum_def]
  | succ n ih => rw [foldedSum_succ, add_mul, ih]; push_cast; ring

/-- Closed form for `S_1(q) = ∑_{s=1}^N s q^s` when `q ≠ 1`. -/
theorem foldedSum_one_eq (N : ℕ) {q : ℝ} (hq : q ≠ 1) :
    foldedSum N 1 q = q * (1 - ((N : ℝ) + 1) * q ^ N + (N : ℝ) * q ^ (N + 1)) / (1 - q) ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr hq.symm))]
  induction N with
  | zero => simp [foldedSum_def]
  | succ n ih => rw [foldedSum_succ, add_mul, ih]; push_cast; ring

/-- Closed form for `S_2(q) = ∑_{s=1}^N s^2 q^s` when `q ≠ 1`. -/
theorem foldedSum_two_eq (N : ℕ) {q : ℝ} (hq : q ≠ 1) :
    foldedSum N 2 q =
      q * (1 + q - ((N : ℝ) + 1) ^ 2 * q ^ N + (2 * (N : ℝ) ^ 2 + 2 * (N : ℝ) - 1) * q ^ (N + 1) -
        (N : ℝ) ^ 2 * q ^ (N + 2)) / (1 - q) ^ 3 := by
  rw [eq_div_iff (pow_ne_zero 3 (sub_ne_zero.mpr hq.symm))]
  induction N with
  | zero => simp [foldedSum_def]
  | succ n ih => rw [foldedSum_succ, add_mul, ih]; push_cast; ring

/-- Closed form for `S_3(q) = ∑_{s=1}^N s^3 q^s` when `q ≠ 1`
(repaired Eq. (17), `eq:S3-closed`). -/
theorem foldedSum_three_eq (N : ℕ) {q : ℝ} (hq : q ≠ 1) :
    foldedSum N 3 q =
      q * (1 + 4 * q + q ^ 2 - ((N : ℝ) + 1) ^ 3 * q ^ N +
        (3 * (N : ℝ) ^ 3 + 6 * (N : ℝ) ^ 2 - 4) * q ^ (N + 1) -
        (3 * (N : ℝ) ^ 3 + 3 * (N : ℝ) ^ 2 - 3 * (N : ℝ) + 1) * q ^ (N + 2) +
        (N : ℝ) ^ 3 * q ^ (N + 3)) / (1 - q) ^ 4 := by
  rw [eq_div_iff (pow_ne_zero 4 (sub_ne_zero.mpr hq.symm))]
  induction N with
  | zero =>
    simp only [foldedSum_def, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, zero_mul,
      Nat.cast_zero, zero_add, one_pow, one_mul, pow_zero]
    ring
  | succ n ih => rw [foldedSum_succ, add_mul, ih]; push_cast; ring

/-! ### Exponential-Family Derivatives and Variance Positivity -/

lemma hasDerivAt_foldedSum_exp (N k : ℕ) (θ : ℝ) :
    HasDerivAt (fun t ↦ foldedSum N k (Real.exp t)) (foldedSum N (k + 1) (Real.exp θ)) θ := by
  simp_rw [foldedSum_def]
  convert HasDerivAt.fun_sum (u := Finset.Icc 1 N) fun s _ ↦
    ((Real.hasDerivAt_exp ((s : ℝ) * θ)).comp θ
      ((hasDerivAt_id θ).const_mul (s : ℝ))).const_mul ((s : ℝ) ^ k) using 1
  · ext t; exact Finset.sum_congr rfl fun s _ ↦ by rw [← Real.exp_nat_mul]; rfl
  · exact Finset.sum_congr rfl fun s _ ↦ by rw [← Real.exp_nat_mul, pow_succ]; ring

lemma deriv_foldedSum_exp (N k : ℕ) (θ : ℝ) :
    deriv (fun t ↦ foldedSum N k (Real.exp t)) θ = foldedSum N (k + 1) (Real.exp θ) :=
  (hasDerivAt_foldedSum_exp N k θ).deriv

lemma hasDerivAt_foldedMoment_exp {N : ℕ} (hN : 1 ≤ N) (k : ℕ) (θ : ℝ) :
    HasDerivAt (fun t ↦ foldedMoment N k (Real.exp t))
      (foldedMoment N (k + 1) (Real.exp θ) -
        foldedMoment N 1 (Real.exp θ) * foldedMoment N k (Real.exp θ)) θ := by
  have hS0 : foldedSum N 0 (Real.exp θ) ≠ 0 := foldedSum_zero_ne_zero hN (Real.exp_pos θ)
  simp_rw [foldedMoment_def]
  refine (HasDerivAt.div (hasDerivAt_foldedSum_exp N k θ)
    (hasDerivAt_foldedSum_exp N 0 θ) hS0).congr_deriv ?_
  field_simp [hS0]

/-- Exponential-family derivative identity `I_1'(θ) = I_2(e^θ) - I_1(e^θ)^2 = Var(e^θ)`. -/
theorem deriv_foldedMoment_one_exp {N : ℕ} (hN : 1 ≤ N) (θ : ℝ) :
    deriv (fun t ↦ foldedMoment N 1 (Real.exp t)) θ = foldedVariance N (Real.exp θ) := by
  rw [(hasDerivAt_foldedMoment_exp hN 1 θ).deriv, foldedVariance_def, sq]

/-- Exponential-family derivative identity `I_2'(θ) = I_3(e^θ) - I_1(e^θ) I_2(e^θ)`. -/
theorem deriv_foldedMoment_two_exp {N : ℕ} (hN : 1 ≤ N) (θ : ℝ) :
    deriv (fun t ↦ foldedMoment N 2 (Real.exp t)) θ =
      foldedMoment N 3 (Real.exp θ) -
        foldedMoment N 1 (Real.exp θ) * foldedMoment N 2 (Real.exp θ) :=
  (hasDerivAt_foldedMoment_exp hN 2 θ).deriv

/-- Exponential-family derivative identity `I_3'(θ) = I_4(e^θ) - I_1(e^θ) I_3(e^θ)`. -/
theorem deriv_foldedMoment_three_exp {N : ℕ} (hN : 1 ≤ N) (θ : ℝ) :
    deriv (fun t ↦ foldedMoment N 3 (Real.exp t)) θ =
      foldedMoment N 4 (Real.exp θ) -
        foldedMoment N 1 (Real.exp θ) * foldedMoment N 3 (Real.exp θ) :=
  (hasDerivAt_foldedMoment_exp hN 3 θ).deriv

/-- Double-sum identity `Var(q) = (∑_{r,s} q^r q^s (r - s)^2) / (2 S_0(q)^2)`. -/
theorem foldedVariance_eq_double_sum {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq : 0 < q) :
    foldedVariance N q =
      (∑ r ∈ Finset.Icc 1 N, ∑ s ∈ Finset.Icc 1 N,
        q ^ r * q ^ s * ((r : ℝ) - (s : ℝ)) ^ 2) / (2 * (foldedSum N 0 q) ^ 2) := by
  have hS0 : foldedSum N 0 q ≠ 0 := foldedSum_zero_ne_zero hN hq
  have hsum :
      (∑ r ∈ Finset.Icc 1 N, ∑ s ∈ Finset.Icc 1 N,
        q ^ r * q ^ s * ((r : ℝ) - (s : ℝ)) ^ 2) =
        2 * (foldedSum N 0 q * foldedSum N 2 q - (foldedSum N 1 q) ^ 2) := by
    have hexp :
        ∀ r s : ℕ, q ^ r * q ^ s * ((r : ℝ) - (s : ℝ)) ^ 2 =
          ((r : ℝ) ^ 2 * q ^ r) * q ^ s + q ^ r * ((s : ℝ) ^ 2 * q ^ s) -
            2 * ((r : ℝ) * q ^ r) * ((s : ℝ) * q ^ s) := fun r s ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, foldedSum_def, pow_zero, one_mul, pow_one]
    ring
  rw [hsum, foldedVariance_def, foldedMoment_def, foldedMoment_def]
  field_simp [hS0]

/-- The folded variance `Var(q) = I_2(q) - I_1(q)^2` is strictly positive for `N ≥ 2` and
`q > 0`. -/
theorem foldedVariance_pos {N : ℕ} (hN : 2 ≤ N) {q : ℝ} (hq : 0 < q) :
    0 < foldedVariance N q := by
  have hN1 : 1 ≤ N := by omega
  rw [foldedVariance_eq_double_sum hN1 hq]
  refine div_pos ?_ (mul_pos two_pos (sq_pos_of_pos (foldedSum_zero_pos hN1 hq)))
  refine Finset.sum_pos' (fun r _ ↦ Finset.sum_nonneg fun s _ ↦ ?_) ?_
  · exact mul_nonneg (mul_nonneg (pow_nonneg hq.le r) (pow_nonneg hq.le s)) (sq_nonneg _)
  · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩, Finset.sum_pos' (fun s _ ↦ ?_) ?_⟩
    · exact mul_nonneg (mul_nonneg (pow_nonneg hq.le 1) (pow_nonneg hq.le s)) (sq_nonneg _)
    · refine ⟨2, Finset.mem_Icc.mpr ⟨by omega, hN⟩, ?_⟩
      exact mul_pos (mul_pos (pow_pos hq 1) (pow_pos hq 2)) (by norm_num)

/-- For `N ≥ 2`, the folded mean `θ ↦ I_1(exp θ)` is strictly increasing on `ℝ`. -/
theorem strictMono_foldedMoment_one_exp {N : ℕ} (hN : 2 ≤ N) :
    StrictMono (fun θ ↦ foldedMoment N 1 (Real.exp θ)) := by
  refine strictMono_of_deriv_pos fun θ ↦ ?_
  rw [deriv_foldedMoment_one_exp (by omega)]
  exact foldedVariance_pos hN (Real.exp_pos θ)

/-! ### Golden-Ratio Lock-In Parameter and Fibonacci Power Reduction -/

/-- Exact radical form `q_⋆ = (3 - √5) / 2`. -/
theorem goldenLockIn_eq_sub_sqrt_five :
    goldenLockIn = (3 - Real.sqrt 5) / 2 := by
  rw [goldenLockIn_def, zpow_neg, zpow_two, ← sq, Real.goldenRatio_sq, Real.goldenRatio]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hden : (1 + Real.sqrt 5) / 2 + 1 ≠ 0 := by
    have : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  field_simp [hden]
  nlinarith [h5]

theorem goldenLockIn_pos : 0 < goldenLockIn := by
  rw [goldenLockIn_eq_sub_sqrt_five]
  have h5 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt'] <;> norm_num
  linarith

theorem goldenLockIn_lt_one : goldenLockIn < 1 := by
  rw [goldenLockIn_eq_sub_sqrt_five]
  have h5 : 1 < Real.sqrt 5 := by rw [Real.lt_sqrt] <;> norm_num
  linarith

theorem goldenLockIn_ne_one : goldenLockIn ≠ 1 :=
  goldenLockIn_lt_one.ne

theorem thetaStar_neg : thetaStar < 0 := by
  rw [thetaStar_def]
  exact Real.log_neg goldenLockIn_pos goldenLockIn_lt_one

@[simp]
theorem exp_thetaStar_eq : Real.exp thetaStar = goldenLockIn := by
  rw [thetaStar_def]
  exact Real.exp_log goldenLockIn_pos

/-- Minimal polynomial `q_⋆^2 - 3 q_⋆ + 1 = 0` of `q_⋆ = φ^(-2)`. -/
theorem goldenLockIn_sq_sub_three_mul_add_one :
    goldenLockIn ^ 2 - 3 * goldenLockIn + 1 = 0 := by
  rw [goldenLockIn_eq_sub_sqrt_five]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ring_nf
  linarith

/-- Recurrence `q_⋆^(m + 2) = 3 q_⋆^(m + 1) - q_⋆^m` for `m ≥ 0`. -/
theorem goldenLockIn_pow_add_two (m : ℕ) :
    goldenLockIn ^ (m + 2) = 3 * goldenLockIn ^ (m + 1) - goldenLockIn ^ m := by
  have h : goldenLockIn ^ (m + 2) - 3 * goldenLockIn ^ (m + 1) + goldenLockIn ^ m =
      goldenLockIn ^ m * (goldenLockIn ^ 2 - 3 * goldenLockIn + 1) := by ring
  rw [goldenLockIn_sq_sub_three_mul_add_one, mul_zero] at h
  linarith

lemma fibEvenCoeff_add_two (m : ℕ) :
    fibEvenCoeff (m + 2) = 3 * fibEvenCoeff (m + 1) - fibEvenCoeff m := by
  simp only [fibEvenCoeff_def, show 2 * (m + 2) = 2 * m + 4 by omega,
    show 2 * (m + 1) = 2 * m + 2 by omega]
  have hf1 : Nat.fib (2 * m + 4) = Nat.fib (2 * m + 2) + Nat.fib (2 * m + 3) := Nat.fib_add_two
  have hf2 : Nat.fib (2 * m + 3) = Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) := Nat.fib_add_two
  have hf3 : Nat.fib (2 * m + 2) = Nat.fib (2 * m) + Nat.fib (2 * m + 1) := Nat.fib_add_two
  omega

lemma fibShiftCoeff_add_two (m : ℕ) :
    fibShiftCoeff (m + 2) = 3 * fibShiftCoeff (m + 1) - fibShiftCoeff m := by
  cases m with
  | zero => simp [fibShiftCoeff_def, Nat.fib_two]
  | succ k =>
    simp only [fibShiftCoeff_def, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      show 2 * (k + 1 + 2) - 2 = 2 * k + 4 by omega,
      show 2 * (k + 1 + 1) - 2 = 2 * k + 2 by omega, show 2 * (k + 1) - 2 = 2 * k by omega]
    have hf1 : Nat.fib (2 * k + 4) = Nat.fib (2 * k + 2) + Nat.fib (2 * k + 3) := Nat.fib_add_two
    have hf2 : Nat.fib (2 * k + 3) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) := Nat.fib_add_two
    have hf3 : Nat.fib (2 * k + 2) = Nat.fib (2 * k) + Nat.fib (2 * k + 1) := Nat.fib_add_two
    omega

/-- **Fibonacci reduction (Lemma D.1)**: for every `m ≥ 0`,
`q_⋆^m = F_{2m} q_⋆ - F_{2m-2}` (with `b_0 = 1`). -/
theorem goldenLockIn_pow_eq_fib (m : ℕ) :
    goldenLockIn ^ m = (fibEvenCoeff m : ℝ) * goldenLockIn + (fibShiftCoeff m : ℝ) := by
  induction m using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [fibEvenCoeff_def, fibShiftCoeff_def]
    | 1 => simp [fibEvenCoeff_def, fibShiftCoeff_def]
    | k + 2 =>
      rw [goldenLockIn_pow_add_two, ih (k + 1) (by omega), ih k (by omega),
        fibEvenCoeff_add_two, fibShiftCoeff_add_two]
      push_cast; ring

/-- Exact Fibonacci reduction table at `q_⋆ = φ^(-2)` for `m = 0, ..., 12` (Table 1). -/
theorem goldenLockIn_pow_table_twelve :
    goldenLockIn ^ 0 = 1 ∧
    goldenLockIn ^ 1 = goldenLockIn ∧
    goldenLockIn ^ 2 = 3 * goldenLockIn - 1 ∧
    goldenLockIn ^ 3 = 8 * goldenLockIn - 3 ∧
    goldenLockIn ^ 4 = 21 * goldenLockIn - 8 ∧
    goldenLockIn ^ 5 = 55 * goldenLockIn - 21 ∧
    goldenLockIn ^ 6 = 144 * goldenLockIn - 55 ∧
    goldenLockIn ^ 7 = 377 * goldenLockIn - 144 ∧
    goldenLockIn ^ 8 = 987 * goldenLockIn - 377 ∧
    goldenLockIn ^ 9 = 2584 * goldenLockIn - 987 ∧
    goldenLockIn ^ 10 = 6765 * goldenLockIn - 2584 ∧
    goldenLockIn ^ 11 = 17711 * goldenLockIn - 6765 ∧
    goldenLockIn ^ 12 = 46368 * goldenLockIn - 17711 := by
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [goldenLockIn_pow_eq_fib]
    norm_num [fibEvenCoeff_def, fibShiftCoeff_def, Nat.fib_add_two]
    rw [sub_eq_add_neg]

/-! ### Quadratic-Field Reduction in `ℚ(q_⋆) = ℚ(√5)` and Three-Cycle Proportionality -/

/-- Fibonacci linear expansion of `S_k(q_⋆)` in `ℤ[q_⋆]` for arbitrary `N, k`. -/
theorem foldedSum_at_goldenLockIn_eq_fib (N k : ℕ) :
    foldedSum N k goldenLockIn =
      ((∑ s ∈ Finset.Icc 1 N, (s : ℤ) ^ k * fibEvenCoeff s : ℤ) : ℝ) * goldenLockIn +
        ((∑ s ∈ Finset.Icc 1 N, (s : ℤ) ^ k * fibShiftCoeff s : ℤ) : ℝ) := by
  simp only [foldedSum_def, goldenLockIn_pow_eq_fib, mul_add, ← mul_assoc, Finset.sum_add_distrib,
    ← Finset.sum_mul, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast]

/-- Partition of `S_k(q)` for `N = 3M` into `M` consecutive three-element blocks. -/
theorem foldedSum_mod_three_partition (M k : ℕ) (q : ℝ) :
    foldedSum (3 * M) k q =
      ∑ m ∈ Finset.range M,
        (((3 * m + 1 : ℕ) : ℝ) ^ k * q ^ (3 * m + 1) +
          ((3 * m + 2 : ℕ) : ℝ) ^ k * q ^ (3 * m + 2) +
          ((3 * m + 3 : ℕ) : ℝ) ^ k * q ^ (3 * m + 3)) := by
  induction M with
  | zero => simp [foldedSum_def]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, foldedSum_def,
      show 3 * (m + 1) = (3 * m + 2) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
      show 3 * m + 2 = (3 * m + 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), ← foldedSum_def]
    ring

/-- Multiplicative inverse in `ℚ(q_⋆)` using the minimal polynomial `q_⋆^2 - 3 q_⋆ + 1 = 0`. -/
theorem quadField_inv_exists (a b : ℚ) (hab : (a : ℝ) * goldenLockIn + (b : ℝ) ≠ 0) :
    ∃ c d : ℚ, ((a : ℝ) * goldenLockIn + (b : ℝ))⁻¹ = (c : ℝ) * goldenLockIn + (d : ℝ) := by
  let den : ℚ := a ^ 2 + 3 * a * b + b ^ 2
  have hcast : (den : ℝ) = (a : ℝ) ^ 2 + 3 * (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 := by simp [den]
  have hden : (den : ℝ) ≠ 0 := by
    intro h0
    have hq : goldenLockIn = (3 - Real.sqrt 5) / 2 := goldenLockIn_eq_sub_sqrt_five
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hprod : ((3 * (a : ℝ) + 2 * (b : ℝ)) - (a : ℝ) * Real.sqrt 5) *
        ((3 * (a : ℝ) + 2 * (b : ℝ)) + (a : ℝ) * Real.sqrt 5) = 0 := by nlinarith [h0, hcast, h5]
    have hfac1 : (3 * (a : ℝ) + 2 * (b : ℝ)) - (a : ℝ) * Real.sqrt 5 ≠ 0 := fun h1 ↦
      hab (by rw [hq]; linarith)
    have hfac2 : (3 * (a : ℝ) + 2 * (b : ℝ)) + (a : ℝ) * Real.sqrt 5 = 0 :=
      (mul_eq_zero.mp hprod).resolve_left hfac1
    have ha : a ≠ 0 := by
      intro ha0; subst ha0
      simp only [Rat.cast_zero, mul_zero, zero_add] at hfac2
      exact hab (by simp [show (b : ℝ) = 0 by linarith])
    refine (Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 5)) ⟨-(3 * a + 2 * b) / a, ?_⟩
    push_cast; rw [div_eq_iff (Rat.cast_ne_zero.mpr ha)]; linarith
  refine ⟨-a / den, (3 * a + b) / den, ?_⟩
  rw [inv_eq_iff_eq_inv]; symm; rw [inv_eq_iff_eq_inv]; symm
  push_cast; field_simp [hden]
  linear_combination (a : ℝ) ^ 2 * goldenLockIn_sq_sub_three_mul_add_one + hcast

private lemma quadField_mul_closed (a₁ b₁ a₂ b₂ : ℚ) :
    ∃ a₃ b₃ : ℚ,
      ((a₁ : ℝ) * goldenLockIn + (b₁ : ℝ)) * ((a₂ : ℝ) * goldenLockIn + (b₂ : ℝ)) =
        (a₃ : ℝ) * goldenLockIn + (b₃ : ℝ) := by
  refine ⟨a₁ * b₂ + b₁ * a₂ + 3 * a₁ * a₂, b₁ * b₂ - a₁ * a₂, ?_⟩
  push_cast
  linear_combination (a₁ : ℝ) * (a₂ : ℝ) * goldenLockIn_sq_sub_three_mul_add_one

/-- Closure of folded moments `I_k(q_⋆)` in `ℚ(q_⋆)` (Appendix D.2). -/
theorem foldedMoment_at_goldenLockIn_mem_quadField {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    ∃ a b : ℚ, foldedMoment N k goldenLockIn = (a : ℝ) * goldenLockIn + (b : ℝ) := by
  let ak : ℚ := ((∑ s ∈ Finset.Icc 1 N, (s : ℤ) ^ k * fibEvenCoeff s : ℤ) : ℚ)
  let bk : ℚ := ((∑ s ∈ Finset.Icc 1 N, (s : ℤ) ^ k * fibShiftCoeff s : ℤ) : ℚ)
  let a0 : ℚ := ((∑ s ∈ Finset.Icc 1 N, (s : ℤ) ^ 0 * fibEvenCoeff s : ℤ) : ℚ)
  let b0 : ℚ := ((∑ s ∈ Finset.Icc 1 N, (s : ℤ) ^ 0 * fibShiftCoeff s : ℤ) : ℚ)
  have hSk : foldedSum N k goldenLockIn = (ak : ℝ) * goldenLockIn + (bk : ℝ) := by
    simpa [ak, bk] using foldedSum_at_goldenLockIn_eq_fib N k
  have hS0 : foldedSum N 0 goldenLockIn = (a0 : ℝ) * goldenLockIn + (b0 : ℝ) := by
    simpa [a0, b0] using foldedSum_at_goldenLockIn_eq_fib N 0
  have hS0_ne : (a0 : ℝ) * goldenLockIn + (b0 : ℝ) ≠ 0 := by
    rw [← hS0]; exact foldedSum_zero_ne_zero hN goldenLockIn_pos
  obtain ⟨c0, d0, hinv⟩ := quadField_inv_exists a0 b0 hS0_ne
  obtain ⟨a, b, hmul⟩ := quadField_mul_closed ak bk c0 d0
  exact ⟨a, b, by rw [foldedMoment_def, div_eq_mul_inv, hSk, hS0, hinv, hmul]⟩

/-- Closure of folded moments `I_k(q_⋆)` in `ℚ(√5)` (Appendix D.2). -/
theorem foldedMoment_at_goldenLockIn_mem_sqrtFive {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    ∃ u v : ℚ, foldedMoment N k goldenLockIn = (u : ℝ) + (v : ℝ) * Real.sqrt 5 := by
  obtain ⟨a, b, hab⟩ := foldedMoment_at_goldenLockIn_mem_quadField hN k
  refine ⟨3 * a / 2 + b, -a / 2, ?_⟩
  rw [hab, goldenLockIn_eq_sub_sqrt_five]
  push_cast
  ring

/-- Rationality of `Λ(N)` in `ℚ(√5)` for every `N ≥ 2` (Lemma A.1). -/
theorem threeCycleLambda_mem_quadField {N : ℕ} (hN : 2 ≤ N) :
    ∃ u v : ℚ, threeCycleLambda N = (u : ℝ) + (v : ℝ) * Real.sqrt 5 := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨a1, b1, hI1⟩ := foldedMoment_at_goldenLockIn_mem_quadField hN1 1
  obtain ⟨a2, b2, hI2⟩ := foldedMoment_at_goldenLockIn_mem_quadField hN1 2
  obtain ⟨a3, b3, hI3⟩ := foldedMoment_at_goldenLockIn_mem_quadField hN1 3
  obtain ⟨p11, q11, h11⟩ := quadField_mul_closed a1 b1 a1 b1
  obtain ⟨p12, q12, h12⟩ := quadField_mul_closed a1 b1 a2 b2
  have hd1 : deriv (fun θ ↦ foldedMoment N 1 (Real.exp θ)) thetaStar =
      ((a2 - p11 : ℚ) : ℝ) * goldenLockIn + ((b2 - q11 : ℚ) : ℝ) := by
    rw [deriv_foldedMoment_one_exp hN1, exp_thetaStar_eq, foldedVariance_def, sq, hI2, hI1, h11]
    push_cast; ring
  have hd2 : deriv (fun θ ↦ foldedMoment N 2 (Real.exp θ)) thetaStar =
      ((a3 - p12 : ℚ) : ℝ) * goldenLockIn + ((b3 - q12 : ℚ) : ℝ) := by
    rw [deriv_foldedMoment_two_exp hN1, exp_thetaStar_eq, hI3, hI1, hI2, h12]
    push_cast; ring
  have hd1_ne : ((a2 - p11 : ℚ) : ℝ) * goldenLockIn + ((b2 - q11 : ℚ) : ℝ) ≠ 0 := by
    rw [← hd1, deriv_foldedMoment_one_exp hN1, exp_thetaStar_eq]
    exact (foldedVariance_pos hN goldenLockIn_pos).ne'
  obtain ⟨c, d, hinv⟩ := quadField_inv_exists (a2 - p11) (b2 - q11) hd1_ne
  obtain ⟨a, b, hmul⟩ := quadField_mul_closed (a3 - p12) (b3 - q12) c d
  refine ⟨(3 * a + 2 * b) / 2, -a / 2, ?_⟩
  rw [threeCycleLambda_def, div_eq_mul_inv, hd2, hd1, hinv, hmul, goldenLockIn_eq_sub_sqrt_five]
  push_cast; ring

/-- **Three-cycle proportionality (Lemma A.1)**: for `N ≥ 2` (in particular whenever `3 ∣ N` and
`N ≥ 3`), `I_2'(θ_⋆) = Λ(N) I_1'(θ_⋆)`. -/
theorem three_cycle_proportionality {N : ℕ} (hN : 2 ≤ N) :
    deriv (fun θ ↦ foldedMoment N 2 (Real.exp θ)) thetaStar =
      threeCycleLambda N * deriv (fun θ ↦ foldedMoment N 1 (Real.exp θ)) thetaStar := by
  have hpos : deriv (fun θ ↦ foldedMoment N 1 (Real.exp θ)) thetaStar ≠ 0 := by
    rw [deriv_foldedMoment_one_exp (by omega), exp_thetaStar_eq]
    exact (foldedVariance_pos hN goldenLockIn_pos).ne'
  rw [threeCycleLambda_def, div_mul_cancel₀ _ hpos]

/-- **Three-cycle proportionality (Lemma A.1, `lem:three-cycle`)**: for `N ≡ 0 (mod 3)` with
`N ≥ 3`, there exists `Λ ∈ ℚ(√5)` such that `I_2'(θ_⋆) = Λ I_1'(θ_⋆)`. -/
theorem three_cycle_proportionality_of_dvd {N : ℕ} (hN3 : 3 ∣ N) (hN : 3 ≤ N) :
    ∃ Λ : ℝ, (∃ u v : ℚ, Λ = (u : ℝ) + (v : ℝ) * Real.sqrt 5) ∧
      deriv (fun θ ↦ foldedMoment N 2 (Real.exp θ)) thetaStar =
        Λ * deriv (fun θ ↦ foldedMoment N 1 (Real.exp θ)) thetaStar := by
  obtain ⟨M, rfl⟩ := hN3
  exact ⟨threeCycleLambda (3 * M), threeCycleLambda_mem_quadField (by omega),
    three_cycle_proportionality (by omega)⟩

/-! ### Exact `N = 12` Evaluations and Numerical Bounds -/

/-- Exact folded sums `S_0, S_1, S_2, S_3` at `N = 12` and `q_⋆ = φ^(-2)` in both the
`{1, √5}` and `{1, q_⋆}` bases (`main.tex:628–641`, Eq. (21) `eq:D12-Sk-at-qstar`). -/
theorem foldedSum_twelve_at_goldenLockIn :
    (foldedSum 12 0 goldenLockIn = 83880 - 37512 * Real.sqrt 5 ∧
      foldedSum 12 0 goldenLockIn = -28656 + 75024 * goldenLockIn) ∧
    (foldedSum 12 1 goldenLockIn = 954726 - 426966 * Real.sqrt 5 ∧
      foldedSum 12 1 goldenLockIn = -326172 + 853932 * goldenLockIn) ∧
    (foldedSum 12 2 goldenLockIn = 10950528 - 4897224 * Real.sqrt 5 ∧
      foldedSum 12 2 goldenLockIn = -3741144 + 9794448 * goldenLockIn) ∧
    (foldedSum 12 3 goldenLockIn = 126360432 - 56510100 * Real.sqrt 5 ∧
      foldedSum 12 3 goldenLockIn = -43169868 + 113020200 * goldenLockIn) := by
  obtain ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := goldenLockIn_pow_table_twelve
  have hIcc : Finset.Icc 1 12 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals
    simp only [foldedSum_def, hIcc, Finset.mem_insert, Finset.mem_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, goldenLockIn_eq_sub_sqrt_five]
    norm_num; ring

/-- Exact folded moments `I_1, I_2, I_3` at `N = 12` and `q_⋆ = φ^(-2)` in both the
`{1, √5}` and `{1, q_⋆}` bases (`main.tex:648–656`, Eq. (22) `eq:D12-I123`). -/
theorem foldedMoment_twelve_at_goldenLockIn :
    (foldedMoment 12 1 goldenLockIn = 13 / 2 - 131 / 60 * Real.sqrt 5 ∧
      foldedMoment 12 1 goldenLockIn = -1 / 20 + 131 / 30 * goldenLockIn) ∧
    (foldedMoment 12 2 goldenLockIn = 805 / 12 - 1703 / 60 * Real.sqrt 5 ∧
      foldedMoment 12 2 goldenLockIn = -271 / 15 + 1703 / 30 * goldenLockIn) ∧
    (foldedMoment 12 3 goldenLockIn = 6071 / 8 - 13373 / 40 * Real.sqrt 5 ∧
      foldedMoment 12 3 goldenLockIn = -2441 / 10 + 13373 / 20 * goldenLockIn) := by
  obtain ⟨⟨hS0, _⟩, ⟨hS1, _⟩, ⟨hS2, _⟩, ⟨hS3, _⟩⟩ := foldedSum_twelve_at_goldenLockIn
  have hS0_ne : foldedSum 12 0 goldenLockIn ≠ 0 :=
    foldedSum_zero_ne_zero (by decide) goldenLockIn_pos
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hI1 : foldedMoment 12 1 goldenLockIn = 13 / 2 - 131 / 60 * Real.sqrt 5 := by
    rw [foldedMoment_def, div_eq_iff hS0_ne, hS1, hS0]; nlinarith [h5]
  have hI2 : foldedMoment 12 2 goldenLockIn = 805 / 12 - 1703 / 60 * Real.sqrt 5 := by
    rw [foldedMoment_def, div_eq_iff hS0_ne, hS2, hS0]; nlinarith [h5]
  have hI3 : foldedMoment 12 3 goldenLockIn = 6071 / 8 - 13373 / 40 * Real.sqrt 5 := by
    rw [foldedMoment_def, div_eq_iff hS0_ne, hS3, hS0]; nlinarith [h5]
  exact ⟨⟨hI1, by rw [hI1, goldenLockIn_eq_sub_sqrt_five]; ring⟩,
    ⟨hI2, by rw [hI2, goldenLockIn_eq_sub_sqrt_five]; ring⟩,
    ⟨hI3, by rw [hI3, goldenLockIn_eq_sub_sqrt_five]; ring⟩⟩

/-- Exact exponential-family derivatives `I_1'(θ_⋆) = 719/720` and
`I_2'(θ_⋆) = 9347/720 - (485/144)√5 = 259/90 + (485/72) q_⋆` at `N = 12`
(`main.tex:664–667`, Eq. (23) `eq:D12-derivs`). -/
theorem deriv_foldedMoment_twelve_at_thetaStar :
    deriv (fun θ ↦ foldedMoment 12 1 (Real.exp θ)) thetaStar = 719 / 720 ∧
    (deriv (fun θ ↦ foldedMoment 12 2 (Real.exp θ)) thetaStar =
        9347 / 720 - 485 / 144 * Real.sqrt 5 ∧
      deriv (fun θ ↦ foldedMoment 12 2 (Real.exp θ)) thetaStar =
        259 / 90 + 485 / 72 * goldenLockIn) := by
  obtain ⟨⟨hI1, _⟩, ⟨hI2, _⟩, ⟨hI3, _⟩⟩ := foldedMoment_twelve_at_goldenLockIn
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hd1 : deriv (fun θ ↦ foldedMoment 12 1 (Real.exp θ)) thetaStar = 719 / 720 := by
    rw [deriv_foldedMoment_one_exp (by decide), exp_thetaStar_eq, foldedVariance_def, hI2, hI1]
    nlinarith [h5]
  have hd2 : deriv (fun θ ↦ foldedMoment 12 2 (Real.exp θ)) thetaStar =
      9347 / 720 - 485 / 144 * Real.sqrt 5 := by
    rw [deriv_foldedMoment_two_exp (by decide), exp_thetaStar_eq, hI3, hI1, hI2]; nlinarith [h5]
  exact ⟨hd1, hd2, by rw [hd2, goldenLockIn_eq_sub_sqrt_five]; ring⟩

/-- Exact closed-form proportionality constant
`Λ(12) = 13 - (2425/719)√5 = 2072/719 + (4850/719) q_⋆`
(Eq. (20) `eq:Lambda12-explicit` and Eq. (24) `eq:D12-Lambda-value`). -/
theorem threeCycleLambda_twelve_eq :
    threeCycleLambda 12 = 13 - 2425 / 719 * Real.sqrt 5 ∧
    threeCycleLambda 12 = 2072 / 719 + 4850 / 719 * goldenLockIn := by
  obtain ⟨hd1, hd2, _⟩ := deriv_foldedMoment_twelve_at_thetaStar
  have hL : threeCycleLambda 12 = 13 - 2425 / 719 * Real.sqrt 5 := by
    rw [threeCycleLambda_def, hd2, hd1]; ring
  exact ⟨hL, by rw [hL, goldenLockIn_eq_sub_sqrt_five]; ring⟩

/-- Exact rational values of `I_1` and `Var` at `N = 12` for `q_a = 1/2` and `q_b = 1/3`
(Appendix G, `app:AB-constants`). -/
theorem foldedMoment_twelve_half_and_third :
    (foldedMoment 12 1 (1 / 2) = 2726 / 1365 ∧
      foldedVariance 12 (1 / 2) = 3660914 / 1863225) ∧
    (foldedMoment 12 1 (1 / 3) = 199287 / 132860 ∧
      foldedVariance 12 (1 / 3) = 13234051731 / 17651779600) := by
  have hIcc : Finset.Icc 1 12 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals
    simp only [foldedVariance_def, foldedMoment_def, foldedSum_def, hIcc, Finset.mem_insert,
      Finset.mem_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_insert,
      Finset.sum_singleton]
    norm_num

private lemma sqrt_five_bounds :
    2236067 / 1000000 < Real.sqrt 5 ∧ Real.sqrt 5 < 2236068 / 1000000 :=
  ⟨by rw [Real.lt_sqrt] <;> norm_num, by rw [Real.sqrt_lt'] <;> norm_num⟩

/-- Decimal enclosure `0.3819 < q_⋆ < 0.3820` for the golden-ratio lock-in parameter. -/
theorem goldenLockIn_bounds :
    3819 / 10000 < goldenLockIn ∧ goldenLockIn < 3820 / 10000 := by
  obtain ⟨hlo, hhi⟩ := sqrt_five_bounds
  rw [goldenLockIn_eq_sub_sqrt_five]
  exact ⟨by linarith, by linarith⟩

/-- Decimal enclosure `1.6179 < I_1(q_⋆) < 1.6180` at `N = 12`. -/
theorem foldedMoment_twelve_goldenLockIn_bounds :
    16179 / 10000 < foldedMoment 12 1 goldenLockIn ∧
      foldedMoment 12 1 goldenLockIn < 16180 / 10000 := by
  obtain ⟨hlo, hhi⟩ := sqrt_five_bounds
  rw [foldedMoment_twelve_at_goldenLockIn.1.1]
  exact ⟨by linarith, by linarith⟩

/-- Decimal enclosure `5.4583 < Λ(12) < 5.4584` for the `N = 12` proportionality ratio. -/
theorem threeCycleLambda_twelve_bounds :
    54583 / 10000 < threeCycleLambda 12 ∧ threeCycleLambda 12 < 54584 / 10000 := by
  obtain ⟨hlo, hhi⟩ := sqrt_five_bounds
  rw [threeCycleLambda_twelve_eq.1]
  exact ⟨by linarith, by linarith⟩

/-- Decimal enclosure `3.6162 < I_2(q_⋆) < 3.6163` at `N = 12` (Appendix B.4 and Appendix C). -/
theorem foldedMoment_two_twelve_goldenLockIn_bounds :
    36162 / 10000 < foldedMoment 12 2 goldenLockIn ∧
      foldedMoment 12 2 goldenLockIn < 36163 / 10000 := by
  obtain ⟨hlo, hhi⟩ := sqrt_five_bounds
  rw [foldedMoment_twelve_at_goldenLockIn.2.1.1]
  exact ⟨by linarith, by linarith⟩

/-- Decimal enclosure `5.4507 < I_2'(θ_⋆) < 5.4508` at `N = 12` (repaired Appendix C check;
exact `9347/720 - (485/144)√5 ≈ 5.45074` is strictly below the printed `5.456...`). -/
theorem deriv_foldedMoment_two_twelve_bounds :
    54507 / 10000 < deriv (fun θ ↦ foldedMoment 12 2 (Real.exp θ)) thetaStar ∧
      deriv (fun θ ↦ foldedMoment 12 2 (Real.exp θ)) thetaStar < 54508 / 10000 := by
  obtain ⟨hlo, hhi⟩ := sqrt_five_bounds
  rw [deriv_foldedMoment_twelve_at_thetaStar.2.1]
  exact ⟨by linarith, by linarith⟩

/-! ### Rational-Closure Properties at `q_⋆` (Appendix D.2) -/

private lemma qConj_pow_eq_fib (m : ℕ) :
    ((3 + Real.sqrt 5) / 2) ^ m =
      (fibEvenCoeff m : ℝ) * ((3 + Real.sqrt 5) / 2) + (fibShiftCoeff m : ℝ) := by
  let qConj : ℝ := (3 + Real.sqrt 5) / 2
  have hsq : qConj ^ 2 - 3 * qConj + 1 = 0 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    dsimp [qConj]
    ring_nf
    linarith
  have hrec : ∀ k : ℕ, qConj ^ (k + 2) = 3 * qConj ^ (k + 1) - qConj ^ k := fun k ↦ by
    have h : qConj ^ (k + 2) - 3 * qConj ^ (k + 1) + qConj ^ k =
        qConj ^ k * (qConj ^ 2 - 3 * qConj + 1) := by ring
    rw [hsq, mul_zero] at h
    linarith
  change qConj ^ m = (fibEvenCoeff m : ℝ) * qConj + (fibShiftCoeff m : ℝ)
  induction m using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [fibEvenCoeff_def, fibShiftCoeff_def]
    | 1 => simp [fibEvenCoeff_def, fibShiftCoeff_def]
    | k + 2 =>
      rw [hrec k, ih (k + 1) (by omega), ih k (by omega),
        fibEvenCoeff_add_two, fibShiftCoeff_add_two]
      push_cast; ring

private lemma foldedSum_qConj_eq_fib (N k : ℕ) :
    foldedSum N k ((3 + Real.sqrt 5) / 2) =
      ((∑ s ∈ Finset.Icc 1 N, (s : ℤ) ^ k * fibEvenCoeff s : ℤ) : ℝ) *
        ((3 + Real.sqrt 5) / 2) +
        ((∑ s ∈ Finset.Icc 1 N, (s : ℤ) ^ k * fibShiftCoeff s : ℤ) : ℝ) := by
  simp only [foldedSum_def, qConj_pow_eq_fib, mul_add, ← mul_assoc, Finset.sum_add_distrib,
    ← Finset.sum_mul, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast]

private lemma foldedMoment_one_at_goldenLockIn_sqrtFive_repr {N : ℕ} (hN : 2 ≤ N) :
    ∃ u v : ℚ, v ≠ 0 ∧ foldedMoment N 1 goldenLockIn = (u : ℝ) + (v : ℝ) * Real.sqrt 5 := by
  obtain ⟨u, v, huv⟩ := foldedMoment_at_goldenLockIn_mem_sqrtFive (N := N) (by omega) 1
  refine ⟨u, v, ?_, huv⟩
  intro hv
  have hI1 : foldedMoment N 1 goldenLockIn = (u : ℝ) := by
    rw [huv, hv, Rat.cast_zero, zero_mul, add_zero]
  let a1 : ℚ := ((∑ s ∈ Finset.Icc 1 N, (s : ℤ) ^ 1 * fibEvenCoeff s : ℤ) : ℚ)
  let b1 : ℚ := ((∑ s ∈ Finset.Icc 1 N, (s : ℤ) ^ 1 * fibShiftCoeff s : ℤ) : ℚ)
  let a0 : ℚ := ((∑ s ∈ Finset.Icc 1 N, (s : ℤ) ^ 0 * fibEvenCoeff s : ℤ) : ℚ)
  let b0 : ℚ := ((∑ s ∈ Finset.Icc 1 N, (s : ℤ) ^ 0 * fibShiftCoeff s : ℤ) : ℚ)
  have hS1 : foldedSum N 1 goldenLockIn = (a1 : ℝ) * goldenLockIn + (b1 : ℝ) := by
    simpa [a1, b1] using foldedSum_at_goldenLockIn_eq_fib N 1
  have hS0 : foldedSum N 0 goldenLockIn = (a0 : ℝ) * goldenLockIn + (b0 : ℝ) := by
    simpa [a0, b0] using foldedSum_at_goldenLockIn_eq_fib N 0
  have hS0_ne : foldedSum N 0 goldenLockIn ≠ 0 :=
    foldedSum_zero_ne_zero (by omega) goldenLockIn_pos
  have hrel : ((a1 - u * a0 : ℚ) : ℝ) * goldenLockIn + ((b1 - u * b0 : ℚ) : ℝ) = 0 := by
    have hmul : foldedSum N 1 goldenLockIn = (u : ℝ) * foldedSum N 0 goldenLockIn := by
      rw [← hI1, foldedMoment_def, div_mul_cancel₀ _ hS0_ne]
    rw [hS1, hS0] at hmul
    push_cast
    linarith
  have ha : a1 - u * a0 = 0 := by
    by_contra hne
    have hneR : ((a1 - u * a0 : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
    have h5_irr : Irrational (Real.sqrt 5) := Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 5)
    rw [goldenLockIn_eq_sub_sqrt_five] at hrel
    refine h5_irr ⟨(3 * (a1 - u * a0) + 2 * (b1 - u * b0)) / (a1 - u * a0), ?_⟩
    push_cast at hneR hrel ⊢
    rw [div_eq_iff hneR]
    linarith
  have hb : b1 - u * b0 = 0 := by
    rw [ha, Rat.cast_zero, zero_mul, zero_add] at hrel
    exact Rat.cast_eq_zero.mp hrel
  let qConj : ℝ := (3 + Real.sqrt 5) / 2
  have hqConj_pos : 0 < qConj := by
    have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    dsimp [qConj]; linarith
  have hmul_one : goldenLockIn * qConj = 1 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    rw [goldenLockIn_eq_sub_sqrt_five]
    dsimp [qConj]
    nlinarith [h5]
  have hqConj_eq_exp : qConj = Real.exp (-thetaStar) := by
    rw [Real.exp_neg, exp_thetaStar_eq]
    exact eq_inv_of_mul_eq_one_right hmul_one
  have hS1_conj : foldedSum N 1 qConj = (a1 : ℝ) * qConj + (b1 : ℝ) := by
    simpa [a1, b1, qConj] using foldedSum_qConj_eq_fib N 1
  have hS0_conj : foldedSum N 0 qConj = (a0 : ℝ) * qConj + (b0 : ℝ) := by
    simpa [a0, b0, qConj] using foldedSum_qConj_eq_fib N 0
  have ha_eq : (a1 : ℝ) = (u : ℝ) * (a0 : ℝ) := by
    have := congrArg (Rat.cast (K := ℝ)) ha
    push_cast at this
    linarith
  have hb_eq : (b1 : ℝ) = (u : ℝ) * (b0 : ℝ) := by
    have := congrArg (Rat.cast (K := ℝ)) hb
    push_cast at this
    linarith
  have hI1_conj : foldedMoment N 1 qConj = (u : ℝ) := by
    have hS0_conj_ne : foldedSum N 0 qConj ≠ 0 := foldedSum_zero_ne_zero (by omega) hqConj_pos
    rw [foldedMoment_def, div_eq_iff hS0_conj_ne, hS1_conj, hS0_conj, ha_eq, hb_eq]
    ring
  have hlt : thetaStar < -thetaStar := by linarith [thetaStar_neg]
  have hmono := strictMono_foldedMoment_one_exp hN hlt
  dsimp only at hmono
  rw [exp_thetaStar_eq, ← hqConj_eq_exp, hI1, hI1_conj] at hmono
  exact lt_irrefl (u : ℝ) hmono

/-- For `N ≥ 2`, the first folded moment `I_1(q_⋆)` is irrational (Appendix D.2). -/
theorem foldedMoment_one_at_goldenLockIn_irrational {N : ℕ} (hN : 2 ≤ N) :
    Irrational (foldedMoment N 1 goldenLockIn) := by
  obtain ⟨u, v, hv, huv⟩ := foldedMoment_one_at_goldenLockIn_sqrtFive_repr hN
  rw [huv]
  exact ((Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 5)).ratCast_mul hv).ratCast_add u

/-- For `N ≥ 2` and every `m : ℕ`, the folded sum `S_m(q_⋆)` is an affine rational linear
combination of `I_1(q_⋆)` (Appendix D.2). -/
theorem foldedSum_at_goldenLockIn_eq_rat_linear_in_moment_one {N : ℕ} (hN : 2 ≤ N) (m : ℕ) :
    ∃ α β : ℚ, foldedSum N m goldenLockIn = (α : ℝ) * foldedMoment N 1 goldenLockIn + (β : ℝ) := by
  obtain ⟨u, v, hv, huv⟩ := foldedMoment_one_at_goldenLockIn_sqrtFive_repr hN
  let am : ℚ := ((∑ s ∈ Finset.Icc 1 N, (s : ℤ) ^ m * fibEvenCoeff s : ℤ) : ℚ)
  let bm : ℚ := ((∑ s ∈ Finset.Icc 1 N, (s : ℤ) ^ m * fibShiftCoeff s : ℤ) : ℚ)
  have hSm : foldedSum N m goldenLockIn = (am : ℝ) * goldenLockIn + (bm : ℝ) := by
    simpa [am, bm] using foldedSum_at_goldenLockIn_eq_fib N m
  let c : ℚ := 3 * am / 2 + bm
  let d : ℚ := -am / 2
  refine ⟨d / v, c - d * u / v, ?_⟩
  rw [huv, hSm, goldenLockIn_eq_sub_sqrt_five]
  dsimp [c, d]
  push_cast
  field_simp [Rat.cast_ne_zero.mpr hv]
  ring

end Papers.arxiv_2510_20845

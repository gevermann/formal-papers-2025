module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martijn Gösgens, Bart P. G. Van Parys,
   "Subgradient Methods for Nonsmooth Convex Functions with Adversarial Errors",
   arXiv:2510.03072, https://arxiv.org/abs/2510.03072v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Martijn Gösgens and Bart P. G. Van Parys,
"Subgradient Methods for Nonsmooth Convex Functions with Adversarial Errors",
arXiv:2510.03072 (v1), https://arxiv.org/abs/2510.03072v1.
Original paper copyright (c) 2025 Martijn Gösgens, Bart P. G. Van Parys, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2510_03072/README.md for full attribution details.
-/
public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2510_03072.QuadRelaxation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Quadratic Recursion `y_{k+1} = y_k + y_k^2` and Optimal `u_N^𝕃` Profile

Polynomial coefficient and series bounds for the exact quadratic recursion `y_{k+1} = y_k + y_k^2`,
uniqueness of the optimal initial value `optY0 N σ`, exact derivative formula
`u_N^𝕃(σ) = √(S_N'(y_0) / (N + 1))`, and optimal conic profile `alphaL R L γ N`.

## Main declarations

- `Papers.arxiv_2510_03072.ySeq`,
  `Papers.arxiv_2510_03072.yRatioSeq`,
  `Papers.arxiv_2510_03072.yPoly`,
  `Papers.arxiv_2510_03072.sumYPoly`,
  `Papers.arxiv_2510_03072.yPoly_coeff_bounds`,
  `Papers.arxiv_2510_03072.ySeq_bounds`,
  `Papers.arxiv_2510_03072.ySeq_bounds_of_le`,
  `Papers.arxiv_2510_03072.not_ySeq_le_sum_pow_two_pow_counterexample`,
  `Papers.arxiv_2510_03072.sumYPoly_coeff_bounds`,
  `Papers.arxiv_2510_03072.ennreal_sumYPoly_bounds`,
  `Papers.arxiv_2510_03072.sumYPoly_tsum_bounds`,
  `Papers.arxiv_2510_03072.sumYPoly_le_neg_log`,
  `Papers.arxiv_2510_03072.existsUnique_optY0`,
  `Papers.arxiv_2510_03072.optY0`,
  `Papers.arxiv_2510_03072.uLBound_eq_sqrt_deriv_div`,
  `Papers.arxiv_2510_03072.uLBound_ne_sqrt_deriv_counterexample`,
  `Papers.arxiv_2510_03072.alphaL`,
  `Papers.arxiv_2510_03072.suboptimality_le_uLBound`.

## Source correspondence

Read against `nonsmooth.tex` (`arXiv:2510.03072v1`):
- Appendix.

## Formalization Notes

Two statement discrepancies in the appendix of `arXiv:2510.03072v1` are recorded and repaired:
1. In `\label{lem:x-seq-sum}`, the upper bound `y_k ≤ y_0 ∑_{r=0}^{2^N} k^r y_0^r` requires
   `k ≤ N` (since `y_k` has degree `2^k` in `y_0`); for `N = 1, k = 2, y_0 = 3`, `y_2 = 156 > 129`,
   as witnessed by `not_ySeq_le_sum_pow_two_pow_counterexample`. Both `ySeq_bounds` (summing to
   `2^k`) and `ySeq_bounds_of_le` (summing to `2^N` under `k ≤ N`) are proved, together with the
   unconditional `ℝ≥0∞` series bounds and the real `tsum` / `-log` bounds for `(N + 1) y_0 < 1`.
2. In `\label{thm:optimal-bound-z}`, substituting `σ^2 + S_N(y_0) = y_0 S_N'(y_0)` into
   `√((σ^2 + S_N(y_0)) / ((N + 1) y_0))` yields `u_N^𝕃(σ) = √(S_N'(y_0) / (N + 1))` rather than
   `√(S_N'(y_0))` (which omits the `N + 1` denominator factor); for `N = 1` and `σ = 1 / 2`,
   `u_1^𝕃(1 / 2) = √(3 / 2) ≠ √3`, as witnessed by `uLBound_ne_sqrt_deriv_counterexample`.
-/

@[expose] public section

open Set BigOperators Polynomial
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2510_03072

/-! ### 2. Quadratic recursion `y_{k+1} = y_k + y_k^2`, polynomial bounds, and optimal `u_N^𝕃(σ)` -/

/-- Exact quadratic recursion sequence `y_0 = y₀`, `y_{k+1} = y_k + y_k^2`. -/
def ySeq (y₀ : ℝ) : ℕ → ℝ
  | 0 => y₀
  | k + 1 => ySeq y₀ k + ySeq y₀ k ^ 2

@[simp, grind =]
theorem ySeq_zero (y₀ : ℝ) : ySeq y₀ 0 = y₀ := rfl

@[simp, grind =]
theorem ySeq_succ (y₀ : ℝ) (k : ℕ) : ySeq y₀ (k + 1) = ySeq y₀ k + ySeq y₀ k ^ 2 := rfl

/-- When `0 < y₀`, the truncated sequence `k ↦ ySeq y₀ k.val` is a quadratic-recursion
subsolution. -/
theorem isQuadRecSubsol_ySeq (N : ℕ) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    IsQuadRecSubsol (fun k : Fin (N + 1) ↦ ySeq y₀ k.val) :=
  ⟨hy₀, fun k ↦ by simp only [Fin.val_castSucc, Fin.val_succ, ySeq_succ, le_refl]⟩

/-- Ratio sequence `y_{k+1} / y_0` starting at `yRatioSeq y₀ 0 = 1`. -/
noncomputable def yRatioSeq (y₀ : ℝ) (k : ℕ) : ℝ :=
  if y₀ = 0 then 0 else ySeq y₀ k / y₀

@[simp, grind =]
theorem yRatioSeq_eq (y₀ : ℝ) (k : ℕ) (hy₀ : y₀ ≠ 0) :
    yRatioSeq y₀ k = ySeq y₀ k / y₀ := by
  simp [yRatioSeq, hy₀]

/-- Real polynomial `yPoly k` such that `ySeq y₀ k = (yPoly k).eval y₀` for every `y₀ : ℝ` and
`k : ℕ`. -/
noncomputable def yPoly : ℕ → ℝ[X]
  | 0 => X
  | k + 1 => yPoly k + yPoly k ^ 2

@[simp, grind =]
theorem yPoly_zero : yPoly 0 = X := rfl

@[simp, grind =]
theorem yPoly_succ (k : ℕ) : yPoly (k + 1) = yPoly k + yPoly k ^ 2 := rfl

/-- Partial-sum polynomial `S_N(y_0) = ∑_{k=0}^N yPoly k`. -/
noncomputable def sumYPoly (N : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (N + 1), yPoly k

/-- Definitional unfolding of `sumYPoly`. -/
theorem sumYPoly_def (N : ℕ) :
    sumYPoly N = ∑ k ∈ Finset.range (N + 1), yPoly k := rfl

@[simp, grind =]
theorem yPoly_eval (k : ℕ) (y₀ : ℝ) : (yPoly k).eval y₀ = ySeq y₀ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [yPoly_succ, ySeq_succ, ih]

@[simp, grind =]
theorem sumYPoly_eval (N : ℕ) (y₀ : ℝ) :
    (sumYPoly N).eval y₀ = ∑ k ∈ Finset.range (N + 1), ySeq y₀ k := by
  rw [sumYPoly_def, eval_finsetSum]
  exact Finset.sum_congr rfl fun k _ ↦ yPoly_eval k y₀

/-- Exact coefficient characterization `yPoly k` is a polynomial with nonnegative integer-cast
coefficients, zero constant term, linear coefficient `1`, and degree `2^k`. -/
theorem yPoly_coeff_nonneg (k i : ℕ) : 0 ≤ (yPoly k).coeff i := by
  induction k generalizing i with
  | zero => simp [coeff_X]; split_ifs <;> norm_num
  | succ k ih =>
    rw [yPoly_succ, coeff_add, sq, coeff_mul]
    exact add_nonneg (ih i) (Finset.sum_nonneg fun p _ ↦ mul_nonneg (ih p.1) (ih p.2))

theorem yPoly_coeff_zero (k : ℕ) : (yPoly k).coeff 0 = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [yPoly_succ, sq, ih]

theorem yPoly_coeff_one (k : ℕ) : (yPoly k).coeff 1 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [yPoly_succ, coeff_add, sq, mul_coeff_one, yPoly_coeff_zero, zero_mul, mul_zero,
      add_zero, add_zero, ih]

theorem yPoly_coeff_two (k : ℕ) : (yPoly k).coeff 2 = (k : ℝ) := by
  induction k with
  | zero => simp [coeff_X]
  | succ k ih =>
    rw [yPoly_succ, coeff_add, sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ (yPoly k).coeff a * (yPoly k).coeff b),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp [yPoly_coeff_zero, yPoly_coeff_one, ih]

theorem yPoly_natDegree (k : ℕ) : (yPoly k).natDegree = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hnz : yPoly k ≠ 0 := fun h0 ↦ by
      have := yPoly_coeff_one k; rw [h0, coeff_zero] at this; norm_num at this
    have hlc : (yPoly k).leadingCoeff ^ 2 ≠ 0 := pow_ne_zero 2 (leadingCoeff_ne_zero.mpr hnz)
    have hlt : (yPoly k).natDegree < (yPoly k ^ 2).natDegree := by
      rw [natDegree_pow' hlc, ih]
      have h1 : 0 < 2 ^ k := Nat.two_pow_pos k
      calc 2 ^ k < 2 ^ k + 2 ^ k := Nat.lt_add_of_pos_left h1
        _ = 2 * 2 ^ k := by ring
    rw [yPoly_succ, natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_pow' hlc, ih,
      Nat.pow_succ, mul_comm]

theorem yPoly_coeff_gt_two_pow (k i : ℕ) (hi : 2 ^ k < i) : (yPoly k).coeff i = 0 :=
  coeff_eq_zero_of_natDegree_lt ((yPoly_natDegree k).symm ▸ hi)

/-- Combinatorial falling-factorial lower bound and power upper bound on the coefficients of
`yPoly k`: `(k)_r ≤ (yPoly k).coeff (r + 1) ≤ k^r` for all `k, r : ℕ`. -/
theorem yPoly_coeff_bounds (k r : ℕ) :
    (k.descFactorial r : ℝ) ≤ (yPoly k).coeff (r + 1) ∧
      (yPoly k).coeff (r + 1) ≤ (k : ℝ) ^ r := by
  induction r using Nat.strong_induction_on generalizing k with
  | _ r ih =>
    rcases r with _ | r
    · simp [yPoly_coeff_one]
    · have hrec : ∀ m : ℕ,
          (yPoly (m + 1)).coeff (r + 2) - (yPoly m).coeff (r + 2) =
            ∑ j ∈ Finset.range (r + 1),
              (yPoly m).coeff (j + 1) * (yPoly m).coeff (r + 1 - j) := fun m ↦ by
        rw [yPoly_succ, coeff_add, add_sub_cancel_left, sq, coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b ↦ (yPoly m).coeff a * (yPoly m).coeff b)]
        rw [Finset.sum_range_succ, Finset.sum_range_succ', yPoly_coeff_zero, zero_mul, add_zero,
          Nat.sub_self, yPoly_coeff_zero, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h2 : r + 2 - (j + 1) = r + 1 - j := by omega
        rw [h2]
      have htel : ∀ k' : ℕ,
          (yPoly k').coeff (r + 2) =
            ∑ m ∈ Finset.range k',
              ((yPoly (m + 1)).coeff (r + 2) - (yPoly m).coeff (r + 2)) := fun k' ↦ by
        rw [Finset.sum_range_sub (fun m ↦ (yPoly m).coeff (r + 2)) k', yPoly_zero, coeff_X]
        split_ifs with h <;> [omega; simp]
      constructor
      · have hstep_lb : ∀ m : ℕ,
            ((r + 1 : ℝ) * (m.descFactorial r : ℝ)) ≤
              (yPoly (m + 1)).coeff (r + 2) - (yPoly m).coeff (r + 2) := fun m ↦ by
          rw [hrec m]
          have h1 : ∀ j ∈ Finset.range (r + 1),
              (m.descFactorial r : ℝ) ≤ (yPoly m).coeff (j + 1) * (yPoly m).coeff (r + 1 - j) :=
            fun j hj ↦ by
              have hj_lt : j < r + 1 := Finset.mem_range.mp hj
              have hjl := (ih j (by omega) m).1
              have hjr := (ih (r - j) (by omega) m).1
              have hrj_eq : r + 1 - j = (r - j) + 1 := by omega
              rw [hrj_eq]
              have hprod : (m.descFactorial j : ℝ) * (m.descFactorial (r - j) : ℝ) ≤
                  (yPoly m).coeff (j + 1) * (yPoly m).coeff ((r - j) + 1) :=
                mul_le_mul hjl hjr (by positivity) (yPoly_coeff_nonneg m (j + 1))
              have hdesc_le : m.descFactorial r ≤ m.descFactorial j * m.descFactorial (r - j) := by
                have hsplit : m.descFactorial r =
                    (m - j).descFactorial (r - j) * m.descFactorial j :=
                  (Nat.descFactorial_mul_descFactorial (k := j) (m := r) (n := m)
                    (Nat.le_of_lt_succ hj_lt)).symm
                rw [hsplit, Nat.mul_comm]
                exact Nat.mul_le_mul_left _ (Nat.descFactorial_le _ (Nat.sub_le m j))
              have hdesc_leR : (m.descFactorial r : ℝ) ≤
                  (m.descFactorial j : ℝ) * (m.descFactorial (r - j) : ℝ) := by
                exact_mod_cast hdesc_le
              exact hdesc_leR.trans hprod
          have hsum := Finset.sum_le_sum h1
          simpa using hsum
        rw [htel k]
        have hsum_lb := Finset.sum_le_sum fun m (_ : m ∈ Finset.range k) ↦ hstep_lb m
        have hhockey : (∑ m ∈ Finset.range k, ((r + 1 : ℝ) * (m.descFactorial r : ℝ))) =
            (k.descFactorial (r + 1) : ℝ) := by
          rw [← Finset.mul_sum]
          have hnat : ∀ k' : ℕ,
              (r + 1) * ∑ m ∈ Finset.range k', m.descFactorial r = k'.descFactorial (r + 1) := by
            intro k'; induction k' with
            | zero => simp
            | succ k' ihk =>
              rw [Finset.sum_range_succ, mul_add, ihk]
              by_cases hkr : r + 1 ≤ k'
              · have h1 := Nat.succ_descFactorial k' (r + 1)
                have hadd : k' + 1 - (r + 1) + (r + 1) = k' + 1 := by omega
                have h3 : (k' + 1) * (k'.descFactorial (r + 1) + (r + 1) * k'.descFactorial r) =
                    (k' + 1) * (k' + 1).descFactorial (r + 1) := by
                  calc (k' + 1) * (k'.descFactorial (r + 1) + (r + 1) * k'.descFactorial r)
                      = (k' + 1) * k'.descFactorial (r + 1) +
                          (r + 1) * ((k' + 1) * k'.descFactorial r) := by ring
                    _ = (k' + 1 - (r + 1)) * (k' + 1).descFactorial (r + 1) +
                          (r + 1) * (k' + 1).descFactorial (r + 1) := by
                          rw [h1, Nat.succ_descFactorial_succ]
                    _ = (k' + 1 - (r + 1) + (r + 1)) * (k' + 1).descFactorial (r + 1) := by ring
                    _ = (k' + 1) * (k' + 1).descFactorial (r + 1) := by rw [hadd]
                exact Nat.mul_left_cancel (Nat.succ_pos k') h3
              · have hlt : k' < r + 1 := lt_of_not_ge hkr
                rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.zero_add]
                rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
                · rw [Nat.descFactorial_self, Nat.descFactorial_self, Nat.factorial_succ]
                · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : k' < r),
                    Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : k' + 1 < r + 1), Nat.mul_zero]
          exact_mod_cast hnat k
        exact hhockey.symm.trans_le hsum_lb
      · have hstep_ub : ∀ m : ℕ,
            (yPoly (m + 1)).coeff (r + 2) - (yPoly m).coeff (r + 2) ≤
              (r + 1 : ℝ) * (m : ℝ) ^ r := fun m ↦ by
          rw [hrec m]
          have h1 : ∀ j ∈ Finset.range (r + 1),
              (yPoly m).coeff (j + 1) * (yPoly m).coeff (r + 1 - j) ≤ (m : ℝ) ^ r := fun j hj ↦ by
            have hj_lt : j < r + 1 := Finset.mem_range.mp hj
            have hjl := (ih j (by omega) m).2
            have hjr := (ih (r - j) (by omega) m).2
            have hrj_eq : r + 1 - j = (r - j) + 1 := by omega
            rw [hrj_eq]
            calc (yPoly m).coeff (j + 1) * (yPoly m).coeff ((r - j) + 1)
                ≤ (m : ℝ) ^ j * (m : ℝ) ^ (r - j) :=
                  mul_le_mul hjl hjr (yPoly_coeff_nonneg m _) (pow_nonneg (Nat.cast_nonneg m) j)
              _ = (m : ℝ) ^ (j + (r - j)) := (pow_add _ _ _).symm
              _ = (m : ℝ) ^ r := by rw [Nat.add_sub_of_le (Nat.le_of_lt_succ hj_lt)]
          have hsum := Finset.sum_le_sum h1
          simpa using hsum
        rw [htel k]
        have hsum_ub := Finset.sum_le_sum fun m (_ : m ∈ Finset.range k) ↦ hstep_ub m
        have hpow_sum : ∀ k' : ℕ,
            (∑ m ∈ Finset.range k', ((r + 1 : ℝ) * (m : ℝ) ^ r)) ≤ (k' : ℝ) ^ (r + 1) := by
          intro k'
          induction k' with
          | zero => simp
          | succ k' ihk =>
            rw [Finset.sum_range_succ]
            have hmono_ineq : (k' : ℝ) ^ (r + 1) + (r + 1 : ℝ) * (k' : ℝ) ^ r ≤
                ((k' : ℝ) + 1) ^ (r + 1) := by
              have hexp := add_pow (k' : ℝ) (1 : ℝ) (r + 1)
              rw [Finset.sum_range_succ, Finset.sum_range_succ] at hexp
              have htail : 0 ≤ ∑ m ∈ Finset.range r, (k' : ℝ) ^ m * (1 : ℝ) ^ (r + 1 - m) *
                  ((r + 1).choose m : ℝ) :=
                Finset.sum_nonneg fun m _ ↦ by positivity
              simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one] at hexp htail
              have hr_ch : (r + 1).choose r = r + 1 := by simp
              rw [hr_ch] at hexp
              push_cast at hexp ⊢
              linarith
            push_cast
            linarith
        exact hsum_ub.trans (hpow_sum k)

/-- **Polynomial Bound on `ySeq` (Exact Degree `2^k`)**: for every `k : ℕ` and `0 ≤ y₀`,
`y₀ * ∑_{r=0}^{2^k} (k)_r y₀^r ≤ ySeq y₀ k ≤ y₀ * ∑_{r=0}^{2^k} k^r y₀^r`. -/
theorem ySeq_bounds (k : ℕ) {y₀ : ℝ} (hy₀ : 0 ≤ y₀) :
    y₀ * ∑ r ∈ Finset.range (2 ^ k + 1), (k.descFactorial r : ℝ) * y₀ ^ r ≤ ySeq y₀ k ∧
      ySeq y₀ k ≤ y₀ * ∑ r ∈ Finset.range (2 ^ k + 1), (k : ℝ) ^ r * y₀ ^ r := by
  have heval : ySeq y₀ k = y₀ * ∑ r ∈ Finset.range (2 ^ k), (yPoly k).coeff (r + 1) * y₀ ^ r := by
    rw [← yPoly_eval, eval_eq_sum_range' (n := 2 ^ k + 1) (by rw [yPoly_natDegree]; omega),
      Finset.sum_range_succ', yPoly_coeff_zero, pow_zero, mul_one, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [pow_succ]; ring
  have hpow_zero : (k.descFactorial (2 ^ k) : ℝ) * y₀ ^ (2 ^ k) ≤
      (k : ℝ) ^ (2 ^ k) * y₀ ^ (2 ^ k) := by
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hy₀ _)
    exact_mod_cast Nat.descFactorial_le_pow k (2 ^ k)
  rw [heval]
  constructor
  · rw [Finset.sum_range_succ (n := 2 ^ k)]
    have hsum_lb : (∑ r ∈ Finset.range (2 ^ k), (k.descFactorial r : ℝ) * y₀ ^ r) ≤
        ∑ r ∈ Finset.range (2 ^ k), (yPoly k).coeff (r + 1) * y₀ ^ r :=
      Finset.sum_le_sum fun r _ ↦
        mul_le_mul_of_nonneg_right (yPoly_coeff_bounds k r).1 (pow_nonneg hy₀ r)
    have hk_gt : k < 2 ^ k := Nat.lt_two_pow_self
    have hdesc0 : k.descFactorial (2 ^ k) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hk_gt
    rw [hdesc0, Nat.cast_zero, zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_left hsum_lb hy₀
  · rw [Finset.sum_range_succ (n := 2 ^ k)]
    have hsum_ub : (∑ r ∈ Finset.range (2 ^ k), (yPoly k).coeff (r + 1) * y₀ ^ r) ≤
        ∑ r ∈ Finset.range (2 ^ k), (k : ℝ) ^ r * y₀ ^ r :=
      Finset.sum_le_sum fun r _ ↦
        mul_le_mul_of_nonneg_right (yPoly_coeff_bounds k r).2 (pow_nonneg hy₀ r)
    have hnn : 0 ≤ (k : ℝ) ^ (2 ^ k) * y₀ ^ (2 ^ k) := by positivity
    exact mul_le_mul_of_nonneg_left (hsum_ub.trans (le_add_of_nonneg_right hnn)) hy₀

/-- **Polynomial Bound on `ySeq` (Uniform Cutoff `2^N` when `k ≤ N`)**: when `k ≤ N` and `0 ≤ y₀`,
`y₀ * ∑_{r=0}^{2^N} (k)_r y₀^r ≤ ySeq y₀ k ≤ y₀ * ∑_{r=0}^{2^N} k^r y₀^r`. -/
theorem ySeq_bounds_of_le {k N : ℕ} (hk : k ≤ N) {y₀ : ℝ} (hy₀ : 0 ≤ y₀) :
    y₀ * ∑ r ∈ Finset.range (2 ^ N + 1), (k.descFactorial r : ℝ) * y₀ ^ r ≤ ySeq y₀ k ∧
      ySeq y₀ k ≤ y₀ * ∑ r ∈ Finset.range (2 ^ N + 1), (k : ℝ) ^ r * y₀ ^ r := by
  obtain ⟨hlb, hub⟩ := ySeq_bounds k hy₀
  have hle : 2 ^ k + 1 ≤ 2 ^ N + 1 := Nat.succ_le_succ (Nat.pow_le_pow_right (by norm_num) hk)
  constructor
  · have heq : (∑ r ∈ Finset.range (2 ^ N + 1), (k.descFactorial r : ℝ) * y₀ ^ r) =
        ∑ r ∈ Finset.range (2 ^ k + 1), (k.descFactorial r : ℝ) * y₀ ^ r := by
      refine (Finset.sum_subset (Finset.range_mono hle) fun r _ hr' ↦ ?_).symm
      rw [Finset.mem_range] at hr'
      have hgt : k < r := lt_of_lt_of_le Nat.lt_two_pow_self (not_lt.mp hr' |> fun h ↦ by omega)
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt, Nat.cast_zero, zero_mul]
    rw [heq]; exact hlb
  · refine hub.trans (mul_le_mul_of_nonneg_left ?_ hy₀)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun r _ _ ↦ by positivity

/-- **Erratum Counterexample to `\label{lem:x-seq-sum}` without `k ≤ N`**: for `N = 1`, `k = 2`,
and `y₀ = 3`, `ySeq 3 2 = 156`, whereas `3 * ∑_{r=0}^{2^1} 2^r * 3^r = 129`. -/
theorem not_ySeq_le_sum_pow_two_pow_counterexample :
    ¬ (ySeq (3 : ℝ) 2 ≤
        (3 : ℝ) * ∑ r ∈ Finset.range (2 ^ 1 + 1), (2 : ℝ) ^ r * (3 : ℝ) ^ r) := by
  norm_num [Finset.sum_range_succ]

/-- Falling-factorial lower bound and power upper bound on the degree-`(r + 1)` coefficient of
`sumYPoly N`: `((N + 1)_{r+1}) / (r + 1) ≤ (sumYPoly N).coeff (r + 1) ≤ (N + 1)^{r+1} / (r + 1)`. -/
theorem sumYPoly_coeff_bounds (N r : ℕ) :
    (((N + 1).descFactorial (r + 1) : ℝ) / (r + 1 : ℝ)) ≤ (sumYPoly N).coeff (r + 1) ∧
      (sumYPoly N).coeff (r + 1) ≤ ((N + 1 : ℝ) ^ (r + 1)) / (r + 1 : ℝ) := by
  have hhockey_sum :
      (∑ k ∈ Finset.range (N + 1), (k.descFactorial r : ℝ)) =
        ((N + 1).descFactorial (r + 1) : ℝ) / (r + 1 : ℝ) := by
    have hr_pos : (r + 1 : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hr_pos]
    have hnat : ∀ M : ℕ, (∑ k ∈ Finset.range M, k.descFactorial r) * (r + 1) =
        M.descFactorial (r + 1) := by
      intro M; induction M with
      | zero => simp
      | succ M ihM =>
        rw [Finset.sum_range_succ, add_mul, ihM]
        by_cases hMr : r + 1 ≤ M
        · have h1 := Nat.succ_descFactorial M (r + 1)
          have hadd : M + 1 - (r + 1) + (r + 1) = M + 1 := by omega
          have h3 : (M + 1) * (M.descFactorial (r + 1) + M.descFactorial r * (r + 1)) =
              (M + 1) * (M + 1).descFactorial (r + 1) := by
            calc (M + 1) * (M.descFactorial (r + 1) + M.descFactorial r * (r + 1))
                = (M + 1) * M.descFactorial (r + 1) +
                    (r + 1) * ((M + 1) * M.descFactorial r) := by ring
              _ = (M + 1 - (r + 1)) * (M + 1).descFactorial (r + 1) +
                    (r + 1) * (M + 1).descFactorial (r + 1) := by
                    rw [h1, Nat.succ_descFactorial_succ]
              _ = (M + 1 - (r + 1) + (r + 1)) * (M + 1).descFactorial (r + 1) := by ring
              _ = (M + 1) * (M + 1).descFactorial (r + 1) := by rw [hadd]
          exact Nat.mul_left_cancel (Nat.succ_pos M) h3
        · have hlt : M < r + 1 := lt_of_not_ge hMr
          rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.zero_add]
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
          · rw [Nat.descFactorial_self, Nat.descFactorial_self, Nat.factorial_succ]; ring
          · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : M < r),
              Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : M + 1 < r + 1), Nat.zero_mul]
    exact_mod_cast hnat (N + 1)
  have hpow_sum_ub :
      (∑ k ∈ Finset.range (N + 1), (k : ℝ) ^ r) ≤
        ((N + 1 : ℝ) ^ (r + 1)) / (r + 1 : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    clear hhockey_sum
    induction N with
    | zero =>
      rcases r with _ | r
      · simp
      · simp [zero_pow (Nat.succ_ne_zero r)]
    | succ N ihN =>
      rw [Finset.sum_range_succ, add_mul]
      have hmono : ((N + 1 : ℝ)) ^ (r + 1) + ((N + 1 : ℝ)) ^ r * (r + 1 : ℝ) ≤
          ((N + 1 : ℝ) + 1) ^ (r + 1) := by
        have hexp := add_pow (N + 1 : ℝ) (1 : ℝ) (r + 1)
        rw [Finset.sum_range_succ, Finset.sum_range_succ] at hexp
        have htail : 0 ≤ ∑ m ∈ Finset.range r, (N + 1 : ℝ) ^ m * (1 : ℝ) ^ (r + 1 - m) *
            ((r + 1).choose m : ℝ) :=
          Finset.sum_nonneg fun m _ ↦ by positivity
        simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one] at hexp htail
        have hr_ch : (r + 1).choose r = r + 1 := by simp
        rw [hr_ch] at hexp
        push_cast at hexp ⊢
        linarith
      push_cast at ihN ⊢
      linarith
  rw [sumYPoly_def, finsetSum_coeff]
  exact ⟨hhockey_sum ▸ Finset.sum_le_sum fun k _ ↦ (yPoly_coeff_bounds k r).1,
    (Finset.sum_le_sum fun k _ ↦ (yPoly_coeff_bounds k r).2).trans hpow_sum_ub⟩

/-- **Unconditional `ℝ≥0∞` Series Bounds for `S_N(y_0)`**: for every `N : ℕ` and `0 ≤ y₀`,
`∑' r, ENNReal.ofReal (((N + 1).descFactorial (r + 1) : ℝ) / (r + 1) * y₀ ^ (r + 1)) ≤
ENNReal.ofReal ((sumYPoly N).eval y₀) ≤
∑' r, ENNReal.ofReal (((N + 1 : ℝ) ^ (r + 1) / (r + 1)) * y₀ ^ (r + 1))`. -/
theorem ennreal_sumYPoly_bounds (N : ℕ) {y₀ : ℝ} (hy₀ : 0 ≤ y₀) :
    (∑' r : ℕ, ENNReal.ofReal
        ((((N + 1).descFactorial (r + 1) : ℝ) / (r + 1 : ℝ)) * y₀ ^ (r + 1))) ≤
      ENNReal.ofReal ((sumYPoly N).eval y₀) ∧
    ENNReal.ofReal ((sumYPoly N).eval y₀) ≤
      (∑' r : ℕ, ENNReal.ofReal
        ((((N + 1 : ℝ) ^ (r + 1)) / (r + 1 : ℝ)) * y₀ ^ (r + 1))) := by
  have heval_sum : (sumYPoly N).eval y₀ =
      ∑ r ∈ Finset.range (2 ^ N), (sumYPoly N).coeff (r + 1) * y₀ ^ (r + 1) := by
    rw [sumYPoly_def, eval_finsetSum]
    have hk_eq : ∀ k ∈ Finset.range (N + 1),
        (yPoly k).eval y₀ =
          ∑ r ∈ Finset.range (2 ^ N), (yPoly k).coeff (r + 1) * y₀ ^ (r + 1) := fun k hk ↦ by
      have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hdeg : (yPoly k).natDegree < 2 ^ N + 1 := by
        rw [yPoly_natDegree]
        exact Nat.lt_succ_of_le (Nat.pow_le_pow_right (by norm_num) hk_le)
      rw [eval_eq_sum_range' hdeg, Finset.sum_range_succ', yPoly_coeff_zero, pow_zero, mul_one,
        add_zero]
    rw [Finset.sum_congr rfl hk_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [finsetSum_coeff, Finset.sum_mul]
  have hS_nn : 0 ≤ (sumYPoly N).eval y₀ := by
    rw [sumYPoly_eval]
    exact Finset.sum_nonneg fun k _ ↦ by
      exact (ySeq_bounds k hy₀).1.trans' (mul_nonneg hy₀
        (Finset.sum_nonneg fun r _ ↦ by positivity))
  constructor
  · have hsum_trunc :
        (∑' r : ℕ, ENNReal.ofReal
          ((((N + 1).descFactorial (r + 1) : ℝ) / (r + 1 : ℝ)) * y₀ ^ (r + 1))) =
        ∑ r ∈ Finset.range (2 ^ N), ENNReal.ofReal
          ((((N + 1).descFactorial (r + 1) : ℝ) / (r + 1 : ℝ)) * y₀ ^ (r + 1)) := by
      refine tsum_eq_sum fun r hr ↦ ?_
      rw [Finset.mem_range, not_lt] at hr
      have hlt : N + 1 < r + 1 := by
        have h1 : N + 1 ≤ 2 ^ N := Nat.succ_le_of_lt Nat.lt_two_pow_self
        omega
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_div, zero_mul,
        ENNReal.ofReal_zero]
    rw [hsum_trunc, ← ENNReal.ofReal_sum_of_nonneg (fun r _ ↦ by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [heval_sum]
    exact Finset.sum_le_sum fun r _ ↦
      mul_le_mul_of_nonneg_right (sumYPoly_coeff_bounds N r).1 (pow_nonneg hy₀ _)
  · have hle_fin : (sumYPoly N).eval y₀ ≤
        ∑ r ∈ Finset.range (2 ^ N),
          (((N + 1 : ℝ) ^ (r + 1)) / (r + 1 : ℝ)) * y₀ ^ (r + 1) := by
      rw [heval_sum]
      exact Finset.sum_le_sum fun r _ ↦
        mul_le_mul_of_nonneg_right (sumYPoly_coeff_bounds N r).2 (pow_nonneg hy₀ _)
    calc ENNReal.ofReal ((sumYPoly N).eval y₀)
        ≤ ENNReal.ofReal (∑ r ∈ Finset.range (2 ^ N),
            (((N + 1 : ℝ) ^ (r + 1)) / (r + 1 : ℝ)) * y₀ ^ (r + 1)) :=
          ENNReal.ofReal_le_ofReal hle_fin
      _ = ∑ r ∈ Finset.range (2 ^ N), ENNReal.ofReal
            ((((N + 1 : ℝ) ^ (r + 1)) / (r + 1 : ℝ)) * y₀ ^ (r + 1)) :=
          ENNReal.ofReal_sum_of_nonneg fun r _ ↦ by positivity
      _ ≤ ∑' r : ℕ, ENNReal.ofReal
            ((((N + 1 : ℝ) ^ (r + 1)) / (r + 1 : ℝ)) * y₀ ^ (r + 1)) :=
          sum_le_tsum (Finset.range (2 ^ N))

/-- **Real Series Bounds for `(N + 1) y₀ < 1`**: when `0 ≤ y₀` and `(N + 1) * y₀ < 1`, the
convergent real power-series bounds hold for `S_N(y₀)`. -/
theorem sumYPoly_tsum_bounds (N : ℕ) {y₀ : ℝ} (hy₀ : 0 ≤ y₀)
    (hlt : (N + 1 : ℝ) * y₀ < 1) :
    (∑' r : ℕ, (((N + 1).descFactorial (r + 1) : ℝ) / (r + 1 : ℝ)) * y₀ ^ (r + 1)) ≤
        (sumYPoly N).eval y₀ ∧
      (sumYPoly N).eval y₀ ≤
        ∑' r : ℕ, (((N + 1 : ℝ) ^ (r + 1)) / (r + 1 : ℝ)) * y₀ ^ (r + 1) := by
  set x : ℝ := (N + 1 : ℝ) * y₀
  have hx_abs : |x| < 1 :=
    abs_lt.mpr ⟨by linarith [mul_nonneg (by positivity : 0 ≤ (N + 1 : ℝ)) hy₀], hlt⟩
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one hx_abs
  have hterm_eq : (fun r : ℕ ↦ x ^ (r + 1) / (r + 1 : ℝ)) =
      fun r : ℕ ↦ (((N + 1 : ℝ) ^ (r + 1)) / (r + 1 : ℝ)) * y₀ ^ (r + 1) := by
    ext r; dsimp [x]; rw [mul_pow]; ring
  rw [hterm_eq] at hlog
  have hsumm_ub : Summable (fun r : ℕ ↦ (((N + 1 : ℝ) ^ (r + 1)) / (r + 1 : ℝ)) * y₀ ^ (r + 1)) :=
    hlog.summable
  have hsumm_lb : Summable (fun r : ℕ ↦
      (((N + 1).descFactorial (r + 1) : ℝ) / (r + 1 : ℝ)) * y₀ ^ (r + 1)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_) hsumm_ub
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity))
      (pow_nonneg hy₀ _)
    exact_mod_cast Nat.descFactorial_le_pow (N + 1) (r + 1)
  obtain ⟨h1, h2⟩ := ennreal_sumYPoly_bounds N hy₀
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm_lb] at h1
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm_ub] at h2
  have hS_nn : 0 ≤ (sumYPoly N).eval y₀ := by
    rw [sumYPoly_eval]
    exact Finset.sum_nonneg fun k _ ↦
      (ySeq_bounds k hy₀).1.trans' (mul_nonneg hy₀
        (Finset.sum_nonneg fun r _ ↦ by positivity))
  exact ⟨(ENNReal.ofReal_le_ofReal_iff hS_nn).mp h1,
    (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ ↦ by positivity)).mp h2⟩

/-- Logarithmic upper bound `S_N(y₀) ≤ -log (1 - (N + 1) y₀)` for `0 ≤ y₀` and `(N + 1) y₀ < 1`. -/
theorem sumYPoly_le_neg_log (N : ℕ) {y₀ : ℝ} (hy₀ : 0 ≤ y₀) (hlt : (N + 1 : ℝ) * y₀ < 1) :
    (sumYPoly N).eval y₀ ≤ -Real.log (1 - (N + 1 : ℝ) * y₀) := by
  have hx_abs : |(N + 1 : ℝ) * y₀| < 1 :=
    abs_lt.mpr ⟨by linarith [mul_nonneg (by positivity : 0 ≤ (N + 1 : ℝ)) hy₀], hlt⟩
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one hx_abs
  have hterm_eq : (fun r : ℕ ↦ ((N + 1 : ℝ) * y₀) ^ (r + 1) / (r + 1 : ℝ)) =
      fun r : ℕ ↦ (((N + 1 : ℝ) ^ (r + 1)) / (r + 1 : ℝ)) * y₀ ^ (r + 1) := by
    ext r; rw [mul_pow]; ring
  rw [hterm_eq] at hlog
  exact (sumYPoly_tsum_bounds N hy₀ hlt).2.trans_eq hlog.tsum_eq

private lemma sumYPoly_coeff_nonneg (N i : ℕ) : 0 ≤ (sumYPoly N).coeff i := by
  rw [sumYPoly_def, finsetSum_coeff]; exact Finset.sum_nonneg fun k _ ↦ yPoly_coeff_nonneg k i

private lemma sumYPoly_coeff_zero (N : ℕ) : (sumYPoly N).coeff 0 = 0 := by
  rw [sumYPoly_def, finsetSum_coeff]; exact Finset.sum_eq_zero fun k _ ↦ yPoly_coeff_zero k

private lemma sumYPoly_coeff_two (N : ℕ) : (sumYPoly N).coeff 2 = (N * (N + 1) / 2 : ℝ) := by
  rw [sumYPoly_def, finsetSum_coeff]; simp_rw [yPoly_coeff_two]
  induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private noncomputable def implicitGapPoly (N : ℕ) : ℝ[X] :=
  X * (sumYPoly N).derivative - sumYPoly N

private lemma implicitGapPoly_eval (N : ℕ) (y₀ : ℝ) :
    (implicitGapPoly N).eval y₀ = y₀ * (sumYPoly N).derivative.eval y₀ - (sumYPoly N).eval y₀ := by
  simp [implicitGapPoly]

private lemma implicitGapPoly_coeff (N i : ℕ) :
    (implicitGapPoly N).coeff i = ((i : ℝ) - 1) * (sumYPoly N).coeff i := by
  rw [implicitGapPoly, coeff_sub]
  rcases i with _ | i
  · simp [sumYPoly_coeff_zero]
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

/-- Power-sum expansion `y₀ S_N'(y₀) - S_N(y₀) = ∑_{r=0}^{2^N - 1} r * s_{N, r+1} * y₀^{r+1}`. -/
theorem implicitGap_eval_eq_sum (N : ℕ) (y₀ : ℝ) :
    y₀ * (sumYPoly N).derivative.eval y₀ - (sumYPoly N).eval y₀ =
      ∑ r ∈ Finset.range (2 ^ N), (r : ℝ) * (sumYPoly N).coeff (r + 1) * y₀ ^ (r + 1) := by
  rw [← implicitGapPoly_eval]
  have hsum_deg : (sumYPoly N).natDegree ≤ 2 ^ N := by
    rw [sumYPoly_def]
    refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    rw [yPoly_natDegree]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hpos_deg : 0 < (sumYPoly N).natDegree := by
    have hc1 : 1 ≤ (sumYPoly N).coeff 1 := by
      rw [sumYPoly_def, finsetSum_coeff]
      have h0 : (yPoly 0).coeff 1 ≤ ∑ k ∈ Finset.range (N + 1), (yPoly k).coeff 1 :=
        Finset.single_le_sum (fun k _ ↦ yPoly_coeff_nonneg k 1) (Finset.mem_range.mpr (by omega))
      rwa [yPoly_coeff_one] at h0
    exact Nat.pos_of_ne_zero (ne_of_gt (lt_of_lt_of_le zero_lt_one
      (le_natDegree_of_ne_zero (by linarith))))
  have hp_deg : (implicitGapPoly N).natDegree < 2 ^ N + 1 := by
    refine Nat.lt_succ_of_le ((natDegree_sub_le _ _).trans (max_le ?_ hsum_deg))
    by_cases hd0 : (sumYPoly N).derivative = 0
    · simp [hd0]
    · rw [natDegree_X_mul hd0]
      exact Nat.succ_le_of_lt ((natDegree_derivative_lt hpos_deg.ne').trans_le hsum_deg)
  rw [eval_eq_sum_range' hp_deg, Finset.sum_range_succ', implicitGapPoly_coeff, sumYPoly_coeff_zero,
    mul_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [implicitGapPoly_coeff]; push_cast; ring

/-- Strict monotonicity of `y ↦ y * S_N'(y) - S_N(y)` on `[0, ∞)` when `1 ≤ N`. -/
theorem strictMonoOn_implicitGap {N : ℕ} (hN : 1 ≤ N) :
    StrictMonoOn (fun y : ℝ ↦ y * (sumYPoly N).derivative.eval y - (sumYPoly N).eval y)
      (Ici 0) := by
  set p : ℝ[X] := implicitGapPoly N
  have hp_coeff2 : p.coeff 2 = (N * (N + 1) / 2 : ℝ) := by
    rw [implicitGapPoly_coeff, sumYPoly_coeff_two]; norm_num
  have hp_coeff_nn : ∀ i : ℕ, 0 ≤ p.coeff i := fun i ↦ by
    rw [implicitGapPoly_coeff]
    rcases i with _ | i
    · simp [sumYPoly_coeff_zero]
    · exact mul_nonneg (by push_cast; linarith) (sumYPoly_coeff_nonneg N (i + 1))
  have hc2_pos : 0 < p.coeff 2 := by
    rw [hp_coeff2]
    exact div_pos (mul_pos (Nat.cast_pos.mpr hN) (by positivity)) (by norm_num)
  have hdeg2 : 2 ≤ p.natDegree := le_natDegree_of_ne_zero hc2_pos.ne'
  intro a ha b hb hab
  dsimp only
  rw [← implicitGapPoly_eval, ← implicitGapPoly_eval, eval_eq_sum_range a, eval_eq_sum_range b]
  have hsum_le : ∀ i ∈ Finset.range (p.natDegree + 1), p.coeff i * a ^ i ≤ p.coeff i * b ^ i :=
    fun i _ ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab.le i) (hp_coeff_nn i)
  have h2_mem : 2 ∈ Finset.range (p.natDegree + 1) := Finset.mem_range.mpr (by omega)
  have h2_lt : p.coeff 2 * a ^ 2 < p.coeff 2 * b ^ 2 :=
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hab ha (by norm_num)) hc2_pos
  exact Finset.sum_lt_sum hsum_le ⟨2, h2_mem, h2_lt⟩

/-- Uniqueness and existence of the optimal initial value `y₀ ≥ 0` solving
`σ^2 = y₀ S_N'(y₀) - S_N(y₀)`. When `N = 0`, `S_0(y₀) = y₀` so the equation reduces to
`σ^2 = 0`; for `1 ≤ N`, `y₀ ↦ y₀ S_N'(y₀) - S_N(y₀)` vanishes at `0`, is strictly increasing on
`[0, ∞)`, and diverges to `+∞`, yielding a unique solution for every `σ : ℝ`. -/
theorem existsUnique_optY0 {N : ℕ} (hN : 1 ≤ N) (σ : ℝ) :
    ∃! y₀ : ℝ, 0 ≤ y₀ ∧ σ ^ 2 = y₀ * (sumYPoly N).derivative.eval y₀ - (sumYPoly N).eval y₀ := by
  set p : ℝ[X] := implicitGapPoly N
  have hp_eq : ∀ y : ℝ, y * (sumYPoly N).derivative.eval y - (sumYPoly N).eval y = p.eval y :=
    fun y ↦ (implicitGapPoly_eval N y).symm
  have hp_coeff2 : p.coeff 2 = (N * (N + 1) / 2 : ℝ) := by
    rw [implicitGapPoly_coeff, sumYPoly_coeff_two]; norm_num
  have hp_coeff_nn : ∀ i : ℕ, 0 ≤ p.coeff i := fun i ↦ by
    rw [implicitGapPoly_coeff]
    rcases i with _ | i
    · simp [sumYPoly_coeff_zero]
    · exact mul_nonneg (by push_cast; linarith) (sumYPoly_coeff_nonneg N (i + 1))
  have hp_eval_eq : ∀ y : ℝ, p.eval y =
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * y ^ i := fun y ↦ eval_eq_sum_range y
  have hc2_pos : 0 < p.coeff 2 := by
    rw [hp_coeff2]
    exact div_pos (mul_pos (Nat.cast_pos.mpr hN) (by positivity)) (by norm_num)
  have hdeg2 : 2 ≤ p.natDegree := le_natDegree_of_ne_zero hc2_pos.ne'
  have hp_strictMono : StrictMonoOn (fun y ↦ p.eval y) (Ici 0) := fun a ha b hb hab ↦ by
    dsimp only; rw [← hp_eq a, ← hp_eq b]; exact strictMonoOn_implicitGap hN ha hb hab
  have hp_zero : p.eval 0 = 0 := by
    rw [← hp_eq 0, sumYPoly_eval, zero_mul, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    clear * -; induction k with | zero => rfl | succ k ih => simp [ySeq_succ, ih]
  have hp_top : ∃ M : ℝ, 0 ≤ M ∧ σ ^ 2 ≤ p.eval M := by
    set M : ℝ := max 1 (|σ| / Real.sqrt (p.coeff 2) + 1)
    have hM_nn : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
    refine ⟨M, hM_nn, ?_⟩
    have hle : p.coeff 2 * M ^ 2 ≤ p.eval M := by
      rw [hp_eval_eq M]
      exact Finset.single_le_sum (fun i _ ↦ mul_nonneg (hp_coeff_nn i) (pow_nonneg hM_nn i))
        (Finset.mem_range.mpr (by omega))
    have hM_ge : |σ| / Real.sqrt (p.coeff 2) ≤ M := by
      linarith [le_max_right (1 : ℝ) (|σ| / Real.sqrt (p.coeff 2) + 1)]
    have hsq_M : σ ^ 2 / p.coeff 2 ≤ M ^ 2 := by
      have h1 : (|σ| / Real.sqrt (p.coeff 2)) ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (by positivity) hM_ge 2
      rwa [div_pow, sq_abs, Real.sq_sqrt hc2_pos.le] at h1
    exact ((div_le_iff₀' hc2_pos).mp hsq_M).trans hle
  obtain ⟨M, hM_nn, hM_ge⟩ := hp_top
  have hmem : σ ^ 2 ∈ Icc (p.eval 0) (p.eval M) := ⟨by rw [hp_zero]; exact sq_nonneg σ, hM_ge⟩
  have hp_cont : Continuous (fun y : ℝ ↦ p.eval y) := by
    simp_rw [hp_eval_eq]
    fun_prop
  obtain ⟨y₀, hy₀_Icc, hy₀_eq⟩ := intermediate_value_Icc hM_nn hp_cont.continuousOn hmem
  refine ⟨y₀, ⟨hy₀_Icc.1, ?_⟩, ?_⟩
  · rw [hp_eq]; exact hy₀_eq.symm
  · rintro y₁ ⟨hy₁_nn, hy₁_eq⟩
    rw [hp_eq] at hy₁_eq
    rcases lt_trichotomy y₁ y₀ with hlt | heq | hgt
    · linarith [hp_strictMono hy₁_nn hy₀_Icc.1 hlt]
    · exact heq
    · linarith [hp_strictMono hy₀_Icc.1 hy₁_nn hgt]

/-- Optimal initial value `optY0 N σ` solving `σ^2 = y₀ S_N'(y₀) - S_N(y₀)` when `1 ≤ N`
(and `0` when `N = 0`). -/
noncomputable def optY0 (N : ℕ) (σ : ℝ) : ℝ :=
  if hN : 1 ≤ N then Classical.choose (existsUnique_optY0 hN σ) else 0

/-- Implicit equation satisfied by `optY0 N σ` for `1 ≤ N`:
`0 ≤ optY0 N σ` and `σ^2 = optY0 N σ * (sumYPoly N).derivative.eval (optY0 N σ) -
(sumYPoly N).eval (optY0 N σ)`. -/
theorem optY0_spec {N : ℕ} (hN : 1 ≤ N) (σ : ℝ) :
    0 ≤ optY0 N σ ∧
      σ ^ 2 = optY0 N σ * (sumYPoly N).derivative.eval (optY0 N σ) -
        (sumYPoly N).eval (optY0 N σ) := by
  unfold optY0
  split_ifs
  exact (Classical.choose_spec (existsUnique_optY0 hN σ)).1

theorem optY0_pos {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : σ ≠ 0) : 0 < optY0 N σ := by
  obtain ⟨hnn, heq⟩ := optY0_spec hN σ
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · exfalso
    rw [← h0, zero_mul, zero_sub, sumYPoly_eval] at heq
    have h0' : (∑ k ∈ Finset.range (N + 1), ySeq 0 k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        clear * -; induction k with | zero => rfl | succ k ih => simp [ySeq_succ, ih]
    rw [h0', neg_zero] at heq
    exact hσ (sq_eq_zero_iff.mp heq)
  · exact hpos

@[simp, grind =]
theorem optY0_zero (N : ℕ) : optY0 N 0 = 0 := by
  by_cases hN : 1 ≤ N
  · unfold optY0
    split_ifs
    refine ((Classical.choose_spec (existsUnique_optY0 hN 0)).2 0 ⟨le_rfl, ?_⟩).symm
    rw [zero_mul, zero_sub, sumYPoly_eval]
    have h0' : (∑ k ∈ Finset.range (N + 1), ySeq 0 k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        clear * -; induction k with | zero => rfl | succ k ih => simp [ySeq_succ, ih]
    simp [h0']
  · simp [optY0, hN]

/-- **Optimal Value of `u_N^𝕃(σ)`**: for every `1 ≤ N` and `σ ≠ 0`, `y₀ = optY0 N σ` satisfies
`(uLBound N σ)^2 = (σ^2 + S_N(y₀)) / ((N + 1) y₀) = S_N'(y₀) / (N + 1)` and hence
`uLBound N σ = √((sumYPoly N).derivative.eval (optY0 N σ) / (N + 1))`. -/
theorem uLBound_eq_sqrt_deriv_div {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : σ ≠ 0) :
    uLBound N σ = Real.sqrt ((sumYPoly N).derivative.eval (optY0 N σ) / (N + 1 : ℝ)) := by
  set y₀ : ℝ := optY0 N σ
  have hy₀_pos : 0 < y₀ := optY0_pos hN hσ
  have hspec := (optY0_spec hN σ).2
  have hobj_eq : (σ ^ 2 + (sumYPoly N).eval y₀) / ((N + 1 : ℝ) * y₀) =
      (sumYPoly N).derivative.eval y₀ / (N + 1 : ℝ) := by
    have h1 : σ ^ 2 + (sumYPoly N).eval y₀ = y₀ * (sumYPoly N).derivative.eval y₀ := by linarith
    rw [h1]
    field_simp [hy₀_pos.ne']
  have hsub_y : ∀ {y : Fin (N + 1) → ℝ}, IsQuadRecSubsol y →
      ∀ k : Fin (N + 1), ySeq (y 0) k.val ≤ y k := fun {y} hy k ↦ by
    induction k using Fin.induction with
    | zero => simp
    | succ k ih =>
      have h1 := hy.2 k
      simp only [Fin.val_succ, Fin.val_castSucc, ySeq_succ] at ih ⊢
      have hyk_nn : 0 ≤ ySeq (y 0) k.val :=
        (ySeq_bounds k.val hy.1.le).1.trans' (mul_nonneg hy.1.le
          (Finset.sum_nonneg fun r _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy.1.le r)))
      have hsq : ySeq (y 0) k.val ^ 2 ≤ y k.castSucc ^ 2 := pow_le_pow_left₀ hyk_nn ih 2
      linarith
  have hsum_y_ge : ∀ {y : Fin (N + 1) → ℝ}, IsQuadRecSubsol y →
      (sumYPoly N).eval (y 0) ≤ ∑ k : Fin (N + 1), y k := fun {y} hy ↦ by
    rw [sumYPoly_eval]
    have hsum1 : ∑ k : Fin (N + 1), ySeq (y 0) k.val =
        ∑ k ∈ Finset.range (N + 1), ySeq (y 0) k :=
      Fin.sum_univ_eq_sum_range (fun k ↦ ySeq (y 0) k) (N + 1)
    rw [← hsum1]
    exact Finset.sum_le_sum fun k _ ↦ hsub_y hy k
  have hmin_y0 : ∀ t : ℝ, 0 < t →
      (σ ^ 2 + (sumYPoly N).eval y₀) / ((N + 1 : ℝ) * y₀) ≤
        (σ ^ 2 + (sumYPoly N).eval t) / ((N + 1 : ℝ) * t) := fun t ht ↦ by
    have hM : 0 < (N + 1 : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hconv_poly :
        y₀ * ((sumYPoly N).eval t - (sumYPoly N).eval y₀) ≥
          y₀ * (sumYPoly N).derivative.eval y₀ * (t - y₀) := by
      have hsum_deg : (sumYPoly N).natDegree < 2 ^ N + 1 := by
        rw [sumYPoly_def]
        refine Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_)
        have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [yPoly_natDegree]
        exact Nat.pow_le_pow_right (by norm_num) hk_le
      have hderiv_eval : (sumYPoly N).derivative.eval y₀ =
          ∑ i ∈ Finset.range (2 ^ N + 1), (i : ℝ) * (sumYPoly N).coeff i * y₀ ^ (i - 1) := by
        have hderiv_deg : (sumYPoly N).derivative.natDegree < 2 ^ N + 1 :=
          (natDegree_derivative_le _).trans_lt (Nat.lt_succ_of_le (by omega))
        rw [eval_eq_sum_range' hderiv_deg, Finset.sum_range_succ (n := 2 ^ N)]
        have hlast : (sumYPoly N).derivative.coeff (2 ^ N) = 0 := by
          rw [coeff_derivative]
          have hzero : (sumYPoly N).coeff (2 ^ N + 1) = 0 :=
            coeff_eq_zero_of_natDegree_lt hsum_deg
          rw [hzero, zero_mul]
        rw [hlast, zero_mul, add_zero]
        symm
        rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [coeff_derivative, Nat.add_sub_cancel]; push_cast; ring
      have heval_t := eval_eq_sum_range' hsum_deg t
      have heval_y0 := eval_eq_sum_range' hsum_deg y₀
      rw [heval_t, heval_y0, hderiv_eval, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rcases i with _ | i
      · simp
      · have hc_nn : 0 ≤ (sumYPoly N).coeff (i + 1) := sumYPoly_coeff_nonneg N (i + 1)
        have hpow_ineq : (i + 1 : ℝ) * y₀ ^ i * (t - y₀) ≤ t ^ (i + 1) - y₀ ^ (i + 1) := by
          clear * - ht hy₀_pos
          induction i with
          | zero => simp
          | succ i ih =>
            have hpow_nn : 0 ≤ t ^ (i + 1) - y₀ ^ (i + 1) - (i + 1 : ℝ) * y₀ ^ i * (t - y₀) := by
              linarith
            have hdiff_prod : 0 ≤ (t - y₀) * (t ^ (i + 1) - y₀ ^ (i + 1)) := by
              rcases le_total y₀ t with hle | hge
              · exact mul_nonneg (sub_nonneg.mpr hle)
                  (sub_nonneg.mpr (pow_le_pow_left₀ hy₀_pos.le hle _))
              · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hge)
                  (sub_nonpos.mpr (pow_le_pow_left₀ ht.le hge _))
            have h1 : 0 ≤ y₀ * (t ^ (i + 1) - y₀ ^ (i + 1) - (i + 1 : ℝ) * y₀ ^ i * (t - y₀)) +
                (t - y₀) * (t ^ (i + 1) - y₀ ^ (i + 1)) :=
              add_nonneg (mul_nonneg hy₀_pos.le hpow_nn) hdiff_prod
            have hid : t ^ (i + 2) - y₀ ^ (i + 2) - (i + 2 : ℝ) * y₀ ^ (i + 1) * (t - y₀) =
                y₀ * (t ^ (i + 1) - y₀ ^ (i + 1) - (i + 1 : ℝ) * y₀ ^ i * (t - y₀)) +
                  (t - y₀) * (t ^ (i + 1) - y₀ ^ (i + 1)) := by
              rw [pow_succ t (i + 1), pow_succ y₀ (i + 1)]; ring
            push_cast at hid ⊢
            linarith
        have h1 : y₀ * ((sumYPoly N).coeff (i + 1) * ((i + 1 : ℝ) * y₀ ^ i * (t - y₀))) ≤
            y₀ * ((sumYPoly N).coeff (i + 1) * (t ^ (i + 1) - y₀ ^ (i + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_ineq hc_nn) hy₀_pos.le
        have h2 : y₀ * ((↑(i + 1) * (sumYPoly N).coeff (i + 1) * y₀ ^ (i + 1 - 1)) * (t - y₀)) =
            y₀ * ((sumYPoly N).coeff (i + 1) * ((i + 1 : ℝ) * y₀ ^ i * (t - y₀))) := by
          rw [Nat.add_sub_cancel]; push_cast; ring
        have h3 : y₀ * ((sumYPoly N).coeff (i + 1) * (t ^ (i + 1) - y₀ ^ (i + 1))) =
            y₀ * ((sumYPoly N).coeff (i + 1) * t ^ (i + 1) -
              (sumYPoly N).coeff (i + 1) * y₀ ^ (i + 1)) := by ring
        linarith
    have hsig_eq : σ ^ 2 + (sumYPoly N).eval y₀ = y₀ * (sumYPoly N).derivative.eval y₀ := by
      linarith
    have hdiff : (σ ^ 2 + (sumYPoly N).eval t) * ((N + 1 : ℝ) * y₀) -
        (σ ^ 2 + (sumYPoly N).eval y₀) * ((N + 1 : ℝ) * t) =
        (N + 1 : ℝ) * (y₀ * ((sumYPoly N).eval t - (sumYPoly N).eval y₀) -
          (σ ^ 2 + (sumYPoly N).eval y₀) * (t - y₀)) := by ring
    rw [← sub_nonneg, hdiff]
    refine mul_nonneg hM.le ?_
    rw [hsig_eq]
    nlinarith
  have hy_sub0 := isQuadRecSubsol_ySeq N hy₀_pos
  have hsum_y0 : (∑ k : Fin (N + 1), ySeq y₀ k.val) = (sumYPoly N).eval y₀ := by
    rw [sumYPoly_eval, Fin.sum_univ_eq_sum_range (fun k ↦ ySeq y₀ k)]
  have hsInf_eq : sInf ((fun y : Fin (N + 1) → ℝ ↦
      (σ ^ 2 + ∑ k : Fin (N + 1), y k) / ((N + 1 : ℝ) * y 0)) '' {y | IsQuadRecSubsol y}) =
      (sumYPoly N).derivative.eval y₀ / (N + 1 : ℝ) := by
    rw [← hobj_eq]
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨1, by rintro _ ⟨z, hz, rfl⟩; exact one_le_quadRecRatio hz σ⟩ ?_
      refine ⟨fun k ↦ ySeq y₀ k.val, hy_sub0, ?_⟩
      simp [hsum_y0]
    · refine le_csInf ((quadRecSubsol_nonempty N).image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      have h1 := hmin_y0 (y 0) hy.1
      have h2 : (σ ^ 2 + (sumYPoly N).eval (y 0)) / ((N + 1 : ℝ) * y 0) ≤
          (σ ^ 2 + ∑ k : Fin (N + 1), y k) / ((N + 1 : ℝ) * y 0) :=
        div_le_div_of_nonneg_right (by linarith [hsum_y_ge hy])
          (mul_pos (by positivity) hy.1).le
      exact h1.trans h2
  rw [uLBound_def, hsInf_eq]

/-- **Erratum Counterexample to `\label{thm:optimal-bound-z}`**: at `N = 1` and `σ = 1 / 2`,
`uLBound 1 (1 / 2) = √(3 / 2)`, whereas `√(S_1'(optY0 1 (1 / 2))) = √3` (missing the `N + 1 = 2`
denominator factor). -/
theorem uLBound_ne_sqrt_deriv_counterexample :
    uLBound 1 (1 / 2 : ℝ) = Real.sqrt (3 / 2 : ℝ) ∧
      uLBound 1 (1 / 2 : ℝ) ≠ Real.sqrt ((sumYPoly 1).derivative.eval (optY0 1 (1 / 2 : ℝ))) := by
  have hS1 : sumYPoly 1 = X + (X + X ^ 2) := by
    rw [sumYPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, yPoly_zero, yPoly_succ, yPoly_zero]
  have hdS1 : (sumYPoly 1).derivative = C 2 + C 2 * X := by
    rw [hS1, derivative_add, derivative_add, derivative_X, derivative_X_sq]
    have hc2 : (2 : ℝ[X]) = C 2 := by rw [map_ofNat]
    rw [← hc2]
    ring
  have hy0_eq : optY0 1 (1 / 2 : ℝ) = 1 / 2 := by
    have huniq := (Classical.choose_spec (existsUnique_optY0 (N := 1) le_rfl (1 / 2 : ℝ))).2
    have hopt : optY0 1 (1 / 2 : ℝ) =
        Classical.choose (existsUnique_optY0 (N := 1) le_rfl (1 / 2 : ℝ)) := by
      unfold optY0
      simp only [le_rfl, ↓reduceDIte]
    rw [hopt]
    refine (huniq (1 / 2 : ℝ) ⟨by norm_num, ?_⟩).symm
    rw [hdS1, hS1]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
    norm_num
  have huL : uLBound 1 (1 / 2 : ℝ) = Real.sqrt (3 / 2 : ℝ) := by
    rw [uLBound_eq_sqrt_deriv_div le_rfl (by norm_num), hy0_eq, hdS1]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    norm_num
  refine ⟨huL, ?_⟩
  rw [huL, hy0_eq, hdS1]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  norm_num
  intro heq
  have hsq : (Real.sqrt 3 / Real.sqrt 2) ^ 2 = Real.sqrt 3 ^ 2 := congrArg (· ^ 2) heq
  rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Optimal conic profile `α^𝕃` induced by `y_k = ySeq (optY0 N (γ / L)) k` when `1 ≤ N` and
`γ ≠ 0`, and `alphaNoiseless R L N` when `γ = 0` or `N = 0`. -/
noncomputable def alphaL (R L γ : ℝ) (N : ℕ) (k : Fin N) : ℝ :=
  if _ : 1 ≤ N ∧ γ ≠ 0 then
    quadRecAlpha R L (fun i : Fin (N + 1) ↦ ySeq (optY0 N (γ / L)) i.val) (γ / L) k
  else
    alphaNoiseless R L N k

/-- Definitional unfolding of `alphaL`. -/
theorem alphaL_def (R L γ : ℝ) (N : ℕ) (k : Fin N) :
    alphaL R L γ N k =
      if _ : 1 ≤ N ∧ γ ≠ 0 then
        quadRecAlpha R L (fun i : Fin (N + 1) ↦ ySeq (optY0 N (γ / L)) i.val) (γ / L) k
      else
        alphaNoiseless R L N k := rfl

theorem alphaL_nonneg {R L γ : ℝ} (hR : 0 ≤ R) (hL : 0 < L) {N : ℕ} (k : Fin N) :
    0 ≤ alphaL R L γ N k := by
  unfold alphaL
  split_ifs with hcond
  · rw [quadRecAlpha_apply]
    have hy0 : 0 < optY0 N (γ / L) := optY0_pos hcond.1 (div_ne_zero hcond.2 hL.ne')
    have hy_sub := isQuadRecSubsol_ySeq N hy0
    have hyk : 0 < ySeq (optY0 N (γ / L)) k.castSucc.val := hy_sub.pos k.castSucc
    have hU : 0 < quadRecFactor (fun i : Fin (N + 1) ↦ ySeq (optY0 N (γ / L)) i.val) (γ / L) :=
      lt_of_lt_of_le zero_lt_one (one_le_quadRecFactor hy_sub (γ / L))
    have hd : 0 ≤ (N - k.val : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr k.isLt.le)
    have hsM : 0 < Real.sqrt (N + 1) := Real.sqrt_pos.mpr (by positivity)
    exact mul_nonneg (div_nonneg (mul_nonneg hR hd) (mul_nonneg hL.le (pow_nonneg hsM.le 3)))
      (div_nonneg hyk.le (mul_pos hy0 hU).le)
  · rw [alphaNoiseless_apply]
    exact div_nonneg (mul_nonneg hR (sub_nonneg.mpr (Nat.cast_le.mpr k.isLt.le)))
      (by positivity)

/-- **Optimal `u_N^𝕃(γ / L)` Suboptimality Guarantee**:
for `0 < R` and `0 < L`, every schedule `s ∈ admissibleClass (alphaL R L γ N)` satisfies
`f(x_{N+1}) - minVal f ≤ (R * L / √(N + 1)) * uLBound N (γ / L)` along all adversarial trajectories
within error budget `∑_{j=0}^{N-1} ‖e_j‖^2 ≤ γ^2`. -/
theorem suboptimality_le_uLBound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} {R L γ : ℝ} (hR : 0 < R) (hL : 0 < L)
    {s : StepSchedule N} (hs : s ∈ admissibleClass (alphaL R L γ N)) {x₀ : E} {f : E → ℝ}
    (hf : f ∈ problemClass R L x₀) {x g : Fin (N + 2) → E} {e : Fin N → E}
    (htraj : IsAdversarialSubgradTraj f s x₀ x g e)
    (hbudget : ∑ j : Fin N, ‖e j‖ ^ 2 ≤ γ ^ 2) :
    f (x (Fin.last (N + 1))) - minVal f ≤
      (R * L / Real.sqrt (N + 1)) * uLBound N (γ / L) := by
  by_cases hcond : 1 ≤ N ∧ γ ≠ 0
  · have hα_eq : alphaL R L γ N =
        quadRecAlpha R L (fun i : Fin (N + 1) ↦ ySeq (optY0 N (γ / L)) i.val) (γ / L) := by
      ext k; simp [alphaL_def, hcond]
    rw [hα_eq] at hs
    have hy0 : 0 < optY0 N (γ / L) := optY0_pos hcond.1 (div_ne_zero hcond.2 hL.ne')
    have hy_sub := isQuadRecSubsol_ySeq N hy0
    have hfac_eq : quadRecFactor (fun i : Fin (N + 1) ↦ ySeq (optY0 N (γ / L)) i.val) (γ / L) =
        uLBound N (γ / L) := by
      rw [uLBound_eq_sqrt_deriv_div hcond.1 (div_ne_zero hcond.2 hL.ne'), quadRecFactor_def]
      congr 1
      have hsum_y0 : (∑ k : Fin (N + 1), ySeq (optY0 N (γ / L)) k.val) =
          (sumYPoly N).eval (optY0 N (γ / L)) := by
        rw [sumYPoly_eval, Fin.sum_univ_eq_sum_range (fun k ↦ ySeq (optY0 N (γ / L)) k)]
      rw [hsum_y0]
      change ((γ / L) ^ 2 + (sumYPoly N).eval (optY0 N (γ / L))) /
          ((N + 1 : ℝ) * optY0 N (γ / L)) = _
      have hspec := (optY0_spec hcond.1 (γ / L)).2
      have h1 : (γ / L) ^ 2 + (sumYPoly N).eval (optY0 N (γ / L)) =
          optY0 N (γ / L) * (sumYPoly N).derivative.eval (optY0 N (γ / L)) := by linarith
      rw [h1]
      field_simp [hy0.ne']
    rw [← hfac_eq]
    exact suboptimality_le_of_quadRecSubsol hR hL hy_sub hs hf htraj hbudget
  · rw [not_and_or, not_le, Nat.lt_one_iff, not_ne_iff] at hcond
    rcases hcond with rfl | rfl
    · have he_zero : e = 0 := by ext j; exact Fin.elim0 j
      subst he_zero
      have hα_eq : alphaL R L γ 0 = alphaNoiseless R L 0 := by ext k; exact Fin.elim0 k
      rw [hα_eq] at hs
      have hsub := suboptimality_alphaNoiseless_le hR hL hs hf htraj
      have huL_ge : 1 ≤ uLBound 0 (γ / L) :=
        (one_le_uSBound 0 (γ / L)).trans (uSBound_le_uLBound 0 (γ / L))
      have hpos : 0 ≤ R * L / Real.sqrt ((0 : ℕ) + 1) := by positivity
      calc f (x (Fin.last ((0 : ℕ) + 1))) - minVal f
          ≤ R * L / Real.sqrt ((0 : ℕ) + 1) := hsub
        _ = (R * L / Real.sqrt ((0 : ℕ) + 1)) * 1 := (mul_one _).symm
        _ ≤ (R * L / Real.sqrt ((0 : ℕ) + 1)) * uLBound 0 (γ / L) :=
            mul_le_mul_of_nonneg_left huL_ge hpos
    · have he_zero : e = 0 := by
        ext j
        have hj_le : ‖e j‖ ^ 2 ≤ 0 := by
          calc ‖e j‖ ^ 2 ≤ ∑ i : Fin N, ‖e i‖ ^ 2 :=
              Finset.single_le_sum (fun i _ ↦ sq_nonneg (‖e i‖)) (Finset.mem_univ j)
            _ ≤ 0 ^ 2 := hbudget
            _ = 0 := by norm_num
        have h0 : ‖e j‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hj_le (sq_nonneg _))
        exact norm_eq_zero.mp h0
      subst he_zero
      have hα_eq : alphaL R L 0 N = alphaNoiseless R L N := by
        ext k; simp [alphaL_def]
      rw [hα_eq] at hs
      rw [zero_div, uLBound_zero_eq_one, mul_one]
      exact suboptimality_alphaNoiseless_le hR hL hs hf htraj


end Papers.arxiv_2510_03072

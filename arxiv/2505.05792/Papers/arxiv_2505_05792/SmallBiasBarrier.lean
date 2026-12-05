module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianyi Zeng, "On the Stability Barrier of
   Hermite Type Discretizations of Advection Equations", arXiv:2505.05792 (v1),
   https://arxiv.org/abs/2505.05792. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.HermiteInterpolation
public import PaperLib.NumericalAnalysis.FiniteDifference.HybridVariable
public import Papers.arxiv_2505_05792.BinomialCosineSums
public import Papers.arxiv_2505_05792.HermiteWenoWeights
public import Papers.arxiv_2505_05792.Preliminaries
public import Papers.arxiv_2505_05792.CombinatorialReH
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Bias Stability Barrier (`4 ≤ L - R ≤ 7`) for Hybrid-Variable Methods

Formalization of Section 3.3 (Theorem 3.2, lines 19–21 and 309–510 of `section_bar.tex`) of
Xianyi Zeng,
*"On the Stability Barrier of Hermite Type Discretizations of Advection Equations"*
(`arXiv:2505.05792`, `arXiv:2505.05792v1`), proving $\mathrm{Re}\,H(\pi) < 0$ and instability for
$4 \le L - R \le 7$.

## Main declarations

- **Boundary derivatives**: `contDiff_symmBinomialCosSum`,
  `iteratedDeriv_add_two_symmBinomialCosSum`, `iteratedDeriv_four_symmBinomialCosSum`,
  `iteratedDeriv_six_symmBinomialCosSum`, `iteratedDeriv_even_symmBinomialCosSum_pi`,
  `iteratedDeriv_even_symmBinomialCosSum_two_mul_pi`,
  `iteratedDeriv_even_symmBinomialCosSum_two_mul_add_one_pi`.
- **Explicit `q`-coefficients ($m \in \{2, 3\}$)**: `risingBinomPoly_one`–`_four`,
  `symmEvenPoly_{two,three}_coeffs`, `checkEvenPoly_two_coeffs`,
  `checkEvenPoly_three_coeff_two`, `checkEvenPoly_three_coeff_two_printed_ne`,
  `checkEvenPoly_three_coeff_zero_and_four`, `hatEvenPoly_{two,three}_coeffs`,
  `tildeEvenPoly_{two,three}_coeffs`, `contEvenOddEvenPoly_{two,three}_coeffs`.
- **Exact $\mathrm{Re}\,H(\pi)$ & negativity**: `re_hvSymbolH_pi_{4_even,6_even,4_odd,6_odd}`,
  `re_hvSymbolH_pi_{5_odd,7_odd,5_tilde,7_tilde,5_even_odd,7_even_odd}`,
  `not_isContinuousStencil_paper_{5,7}`, and `re_hvSymbolH_pi_{6_odd,7_odd,5_tilde}_printed_ne`.
- **Main barrier (`thm:bar_pi`)**: `thm_bar_pi`, `thm_bar_pi_continuous`, and `thm_bar_pi_nat`.

## Formalization notes

1. **`section_bar.tex`, lines 411–415 (`\check{q}_{t,3;1}` & Item 4)**:
   $\check{q}_{t,3;1} = \frac{2(2t+5)(10t^2+50t+57)}{(t+1)(t+2)^2(t+3)^2(t+4)}$
   (`checkEvenPoly_three_coeff_two_printed_ne`: `95/24 ≠ 85/24` at $t = 0$) and
   $\mathrm{Re}\,H(\pi) = -\frac{4(t+5)(2t+5)(2t+7)}{(t+1)(t+2)(t+3)(t+4)\binom{2t+7}{t+3}} < 0$
   (`re_hvSymbolH_pi_6_odd_printed_ne`: `-5/6 ≠ -29/42` at $t = 0$).
2. **`section_bar.tex`, lines 459 & 480 (Items 6 & 7)**:
   Printed formulas replace $(t+5)$ by $(2t+5)$ (`re_hvSymbolH_pi_7_odd_printed_ne`,
   `re_hvSymbolH_pi_5_tilde_printed_ne`: `-1/10 ≠ -7/60` at $t = 1$); both remain $< 0$.
3. **`section_bar.tex`, lines 322 & 465–505 (Items 7 & 8 stencil continuity)**:
   $(t+4,t+1,t+2,t)$ and $(t+5,t+1,t+3,t)$ have $l - l' = 2$; the continuous stencils are
   $(t+3,t+1,t+3,t)$ and $(t+4,t+1,t+4,t)$ (`re_hvSymbolH_pi_{5,7}_even_odd`).
-/

@[expose] public section

open NumericalAnalysis Polynomial
open scoped Polynomial

namespace Papers.arxiv_2505_05792

/-! ### 1. Smoothness, Higher-Order ODEs, and Boundary Derivatives at `θ = π` -/

section SymmCosDerivatives

private lemma symmBinomialCosSum_eq_finset_sum (M N : ℕ) :
    symmBinomialCosSum M N = fun θ : ℝ ↦
      ∑ k ∈ Finset.Icc (-((M + M + N : ℕ) : ℤ)) ((M + M + N : ℕ) : ℤ),
        (intChoose M (N - k) : ℝ) * (intChoose M (N + k) : ℝ) * Real.cos (k * θ) := by
  ext θ; rw [symmBinomialCosSum_eq_paperBinomCos, paperBinomCos_def]
  exact binomialCosSum_eq_sum_Icc M M N θ (B := ((M + M + N : ℕ) : ℤ))
    (by simp [Int.natAbs_natCast])

/-- Smoothness (`ContDiff ℝ ⊤`) of `symmBinomialCosSum M N` for all $M, N \in \mathbb{N}$. -/
theorem contDiff_symmBinomialCosSum (M N : ℕ) : ContDiff ℝ ⊤ (symmBinomialCosSum M N) := by
  rw [symmBinomialCosSum_eq_finset_sum]
  exact ContDiff.sum fun k _ ↦
    contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

private lemma symmBinomialCosSum_zero_right (M : ℕ) :
    symmBinomialCosSum M 0 = fun _ : ℝ ↦ 1 := by
  ext θ; rw [symmBinomialCosSum_eq_finset_sum]; dsimp only
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0; rcases lt_trichotomy k 0 with hk | rfl | hk
    · rw [intChoose_of_neg M (by omega : ((0 : ℕ) : ℤ) + k < 0)]; simp
    · exact absurd rfl hk0
    · rw [intChoose_of_neg M (by omega : ((0 : ℕ) : ℤ) - k < 0)]; simp
  · exact fun hm ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hm

private lemma symmBinomialCosSum_zero_left {N : ℕ} (hN : 1 ≤ N) :
    symmBinomialCosSum 0 N = fun _ : ℝ ↦ 0 := by
  ext θ; rw [symmBinomialCosSum_eq_finset_sum]; dsimp only
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases le_total k 0 with hk | hk
  · rw [intChoose_eq_zero_of_lt 0 (by omega : ((0 : ℕ) : ℤ) < (N : ℤ) - k)]; simp
  · rw [intChoose_eq_zero_of_lt 0 (by omega : ((0 : ℕ) : ℤ) < (N : ℤ) + k)]; simp

/-- Higher-order ODE step recurrence for `symmBinomialCosSum M N` ($M, N \ge 1$):
$C_{M,N}^{(k+2)}(\theta) = M^2 C_{M-1,N-1}^{(k)}(\theta) - N^2 C_{M,N}^{(k)}(\theta)$. -/
theorem iteratedDeriv_add_two_symmBinomialCosSum {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (k : ℕ) (θ : ℝ) :
    iteratedDeriv (k + 2) (symmBinomialCosSum M N) θ =
      (M : ℝ) ^ 2 * iteratedDeriv k (symmBinomialCosSum (M - 1) (N - 1)) θ -
        (N : ℝ) ^ 2 * iteratedDeriv k (symmBinomialCosSum M N) θ := by
  have h2 : iteratedDeriv 2 (symmBinomialCosSum M N) =
      (fun t : ℝ ↦ (M : ℝ) ^ 2 * symmBinomialCosSum (M - 1) (N - 1) t) -
        (fun t : ℝ ↦ (N : ℝ) ^ 2 * symmBinomialCosSum M N t) :=
    funext fun t ↦ symmBinomialCosSum_secondDeriv hM hN t
  have hiter : iteratedDeriv (k + 2) (symmBinomialCosSum M N) θ =
      iteratedDeriv k (iteratedDeriv 2 (symmBinomialCosSum M N)) θ := by
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
      Function.iterate_add_apply]
  rw [hiter, h2, iteratedDeriv_sub
      ((contDiff_const.mul (contDiff_symmBinomialCosSum (M - 1) (N - 1))).contDiffAt.of_le le_top)
      ((contDiff_const.mul (contDiff_symmBinomialCosSum M N)).contDiffAt.of_le le_top),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]

/-- Fourth-order ODE recurrence for `symmBinomialCosSum M N` ($M, N \ge 2$). -/
theorem iteratedDeriv_four_symmBinomialCosSum {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) (θ : ℝ) :
    iteratedDeriv 4 (symmBinomialCosSum M N) θ =
      (M : ℝ) ^ 2 * ((M : ℝ) - 1) ^ 2 * symmBinomialCosSum (M - 2) (N - 2) θ -
        (M : ℝ) ^ 2 * (((N : ℝ) - 1) ^ 2 + (N : ℝ) ^ 2) *
          symmBinomialCosSum (M - 1) (N - 1) θ + (N : ℝ) ^ 4 * symmBinomialCosSum M N θ := by
  rw [iteratedDeriv_add_two_symmBinomialCosSum (by omega) (by omega) 2 θ,
    symmBinomialCosSum_secondDeriv (by omega) (by omega) θ,
    symmBinomialCosSum_secondDeriv (by omega) (by omega) θ,
    show M - 1 - 1 = M - 2 by omega, show N - 1 - 1 = N - 2 by omega,
    Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  ring

/-- Sixth-order ODE recurrence for `symmBinomialCosSum M N` ($M, N \ge 3$). -/
theorem iteratedDeriv_six_symmBinomialCosSum {M N : ℕ} (hM : 3 ≤ M) (hN : 3 ≤ N) (θ : ℝ) :
    iteratedDeriv 6 (symmBinomialCosSum M N) θ =
      (M : ℝ) ^ 2 * ((M : ℝ) - 1) ^ 2 * ((M : ℝ) - 2) ^ 2 *
          symmBinomialCosSum (M - 3) (N - 3) θ -
        (M : ℝ) ^ 2 * ((M : ℝ) - 1) ^ 2 *
          (((N : ℝ) - 2) ^ 2 + ((N : ℝ) - 1) ^ 2 + (N : ℝ) ^ 2) *
          symmBinomialCosSum (M - 2) (N - 2) θ +
        (M : ℝ) ^ 2 * (((N : ℝ) - 1) ^ 4 + ((N : ℝ) - 1) ^ 2 * (N : ℝ) ^ 2 +
          (N : ℝ) ^ 4) * symmBinomialCosSum (M - 1) (N - 1) θ -
        (N : ℝ) ^ 6 * symmBinomialCosSum M N θ := by
  rw [iteratedDeriv_add_two_symmBinomialCosSum (by omega) (by omega) 4 θ,
    iteratedDeriv_four_symmBinomialCosSum (by omega) (by omega) θ,
    iteratedDeriv_four_symmBinomialCosSum (by omega) (by omega) θ,
    show M - 1 - 2 = M - 3 by omega, show N - 1 - 2 = N - 3 by omega,
    show M - 1 - 1 = M - 2 by omega, show N - 1 - 1 = N - 2 by omega,
    Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  ring

private lemma mul_choose_sub_one {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    (M : ℝ) * ((M - 1).choose (N - 1) : ℝ) = (N : ℝ) * (M.choose N : ℝ) := by
  have h := Nat.add_one_mul_choose_eq (M - 1) (N - 1)
  rw [Nat.sub_add_cancel hM, Nat.sub_add_cancel hN] at h; exact_mod_cast h.trans (mul_comm _ _)

private lemma iteratedDeriv_step_pi (M N k : ℕ) (f g : ℝ → ℝ → ℝ)
    (hrec : ∀ m n : ℕ, iteratedDeriv k (symmBinomialCosSum m n) Real.pi =
      (m.choose n : ℝ) * f m n)
    (hpoly : ∀ m n : ℝ, m * n * f (m - 1) (n - 1) - n ^ 2 * f m n = g m n)
    (hg0 : ∀ m : ℝ, g m 0 = 0) :
    iteratedDeriv (k + 2) (symmBinomialCosSum M N) Real.pi = (M.choose N : ℝ) * g M N := by
  rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hN
  · rw [symmBinomialCosSum_zero_right, iteratedDeriv_const]; simp [hg0]
  rcases eq_or_lt_of_le (Nat.zero_le M) with rfl | hM
  · rw [symmBinomialCosSum_zero_left hN, iteratedDeriv_const, Nat.choose_eq_zero_of_lt hN]; simp
  rw [iteratedDeriv_add_two_symmBinomialCosSum hM hN k Real.pi, hrec (M - 1) (N - 1), hrec M N,
    Nat.cast_sub hM, Nat.cast_sub hN, Nat.cast_one]
  linear_combination (M : ℝ) * f ((M : ℝ) - 1) ((N : ℝ) - 1) * mul_choose_sub_one hM hN +
    (M.choose N : ℝ) * hpoly (M : ℝ) (N : ℝ)

/-- Unified closed-form evaluation of `iteratedDeriv (2 * j) (symmBinomialCosSum M N) Real.pi`
for $j \le 3$ on general $M, N \in \mathbb{N}$. -/
theorem iteratedDeriv_even_symmBinomialCosSum_pi (M N : ℕ) {j : ℕ} (hj : j ≤ 3) :
    iteratedDeriv (2 * j) (symmBinomialCosSum M N) Real.pi =
      (M.choose N : ℝ) * match j with
        | 0 => 1 | 1 => (N : ℝ) * ((M : ℝ) - (N : ℝ))
        | 2 => (M : ℝ) * ((M : ℝ) - 1) * (N : ℝ) * ((N : ℝ) - 1) -
            (M : ℝ) * (N : ℝ) * (((N : ℝ) - 1) ^ 2 + (N : ℝ) ^ 2) + (N : ℝ) ^ 4
        | _ => (M : ℝ) * ((M : ℝ) - 1) * ((M : ℝ) - 2) *
              (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) -
            (M : ℝ) * ((M : ℝ) - 1) * (N : ℝ) * ((N : ℝ) - 1) *
              (((N : ℝ) - 2) ^ 2 + ((N : ℝ) - 1) ^ 2 + (N : ℝ) ^ 2) +
            (M : ℝ) * (N : ℝ) * (((N : ℝ) - 1) ^ 4 + ((N : ℝ) - 1) ^ 2 * (N : ℝ) ^ 2 +
              (N : ℝ) ^ 4) - (N : ℝ) ^ 6 := by
  let f2 : ℝ → ℝ → ℝ := fun x y ↦ y * (x - y)
  let f4 : ℝ → ℝ → ℝ := fun x y ↦
    x * (x - 1) * y * (y - 1) - x * y * ((y - 1) ^ 2 + y ^ 2) + y ^ 4
  let f6 : ℝ → ℝ → ℝ := fun x y ↦ x * (x - 1) * (x - 2) * y * (y - 1) * (y - 2) -
    x * (x - 1) * y * (y - 1) * ((y - 2) ^ 2 + (y - 1) ^ 2 + y ^ 2) +
    x * y * ((y - 1) ^ 4 + (y - 1) ^ 2 * y ^ 2 + y ^ 4) - y ^ 6
  have h0 : ∀ m n : ℕ, iteratedDeriv 0 (symmBinomialCosSum m n) Real.pi =
      (m.choose n : ℝ) * 1 := fun m n ↦ by simp [symmBinomialCosSum_at_pi]
  have h2 : ∀ m n : ℕ, iteratedDeriv 2 (symmBinomialCosSum m n) Real.pi =
      (m.choose n : ℝ) * f2 m n := fun m n ↦
    iteratedDeriv_step_pi m n 0 (fun _ _ ↦ 1) f2 h0 (fun _ _ ↦ by ring) (fun _ ↦ by ring)
  have h4 : ∀ m n : ℕ, iteratedDeriv 4 (symmBinomialCosSum m n) Real.pi =
      (m.choose n : ℝ) * f4 m n := fun m n ↦
    iteratedDeriv_step_pi m n 2 f2 f4 h2 (fun _ _ ↦ by dsimp [f2, f4]; ring)
      (fun _ ↦ by dsimp [f4]; ring)
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · exact h0 M N
  · exact h2 M N
  · exact h4 M N
  · exact iteratedDeriv_step_pi M N 4 f4 f6 h4 (fun _ _ ↦ by dsimp [f4, f6]; ring)
      (fun _ ↦ by dsimp [f6]; ring)

/-- Specialized even-order derivatives at $\theta = \pi$ for $M = 2N$ ($j \le 3$):
gives factors $1$, $N^2$, $N^3(N - 2)$, and $N^3(N^3 - 6N^2 + 8N - 2)$. -/
theorem iteratedDeriv_even_symmBinomialCosSum_two_mul_pi (N : ℕ) {j : ℕ} (hj : j ≤ 3) :
    iteratedDeriv (2 * j) (symmBinomialCosSum (2 * N) N) Real.pi =
      ((2 * N).choose N : ℝ) * match j with
        | 0 => 1 | 1 => (N : ℝ) ^ 2 | 2 => (N : ℝ) ^ 3 * ((N : ℝ) - 2)
        | _ => (N : ℝ) ^ 3 * ((N : ℝ) ^ 3 - 6 * (N : ℝ) ^ 2 + 8 * (N : ℝ) - 2) := by
  rw [iteratedDeriv_even_symmBinomialCosSum_pi (2 * N) N hj]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
    (try rfl) <;> (push_cast; ring)

/-- Specialized even-order derivatives at $\theta = \pi$ for $M = 2N + 1$ ($j \le 3$):
gives factors $1$, $N(N+1)$, $N(N+1)(N^2 - N - 1)$, and $N(N+1)(N^4 - 4N^3 + 3N + 1)$. -/
theorem iteratedDeriv_even_symmBinomialCosSum_two_mul_add_one_pi (N : ℕ) {j : ℕ} (hj : j ≤ 3) :
    iteratedDeriv (2 * j) (symmBinomialCosSum (2 * N + 1) N) Real.pi =
      ((2 * N + 1).choose N : ℝ) * match j with
        | 0 => 1 | 1 => (N : ℝ) * ((N : ℝ) + 1)
        | 2 => (N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) ^ 2 - (N : ℝ) - 1)
        | _ => (N : ℝ) * ((N : ℝ) + 1) *
            ((N : ℝ) ^ 4 - 4 * (N : ℝ) ^ 3 + 3 * (N : ℝ) + 1) := by
  rw [iteratedDeriv_even_symmBinomialCosSum_pi (2 * N + 1) N hj]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
    (try rfl) <;> (push_cast; ring)

end SymmCosDerivatives

/-! ### 2. Explicit `q`-Polynomial Coefficient Evaluations for `m ∈ {2, 3}` -/

section QPolyCoeffs

private noncomputable def poly4 (c₀ c₁ c₂ c₃ c₄ : ℝ) : Polynomial ℝ :=
  C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3 + C c₄ * X ^ 4

private lemma poly4_mul_linear (c₀ c₁ c₂ c₃ a : ℝ) :
    poly4 c₀ c₁ c₂ c₃ 0 * (X + C a) =
      poly4 (a * c₀) (c₀ + a * c₁) (c₁ + a * c₂) (c₂ + a * c₃) c₃ := by
  simp only [poly4, C_0, zero_mul, add_zero, C_add, C_mul]; ring

/-- Closed-form degree-1 expansion of `risingBinomPoly r 1`. -/
theorem risingBinomPoly_one (r : ℕ) : risingBinomPoly r 1 = X + C ((r : ℝ) + 1) := by
  rw [risingBinomPoly_succ, risingBinomPoly_zero, one_mul]
  simp only [Nat.cast_add, Nat.cast_one, add_zero]

private lemma risingBinomPoly_two_poly4 (r : ℕ) :
    risingBinomPoly r 2 = poly4 (((r : ℝ) + 1) * ((r : ℝ) + 2)) (2 * (r : ℝ) + 3) 1 0 0 := by
  rw [risingBinomPoly_succ, risingBinomPoly_one, show X + C ((r : ℝ) + 1) =
    poly4 ((r : ℝ) + 1) 1 0 0 0 by simp only [poly4, C_0, C_1, zero_mul, one_mul, add_zero]; ring]
  simp only [Nat.cast_add, Nat.cast_one, add_assoc]; rw [poly4_mul_linear]; congr 1 <;> ring

/-- Closed-form quadratic expansion of `risingBinomPoly r 2`. -/
theorem risingBinomPoly_two (r : ℕ) :
    risingBinomPoly r 2 =
      X ^ 2 + C (2 * (r : ℝ) + 3) * X + C (((r : ℝ) + 1) * ((r : ℝ) + 2)) := by
  rw [risingBinomPoly_two_poly4]; simp only [poly4, C_0, C_1, zero_mul, one_mul, add_zero]; ring

private lemma risingBinomPoly_three_poly4 (r : ℕ) :
    risingBinomPoly r 3 = poly4 (((r : ℝ) + 1) * ((r : ℝ) + 2) * ((r : ℝ) + 3))
        (3 * (r : ℝ) ^ 2 + 12 * (r : ℝ) + 11) (3 * (r : ℝ) + 6) 1 0 := by
  rw [risingBinomPoly_succ, risingBinomPoly_two_poly4]
  simp only [Nat.cast_add, Nat.cast_one, add_assoc]; rw [poly4_mul_linear]; congr 1 <;> ring

/-- Closed-form cubic expansion of `risingBinomPoly r 3`. -/
theorem risingBinomPoly_three (r : ℕ) :
    risingBinomPoly r 3 = X ^ 3 + C (3 * (r : ℝ) + 6) * X ^ 2 +
      C (3 * (r : ℝ) ^ 2 + 12 * (r : ℝ) + 11) * X +
      C (((r : ℝ) + 1) * ((r : ℝ) + 2) * ((r : ℝ) + 3)) := by
  rw [risingBinomPoly_three_poly4]; simp only [poly4, C_0, C_1, zero_mul, one_mul, add_zero]; ring

private lemma risingBinomPoly_four_poly4 (r : ℕ) :
    risingBinomPoly r 4 =
      poly4 (((r : ℝ) + 1) * ((r : ℝ) + 2) * ((r : ℝ) + 3) * ((r : ℝ) + 4))
        (4 * (r : ℝ) ^ 3 + 30 * (r : ℝ) ^ 2 + 70 * (r : ℝ) + 50)
        (6 * (r : ℝ) ^ 2 + 30 * (r : ℝ) + 35) (4 * (r : ℝ) + 10) 1 := by
  rw [risingBinomPoly_succ, risingBinomPoly_three_poly4]
  simp only [Nat.cast_add, Nat.cast_one, add_assoc]; rw [poly4_mul_linear]; congr 1 <;> ring

/-- Closed-form quartic expansion of `risingBinomPoly r 4`. -/
theorem risingBinomPoly_four (r : ℕ) :
    risingBinomPoly r 4 = X ^ 4 + C (4 * (r : ℝ) + 10) * X ^ 3 +
      C (6 * (r : ℝ) ^ 2 + 30 * (r : ℝ) + 35) * X ^ 2 +
      C (4 * (r : ℝ) ^ 3 + 30 * (r : ℝ) ^ 2 + 70 * (r : ℝ) + 50) * X +
      C (((r : ℝ) + 1) * ((r : ℝ) + 2) * ((r : ℝ) + 3) * ((r : ℝ) + 4)) := by
  rw [risingBinomPoly_four_poly4]; simp only [poly4, C_1, one_mul]; ring

private lemma coeff_two_mul_oddPartEvenPoly (A : Polynomial ℝ) (d j : ℕ) (hjd : j ≤ d) :
    (oddPartEvenPoly A d).coeff (2 * j) = 2 * A.coeff (2 * j + 1) := by
  rw [oddPartEvenPoly_def, finsetSum_coeff, Finset.sum_eq_single j]
  · rw [coeff_C_mul, coeff_X_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
  · intro i _ hij
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd (by omega) hij), mul_zero]
  · intro hj_mem; exact absurd (Finset.mem_range.mpr (by omega)) hj_mem

private lemma poly4_mul_eq (a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : ℝ) :
    poly4 a₀ a₁ a₂ a₃ a₄ * poly4 b₀ b₁ b₂ b₃ b₄ =
      C (a₀ * b₀) + C (a₀ * b₁ + a₁ * b₀) * X +
      C (a₀ * b₂ + a₁ * b₁ + a₂ * b₀) * X ^ 2 +
      C (a₀ * b₃ + a₁ * b₂ + a₂ * b₁ + a₃ * b₀) * X ^ 3 +
      C (a₀ * b₄ + a₁ * b₃ + a₂ * b₂ + a₃ * b₁ + a₄ * b₀) * X ^ 4 +
      C (a₁ * b₄ + a₂ * b₃ + a₃ * b₂ + a₄ * b₁) * X ^ 5 +
      C (a₂ * b₄ + a₃ * b₃ + a₄ * b₂) * X ^ 6 +
      C (a₃ * b₄ + a₄ * b₃) * X ^ 7 + C (a₄ * b₄) * X ^ 8 := by
  simp only [poly4, C_add, C_mul]; ring

private lemma scale_poly4_coeff (s a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : ℝ) (d j : ℕ) (hj : j ≤ 3)
    (hjd : j ≤ d) :
    (C s * oddPartEvenPoly (poly4 a₀ a₁ a₂ a₃ a₄ * poly4 b₀ b₁ b₂ b₃ b₄) d).coeff (2 * j) =
      2 * s * match j with
        | 0 => a₀ * b₁ + a₁ * b₀ | 1 => a₀ * b₃ + a₁ * b₂ + a₂ * b₁ + a₃ * b₀
        | 2 => a₁ * b₄ + a₂ * b₃ + a₃ * b₂ + a₄ * b₁ | _ => a₃ * b₄ + a₄ * b₃ := by
  rw [coeff_C_mul, coeff_two_mul_oddPartEvenPoly _ _ _ hjd, poly4_mul_eq]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
    (simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num; ring)

private lemma scale_poly4_coeff_0 {s a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : ℝ} {d : ℕ} :
    (C s * oddPartEvenPoly (poly4 a₀ a₁ a₂ a₃ a₄ * poly4 b₀ b₁ b₂ b₃ b₄) d).coeff 0 =
      2 * s * (a₀ * b₁ + a₁ * b₀) :=
  scale_poly4_coeff _ _ _ _ _ _ _ _ _ _ _ d 0 (by omega) (by omega)

private lemma scale_poly4_coeff_2 {s a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : ℝ} {d : ℕ} (hd : 1 ≤ d) :
    (C s * oddPartEvenPoly (poly4 a₀ a₁ a₂ a₃ a₄ * poly4 b₀ b₁ b₂ b₃ b₄) d).coeff 2 =
      2 * s * (a₀ * b₃ + a₁ * b₂ + a₂ * b₁ + a₃ * b₀) :=
  scale_poly4_coeff _ _ _ _ _ _ _ _ _ _ _ d 1 (by omega) hd

private lemma scale_poly4_coeff_4 {s a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : ℝ} {d : ℕ} (hd : 2 ≤ d) :
    (C s * oddPartEvenPoly (poly4 a₀ a₁ a₂ a₃ a₄ * poly4 b₀ b₁ b₂ b₃ b₄) d).coeff 4 =
      2 * s * (a₁ * b₄ + a₂ * b₃ + a₃ * b₂ + a₄ * b₁) :=
  scale_poly4_coeff _ _ _ _ _ _ _ _ _ _ _ d 2 (by omega) hd

private lemma scale_poly4_coeff_6 {s a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : ℝ} {d : ℕ} (hd : 3 ≤ d) :
    (C s * oddPartEvenPoly (poly4 a₀ a₁ a₂ a₃ a₄ * poly4 b₀ b₁ b₂ b₃ b₄) d).coeff 6 =
      2 * s * (a₃ * b₄ + a₄ * b₃) :=
  scale_poly4_coeff _ _ _ _ _ _ _ _ _ _ _ d 3 (by omega) hd

private lemma factorial_div_add_two (r : ℕ) :
    (r.factorial : ℝ) / ((r + 2).factorial : ℝ) = (((r : ℝ) + 1) * ((r : ℝ) + 2))⁻¹ := by
  have hf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; field_simp; ring

private lemma factorial_div_add_three (r : ℕ) :
    (r.factorial : ℝ) / ((r + 3).factorial : ℝ) =
      (((r : ℝ) + 1) * ((r : ℝ) + 2) * ((r : ℝ) + 3))⁻¹ := by
  have hf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; push_cast; field_simp; ring

private lemma factorial_div_add_four (r : ℕ) :
    (r.factorial : ℝ) / ((r + 4).factorial : ℝ) =
      (((r : ℝ) + 1) * ((r : ℝ) + 2) * ((r : ℝ) + 3) * ((r : ℝ) + 4))⁻¹ := by
  have hf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
  push_cast; field_simp; ring

private lemma factorial_pair_div {a b c d : ℕ} {x y : ℝ}
    (hx : (a.factorial : ℝ) / (c.factorial : ℝ) = x⁻¹)
    (hy : (b.factorial : ℝ) / (d.factorial : ℝ) = y⁻¹)
    {c' d' : ℕ} (hc' : c = c' := by omega) (hd' : d = d' := by omega) :
    ((a.factorial * b.factorial : ℕ) : ℝ) / ((c'.factorial * d'.factorial : ℕ) : ℝ) =
      x⁻¹ * y⁻¹ := by
  subst hc' hd'; push_cast; rw [← div_mul_div_comm, hx, hy]

/-- Explicit even-power coefficients of `symmEvenPoly t 2`. -/
theorem symmEvenPoly_two_coeffs (t : ℕ) :
    (symmEvenPoly t 2).coeff 0 = 4 * (2 * (t : ℝ) + 3) / (((t : ℝ) + 1) * ((t : ℝ) + 2)) ∧
    (symmEvenPoly t 2).coeff 2 =
      4 * (2 * (t : ℝ) + 3) / (((t : ℝ) + 1) ^ 2 * ((t : ℝ) + 2) ^ 2) := by
  rw [symmEvenPoly_def, sq, factorial_div_add_two, risingBinomPoly_two_poly4, sq,
    scale_poly4_coeff_0, scale_poly4_coeff_2 (by omega)]
  refine ⟨?_, ?_⟩ <;> (field_simp; ring)

/-- Explicit even-power coefficients of `symmEvenPoly t 3`. -/
theorem symmEvenPoly_three_coeffs (t : ℕ) :
    (symmEvenPoly t 3).coeff 0 = 4 * (3 * (t : ℝ) ^ 2 + 12 * (t : ℝ) + 11) /
        (((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3)) ∧
    (symmEvenPoly t 3).coeff 2 = 8 * (5 * (t : ℝ) ^ 2 + 20 * (t : ℝ) + 18) /
        (((t : ℝ) + 1) ^ 2 * ((t : ℝ) + 2) * ((t : ℝ) + 3) ^ 2) ∧
    (symmEvenPoly t 3).coeff 4 = 12 / (((t : ℝ) + 1) ^ 2 * ((t : ℝ) + 2) * ((t : ℝ) + 3) ^ 2) := by
  rw [symmEvenPoly_def, sq, factorial_div_add_three, risingBinomPoly_three_poly4, sq,
    scale_poly4_coeff_0, scale_poly4_coeff_2 (by omega), scale_poly4_coeff_4 (by omega)]
  refine ⟨?_, ?_, ?_⟩ <;> (field_simp; ring)

/-- Explicit even-power coefficients of `checkEvenPoly t 2`. -/
theorem checkEvenPoly_two_coeffs (t : ℕ) :
    (checkEvenPoly t 2).coeff 0 = 4 * (2 * (t : ℝ) ^ 2 + 8 * (t : ℝ) + 7) /
        (((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3)) ∧
    (checkEvenPoly t 2).coeff 2 = 8 / (((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3)) := by
  rw [checkEvenPoly_def, risingBinomPoly_two_poly4, risingBinomPoly_two_poly4,
    factorial_pair_div (factorial_div_add_two (t + 1)) (factorial_div_add_two t),
    scale_poly4_coeff_0, scale_poly4_coeff_2 (by omega)]
  refine ⟨?_, ?_⟩ <;> (push_cast; field_simp; ring)

/-- Repaired quadratic coefficient $\check{q}_{t,3;1}$ of `checkEvenPoly t 3`:
$\check{q}_{t,3;1} = \frac{2(2t+5)(10t^2+50t+57)}{(t+1)(t+2)^2(t+3)^2(t+4)}$. -/
theorem checkEvenPoly_three_coeff_two (t : ℕ) :
    (checkEvenPoly t 3).coeff 2 =
      2 * (2 * (t : ℝ) + 5) * (10 * (t : ℝ) ^ 2 + 50 * (t : ℝ) + 57) /
        (((t : ℝ) + 1) * ((t : ℝ) + 2) ^ 2 * ((t : ℝ) + 3) ^ 2 * ((t : ℝ) + 4)) := by
  rw [checkEvenPoly_def, risingBinomPoly_three_poly4, risingBinomPoly_three_poly4,
    factorial_pair_div (factorial_div_add_three (t + 1)) (factorial_div_add_three t),
    scale_poly4_coeff_2 (by omega)]
  push_cast; field_simp; ring

/-- Counterexample at $t = 0$ showing that the printed formula for $\check{q}_{t,3;1}$ in
`section_bar.tex` line 411 (`6(2t+5)(3t^2+15t+17)/((t+1)(t+2)^2(t+3)^2(t+4))`) differs from
`(checkEvenPoly 0 3).coeff 2` (`95/24 ≠ 85/24`). -/
theorem checkEvenPoly_three_coeff_two_printed_ne :
    (checkEvenPoly 0 3).coeff 2 ≠
      6 * (2 * (0 : ℝ) + 5) * (3 * (0 : ℝ) ^ 2 + 15 * (0 : ℝ) + 17) /
        (((0 : ℝ) + 1) * ((0 : ℝ) + 2) ^ 2 * ((0 : ℝ) + 3) ^ 2 * ((0 : ℝ) + 4)) := by
  rw [checkEvenPoly_three_coeff_two]; norm_num

/-- Constant and quartic coefficients $\check{q}_{t,3;0}$ and $\check{q}_{t,3;2}$ of
`checkEvenPoly t 3`. -/
theorem checkEvenPoly_three_coeff_zero_and_four (t : ℕ) :
    (checkEvenPoly t 3).coeff 0 = 2 * (2 * (t : ℝ) + 5) * (3 * (t : ℝ) ^ 2 + 15 * (t : ℝ) + 14) /
        (((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3) * ((t : ℝ) + 4)) ∧
    (checkEvenPoly t 3).coeff 4 = 6 * (2 * (t : ℝ) + 5) /
        (((t : ℝ) + 1) * ((t : ℝ) + 2) ^ 2 * ((t : ℝ) + 3) ^ 2 * ((t : ℝ) + 4)) := by
  rw [checkEvenPoly_def, risingBinomPoly_three_poly4, risingBinomPoly_three_poly4,
    factorial_pair_div (factorial_div_add_three (t + 1)) (factorial_div_add_three t),
    scale_poly4_coeff_0, scale_poly4_coeff_4 (by omega)]
  refine ⟨?_, ?_⟩ <;> (push_cast; field_simp; ring)

/-- Explicit even-power coefficients of `hatEvenPoly t 2`. -/
theorem hatEvenPoly_two_coeffs (t : ℕ) :
    (hatEvenPoly t 2).coeff 0 = 2 * (5 * (t : ℝ) ^ 2 + 21 * (t : ℝ) + 20) /
        (((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3)) ∧
    (hatEvenPoly t 2).coeff 2 = 2 * (10 * (t : ℝ) ^ 2 + 36 * (t : ℝ) + 31) /
        (((t : ℝ) + 1) ^ 2 * ((t : ℝ) + 2) ^ 2 * ((t : ℝ) + 3)) ∧
    (hatEvenPoly t 2).coeff 4 = 2 / (((t : ℝ) + 1) ^ 2 * ((t : ℝ) + 2) ^ 2 * ((t : ℝ) + 3)) := by
  rw [hatEvenPoly_def, risingBinomPoly_three_poly4, risingBinomPoly_two_poly4,
    factorial_pair_div (factorial_div_add_three t) (factorial_div_add_two t),
    scale_poly4_coeff_0, scale_poly4_coeff_2 (by omega), scale_poly4_coeff_4 (by omega)]
  refine ⟨?_, ?_, ?_⟩ <;> (field_simp; ring)

/-- Explicit even-power coefficients of `hatEvenPoly t 3`. -/
theorem hatEvenPoly_three_coeffs (t : ℕ) :
    (hatEvenPoly t 3).coeff 0 = 2 * (7 * (t : ℝ) ^ 3 + 54 * (t : ℝ) ^ 2 + 129 * (t : ℝ) + 94) /
        (((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3) * ((t : ℝ) + 4)) ∧
    (hatEvenPoly t 3).coeff 2 = 2 * (35 * (t : ℝ) ^ 4 + 320 * (t : ℝ) ^ 3 + 1060 * (t : ℝ) ^ 2 +
          1504 * (t : ℝ) + 769) /
        (((t : ℝ) + 1) ^ 2 * ((t : ℝ) + 2) ^ 2 * ((t : ℝ) + 3) ^ 2 * ((t : ℝ) + 4)) ∧
    (hatEvenPoly t 3).coeff 4 = 2 * (21 * (t : ℝ) ^ 2 + 96 * (t : ℝ) + 106) /
        (((t : ℝ) + 1) ^ 2 * ((t : ℝ) + 2) ^ 2 * ((t : ℝ) + 3) ^ 2 * ((t : ℝ) + 4)) ∧
    (hatEvenPoly t 3).coeff 6 =
      2 / (((t : ℝ) + 1) ^ 2 * ((t : ℝ) + 2) ^ 2 * ((t : ℝ) + 3) ^ 2 * ((t : ℝ) + 4)) := by
  rw [hatEvenPoly_def, risingBinomPoly_four_poly4, risingBinomPoly_three_poly4,
    factorial_pair_div (factorial_div_add_four t) (factorial_div_add_three t),
    scale_poly4_coeff_0, scale_poly4_coeff_2 (by omega), scale_poly4_coeff_4 (by omega),
    scale_poly4_coeff_6 (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (field_simp; ring)

/-- Explicit even-power coefficients of `tildeEvenPoly t 2`. -/
theorem tildeEvenPoly_two_coeffs (t : ℕ) :
    (tildeEvenPoly t 2).coeff 0 = 2 * (5 * (t : ℝ) ^ 3 + 38 * (t : ℝ) ^ 2 + 89 * (t : ℝ) + 62) /
        (((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3) * ((t : ℝ) + 4)) ∧
    (tildeEvenPoly t 2).coeff 2 = 2 * (10 * (t : ℝ) ^ 2 + 48 * (t : ℝ) + 55) /
        (((t : ℝ) + 1) * ((t : ℝ) + 2) ^ 2 * ((t : ℝ) + 3) * ((t : ℝ) + 4)) ∧
    (tildeEvenPoly t 2).coeff 4 =
      2 / (((t : ℝ) + 1) * ((t : ℝ) + 2) ^ 2 * ((t : ℝ) + 3) * ((t : ℝ) + 4)) := by
  rw [tildeEvenPoly_def, risingBinomPoly_three_poly4, risingBinomPoly_two_poly4,
    factorial_pair_div (factorial_div_add_three (t + 1)) (factorial_div_add_two t),
    scale_poly4_coeff_0, scale_poly4_coeff_2 (by omega), scale_poly4_coeff_4 (by omega)]
  refine ⟨?_, ?_, ?_⟩ <;> (push_cast; field_simp; ring)

/-- Explicit even-power coefficients of `tildeEvenPoly t 3`. -/
theorem tildeEvenPoly_three_coeffs (t : ℕ) :
    (tildeEvenPoly t 3).coeff 0 =
      2 * (7 * (t : ℝ) ^ 4 + 85 * (t : ℝ) ^ 3 + 363 * (t : ℝ) ^ 2 + 635 * (t : ℝ) + 374) /
        (((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3) * ((t : ℝ) + 4) * ((t : ℝ) + 5)) ∧
    (tildeEvenPoly t 3).coeff 2 =
      2 * (35 * (t : ℝ) ^ 4 + 400 * (t : ℝ) ^ 3 + 1660 * (t : ℝ) ^ 2 +
          2960 * (t : ℝ) + 1909) / (((t : ℝ) + 1) * ((t : ℝ) + 2) ^ 2 *
          ((t : ℝ) + 3) ^ 2 * ((t : ℝ) + 4) * ((t : ℝ) + 5)) ∧
    (tildeEvenPoly t 3).coeff 4 = 2 * (21 * (t : ℝ) ^ 2 + 120 * (t : ℝ) + 166) /
        (((t : ℝ) + 1) * ((t : ℝ) + 2) ^ 2 * ((t : ℝ) + 3) ^ 2 *
          ((t : ℝ) + 4) * ((t : ℝ) + 5)) ∧
    (tildeEvenPoly t 3).coeff 6 = 2 / (((t : ℝ) + 1) * ((t : ℝ) + 2) ^ 2 *
        ((t : ℝ) + 3) ^ 2 * ((t : ℝ) + 4) * ((t : ℝ) + 5)) := by
  rw [tildeEvenPoly_def, risingBinomPoly_four_poly4, risingBinomPoly_three_poly4,
    factorial_pair_div (factorial_div_add_four (t + 1)) (factorial_div_add_three t),
    scale_poly4_coeff_0, scale_poly4_coeff_2 (by omega), scale_poly4_coeff_4 (by omega),
    scale_poly4_coeff_6 (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (push_cast; field_simp; ring)

/-- Explicit even-power coefficients of `contEvenOddEvenPoly t 2`. -/
theorem contEvenOddEvenPoly_two_coeffs (t : ℕ) :
    (contEvenOddEvenPoly t 2).coeff 0 = 2 * (5 * (t : ℝ) ^ 2 + 19 * (t : ℝ) + 16) /
        (((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3)) ∧
    (contEvenOddEvenPoly t 2).coeff 2 = 2 * (10 * (t : ℝ) ^ 2 + 44 * (t : ℝ) + 47) /
        (((t : ℝ) + 1) * ((t : ℝ) + 2) ^ 2 * ((t : ℝ) + 3) ^ 2) ∧
    (contEvenOddEvenPoly t 2).coeff 4 =
      2 / (((t : ℝ) + 1) * ((t : ℝ) + 2) ^ 2 * ((t : ℝ) + 3) ^ 2) := by
  rw [contEvenOddEvenPoly_def, risingBinomPoly_two_poly4, risingBinomPoly_three_poly4,
    factorial_pair_div (factorial_div_add_two (t + 1)) (factorial_div_add_three t),
    scale_poly4_coeff_0, scale_poly4_coeff_2 (by omega), scale_poly4_coeff_4 (by omega)]
  refine ⟨?_, ?_, ?_⟩ <;> (push_cast; field_simp; ring)

/-- Explicit even-power coefficients of `contEvenOddEvenPoly t 3`. -/
theorem contEvenOddEvenPoly_three_coeffs (t : ℕ) :
    (contEvenOddEvenPoly t 3).coeff 0 =
      2 * (7 * (t : ℝ) ^ 3 + 51 * (t : ℝ) ^ 2 + 114 * (t : ℝ) + 76) /
        (((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3) * ((t : ℝ) + 4)) ∧
    (contEvenOddEvenPoly t 3).coeff 2 = 2 * (35 * (t : ℝ) ^ 4 + 380 * (t : ℝ) ^ 3 +
          1510 * (t : ℝ) ^ 2 + 2596 * (t : ℝ) + 1624) / (((t : ℝ) + 1) *
          ((t : ℝ) + 2) ^ 2 * ((t : ℝ) + 3) ^ 2 * ((t : ℝ) + 4) ^ 2) ∧
    (contEvenOddEvenPoly t 3).coeff 4 = 2 * (21 * (t : ℝ) ^ 2 + 114 * (t : ℝ) + 151) /
        (((t : ℝ) + 1) * ((t : ℝ) + 2) ^ 2 * ((t : ℝ) + 3) ^ 2 * ((t : ℝ) + 4) ^ 2) ∧
    (contEvenOddEvenPoly t 3).coeff 6 = 2 / (((t : ℝ) + 1) * ((t : ℝ) + 2) ^ 2 *
        ((t : ℝ) + 3) ^ 2 * ((t : ℝ) + 4) ^ 2) := by
  rw [contEvenOddEvenPoly_def, risingBinomPoly_three_poly4, risingBinomPoly_four_poly4,
    factorial_pair_div (factorial_div_add_three (t + 1)) (factorial_div_add_four t),
    scale_poly4_coeff_0, scale_poly4_coeff_2 (by omega), scale_poly4_coeff_4 (by omega),
    scale_poly4_coeff_6 (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (push_cast; field_simp; ring)

end QPolyCoeffs

/-! ### 3. Exact Closed-Form $\mathrm{Re}\,H(\pi)$ Formulas and Strict Negativity -/

section ExactReHPi

private lemma sum_two_coeff_deriv (p : Polynomial ℝ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range 2, (-1 : ℝ) ^ j * p.coeff (2 * j) * f j =
      p.coeff 0 * f 0 - p.coeff 2 * f 1 := by
  rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]; norm_num; ring

private lemma sum_three_coeff_deriv (p : Polynomial ℝ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range 3, (-1 : ℝ) ^ j * p.coeff (2 * j) * f j =
      p.coeff 0 * f 0 - p.coeff 2 * f 1 + p.coeff 4 * f 2 := by
  rw [Finset.sum_range_succ, sum_two_coeff_deriv]; norm_num

private lemma sum_four_coeff_deriv (p : Polynomial ℝ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range 4, (-1 : ℝ) ^ j * p.coeff (2 * j) * f j =
      p.coeff 0 * f 0 - p.coeff 2 * f 1 + p.coeff 4 * f 2 - p.coeff 6 * f 3 := by
  rw [Finset.sum_range_succ, sum_three_coeff_deriv]; norm_num; ring

private lemma and_lt_zero_of_neg {x y : ℝ} (hy : 0 < -y) (h : x = y) : x = y ∧ x < 0 :=
  ⟨h, h ▸ neg_pos.mp hy⟩

private lemma choose_pos_real {n k : ℕ} (h : k ≤ n) : 0 < (n.choose k : ℝ) :=
  Nat.cast_pos.mpr (Nat.choose_pos h)

/-- **Item 1 (`L - R = 4`, `(t + 2, t, t + 2, t)`)**: exact closed-form formula and strict
negativity of $\mathrm{Re}\,H(\pi)$ for all $t \in \mathbb{N}$. -/
theorem re_hvSymbolH_pi_4_even (t : ℕ) :
    (hvSymbolH (t + 2) t (t + 2) t Real.pi).re = -4 * (2 * (t : ℝ) + 3) /
        (((t : ℝ) + 1) ^ 2 * ((t : ℝ) + 2) * ((Nat.choose (2 * t + 4) (t + 2) : ℝ))) ∧
    (hvSymbolH (t + 2) t (t + 2) t Real.pi).re < 0 := by
  have hc := choose_pos_real (by omega : t + 2 ≤ 2 * t + 4)
  refine and_lt_zero_of_neg (by simp only [neg_mul, neg_div, neg_neg]; positivity) ?_
  have hrep := re_hvSymbolH_even_even t (m := 2) (by omega) Real.pi
  rw [show 2 * t + 2 * 2 = 2 * (t + 2) by omega, sum_two_coeff_deriv] at hrep
  obtain ⟨hq0, hq1⟩ := symmEvenPoly_two_coeffs t
  have hd j hj := iteratedDeriv_even_symmBinomialCosSum_two_mul_pi (t + 2) (j := j) hj
  rw [hd 0 (by omega), hd 1 (by omega), hq0, hq1, show 2 * (t + 2) = 2 * t + 4 by omega] at hrep
  rw [hrep]; push_cast; field_simp; ring

/-- **Item 2 (`L - R = 6`, `(t + 3, t, t + 3, t)`)**: exact closed-form formula and strict
negativity of $\mathrm{Re}\,H(\pi)$ for all $t \in \mathbb{N}$ via
`Papers.«arxiv-2505.05792».hvSymbolH_upwind_pi_re`. -/
theorem re_hvSymbolH_pi_6_even (t : ℕ) :
    (hvSymbolH (t + 3) t (t + 3) t Real.pi).re = -(8 / ((t : ℝ) + 1)) *
        (2 + 3 / ((t : ℝ) + 1) + 1 / ((t : ℝ) + 2) + 1 / ((t : ℝ) + 3)) /
        ((Nat.choose (2 * t + 6) (t + 3) : ℝ)) ∧
    (hvSymbolH (t + 3) t (t + 3) t Real.pi).re < 0 :=
  hvSymbolH_upwind_pi_re t

/-- **Item 3 (`L - R = 4`, `(t + 3, t + 1, t + 2, t)`)**: exact closed-form formula and strict
negativity of $\mathrm{Re}\,H(\pi)$ for all $t \in \mathbb{N}$. -/
theorem re_hvSymbolH_pi_4_odd (t : ℕ) :
    (hvSymbolH (t + 3) (t + 1) (t + 2) t Real.pi).re = -4 * (2 * (t : ℝ) + 5) /
        (((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3) *
          ((Nat.choose (2 * t + 5) (t + 2) : ℝ))) ∧
    (hvSymbolH (t + 3) (t + 1) (t + 2) t Real.pi).re < 0 := by
  have hc := choose_pos_real (by omega : t + 2 ≤ 2 * t + 5)
  refine and_lt_zero_of_neg (by simp only [neg_mul, neg_div, neg_neg]; positivity) ?_
  have hrep := re_hvSymbolH_odd_odd t (m := 2) (by omega) Real.pi
  rw [show 2 * t + 2 * 2 + 1 = 2 * (t + 2) + 1 by omega, sum_two_coeff_deriv] at hrep
  obtain ⟨hq0, hq1⟩ := checkEvenPoly_two_coeffs t
  have hd j hj := iteratedDeriv_even_symmBinomialCosSum_two_mul_add_one_pi (t + 2) (j := j) hj
  rw [hd 0 (by omega), hd 1 (by omega), hq0, hq1,
    show 2 * (t + 2) + 1 = 2 * t + 5 by omega] at hrep
  rw [hrep]; push_cast; field_simp; ring

/-- **Item 4 (`L - R = 6`, `(t + 4, t + 1, t + 3, t)`)**: repaired exact closed-form formula and
strict negativity of $\mathrm{Re}\,H(\pi)$ for all $t \in \mathbb{N}$. -/
theorem re_hvSymbolH_pi_6_odd (t : ℕ) :
    (hvSymbolH (t + 4) (t + 1) (t + 3) t Real.pi).re =
      -4 * ((t : ℝ) + 5) * (2 * (t : ℝ) + 5) * (2 * (t : ℝ) + 7) /
        (((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3) * ((t : ℝ) + 4) *
          ((Nat.choose (2 * t + 7) (t + 3) : ℝ))) ∧
    (hvSymbolH (t + 4) (t + 1) (t + 3) t Real.pi).re < 0 := by
  have hc := choose_pos_real (by omega : t + 3 ≤ 2 * t + 7)
  refine and_lt_zero_of_neg (by simp only [neg_mul, neg_div, neg_neg]; positivity) ?_
  have hrep := re_hvSymbolH_odd_odd t (m := 3) (by omega) Real.pi
  rw [show 2 * t + 2 * 3 + 1 = 2 * (t + 3) + 1 by omega, sum_three_coeff_deriv] at hrep
  obtain ⟨hq0, hq2⟩ := checkEvenPoly_three_coeff_zero_and_four t
  have hd j hj := iteratedDeriv_even_symmBinomialCosSum_two_mul_add_one_pi (t + 3) (j := j) hj
  rw [hd 0 (by omega), hd 1 (by omega), hd 2 (by omega), hq0, checkEvenPoly_three_coeff_two t,
    hq2, show 2 * (t + 3) + 1 = 2 * t + 7 by omega] at hrep
  rw [hrep]; push_cast; field_simp; ring

/-- Counterexample at $t = 0$ showing that the printed formula for Item 4 in
`section_bar.tex` line 415 (`-2(2t+5)(3t^2+27t+58)/((t+1)(t+2)(t+3)(t+4)\binom{2t+7}{t+3})`)
differs from `(hvSymbolH 4 1 3 0 Real.pi).re` (`-5/6 ≠ -145/21`). -/
theorem re_hvSymbolH_pi_6_odd_printed_ne :
    (hvSymbolH (0 + 4) (0 + 1) (0 + 3) 0 Real.pi).re ≠
      -2 * (2 * (0 : ℝ) + 5) * (3 * (0 : ℝ) ^ 2 + 27 * (0 : ℝ) + 58) /
        (((0 : ℝ) + 1) * ((0 : ℝ) + 2) * ((0 : ℝ) + 3) * ((0 : ℝ) + 4) *
          ((Nat.choose (2 * 0 + 7) (0 + 3) : ℝ))) := by
  rw [(re_hvSymbolH_pi_6_odd 0).1, show Nat.choose 7 3 = 35 from rfl]; norm_num

/-- **Item 5 (`L - R = 5`, `(t + 3, t, t + 2, t)`)**: exact closed-form formula and strict
negativity of $\mathrm{Re}\,H(\pi)$ for all $t \in \mathbb{N}$. -/
theorem re_hvSymbolH_pi_5_odd (t : ℕ) :
    (hvSymbolH (t + 3) t (t + 2) t Real.pi).re =
      -4 * (2 * (t : ℝ) + 5) * ((t : ℝ) ^ 2 + 6 * (t : ℝ) + 7) /
        (((t : ℝ) + 1) ^ 2 * ((t : ℝ) + 2) * ((t : ℝ) + 3) *
          ((Nat.choose (2 * t + 5) (t + 2) : ℝ))) ∧
    (hvSymbolH (t + 3) t (t + 2) t Real.pi).re < 0 := by
  have hc := choose_pos_real (by omega : t + 2 ≤ 2 * t + 5)
  refine and_lt_zero_of_neg (by simp only [neg_mul, neg_div, neg_neg]; positivity) ?_
  have hrep := re_hvSymbolH_odd_even t 2 Real.pi
  rw [show 2 * t + 2 * 2 + 1 = 2 * (t + 2) + 1 by omega, show (2 + 1 : ℕ) = 3 by rfl,
    sum_three_coeff_deriv] at hrep
  obtain ⟨hq0, hq1, hq2⟩ := hatEvenPoly_two_coeffs t
  have hd j hj := iteratedDeriv_even_symmBinomialCosSum_two_mul_add_one_pi (t + 2) (j := j) hj
  rw [hd 0 (by omega), hd 1 (by omega), hd 2 (by omega), hq0, hq1, hq2,
    show 2 * (t + 2) + 1 = 2 * t + 5 by omega] at hrep
  rw [hrep]; push_cast; field_simp; ring

/-- **Item 6 (`L - R = 7`, `(t + 4, t, t + 3, t)`)**: repaired exact closed-form formula and
strict negativity of $\mathrm{Re}\,H(\pi)$ for all $t \in \mathbb{N}$. -/
theorem re_hvSymbolH_pi_7_odd (t : ℕ) :
    (hvSymbolH (t + 4) t (t + 3) t Real.pi).re =
      -4 * ((t : ℝ) + 5) * (2 * (t : ℝ) + 5) * (2 * (t : ℝ) + 7) /
        (((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3) * ((t : ℝ) + 4) *
          ((Nat.choose (2 * t + 7) (t + 3) : ℝ))) ∧
    (hvSymbolH (t + 4) t (t + 3) t Real.pi).re < 0 := by
  have hc := choose_pos_real (by omega : t + 3 ≤ 2 * t + 7)
  refine and_lt_zero_of_neg (by simp only [neg_mul, neg_div, neg_neg]; positivity) ?_
  have hrep := re_hvSymbolH_odd_even t 3 Real.pi
  rw [show 2 * t + 2 * 3 + 1 = 2 * (t + 3) + 1 by omega, show (3 + 1 : ℕ) = 4 by rfl,
    sum_four_coeff_deriv] at hrep
  obtain ⟨hq0, hq1, hq2, hq3⟩ := hatEvenPoly_three_coeffs t
  have hd j hj := iteratedDeriv_even_symmBinomialCosSum_two_mul_add_one_pi (t + 3) (j := j) hj
  rw [hd 0 (by omega), hd 1 (by omega), hd 2 (by omega), hd 3 (by omega), hq0, hq1, hq2, hq3,
    show 2 * (t + 3) + 1 = 2 * t + 7 by omega] at hrep
  rw [hrep]; push_cast; field_simp; ring

/-- Counterexample at $t = 1$ showing that the printed formula for Item 6 in
`section_bar.tex` line 459 (`-4(2t+5)^2(2t+7)/((t+1)(t+2)(t+3)(t+4)\binom{2t+7}{t+3})`)
differs from `(hvSymbolH 5 1 4 1 Real.pi).re` (`-1/10 ≠ -7/60`). -/
theorem re_hvSymbolH_pi_7_odd_printed_ne :
    (hvSymbolH (1 + 4) 1 (1 + 3) 1 Real.pi).re ≠
      -4 * (2 * (1 : ℝ) + 5) ^ 2 * (2 * (1 : ℝ) + 7) /
        (((1 : ℝ) + 1) * ((1 : ℝ) + 2) * ((1 : ℝ) + 3) * ((1 : ℝ) + 4) *
          ((Nat.choose (2 * 1 + 7) (1 + 3) : ℝ))) := by
  rw [(re_hvSymbolH_pi_7_odd 1).1, show Nat.choose 9 4 = 126 from rfl]; norm_num

/-- Non-continuity of the paper's fourth-family stencil `(t + 4, t + 1, t + 2, t)`. -/
theorem not_isContinuousStencil_paper_5 (t : ℕ) :
    ¬ IsContinuousStencil (t + 4) (t + 1) (t + 2) t := by
  rw [isContinuousStencil_iff]; omega

/-- Non-continuity of the paper's fourth-family stencil `(t + 5, t + 1, t + 3, t)`. -/
theorem not_isContinuousStencil_paper_7 (t : ℕ) :
    ¬ IsContinuousStencil (t + 5) (t + 1) (t + 3) t := by
  rw [isContinuousStencil_iff]; omega

/-- **Item 7 (paper stencil `(t + 4, t + 1, t + 2, t)`)**: repaired exact closed-form formula and
strict negativity of $\mathrm{Re}\,H(\pi)$ for all $t \in \mathbb{N}$. -/
theorem re_hvSymbolH_pi_5_tilde (t : ℕ) :
    (hvSymbolH (t + 4) (t + 1) (t + 2) t Real.pi).re =
      -4 * ((t : ℝ) + 5) * (2 * (t : ℝ) + 5) /
        (((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 4) *
          ((Nat.choose (2 * t + 6) (t + 2) : ℝ))) ∧
    (hvSymbolH (t + 4) (t + 1) (t + 2) t Real.pi).re < 0 := by
  have hc := choose_pos_real (by omega : t + 2 ≤ 2 * t + 6)
  refine and_lt_zero_of_neg (by simp only [neg_mul, neg_div, neg_neg]; positivity) ?_
  have hrep := re_hvSymbolH_paper_tilde t 2 Real.pi
  rw [show 2 * t + 2 * 2 + 2 = 2 * t + 6 by omega, show (2 + 1 : ℕ) = 3 by rfl,
    sum_three_coeff_deriv] at hrep
  obtain ⟨hq0, hq1, hq2⟩ := tildeEvenPoly_two_coeffs t
  have hd j hj := iteratedDeriv_even_symmBinomialCosSum_pi (2 * t + 6) (t + 2) (j := j) hj
  rw [hd 0 (by omega), hd 1 (by omega), hd 2 (by omega), hq0, hq1, hq2] at hrep
  have ht3 : (t : ℝ) + 3 ≠ 0 := by positivity
  rw [hrep]; push_cast; field_simp; ring

/-- Counterexample at $t = 1$ showing that the printed formula for Item 7 in
`section_bar.tex` line 480 (`-4(2t+5)^2/((t+1)(t+2)(t+4)\binom{2t+6}{t+2})`) differs from
`(hvSymbolH 5 2 3 1 Real.pi).re` (`-1/10 ≠ -7/60`). -/
theorem re_hvSymbolH_pi_5_tilde_printed_ne :
    (hvSymbolH (1 + 4) (1 + 1) (1 + 2) 1 Real.pi).re ≠
      -4 * (2 * (1 : ℝ) + 5) ^ 2 /
        (((1 : ℝ) + 1) * ((1 : ℝ) + 2) * ((1 : ℝ) + 4) *
          ((Nat.choose (2 * 1 + 6) (1 + 2) : ℝ))) := by
  rw [(re_hvSymbolH_pi_5_tilde 1).1, show Nat.choose 8 3 = 56 from rfl]; norm_num

/-- **Item 8 (paper stencil `(t + 5, t + 1, t + 3, t)`)**: exact closed-form formula and strict
negativity of $\mathrm{Re}\,H(\pi)$ for all $t \in \mathbb{N}$. -/
theorem re_hvSymbolH_pi_7_tilde (t : ℕ) :
    (hvSymbolH (t + 5) (t + 1) (t + 3) t Real.pi).re =
      -8 * (2 * (t : ℝ) + 7) * ((t : ℝ) ^ 2 + 8 * (t : ℝ) + 13) /
        (((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3) * ((t : ℝ) + 5) *
          ((Nat.choose (2 * t + 8) (t + 3) : ℝ))) ∧
    (hvSymbolH (t + 5) (t + 1) (t + 3) t Real.pi).re < 0 := by
  have hc := choose_pos_real (by omega : t + 3 ≤ 2 * t + 8)
  refine and_lt_zero_of_neg (by simp only [neg_mul, neg_div, neg_neg]; positivity) ?_
  have hrep := re_hvSymbolH_paper_tilde t 3 Real.pi
  rw [show 2 * t + 2 * 3 + 2 = 2 * t + 8 by omega, show (3 + 1 : ℕ) = 4 by rfl,
    sum_four_coeff_deriv] at hrep
  obtain ⟨hq0, hq1, hq2, hq3⟩ := tildeEvenPoly_three_coeffs t
  have hd j hj := iteratedDeriv_even_symmBinomialCosSum_pi (2 * t + 8) (t + 3) (j := j) hj
  rw [hd 0 (by omega), hd 1 (by omega), hd 2 (by omega), hd 3 (by omega),
    hq0, hq1, hq2, hq3] at hrep
  have ht4 : (t : ℝ) + 4 ≠ 0 := by positivity
  rw [hrep]; push_cast; field_simp; ring

/-- **Item 7 (continuous stencil `(t + 3, t + 1, t + 3, t)` for `(2t + 6, 2t + 1)`)**:
exact closed-form formula and strict negativity of $\mathrm{Re}\,H(\pi)$ for all
$t \in \mathbb{N}$. -/
theorem re_hvSymbolH_pi_5_even_odd (t : ℕ) :
    (hvSymbolH (t + 3) (t + 1) (t + 3) t Real.pi).re =
      -4 * ((t : ℝ) + 5) * (2 * (t : ℝ) + 5) /
        (((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3) *
          ((Nat.choose (2 * t + 6) (t + 3) : ℝ))) ∧
    (hvSymbolH (t + 3) (t + 1) (t + 3) t Real.pi).re < 0 := by
  have hc := choose_pos_real (by omega : t + 3 ≤ 2 * t + 6)
  refine and_lt_zero_of_neg (by simp only [neg_mul, neg_div, neg_neg]; positivity) ?_
  have hrep := re_hvSymbolH_even_odd t 2 Real.pi
  rw [show 2 * t + 2 * 2 + 2 = 2 * (t + 3) by omega,
    show t + 2 + 1 = t + 3 by omega, show (2 + 1 : ℕ) = 3 by rfl, sum_three_coeff_deriv] at hrep
  obtain ⟨hq0, hq1, hq2⟩ := contEvenOddEvenPoly_two_coeffs t
  have hd j hj := iteratedDeriv_even_symmBinomialCosSum_two_mul_pi (t + 3) (j := j) hj
  rw [hd 0 (by omega), hd 1 (by omega), hd 2 (by omega), hq0, hq1, hq2,
    show 2 * (t + 3) = 2 * t + 6 by omega] at hrep
  rw [hrep]; push_cast; field_simp; ring

/-- **Item 8 (continuous stencil `(t + 4, t + 1, t + 4, t)` for `(2t + 8, 2t + 1)`)**:
exact closed-form formula and strict negativity of $\mathrm{Re}\,H(\pi)$ for all
$t \in \mathbb{N}$. -/
theorem re_hvSymbolH_pi_7_even_odd (t : ℕ) :
    (hvSymbolH (t + 4) (t + 1) (t + 4) t Real.pi).re =
      -8 * (2 * (t : ℝ) + 7) * ((t : ℝ) ^ 2 + 8 * (t : ℝ) + 14) /
        (((t : ℝ) + 2) ^ 2 * ((t : ℝ) + 3) * ((t : ℝ) + 4) *
          ((Nat.choose (2 * t + 8) (t + 4) : ℝ))) ∧
    (hvSymbolH (t + 4) (t + 1) (t + 4) t Real.pi).re < 0 := by
  have hc := choose_pos_real (by omega : t + 4 ≤ 2 * t + 8)
  refine and_lt_zero_of_neg (by simp only [neg_mul, neg_div, neg_neg]; positivity) ?_
  have hrep := re_hvSymbolH_even_odd t 3 Real.pi
  rw [show 2 * t + 2 * 3 + 2 = 2 * (t + 4) by omega,
    show t + 3 + 1 = t + 4 by omega, show (3 + 1 : ℕ) = 4 by rfl, sum_four_coeff_deriv] at hrep
  obtain ⟨hq0, hq1, hq2, hq3⟩ := contEvenOddEvenPoly_three_coeffs t
  have hd j hj := iteratedDeriv_even_symmBinomialCosSum_two_mul_pi (t + 4) (j := j) hj
  rw [hd 0 (by omega), hd 1 (by omega), hd 2 (by omega), hd 3 (by omega), hq0, hq1, hq2, hq3,
    show 2 * (t + 4) = 2 * t + 8 by omega] at hrep
  have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
  rw [hrep]; push_cast; field_simp; ring

end ExactReHPi

/-! ### 4. Main Small-Bias Stability Barrier Theorem (`thm:bar_pi`) -/

section MainBarrierTheorem

private lemma stencilFromPair_eq {L R : ℕ} (l r l' r' : ℕ)
    (hl : l = L - L / 2 := by omega) (hr : r = R - R / 2 := by omega)
    (hl' : l' = L / 2 := by omega) (hr' : r' = R / 2 := by omega) :
    stencilFromPair L R = (l, r, l', r') := by
  simp only [stencilFromPair_def, Prod.mk.injEq]; exact ⟨hl.symm, hr.symm, hl'.symm, hr'.symm⟩

/-- **Theorem 3.2 (`thm:bar_pi`)**: For every total stencil pair `(L, R)` with small stencil bias
$4 \le (L : \mathbb{Z}) - (R : \mathbb{Z}) \le 7$, the unique continuous hybrid-variable stencil
`(l, r, l', r') = stencilFromPair L R` satisfies $\mathrm{Re}\,H(\pi) < 0$ and is therefore
unstable (`¬ IsHvStable l r l' r'`). -/
theorem thm_bar_pi {L R : ℕ} (h1 : 4 ≤ (L : ℤ) - (R : ℤ)) (h2 : (L : ℤ) - (R : ℤ) ≤ 7) :
    let (l, r, l', r') := stencilFromPair L R
    (hvSymbolH l r l' r' Real.pi).re < 0 ∧ ¬ IsHvStable l r l' r' := by
  dsimp only
  have hneg : (hvSymbolH (stencilFromPair L R).1 (stencilFromPair L R).2.1
      (stencilFromPair L R).2.2.1 (stencilFromPair L R).2.2.2 Real.pi).re < 0 := by
    obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' R
    · rcases (by omega : L = 2 * t + 4 ∨ L = 2 * t + 5 ∨ L = 2 * t + 6 ∨ L = 2 * t + 7) with
        rfl | rfl | rfl | rfl
      · rw [stencilFromPair_eq (t + 2) t (t + 2) t]; exact (re_hvSymbolH_pi_4_even t).2
      · rw [stencilFromPair_eq (t + 3) t (t + 2) t]; exact (re_hvSymbolH_pi_5_odd t).2
      · rw [stencilFromPair_eq (t + 3) t (t + 3) t]; exact (re_hvSymbolH_pi_6_even t).2
      · rw [stencilFromPair_eq (t + 4) t (t + 3) t]; exact (re_hvSymbolH_pi_7_odd t).2
    · rcases (by omega : L = 2 * t + 5 ∨ L = 2 * t + 6 ∨ L = 2 * t + 7 ∨ L = 2 * t + 8) with
        rfl | rfl | rfl | rfl
      · rw [stencilFromPair_eq (t + 3) (t + 1) (t + 2) t]; exact (re_hvSymbolH_pi_4_odd t).2
      · rw [stencilFromPair_eq (t + 3) (t + 1) (t + 3) t]; exact (re_hvSymbolH_pi_5_even_odd t).2
      · rw [stencilFromPair_eq (t + 4) (t + 1) (t + 3) t]; exact (re_hvSymbolH_pi_6_odd t).2
      · rw [stencilFromPair_eq (t + 4) (t + 1) (t + 4) t]; exact (re_hvSymbolH_pi_7_even_odd t).2
  exact ⟨hneg, (not_isHvStable_of_re_H_pi_neg _ _ _ _ hneg).1⟩

/-- Continuous four-index formulation of Theorem 3.2 (`thm:bar_pi`): every continuous stencil
`(l, r, l', r')` with $4 \le ((l + l' : \mathbb{N}) : \mathbb{Z}) - ((r + r' : \mathbb{N}) :
\mathbb{Z}) \le 7$ has $\mathrm{Re}\,H(\pi) < 0$ and is unstable (`¬ IsHvStable l r l' r'`). -/
theorem thm_bar_pi_continuous {l r l' r' : ℕ} (hc : IsContinuousStencil l r l' r')
    (h1 : 4 ≤ ((l + l' : ℕ) : ℤ) - ((r + r' : ℕ) : ℤ))
    (h2 : ((l + l' : ℕ) : ℤ) - ((r + r' : ℕ) : ℤ) ≤ 7) :
    (hvSymbolH l r l' r' Real.pi).re < 0 ∧ ¬ IsHvStable l r l' r' := by
  have hmain := thm_bar_pi h1 h2; dsimp only at hmain
  rwa [← stencilFromPair_unique hc rfl rfl] at hmain

/-- Natural-subtraction variant of Theorem 3.2 (`thm:bar_pi`) for `4 ≤ L - R` and `L - R ≤ 7`. -/
theorem thm_bar_pi_nat {L R : ℕ} (h1 : 4 ≤ L - R) (h2 : L - R ≤ 7) :
    let (l, r, l', r') := stencilFromPair L R
    (hvSymbolH l r l' r' Real.pi).re < 0 ∧ ¬ IsHvStable l r l' r' :=
  thm_bar_pi (by omega) (by omega)

end MainBarrierTheorem

end Papers.arxiv_2505_05792

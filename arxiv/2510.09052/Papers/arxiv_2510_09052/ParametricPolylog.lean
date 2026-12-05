module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Xu, "On the Proof of the Genčev-Rucki
   Conjecture for Multiple Apéry-Like Series", arXiv:2510.09052 (v1),
   https://arxiv.org/abs/2510.09052. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import PaperLib.Analysis.SpecialFunctions.Racah
public import PaperLib.NumberTheory.MultipleZeta.ArakawaKaneko
public import PaperLib.NumberTheory.MultipleZeta.MultipleHarmonic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2510_09052.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.NumberTheory.MultipleZeta.EvenTwoProduct
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Papers.arxiv_2510_09052.DigammaEvaluations
import Papers.arxiv_2510_09052.HypergeometricReduction
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Parametric Hypergeometric Identities (Section 2, Theorem 2.3)

This module formalizes the parametric hypergeometric transformation from Section 2 of Ce Xu,
*"On the Proof of the Genčev-Rucki Conjecture for Multiple Apéry-Like Series"*
(`arXiv:2510.09052v1`), proved under standard Lean axioms:

* Theorem 2.3 (`theorem_2_3_mul`, `theorem_2_3`, `theorem_2_3_mul_tendsto`,
  `theorem_2_3_tendsto`): Pfaff--Whipple quadratic transformation evaluation of
  ${}_3F_2(1, 1, 3/2; 2 - x, 2 + x; 1 - t)$ for
  $x \in \mathbb{C} \setminus (\mathbb{Z} \setminus \{0\})$ and $t \in [0, 1]$, both via `tsum`
  (for $t \in (0, 1]$) and partial-sum limits (covering the conditionally convergent endpoint
  $t = 0$).

## Main declarations

* `Papers.arxiv_2510_09052.tendsto_hypergeom_a_one_param`
* `Papers.arxiv_2510_09052.theorem_2_3_mul`, `Papers.arxiv_2510_09052.theorem_2_3`,
  `Papers.arxiv_2510_09052.theorem_2_3_mul_tendsto`,
  `Papers.arxiv_2510_09052.theorem_2_3_tendsto`

## Source correspondence

Corresponds to `ConjectureGPAperySeries20251010.tex`
(`arXiv:2510.09052v1`), Section 2:
* Theorem 2.3 (`\label{thm-one-hyparadigama}`, Eq. `\eqref{thm-one-equ-hyparadigama}`):
  `theorem_2_3_mul`, `theorem_2_3`, `theorem_2_3_mul_tendsto`, `theorem_2_3_tendsto`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_09052

open Complex Filter Finset Polynomial
open scoped BigOperators Nat Topology

/-! ### 1. Parametric Hypergeometric Transformation (Theorem 2.3) -/

section ParametricHypergeometric

lemma pochhammer_two_pm_ne_zero {x : ℂ} (hx : ∀ k : ℤ, k ≠ 0 → x ≠ k) (n : ℕ) :
    (ascPochhammer ℂ n).eval (2 - x) ≠ 0 ∧ (ascPochhammer ℂ n).eval (2 + x) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨j, _, hj⟩
    exact hx ((j : ℤ) + 2) (by omega) (by push_cast; linear_combination -hj)
  · rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨j, _, hj⟩
    exact hx (-((j : ℤ) + 2)) (by omega) (by push_cast; linear_combination hj)

private lemma norm_inv_sub_inv_le_two {x : ℂ} {m : ℕ}
    (hm : 2 * ‖x‖ + 1 < ((m + 1 : ℕ) : ℝ)) :
    ‖1 / (x - ((m + 1 : ℕ) : ℂ)) - 1 / (x + ((m + 1 : ℕ) : ℂ))‖ ≤ 2 := by
  have h1 : (1 : ℝ) ≤ ‖x - ((m + 1 : ℕ) : ℂ)‖ := by
    have h := norm_sub_norm_le (((m + 1 : ℕ) : ℂ)) x
    rw [norm_sub_rev, Complex.norm_natCast] at h; linarith [norm_nonneg x]
  have h2 : (1 : ℝ) ≤ ‖x + ((m + 1 : ℕ) : ℂ)‖ := by
    have h := norm_sub_norm_le (((m + 1 : ℕ) : ℂ)) (-x)
    rw [sub_neg_eq_add, add_comm (((m + 1 : ℕ) : ℂ)) x, norm_neg, Complex.norm_natCast] at h
    linarith [norm_nonneg x]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, norm_div, norm_one]
  linarith [one_div_le_one_div_of_le zero_lt_one h1, one_div_le_one_div_of_le zero_lt_one h2]

private lemma prod_one_sub_ge_one_sub_sum' {f : ℕ → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1)
    (m : ℕ) : 1 - ∑ i ∈ range m, f i ≤ ∏ i ∈ range m, (1 - f i) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, sum_range_succ]
    have hS : 0 ≤ ∑ i ∈ range k, f i := sum_nonneg fun i _ ↦ hf0 i
    have ht0 : 0 ≤ f k := hf0 k
    have ht1 : 0 ≤ 1 - f k := sub_nonneg.mpr (hf1 k)
    nlinarith [mul_le_mul_of_nonneg_right ih ht1]

lemma exists_pos_mul_factorial_sq_le_norm_pochhammer {x : ℂ}
    (hx : ∀ k : ℤ, k ≠ 0 → x ≠ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      c * ((n + 1)! : ℝ) ^ 2 ≤
        ‖(ascPochhammer ℂ n).eval (2 - x) * (ascPochhammer ℂ n).eval (2 + x)‖ := by
  let u : ℕ → ℝ := fun j ↦ ‖x‖ ^ 2 / ((j + 2 : ℕ) : ℝ) ^ 2
  have hu_sum : Summable u :=
    (((summable_nat_add_iff 2).mpr
      (Real.summable_nat_pow_inv.mpr one_lt_two)).mul_left (‖x‖ ^ 2)).congr
      fun j ↦ by simp [u, div_eq_mul_inv]
  have htend : Tendsto (fun N : ℕ ↦ ∑' j : ℕ, u (j + N)) atTop (𝓝 0) := by
    have hs : ∀ N, (∑' j : ℕ, u (j + N)) = (∑' j, u j) - ∑ j ∈ range N, u j := fun N ↦ by
      rw [← hu_sum.sum_add_tsum_nat_add N, add_sub_cancel_left]
    simp_rw [hs]
    simpa using (tendsto_const_nhds (x := ∑' j, u j)).sub hu_sum.hasSum.tendsto_sum_nat
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htend).2 (1 / 2) (by norm_num))
  have hN₀_le : (∑' j : ℕ, u (j + N₀)) ≤ 1 / 2 := (hN₀ N₀ le_rfl).le
  have hu_tail : ∀ j : ℕ, u (j + N₀) ≤ 1 := fun j ↦
    (((summable_nat_add_iff N₀).mpr hu_sum).le_tsum j fun _ _ ↦ by positivity).trans
      (hN₀_le.trans (by norm_num))
  have hfac_ne : ∀ j : ℕ, 1 - x ^ 2 / ((j + 2 : ℕ) : ℂ) ^ 2 ≠ 0 := fun j h0 ↦ by
    have hj2 : ((j + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [sub_eq_zero, eq_div_iff (pow_ne_zero 2 hj2), one_mul] at h0
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h0.symm with h | h
    · exact hx (j + 2) (by omega) (by rw [h]; push_cast; ring)
    · exact hx (-((j : ℤ) + 2)) (by omega) (by rw [h]; push_cast; ring)
  have hprod_eq : ∀ n : ℕ,
      (ascPochhammer ℂ n).eval (2 - x) * (ascPochhammer ℂ n).eval (2 + x) =
        (((n + 1)! : ℂ) ^ 2) * ∏ j ∈ range n, (1 - x ^ 2 / ((j + 2 : ℕ) : ℂ) ^ 2) := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      have hm2 : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, prod_range_succ,
        Nat.factorial_succ (m + 1)]
      calc
        (ascPochhammer ℂ m).eval (2 - x) * (2 - x + m) *
            ((ascPochhammer ℂ m).eval (2 + x) * (2 + x + m)) =
          ((ascPochhammer ℂ m).eval (2 - x) * (ascPochhammer ℂ m).eval (2 + x)) *
            ((2 - x + m) * (2 + x + m)) := by ring
        _ = (((m + 1)! : ℂ) ^ 2 * ∏ j ∈ range m, (1 - x ^ 2 / ((j + 2 : ℕ) : ℂ) ^ 2)) *
            ((2 - x + m) * (2 + x + m)) := by rw [ih]
        _ = (((m + 1 + 1) * (m + 1)! : ℕ) : ℂ) ^ 2 *
            ((∏ j ∈ range m, (1 - x ^ 2 / ((j + 2 : ℕ) : ℂ) ^ 2)) *
              (1 - x ^ 2 / ((m + 2 : ℕ) : ℂ) ^ 2)) := by
          push_cast; field_simp [hm2]; ring
  let g : ℕ → ℝ := fun m ↦ ∏ j ∈ range m, ‖1 - x ^ 2 / ((j + 2 : ℕ) : ℂ) ^ 2‖
  have hg_pos : ∀ m : ℕ, 0 < g m := fun m ↦ Finset.prod_pos fun j _ ↦ norm_pos_iff.mpr (hfac_ne j)
  let c₁ : ℝ := (range (N₀ + 1)).inf' nonempty_range_add_one g
  have hc₁_pos : 0 < c₁ := (Finset.lt_inf'_iff nonempty_range_add_one).mpr fun m _ ↦ hg_pos m
  refine ⟨min c₁ (g N₀ / 2), lt_min hc₁_pos (half_pos (hg_pos N₀)), fun n ↦ ?_⟩
  rw [hprod_eq n, norm_mul, norm_pow, Complex.norm_natCast, norm_prod,
    mul_comm (((n + 1)! : ℝ) ^ 2)]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  change min c₁ (g N₀ / 2) ≤ g n
  rcases le_or_gt n N₀ with hn | hn
  · exact (min_le_left _ _).trans (Finset.inf'_le g (mem_range.mpr (Nat.lt_succ_of_le hn)))
  · refine (min_le_right _ _).trans ?_
    have hsplit : g n = g N₀ * ∏ j ∈ range (n - N₀), ‖1 - x ^ 2 / ((j + N₀ + 2 : ℕ) : ℂ) ^ 2‖ := by
      dsimp only [g]; rw [← Finset.prod_range_mul_prod_Ico _ hn.le, Finset.prod_Ico_eq_prod_range]
      exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ by rw [Nat.add_comm N₀ j, Nat.add_assoc])
    have h1 : ∏ j ∈ range (n - N₀), (1 - u (j + N₀)) ≤
        ∏ j ∈ range (n - N₀), ‖1 - x ^ 2 / ((j + N₀ + 2 : ℕ) : ℂ) ^ 2‖ := by
      induction (n - N₀) with
      | zero => simp
      | succ k ih =>
        rw [prod_range_succ, prod_range_succ]
        have htri := norm_sub_norm_le (1 : ℂ) (x ^ 2 / ((k + N₀ + 2 : ℕ) : ℂ) ^ 2)
        rw [norm_one, norm_div, norm_pow, norm_pow, Complex.norm_natCast] at htri
        exact mul_le_mul ih htri (sub_nonneg.mpr (hu_tail k))
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    have h2 : 1 - ∑ j ∈ range (n - N₀), u (j + N₀) ≤ ∏ j ∈ range (n - N₀), (1 - u (j + N₀)) :=
      prod_one_sub_ge_one_sub_sum' (fun _ ↦ by positivity) hu_tail (n - N₀)
    have h3 : ∑ j ∈ range (n - N₀), u (j + N₀) ≤ 1 / 2 :=
      (((summable_nat_add_iff N₀).mpr hu_sum).sum_le_tsum (range (n - N₀))
        fun _ _ ↦ by positivity).trans hN₀_le
    rw [hsplit]; nlinarith [hg_pos N₀]

private lemma ascPochhammer_eval_two_eq_factorial (m : ℕ) :
    (ascPochhammer ℂ m).eval 2 = ((m + 1)! : ℂ) := by
  induction m with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (k + 1)]; push_cast; ring

private lemma norm_ascPochhammer_three_halves_le_factorial (m : ℕ) :
    ‖(ascPochhammer ℂ m).eval (3 / 2 : ℂ)‖ ≤ ((m + 1)! : ℝ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, norm_mul, Nat.factorial_succ (k + 1), Nat.cast_mul, mul_comm]
    refine mul_le_mul ?_ ih (norm_nonneg _) (by positivity)
    have hcast : (3 / 2 : ℂ) + (k : ℂ) = (((3 / 2 + (k : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; push_cast; linarith

private lemma factorial_mul_three_halves_mul_four_pow (m : ℕ) :
    (m ! : ℂ) * (ascPochhammer ℂ m).eval (3 / 2 : ℂ) * (4 : ℂ) ^ m = ((2 * m + 1)! : ℂ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ k, ascPochhammer_succ_eval, pow_succ]
    have hfac : ((2 * (k + 1) + 1)! : ℂ) =
        ((2 * k + 1)! : ℂ) * (2 * (k : ℂ) + 2) * (2 * (k : ℂ) + 3) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Nat.factorial_succ (2 * k + 2),
        Nat.factorial_succ (2 * k + 1)]
      push_cast; ring
    rw [hfac, ← ih]; push_cast; ring

private lemma generalizedCoeff_two_one_pm_eq {x : ℂ} (hx : ∀ k : ℤ, k ≠ 0 → x ≠ k)
    (w : ℂ) (n : ℕ) :
    Hypergeometric.generalizedCoeff ![2, 1 + x, 1 - x] ![2 - x, 2 + x] w n =
      -(1 - x ^ 2) / 2 *
        (w ^ n * (1 / (x - ((n + 1 : ℕ) : ℂ)) - 1 / (x + ((n + 1 : ℕ) : ℂ)))) := by
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, ascPochhammer_eval_two_eq_factorial]
  have h1px : (ascPochhammer ℂ n).eval (1 + x) * ((n + 1 : ℕ) : ℂ) +
      (ascPochhammer ℂ n).eval (1 + x) * x = (1 + x) * (ascPochhammer ℂ n).eval (2 + x) := by
    have h1 := Hypergeometric.ascPochhammer_eval_succ_left n (1 + x)
    rw [show (1 + x) + 1 = 2 + x by ring] at h1
    rw [← h1, ascPochhammer_succ_eval]; push_cast; ring
  have h1mx : (ascPochhammer ℂ n).eval (1 - x) * ((n + 1 : ℕ) : ℂ) -
      (ascPochhammer ℂ n).eval (1 - x) * x = (1 - x) * (ascPochhammer ℂ n).eval (2 - x) := by
    have h1 := Hypergeometric.ascPochhammer_eval_succ_left n (1 - x)
    rw [show (1 - x) + 1 = 2 - x by ring] at h1
    rw [← h1, ascPochhammer_succ_eval]; push_cast; ring
  have hprod_num : (ascPochhammer ℂ n).eval (1 + x) * (ascPochhammer ℂ n).eval (1 - x) *
      (((n + 1 : ℕ) : ℂ) ^ 2 - x ^ 2) =
      (1 - x ^ 2) * ((ascPochhammer ℂ n).eval (2 - x) * (ascPochhammer ℂ n).eval (2 + x)) := by
    calc
      (ascPochhammer ℂ n).eval (1 + x) * (ascPochhammer ℂ n).eval (1 - x) *
          (((n + 1 : ℕ) : ℂ) ^ 2 - x ^ 2) =
        ((ascPochhammer ℂ n).eval (1 + x) * ((n + 1 : ℕ) : ℂ) +
            (ascPochhammer ℂ n).eval (1 + x) * x) *
          ((ascPochhammer ℂ n).eval (1 - x) * ((n + 1 : ℕ) : ℂ) -
            (ascPochhammer ℂ n).eval (1 - x) * x) := by ring
      _ = ((1 + x) * (ascPochhammer ℂ n).eval (2 + x)) *
            ((1 - x) * (ascPochhammer ℂ n).eval (2 - x)) := by rw [h1px, h1mx]
      _ = (1 - x ^ 2) * ((ascPochhammer ℂ n).eval (2 - x) * (ascPochhammer ℂ n).eval (2 + x)) := by
          ring
  obtain ⟨h2mx, h2px⟩ := pochhammer_two_pm_ne_zero hx n
  have hxm : x - ((n + 1 : ℕ) : ℂ) ≠ 0 :=
    fun h ↦ hx ((n + 1 : ℕ) : ℤ) (by omega) (by push_cast at h ⊢; linear_combination h)
  have hxp : x + ((n + 1 : ℕ) : ℂ) ≠ 0 :=
    fun h ↦ hx (-((n + 1 : ℕ) : ℤ)) (by omega) (by push_cast at h ⊢; linear_combination h)
  have hsq_ne : ((n + 1 : ℕ) : ℂ) ^ 2 - x ^ 2 ≠ 0 := by
    rw [show ((n + 1 : ℕ) : ℂ) ^ 2 - x ^ 2 =
      -(x - ((n + 1 : ℕ) : ℂ)) * (x + ((n + 1 : ℕ) : ℂ)) by ring]
    exact mul_ne_zero (neg_ne_zero.mpr hxm) hxp
  have hdiff : 1 / (x - ((n + 1 : ℕ) : ℂ)) - 1 / (x + ((n + 1 : ℕ) : ℂ)) =
      (2 * ((n + 1 : ℕ) : ℂ)) / (-(((n + 1 : ℕ) : ℂ) ^ 2 - x ^ 2)) := by
    rw [one_div, one_div, inv_sub_inv hxm hxp,
      div_eq_div_iff (mul_ne_zero hxm hxp) (neg_ne_zero.mpr hsq_ne)]
    push_cast; ring
  rw [hdiff]
  have hneg_sq : -(((n + 1 : ℕ) : ℂ) ^ 2 - x ^ 2) ≠ 0 := neg_ne_zero.mpr hsq_ne
  have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [Nat.factorial_succ]; push_cast at hn1 hsq_ne hprod_num ⊢
  have hlhs_simp : (((n : ℂ) + 1) * (n ! : ℂ) * (ascPochhammer ℂ n).eval (1 + x) *
      (ascPochhammer ℂ n).eval (1 - x) * w ^ n /
      ((n ! : ℂ) * ((ascPochhammer ℂ n).eval (2 - x) * (ascPochhammer ℂ n).eval (2 + x)))) =
      (((n : ℂ) + 1) * w ^ n * ((ascPochhammer ℂ n).eval (1 + x) *
        (ascPochhammer ℂ n).eval (1 - x))) /
      ((ascPochhammer ℂ n).eval (2 - x) * (ascPochhammer ℂ n).eval (2 + x)) := by
    field_simp [hnf, h2mx, h2px]
  have hrhs_simp : -(1 - x ^ 2) / 2 *
      (w ^ n * (2 * ((n : ℂ) + 1) / -(((n : ℂ) + 1) ^ 2 - x ^ 2))) =
      (((n : ℂ) + 1) * w ^ n * (1 - x ^ 2)) / (((n : ℂ) + 1) ^ 2 - x ^ 2) := by
    field_simp [hsq_ne]
  rw [hlhs_simp, hrhs_simp, div_eq_div_iff (mul_ne_zero h2mx h2px) hsq_ne]
  linear_combination (((n : ℂ) + 1) * w ^ n) * hprod_num

private lemma summable_geom_mul_inv_sub_inv {x : ℂ} {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun n : ℕ ↦
      w ^ n * (1 / (x - ((n + 1 : ℕ) : ℂ)) - 1 / (x + ((n + 1 : ℕ) : ℂ)))) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * ‖x‖ + 1)
  rw [← summable_nat_add_iff K]
  refine Summable.of_norm (((summable_nat_add_iff K).mpr
    ((summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left 2)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun j ↦ ?_)
  rw [norm_mul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (norm_inv_sub_inv_le_two (hK.trans_le (by exact_mod_cast (by omega : K ≤ j + K + 1))))
    (pow_nonneg (norm_nonneg w) _)

private lemma generalized_two_one_pm_eq_tsum {x : ℂ} (hx : ∀ k : ℤ, k ≠ 0 → x ≠ k)
    {w : ℂ} :
    Hypergeometric.generalized ![2, 1 + x, 1 - x] ![2 - x, 2 + x] w =
      -(1 - x ^ 2) / 2 * ∑' n : ℕ,
        w ^ n * (1 / (x - ((n + 1 : ℕ) : ℂ)) - 1 / (x + ((n + 1 : ℕ) : ℂ))) := by
  rw [Hypergeometric.generalized_def]
  simp_rw [generalizedCoeff_two_one_pm_eq hx w, tsum_mul_left]

private lemma sum_range_choose_add (n k : ℕ) :
    (∑ i ∈ range (n + 1), (i + k).choose k) = (n + k + 1).choose (k + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, show m + 1 + k = m + k + 1 by omega,
      show m + k + 1 + 1 = (m + k + 1) + 1 by omega,
      Nat.choose_succ_succ (m + k + 1) k, add_comm]

private lemma hasSum_choose_add_mul_pow {w : ℂ} (hw : ‖w‖ < 1) (k : ℕ) :
    HasSum (fun j : ℕ ↦ ((j + k).choose k : ℂ) * w ^ j) (((1 - w)⁻¹) ^ (k + 1)) := by
  induction k with
  | zero => simpa using hasSum_geometric_of_norm_lt_one hw
  | succ k ih =>
    have hgeom := hasSum_geometric_of_norm_lt_one hw
    have hcauchy := hasSum_sum_range_mul_of_summable_norm
      (summable_norm_iff.mpr ih.summable) (summable_norm_iff.mpr hgeom.summable)
    rw [ih.tsum_eq, hgeom.tsum_eq, ← pow_succ] at hcauchy
    refine hcauchy.congr_fun fun n ↦ ?_
    have hsum : (∑ i ∈ range (n + 1), ((i + k).choose k : ℂ) * w ^ i * w ^ (n - i)) =
        ((∑ i ∈ range (n + 1), (i + k).choose k : ℕ) : ℂ) * w ^ n := by
      rw [Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hi))]
    rw [hsum, sum_range_choose_add, Nat.add_assoc]

private lemma pfaff_whipple_coeff_eq {x : ℂ} (hx : ∀ k : ℤ, k ≠ 0 → x ≠ k) (n : ℕ) :
    (∑ m ∈ range (n + 1),
      (-1 : ℂ) ^ m * ((n + m + 1)! : ℂ) /
        (((n - m)! : ℂ) * (ascPochhammer ℂ m).eval (2 - x) * (ascPochhammer ℂ m).eval (2 + x))) =
      (ascPochhammer ℂ n).eval 2 * (ascPochhammer ℂ n).eval (1 + x) *
        (ascPochhammer ℂ n).eval (1 - x) /
        ((n ! : ℂ) * (ascPochhammer ℂ n).eval (2 - x) * (ascPochhammer ℂ n).eval (2 + x)) := by
  obtain ⟨h2mx, h2px⟩ := pochhammer_two_pm_ne_zero hx n
  have hps := Hypergeometric.terminatingGeneralized_pfaffSaalschutz n ((n : ℂ) + 2) 1 (2 - x)
    h2mx (by
      rw [show 2 - x - ((n : ℂ) + 2) - 1 = 1 - (2 + x) - (n : ℂ) by ring,
        Hypergeometric.ascPochhammer_eval_one_sub_sub_nat]
      exact mul_ne_zero (pow_ne_zero n (by norm_num)) h2px)
  have h1 : 1 + ((n : ℂ) + 2) + 1 - (2 - x) - (n : ℂ) = 2 + x := by ring
  have hEA : (ascPochhammer ℂ n).eval (2 - x - ((n : ℂ) + 2)) =
      (-1 : ℂ) ^ n * (ascPochhammer ℂ n).eval (1 + x) := by
    rw [show 2 - x - ((n : ℂ) + 2) = 1 - (1 + x) - (n : ℂ) by ring,
      Hypergeometric.ascPochhammer_eval_one_sub_sub_nat]
  have hEB : (ascPochhammer ℂ n).eval (2 - x - 1) = (ascPochhammer ℂ n).eval (1 - x) := by
    congr 1; ring
  have hEAB : (ascPochhammer ℂ n).eval (2 - x - ((n : ℂ) + 2) - 1) =
      (-1 : ℂ) ^ n * (ascPochhammer ℂ n).eval (2 + x) := by
    rw [show 2 - x - ((n : ℂ) + 2) - 1 = 1 - (2 + x) - (n : ℂ) by ring,
      Hypergeometric.ascPochhammer_eval_one_sub_sub_nat]
  rw [h1, hEA, hEB, hEAB] at hps
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hsign_n : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hmul_ps := congrArg (((n + 1 : ℕ) : ℂ) * ·) hps
  rw [Hypergeometric.terminatingGeneralized_def, Finset.mul_sum] at hmul_ps
  have hlhs : (∑ m ∈ range (n + 1), ((n + 1 : ℕ) : ℂ) *
      Hypergeometric.generalizedCoeff ![-(n : ℂ), (n : ℂ) + 2, 1] ![2 - x, 2 + x] 1 m) =
      ∑ m ∈ range (n + 1), (-1 : ℂ) ^ m * ((n + m + 1)! : ℂ) /
        (((n - m)! : ℂ) * (ascPochhammer ℂ m).eval (2 - x) * (ascPochhammer ℂ m).eval (2 + x)) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have hmf : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hnmf : ((n - m)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - m).factorial_ne_zero
    have h2mx_m : (ascPochhammer ℂ m).eval (2 - x) ≠ 0 :=
      Hypergeometric.ascPochhammer_eval_ne_zero_of_le hmn h2mx
    have h2px_m : (ascPochhammer ℂ m).eval (2 + x) ≠ 0 :=
      Hypergeometric.ascPochhammer_eval_ne_zero_of_le hmn h2px
    have hneg : (ascPochhammer ℂ m).eval (-(n : ℂ)) * ((n - m)! : ℂ) =
        (-1 : ℂ) ^ m * (n ! : ℂ) := by
      have hch := Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial (K := ℂ) n m
      rw [div_eq_iff hmf] at hch
      have hfac := congrArg (Nat.cast : ℕ → ℂ) (Nat.choose_mul_factorial_mul_factorial hmn)
      push_cast at hfac
      rw [hch]; linear_combination (-1 : ℂ) ^ m * hfac
    have hshift : ((n + 1)! : ℂ) * (ascPochhammer ℂ m).eval ((n : ℂ) + 2) =
        ((n + m + 1)! : ℂ) := by
      have hadd := Hypergeometric.ascPochhammer_eval_add n m (2 : ℂ)
      rw [ascPochhammer_eval_two_eq_factorial, ascPochhammer_eval_two_eq_factorial,
        show (2 : ℂ) + (n : ℂ) = (n : ℂ) + 2 by ring] at hadd
      exact hadd.symm
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, ascPochhammer_eval_one, one_pow, mul_one]
    rw [Nat.factorial_succ n] at hshift; push_cast at hshift ⊢
    field_simp [hn1, hnf, hmf, hnmf, h2mx_m, h2px_m]
    calc
      ((n : ℂ) + 1) * (ascPochhammer ℂ m).eval (-(n : ℂ)) * (ascPochhammer ℂ m).eval ((n : ℂ) + 2) *
          ((n - m)! : ℂ) =
        (-1 : ℂ) ^ m * (((n : ℂ) + 1) * (n ! : ℂ) * (ascPochhammer ℂ m).eval ((n : ℂ) + 2)) := by
          linear_combination
            ((n : ℂ) + 1) * (ascPochhammer ℂ m).eval ((n : ℂ) + 2) * hneg
      _ = (-1 : ℂ) ^ m * ((n + m + 1)! : ℂ) := by
          linear_combination (-1 : ℂ) ^ m * hshift
  rw [hlhs] at hmul_ps
  rw [hmul_ps, ascPochhammer_eval_two_eq_factorial, Nat.factorial_succ n]
  push_cast; field_simp [hn1, hnf, h2mx, h2px, hsign_n]

private lemma pfaff_whipple_ball_sixth {x : ℂ} (hx : ∀ k : ℤ, k ≠ 0 → x ≠ k)
    {w : ℂ} (hw : ‖w‖ < 1 / 6) :
    (1 - w) ^ 2 * Hypergeometric.generalized ![2, 1 + x, 1 - x] ![2 - x, 2 + x] w =
      Hypergeometric.generalized ![1, 1, (3 / 2 : ℂ)] ![2 - x, 2 + x] (-4 * w / (1 - w) ^ 2) := by
  have hw1 : ‖w‖ < 1 := by linarith
  have h1m_norm_pos : 0 < 1 - ‖w‖ := by linarith
  have h1mw_ne : 1 - w ≠ 0 := fun h ↦ by
    have : ‖w‖ = 1 := by rw [show w = 1 by linear_combination -h, norm_one]
    linarith
  let r : ℝ := 4 * ‖w‖ / (1 - ‖w‖) ^ 2
  have hr_lt : r < 1 := by
    dsimp only [r]; rw [div_lt_one (by positivity)]; nlinarith [norm_nonneg w]
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_mul_factorial_sq_le_norm_pochhammer hx
  let F : ℕ × ℕ → ℂ := fun p ↦
    ((-1 : ℂ) ^ p.1 * ((2 * p.1 + 1)! : ℂ) /
      ((ascPochhammer ℂ p.1).eval (2 - x) * (ascPochhammer ℂ p.1).eval (2 + x))) *
    (((p.2 + (2 * p.1 + 1)).choose (2 * p.1 + 1) : ℂ) * w ^ (p.1 + p.2))
  have hF_sum : Summable F := by
    have hrow_norm : ∀ m : ℕ, Summable (fun j : ℕ ↦ ‖F (m, j)‖) := fun m ↦
      ((summable_norm_iff.mpr (hasSum_choose_add_mul_pow hw1 (2 * m + 1)).summable).mul_left
        (‖(-1 : ℂ) ^ m * ((2 * m + 1)! : ℂ) /
          ((ascPochhammer ℂ m).eval (2 - x) * (ascPochhammer ℂ m).eval (2 + x))‖ *
          ‖w ^ m‖)).congr
        fun j ↦ by
          dsimp only [F]
          rw [pow_add w m j, norm_mul, norm_mul, norm_mul, norm_mul (w ^ m)]; ring
    have hrow_bound : ∀ m : ℕ, (∑' j : ℕ, ‖F (m, j)‖) ≤ 2 * c⁻¹ * (1 - ‖w‖)⁻¹ ^ 2 * r ^ m := by
      intro m
      have hgeom_k : HasSum (fun j : ℕ ↦ (((j + (2 * m + 1)).choose (2 * m + 1) : ℝ)) * ‖w‖ ^ j)
          (((1 - ‖w‖)⁻¹) ^ (2 * m + 2)) := by
        have hc := Complex.reCLM.hasSum
          (hasSum_choose_add_mul_pow (show ‖(‖w‖ : ℂ)‖ < 1 by simpa using hw1) (2 * m + 1))
        have hrhs : Complex.reCLM (((1 - (‖w‖ : ℂ))⁻¹) ^ (2 * m + 1 + 1)) =
            ((1 - ‖w‖)⁻¹) ^ (2 * m + 2) := by
          dsimp only [Complex.reCLM_apply]
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv,
            ← Complex.ofReal_pow,
            Complex.ofReal_re]
        rw [hrhs] at hc
        refine hc.congr_fun fun j ↦ ?_
        dsimp only [Complex.reCLM_apply]
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      have htsum_j : (∑' j : ℕ, ‖F (m, j)‖) =
          (((2 * m + 1)! : ℝ) /
            ‖(ascPochhammer ℂ m).eval (2 - x) * (ascPochhammer ℂ m).eval (2 + x)‖) *
            ‖w‖ ^ m * ((1 - ‖w‖)⁻¹) ^ (2 * m + 2) := by
        have hcongr : (fun j : ℕ ↦ ‖F (m, j)‖) = fun j : ℕ ↦
            ((((2 * m + 1)! : ℝ) /
              ‖(ascPochhammer ℂ m).eval (2 - x) * (ascPochhammer ℂ m).eval (2 + x)‖) *
              ‖w‖ ^ m) * (((j + (2 * m + 1)).choose (2 * m + 1) : ℝ) * ‖w‖ ^ j) := by
          ext j; dsimp only [F]
          rw [norm_mul, norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
            one_mul, Complex.norm_natCast, Complex.norm_natCast, norm_pow, pow_add]; ring
        rw [hcongr, tsum_mul_left, hgeom_k.tsum_eq]
      have hchoose_le : ((2 * m + 1)! : ℝ) ≤ 2 * (4 : ℝ) ^ m * ((m + 1)! : ℝ) ^ 2 := by
        have hch := Nat.choose_le_two_pow (2 * m + 1) m
        have hfac := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m + 1 by omega)
        rw [show 2 * m + 1 - m = m + 1 by omega] at hfac
        have hfac_r : ((2 * m + 1)! : ℝ) =
            ((2 * m + 1).choose m : ℝ) * (m ! : ℝ) * ((m + 1)! : ℝ) := by exact_mod_cast hfac.symm
        have hch_r : ((2 * m + 1).choose m : ℝ) ≤ (2 : ℝ) ^ (2 * m + 1) := by exact_mod_cast hch
        have hm_le : (m ! : ℝ) ≤ ((m + 1)! : ℝ) := by
          exact_mod_cast Nat.factorial_le (Nat.le_succ m)
        have hpow2 : (2 : ℝ) ^ (2 * m + 1) = 2 * (4 : ℝ) ^ m := by
          rw [pow_succ, pow_mul]; norm_num; ring
        calc
          ((2 * m + 1)! : ℝ) = ((2 * m + 1).choose m : ℝ) * (m ! : ℝ) * ((m + 1)! : ℝ) := hfac_r
          _ ≤ (2 : ℝ) ^ (2 * m + 1) * ((m + 1)! : ℝ) * ((m + 1)! : ℝ) := by gcongr
          _ = 2 * (4 : ℝ) ^ m * ((m + 1)! : ℝ) ^ 2 := by rw [hpow2]; ring
      have hden_pos : 0 < c * ((m + 1)! : ℝ) ^ 2 := by positivity
      have hfrac_le : ((2 * m + 1)! : ℝ) /
          ‖(ascPochhammer ℂ m).eval (2 - x) * (ascPochhammer ℂ m).eval (2 + x)‖ ≤
          2 * c⁻¹ * (4 : ℝ) ^ m := by
        calc
          ((2 * m + 1)! : ℝ) /
              ‖(ascPochhammer ℂ m).eval (2 - x) * (ascPochhammer ℂ m).eval (2 + x)‖
            ≤ ((2 * m + 1)! : ℝ) / (c * ((m + 1)! : ℝ) ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) hden_pos (hc_le m)
          _ ≤ (2 * (4 : ℝ) ^ m * ((m + 1)! : ℝ) ^ 2) / (c * ((m + 1)! : ℝ) ^ 2) :=
              div_le_div_of_nonneg_right hchoose_le hden_pos.le
          _ = 2 * c⁻¹ * (4 : ℝ) ^ m := by
              have hfac_ne : ((m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero
              field_simp [hc_pos.ne', hfac_ne]
      rw [htsum_j]
      calc
        (((2 * m + 1)! : ℝ) /
            ‖(ascPochhammer ℂ m).eval (2 - x) * (ascPochhammer ℂ m).eval (2 + x)‖) *
            ‖w‖ ^ m * ((1 - ‖w‖)⁻¹) ^ (2 * m + 2)
          ≤ (2 * c⁻¹ * (4 : ℝ) ^ m) * ‖w‖ ^ m * ((1 - ‖w‖)⁻¹) ^ (2 * m + 2) := by gcongr
        _ = 2 * c⁻¹ * (1 - ‖w‖)⁻¹ ^ 2 * r ^ m := by
            dsimp only [r]
            rw [pow_add, pow_mul ((1 - ‖w‖)⁻¹) 2 m, div_pow, mul_pow, inv_pow, div_eq_mul_inv]; ring
    refine Summable.of_norm ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨hrow_norm, ((summable_geometric_of_lt_one (by positivity) hr_lt).mul_left
        (2 * c⁻¹ * (1 - ‖w‖)⁻¹ ^ 2)).of_nonneg_of_le
        (fun m ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hrow_bound⟩)
  have hrow_hasSum : ∀ m : ℕ, HasSum (fun j : ℕ ↦ F (m, j))
      (((1 - w)⁻¹) ^ 2 *
        Hypergeometric.generalizedCoeff ![1, 1, (3 / 2 : ℂ)] ![2 - x, 2 + x]
          (-4 * w / (1 - w) ^ 2) m) := by
    intro m
    refine ((hasSum_choose_add_mul_pow hw1 (2 * m + 1)).mul_left
      ((-1 : ℂ) ^ m * ((2 * m + 1)! : ℂ) /
        ((ascPochhammer ℂ m).eval (2 - x) * (ascPochhammer ℂ m).eval (2 + x)) * w ^ m)).congr_fun
      (fun j ↦ by dsimp only [F]; rw [pow_add w m j]; ring) |>.trans_eq ?_
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, ascPochhammer_eval_one]
    have hmf : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    obtain ⟨h2mx, h2px⟩ := pochhammer_two_pm_ne_zero hx m
    have h4m : (-4 * w / (1 - w) ^ 2) ^ m =
        (-1 : ℂ) ^ m * (4 : ℂ) ^ m * w ^ m * ((1 - w)⁻¹) ^ (2 * m) := by
      rw [div_pow, show (-4 : ℂ) * w = (-1 : ℂ) * ((4 : ℂ) * w) by ring, mul_pow, mul_pow,
        ← pow_mul (1 - w) 2 m, div_eq_mul_inv, inv_pow]; ring
    rw [h4m, show 2 * m + 1 + 1 = 2 * m + 2 by omega, pow_add ((1 - w)⁻¹) (2 * m) 2,
      ← factorial_mul_three_halves_mul_four_pow m]
    field_simp [hmf, h2mx, h2px, h1mw_ne]
  let e : (Σ n : ℕ, {p : ℕ × ℕ // p.1 + p.2 = n}) ≃ ℕ × ℕ :=
    { toFun := fun s ↦ s.2.1, invFun := fun p ↦ ⟨p.1 + p.2, ⟨p, rfl⟩⟩,
      left_inv := fun ⟨n, ⟨p, hp⟩⟩ ↦ by subst hp; rfl, right_inv := fun _ ↦ rfl }
  have hF_sigma : Summable (fun s : Σ n : ℕ, {p : ℕ × ℕ // p.1 + p.2 = n} ↦ F (e s)) :=
    e.summable_iff.mpr hF_sum
  have hdiag : ∀ n : ℕ, HasSum (fun q : {p : ℕ × ℕ // p.1 + p.2 = n} ↦ F q.1)
      (Hypergeometric.generalizedCoeff ![2, 1 + x, 1 - x] ![2 - x, 2 + x] w n) := by
    intro n
    let emb : {m : ℕ // m ∈ range (n + 1)} ↪ {p : ℕ × ℕ // p.1 + p.2 = n} :=
      ⟨fun m ↦ ⟨(m.1, n - m.1), Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp m.2))⟩,
        fun a b h ↦ Subtype.ext (Prod.mk.inj (Subtype.mk.inj h)).1⟩
    let s_n : Finset {p : ℕ × ℕ // p.1 + p.2 = n} := (range (n + 1)).attach.map emb
    have hs_univ : ∀ q : {p : ℕ × ℕ // p.1 + p.2 = n}, q ∈ s_n := by
      rintro ⟨⟨a, b⟩, hab⟩
      refine Finset.mem_map.mpr ⟨⟨a, mem_range.mpr (by omega)⟩, Finset.mem_attach _ _, ?_⟩
      apply Subtype.ext
      exact Prod.ext rfl (by change n - a = b; omega)
    refine (hasSum_sum_of_ne_finset_zero (s := s_n)
      fun q hq ↦ (hq (hs_univ q)).elim).trans_eq (congrArg 𝓝 ?_)
    have hmap : (∑ x ∈ s_n, F x.1) = ∑ m ∈ range (n + 1), F (m, n - m) := by
      dsimp only [s_n]
      rw [Finset.sum_map]
      exact Finset.sum_attach (range (n + 1)) fun m ↦ F (m, n - m)
    rw [hmap]
    have hterm : ∀ m ∈ range (n + 1), F (m, n - m) =
        ((-1 : ℂ) ^ m * ((n + m + 1)! : ℂ) /
          (((n - m)! : ℂ) * (ascPochhammer ℂ m).eval (2 - x) *
            (ascPochhammer ℂ m).eval (2 + x))) * w ^ n := fun m hm ↦ by
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
      dsimp only [F]; rw [show n - m + (2 * m + 1) = n + m + 1 by omega, Nat.add_sub_of_le hmn]
      have hch := congrArg (Nat.cast : ℕ → ℂ)
        (Nat.choose_mul_factorial_mul_factorial (show 2 * m + 1 ≤ n + m + 1 by omega))
      rw [show n + m + 1 - (2 * m + 1) = n - m by omega] at hch; push_cast at hch
      have hfac1 : ((2 * m + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * m + 1).factorial_ne_zero
      have hfac2 : ((n - m)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - m).factorial_ne_zero
      obtain ⟨h2mx, h2px⟩ := pochhammer_two_pm_ne_zero hx m
      field_simp [hfac1, hfac2, h2mx, h2px]
      linear_combination w ^ n * hch
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, pfaff_whipple_coeff_eq hx n,
      Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]; ring
  have hiter_row := hF_sum.hasSum.prod_fiberwise fun m ↦ (hrow_hasSum m).summable.hasSum
  have hiter_diag := hF_sigma.hasSum.sigma fun n ↦ (hdiag n).summable.hasSum
  rw [e.tsum_eq] at hiter_diag
  rw [Hypergeometric.generalized_def, Hypergeometric.generalized_def]
  have h1 : (∑' n : ℕ, Hypergeometric.generalizedCoeff ![2, 1 + x, 1 - x] ![2 - x, 2 + x] w n) =
      ∑' p : ℕ × ℕ, F p :=
    (hiter_diag.congr_fun fun n ↦ (hdiag n).tsum_eq.symm).tsum_eq
  have h2 : ((1 - w)⁻¹) ^ 2 *
      (∑' m : ℕ, Hypergeometric.generalizedCoeff ![1, 1, (3 / 2 : ℂ)] ![2 - x, 2 + x]
        (-4 * w / (1 - w) ^ 2) m) = ∑' p : ℕ × ℕ, F p := by
    rw [← tsum_mul_left]
    exact (hiter_row.congr_fun fun m ↦ (hrow_hasSum m).tsum_eq.symm).tsum_eq
  have h12 := congrArg ((1 - w) ^ 2 * ·) (h1.trans h2.symm)
  simpa [← mul_assoc, h1mw_ne] using h12

private lemma pfaff_whipple_region_preconnected :
    IsPreconnected {w : ℂ | ‖w‖ < 1 ∧ ‖-4 * w / (1 - w) ^ 2‖ < 1} := by
  let U : Set ℂ := {w : ℂ | ‖w‖ < 1 ∧ ‖-4 * w / (1 - w) ^ 2‖ < 1}
  let psi : ℂ → ℂ := fun ζ ↦ ((1 - ζ) ^ (1 / 2 : ℂ) - 1) / ((1 - ζ) ^ (1 / 2 : ℂ) + 1)
  have h1m_re : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, 0 < (1 - ζ).re := fun ζ hζ ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hζ
    have := Complex.re_le_norm ζ; simp only [sub_re, one_re]; linarith
  have hs_re : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, 0 < ((1 - ζ) ^ (1 / 2 : ℂ)).re := fun ζ hζ ↦ by
    have hre := h1m_re ζ hζ
    have hne : 1 - ζ ≠ 0 := fun h ↦ by simp [h] at hre
    have harg_lt : |(1 - ζ).arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    have hre12 : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
    have him12 : (1 / 2 : ℂ).im = 0 := by norm_num
    have hcpow : ((1 - ζ) ^ (1 / 2 : ℂ)).re =
        ‖1 - ζ‖ ^ (1 / 2 : ℝ) * Real.cos ((1 - ζ).arg / 2) := by
      rw [Complex.cpow_def_of_ne_zero hne, Complex.exp_re, mul_re, mul_im, Complex.log_re,
        Complex.log_im, hre12, him12, Real.rpow_def_of_pos (norm_pos_iff.mpr hne)]
      ring_nf
    rw [hcpow]
    exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) _)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp harg_lt).1, Real.pi_pos],
        by linarith [(abs_lt.mp harg_lt).2, Real.pi_pos]⟩)
  have hs_sq : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ((1 - ζ) ^ (1 / 2 : ℂ)) ^ 2 = 1 - ζ := fun ζ hζ ↦ by
    have hre := h1m_re ζ hζ
    have him12 : (1 / 2 : ℂ).im = 0 := by norm_num
    have hre12 : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
    have harg_lt := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    rw [← Complex.cpow_natCast, ← Complex.cpow_mul (x := 1 - ζ),
      show (1 / 2 : ℂ) * (2 : ℕ) = 1 by push_cast; ring, Complex.cpow_one]
    · rw [mul_im, Complex.log_im, hre12, him12, mul_zero, zero_add]
      linarith [(abs_lt.mp harg_lt).1, Real.pi_pos]
    · rw [mul_im, Complex.log_im, hre12, him12, mul_zero, zero_add]
      linarith [(abs_lt.mp harg_lt).2, Real.pi_pos]
  have himg_eq : psi '' Metric.ball (0 : ℂ) 1 = U := by
    ext w; simp only [Set.mem_image, Metric.mem_ball, dist_zero_right, U, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ζ, hζ, rfl⟩
      have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) 1 :=
        Metric.mem_ball.mpr (by simpa [dist_zero_right] using hζ)
      have hre := hs_re ζ hζ_ball; have hsq := hs_sq ζ hζ_ball
      set s : ℂ := (1 - ζ) ^ (1 / 2 : ℂ)
      change s ^ 2 = 1 - ζ at hsq
      have hsp1_ne : s + 1 ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; simp only [add_re, one_re, zero_re] at this; linarith
      have hw_lt : ‖psi ζ‖ < 1 := by
        dsimp only [psi]
        rw [norm_div, div_lt_one (norm_pos_iff.mpr hsp1_ne),
          ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
          Complex.normSq_apply, Complex.normSq_apply]
        simp only [sub_re, one_re, sub_im, one_im, sub_zero, add_re, add_im, add_zero]; nlinarith
      have hk_eq : -4 * psi ζ / (1 - psi ζ) ^ 2 = ζ := by
        dsimp only [psi]
        rw [show 1 - (s - 1) / (s + 1) = 2 / (s + 1) by field_simp [hsp1_ne]; ring]
        have h2_ne : (2 : ℂ) / (s + 1) ≠ 0 := div_ne_zero two_ne_zero hsp1_ne
        dsimp only [s]
        field_simp [hsp1_ne, h2_ne]; linear_combination -4 * hsq
      exact ⟨hw_lt, show ‖-4 * psi ζ / (1 - psi ζ) ^ 2‖ < 1 by rwa [hk_eq]⟩
    · rintro ⟨hw_lt, hζ_lt⟩
      let ζ : ℂ := -4 * w / (1 - w) ^ 2
      have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) 1 :=
        Metric.mem_ball.mpr (by simpa [dist_zero_right, ζ] using hζ_lt)
      refine ⟨ζ, hζ_lt, ?_⟩
      have h1mw_ne : 1 - w ≠ 0 := fun h ↦ by
        have : ‖w‖ = 1 := by rw [show w = 1 by linear_combination -h, norm_one]
        linarith
      let s₀ : ℂ := (1 + w) / (1 - w)
      have hs₀_re : 0 < s₀.re := by
        dsimp only [s₀]
        rw [Complex.div_re, ← add_div]
        simp only [add_re, one_re, add_im, one_im, zero_add, sub_re, sub_im, zero_sub, mul_neg]
        have h1 : Complex.normSq w < 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg w]
        rw [Complex.normSq_apply] at h1
        have hnum : 0 < (1 + w.re) * (1 - w.re) + -(w.im * w.im) := by nlinarith
        exact div_pos hnum (Complex.normSq_pos.mpr h1mw_ne)
      have hs₀_sq : s₀ ^ 2 = 1 - ζ := by dsimp only [s₀, ζ]; field_simp [h1mw_ne]; ring
      set s : ℂ := (1 - ζ) ^ (1 / 2 : ℂ)
      have hsum_ne : s₀ + s ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; simp only [add_re, zero_re] at this
        linarith [hs_re ζ hζ_ball]
      have hs_eq : s = s₀ := by
        rcases mul_eq_zero.mp
            (by linear_combination hs_sq ζ hζ_ball - hs₀_sq : (s - s₀) * (s + s₀) = 0) with h | h
        · exact sub_eq_zero.mp h
        · exact (hsum_ne (by linear_combination h)).elim
      have hs₀p1_ne : s₀ + 1 ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; simp only [add_re, one_re, zero_re] at this
        linarith [hs₀_re]
      dsimp only [psi]; change (s - 1) / (s + 1) = w; rw [hs_eq]; dsimp only [s₀]
      field_simp [h1mw_ne, hs₀p1_ne]; ring
  have hφ_cont : ContinuousOn psi (Metric.ball (0 : ℂ) 1) := fun ζ hζ ↦ by
    have hcpow : ContinuousAt (fun z : ℂ ↦ (1 - z) ^ (1 / 2 : ℂ)) ζ := by
      have hslit : 1 - ζ ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (h1m_re ζ hζ))
      have hev : (fun z : ℂ ↦ Complex.exp (Complex.log (1 - z) * (1 / 2 : ℂ))) =ᶠ[𝓝 ζ]
          fun z ↦ (1 - z) ^ (1 / 2 : ℂ) := by
        filter_upwards
          [(Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)).mem_nhds hslit]
          with z hz
        exact (Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hz) (1 / 2 : ℂ)).symm
      have hcont : ContinuousAt (fun z : ℂ ↦ Complex.exp (Complex.log (1 - z) * (1 / 2 : ℂ))) ζ :=
        (((continuousAt_const.sub continuousAt_id).clog hslit).mul continuousAt_const).cexp
      exact hcont.congr_of_eventuallyEq hev.symm
    have hsp1_ne : (1 - ζ) ^ (1 / 2 : ℂ) + 1 ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp only [add_re, one_re, zero_re] at this
      linarith [hs_re ζ hζ]
    exact ((hcpow.sub continuousAt_const).div
      (hcpow.add continuousAt_const) hsp1_ne).continuousWithinAt
  change IsPreconnected U
  rw [← himg_eq]
  exact (convex_ball (0 : ℂ) 1).isPreconnected.image psi hφ_cont

private lemma differentiableOn_generalized_three_two {x : ℂ} (hx : ∀ k : ℤ, k ≠ 0 → x ≠ k) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ Hypergeometric.generalized ![1, 1, (3 / 2 : ℂ)] ![2 - x, 2 + x] z)
      (Metric.ball 0 1) := by
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_mul_factorial_sq_le_norm_pochhammer hx
  intro z₀ hz₀
  rw [Metric.mem_ball, dist_zero_right] at hz₀
  let R : ℝ := (‖z₀‖ + 1) / 2
  have hR0 : 0 < R := by dsimp only [R]; linarith [norm_nonneg z₀]
  have hR1 : R < 1 := by dsimp only [R]; linarith
  have hdiff_R : DifferentiableOn ℂ
      (fun z : ℂ ↦ Hypergeometric.generalized ![1, 1, (3 / 2 : ℂ)] ![2 - x, 2 + x] z)
      (Metric.ball 0 R) := by
    simp_rw [Hypergeometric.generalized_def]
    refine differentiableOn_tsum_of_summable_norm
      ((summable_geometric_of_lt_one hR0.le hR1).mul_left c⁻¹)
      (fun m ↦ (by
        simp_rw [Hypergeometric.generalizedCoeff_def]
        exact ((differentiable_const _).mul (differentiable_pow m)).div_const _ :
          Differentiable ℂ _).differentiableOn)
      Metric.isOpen_ball (fun m z hz ↦ ?_)
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, ascPochhammer_eval_one]
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hden_pos : 0 < c * ((m + 1)! : ℝ) ^ 2 := by positivity
    have h32 := norm_ascPochhammer_three_halves_le_factorial m
    calc
      ((m ! : ℝ) * (m ! : ℝ) * ‖(ascPochhammer ℂ m).eval (3 / 2 : ℂ)‖ * ‖z‖ ^ m) /
          ((m ! : ℝ) * ‖(ascPochhammer ℂ m).eval (2 - x) * (ascPochhammer ℂ m).eval (2 + x)‖)
        ≤ ((m ! : ℝ) * (m ! : ℝ) * ((m + 1)! : ℝ) * R ^ m) /
            ((m ! : ℝ) * (c * ((m + 1)! : ℝ) ^ 2)) := by
          have hzR : ‖z‖ ^ m ≤ R ^ m := pow_le_pow_left₀ (norm_nonneg z) hz.le m
          have hden := hc_le m; gcongr
      _ = (c⁻¹ / ((m + 1 : ℕ) : ℝ)) * R ^ m := by
          rw [Nat.factorial_succ m]; push_cast
          field_simp [hmf, hc_pos.ne', (by positivity : ((m : ℝ) + 1) ≠ 0)]
      _ ≤ c⁻¹ * R ^ m := mul_le_mul_of_nonneg_right
          (div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos m)) (pow_nonneg hR0.le m)
  exact (hdiff_R.differentiableAt (Metric.isOpen_ball.mem_nhds
    (by rw [Metric.mem_ball, dist_zero_right]; dsimp only [R]; linarith))).differentiableWithinAt

private lemma differentiableOn_generalized_two_one_pm {x : ℂ} (hx : ∀ k : ℤ, k ≠ 0 → x ≠ k) :
    DifferentiableOn ℂ
      (fun w : ℂ ↦ Hypergeometric.generalized ![2, 1 + x, 1 - x] ![2 - x, 2 + x] w)
      (Metric.ball 0 1) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * ‖x‖ + 1)
  intro w₀ hw₀
  rw [Metric.mem_ball, dist_zero_right] at hw₀
  let R : ℝ := (‖w₀‖ + 1) / 2
  have hR0 : 0 < R := by dsimp only [R]; linarith [norm_nonneg w₀]
  have hR1 : R < 1 := by dsimp only [R]; linarith
  let B : ℝ := Finset.sup' (range (K + 1)) nonempty_range_add_one
    fun n ↦ ‖Hypergeometric.generalizedCoeff ![2, 1 + x, 1 - x] ![2 - x, 2 + x] 1 n‖
  let C : ℝ := max B (‖1 - x ^ 2‖)
  have hdiff_R : DifferentiableOn ℂ
      (fun w : ℂ ↦ Hypergeometric.generalized ![2, 1 + x, 1 - x] ![2 - x, 2 + x] w)
      (Metric.ball 0 R) := by
    simp_rw [Hypergeometric.generalized_def]
    refine differentiableOn_tsum_of_summable_norm
      ((summable_geometric_of_lt_one hR0.le hR1).mul_left C)
      (fun n ↦ (by
        simp_rw [Hypergeometric.generalizedCoeff_def]
        exact ((differentiable_const _).mul (differentiable_pow n)).div_const _ :
          Differentiable ℂ _).differentiableOn)
      Metric.isOpen_ball (fun n w hw ↦ ?_)
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hcoeff_w : Hypergeometric.generalizedCoeff ![2, 1 + x, 1 - x] ![2 - x, 2 + x] w n =
        Hypergeometric.generalizedCoeff ![2, 1 + x, 1 - x] ![2 - x, 2 + x] 1 n * w ^ n := by
      simp only [Hypergeometric.generalizedCoeff_def, one_pow, mul_one]; ring
    rw [hcoeff_w, norm_mul, norm_pow]
    rcases le_or_gt n K with hn | hn
    · exact mul_le_mul ((Finset.le_sup' (fun m ↦
          ‖Hypergeometric.generalizedCoeff ![2, 1 + x, 1 - x] ![2 - x, 2 + x] 1 m‖)
          (mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_left _ _))
        (pow_le_pow_left₀ (norm_nonneg w) hw.le n) (pow_nonneg (norm_nonneg w) n) (by positivity)
    · rw [generalizedCoeff_two_one_pm_eq hx 1 n, one_pow, one_mul, norm_mul, norm_div,
        norm_neg, Complex.norm_ofNat]
      have h1_le : ‖1 - x ^ 2‖ / 2 *
          ‖1 / (x - ((n + 1 : ℕ) : ℂ)) - 1 / (x + ((n + 1 : ℕ) : ℂ))‖ ≤ C := by
        calc
          ‖1 - x ^ 2‖ / 2 * ‖1 / (x - ((n + 1 : ℕ) : ℂ)) - 1 / (x + ((n + 1 : ℕ) : ℂ))‖
            ≤ ‖1 - x ^ 2‖ / 2 * 2 := mul_le_mul_of_nonneg_left
              (norm_inv_sub_inv_le_two (hK.trans_le (by exact_mod_cast (by omega : K ≤ n + 1))))
              (by positivity)
          _ = ‖1 - x ^ 2‖ := by ring
          _ ≤ C := le_max_right _ _
      exact mul_le_mul h1_le (pow_le_pow_left₀ (norm_nonneg w) hw.le n)
        (pow_nonneg (norm_nonneg w) n) (by positivity)
  exact (hdiff_R.differentiableAt (Metric.isOpen_ball.mem_nhds
    (by rw [Metric.mem_ball, dist_zero_right]; dsimp only [R]; linarith))).differentiableWithinAt

private lemma pfaff_whipple_eq_on_region {x : ℂ} (hx : ∀ k : ℤ, k ≠ 0 → x ≠ k)
    {w : ℂ} (hw : ‖w‖ < 1) (hz : ‖-4 * w / (1 - w) ^ 2‖ < 1) :
    (1 - w) ^ 2 * Hypergeometric.generalized ![2, 1 + x, 1 - x] ![2 - x, 2 + x] w =
      Hypergeometric.generalized ![1, 1, (3 / 2 : ℂ)] ![2 - x, 2 + x] (-4 * w / (1 - w) ^ 2) := by
  let U : Set ℂ := {u : ℂ | ‖u‖ < 1 ∧ ‖-4 * u / (1 - u) ^ 2‖ < 1}
  have hU_open : IsOpen U := by
    have h2 : IsOpen {u : ℂ | u ≠ 1 ∧ ‖-4 * u / (1 - u) ^ 2‖ < 1} := by
      rw [isOpen_iff_mem_nhds]
      rintro u ⟨hu1, hunorm⟩
      have hcont : ContinuousAt (fun v : ℂ ↦ -4 * v / (1 - v) ^ 2) u :=
        ((continuousAt_const.mul continuousAt_id).div
          ((continuousAt_const.sub continuousAt_id).pow 2)
          (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hu1))))
      have hmem := Filter.inter_mem (isOpen_compl_singleton.mem_nhds hu1)
        (hcont.preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds
            (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hunorm))))
      refine Filter.mem_of_superset hmem fun v hv ↦ ?_
      exact ⟨hv.1, by simpa [Metric.mem_ball, dist_zero_right] using hv.2⟩
    have heq : U = Metric.ball (0 : ℂ) 1 ∩ {u : ℂ | u ≠ 1 ∧ ‖-4 * u / (1 - u) ^ 2‖ < 1} := by
      ext u; simp only [U, Set.mem_ofPred_eq, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ⟨fun hu ↦ by simp [hu] at h1, h2⟩⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [heq]; exact Metric.isOpen_ball.inter h2
  have hlhs_an : AnalyticOnNhd ℂ
      (fun u : ℂ ↦ (1 - u) ^ 2 * Hypergeometric.generalized ![2, 1 + x, 1 - x] ![2 - x, 2 + x] u)
      U :=
    (((differentiable_const (1 : ℂ) |>.sub differentiable_id).pow 2).differentiableOn.mul
      ((differentiableOn_generalized_two_one_pm hx).mono fun _ hu ↦
        Metric.mem_ball.mpr
          (by simpa [dist_zero_right] using (Set.mem_ofPred_eq.mp hu).1))).analyticOnNhd hU_open
  have hrhs_an : AnalyticOnNhd ℂ
      (fun u : ℂ ↦
        Hypergeometric.generalized ![1, 1, (3 / 2 : ℂ)] ![2 - x, 2 + x] (-4 * u / (1 - u) ^ 2))
      U := by
    refine ((differentiableOn_generalized_three_two hx).comp
      (fun u hu ↦ ?_) (fun _ hu ↦ Metric.mem_ball.mpr
        (by simpa [dist_zero_right] using (Set.mem_ofPred_eq.mp hu).2))).analyticOnNhd hU_open
    have h1mu : 1 - u ≠ 0 := fun h ↦ by
      have : ‖u‖ = 1 := by rw [show u = 1 by linear_combination -h, norm_one]
      linarith [(Set.mem_ofPred_eq.mp hu).1]
    exact (((differentiableAt_const (-4 : ℂ)).mul differentiableAt_id).div
      (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).pow 2)
      (pow_ne_zero 2 h1mu)).differentiableWithinAt
  have hfreq : ∃ᶠ u in 𝓝[≠] (0 : ℂ),
      (1 - u) ^ 2 * Hypergeometric.generalized ![2, 1 + x, 1 - x] ![2 - x, 2 + x] u =
        Hypergeometric.generalized ![1, 1, (3 / 2 : ℂ)] ![2 - x, 2 + x] (-4 * u / (1 - u) ^ 2) := by
    have hev : ∀ᶠ u in 𝓝[≠] (0 : ℂ),
        (1 - u) ^ 2 * Hypergeometric.generalized ![2, 1 + x, 1 - x] ![2 - x, 2 + x] u =
          Hypergeometric.generalized ![1, 1, (3 / 2 : ℂ)] ![2 - x, 2 + x] (-4 * u / (1 - u) ^ 2) :=
      nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)) (by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 6)] with u hu
        rw [Metric.mem_ball, dist_zero_right] at hu
        exact pfaff_whipple_ball_sixth hx hu)
    exact hev.frequently
  exact hlhs_an.eqOn_of_preconnected_of_frequently_eq hrhs_an pfaff_whipple_region_preconnected
    (by simp [U]) hfreq ⟨hw, hz⟩

/-- **Section 4 parametric partial-fraction reduction (`\eqref{Hypergenfunvtion0-main-resut2}`
at $b = 1 + \alpha$)**: for $x \in \mathbb{C} \setminus (\mathbb{Z} \setminus \{0\})$ and
$\alpha < 1$ with $\alpha \notin \mathbb{Z}$,
$$\lim_{N \to \infty} \frac{1 - x^2}{\alpha} \sum_{k=1}^N (-1)^k
  \frac{(\alpha)_k}{(1 - \alpha)_k} \left(\frac{1}{x - k} - \frac{1}{x + k}\right) =
  {}_3F_2\left({1, 1, 1 + \alpha \atop 2 - x, 2 + x}; 1\right).$$ -/
theorem tendsto_hypergeom_a_one_param {x : ℂ} (hx : ∀ k : ℤ, k ≠ 0 → x ≠ k)
    {α : ℝ} (hα1 : α < 1) (hα_int : ∀ m : ℤ, α ≠ m) :
    Filter.Tendsto
      (fun N : ℕ ↦ ((1 - x ^ 2) / (α : ℂ)) * ∑ k ∈ range N,
        (-1 : ℂ) ^ (k + 1) *
          (((Polynomial.eval α (ascPochhammer ℝ (k + 1)) : ℝ) : ℂ) /
            ((Polynomial.eval (1 - α) (ascPochhammer ℝ (k + 1)) : ℝ) : ℂ)) *
          (1 / (x - ((k + 1 : ℕ) : ℂ)) - 1 / (x + ((k + 1 : ℕ) : ℂ))))
      Filter.atTop
      (𝓝 (Hypergeometric.generalized ![1, 1, ((1 + α : ℝ) : ℂ)] ![2 - x, 2 + x] 1)) := by
  have hlim := proposition_4_1_paired hx (a := 1) (b := 1 + α) (by linarith)
  rw [Complex.ofReal_one] at hlim
  refine hlim.congr fun N ↦ ?_
  have hbij : (∑ k ∈ Finset.Icc 1 N,
      (prop41Term x 1 (1 + α) (k : ℤ) + prop41Term x 1 (1 + α) (-(k : ℤ)))) =
      ∑ k ∈ range N,
        (prop41Term x 1 (1 + α) ((k + 1 : ℕ) : ℤ) +
          prop41Term x 1 (1 + α) (-((k + 1 : ℕ) : ℤ))) := by
    symm
    refine Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Finset.mem_range.mp hk⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega),
        Nat.sub_add_cancel (Finset.mem_Icc.mp hm).1⟩) (fun _ _ ↦ rfl)
  rw [hbij, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have habs1 : Int.natAbs ((k + 1 : ℕ) : ℤ) = k + 1 := Int.natAbs_natCast (k + 1)
  have habs2 : Int.natAbs (-((k + 1 : ℕ) : ℤ)) = k + 1 := by
    rw [Int.natAbs_neg, Int.natAbs_natCast]
  have hsgn1 : Int.sign ((k + 1 : ℕ) : ℤ) = 1 := Int.sign_eq_one_of_pos (by omega)
  have hsgn2 : Int.sign (-((k + 1 : ℕ) : ℤ)) = -1 := Int.sign_eq_neg_one_of_neg (by omega)
  have hzpow1 : (-1 : ℂ) ^ ((k + 1 : ℕ) : ℤ) = (-1 : ℂ) ^ (k + 1) := zpow_natCast (-1 : ℂ) (k + 1)
  have hzpow2 : (-1 : ℂ) ^ (-((k + 1 : ℕ) : ℤ)) = (-1 : ℂ) ^ (k + 1) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, show (-1 : ℂ)⁻¹ = -1 by norm_num]
  have h1_poch : (Polynomial.eval (1 : ℝ) (ascPochhammer ℝ k) : ℝ) = (k ! : ℝ) := by
    simp [ascPochhammer_eval_one]
  have hG_num : Complex.Gamma (3 - (1 : ℂ) - ((1 + α : ℝ) : ℂ)) =
      ((Real.Gamma (1 - α) : ℝ) : ℂ) := by
    rw [show (3 - (1 : ℂ) - ((1 + α : ℝ) : ℂ)) = ((1 - α : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal]
  have hG_den1 : Complex.Gamma (2 + ((k + 1 : ℕ) : ℂ) - (1 : ℂ)) = (((k + 1)! : ℝ) : ℂ) := by
    rw [show (2 + ((k + 1 : ℕ) : ℂ) - (1 : ℂ)) = (((k + 1 : ℕ) : ℂ) + 1) by push_cast; ring,
      Complex.Gamma_nat_eq_factorial]; push_cast; rfl
  have hG_den2 : Complex.Gamma (2 + ((k + 1 : ℕ) : ℂ) - ((1 + α : ℝ) : ℂ)) =
      ((Real.Gamma ((1 - α) + (k + 1 : ℕ)) : ℝ) : ℂ) := by
    rw [show (2 + ((k + 1 : ℕ) : ℂ) - ((1 + α : ℝ) : ℂ)) =
      (((1 - α) + (k + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
  have h1a_nonneg : ∀ m : ℕ, 1 - α ≠ -(m : ℝ) := fun m h ↦
    hα_int ((m : ℤ) + 1) (by push_cast; linarith)
  have hG_1a_ne : Real.Gamma (1 - α) ≠ 0 := Real.Gamma_ne_zero h1a_nonneg
  have hG_shift : Real.Gamma ((1 - α) + (k + 1 : ℕ)) =
      (Polynomial.eval (1 - α) (ascPochhammer ℝ (k + 1)) : ℝ) * Real.Gamma (1 - α) := by
    have h := Real.Gamma_add_nat_div_Gamma_eq (1 - α) h1a_nonneg (n := k + 1)
    rwa [div_eq_iff hG_1a_ne] at h
  have hα_succ : (Polynomial.eval α (ascPochhammer ℝ (k + 1)) : ℝ) =
      α * (Polynomial.eval (1 + α) (ascPochhammer ℝ k) : ℝ) := by
    simpa [add_comm] using Hypergeometric.ascPochhammer_eval_succ_left k α
  have h1a_poch_ne : (Polynomial.eval (1 - α) (ascPochhammer ℝ (k + 1)) : ℝ) ≠ 0 := by
    rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨j, _, hj⟩
    exact hα_int ((j : ℤ) + 1) (by push_cast; linarith)
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fun h ↦ hα_int 0 (by simpa using h))
  have hk1_ne : (((k + 1 : ℕ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
  have hG_c_ne : ((Real.Gamma (1 - α) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hG_1a_ne
  have h1a_c_ne : ((Polynomial.eval (1 - α) (ascPochhammer ℝ (k + 1)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr h1a_poch_ne
  simp only [prop41Term_def, habs1, habs2, Nat.add_sub_cancel, hsgn1, hsgn2, hzpow1, hzpow2,
    h1_poch, Int.cast_natCast, Int.cast_neg, Int.cast_one, Complex.ofReal_one, hG_num, hG_den1,
    hG_den2, hG_shift, hα_succ, ← sub_eq_add_neg]
  rw [Nat.factorial_succ]; push_cast
  have hfac_c : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp [hα_ne, hfac_c, hk1_ne, hG_c_ne, h1a_c_ne]
  ring

/-- **Theorem 2.3 (`\label{thm-one-hyparadigama}`, cleared-denominator `tsum` form)**:
for $x \in \mathbb{C} \setminus (\mathbb{Z} \setminus \{0\})$ and $t \in (0, 1]$,
$$(1 - t)\,{}_3F_2\left({1, 1, 3/2 \atop 2 - x, 2 + x}; 1 - t\right) =
  2(1 - x^2) \sum_{n=1}^\infty \left(\frac{\sqrt{t} - 1}{\sqrt{t} + 1}\right)^n
    \left(\frac{1}{x - n} - \frac{1}{x + n}\right).$$ -/
theorem theorem_2_3_mul {x : ℂ} (hx : ∀ k : ℤ, k ≠ 0 → x ≠ k)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - (t : ℂ)) *
        Hypergeometric.generalized ![1, 1, (3 / 2 : ℂ)] ![2 - x, 2 + x] ((1 - t : ℝ) : ℂ) =
      2 * (1 - x ^ 2) * ∑' n : ℕ,
        (((Real.sqrt t - 1) / (Real.sqrt t + 1) : ℝ) : ℂ) ^ (n + 1) *
          (1 / (x - ((n + 1 : ℕ) : ℂ)) - 1 / (x + ((n + 1 : ℕ) : ℂ))) := by
  rcases eq_or_lt_of_le ht1 with rfl | ht_lt
  · simp
  · set s : ℝ := Real.sqrt t
    have hs0 : 0 < s := Real.sqrt_pos.mpr ht0
    have hssq : s ^ 2 = t := Real.sq_sqrt ht0.le
    have hs1 : s < 1 := by nlinarith
    set w : ℝ := (s - 1) / (s + 1)
    have hw_neg : w < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
    have hw_gt : -1 < w := by dsimp only [w]; rw [lt_div_iff₀ (by linarith)]; linarith
    have hw_norm : ‖(w : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr ⟨hw_gt, by linarith⟩
    have hsp1_ne : (s : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < s + 1).ne'
    have h1mw_ne : 1 - (w : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < 1 - w).ne'
    have h1mt_eq : ((1 - t : ℝ) : ℂ) = -4 * (w : ℂ) / (1 - (w : ℂ)) ^ 2 := by
      have hw_c : (w : ℂ) = ((s : ℂ) - 1) / ((s : ℂ) + 1) := by dsimp only [w]; push_cast; rfl
      have ht_c : ((1 - t : ℝ) : ℂ) = 1 - (s : ℂ) ^ 2 := by rw [← hssq]; push_cast; rfl
      rw [ht_c, hw_c]; field_simp [hsp1_ne]; ring
    have hz_norm : ‖-4 * (w : ℂ) / (1 - (w : ℂ)) ^ 2‖ < 1 := by
      rw [← h1mt_eq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    have hpw := pfaff_whipple_eq_on_region hx hw_norm hz_norm
    rw [← h1mt_eq, generalized_two_one_pm_eq_tsum hx] at hpw
    have hmul := congrArg ((1 - (t : ℂ)) * ·) hpw
    have h1mt_c : 1 - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; rfl
    have hcoef : (1 - (t : ℂ)) * ((1 - (w : ℂ)) ^ 2 * (-(1 - x ^ 2) / 2)) =
        2 * (1 - x ^ 2) * (w : ℂ) := by
      rw [h1mt_c, h1mt_eq]; field_simp [h1mw_ne]; ring
    calc
      (1 - (t : ℂ)) *
          Hypergeometric.generalized ![1, 1, (3 / 2 : ℂ)] ![2 - x, 2 + x] ((1 - t : ℝ) : ℂ)
        = (1 - (t : ℂ)) *
            ((1 - (w : ℂ)) ^ 2 * (-(1 - x ^ 2) / 2 * ∑' n : ℕ,
              (w : ℂ) ^ n * (1 / (x - ((n + 1 : ℕ) : ℂ)) - 1 / (x + ((n + 1 : ℕ) : ℂ))))) :=
          hmul.symm
      _ = (2 * (1 - x ^ 2) * (w : ℂ)) * ∑' n : ℕ,
            (w : ℂ) ^ n * (1 / (x - ((n + 1 : ℕ) : ℂ)) - 1 / (x + ((n + 1 : ℕ) : ℂ))) := by
          rw [← mul_assoc ((1 - (w : ℂ)) ^ 2), ← mul_assoc (1 - (t : ℂ)), hcoef]
      _ = 2 * (1 - x ^ 2) * ∑' n : ℕ,
            (w : ℂ) ^ (n + 1) * (1 / (x - ((n + 1 : ℕ) : ℂ)) - 1 / (x + ((n + 1 : ℕ) : ℂ))) := by
          rw [mul_assoc, ← tsum_mul_left]
          exact congrArg _ (tsum_congr fun n ↦ by rw [pow_succ']; ring)

/-- **Theorem 2.3 (`\label{thm-one-hyparadigama}`, divided `tsum` form on `(0, 1)`)**:
for $x \in \mathbb{C} \setminus (\mathbb{Z} \setminus \{0\})$ and $t \in (0, 1)$,
$${}_3F_2\left({1, 1, 3/2 \atop 2 - x, 2 + x}; 1 - t\right) =
  \frac{2(1 - x^2)}{1 - t} \sum_{n=1}^\infty \left(\frac{\sqrt{t} - 1}{\sqrt{t} + 1}\right)^n
    \left(\frac{1}{x - n} - \frac{1}{x + n}\right).$$ -/
theorem theorem_2_3 {x : ℂ} (hx : ∀ k : ℤ, k ≠ 0 → x ≠ k)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Hypergeometric.generalized ![1, 1, (3 / 2 : ℂ)] ![2 - x, 2 + x] ((1 - t : ℝ) : ℂ) =
      (2 * (1 - x ^ 2) / (1 - (t : ℂ))) * ∑' n : ℕ,
        (((Real.sqrt t - 1) / (Real.sqrt t + 1) : ℝ) : ℂ) ^ (n + 1) *
          (1 / (x - ((n + 1 : ℕ) : ℂ)) - 1 / (x + ((n + 1 : ℕ) : ℂ))) := by
  have h1mt : 1 - (t : ℂ) ≠ 0 := by
    simpa using Complex.ofReal_ne_zero.mpr (by linarith : (0 : ℝ) < 1 - t).ne'
  rw [div_mul_eq_mul_div, eq_div_iff h1mt, mul_comm]
  exact theorem_2_3_mul hx ht0 ht1.le

/-- **Theorem 2.3 (`\label{thm-one-hyparadigama}`, cleared-denominator partial-sum limit on
`[0, 1]`)**: for $x \in \mathbb{C} \setminus (\mathbb{Z} \setminus \{0\})$ and $t \in [0, 1]$,
$$\lim_{N \to \infty} 2(1 - x^2) \sum_{n=1}^N \left(\frac{\sqrt{t} - 1}{\sqrt{t} + 1}\right)^n
    \left(\frac{1}{x - n} - \frac{1}{x + n}\right) =
  (1 - t)\,{}_3F_2\left({1, 1, 3/2 \atop 2 - x, 2 + x}; 1 - t\right).$$ -/
theorem theorem_2_3_mul_tendsto {x : ℂ} (hx : ∀ k : ℤ, k ≠ 0 → x ≠ k)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Filter.Tendsto
      (fun N : ℕ ↦ 2 * (1 - x ^ 2) * ∑ n ∈ range N,
        (((Real.sqrt t - 1) / (Real.sqrt t + 1) : ℝ) : ℂ) ^ (n + 1) *
          (1 / (x - ((n + 1 : ℕ) : ℂ)) - 1 / (x + ((n + 1 : ℕ) : ℂ))))
      Filter.atTop
      (𝓝 ((1 - (t : ℂ)) *
        Hypergeometric.generalized ![1, 1, (3 / 2 : ℂ)] ![2 - x, 2 + x] ((1 - t : ℝ) : ℂ))) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp only [Real.sqrt_zero, zero_sub, zero_add, neg_div, div_self (by norm_num : (1 : ℝ) ≠ 0),
      Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, sub_zero, one_mul]
    have hlim := tendsto_hypergeom_a_one_param hx (α := 1 / 2) (by norm_num) (fun m h ↦ by
      have : (1 : ℤ) = 2 * m := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * (m : ℝ))
      omega)
    have hcast1 : ((1 + (1 / 2 : ℝ) : ℝ) : ℂ) = (3 / 2 : ℂ) := by push_cast; ring
    have hcast2 : (((1 / 2 : ℝ) : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; ring
    rw [hcast1, hcast2] at hlim
    refine hlim.congr fun N ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [h12, div_self (by
      have hp : 0 < (Polynomial.eval (1 / 2 : ℝ) (ascPochhammer ℝ (k + 1)) : ℝ) := by
        induction k + 1 with
        | zero => simp
        | succ m ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by positivity)
      exact Complex.ofReal_ne_zero.mpr hp.ne')]
    field_simp [(by norm_num : (2 : ℂ) ≠ 0)]
  · rcases eq_or_lt_of_le ht1 with rfl | ht_lt
    · simp
    · set s : ℝ := Real.sqrt t
      have hs0 : 0 < s := Real.sqrt_pos.mpr ht_pos
      have hssq : s ^ 2 = t := Real.sq_sqrt ht_pos.le
      have hs1 : s < 1 := by nlinarith
      set w : ℝ := (s - 1) / (s + 1)
      have hs_pos1 : 0 < s + 1 := by linarith
      have hs_sub1 : s - 1 < 0 := by linarith
      have hw_norm : ‖(w : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact ⟨by dsimp only [w]; rw [lt_div_iff₀ hs_pos1]; linarith,
          (div_neg_of_neg_of_pos hs_sub1 hs_pos1).trans zero_lt_one⟩
      have hsum := ((summable_geom_mul_inv_sub_inv (x := x) hw_norm).mul_left (w : ℂ)).congr
        fun n ↦ by rw [← mul_assoc, ← pow_succ']
      rw [theorem_2_3_mul hx ht_pos ht1]
      exact hsum.hasSum.tendsto_sum_nat.const_mul (2 * (1 - x ^ 2))

/-- **Theorem 2.3 (`\label{thm-one-hyparadigama}`, Eq. `\eqref{thm-one-equ-hyparadigama}`,
divided partial-sum limit on `[0, 1)`)**:
for $x \in \mathbb{C} \setminus (\mathbb{Z} \setminus \{0\})$ and $t \in [0, 1)$,
$$\lim_{N \to \infty} \frac{2(1 - x^2)}{1 - t} \sum_{n=1}^N
    \left(\frac{\sqrt{t} - 1}{\sqrt{t} + 1}\right)^n
    \left(\frac{1}{x - n} - \frac{1}{x + n}\right) =
  {}_3F_2\left({1, 1, 3/2 \atop 2 - x, 2 + x}; 1 - t\right).$$ -/
theorem theorem_2_3_tendsto {x : ℂ} (hx : ∀ k : ℤ, k ≠ 0 → x ≠ k)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Filter.Tendsto
      (fun N : ℕ ↦ (2 * (1 - x ^ 2) / (1 - (t : ℂ))) * ∑ n ∈ range N,
        (((Real.sqrt t - 1) / (Real.sqrt t + 1) : ℝ) : ℂ) ^ (n + 1) *
          (1 / (x - ((n + 1 : ℕ) : ℂ)) - 1 / (x + ((n + 1 : ℕ) : ℂ))))
      Filter.atTop
      (𝓝 (Hypergeometric.generalized ![1, 1, (3 / 2 : ℂ)] ![2 - x, 2 + x] ((1 - t : ℝ) : ℂ))) := by
  have h1mt : 1 - (t : ℂ) ≠ 0 := by
    simpa using Complex.ofReal_ne_zero.mpr (by linarith : (0 : ℝ) < 1 - t).ne'
  have hlim := (theorem_2_3_mul_tendsto hx ht0 ht1.le).const_mul ((1 - (t : ℂ))⁻¹)
  have heq : (1 - (t : ℂ))⁻¹ * ((1 - (t : ℂ)) *
      Hypergeometric.generalized ![1, 1, (3 / 2 : ℂ)] ![2 - x, 2 + x] ((1 - t : ℝ) : ℂ)) =
      Hypergeometric.generalized ![1, 1, (3 / 2 : ℂ)] ![2 - x, 2 + x] ((1 - t : ℝ) : ℂ) := by
    field_simp [h1mt]
  rw [heq] at hlim
  exact hlim.congr fun N ↦ by field_simp [h1mt]

end ParametricHypergeometric

end Papers.arxiv_2510_09052

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikram Das, Atanu Manna, "An improved
   Copson inequality", arXiv:2508.00388, https://arxiv.org/abs/2508.00388. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00388.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Improved Discrete Hardy Inequality with Power Weights

This module formalizes Section 2 of Bikram Das and Atanu Manna, *An improved Copson inequality*
(`arXiv:2508.00388`), establishing the sharp two-sided improvement of the discrete Hardy
inequality with power weights $n^\alpha$ for all $\alpha \in [0, 1)$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_00388.one_add_two_rpow_sub_gt`: strict lower bound
  $1 + 2^\alpha - 2^{(1+\alpha)/2} > (\alpha - 1)^2 / 4$ for $\alpha \in [0, 1)$.
* `Papers.arxiv_2508_00388.powerHardyWeight_gt`: strict pointwise weight bound
  $w_n(\alpha) > \frac{(\alpha - 1)^2}{4} n^{\alpha - 2}$ for all $\alpha \in [0, 1)$ and
  $n \geq 1$.
* `Papers.arxiv_2508_00388.improved_power_hardy_le`: upper bound of the weighted $\ell^2$ sum
  $\sum_{n=1}^\infty w_n(\alpha) |A_n|^2$ by $\sum_{n=1}^\infty |A_n - A_{n-1}|^2 n^\alpha$.
* `Papers.arxiv_2508_00388.improved_power_hardy`: full two-sided improved discrete Hardy
  inequality with power weights $n^\alpha$ for nontrivial finitely supported sequences with
  $A_0 = 0$ and $\alpha \in [0, 1)$.
* `Papers.arxiv_2508_00388.improved_power_hardy_nonvacuous`: concrete instantiation on a
  single-site sequence at $\alpha = 1/2$.

## Source correspondence

* Lemma 2.1: `one_add_two_rpow_sub_gt`.
* Theorem 2.2: `powerHardyWeight_gt`, `improved_power_hardy_le`,
  `improved_power_hardy`.

## Formalization Notes

None in Section 2.
-/

public section

namespace Papers.arxiv_2508_00388

open Real

private noncomputable def auxWeightOneFn (t : ℝ) : ℝ :=
  1 + (2 : ℝ) ^ t - (2 : ℝ) ^ ((1 + t) / 2) - (t - 1) ^ 2 / 4

private noncomputable def auxWeightOneDeriv (t : ℝ) : ℝ :=
  (Real.log 2 / 2) * ((2 : ℝ) ^ (t + 1) - (2 : ℝ) ^ ((1 + t) / 2)) + (1 - t) / 2

private lemma hasDerivAt_auxWeightOneFn (t : ℝ) :
    HasDerivAt auxWeightOneFn (auxWeightOneDeriv t) t := by
  have h1 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 t := hasDerivAt_const t (1 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) ^ s) (Real.log 2 * 1 * (2 : ℝ) ^ t) t :=
    (hasDerivAt_id t).const_rpow (by norm_num : (0 : ℝ) < 2)
  have h3 : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) ^ ((1 + s) / 2))
      (Real.log 2 * (1 / 2) * (2 : ℝ) ^ ((1 + t) / 2)) t :=
    (((hasDerivAt_id t).const_add (1 : ℝ)).div_const 2).const_rpow
      (by norm_num : (0 : ℝ) < 2)
  have h4 : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2 / 4)
      (((2 : ℕ) * (t - 1) ^ (2 - 1) * 1) / 4) t :=
    (((hasDerivAt_id t).sub_const 1).pow 2).div_const 4
  have hcomb := ((h1.add h2).sub h3).sub h4
  convert hcomb using 1
  · rfl
  · have hpow : (2 : ℝ) ^ (t + 1) = 2 * (2 : ℝ) ^ t := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, mul_comm]
    unfold auxWeightOneDeriv
    rw [hpow]
    push_cast
    ring

private lemma auxWeightOneDeriv_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 < auxWeightOneDeriv t := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hexp : (1 + t) / 2 < t + 1 := by linarith
  have hpow : (2 : ℝ) ^ ((1 + t) / 2) < (2 : ℝ) ^ (t + 1) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hexp
  have hlin : 0 < (1 - t) / 2 := by linarith
  unfold auxWeightOneDeriv
  positivity

private lemma auxWeightOneFn_zero_pos : 0 < auxWeightOneFn 0 := by
  have hhalf : (2 : ℝ) ^ ((1 + (0 : ℝ)) / 2) = Real.sqrt 2 := by
    norm_num [Real.sqrt_eq_rpow]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsqrt_lt : Real.sqrt 2 < 7 / 4 := by
    nlinarith [Real.sqrt_nonneg 2]
  simp only [auxWeightOneFn, hhalf]
  norm_num
  linarith

/-- Lemma 2.1: for every $\alpha \in [0, 1)$,
$$1 + 2^\alpha - 2^{(1+\alpha)/2} > \frac{1}{4}(\alpha - 1)^2.$$ -/
theorem one_add_two_rpow_sub_gt {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    (α - 1) ^ 2 / 4 < 1 + (2 : ℝ) ^ α - (2 : ℝ) ^ ((1 + α) / 2) := by
  have h0 : 0 < auxWeightOneFn α := by
    rcases eq_or_lt_of_le hα.1 with rfl | hpos
    · exact auxWeightOneFn_zero_pos
    · have hmono : StrictMonoOn auxWeightOneFn (Set.Icc 0 α) :=
        strictMonoOn_Icc_of_hasDerivAt_pos
          (fun t _ ↦ hasDerivAt_auxWeightOneFn t)
          (fun t ht ↦ auxWeightOneDeriv_pos ht.1.le (lt_trans ht.2 hα.2))
      have hlt : auxWeightOneFn 0 < auxWeightOneFn α :=
        hmono (Set.left_mem_Icc.mpr hpos.le) (Set.right_mem_Icc.mpr hpos.le) hpos
      exact lt_trans auxWeightOneFn_zero_pos hlt
  simpa [auxWeightOneFn, sub_pos] using h0

private noncomputable def auxRemFn (α x : ℝ) : ℝ :=
  (1 + (1 + x) ^ α - (1 - x) ^ ((1 - α) / 2) - (1 + x) ^ ((1 + α) / 2)) -
    ((α - 1) ^ 2 / 4) * x ^ 2

private noncomputable def auxRemDeriv1 (α x : ℝ) : ℝ :=
  α * (1 + x) ^ (α - 1) + ((1 - α) / 2) * (1 - x) ^ ((-1 - α) / 2) -
    ((1 + α) / 2) * (1 + x) ^ ((α - 1) / 2) - ((α - 1) ^ 2 / 2) * x

private noncomputable def auxRemDeriv2 (α x : ℝ) : ℝ :=
  α * (α - 1) * (1 + x) ^ (α - 2) +
    ((1 - α ^ 2) / 4) * ((1 - x) ^ ((-3 - α) / 2) + (1 + x) ^ ((α - 3) / 2)) -
    (α - 1) ^ 2 / 2

private noncomputable def auxRemDeriv3 (α x : ℝ) : ℝ :=
  α * (1 - α) * (2 - α) * (1 + x) ^ (α - 3) +
    ((1 - α ^ 2) / 4) *
      (((3 + α) / 2) * (1 - x) ^ ((-5 - α) / 2) - ((3 - α) / 2) * (1 + x) ^ ((α - 5) / 2))

private lemma hasDerivAt_one_add_rpow (p : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    HasDerivAt (fun y : ℝ ↦ (1 + y) ^ p) (p * (1 + x) ^ (p - 1)) x := by
  have hne : 1 + x ≠ 0 := by linarith [hx.1]
  have hd : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ p) (1 * p * (1 + x) ^ (p - 1)) x :=
    ((hasDerivAt_id x).const_add (1 : ℝ)).rpow_const (p := p) (Or.inl hne)
  convert hd using 1
  ring

private lemma hasDerivAt_one_sub_rpow (p : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    HasDerivAt (fun y : ℝ ↦ (1 - y) ^ p) (-p * (1 - x) ^ (p - 1)) x := by
  have hne : 1 - x ≠ 0 := by linarith [hx.2]
  have hd : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ p) ((0 - 1) * p * (1 - x) ^ (p - 1)) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).rpow_const (p := p) (Or.inl hne)
  convert hd using 1
  ring

private lemma hasDerivAt_auxRemFn (α : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    HasDerivAt (auxRemFn α) (auxRemDeriv1 α x) x := by
  have h1 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 x := hasDerivAt_const x (1 : ℝ)
  have h2 := hasDerivAt_one_add_rpow α hx
  have h3 := hasDerivAt_one_sub_rpow ((1 - α) / 2) hx
  have h4 := hasDerivAt_one_add_rpow ((1 + α) / 2) hx
  have h5 : HasDerivAt (fun y : ℝ ↦ ((α - 1) ^ 2 / 4) * y ^ 2)
      (((α - 1) ^ 2 / 4) * ((2 : ℕ) * x ^ (2 - 1) * 1)) x :=
    ((hasDerivAt_id x).pow 2).const_mul ((α - 1) ^ 2 / 4)
  have hcomb := (((h1.add h2).sub h3).sub h4).sub h5
  convert hcomb using 1
  · rfl
  · have he1 : (1 - α) / 2 - 1 = (-1 - α) / 2 := by ring
    have he2 : (1 + α) / 2 - 1 = (α - 1) / 2 := by ring
    unfold auxRemDeriv1
    rw [he1, he2]
    push_cast
    ring

private lemma hasDerivAt_auxRemDeriv1 (α : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    HasDerivAt (auxRemDeriv1 α) (auxRemDeriv2 α x) x := by
  have h1 := (hasDerivAt_one_add_rpow (α - 1) hx).const_mul α
  have h2 := (hasDerivAt_one_sub_rpow ((-1 - α) / 2) hx).const_mul ((1 - α) / 2)
  have h3 := (hasDerivAt_one_add_rpow ((α - 1) / 2) hx).const_mul ((1 + α) / 2)
  have h4 := (hasDerivAt_id x).const_mul ((α - 1) ^ 2 / 2)
  have hcomb := ((h1.add h2).sub h3).sub h4
  convert hcomb using 1
  · rfl
  · have he1 : α - 1 - 1 = α - 2 := by ring
    have he2 : (-1 - α) / 2 - 1 = (-3 - α) / 2 := by ring
    have he3 : (α - 1) / 2 - 1 = (α - 3) / 2 := by ring
    unfold auxRemDeriv2
    rw [he1, he2, he3]
    ring

private lemma hasDerivAt_auxRemDeriv2 (α : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    HasDerivAt (auxRemDeriv2 α) (auxRemDeriv3 α x) x := by
  have h1 := (hasDerivAt_one_add_rpow (α - 2) hx).const_mul (α * (α - 1))
  have h2 := ((hasDerivAt_one_sub_rpow ((-3 - α) / 2) hx).add
    (hasDerivAt_one_add_rpow ((α - 3) / 2) hx)).const_mul ((1 - α ^ 2) / 4)
  have h3 : HasDerivAt (fun _ : ℝ ↦ (α - 1) ^ 2 / 2) 0 x :=
    hasDerivAt_const x ((α - 1) ^ 2 / 2)
  have hcomb := (h1.add h2).sub h3
  convert hcomb using 1
  · rfl
  · have he1 : α - 2 - 1 = α - 3 := by ring
    have he2 : (-3 - α) / 2 - 1 = (-5 - α) / 2 := by ring
    have he3 : (α - 3) / 2 - 1 = (α - 5) / 2 := by ring
    unfold auxRemDeriv3
    rw [he1, he2, he3]
    ring

private lemma auxRemFn_zero (α : ℝ) : auxRemFn α 0 = 0 := by
  simp [auxRemFn]

private lemma auxRemDeriv1_zero (α : ℝ) : auxRemDeriv1 α 0 = 0 := by
  simp only [auxRemDeriv1, add_zero, sub_zero, Real.one_rpow, mul_one, mul_zero]
  ring

private lemma auxRemDeriv2_zero (α : ℝ) : auxRemDeriv2 α 0 = 0 := by
  simp only [auxRemDeriv2, add_zero, sub_zero, Real.one_rpow, mul_one]
  ring

private lemma auxRemDeriv3_pos {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) (1 / 2)) : 0 < auxRemDeriv3 α x := by
  have hα0 : 0 ≤ α := hα.1
  have hα1 : α < 1 := hα.2
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 / 2 := hx.2
  have hterm1 : 0 ≤ α * (1 - α) * (2 - α) * (1 + x) ^ (α - 3) := by
    have h1a : 0 ≤ α * (1 - α) * (2 - α) :=
      mul_nonneg (mul_nonneg hα0 (by linarith)) (by linarith)
    have h1b : 0 ≤ (1 + x) ^ (α - 3) := Real.rpow_nonneg (by linarith) _
    exact mul_nonneg h1a h1b
  have hcoeff : 0 < (1 - α ^ 2) / 4 := by nlinarith
  have hp_lt_one : (1 + x) ^ ((α - 5) / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  have hq_gt_one : 1 < (1 - x) ^ ((-5 - α) / 2) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg (by linarith) (by linarith) (by linarith)
  have hc_pos : 0 < (3 - α) / 2 := by linarith
  have hc_le : (3 - α) / 2 ≤ (3 + α) / 2 := by linarith
  have hdiff_pos :
      0 < ((3 + α) / 2) * (1 - x) ^ ((-5 - α) / 2) -
        ((3 - α) / 2) * (1 + x) ^ ((α - 5) / 2) := by
    nlinarith
  unfold auxRemDeriv3
  linarith [mul_pos hcoeff hdiff_pos]

private lemma auxRemFn_pos {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {x : ℝ}
    (hx : x ∈ Set.Ioc (0 : ℝ) (1 / 2)) : 0 < auxRemFn α x :=
  pos_of_deriv3_pos (by norm_num : (0 : ℝ) < 1 / 2)
    (fun y hy ↦ hasDerivAt_auxRemFn α hy)
    (fun y hy ↦ hasDerivAt_auxRemDeriv1 α hy)
    (fun y hy ↦ hasDerivAt_auxRemDeriv2 α hy)
    (le_of_eq (auxRemFn_zero α).symm)
    (le_of_eq (auxRemDeriv1_zero α).symm)
    (le_of_eq (auxRemDeriv2_zero α).symm)
    (fun y hy ↦ auxRemDeriv3_pos hα hy)
    x hx

/-- Pointwise strict lower bound on the improved power Hardy weight:
for every $\alpha \in [0, 1)$ and $n \geq 1$,
$$w_n(\alpha) > \frac{(\alpha - 1)^2}{4} n^{\alpha - 2}.$$ -/
theorem powerHardyWeight_gt {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) :
    ((α - 1) ^ 2 / 4) * ((n : ℝ) ^ (α - 2)) < powerHardyWeight α n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [powerHardyWeight_one]
    simp only [Nat.cast_one, Real.one_rpow, mul_one]
    exact one_add_two_rpow_sub_gt hα
  · rw [powerHardyWeight_of_two_le α hn2]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hx_mem : (1 / (n : ℝ)) ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
      ⟨div_pos zero_lt_one hn_pos,
        div_le_div_of_nonneg_left zero_le_one (by norm_num) hn_ge2⟩
    have hrem : ((α - 1) ^ 2 / 4) * (1 / (n : ℝ)) ^ 2 <
        1 + (1 + 1 / (n : ℝ)) ^ α - (1 - 1 / (n : ℝ)) ^ ((1 - α) / 2) -
          (1 + 1 / (n : ℝ)) ^ ((1 + α) / 2) := by
      simpa [auxRemFn, sub_pos] using auxRemFn_pos hα hx_mem
    have hexp : ((n : ℝ) ^ (α - 2)) = (n : ℝ) ^ α * (1 / (n : ℝ)) ^ 2 := by
      have hsub : α - 2 = α + (-2 : ℝ) := by ring
      rw [hsub, Real.rpow_add hn_pos, Real.rpow_neg hn_pos.le]
      norm_num [Real.rpow_natCast]
    calc
      ((α - 1) ^ 2 / 4) * ((n : ℝ) ^ (α - 2))
          = (n : ℝ) ^ α * (((α - 1) ^ 2 / 4) * (1 / (n : ℝ)) ^ 2) := by
            rw [hexp]
            ring
      _ < (n : ℝ) ^ α *
            (1 + (1 + 1 / (n : ℝ)) ^ α - (1 - 1 / (n : ℝ)) ^ ((1 - α) / 2) -
              (1 + 1 / (n : ℝ)) ^ ((1 + α) / 2)) :=
            mul_lt_mul_of_pos_left hrem (Real.rpow_pos_of_pos hn_pos α)

/-- Upper bound of the improved power Hardy inequality: for every finitely
supported sequence $A : \mathbb{N} \to \mathbb{C}$ with $A_0 = 0$ and $\alpha \in [0, 1)$,
$$\sum_{n=1}^{\infty} w_n(\alpha) |A_n|^2 \leq \sum_{n=1}^{\infty} |A_n - A_{n-1}|^2 n^\alpha.$$ -/
theorem improved_power_hardy_le {A : ℕ → ℂ} (hA : HasCompactSupport A) (hA0 : A 0 = 0)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    ∑' n : ℕ, powerHardyWeight α (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
      ∑' n : ℕ, ‖A (n + 1) - A n‖ ^ 2 * (n + 1 : ℝ) ^ α := by
  have h := copson_extended_hardy_le hA hA0 (q := fun _ : ℕ ↦ (1 : ℝ))
    (fun _ _ ↦ zero_lt_one) hα.2
  have hlhs :
      (fun n : ℕ ↦ powerHardyWeight α (n + 1) * ‖A (n + 1)‖ ^ 2) =
        fun n : ℕ ↦ copsonWeight (fun _ : ℕ ↦ (1 : ℝ)) α (n + 1) * ‖A (n + 1)‖ ^ 2 := by
    ext n
    rw [powerHardyWeight_eq_copsonWeight hα.2 (by omega)]
  have hrhs :
      (fun n : ℕ ↦
          copsonPartialSum (fun _ : ℕ ↦ (1 : ℝ)) (n + 1) ^ α * ‖A (n + 1) - A n‖ ^ 2 / 1) =
        fun n : ℕ ↦ ‖A (n + 1) - A n‖ ^ 2 * (n + 1 : ℝ) ^ α := by
    ext n
    rw [copsonPartialSum_const_one]
    push_cast
    ring
  rw [hlhs, ← hrhs]
  exact h

/-- Theorem 2.2: for every nontrivial finitely supported sequence
$A : \mathbb{N} \to \mathbb{C}$ with $A_0 = 0$ and every $\alpha \in [0, 1)$,
$$\frac{(\alpha - 1)^2}{4} \sum_{n=1}^{\infty} \frac{|A_n|^2}{n^2} n^\alpha <
  \sum_{n=1}^{\infty} w_n(\alpha) |A_n|^2 \leq
  \sum_{n=1}^{\infty} |A_n - A_{n-1}|^2 n^\alpha.$$ -/
theorem improved_power_hardy {A : ℕ → ℂ} (hA : HasCompactSupport A) (hA0 : A 0 = 0)
    (hAne : A ≠ 0) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    ((α - 1) ^ 2 / 4) *
        ∑' n : ℕ, ‖A (n + 1)‖ ^ 2 / ((n + 1 : ℝ) ^ 2) * (n + 1 : ℝ) ^ α <
      ∑' n : ℕ, powerHardyWeight α (n + 1) * ‖A (n + 1)‖ ^ 2 ∧
    ∑' n : ℕ, powerHardyWeight α (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
      ∑' n : ℕ, ‖A (n + 1) - A n‖ ^ 2 * (n + 1 : ℝ) ^ α := by
  refine ⟨?_, improved_power_hardy_le hA hA0 hα⟩
  have hlt := tsum_weight_lt_of_forall_lt hA hA0 hAne
    (c := fun n : ℕ ↦ ((α - 1) ^ 2 / 4) * ((n : ℝ) ^ (α - 2)))
    (w := powerHardyWeight α)
    (fun n hn ↦ powerHardyWeight_gt hα hn)
  have hrew :
      (fun n : ℕ ↦ (((α - 1) ^ 2 / 4) * ((n + 1 : ℕ) : ℝ) ^ (α - 2)) * ‖A (n + 1)‖ ^ 2) =
        fun n : ℕ ↦
          ((α - 1) ^ 2 / 4) * (‖A (n + 1)‖ ^ 2 / ((n + 1 : ℝ) ^ 2) * (n + 1 : ℝ) ^ α) := by
    ext n
    have hm_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    push_cast
    have hsub : α - 2 = α + (-2 : ℝ) := by ring
    rw [hsub, Real.rpow_add hm_pos, Real.rpow_neg hm_pos.le]
    norm_num [Real.rpow_natCast]
    ring
  rw [hrew, tsum_mul_left] at hlt
  exact hlt

/-- Non-vacuity check for `improved_power_hardy` on the single-site sequence
$A_n = \mathbf{1}_{n=1}$ at $\alpha = 1/2$. -/
theorem improved_power_hardy_nonvacuous :
    (((1 / 2 : ℝ) - 1) ^ 2 / 4) *
        ∑' n : ℕ, ‖(if n + 1 = 1 then (1 : ℂ) else 0)‖ ^ 2 / ((n + 1 : ℝ) ^ 2) *
          (n + 1 : ℝ) ^ (1 / 2 : ℝ) <
      ∑' n : ℕ, powerHardyWeight (1 / 2 : ℝ) (n + 1) *
        ‖(if n + 1 = 1 then (1 : ℂ) else 0)‖ ^ 2 ∧
    ∑' n : ℕ, powerHardyWeight (1 / 2 : ℝ) (n + 1) *
        ‖(if n + 1 = 1 then (1 : ℂ) else 0)‖ ^ 2 ≤
      ∑' n : ℕ,
        ‖(if n + 1 = 1 then (1 : ℂ) else 0) - (if n = 1 then (1 : ℂ) else 0)‖ ^ 2 *
          (n + 1 : ℝ) ^ (1 / 2 : ℝ) := by
  let A : ℕ → ℂ := fun n ↦ if n = 1 then (1 : ℂ) else 0
  have hA : HasCompactSupport A := by
    refine HasCompactSupport.of_support_subset_isCompact
      (K := ({1} : Set ℕ)) (Set.finite_singleton 1).isCompact ?_
    intro n hn
    simp only [Function.mem_support, A, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      Decidable.not_not] at hn
    exact hn
  have hA0 : A 0 = 0 := by simp [A]
  have hAne : A ≠ 0 := fun h ↦ by simpa [A] using congr_fun h 1
  have hα : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact improved_power_hardy hA hA0 hAne hα

end Papers.arxiv_2508_00388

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
public import PaperLib.NumberTheory.MultipleZeta.MultipleHarmonic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2510_09052.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.NumberTheory.MultipleZeta.Basic
import PaperLib.NumberTheory.MultipleZeta.EulerSum
import PaperLib.NumberTheory.MultipleZeta.EvenTwoProduct
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Papers.arxiv_2510_09052.DigammaEvaluations
import Papers.arxiv_2510_09052.HypergeometricReduction
import Papers.arxiv_2510_09052.ParametricPolylog

/-!
# Parametric Multiple Apéry-Like Series (Equation `(4.6)`)

This module formalizes Equation `(4.6)` (`eq_hypergenfunction0_main_result3`) from Section 4 of
Ce Xu, *"On the Proof of the Genčev-Rucki Conjecture for Multiple Apéry-Like Series"*
(`arXiv:2510.09052v1`), together with the uniform partial-sum and asymptotic Pochhammer bounds used
for $k$-fold parametric differentiation in `ParametricAperyDifferentiation.lean`, proved under
standard Lean axioms:

* **Equation `(4.6)`** (`eq_hypergenfunction0_main_result3`): for $r \in \mathbb{N}$ and
  $a < 1$ with $a \notin \mathbb{Z}$,
  $$\sum_{n=1}^\infty \frac{(a)_n}{n!\,n}\,\zeta_n^\star(\{2\}_r) =
    2 \sum_{n=1}^\infty (-1)^{n-1} \frac{(a)_n}{(1 - a)_n} \frac{1}{n^{2r + 1}}.$$

## Main declarations

* `Papers.arxiv_2510_09052.exists_abs_ascPochhammer_div_factorial_le`
* `Papers.arxiv_2510_09052.exists_log_pow_le_rpow`
* `Papers.arxiv_2510_09052.tendstoUniformlyOn_theorem42_partialSums`
* `Papers.arxiv_2510_09052.eq_hypergenfunction0_main_result3`

## Source correspondence

Corresponds to `ConjectureGPAperySeries20251010.tex`
(`arXiv:2510.09052v1`), Section 4:
* Eq. `\eqref{Hypergenfunvtion0-main-resut3}`: `eq_hypergenfunction0_main_result3`
-/

@[expose] public section

namespace Papers.arxiv_2510_09052

open Complex Filter Finset Polynomial Set
open scoped BigOperators Nat Topology

/-! ### 1. Asymptotic Bounds and Uniform Partial-Sum Convergence -/

section ParametricBounds

/-- Asymptotic upper bound $|(a)_n| / n! \le C (n + 1)^{a - 1}$ for real $a < 1$. -/
lemma exists_abs_ascPochhammer_div_factorial_le {a : ℝ} (ha1 : a < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |(ascPochhammer ℝ n).eval a| / (n ! : ℝ) ≤ C * ((n : ℝ) + 1) ^ (a - 1) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (|1 - a| + 1)
  have hstep : ∀ m : ℕ, M ≤ m →
      |(ascPochhammer ℝ (m + 1)).eval a| / ((m + 1)! : ℝ) ≤
        |(ascPochhammer ℝ m).eval a| / (m ! : ℝ) *
          ((((m + 1 : ℕ) : ℝ) + 1) / ((m : ℝ) + 1)) ^ (a - 1) := by
    intro m hm
    have hmM : |1 - a| + 1 < (m : ℝ) := hM.trans_le (by exact_mod_cast hm)
    have h1a_le : 1 - a ≤ |1 - a| := le_abs_self _
    have ham_pos : 0 < a + (m : ℝ) := by linarith
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hlog1 : Real.log ((a + (m : ℝ)) / ((m : ℝ) + 1)) ≤ (a - 1) / ((m : ℝ) + 1) := by
      have hle := Real.log_le_sub_one_of_pos (div_pos ham_pos hm1_pos)
      rwa [show (a + (m : ℝ)) / ((m : ℝ) + 1) - 1 = (a - 1) / ((m : ℝ) + 1) by
        field_simp [hm1_pos.ne']; ring] at hle
    have hlog2 : Real.log ((((m + 1 : ℕ) : ℝ) + 1) / ((m : ℝ) + 1)) ≤ 1 / ((m : ℝ) + 1) := by
      have hle := Real.log_le_sub_one_of_pos
        (by positivity : (0 : ℝ) < (((m + 1 : ℕ) : ℝ) + 1) / ((m : ℝ) + 1))
      rwa [show (((m + 1 : ℕ) : ℝ) + 1) / ((m : ℝ) + 1) - 1 = 1 / ((m : ℝ) + 1) by
        push_cast; field_simp [hm1_pos.ne']; ring] at hle
    have hlog_cmp : Real.log ((a + (m : ℝ)) / ((m : ℝ) + 1)) ≤
        Real.log (((((m + 1 : ℕ) : ℝ) + 1) / ((m : ℝ) + 1)) ^ (a - 1)) := by
      rw [Real.log_rpow (by positivity)]
      have hmul : (a - 1) / ((m : ℝ) + 1) ≤
          (a - 1) * Real.log ((((m + 1 : ℕ) : ℝ) + 1) / ((m : ℝ) + 1)) := by
        rw [div_eq_mul_inv, ← one_div]; exact mul_le_mul_of_nonpos_left hlog2 (by linarith)
      linarith
    have hratio : (a + (m : ℝ)) / ((m : ℝ) + 1) ≤
        ((((m + 1 : ℕ) : ℝ) + 1) / ((m : ℝ) + 1)) ^ (a - 1) := by
      rwa [← Real.exp_le_exp, Real.exp_log (div_pos ham_pos hm1_pos),
        Real.exp_log (Real.rpow_pos_of_pos (by positivity) _)] at hlog_cmp
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, abs_mul, abs_of_pos ham_pos]
    push_cast at hratio ⊢
    have hmf_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    calc
      |(ascPochhammer ℝ m).eval a| * (a + (m : ℝ)) / (((m : ℝ) + 1) * (m ! : ℝ))
        = (|(ascPochhammer ℝ m).eval a| / (m ! : ℝ)) * ((a + (m : ℝ)) / ((m : ℝ) + 1)) := by
          field_simp [hmf_ne, hm1_pos.ne']
      _ ≤ (|(ascPochhammer ℝ m).eval a| / (m ! : ℝ)) *
            (((m : ℝ) + 1 + 1) / ((m : ℝ) + 1)) ^ (a - 1) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
  let C_tail : ℝ := (|(ascPochhammer ℝ M).eval a| / (M ! : ℝ)) / ((M : ℝ) + 1) ^ (a - 1)
  have htail : ∀ d : ℕ, |(ascPochhammer ℝ (M + d)).eval a| / ((M + d)! : ℝ) ≤
      C_tail * (((M + d : ℕ) : ℝ) + 1) ^ (a - 1) := by
    intro d; induction d with
    | zero =>
      dsimp only [C_tail, Nat.add_zero]
      rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by positivity) _).ne']
    | succ d ih =>
      rw [← Nat.add_assoc]
      refine (hstep (M + d) (Nat.le_add_right M d)).trans ?_
      have hpos1 : (0 : ℝ) < ((M + d : ℕ) : ℝ) + 1 := by positivity
      have hpos2 : (0 : ℝ) < ((M + d + 1 : ℕ) : ℝ) + 1 := by positivity
      calc
        |(ascPochhammer ℝ (M + d)).eval a| / ((M + d)! : ℝ) *
            ((((M + d + 1 : ℕ) : ℝ) + 1) / (((M + d : ℕ) : ℝ) + 1)) ^ (a - 1)
          ≤ (C_tail * (((M + d : ℕ) : ℝ) + 1) ^ (a - 1)) *
              ((((M + d + 1 : ℕ) : ℝ) + 1) / (((M + d : ℕ) : ℝ) + 1)) ^ (a - 1) :=
            mul_le_mul_of_nonneg_right ih (Real.rpow_nonneg (by positivity) _)
        _ = C_tail * (((M + d + 1 : ℕ) : ℝ) + 1) ^ (a - 1) := by
            rw [Real.div_rpow hpos2.le hpos1.le, mul_assoc,
              mul_div_cancel₀ _ (Real.rpow_pos_of_pos hpos1 _).ne']
  let C_init : ℝ := Finset.sup' (range (M + 1)) nonempty_range_add_one
    fun n ↦ (|(ascPochhammer ℝ n).eval a| / (n ! : ℝ)) / ((n : ℝ) + 1) ^ (a - 1)
  refine ⟨max C_tail C_init, le_trans (by dsimp only [C_tail]; positivity) (le_max_left _ _),
    fun n ↦ ?_⟩
  rcases le_or_gt n M with hn | hn
  · have hle : (|(ascPochhammer ℝ n).eval a| / (n ! : ℝ)) / ((n : ℝ) + 1) ^ (a - 1) ≤
        max C_tail C_init :=
      (Finset.le_sup' (fun m ↦ (|(ascPochhammer ℝ m).eval a| / (m ! : ℝ)) /
        ((m : ℝ) + 1) ^ (a - 1)) (mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_right _ _)
    rwa [div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)] at hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn.le
    exact (htail d).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (by positivity) _))

private lemma exists_abs_ascPochhammer_div_one_sub_le_on_Icc {u v : ℝ} (hv1 : v < 1)
    (hIcc : ∀ x ∈ Set.Icc u v, ∀ m : ℤ, x ≠ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Set.Icc u v, ∀ n : ℕ, 1 ≤ n →
      |(ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (1 - a)| ≤
        C * (n : ℝ) ^ (2 * v - 1) := by
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (max |u| |v| + 2)
  let M : ℕ := max K₀ 2
  have hM2 : 2 ≤ M := le_max_right _ _
  have hM_bound : max |u| |v| + 2 < (M : ℝ) := hK₀.trans_le (by exact_mod_cast le_max_left K₀ 2)
  obtain ⟨K, hK⟩ := exists_nat_gt (|u| + 2)
  have hK1 : 1 ≤ K := by exact_mod_cast (by linarith [abs_nonneg u] : (1 : ℝ) ≤ (K : ℝ))
  have hstep_pos : ∀ m : ℕ, M ≤ m → ∀ a ∈ Set.Icc u v,
      |(ascPochhammer ℝ (m + 1)).eval a / (ascPochhammer ℝ (m + 1)).eval (1 - a)| ≤
        |(ascPochhammer ℝ m).eval a / (ascPochhammer ℝ m).eval (1 - a)| *
          if 0 ≤ 2 * v - 1 then ((m : ℝ) / ((m : ℝ) - 1)) ^ (2 * v - 1)
          else (((m + K + 1 : ℕ) : ℝ) / ((m + K : ℕ) : ℝ)) ^ (2 * v - 1) := by
    intro m hm a ha
    have hm_gt : max |u| |v| + 2 < (m : ℝ) := hM_bound.trans_le (by exact_mod_cast hm)
    have hu_le : -|u| ≤ u := neg_abs_le u
    have hv_le : v ≤ |v| := le_abs_self v
    have ham_pos : 0 < a + (m : ℝ) := by linarith [ha.1, le_max_left |u| |v|]
    have h1am_pos : 0 < 1 - a + (m : ℝ) := by linarith [ha.2, le_max_right |u| |v|]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith [abs_nonneg u, le_max_left |u| |v|]
    have hm_sub1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans hM2 hm
      linarith
    have hlog_lhs : Real.log ((a + (m : ℝ)) / (1 - a + (m : ℝ))) ≤
        (2 * a - 1) / (1 - a + (m : ℝ)) := by
      have hle := Real.log_le_sub_one_of_pos (div_pos ham_pos h1am_pos)
      rwa [show (a + (m : ℝ)) / (1 - a + (m : ℝ)) - 1 = (2 * a - 1) / (1 - a + (m : ℝ)) by
        field_simp [h1am_pos.ne']; ring] at hle
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ← div_mul_div_comm, mul_comm, abs_mul,
      abs_div, abs_of_pos ham_pos, abs_of_pos h1am_pos]
    refine (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    split_ifs with hv_half
    · have hdiv1 : (2 * a - 1) / (1 - a + (m : ℝ)) ≤ (2 * v - 1) / (m : ℝ) :=
        (div_le_div_of_nonneg_right (by linarith [ha.2]) h1am_pos.le).trans
          (div_le_div_of_nonneg_left hv_half hm_pos (by linarith [ha.2]))
      have hlog_rhs : 1 / (m : ℝ) ≤ Real.log ((m : ℝ) / ((m : ℝ) - 1)) := by
        have hle := Real.log_le_sub_one_of_pos (div_pos hm_sub1_pos hm_pos)
        rw [show ((m : ℝ) - 1) / (m : ℝ) - 1 = -(1 / (m : ℝ)) by field_simp [hm_pos.ne']; ring,
          Real.log_div hm_sub1_pos.ne' hm_pos.ne'] at hle
        rw [Real.log_div hm_pos.ne' hm_sub1_pos.ne']; linarith
      have hlog_cmp : Real.log ((a + (m : ℝ)) / (1 - a + (m : ℝ))) ≤
          Real.log (((m : ℝ) / ((m : ℝ) - 1)) ^ (2 * v - 1)) := by
        rw [Real.log_rpow (div_pos hm_pos hm_sub1_pos)]
        have hmul : (2 * v - 1) / (m : ℝ) ≤ (2 * v - 1) * Real.log ((m : ℝ) / ((m : ℝ) - 1)) := by
          rw [div_eq_mul_inv, ← one_div]; exact mul_le_mul_of_nonneg_left hlog_rhs hv_half
        linarith
      rwa [← Real.exp_le_exp, Real.exp_log (div_pos ham_pos h1am_pos),
        Real.exp_log (Real.rpow_pos_of_pos (div_pos hm_pos hm_sub1_pos) _)] at hlog_cmp
    · push Not at hv_half
      have hden_le : 1 - a + (m : ℝ) ≤ ((m + K : ℕ) : ℝ) := by push_cast; linarith [ha.1]
      have hdiv1 : (2 * a - 1) / (1 - a + (m : ℝ)) ≤ (2 * v - 1) / ((m + K : ℕ) : ℝ) := by
        calc
          (2 * a - 1) / (1 - a + (m : ℝ))
            ≤ (2 * v - 1) / (1 - a + (m : ℝ)) :=
              div_le_div_of_nonneg_right (by linarith [ha.2]) h1am_pos.le
          _ ≤ (2 * v - 1) / ((m + K : ℕ) : ℝ) := by
              rw [div_le_div_iff₀ h1am_pos (by positivity)]; nlinarith
      have hlog_rhs : Real.log ((((m + K + 1 : ℕ) : ℝ) / ((m + K : ℕ) : ℝ))) ≤
          1 / ((m + K : ℕ) : ℝ) := by
        have hle := Real.log_le_sub_one_of_pos
          (by positivity : (0 : ℝ) < ((m + K + 1 : ℕ) : ℝ) / ((m + K : ℕ) : ℝ))
        rwa [show ((m + K + 1 : ℕ) : ℝ) / ((m + K : ℕ) : ℝ) - 1 = 1 / ((m + K : ℕ) : ℝ) by
          push_cast; field_simp [(by positivity : ((m : ℝ) + (K : ℝ)) ≠ 0)]; ring] at hle
      have hlog_cmp : Real.log ((a + (m : ℝ)) / (1 - a + (m : ℝ))) ≤
          Real.log (((((m + K + 1 : ℕ) : ℝ) / ((m + K : ℕ) : ℝ))) ^ (2 * v - 1)) := by
        rw [Real.log_rpow (by positivity)]
        have hmul : (2 * v - 1) / ((m + K : ℕ) : ℝ) ≤
            (2 * v - 1) * Real.log (((m + K + 1 : ℕ) : ℝ) / ((m + K : ℕ) : ℝ)) := by
          rw [div_eq_mul_inv, ← one_div]
          exact mul_le_mul_of_nonpos_left hlog_rhs hv_half.le
        linarith
      rwa [← Real.exp_le_exp, Real.exp_log (div_pos ham_pos h1am_pos),
        Real.exp_log (Real.rpow_pos_of_pos (by positivity) _)] at hlog_cmp
  have hcont : ∀ n : ℕ, ContinuousOn
      (fun a : ℝ ↦ |(ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (1 - a)|)
      (Set.Icc u v) := fun n ↦
    ContinuousOn.abs (ContinuousOn.div
      (ascPochhammer ℝ n).continuous.continuousOn
      ((ascPochhammer ℝ n).continuous.comp_continuousOn
        (continuous_const.sub continuous_id).continuousOn)
      fun a ha h0 ↦ by
        rw [ascPochhammer_eval_eq_zero_iff] at h0
        rcases h0 with ⟨j, _, hj⟩
        exact hIcc a ha ((j : ℤ) + 1) (by push_cast; linarith))
  have hex_B : ∀ n : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ a ∈ Set.Icc u v,
      |(ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (1 - a)| ≤ B := fun n ↦ by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont n)
    refine ⟨max B 0, le_max_right _ _, fun a ha ↦ ?_⟩
    have h1 := hB a ha; rw [Real.norm_eq_abs, abs_abs] at h1; exact h1.trans (le_max_left _ _)
  let BM : ℝ := Classical.choose (hex_B M)
  have hBM := Classical.choose_spec (hex_B M)
  let B_init : ℝ := Finset.sup' (range (M + 1)) nonempty_range_add_one
    fun n ↦ (Classical.choose (hex_B n)) / (max (n : ℝ) 1) ^ (2 * v - 1)
  let C_tail : ℝ := if 0 ≤ 2 * v - 1
    then BM / (((M - 1 : ℕ) : ℝ)) ^ (2 * v - 1)
    else BM / (((M + K : ℕ) : ℝ)) ^ (2 * v - 1)
  have hC_tail_nn : 0 ≤ C_tail := by
    dsimp only [C_tail]; split_ifs <;> exact div_nonneg hBM.1 (Real.rpow_nonneg (by positivity) _)
  refine ⟨max C_tail B_init, le_trans hC_tail_nn (le_max_left _ _), fun a ha n hn1 ↦ ?_⟩
  rcases le_or_gt n M with hn | hn
  · have hle : (Classical.choose (hex_B n)) / (max (n : ℝ) 1) ^ (2 * v - 1) ≤
        max C_tail B_init :=
      (Finset.le_sup' (fun m ↦ (Classical.choose (hex_B m)) /
        (max (m : ℝ) 1) ^ (2 * v - 1)) (mem_range.mpr (Nat.lt_succ_of_le hn))).trans
        (le_max_right _ _)
    rw [max_eq_left (by exact_mod_cast hn1),
      div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _)] at hle
    exact ((Classical.choose_spec (hex_B n)).2 a ha).trans hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn.le
    have htail : |(ascPochhammer ℝ (M + d)).eval a / (ascPochhammer ℝ (M + d)).eval (1 - a)| ≤
        C_tail * ((M + d : ℕ) : ℝ) ^ (2 * v - 1) := by
      by_cases hv_half : 0 ≤ 2 * v - 1
      · have htail_pos : ∀ d : ℕ,
            |(ascPochhammer ℝ (M + d)).eval a / (ascPochhammer ℝ (M + d)).eval (1 - a)| ≤
              C_tail * ((M + d - 1 : ℕ) : ℝ) ^ (2 * v - 1) := by
          intro d; induction d with
          | zero =>
            simp only [Nat.add_zero, C_tail, hv_half, ↓reduceIte]
            have hsub1 : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - 1)
            calc
              |(ascPochhammer ℝ M).eval a / (ascPochhammer ℝ M).eval (1 - a)| ≤ BM := hBM.2 a ha
              _ = (BM / ((M - 1 : ℕ) : ℝ) ^ (2 * v - 1)) * ((M - 1 : ℕ) : ℝ) ^ (2 * v - 1) :=
                  (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hsub1 _).ne').symm
          | succ d ih =>
            rw [← Nat.add_assoc]
            refine (hstep_pos (M + d) (Nat.le_add_right M d) a ha).trans ?_
            simp only [hv_half, ↓reduceIte]
            have hsub_eq : (((M + d : ℕ) : ℝ) - 1) = ((M + d - 1 : ℕ) : ℝ) := by
              rw [Nat.cast_sub (by omega : 1 ≤ M + d)]; simp
            have hpos1 : (0 : ℝ) < ((M + d - 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 0 < M + d - 1)
            have hpos2 : (0 : ℝ) < ((M + d : ℕ) : ℝ) := by positivity
            rw [hsub_eq, Real.div_rpow hpos2.le hpos1.le]
            calc
              |(ascPochhammer ℝ (M + d)).eval a / (ascPochhammer ℝ (M + d)).eval (1 - a)| *
                  (((M + d : ℕ) : ℝ) ^ (2 * v - 1) / ((M + d - 1 : ℕ) : ℝ) ^ (2 * v - 1))
                ≤ (C_tail * ((M + d - 1 : ℕ) : ℝ) ^ (2 * v - 1)) *
                    (((M + d : ℕ) : ℝ) ^ (2 * v - 1) / ((M + d - 1 : ℕ) : ℝ) ^ (2 * v - 1)) :=
                  mul_le_mul_of_nonneg_right ih (by positivity)
              _ = C_tail * ((M + d + 1 - 1 : ℕ) : ℝ) ^ (2 * v - 1) := by
                  rw [Nat.add_sub_cancel, mul_assoc,
                    mul_div_cancel₀ _ (Real.rpow_pos_of_pos hpos1 _).ne']
        have hsub_le : ((M + d - 1 : ℕ) : ℝ) ^ (2 * v - 1) ≤ ((M + d : ℕ) : ℝ) ^ (2 * v - 1) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.sub_le (M + d) 1) hv_half
        exact (htail_pos d).trans (mul_le_mul_of_nonneg_left hsub_le hC_tail_nn)
      · push Not at hv_half
        have htail_K : ∀ d : ℕ,
            |(ascPochhammer ℝ (M + d)).eval a / (ascPochhammer ℝ (M + d)).eval (1 - a)| ≤
              C_tail * ((M + d + K : ℕ) : ℝ) ^ (2 * v - 1) := by
          intro d
          induction d with
          | zero =>
            simp only [Nat.add_zero, C_tail, not_le.mpr hv_half, ↓reduceIte]
            have hposMK : (0 : ℝ) < ((M + K : ℕ) : ℝ) := by positivity
            exact (hBM.2 a ha).trans_eq
              (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hposMK _).ne').symm
          | succ d ih =>
            rw [← Nat.add_assoc]
            refine (hstep_pos (M + d) (Nat.le_add_right M d) a ha).trans ?_
            simp only [not_le.mpr hv_half, ↓reduceIte]
            have hposMK1 : (0 : ℝ) < ((M + d + K : ℕ) : ℝ) := by positivity
            rw [show M + d + K + 1 = M + d + 1 + K by omega,
              Real.div_rpow (by positivity) hposMK1.le]
            calc
              |(ascPochhammer ℝ (M + d)).eval a / (ascPochhammer ℝ (M + d)).eval (1 - a)| *
                  (((M + d + 1 + K : ℕ) : ℝ) ^ (2 * v - 1) / ((M + d + K : ℕ) : ℝ) ^ (2 * v - 1))
                ≤ (C_tail * ((M + d + K : ℕ) : ℝ) ^ (2 * v - 1)) *
                    (((M + d + 1 + K : ℕ) : ℝ) ^ (2 * v - 1) /
                      ((M + d + K : ℕ) : ℝ) ^ (2 * v - 1)) :=
                  mul_le_mul_of_nonneg_right ih (by positivity)
              _ = C_tail * ((M + d + 1 + K : ℕ) : ℝ) ^ (2 * v - 1) := by
                  rw [mul_assoc, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hposMK1 _).ne']
        refine (htail_K d).trans (mul_le_mul_of_nonneg_left ?_ hC_tail_nn)
        exact Real.rpow_le_rpow_of_nonpos (by positivity)
          (by exact_mod_cast Nat.le_add_right (M + d) K) hv_half.le
    exact htail.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (by positivity) _))

/-- Polynomial-versus-logarithmic growth bound $(\log x)^k \le C x^\varepsilon$ on $[1, \infty)$. -/
lemma exists_log_pow_le_rpow (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → (Real.log x) ^ k ≤ C * x ^ ε := by
  cases k with
  | zero =>
    refine ⟨1, zero_le_one, fun x hx ↦ ?_⟩
    simp only [pow_zero, one_mul]; exact Real.one_le_rpow hx hε.le
  | succ m =>
    let δ : ℝ := ε / ((m + 1 : ℕ) : ℝ)
    have hδ : 0 < δ := div_pos hε (by positivity)
    refine ⟨δ⁻¹ ^ (m + 1), by positivity, fun x hx ↦ ?_⟩
    have hx_pos : 0 < x := by linarith
    have hlog_le : Real.log x ≤ δ⁻¹ * x ^ δ := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos δ)
      rw [Real.log_rpow hx_pos] at h1
      rw [← div_eq_inv_mul, le_div_iff₀ hδ, mul_comm]; linarith
    calc
      (Real.log x) ^ (m + 1) ≤ (δ⁻¹ * x ^ δ) ^ (m + 1) :=
        pow_le_pow_left₀ (Real.log_nonneg hx) hlog_le (m + 1)
      _ = δ⁻¹ ^ (m + 1) * x ^ ε := by
          rw [mul_pow, ← Real.rpow_mul_natCast hx_pos.le]; congr 2; dsimp only [δ]
          field_simp [(by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0)]

private lemma inv_rpow_sub_inv_rpow_le (p : ℕ) (n : ℕ) (hn : 1 ≤ n) :
    1 / (n : ℝ) ^ (2 * p + 1) - 1 / ((n + 1 : ℕ) : ℝ) ^ (2 * p + 1) ≤
      ((2 * p + 1 : ℕ) : ℝ) / (n : ℝ) ^ (2 * p + 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  let a : ℝ := (n : ℝ)⁻¹
  let b : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
  have hab : b ≤ a := inv_anti₀ hn_pos (by exact_mod_cast Nat.le_succ n)
  have htele : ∀ k : ℕ, a ^ k - b ^ k =
      (a - b) * ∑ j ∈ range k, a ^ j * b ^ (k - 1 - j) := by
    intro k; induction k with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, mul_add]
      have hsub : ∀ j ∈ range m, a ^ j * b ^ (m + 1 - 1 - j) = b * (a ^ j * b ^ (m - 1 - j)) := by
        intro j hj; have hjm : j < m := mem_range.mp hj
        rw [show m + 1 - 1 - j = (m - 1 - j) + 1 by omega, pow_succ]; ring
      rw [Finset.sum_congr rfl hsub, ← Finset.mul_sum, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
        mul_one]
      calc
        a ^ (m + 1) - b ^ (m + 1) = b * (a ^ m - b ^ m) + (a - b) * a ^ m := by ring
        _ = b * ((a - b) * ∑ j ∈ range m, a ^ j * b ^ (m - 1 - j)) + (a - b) * a ^ m := by rw [ih]
        _ = (a - b) * (b * ∑ j ∈ range m, a ^ j * b ^ (m - 1 - j)) + (a - b) * a ^ m := by ring
  have hsum_le : (∑ j ∈ range (2 * p + 1), a ^ j * b ^ (2 * p + 1 - 1 - j)) ≤
      ((2 * p + 1 : ℕ) : ℝ) * a ^ (2 * p) := by
    calc
      (∑ j ∈ range (2 * p + 1), a ^ j * b ^ (2 * p + 1 - 1 - j))
        ≤ ∑ j ∈ range (2 * p + 1), a ^ j * a ^ (2 * p + 1 - 1 - j) := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hab _) (by positivity)
      _ = ∑ j ∈ range (2 * p + 1), a ^ (2 * p) := Finset.sum_congr rfl fun j hj ↦ by
          rw [← pow_add, show j + (2 * p + 1 - 1 - j) = 2 * p by
            have := mem_range.mp hj; omega]
      _ = ((2 * p + 1 : ℕ) : ℝ) * a ^ (2 * p) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hab_le : a - b ≤ a ^ 2 := by
    dsimp only [a, b]
    rw [show (n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ = 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) by
      push_cast; field_simp [hn_pos.ne']; ring, inv_pow, one_div]
    exact inv_anti₀ (sq_pos_of_pos hn_pos) (by push_cast; nlinarith)
  rw [one_div, one_div, ← inv_pow, ← inv_pow]
  change a ^ (2 * p + 1) - b ^ (2 * p + 1) ≤ ((2 * p + 1 : ℕ) : ℝ) / (n : ℝ) ^ (2 * p + 2)
  rw [htele (2 * p + 1)]
  calc
    (a - b) * ∑ j ∈ range (2 * p + 1), a ^ j * b ^ (2 * p + 1 - 1 - j)
      ≤ a ^ 2 * (((2 * p + 1 : ℕ) : ℝ) * a ^ (2 * p)) :=
        mul_le_mul hab_le hsum_le (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    _ = ((2 * p + 1 : ℕ) : ℝ) / (n : ℝ) ^ (2 * p + 2) := by
        rw [show 2 * p + 2 = 2 + 2 * p by omega, pow_add]; dsimp only [a]
        rw [inv_pow, div_eq_mul_inv]; ring

/-- Uniform convergence on compact non-integer subintervals $[u, v] \subset (-\infty, 1)$ of
the alternating partial sums appearing in the $k$-fold differentiated parametric Apéry series. -/
lemma tendstoUniformlyOn_theorem42_partialSums {u v : ℝ} (huv : u ≤ v) (hv1 : v < 1)
    (hIcc : ∀ x ∈ Set.Icc u v, ∀ m : ℤ, x ≠ m) (r i j : ℕ) :
    ∃ L : ℝ → ℝ, TendstoUniformlyOn
      (fun N a ↦ ∑ n ∈ Finset.Icc (1 : ℕ) N,
        (-1 : ℝ) ^ (n - 1) / (n : ℝ) ^ (2 * r + 1) *
          ((ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (1 - a)) *
          hurwitzHarmonic n (List.replicate i 1) a *
          hurwitzHarmonicStar n (List.replicate j 1) (1 - a))
      L Filter.atTop (Set.Icc u v) := by
  let c : ℕ → ℝ → ℝ := fun n a ↦
    if n = 0 then 0
    else (1 / (n : ℝ) ^ (2 * r + 1)) *
      ((ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (1 - a)) *
      hurwitzHarmonic n (List.replicate i 1) a *
      hurwitzHarmonicStar n (List.replicate j 1) (1 - a)
  obtain ⟨Cp, hCp, hP_le⟩ := exists_abs_ascPochhammer_div_one_sub_le_on_Icc hv1 hIcc
  obtain ⟨Ch, hCh, hH_le⟩ := exists_abs_hurwitzHarmonic_replicate_one_le u v huv hIcc i
  have hIcc_1m : ∀ x ∈ Set.Icc (1 - v) (1 - u), ∀ m : ℤ, x ≠ m := fun x hx m h ↦
    hIcc (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (1 - m) (by push_cast; linarith)
  obtain ⟨Cs, hCs, hS_le⟩ := exists_abs_hurwitzHarmonicStar_replicate_one_le (1 - v) (1 - u)
    (by linarith) hIcc_1m j
  obtain ⟨Ch', hCh', hH'_le⟩ := exists_abs_hurwitzHarmonic_replicate_one_le u v huv hIcc (i - 1)
  obtain ⟨Cs', hCs', hS'_le⟩ := exists_abs_hurwitzHarmonicStar_replicate_one_le (1 - v) (1 - u)
    (by linarith) hIcc_1m (j - 1)
  have hε : 0 < 1 - v := by linarith
  obtain ⟨Clog, hClog, hlog_le⟩ := exists_log_pow_le_rpow (i + j) hε
  have hc_bound : ∀ n : ℕ, 1 ≤ n → ∀ a ∈ Set.Icc u v,
      |c n a| ≤ (Cp * Ch * Cs * Clog * (3 : ℝ) ^ (1 - v)) * (n : ℝ) ^ (v - 1) := by
    intro n hn a ha
    have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1a_mem : 1 - a ∈ Set.Icc (1 - v) (1 - u) := ⟨by linarith [ha.2], by linarith [ha.1]⟩
    have hinv_le : 1 / (n : ℝ) ^ (2 * r + 1) ≤ (n : ℝ)⁻¹ := by
      rw [one_div]; exact inv_anti₀ hn_pos
        (by simpa using pow_le_pow_right₀ hn_ge1 (by omega : 1 ≤ 2 * r + 1))
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
    have hlog_n : (Real.log ((n : ℝ) + 2)) ^ (i + j) ≤ Clog * (3 * (n : ℝ)) ^ (1 - v) :=
      (hlog_le ((n : ℝ) + 2) (by linarith)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith) hε.le) hClog)
    dsimp only [c]
    simp only [hn0, ↓reduceIte, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ) ^ (2 * r + 1))]
    calc
      (1 / (n : ℝ) ^ (2 * r + 1)) *
          |(ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (1 - a)| *
          |hurwitzHarmonic n (List.replicate i 1) a| *
          |hurwitzHarmonicStar n (List.replicate j 1) (1 - a)|
        ≤ (n : ℝ)⁻¹ * (Cp * (n : ℝ) ^ (2 * v - 1)) *
            (Ch * (Real.log ((n : ℝ) + 2)) ^ i) *
            (Cs * (Real.log ((n : ℝ) + 2)) ^ j) := by
          have h1 := hP_le a ha n hn; have h2 := hH_le a ha n; have h3 := hS_le (1 - a) h1a_mem n
          gcongr
      _ = Cp * Ch * Cs * ((n : ℝ)⁻¹ * (n : ℝ) ^ (2 * v - 1)) *
            (Real.log ((n : ℝ) + 2)) ^ (i + j) := by rw [pow_add]; ring
      _ ≤ Cp * Ch * Cs * ((n : ℝ)⁻¹ * (n : ℝ) ^ (2 * v - 1)) *
            (Clog * (3 * (n : ℝ)) ^ (1 - v)) := by gcongr
      _ = (Cp * Ch * Cs * Clog * (3 : ℝ) ^ (1 - v)) * (n : ℝ) ^ (v - 1) := by
          rw [Real.mul_rpow zero_le_three hn_pos.le]
          have hn_pow : (n : ℝ)⁻¹ * (n : ℝ) ^ (2 * v - 1) * (n : ℝ) ^ (1 - v) =
              (n : ℝ) ^ (v - 1) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
            congr 1; ring
          calc
            Cp * Ch * Cs * ((n : ℝ)⁻¹ * (n : ℝ) ^ (2 * v - 1)) *
                (Clog * ((3 : ℝ) ^ (1 - v) * (n : ℝ) ^ (1 - v)))
              = (Cp * Ch * Cs * Clog * (3 : ℝ) ^ (1 - v)) *
                  ((n : ℝ)⁻¹ * (n : ℝ) ^ (2 * v - 1) * (n : ℝ) ^ (1 - v)) := by ring
            _ = (Cp * Ch * Cs * Clog * (3 : ℝ) ^ (1 - v)) * (n : ℝ) ^ (v - 1) := by
                rw [hn_pow]
  have hc_unif : TendstoUniformlyOn c 0 Filter.atTop (Set.Icc u v) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε_pos
    let M₀ : ℝ := Cp * Ch * Cs * Clog * (3 : ℝ) ^ (1 - v) + 1
    have hM₀ : 0 < M₀ := by dsimp only [M₀]; positivity
    have htend0 : Tendsto (fun n : ℕ ↦ M₀ * (n : ℝ) ^ (v - 1)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - v)).comp
        tendsto_natCast_atTop_atTop |>.const_mul M₀
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htend0).2 ε hε_pos)
    refine Filter.eventually_atTop.mpr ⟨max N₁ 1, fun n hn a ha ↦ ?_⟩
    rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs]
    have h1 := hc_bound n (le_trans (le_max_right N₁ 1) hn) a ha
    have h2 : (Cp * Ch * Cs * Clog * (3 : ℝ) ^ (1 - v)) * (n : ℝ) ^ (v - 1) ≤
        M₀ * (n : ℝ) ^ (v - 1) :=
      mul_le_mul_of_nonneg_right (by dsimp only [M₀]; linarith) (Real.rpow_nonneg (by positivity) _)
    exact (h1.trans h2).trans_lt (hN₁ n (le_trans (le_max_left N₁ 1) hn))
  have hex_den : ∀ (w₁ w₂ : ℝ), w₁ ≤ w₂ → (∀ x ∈ Set.Icc w₁ w₂, ∀ m : ℤ, x ≠ m) →
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x ∈ Set.Icc w₁ w₂, ∀ n : ℕ, c₀ * ((n : ℝ) + 1) ≤ |x + (n : ℝ)| := by
    intro w₁ w₂ hw₁₂ hI
    set M : ℤ := ⌊w₁⌋
    have hMw₁ : (M : ℝ) < w₁ :=
      lt_of_le_of_ne (Int.floor_le w₁) (hI w₁ ⟨le_rfl, hw₁₂⟩ M).symm
    have hw₂M : w₂ < (M : ℝ) + 1 := by
      by_contra hle; push Not at hle
      exact hI ((M + 1 : ℤ) : ℝ) (by push_cast; exact ⟨(Int.lt_floor_add_one w₁).le, hle⟩)
        (M + 1) rfl
    set δ : ℝ := min (w₁ - (M : ℝ)) ((M : ℝ) + 1 - w₂)
    have hδ : 0 < δ := lt_min (sub_pos.mpr hMw₁) (sub_pos.mpr hw₂M)
    set N₀ : ℕ := M.natAbs + 1
    refine ⟨min (δ / ((N₀ : ℝ) + 1)) (1 / ((N₀ : ℝ) + 1)),
      lt_min (div_pos hδ (by positivity)) (div_pos zero_lt_one (by positivity)), fun x hx n ↦ ?_⟩
    rcases le_or_gt n N₀ with hn | hn
    · have hδ_le : δ ≤ |x + (n : ℝ)| := by
        rcases le_or_gt ((n : ℤ) + M) (-1) with hm | hm
        · have : (n : ℝ) + (M : ℝ) + 1 ≤ 0 := by exact_mod_cast (by omega : (n : ℤ) + M + 1 ≤ 0)
          have : δ ≤ (M : ℝ) + 1 - w₂ := min_le_right _ _
          exact (le_neg.mpr (by linarith [hx.2] : x + (n : ℝ) ≤ -δ)).trans (neg_le_abs _)
        · have : (0 : ℝ) ≤ (n : ℝ) + (M : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ (n : ℤ) + M)
          have : δ ≤ w₁ - (M : ℝ) := min_le_left _ _
          exact (by linarith [hx.1] : δ ≤ x + (n : ℝ)).trans (le_abs_self _)
      have hn1_le : (n : ℝ) + 1 ≤ (N₀ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
      calc
        min (δ / ((N₀ : ℝ) + 1)) (1 / ((N₀ : ℝ) + 1)) * ((n : ℝ) + 1)
          ≤ (δ / ((N₀ : ℝ) + 1)) * ((N₀ : ℝ) + 1) :=
            mul_le_mul (min_le_left _ _) hn1_le (by positivity) (by positivity)
        _ = δ := div_mul_cancel₀ _ (by positivity)
        _ ≤ |x + (n : ℝ)| := hδ_le
    · have hpos_int : (1 : ℤ) ≤ (M : ℤ) + (n : ℤ) := by simp only [N₀] at hn; omega
      have hpos_r : (1 : ℝ) ≤ x + (n : ℝ) := by
        have : (1 : ℝ) ≤ (M : ℝ) + (n : ℝ) := by exact_mod_cast hpos_int
        linarith [hx.1]
      have hn1_le : (n : ℝ) + 1 ≤ ((N₀ : ℝ) + 1) * (x + (n : ℝ)) := by
        have hM_le : -(M.natAbs : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : -(M.natAbs : ℤ) ≤ M)
        have hN₀_ge : (M.natAbs : ℝ) + 1 = (N₀ : ℝ) := by simp [N₀]
        nlinarith [hx.1]
      calc
        min (δ / ((N₀ : ℝ) + 1)) (1 / ((N₀ : ℝ) + 1)) * ((n : ℝ) + 1)
          ≤ (1 / ((N₀ : ℝ) + 1)) * (((N₀ : ℝ) + 1) * (x + (n : ℝ))) :=
            mul_le_mul (min_le_right _ _) hn1_le (by positivity) (by positivity)
        _ = x + (n : ℝ) := by field_simp [(by positivity : ((N₀ : ℝ) + 1) ≠ 0)]
        _ ≤ |x + (n : ℝ)| := le_abs_self _
  obtain ⟨c₁, hc₁, hden_a⟩ := hex_den u v huv hIcc
  obtain ⟨c₂, hc₂, hden_1a⟩ := hex_den (1 - v) (1 - u) (by linarith) hIcc_1m
  let c₀ : ℝ := min c₁ c₂
  have hc₀ : 0 < c₀ := lt_min hc₁ hc₂
  have hdiff_bound : ∃ C_d : ℝ, 0 ≤ C_d ∧ ∀ m : ℕ, ∀ a ∈ Set.Icc u v,
      |c (m + 1) a - c (m + 2) a| ≤ C_d * ((m + 1 : ℕ) : ℝ) ^ (v - 2) := by
    let C₁ : ℝ := (2 * max |u| |v| + 2) * c₀⁻¹
    let C₂ : ℝ := (2 * r + 1 : ℕ)
    let B_tot : ℝ := Cp * ((C₁ + C₂ + C₂ * C₁) * Ch * Cs + c₀⁻¹ * Ch' * Cs + c₀⁻¹ * Ch * Cs') *
      (Clog * (4 : ℝ) ^ (1 - v))
    refine ⟨B_tot, by dsimp only [B_tot]; positivity, fun m a ha ↦ ?_⟩
    let n : ℕ := m + 1
    have hn1 : 1 ≤ n := Nat.succ_pos m
    have hn0 : n ≠ 0 := by omega
    have hn1_0 : n + 1 ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have h1a_mem : 1 - a ∈ Set.Icc (1 - v) (1 - u) := ⟨by linarith [ha.2], by linarith [ha.1]⟩
    have hinv_1a : 1 / |1 - a + (n : ℝ)| ≤ c₀⁻¹ / (n : ℝ) := by
      have hlow : c₀ * (n : ℝ) ≤ |1 - a + (n : ℝ)| :=
        (mul_le_mul (min_le_right c₁ c₂) (le_add_of_nonneg_right zero_le_one)
          (by positivity) hc₂.le).trans (hden_1a (1 - a) h1a_mem n)
      exact (one_div_le_one_div_of_le (by positivity) hlow).trans_eq
        (by field_simp [hc₀.ne', hn_pos.ne'])
    have hinv_a : 1 / |a + (n : ℝ)| ≤ c₀⁻¹ / (n : ℝ) := by
      have hlow : c₀ * (n : ℝ) ≤ |a + (n : ℝ)| :=
        (mul_le_mul (min_le_left c₁ c₂) (le_add_of_nonneg_right zero_le_one)
          (by positivity) hc₁.le).trans (hden_a a ha n)
      exact (one_div_le_one_div_of_le (by positivity) hlow).trans_eq
        (by field_simp [hc₀.ne', hn_pos.ne'])
    have hD_n : 1 / (n : ℝ) ^ (2 * r + 1) ≤ (n : ℝ)⁻¹ := by
      rw [one_div]; exact inv_anti₀ hn_pos
        (by simpa using pow_le_pow_right₀ hn_ge1 (by omega : 1 ≤ 2 * r + 1))
    have hD_diff : |1 / (n : ℝ) ^ (2 * r + 1) - 1 / ((n + 1 : ℕ) : ℝ) ^ (2 * r + 1)| ≤
        C₂ * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) := by
      rw [abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ hn_pos.le (by exact_mod_cast Nat.le_succ n) _)))]
      refine (inv_rpow_sub_inv_rpow_le r n hn1).trans ?_
      dsimp only [C₂]
      calc
        ((2 * r + 1 : ℕ) : ℝ) / (n : ℝ) ^ (2 * r + 2)
          ≤ ((2 * r + 1 : ℕ) : ℝ) / (n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hn_pos)
              (pow_le_pow_right₀ hn_ge1 (by omega))
        _ = ((2 * r + 1 : ℕ) : ℝ) * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) := by rw [sq, div_eq_mul_inv, mul_inv]
    have hP_diff : |(ascPochhammer ℝ (n + 1)).eval a / (ascPochhammer ℝ (n + 1)).eval (1 - a) -
        (ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (1 - a)| ≤
        Cp * C₁ * ((n : ℝ) ^ (2 * v - 1) * (n : ℝ)⁻¹) := by
      have h1a_n_ne : 1 - a + (n : ℝ) ≠ 0 := fun h0 ↦ by
        have := hden_1a (1 - a) h1a_mem n
        rw [h0, abs_zero] at this
        linarith [mul_pos hc₂ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have hpoch_1a_ne : (ascPochhammer ℝ n).eval (1 - a) ≠ 0 := by
        rw [ne_eq, ascPochhammer_eval_eq_zero_iff]; rintro ⟨l, _, hl⟩
        exact hIcc a ha ((l : ℤ) + 1) (by push_cast; linarith)
      have heq : (ascPochhammer ℝ (n + 1)).eval a / (ascPochhammer ℝ (n + 1)).eval (1 - a) -
          (ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (1 - a) =
          ((ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (1 - a)) *
            ((2 * a - 1) / (1 - a + (n : ℝ))) := by
        have hnum : (ascPochhammer ℝ (n + 1)).eval a =
            (ascPochhammer ℝ n).eval a * (a + (n : ℝ)) := ascPochhammer_succ_eval n a
        have hden : (ascPochhammer ℝ (n + 1)).eval (1 - a) =
            (ascPochhammer ℝ n).eval (1 - a) * (1 - a + (n : ℝ)) :=
          ascPochhammer_succ_eval n (1 - a)
        rw [hnum, hden]
        field_simp [h1a_n_ne, hpoch_1a_ne]; ring
      have ha_abs : |a| ≤ max |u| |v| := abs_le.mpr
        ⟨by linarith [ha.1, neg_abs_le u, le_max_left |u| |v|],
         by linarith [ha.2, le_abs_self v, le_max_right |u| |v|]⟩
      have h2a_le : |2 * a - 1| ≤ 2 * max |u| |v| + 2 := by
        refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_pos zero_lt_two, abs_one]; linarith
      rw [heq, abs_mul, abs_div (2 * a - 1)]
      calc
        |(ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (1 - a)| *
            (|2 * a - 1| / |1 - a + (n : ℝ)|)
          ≤ (Cp * (n : ℝ) ^ (2 * v - 1)) * ((2 * max |u| |v| + 2) * (c₀⁻¹ / (n : ℝ))) := by
            have h1 := hP_le a ha n hn1; rw [div_eq_mul_inv]
            have hinv' : |1 - a + (n : ℝ)|⁻¹ ≤ c₀⁻¹ / (n : ℝ) := by simpa [one_div] using hinv_1a
            exact mul_le_mul h1 (mul_le_mul h2a_le hinv' (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = Cp * C₁ * ((n : ℝ) ^ (2 * v - 1) * (n : ℝ)⁻¹) := by
            dsimp only [C₁]; rw [div_eq_mul_inv]; ring
    have hH_diff : |hurwitzHarmonic (n + 1) (List.replicate i 1) a -
        hurwitzHarmonic n (List.replicate i 1) a| ≤
        c₀⁻¹ * Ch' * (Real.log ((n : ℝ) + 3)) ^ i * (n : ℝ)⁻¹ := by
      cases i with
      | zero =>
        simp only [List.replicate_zero, hurwitzHarmonic_nil, sub_self, abs_zero, pow_zero, mul_one]
        positivity
      | succ i' =>
        rw [hurwitzHarmonic_succ_replicate_one n (Nat.succ_pos i') a, Nat.add_sub_cancel i' 1]
        rw [add_sub_cancel_left, abs_mul, one_div, abs_inv, add_comm ((n : ℝ)) a, ← one_div]
        have hlog_le' : (Real.log ((n : ℝ) + 2)) ^ i' ≤ (Real.log ((n : ℝ) + 3)) ^ (i' + 1) := by
          have h1 : (1 : ℝ) ≤ Real.log ((n : ℝ) + 2) := by
            rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
            linarith [Real.exp_one_lt_d9, hn_ge1]
          exact (pow_le_pow_right₀ h1 (Nat.le_succ i')).trans
            (pow_le_pow_left₀ (by positivity) (Real.log_le_log (by positivity) (by linarith)) _)
        calc
          (1 / |a + (n : ℝ)|) * |hurwitzHarmonic n (List.replicate i' 1) a|
            ≤ (c₀⁻¹ / (n : ℝ)) * (Ch' * (Real.log ((n : ℝ) + 2)) ^ i') :=
              mul_le_mul hinv_a (hH'_le a ha n) (abs_nonneg _) (by positivity)
          _ ≤ c₀⁻¹ * Ch' * (Real.log ((n : ℝ) + 3)) ^ (i' + 1) * (n : ℝ)⁻¹ := by
              rw [div_eq_mul_inv]
              exact (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hlog_le' hCh') (by positivity)).trans_eq (by ring)
    have hS_diff : |hurwitzHarmonicStar (n + 1) (List.replicate j 1) (1 - a) -
        hurwitzHarmonicStar n (List.replicate j 1) (1 - a)| ≤
        c₀⁻¹ * Cs' * (Real.log ((n : ℝ) + 3)) ^ j * (n : ℝ)⁻¹ := by
      cases j with
      | zero =>
        simp only [List.replicate_zero, hurwitzHarmonicStar_nil, sub_self, abs_zero,
          pow_zero, mul_one]
        positivity
      | succ j' =>
        rw [hurwitzHarmonicStar_succ_replicate_one n (Nat.succ_pos j') (1 - a),
          Nat.add_sub_cancel j' 1]
        rw [add_sub_cancel_left, abs_mul, one_div, abs_inv, add_comm ((n : ℝ)) (1 - a), ← one_div]
        have hlog_le' : (Real.log (((n + 1 : ℕ) : ℝ) + 2)) ^ j' ≤
            (Real.log ((n : ℝ) + 3)) ^ (j' + 1) := by
          rw [show ((n + 1 : ℕ) : ℝ) + 2 = (n : ℝ) + 3 by push_cast; ring]
          have h1 : (1 : ℝ) ≤ Real.log ((n : ℝ) + 3) := by
            rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
            linarith [Real.exp_one_lt_d9, hn_ge1]
          exact pow_le_pow_right₀ h1 (Nat.le_succ j')
        calc
          (1 / |1 - a + (n : ℝ)|) * |hurwitzHarmonicStar (n + 1) (List.replicate j' 1) (1 - a)|
            ≤ (c₀⁻¹ / (n : ℝ)) * (Cs' * (Real.log (((n + 1 : ℕ) : ℝ) + 2)) ^ j') :=
              mul_le_mul hinv_1a (hS'_le (1 - a) h1a_mem (n + 1)) (abs_nonneg _) (by positivity)
          _ ≤ c₀⁻¹ * Cs' * (Real.log ((n : ℝ) + 3)) ^ (j' + 1) * (n : ℝ)⁻¹ := by
              rw [div_eq_mul_inv]
              exact (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hlog_le' hCs') (by positivity)).trans_eq (by ring)
    have hlog_n2_le : Real.log ((n : ℝ) + 2) ≤ Real.log ((n : ℝ) + 3) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog_n3_eq : Real.log (((n + 1 : ℕ) : ℝ) + 2) = Real.log ((n : ℝ) + 3) := by
      congr 1; push_cast; ring
    have hH_n : |hurwitzHarmonic n (List.replicate i 1) a| ≤ Ch * (Real.log ((n : ℝ) + 3)) ^ i :=
      (hH_le a ha n).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_n2_le i) hCh)
    have hH_n1 :
        |hurwitzHarmonic (n + 1) (List.replicate i 1) a| ≤ Ch * (Real.log ((n : ℝ) + 3)) ^ i :=
      (hH_le a ha (n + 1)).trans_eq (by rw [hlog_n3_eq])
    have hS_n :
        |hurwitzHarmonicStar n (List.replicate j 1) (1 - a)| ≤ Cs * (Real.log ((n : ℝ) + 3)) ^ j :=
      (hS_le (1 - a) h1a_mem n).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_n2_le j) hCs)
    have hS_n1 : |hurwitzHarmonicStar (n + 1) (List.replicate j 1) (1 - a)| ≤
        Cs * (Real.log ((n : ℝ) + 3)) ^ j :=
      (hS_le (1 - a) h1a_mem (n + 1)).trans_eq (by rw [hlog_n3_eq])
    have hP_n := hP_le a ha n hn1
    let D0 : ℝ := 1 / (n : ℝ) ^ (2 * r + 1)
    let D1 : ℝ := 1 / ((n + 1 : ℕ) : ℝ) ^ (2 * r + 1)
    let P0 : ℝ := (ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (1 - a)
    let P1 : ℝ := (ascPochhammer ℝ (n + 1)).eval a / (ascPochhammer ℝ (n + 1)).eval (1 - a)
    let H0 : ℝ := hurwitzHarmonic n (List.replicate i 1) a
    let H1 : ℝ := hurwitzHarmonic (n + 1) (List.replicate i 1) a
    let S0 : ℝ := hurwitzHarmonicStar n (List.replicate j 1) (1 - a)
    let S1 : ℝ := hurwitzHarmonicStar (n + 1) (List.replicate j 1) (1 - a)
    have hdecomp : c n a - c (n + 1) a =
        (D0 - D1) * P1 * H1 * S1 + D0 * (P0 - P1) * H1 * S1 +
          D0 * P0 * (H0 - H1) * S1 + D0 * P0 * H0 * (S0 - S1) := by
      dsimp only [c, D0, D1, P0, P1, H0, H1, S0, S1]
      simp only [hn0, hn1_0, ↓reduceIte]; ring
    have hP1_bound : |P1| ≤ (Cp + Cp * C₁) * (n : ℝ) ^ (2 * v - 1) := by
      have h1 : |P1| ≤ |P0| + |P1 - P0| := by
        conv_lhs => rw [show P1 = P0 + (P1 - P0) by ring]
        exact abs_add_le _ _
      have h2 : |P1 - P0| ≤ Cp * C₁ * (n : ℝ) ^ (2 * v - 1) :=
        hP_diff.trans (by
          have hinv1 : (n : ℝ) ^ (2 * v - 1) * (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (2 * v - 1) * 1 :=
            mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hn_ge1)
              (Real.rpow_nonneg hn_pos.le _)
          have hmul1 : Cp * C₁ * ((n : ℝ) ^ (2 * v - 1) * (n : ℝ)⁻¹) ≤
              Cp * C₁ * ((n : ℝ) ^ (2 * v - 1) * 1) :=
            mul_le_mul_of_nonneg_left hinv1 (by dsimp only [C₁]; positivity)
          linarith)
      linarith
    have htri : |c n a - c (n + 1) a| ≤
        |D0 - D1| * |P1| * |H1| * |S1| + |D0| * |P0 - P1| * |H1| * |S1| +
          |D0| * |P0| * |H0 - H1| * |S1| + |D0| * |P0| * |H0| * |S0 - S1| := by
      rw [hdecomp]
      refine ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          (le_of_eq (by rw [abs_mul, abs_mul, abs_mul]))
          (le_of_eq (by rw [abs_mul, abs_mul, abs_mul]))))
          (le_of_eq (by rw [abs_mul, abs_mul, abs_mul]))))
        (le_of_eq (by rw [abs_mul, abs_mul, abs_mul]))))
    have hlog3_nn : 0 ≤ Real.log ((n : ℝ) + 3) := Real.log_nonneg (by linarith)
    have hD0_abs : |D0| ≤ (n : ℝ)⁻¹ := by
      dsimp only [D0]; rw [abs_of_pos (by positivity)]; exact hD_n
    have ht1 : |D0 - D1| * |P1| * |H1| * |S1| ≤
        C₂ * (Cp + Cp * C₁) * Ch * Cs *
          ((n : ℝ) ^ (2 * v - 1) * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹)) *
            (Real.log ((n : ℝ) + 3)) ^ (i + j) := by
      calc
        |D0 - D1| * |P1| * |H1| * |S1|
          ≤ (C₂ * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹)) * ((Cp + Cp * C₁) * (n : ℝ) ^ (2 * v - 1)) *
              (Ch * (Real.log ((n : ℝ) + 3)) ^ i) * (Cs * (Real.log ((n : ℝ) + 3)) ^ j) := by gcongr
        _ = C₂ * (Cp + Cp * C₁) * Ch * Cs *
              ((n : ℝ) ^ (2 * v - 1) * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹)) *
              (Real.log ((n : ℝ) + 3)) ^ (i + j) := by rw [pow_add]; ring
    have ht2 : |D0| * |P0 - P1| * |H1| * |S1| ≤
        Cp * C₁ * Ch * Cs *
          ((n : ℝ) ^ (2 * v - 1) * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹)) *
            (Real.log ((n : ℝ) + 3)) ^ (i + j) := by
      rw [abs_sub_comm P0 P1]
      calc
        |D0| * |P1 - P0| * |H1| * |S1|
          ≤ (n : ℝ)⁻¹ * (Cp * C₁ * ((n : ℝ) ^ (2 * v - 1) * (n : ℝ)⁻¹)) *
              (Ch * (Real.log ((n : ℝ) + 3)) ^ i) * (Cs * (Real.log ((n : ℝ) + 3)) ^ j) := by gcongr
        _ = Cp * C₁ * Ch * Cs *
              ((n : ℝ) ^ (2 * v - 1) * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹)) *
              (Real.log ((n : ℝ) + 3)) ^ (i + j) := by rw [pow_add]; ring
    have ht3 : |D0| * |P0| * |H0 - H1| * |S1| ≤
        Cp * c₀⁻¹ * Ch' * Cs *
          ((n : ℝ) ^ (2 * v - 1) * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹)) *
            (Real.log ((n : ℝ) + 3)) ^ (i + j) := by
      rw [abs_sub_comm H0 H1]
      calc
        |D0| * |P0| * |H1 - H0| * |S1|
          ≤ (n : ℝ)⁻¹ * (Cp * (n : ℝ) ^ (2 * v - 1)) *
              (c₀⁻¹ * Ch' * (Real.log ((n : ℝ) + 3)) ^ i * (n : ℝ)⁻¹) *
              (Cs * (Real.log ((n : ℝ) + 3)) ^ j) := by gcongr
        _ = Cp * c₀⁻¹ * Ch' * Cs *
              ((n : ℝ) ^ (2 * v - 1) * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹)) *
              (Real.log ((n : ℝ) + 3)) ^ (i + j) := by rw [pow_add]; ring
    have ht4 : |D0| * |P0| * |H0| * |S0 - S1| ≤
        Cp * c₀⁻¹ * Ch * Cs' *
          ((n : ℝ) ^ (2 * v - 1) * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹)) *
            (Real.log ((n : ℝ) + 3)) ^ (i + j) := by
      rw [abs_sub_comm S0 S1]
      calc
        |D0| * |P0| * |H0| * |S1 - S0|
          ≤ (n : ℝ)⁻¹ * (Cp * (n : ℝ) ^ (2 * v - 1)) *
              (Ch * (Real.log ((n : ℝ) + 3)) ^ i) *
              (c₀⁻¹ * Cs' * (Real.log ((n : ℝ) + 3)) ^ j * (n : ℝ)⁻¹) := by gcongr
        _ = Cp * c₀⁻¹ * Ch * Cs' *
              ((n : ℝ) ^ (2 * v - 1) * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹)) *
              (Real.log ((n : ℝ) + 3)) ^ (i + j) := by rw [pow_add]; ring
    have hlog_n3 : (Real.log ((n : ℝ) + 3)) ^ (i + j) ≤ Clog * (4 * (n : ℝ)) ^ (1 - v) :=
      (hlog_le ((n : ℝ) + 3) (by linarith)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith) hε.le) hClog)
    have hcoef_eq : C₂ * (Cp + Cp * C₁) * Ch * Cs + Cp * C₁ * Ch * Cs +
        Cp * c₀⁻¹ * Ch' * Cs + Cp * c₀⁻¹ * Ch * Cs' =
        Cp * ((C₁ + C₂ + C₂ * C₁) * Ch * Cs + c₀⁻¹ * Ch' * Cs + c₀⁻¹ * Ch * Cs') := by ring
    have hrpow_id : ((n : ℝ) ^ (2 * v - 1) * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹)) *
        (Clog * (4 * (n : ℝ)) ^ (1 - v)) =
        (Clog * (4 : ℝ) ^ (1 - v)) * (n : ℝ) ^ (v - 2) := by
      rw [Real.mul_rpow (by norm_num) hn_pos.le]
      have hn_pow : ((n : ℝ) ^ (2 * v - 1) * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹)) * (n : ℝ) ^ (1 - v) =
          (n : ℝ) ^ (v - 2) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
          ← Real.rpow_add hn_pos]
        congr 1; ring
      set P_n : ℝ := (n : ℝ) ^ (2 * v - 1) * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹)
      set F_4 : ℝ := (4 : ℝ) ^ (1 - v)
      set N_1v : ℝ := (n : ℝ) ^ (1 - v)
      have h_assoc : P_n * (Clog * (F_4 * N_1v)) = (Clog * F_4) * (P_n * N_1v) := by ring
      rw [h_assoc, hn_pow]
    have h4term : |c n a - c (n + 1) a| ≤
        |D0 - D1| * |P1| * |H1| * |S1| + |D0| * |P0 - P1| * |H1| * |S1| +
          |D0| * |P0| * |H0 - H1| * |S1| + |D0| * |P0| * |H0| * |S0 - S1| := by
      rw [hdecomp]
      have h123 : |(D0 - D1) * P1 * H1 * S1 + D0 * (P0 - P1) * H1 * S1 +
          D0 * P0 * (H0 - H1) * S1| ≤
          |(D0 - D1) * P1 * H1 * S1| + |D0 * (P0 - P1) * H1 * S1| +
          |D0 * P0 * (H0 - H1) * S1| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      refine (abs_add_le _ _).trans ((add_le_add h123 le_rfl).trans_eq ?_)
      simp only [abs_mul]
    have hsum_terms : |c n a - c (n + 1) a| ≤
        (C₂ * (Cp + Cp * C₁) * Ch * Cs + Cp * C₁ * Ch * Cs +
          Cp * c₀⁻¹ * Ch' * Cs + Cp * c₀⁻¹ * Ch * Cs') *
          ((n : ℝ) ^ (2 * v - 1) * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹)) *
          (Real.log ((n : ℝ) + 3)) ^ (i + j) :=
      h4term.trans ((add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4).trans_eq (by ring))
    have hB_eq : Cp * ((C₁ + C₂ + C₂ * C₁) * Ch * Cs + c₀⁻¹ * Ch' * Cs + c₀⁻¹ * Ch * Cs') *
        (Clog * (4 : ℝ) ^ (1 - v)) = B_tot := rfl
    calc
      |c n a - c (n + 1) a|
        ≤ (C₂ * (Cp + Cp * C₁) * Ch * Cs + Cp * C₁ * Ch * Cs +
            Cp * c₀⁻¹ * Ch' * Cs + Cp * c₀⁻¹ * Ch * Cs') *
            ((n : ℝ) ^ (2 * v - 1) * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹)) *
            (Real.log ((n : ℝ) + 3)) ^ (i + j) := hsum_terms
      _ ≤ (Cp * ((C₁ + C₂ + C₂ * C₁) * Ch * Cs + c₀⁻¹ * Ch' * Cs + c₀⁻¹ * Ch * Cs')) *
            ((n : ℝ) ^ (2 * v - 1) * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹)) *
            (Clog * (4 * (n : ℝ)) ^ (1 - v)) := by
          rw [hcoef_eq]
          exact mul_le_mul_of_nonneg_left hlog_n3 (by dsimp only [C₁, C₂]; positivity)
      _ = B_tot * (n : ℝ) ^ (v - 2) := by rw [mul_assoc, hrpow_id, ← mul_assoc, hB_eq]
  obtain ⟨C_d, _, hdiff_le⟩ := hdiff_bound
  have hb_sum : Summable (fun m : ℕ ↦ C_d * ((m + 1 : ℕ) : ℝ) ^ (v - 2)) :=
    ((summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (by linarith : v - 2 < -1))).mul_left C_d
  obtain ⟨L, hL⟩ := tendstoUniformlyOn_sum_Icc_neg_one_pow_of_summable_diff c (Set.Icc u v)
    hc_unif ⟨_, hb_sum, fun m a ha ↦ by simpa [Real.norm_eq_abs] using hdiff_le m a ha⟩
  refine ⟨L, hL.congr (Eventually.of_forall fun N a _ ↦ Finset.sum_congr rfl fun n hn ↦ ?_)⟩
  have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  dsimp only [c]; simp only [hn0, ↓reduceIte, smul_eq_mul]; ring

end ParametricBounds

/-! ### 2. Equation (4.6): Parametric Multiple Apéry-Like Series -/

section EquationFourSix

private lemma prod_one_sub_div_sq_eq_pochhammer' (n : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∏ k ∈ Finset.Icc 1 n, (1 - q ^ 2 / (k : ℂ) ^ 2)⁻¹) =
      (((ascPochhammer ℂ n).eval 1) ^ 2 /
        ((ascPochhammer ℂ n).eval (1 - q) * (ascPochhammer ℂ n).eval (1 + q))) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), ih, ascPochhammer_succ_eval,
      ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have h1mq : (1 - q + (m : ℂ)) ≠ 0 := fun h0 ↦ by
      have : q = ((m + 1 : ℕ) : ℂ) := by push_cast; linear_combination -h0
      have : (1 : ℝ) ≤ ‖q‖ := by rw [this, Complex.norm_natCast]; exact_mod_cast Nat.succ_pos m
      linarith
    have h1pq : (1 + q + (m : ℂ)) ≠ 0 := fun h0 ↦ by
      have : q = -((m + 1 : ℕ) : ℂ) := by push_cast; linear_combination h0
      have : (1 : ℝ) ≤ ‖q‖ := by
        rw [this, norm_neg, Complex.norm_natCast]; exact_mod_cast Nat.succ_pos m
      linarith
    have h1m_sq : (1 - q ^ 2 / ((m + 1 : ℕ) : ℂ) ^ 2) ≠ 0 := fun h0 ↦ by
      rw [sub_eq_zero, eq_div_iff (pow_ne_zero 2 hm1)] at h0
      have hnorm2 : ‖q‖ ^ 2 = ((m + 1 : ℕ) : ℝ) ^ 2 := by
        rw [← norm_pow, show q ^ 2 = ((m + 1 : ℕ) : ℂ) ^ 2 by linear_combination -h0,
          norm_pow, Complex.norm_natCast]
      have hm1_r : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith [norm_nonneg q]
    have hfac_den : (1 - q + (m : ℂ)) * (1 + q + (m : ℂ)) =
        ((m + 1 : ℕ) : ℂ) ^ 2 - q ^ 2 := by push_cast; ring
    have hden_rearr : (eval (1 - q) (ascPochhammer ℂ m) * (1 - q + (m : ℂ))) *
        (eval (1 + q) (ascPochhammer ℂ m) * (1 + q + (m : ℂ))) =
        (eval (1 - q) (ascPochhammer ℂ m) * eval (1 + q) (ascPochhammer ℂ m)) *
          (((m + 1 : ℕ) : ℂ) ^ 2 - q ^ 2) := by rw [← hfac_den]; ring
    rw [hden_rearr]; push_cast at hm1 h1m_sq ⊢; field_simp [hm1, h1m_sq]; ring

private lemma two_mul_add_one_le_two_mul_four_pow (r : ℕ) :
    ((2 * r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * r) ≤ 2 := by
  rw [div_le_iff₀ (by positivity)]
  have hind : ∀ m : ℕ, ((2 * m + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ (2 * m) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
      push_cast at ih ⊢
      have hp : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * m) := one_le_pow₀ (by norm_num)
      linarith
  exact hind r

private lemma hasSum_apery_pochhammer_generating {a q : ℝ} (ha1 : a < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum
      (fun r : ℕ ↦
        ((∑' n : ℕ,
          ((ascPochhammer ℝ (n + 1)).eval a / (((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ))) *
            MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 2)) : ℝ) * q ^ (2 * r))
      (((a : ℂ) / (1 - (q : ℂ) ^ 2)) *
        Hypergeometric.generalized ![1, 1, ((1 + a : ℝ) : ℂ)] ![2 - (q : ℂ), 2 + (q : ℂ)]
          1).re := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
  have h1q2 : 1 - (q : ℂ) ^ 2 ≠ 0 := fun h0 ↦ by
    have hnorm2 : ‖(q : ℂ)‖ ^ 2 = 1 := by
      rw [← norm_pow, show (q : ℂ) ^ 2 = 1 by linear_combination -h0, norm_one]
    nlinarith [norm_nonneg (q : ℂ)]
  have hq_nonint : ∀ k : ℤ, k ≠ 0 → (q : ℂ) ≠ k := fun k hk h ↦ by
    have hnorm : (1 : ℝ) ≤ ‖(q : ℂ)‖ := by
      rw [h, Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hk
    linarith
  let M_const : ℝ := (∏' k : ℕ, (1 - (q : ℂ) ^ 2 / ((k + 1 : ℕ) : ℂ) ^ 2)⁻¹).re
  have h_inv_le : ∀ n : ℕ,
      ∏ j ∈ Finset.Icc 1 (n + 1), (1 - q ^ 2 / (j : ℝ) ^ 2)⁻¹ ≤ M_const := by
    intro n
    have hmult := (MultipleZeta.multipliable_one_sub_div_sq le_rfl (q : ℂ)).inv₀
      (MultipleZeta.tprod_one_sub_div_sq_ne_zero le_rfl (by simpa using hq_norm))
    have hge1 : ∀ k : ℕ, 1 ≤ (1 - q ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := fun k ↦ by
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hlt : q ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
      exact (one_le_inv₀ (by linarith)).mpr
        (by linarith [show 0 ≤ q ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 by positivity])
    have hlim_real : Filter.Tendsto
        (fun N : ℕ ↦ ∏ k ∈ range N, (1 - q ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2)⁻¹)
        Filter.atTop (𝓝 M_const) := by
      refine ((Complex.continuous_re.tendsto _).comp
        hmult.hasProd.tendsto_prod_nat).congr fun N ↦ ?_
      dsimp only [Function.comp_apply]
      have hcast_prod : (∏ k ∈ range N, (1 - (q : ℂ) ^ 2 / ((k + 1 : ℕ) : ℂ) ^ 2)⁻¹) =
          ((∏ k ∈ range N, (1 - q ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast_prod, Complex.ofReal_re]
    have hIcc_eq : ∏ j ∈ Finset.Icc 1 (n + 1), (1 - q ^ 2 / (j : ℝ) ^ 2)⁻¹ =
        ∏ k ∈ range (n + 1), (1 - q ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range]
      exact Finset.prod_congr rfl fun k _ ↦ by ring_nf
    rw [hIcc_eq]
    refine ge_of_tendsto hlim_real (eventually_atTop.mpr ⟨n + 1, fun N hN ↦ ?_⟩)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
    clear hN
    generalize hm : n + 1 = m
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.add_succ, Finset.prod_range_succ]
      exact ih.trans (le_mul_of_one_le_right
        (Finset.prod_nonneg fun k _ ↦ by have := hge1 k; linarith) (hge1 (m + d)))
  obtain ⟨Ca, hCa, hPa⟩ := exists_abs_ascPochhammer_div_factorial_le ha1
  have hu_sum : Summable (fun n : ℕ ↦
      |(ascPochhammer ℝ (n + 1)).eval a / (((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ))|) := by
    have hp := ((summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (by linarith : a - 2 < -1))).mul_left Ca
    refine hp.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦ ?_
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hpow_le : (((n + 1 : ℕ) : ℝ) + 1) ^ (a - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (a - 1) :=
      Real.rpow_le_rpow_of_nonpos hn1_pos (by linarith) (by linarith)
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ))),
      ← div_div]
    calc
      (|(ascPochhammer ℝ (n + 1)).eval a| / ((n + 1)! : ℝ)) / ((n + 1 : ℕ) : ℝ)
        ≤ (Ca * (((n + 1 : ℕ) : ℝ) + 1) ^ (a - 1)) / ((n + 1 : ℕ) : ℝ) := by
          gcongr; exact hPa (n + 1)
      _ ≤ (Ca * ((n + 1 : ℕ) : ℝ) ^ (a - 1)) / ((n + 1 : ℕ) : ℝ) := by gcongr
      _ = Ca * ((n + 1 : ℕ) : ℝ) ^ (a - 2) := by
          rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hn1_pos]
          congr 2; ring
  let F : ℕ × ℕ → ℝ := fun p ↦
    ((ascPochhammer ℝ (p.1 + 1)).eval a / (((p.1 + 1)! : ℝ) * ((p.1 + 1 : ℕ) : ℝ))) *
      MultipleZeta.unsignedHarmonicStar (p.1 + 1) (List.replicate p.2 2) * q ^ (2 * p.2)
  have hrow_base : ∀ n : ℕ, HasSum
      (fun r : ℕ ↦ MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 2) * q ^ (2 * r))
      (∏ j ∈ Finset.Icc 1 (n + 1), (1 - q ^ 2 / (j : ℝ) ^ 2)⁻¹) := fun n ↦ by
    have h1 := MultipleZeta.hasSum_unsignedHarmonicStarIcc_replicate_two le_rfl (n + 1)
      (show ‖(q : ℂ)‖ < ((1 : ℕ) : ℝ) by simpa using hq_norm)
    simp_rw [MultipleZeta.unsignedHarmonicStarIcc_one_left] at h1
    refine (Complex.reCLM.hasSum h1).congr_fun (fun r ↦ ?_) |>.trans_eq ?_
    · dsimp only [Complex.reCLM_apply]
      have hcast : ((MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 2) : ℝ) : ℂ) *
          (q : ℂ) ^ (2 * r) =
          ((MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 2) *
            q ^ (2 * r) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.ofReal_re]
    · dsimp only [Complex.reCLM_apply]
      have hprod_c : (∏ k ∈ Finset.Icc 1 (n + 1), (1 - (q : ℂ) ^ 2 / (k : ℂ) ^ 2)⁻¹) =
          ((∏ j ∈ Finset.Icc 1 (n + 1), (1 - q ^ 2 / (j : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hprod_c, Complex.ofReal_re]
  have hrow_hasSum : ∀ n : ℕ, HasSum (fun r : ℕ ↦ F (n, r))
      (((ascPochhammer ℝ (n + 1)).eval a / (((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ))) *
        ∏ j ∈ Finset.Icc 1 (n + 1), (1 - q ^ 2 / (j : ℝ) ^ 2)⁻¹) := fun n ↦
    ((hrow_base n).mul_left _).congr_fun fun r ↦ by dsimp only [F]; ring
  have hF_norm_sum : Summable (fun p : ℕ × ℕ ↦ ‖F p‖) := by
    refine (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun n ↦ ?_, ?_⟩
    · refine ((hrow_base n).summable.mul_left
          |(ascPochhammer ℝ (n + 1)).eval a /
            (((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ))|).congr fun r ↦ ?_
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (MultipleZeta.unsignedHarmonicStar_nonneg _ _),
        abs_of_nonneg (pow_nonneg hq0.le _), mul_assoc]
    · have hcongr : ∀ n : ℕ,
          (∑' r : ℕ, ‖F (n, r)‖) =
            |(ascPochhammer ℝ (n + 1)).eval a / (((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ))| *
              ∏ j ∈ Finset.Icc 1 (n + 1), (1 - q ^ 2 / (j : ℝ) ^ 2)⁻¹ := fun n ↦ by
        have h1 : ∀ r : ℕ, ‖F (n, r)‖ =
            |(ascPochhammer ℝ (n + 1)).eval a / (((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ))| *
              (MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 2) *
                q ^ (2 * r)) := fun r ↦ by
          dsimp only [F]
          rw [Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (MultipleZeta.unsignedHarmonicStar_nonneg _ _),
            abs_of_nonneg (pow_nonneg hq0.le _), mul_assoc]
        simp_rw [h1, tsum_mul_left, (hrow_base n).tsum_eq]
      simp_rw [hcongr]
      refine (hu_sum.mul_right M_const).of_nonneg_of_le (fun n ↦ mul_nonneg (abs_nonneg _)
        (Finset.prod_nonneg fun j hj ↦ by
          have hk1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
          have hlt : q ^ 2 / (j : ℝ) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
          exact inv_nonneg.mpr (by linarith))) fun n ↦
        mul_le_mul_of_nonneg_left (h_inv_le n) (abs_nonneg _)
  have hF_sum : Summable F := Summable.of_norm hF_norm_sum
  have hsum_rows : HasSum (fun n : ℕ ↦
      ((ascPochhammer ℝ (n + 1)).eval a / (((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ))) *
        ∏ j ∈ Finset.Icc 1 (n + 1), (1 - q ^ 2 / (j : ℝ) ^ 2)⁻¹)
      (((a : ℂ) / (1 - (q : ℂ) ^ 2)) *
        Hypergeometric.generalized ![1, 1, ((1 + a : ℝ) : ℂ)] ![2 - (q : ℂ), 2 + (q : ℂ)]
          1).re := by
    have hhg_sum := summable_generalizedCoeff_prop41 hq_nonint (a := 1) (b := 1 + a) (by linarith)
    rw [Complex.ofReal_one] at hhg_sum
    have hhas := Complex.reCLM.hasSum (hhg_sum.hasSum.mul_left ((a : ℂ) / (1 - (q : ℂ) ^ 2)))
    rw [← Hypergeometric.generalized_def] at hhas
    refine hhas.congr_fun fun n ↦ ?_
    dsimp only [Complex.reCLM_apply]
    have hterm_c : ((a : ℂ) / (1 - (q : ℂ) ^ 2)) *
        Hypergeometric.generalizedCoeff ![1, 1, ((1 + a : ℝ) : ℂ)] ![2 - (q : ℂ), 2 + (q : ℂ)] 1 n =
        (((ascPochhammer ℝ (n + 1)).eval a / (((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
          (∏ j ∈ Finset.Icc 1 (n + 1), (1 - (q : ℂ) ^ 2 / (j : ℂ) ^ 2)⁻¹) := by
      rw [prod_one_sub_div_sq_eq_pochhammer' (n + 1) hq_norm,
        Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, ascPochhammer_eval_one, one_pow, mul_one]
      have ha_succ : ((Polynomial.eval a (ascPochhammer ℝ (n + 1)) : ℝ) : ℂ) =
          (a : ℂ) * (ascPochhammer ℂ n).eval ((1 + a : ℝ) : ℂ) := by
        have h1 := Hypergeometric.ascPochhammer_eval_succ_left n a
        rw [add_comm a 1] at h1; rw [h1]
        have hcast_p : ∀ (m : ℕ) (r : ℝ),
            ((Polynomial.eval r (ascPochhammer ℝ m) : ℝ) : ℂ) =
              (ascPochhammer ℂ m).eval (r : ℂ) := by
          intro m r; induction m with
          | zero => simp
          | succ k ih => simp [ascPochhammer_succ_eval, ih]
        rw [Complex.ofReal_mul, hcast_p n (1 + a)]
      have h1mq_succ : (ascPochhammer ℂ (n + 1)).eval (1 - (q : ℂ)) =
          (1 - (q : ℂ)) * (ascPochhammer ℂ n).eval (2 - (q : ℂ)) := by
        simpa [show (1 - (q : ℂ)) + 1 = 2 - (q : ℂ) by ring] using
          Hypergeometric.ascPochhammer_eval_succ_left n (1 - (q : ℂ))
      have h1pq_succ : (ascPochhammer ℂ (n + 1)).eval (1 + (q : ℂ)) =
          (1 + (q : ℂ)) * (ascPochhammer ℂ n).eval (2 + (q : ℂ)) := by
        simpa [show (1 + (q : ℂ)) + 1 = 2 + (q : ℂ) by ring] using
          Hypergeometric.ascPochhammer_eval_succ_left n (1 + (q : ℂ))
      have hn1_ne : (((n + 1 : ℕ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
      have hfac_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have h1mq_ne : 1 - (q : ℂ) ≠ 0 := fun h0 ↦ by
        have : ‖(q : ℂ)‖ = 1 := by rw [show (q : ℂ) = 1 by linear_combination -h0, norm_one]
        linarith
      have h1pq_ne : 1 + (q : ℂ) ≠ 0 := fun h0 ↦ by
        have : ‖(q : ℂ)‖ = 1 := by
          rw [show (q : ℂ) = -1 by linear_combination h0, norm_neg, norm_one]
        linarith
      have h2mq_ne : (ascPochhammer ℂ n).eval (2 - (q : ℂ)) ≠ 0 := by
        rw [ne_eq, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩
        exact hq_nonint ((m : ℤ) + 2) (by omega) (by push_cast; linear_combination -hm)
      have h2px_ne : (ascPochhammer ℂ n).eval (2 + (q : ℂ)) ≠ 0 := by
        rw [ne_eq, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩
        exact hq_nonint (-((m : ℤ) + 2)) (by omega) (by push_cast; linear_combination hm)
      rw [Complex.ofReal_div, Complex.ofReal_mul, ha_succ, h1mq_succ, h1pq_succ, Nat.factorial_succ]
      push_cast
      field_simp [hn1_ne, hfac_ne, h1mq_ne, h1pq_ne, h2mq_ne, h2px_ne, h1q2]; ring
    have hprod_c : (∏ j ∈ Finset.Icc 1 (n + 1), (1 - (q : ℂ) ^ 2 / (j : ℂ) ^ 2)⁻¹) =
        ((∏ j ∈ Finset.Icc 1 (n + 1), (1 - q ^ 2 / (j : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hterm_c, hprod_c, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hcol_sum : ∀ r : ℕ, Summable (fun n : ℕ ↦ F (n, r)) := fun r ↦
    hF_sum.comp_injective fun _ _ h ↦ (Prod.mk.inj h).1
  have hcomm := Summable.tsum_comm' hF_sum (fun n ↦ (hrow_hasSum n).summable) hcol_sum
  have hrow_tsum : (∑' n : ℕ, ∑' r : ℕ, F (n, r)) =
      (((a : ℂ) / (1 - (q : ℂ) ^ 2)) *
        Hypergeometric.generalized ![1, 1, ((1 + a : ℝ) : ℂ)] ![2 - (q : ℂ), 2 + (q : ℂ)]
          1).re :=
    (tsum_congr fun n ↦ (hrow_hasSum n).tsum_eq).trans hsum_rows.tsum_eq
  have hswap_prod := (summable_prod_of_nonneg (f := fun p : ℕ × ℕ ↦ ‖F p.swap‖)
    (fun _ ↦ norm_nonneg _)).mp hF_norm_sum.prod_symm
  have hcol_summable : Summable (fun r : ℕ ↦ ∑' n : ℕ, F (n, r)) :=
    Summable.of_norm (hswap_prod.2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun r ↦
      norm_tsum_le_tsum_norm (hswap_prod.1 r))
  have hiter_col : HasSum (fun r : ℕ ↦ ∑' n : ℕ, F (n, r))
      (((a : ℂ) / (1 - (q : ℂ) ^ 2)) *
        Hypergeometric.generalized ![1, 1, ((1 + a : ℝ) : ℂ)] ![2 - (q : ℂ), 2 + (q : ℂ)]
          1).re := by
    convert hcol_summable.hasSum using 1
    exact (hcomm.trans hrow_tsum).symm
  refine hiter_col.congr_fun fun r ↦ ?_
  dsimp only [F]; rw [tsum_mul_right]

/-- **Equation `(4.6)`**:
for every $r \in \mathbb{N}$ and every real $a < 1$ with $a \notin \mathbb{Z}$,
$$\sum_{n=1}^\infty \frac{(a)_n}{n!\,n}\,\zeta_n^\star(\{2\}_r) =
  2 \sum_{n=1}^\infty (-1)^{n-1} \frac{(a)_n}{(1 - a)_n} \frac{1}{n^{2r + 1}},$$
where the right-hand alternating series is interpreted as the limit of its partial sums. -/
theorem eq_hypergenfunction0_main_result3 (r : ℕ) {a : ℝ} (ha1 : a < 1)
    (ha_int : ∀ m : ℤ, a ≠ m) :
    Filter.Tendsto
      (fun N : ℕ ↦ 2 * ∑ n ∈ Finset.Icc 1 N,
        (-1 : ℝ) ^ (n - 1) *
          ((ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (1 - a)) *
          (1 / (n : ℝ) ^ (2 * r + 1)))
      Filter.atTop
      (𝓝 (∑' n : ℕ,
        ((ascPochhammer ℝ (n + 1)).eval a /
          (((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ))) *
          MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 2))) := by
  have ha0 : a ≠ 0 := fun h ↦ ha_int 0 (by simpa using h)
  have hIcc_a : ∀ x ∈ Set.Icc a a, ∀ m : ℤ, x ≠ m := fun x hx m ↦
    (le_antisymm (Set.mem_Icc.mp hx).2 (Set.mem_Icc.mp hx).1) ▸ ha_int m
  let S : ℕ → ℕ → ℝ := fun m N ↦
    2 * ∑ n ∈ Finset.Icc 1 N,
      (-1 : ℝ) ^ (n - 1) *
        ((ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (1 - a)) *
        (1 / (n : ℝ) ^ (2 * m + 1))
  have hex_L : ∀ m : ℕ, ∃ l : ℝ, Filter.Tendsto (S m) Filter.atTop (𝓝 l) := by
    intro m
    obtain ⟨L₀, hL₀⟩ := tendstoUniformlyOn_theorem42_partialSums le_rfl ha1 hIcc_a m 0 0
    refine ⟨2 * L₀ a,
      (hL₀.tendsto_at (Set.left_mem_Icc.mpr le_rfl)).const_mul 2 |>.congr fun N ↦ ?_⟩
    dsimp only [S]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [List.replicate_zero, hurwitzHarmonic_nil, hurwitzHarmonicStar_nil, mul_one]
    ring
  let L : ℕ → ℝ := fun m ↦ Classical.choose (hex_L m)
  have hL_tend : ∀ m : ℕ, Filter.Tendsto (S m) Filter.atTop (𝓝 (L m)) := fun m ↦
    Classical.choose_spec (hex_L m)
  obtain ⟨Cp, hCp, hP_le⟩ := exists_abs_ascPochhammer_div_one_sub_le_on_Icc ha1 hIcc_a
  have h1a_ne : ∀ n : ℕ, (ascPochhammer ℝ n).eval (1 - a) ≠ 0 := fun n ↦ by
    rw [ne_eq, ascPochhammer_eval_eq_zero_iff]; rintro ⟨l, _, hl⟩
    exact ha_int ((l : ℤ) + 1) (by push_cast; linarith)
  have hP_diff_pt : ∀ n : ℕ, 1 ≤ n →
      |(ascPochhammer ℝ (n + 1)).eval a / (ascPochhammer ℝ (n + 1)).eval (1 - a) -
        (ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (1 - a)| ≤
        (Cp * |2 * a - 1|) * (n : ℝ) ^ (2 * a - 2) := by
    intro n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have h1a_pos : 0 < 1 - a := by linarith
    have h1an_pos : 0 < 1 - a + (n : ℝ) := by linarith
    have heq : (ascPochhammer ℝ (n + 1)).eval a / (ascPochhammer ℝ (n + 1)).eval (1 - a) -
        (ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (1 - a) =
        ((ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (1 - a)) *
          ((2 * a - 1) / (1 - a + (n : ℝ))) := by
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      field_simp [h1an_pos.ne', h1a_ne n]; ring
    rw [heq, abs_mul, abs_div (2 * a - 1), abs_of_pos h1an_pos]
    have hdiv_le : |2 * a - 1| / (1 - a + (n : ℝ)) ≤ |2 * a - 1| * (n : ℝ)⁻¹ :=
      (div_le_div_of_nonneg_left (abs_nonneg _) hn_pos (by linarith)).trans_eq
        (div_eq_mul_inv _ _)
    have hmul := mul_le_mul (hP_le a (Set.left_mem_Icc.mpr le_rfl) n hn1) hdiv_le
      (by positivity) (by positivity)
    calc
      |(ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (1 - a)| *
          (|2 * a - 1| / (1 - a + (n : ℝ)))
        ≤ (Cp * (n : ℝ) ^ (2 * a - 1)) * (|2 * a - 1| * (n : ℝ)⁻¹) := hmul
      _ = (Cp * |2 * a - 1|) * ((n : ℝ) ^ (2 * a - 1) * (n : ℝ)⁻¹) := by ring
      _ = (Cp * |2 * a - 1|) * (n : ℝ) ^ (2 * a - 2) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; congr 2; ring
  have hD_diff_unif : ∀ (m n : ℕ), 1 ≤ n →
      |1 / (n : ℝ) ^ (2 * m + 1) - 1 / ((n + 1 : ℕ) : ℝ) ^ (2 * m + 1)| ≤
        2 * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) := by
    intro m n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ hn_pos.le (by exact_mod_cast Nat.le_succ n) _)))]
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · simp only [Nat.cast_one, one_pow, div_one, Nat.reduceAdd, inv_one, mul_one]
      have hpos : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (2 * m + 1) := by positivity
      linarith
    · have h2le : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hpow2 : (2 : ℝ) ^ (2 * m) ≤ (n : ℝ) ^ (2 * m) := pow_le_pow_left₀ zero_le_two h2le _
      refine (inv_rpow_sub_inv_rpow_le m n hn1).trans ?_
      calc
        ((2 * m + 1 : ℕ) : ℝ) / (n : ℝ) ^ (2 * m + 2)
          = (((2 * m + 1 : ℕ) : ℝ) / (n : ℝ) ^ (2 * m)) * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) := by
              rw [show 2 * m + 2 = 2 * m + 2 by rfl, pow_add, sq, div_eq_mul_inv, mul_inv]; ring
        _ ≤ (((2 * m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * m)) * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) := by gcongr
        _ ≤ 2 * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right (two_mul_add_one_le_two_mul_four_pow m) (by positivity)
  let B_const : ℝ := Cp * (|2 * a - 1| + 4)
  have hb_sum : Summable (fun k : ℕ ↦ B_const * ((k + 1 : ℕ) : ℝ) ^ (2 * a - 3)) :=
    ((summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (by linarith : 2 * a - 3 < -1))).mul_left B_const
  let M_unif : ℝ := Cp + Cp + ∑' k : ℕ, B_const * ((k + 1 : ℕ) : ℝ) ^ (2 * a - 3)
  have hS_bound : ∀ m N : ℕ, |S m N| ≤ M_unif := by
    intro m N
    rcases Nat.eq_zero_or_pos N with rfl | hN1
    · simp only [S, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, mul_zero, abs_zero,
        M_unif]
      have hsum_nn : 0 ≤ ∑' k : ℕ, B_const * ((k + 1 : ℕ) : ℝ) ^ (2 * a - 3) :=
        tsum_nonneg fun _ ↦ by dsimp only [B_const]; positivity
      linarith
    · let c : ℕ → ℝ := fun n ↦
        ((ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (1 - a)) *
          (1 / (n : ℝ) ^ (2 * m + 1))
      have hc_le : ∀ n : ℕ, 1 ≤ n → |c n| ≤ Cp := fun n hn1 ↦ by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        dsimp only [c]
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ) ^ (2 * m + 1))]
        calc
          |(ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (1 - a)| *
              (1 / (n : ℝ) ^ (2 * m + 1))
            ≤ (Cp * (n : ℝ) ^ (2 * a - 1)) * (n : ℝ)⁻¹ := by
              have hinv : 1 / (n : ℝ) ^ (2 * m + 1) ≤ (n : ℝ)⁻¹ := by
                rw [one_div]; exact inv_anti₀ hn_pos
                  (by simpa using pow_le_pow_right₀ hn_ge1 (by omega : 1 ≤ 2 * m + 1))
              exact mul_le_mul (hP_le a (Set.left_mem_Icc.mpr le_rfl) n hn1) hinv
                (by positivity) (by positivity)
          _ = Cp * (n : ℝ) ^ (2 * a - 2) := by
              rw [mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; congr 2; ring
          _ ≤ Cp * 1 := mul_le_mul_of_nonneg_left
              (Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by linarith)) hCp
          _ = Cp := mul_one Cp
      have hsbp := two_smul_sum_Icc_neg_one_pow c hN1
      simp only [smul_eq_mul] at hsbp
      have hS_eq : S m N = c 1 - (-1 : ℝ) ^ N * c N +
          ∑ n ∈ Finset.Icc 1 (N - 1), (-1 : ℝ) ^ (n - 1) * (c n - c (n + 1)) := by
        dsimp only [S]; rw [← hsbp]; congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
        dsimp only [c]; ring
      have htri : |S m N| ≤ |c 1| + |c N| +
          ∑ n ∈ Finset.Icc 1 (N - 1), |c n - c (n + 1)| := by
        have habs_sub : |c 1 - (-1 : ℝ) ^ N * c N| ≤ |c 1| + |c N| := by
          calc
            |c 1 - (-1 : ℝ) ^ N * c N| ≤ |c 1| + |(-1 : ℝ) ^ N * c N| := abs_sub _ _
            _ = |c 1| + |c N| := by
                rw [abs_mul ((-1 : ℝ) ^ N) (c N), abs_neg_one_pow, one_mul]
        rw [hS_eq]
        refine (abs_add_le _ _).trans (add_le_add habs_sub
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)))
        rw [abs_mul, abs_neg_one_pow, one_mul]
      have hsum_diff : (∑ n ∈ Finset.Icc 1 (N - 1), |c n - c (n + 1)|) ≤
          ∑' k : ℕ, B_const * ((k + 1 : ℕ) : ℝ) ^ (2 * a - 3) := by
        rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
        calc
          (∑ k ∈ range (N - 1 + 1 - 1), |c (1 + k) - c (1 + k + 1)|)
            ≤ ∑ k ∈ range (N - 1 + 1 - 1), B_const * ((k + 1 : ℕ) : ℝ) ^ (2 * a - 3) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
              have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hk1
              rw [show 1 + k = k + 1 by omega]
              let P0 := (ascPochhammer ℝ (k + 1)).eval a / (ascPochhammer ℝ (k + 1)).eval (1 - a)
              let P1 := (ascPochhammer ℝ (k + 2)).eval a / (ascPochhammer ℝ (k + 2)).eval (1 - a)
              let D0 := 1 / ((k + 1 : ℕ) : ℝ) ^ (2 * m + 1)
              let D1 := 1 / ((k + 2 : ℕ) : ℝ) ^ (2 * m + 1)
              have hdec : c (k + 1) - c (k + 1 + 1) = (P0 - P1) * D0 + P1 * (D0 - D1) := by
                dsimp only [c, P0, P1, D0, D1]; ring
              have hP1 : |P1| ≤ 2 * Cp * ((k + 1 : ℕ) : ℝ) ^ (2 * a - 1) := by
                have h1 := hP_le a (Set.left_mem_Icc.mpr le_rfl) (k + 2) (by omega)
                have hpow :
                    ((k + 2 : ℕ) : ℝ) ^ (2 * a - 1) ≤ 2 * ((k + 1 : ℕ) : ℝ) ^ (2 * a - 1) := by
                  rcases le_or_gt (2 * a - 1) 0 with hle | hgt
                  · have hle1 := Real.rpow_le_rpow_of_nonpos hk_pos
                      (by push_cast; linarith : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ)) hle
                    linarith [Real.rpow_nonneg hk_pos.le (2 * a - 1)]
                  · have hle2 : ((k + 2 : ℕ) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
                      push_cast; linarith
                    calc
                      ((k + 2 : ℕ) : ℝ) ^ (2 * a - 1)
                        ≤ (2 * ((k + 1 : ℕ) : ℝ)) ^ (2 * a - 1) :=
                          Real.rpow_le_rpow (by positivity) hle2 hgt.le
                      _ = (2 : ℝ) ^ (2 * a - 1) * ((k + 1 : ℕ) : ℝ) ^ (2 * a - 1) :=
                          Real.mul_rpow zero_le_two hk_pos.le
                      _ ≤ (2 : ℝ) ^ (1 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (2 * a - 1) :=
                          mul_le_mul_of_nonneg_right
                            (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
                            (by positivity)
                      _ = 2 * ((k + 1 : ℕ) : ℝ) ^ (2 * a - 1) := by rw [Real.rpow_one]
                calc
                  |P1| ≤ Cp * ((k + 2 : ℕ) : ℝ) ^ (2 * a - 1) := h1
                  _ ≤ Cp * (2 * ((k + 1 : ℕ) : ℝ) ^ (2 * a - 1)) :=
                      mul_le_mul_of_nonneg_left hpow hCp
                  _ = 2 * Cp * ((k + 1 : ℕ) : ℝ) ^ (2 * a - 1) := by ring
              have hD0 : |D0| ≤ ((k + 1 : ℕ) : ℝ)⁻¹ := by
                dsimp only [D0]; rw [abs_of_pos (by positivity), one_div]
                have hpow1 : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (2 * m + 1) := by
                  simpa only [pow_one] using pow_le_pow_right₀
                    (by exact_mod_cast hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
                    (by omega : 1 ≤ 2 * m + 1)
                exact inv_anti₀ hk_pos hpow1
              rw [hdec]
              calc
                |(P0 - P1) * D0 + P1 * (D0 - D1)| ≤ |P0 - P1| * |D0| + |P1| * |D0 - D1| :=
                  (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
                _ ≤ (Cp * |2 * a - 1| * ((k + 1 : ℕ) : ℝ) ^ (2 * a - 2)) *
                      ((k + 1 : ℕ) : ℝ)⁻¹ +
                    (2 * Cp * ((k + 1 : ℕ) : ℝ) ^ (2 * a - 1)) *
                      (2 * (((k + 1 : ℕ) : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ)⁻¹)) := by
                  have h1 : |P0 - P1| ≤
                      Cp * |2 * a - 1| * ((k + 1 : ℕ) : ℝ) ^ (2 * a - 2) := by
                    rw [abs_sub_comm]; exact hP_diff_pt (k + 1) hk1
                  have h2 : |D0 - D1| ≤
                      2 * (((k + 1 : ℕ) : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ)⁻¹) :=
                    hD_diff_unif m (k + 1) hk1
                  gcongr
                _ = B_const * ((k + 1 : ℕ) : ℝ) ^ (2 * a - 3) := by
                  dsimp only [B_const]
                  have hr1 : ((k + 1 : ℕ) : ℝ) ^ (2 * a - 2) * ((k + 1 : ℕ) : ℝ)⁻¹ =
                      ((k + 1 : ℕ) : ℝ) ^ (2 * a - 3) := by
                    rw [← Real.rpow_neg_one, ← Real.rpow_add hk_pos]; congr 1; ring
                  have hr2 : ((k + 1 : ℕ) : ℝ) ^ (2 * a - 1) *
                      (((k + 1 : ℕ) : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ)⁻¹) =
                      ((k + 1 : ℕ) : ℝ) ^ (2 * a - 3) := by
                    rw [← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hk_pos,
                      ← Real.rpow_add hk_pos]; congr 1; ring
                  calc
                    Cp * |2 * a - 1| * ((k + 1 : ℕ) : ℝ) ^ (2 * a - 2) *
                        ((k + 1 : ℕ) : ℝ)⁻¹ +
                      2 * Cp * ((k + 1 : ℕ) : ℝ) ^ (2 * a - 1) *
                        (2 * (((k + 1 : ℕ) : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ)⁻¹))
                      = Cp * |2 * a - 1| *
                          (((k + 1 : ℕ) : ℝ) ^ (2 * a - 2) * ((k + 1 : ℕ) : ℝ)⁻¹) +
                        4 * Cp * (((k + 1 : ℕ) : ℝ) ^ (2 * a - 1) *
                          (((k + 1 : ℕ) : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ)⁻¹)) := by ring
                    _ = Cp * (|2 * a - 1| + 4) * ((k + 1 : ℕ) : ℝ) ^ (2 * a - 3) := by
                        rw [hr1, hr2]; ring
          _ ≤ ∑' k : ℕ, B_const * ((k + 1 : ℕ) : ℝ) ^ (2 * a - 3) :=
              hb_sum.sum_le_tsum _ fun _ _ ↦ by dsimp only [B_const]; positivity
      linarith [hc_le 1 le_rfl, hc_le N hN1]
  have hL_bound : ∀ m : ℕ, |L m| ≤ M_unif := fun m ↦
    le_of_tendsto (continuous_abs.continuousAt.tendsto.comp (hL_tend m))
      (Eventually.of_forall fun N ↦ hS_bound m N)
  have hM_nn : 0 ≤ M_unif := (abs_nonneg (L 0)).trans (hL_bound 0)
  let lhsVal : ℕ → ℝ := fun m ↦
    ∑' n : ℕ,
      ((ascPochhammer ℝ (n + 1)).eval a / (((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ))) *
        MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate m 2)
  have heq_all := MultipleZeta.eq_of_hasSum_mul_pow_two_mul (a := lhsVal) (b := L)
    (g := fun q : ℝ ↦
      (((a : ℂ) / (1 - (q : ℂ) ^ 2)) *
        Hypergeometric.generalized ![1, 1, ((1 + a : ℝ) : ℂ)] ![2 - (q : ℂ), 2 + (q : ℂ)]
          1).re)
    (fun {q} hq0 hq1 ↦ hasSum_apery_pochhammer_generating ha1 hq0 hq1)
    (fun {q} hq0 hq1 ↦ ?_) r
  · have hSr : S r = fun N : ℕ ↦ 2 * ∑ n ∈ Finset.Icc 1 N,
        (-1 : ℝ) ^ (n - 1) *
          ((ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (1 - a)) *
          (1 / (n : ℝ) ^ (2 * r + 1)) := rfl
    have hLhsr : lhsVal r = ∑' n : ℕ,
        ((ascPochhammer ℝ (n + 1)).eval a / (((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ))) *
          MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 2) := rfl
    rw [← hSr, ← hLhsr, heq_all]
    exact hL_tend r
  · have hq2_lt : q ^ 2 < 1 := by nlinarith
    have hdom_sum : Summable (fun m : ℕ ↦ M_unif * (q ^ 2) ^ m) :=
      (summable_geometric_of_lt_one (sq_nonneg q) hq2_lt).mul_left M_unif
    have hL_sum : Summable (fun m : ℕ ↦ L m * q ^ (2 * m)) :=
      Summable.of_norm (hdom_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq0.le _), pow_mul]
        exact mul_le_mul_of_nonneg_right (hL_bound m) (pow_nonneg (sq_nonneg q) m))
    have hlim_tsum : Filter.Tendsto
        (fun N : ℕ ↦ ∑' m : ℕ, S m N * q ^ (2 * m)) Filter.atTop
        (𝓝 (∑' m : ℕ, L m * q ^ (2 * m))) := by
      refine tendsto_tsum_of_dominated_convergence hdom_sum
        (fun m ↦ (hL_tend m).mul_const (q ^ (2 * m)))
        (Eventually.of_forall fun N m ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq0.le _), pow_mul]
      exact mul_le_mul_of_nonneg_right (hS_bound m N) (pow_nonneg (sq_nonneg q) m)
    have hq_nonint : ∀ k : ℤ, k ≠ 0 → (q : ℂ) ≠ k := fun k hk h ↦ by
      have : q = (k : ℝ) := by exact_mod_cast h
      rcases le_or_gt k 0 with hk0 | hk0
      · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
        linarith
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
        linarith
    have h1q2 : 1 - (q : ℂ) ^ 2 ≠ 0 := fun h0 ↦ by
      have : q ^ 2 = 1 := by exact_mod_cast (by linear_combination -h0 : (q : ℂ) ^ 2 = 1)
      nlinarith
    have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0
    have hlim_rhs : Filter.Tendsto
        (fun N : ℕ ↦ ∑' m : ℕ, S m N * q ^ (2 * m)) Filter.atTop
        (𝓝 (((a : ℂ) / (1 - (q : ℂ) ^ 2)) *
          Hypergeometric.generalized ![1, 1, ((1 + a : ℝ) : ℂ)] ![2 - (q : ℂ), 2 + (q : ℂ)]
            1).re) := by
      have h1 := ((Complex.continuous_re.tendsto _).comp
        ((tendsto_hypergeom_a_one_param hq_nonint ha1 ha_int).const_mul
          ((a : ℂ) / (1 - (q : ℂ) ^ 2))))
      refine h1.congr fun N ↦ ?_
      dsimp only [Function.comp_apply, S]
      have hswap_fin : (∑' m : ℕ, (2 * ∑ n ∈ Finset.Icc 1 N,
            (-1 : ℝ) ^ (n - 1) *
              ((ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (1 - a)) *
              (1 / (n : ℝ) ^ (2 * m + 1))) * q ^ (2 * m)) =
          2 * ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n - 1) *
            ((ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (1 - a)) *
            ((1 / (n : ℝ)) * (1 - q ^ 2 / (n : ℝ) ^ 2)⁻¹) := by
        have hterm : ∀ m : ℕ, (2 * ∑ n ∈ Finset.Icc 1 N,
              (-1 : ℝ) ^ (n - 1) *
                ((ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (1 - a)) *
                (1 / (n : ℝ) ^ (2 * m + 1))) * q ^ (2 * m) =
            ∑ n ∈ Finset.Icc 1 N, (2 * (-1 : ℝ) ^ (n - 1) *
              ((ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (1 - a)) *
              (1 / (n : ℝ))) * (q ^ 2 / (n : ℝ) ^ 2) ^ m := fun m ↦ by
          rw [mul_comm _ (q ^ (2 * m)), ← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [div_pow, ← pow_mul, pow_add ((n : ℝ)) (2 * m) 1, pow_one]; ring
        simp_rw [hterm]
        have hsum_n : ∀ n ∈ Finset.Icc 1 N, Summable (fun m : ℕ ↦
            (2 * (-1 : ℝ) ^ (n - 1) *
              ((ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (1 - a)) *
              (1 / (n : ℝ))) * (q ^ 2 / (n : ℝ) ^ 2) ^ m) := fun n hn ↦ by
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hr1 : q ^ 2 / ((n : ℝ) ^ 2) < 1 := by
            have hlt : q < (n : ℝ) := hq1.trans_le (by exact_mod_cast hn1)
            exact (div_lt_one (by positivity)).mpr (pow_lt_pow_left₀ hlt hq0.le (by decide))
          exact (summable_geometric_of_lt_one (by positivity) hr1).mul_left _
        rw [Summable.tsum_finsetSum hsum_n, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hr1 : q ^ 2 / ((n : ℝ) ^ 2) < 1 := by
          have hlt : q < (n : ℝ) := hq1.trans_le (by exact_mod_cast hn1)
          exact (div_lt_one (by positivity)).mpr (pow_lt_pow_left₀ hlt hq0.le (by decide))
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr1]; ring
      rw [hswap_fin]
      have hre_eq : (((a : ℂ) / (1 - (q : ℂ) ^ 2)) *
          (((1 - (q : ℂ) ^ 2) / (a : ℂ)) * ∑ k ∈ range N,
            (-1 : ℂ) ^ (k + 1) *
              (((Polynomial.eval a (ascPochhammer ℝ (k + 1)) : ℝ) : ℂ) /
                ((Polynomial.eval (1 - a) (ascPochhammer ℝ (k + 1)) : ℝ) : ℂ)) *
              (1 / ((q : ℂ) - ((k + 1 : ℕ) : ℂ)) - 1 / ((q : ℂ) + ((k + 1 : ℕ) : ℂ))))).re =
          2 * ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n - 1) *
            ((ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (1 - a)) *
            ((1 / (n : ℝ)) * (1 - q ^ 2 / (n : ℝ) ^ 2)⁻¹) := by
        have hcancel : ((a : ℂ) / (1 - (q : ℂ) ^ 2)) *
            (((1 - (q : ℂ) ^ 2) / (a : ℂ)) * ∑ k ∈ range N,
              (-1 : ℂ) ^ (k + 1) *
                (((Polynomial.eval a (ascPochhammer ℝ (k + 1)) : ℝ) : ℂ) /
                  ((Polynomial.eval (1 - a) (ascPochhammer ℝ (k + 1)) : ℝ) : ℂ)) *
                (1 / ((q : ℂ) - ((k + 1 : ℕ) : ℂ)) - 1 / ((q : ℂ) + ((k + 1 : ℕ) : ℂ)))) =
            ((2 * ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n - 1) *
              ((ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (1 - a)) *
              ((1 / (n : ℝ)) * (1 - q ^ 2 / (n : ℝ) ^ 2)⁻¹) : ℝ) : ℂ) := by
          rw [← mul_assoc, div_mul_div_cancel₀ h1q2, div_self ha_c, one_mul,
            Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
          symm
          refine Finset.sum_bij (fun n _ ↦ n - 1)
            (fun n hn ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega))
            (fun n₁ hn₁ n₂ hn₂ h ↦ by
              have := Finset.mem_Icc.mp hn₁; have := Finset.mem_Icc.mp hn₂; omega)
            (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Finset.mem_range.mp hk⟩,
              Nat.add_sub_cancel k 1⟩)
            (fun n hn ↦ ?_)
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn1
          have hn_ne : ((n : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
          have hqm : (q : ℂ) - ((n : ℕ) : ℂ) ≠ 0 := fun h0 ↦ by
            have : q = (n : ℝ) := by exact_mod_cast (by linear_combination h0 : (q : ℂ) = (n : ℂ))
            linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1]
          have hqp : (q : ℂ) + ((n : ℕ) : ℂ) ≠ 0 := fun h0 ↦ by
            have : q = -(n : ℝ) := by exact_mod_cast (by linear_combination h0 : (q : ℂ) = -(n : ℂ))
            linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1]
          have hden : 1 - (q : ℂ) ^ 2 / ((n : ℕ) : ℂ) ^ 2 ≠ 0 := fun h0 ↦ by
            have h0' : (q : ℂ) ^ 2 / ((n : ℕ) : ℂ) ^ 2 = 1 := (sub_eq_zero.mp h0).symm
            have hq2 : q ^ 2 = (n : ℝ) ^ 2 := by
              exact_mod_cast (div_eq_one_iff_eq (pow_ne_zero 2 (by exact_mod_cast hn_ne))).mp h0'
            nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1]
          have hpow_neg : (-1 : ℂ) ^ n = -((-1 : ℂ) ^ (n - 1)) := by
            conv_lhs => rw [← hsub, pow_succ]
            ring
          rw [hsub, hpow_neg]
          push_cast at hqm hqp hden ⊢
          have hn_c : ((n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have h1a_c : ((Polynomial.eval (1 - a) (ascPochhammer ℝ n) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (h1a_ne n)
          have hnq2 : ((n : ℕ) : ℂ) ^ 2 - (q : ℂ) ^ 2 ≠ 0 := fun h0 ↦ by
            rcases mul_eq_zero.mp (by linear_combination h0 :
                (((n : ℕ) : ℂ) - (q : ℂ)) * (((n : ℕ) : ℂ) + (q : ℂ)) = 0) with h | h
            · exact hqm (by linear_combination -h)
            · exact hqp (by linear_combination h)
          field_simp [hn_c, hqm, hqp, hden, h1a_c, hnq2]; ring
        rw [hcancel, Complex.ofReal_re]
      rw [hre_eq]
    rw [← tendsto_nhds_unique hlim_tsum hlim_rhs]
    exact hL_sum.hasSum

end EquationFourSix

end Papers.arxiv_2510_09052

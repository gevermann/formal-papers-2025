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
public import Papers.arxiv_2510_09052.Defs
public import Papers.arxiv_2510_09052.ParametricPolylog

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.NumberTheory.MultipleZeta.EvenTwoProduct
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2510_09052.DigammaEvaluations
import Papers.arxiv_2510_09052.HypergeometricReduction

/-!
# Parametric Multiple Apéry-Like Polylogarithm Identities (Section 2, Theorem 2.4)

This module formalizes the parametric multiple Apéry-like polylogarithm identity from Section 2
of Ce Xu, *"On the Proof of the Genčev-Rucki Conjecture for Multiple Apéry-Like Series"*
(`arXiv:2510.09052v1`), proved under standard Lean axioms:

* Theorem 2.4 (`theorem_2_4`, `theorem_2_4_of_one_le`, `theorem_2_4_zero_left`): parametric
  multiple Apéry-like polylogarithm identity
  $\sum_{n=1}^\infty \frac{\binom{2n}{n}}{n 4^n} \zeta_n^\star(\{2\}_r)(1 - z)^n =
  -2\mathrm{Li}_{2r+1}\!\left(\frac{\sqrt{z} - 1}{\sqrt{z} + 1}\right)$ for $z \in (0, 1]$
  and $r \ge 0$, on the full closed interval $z \in [0, 1]$ for all $r \ge 1$, and at the
  endpoint $(r, z) = (0, 0)$.

## Main declarations

* `Papers.arxiv_2510_09052.theorem_2_4`
* `Papers.arxiv_2510_09052.theorem_2_4_of_one_le`
* `Papers.arxiv_2510_09052.theorem_2_4_zero_left`

## Source correspondence

Corresponds to `ConjectureGPAperySeries20251010.tex`
(`arXiv:2510.09052v1`), Section 2:
* Theorem 2.4 (`\label{thm-Apery-zeta-para-MPL}`, Eq. `\eqref{thm-equ-Apery-zeta-para-MPL}`):
  `theorem_2_4`, `theorem_2_4_of_one_le`, `theorem_2_4_zero_left`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_09052

open Complex Filter Finset Polynomial
open scoped BigOperators Nat Topology

/-! ### Parametric Multiple Apéry-Like Polylogarithm Identity (Theorem 2.4) -/

section ParametricPolylogarithm

private lemma norm_ascPochhammer_three_halves_le_factorial (m : ℕ) :
    ‖(ascPochhammer ℂ m).eval (3 / 2 : ℂ)‖ ≤ ((m + 1)! : ℝ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, norm_mul, Nat.factorial_succ (k + 1), Nat.cast_mul, mul_comm]
    refine mul_le_mul ?_ ih (norm_nonneg _) (by positivity)
    have hcast : (3 / 2 : ℂ) + (k : ℂ) = (((3 / 2 + (k : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; push_cast; linarith

private lemma prod_one_sub_div_sq_eq_pochhammer (n : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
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

private lemma summable_centralBinomHalf_div :
    Summable (fun n : ℕ ↦ Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
  have hp := ((summable_nat_add_iff 1).mpr
    (Real.summable_nat_rpow.mpr (by norm_num : (-3 / 2 : ℝ) < -1)))
  refine hp.of_nonneg_of_le
    (fun n ↦ div_nonneg (Real.centralBinomHalf_pos _).le (Nat.cast_nonneg _)) fun n ↦ ?_
  have hwallis := Real.centralBinomHalf_le_inv_sqrt (n + 1)
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hsq_le : Real.sqrt (((n + 1 : ℕ) : ℝ)) ≤ Real.sqrt (2 * ((n + 1 : ℕ) : ℝ) + 1) :=
    Real.sqrt_le_sqrt (by linarith)
  calc
    Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)
      ≤ (1 / Real.sqrt (2 * ((n + 1 : ℕ) : ℝ) + 1)) / ((n + 1 : ℕ) : ℝ) := by gcongr
    _ ≤ (1 / Real.sqrt (((n + 1 : ℕ) : ℝ))) / ((n + 1 : ℕ) : ℝ) := by gcongr
    _ = ((n + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, one_div, div_eq_mul_inv, ← Real.rpow_neg hn1.le,
          ← Real.rpow_neg_one, ← Real.rpow_add hn1]; congr 1; ring

private lemma hasSum_apery_param_generating_series {z q : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum
      (fun r : ℕ ↦
        ((∑' n : ℕ,
          (Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) *
            MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 2) *
            (1 - z) ^ (n + 1)) : ℝ) * q ^ (2 * r))
      (((1 - (z : ℂ)) / (2 * (1 - (q : ℂ) ^ 2))) *
        Hypergeometric.generalized ![1, 1, (3 / 2 : ℂ)] ![2 - (q : ℂ), 2 + (q : ℂ)]
          ((1 - z : ℝ) : ℂ)).re := by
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
  let F : ℕ × ℕ → ℝ := fun p ↦
    (Real.centralBinomHalf (p.1 + 1) / ((p.1 + 1 : ℕ) : ℝ)) *
      MultipleZeta.unsignedHarmonicStar (p.1 + 1) (List.replicate p.2 2) *
      (1 - z) ^ (p.1 + 1) * q ^ (2 * p.2)
  have hF_nonneg : ∀ p : ℕ × ℕ, 0 ≤ F p := fun p ↦ by
    dsimp only [F]
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (div_nonneg (Real.centralBinomHalf_pos _).le (Nat.cast_nonneg _))
      (MultipleZeta.unsignedHarmonicStar_nonneg _ _))
      (pow_nonneg (by linarith) _)) (pow_nonneg hq0.le _)
  have hrow_hasSum : ∀ n : ℕ, HasSum (fun r : ℕ ↦ F (n, r))
      ((Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) * (1 - z) ^ (n + 1) *
        ∏ j ∈ Finset.Icc 1 (n + 1), (1 - q ^ 2 / (j : ℝ) ^ 2)⁻¹) := by
    intro n
    have h1 := MultipleZeta.hasSum_unsignedHarmonicStarIcc_replicate_two le_rfl (n + 1)
      (show ‖(q : ℂ)‖ < ((1 : ℕ) : ℝ) by simpa using hq_norm)
    simp_rw [MultipleZeta.unsignedHarmonicStarIcc_one_left] at h1
    refine (Complex.reCLM.hasSum (h1.mul_left
      (((Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) *
        (1 - z) ^ (n + 1) : ℝ) : ℂ))).congr_fun
      (fun r ↦ ?_) |>.trans_eq ?_
    · dsimp only [Complex.reCLM_apply, F]
      have hcast : ((Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) * (1 - z) ^ (n + 1) : ℝ) *
          (((MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 2) : ℝ) : ℂ) *
            (q : ℂ) ^ (2 * r)) = ((F (n, r) : ℝ) : ℂ) := by dsimp only [F]; push_cast; ring
      rw [hcast, Complex.ofReal_re]
    · dsimp only [Complex.reCLM_apply]
      have hprod_c : (∏ k ∈ Finset.Icc 1 (n + 1), (1 - (q : ℂ) ^ 2 / (k : ℂ) ^ 2)⁻¹) =
          ((∏ j ∈ Finset.Icc 1 (n + 1), (1 - q ^ 2 / (j : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hprod_c, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hprod_nonneg : ∀ n : ℕ, 0 ≤ ∏ j ∈ Finset.Icc 1 (n + 1), (1 - q ^ 2 / (j : ℝ) ^ 2)⁻¹ :=
    fun n ↦ Finset.prod_nonneg fun j hj ↦ by
      have hk1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
      have hlt : q ^ 2 / (j : ℝ) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
      exact inv_nonneg.mpr (by linarith)
  have hF_sum : Summable F := by
    refine (summable_prod_of_nonneg hF_nonneg).mpr ⟨fun n ↦ (hrow_hasSum n).summable, ?_⟩
    simp_rw [(hrow_hasSum _).tsum_eq]
    refine (summable_centralBinomHalf_div.mul_right M_const).of_nonneg_of_le
      (fun n ↦ mul_nonneg (mul_nonneg
        (div_nonneg (Real.centralBinomHalf_pos _).le (Nat.cast_nonneg _))
        (pow_nonneg (by linarith) _)) (hprod_nonneg n))
      fun n ↦ by
        have hcb_nn : 0 ≤ Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ) :=
          div_nonneg (Real.centralBinomHalf_pos _).le (Nat.cast_nonneg _)
        have hpow_le : (1 - z) ^ (n + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        have hinv_le_n := h_inv_le n
        have hprod_nn := hprod_nonneg n
        have h12 : (Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) * (1 - z) ^ (n + 1) ≤
            (Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hpow_le hcb_nn
        calc
          (Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) * (1 - z) ^ (n + 1) *
              ∏ j ∈ Finset.Icc 1 (n + 1), (1 - q ^ 2 / (j : ℝ) ^ 2)⁻¹
            ≤ ((Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) * 1) * M_const :=
              mul_le_mul h12 hinv_le_n hprod_nn (mul_nonneg hcb_nn zero_le_one)
          _ = (Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) * M_const := by ring
  have hsum_rows : HasSum (fun n : ℕ ↦
      (Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) * (1 - z) ^ (n + 1) *
        ∏ j ∈ Finset.Icc 1 (n + 1), (1 - q ^ 2 / (j : ℝ) ^ 2)⁻¹)
      (((1 - (z : ℂ)) / (2 * (1 - (q : ℂ) ^ 2))) *
        Hypergeometric.generalized ![1, 1, (3 / 2 : ℂ)] ![2 - (q : ℂ), 2 + (q : ℂ)]
          ((1 - z : ℝ) : ℂ)).re := by
    have hhg_sum : Summable (Hypergeometric.generalizedCoeff ![1, 1, (3 / 2 : ℂ)]
        ![2 - (q : ℂ), 2 + (q : ℂ)] ((1 - z : ℝ) : ℂ)) := by
      rcases eq_or_lt_of_le hz0 with rfl | hz_pos
      · simpa using summable_generalizedCoeff_prop41 hq_nonint (a := 1) (b := 3 / 2) (by norm_num)
      · obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_mul_factorial_sq_le_norm_pochhammer hq_nonint
        have h1mz_lt : ‖((1 - z : ℝ) : ℂ)‖ < 1 := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
        refine Summable.of_norm (((summable_geometric_of_lt_one (norm_nonneg _) h1mz_lt).mul_left
          c⁻¹).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_)
        rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, ascPochhammer_eval_one]
        rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
        have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
        have hden_pos : 0 < c * ((m + 1)! : ℝ) ^ 2 := by positivity
        have h32 := norm_ascPochhammer_three_halves_le_factorial m
        calc
          ((m ! : ℝ) * (m ! : ℝ) * ‖(ascPochhammer ℂ m).eval (3 / 2 : ℂ)‖ *
              ‖((1 - z : ℝ) : ℂ)‖ ^ m) /
              ((m ! : ℝ) * ‖(ascPochhammer ℂ m).eval (2 - (q : ℂ)) *
                (ascPochhammer ℂ m).eval (2 + (q : ℂ))‖)
            ≤ ((m ! : ℝ) * (m ! : ℝ) * ((m + 1)! : ℝ) * ‖((1 - z : ℝ) : ℂ)‖ ^ m) /
                ((m ! : ℝ) * (c * ((m + 1)! : ℝ) ^ 2)) := by
              have hden := hc_le m; gcongr
          _ = (c⁻¹ / ((m + 1 : ℕ) : ℝ)) * ‖((1 - z : ℝ) : ℂ)‖ ^ m := by
              rw [Nat.factorial_succ m]; push_cast
              field_simp [hmf, hc_pos.ne', (by positivity : ((m : ℝ) + 1) ≠ 0)]
          _ ≤ c⁻¹ * ‖((1 - z : ℝ) : ℂ)‖ ^ m := mul_le_mul_of_nonneg_right
              (div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos m))
              (pow_nonneg (norm_nonneg _) m)
    have hhas := Complex.reCLM.hasSum (hhg_sum.hasSum.mul_left
      (((1 - (z : ℂ)) / (2 * (1 - (q : ℂ) ^ 2)))))
    rw [← Hypergeometric.generalized_def] at hhas
    refine hhas.congr_fun fun n ↦ ?_
    dsimp only [Complex.reCLM_apply]
    have hterm_c : ((1 - (z : ℂ)) / (2 * (1 - (q : ℂ) ^ 2))) *
        Hypergeometric.generalizedCoeff ![1, 1, (3 / 2 : ℂ)] ![2 - (q : ℂ), 2 + (q : ℂ)]
          ((1 - z : ℝ) : ℂ) n =
        ((Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ) * (1 - z) ^ (n + 1) : ℝ) : ℂ) *
          (∏ j ∈ Finset.Icc 1 (n + 1), (1 - (q : ℂ) ^ 2 / (j : ℂ) ^ 2)⁻¹) := by
      rw [prod_one_sub_div_sq_eq_pochhammer (n + 1) hq_norm,
        Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two,
        Real.centralBinomHalf_eq_ascPochhammer_div_factorial]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, ascPochhammer_eval_one]
      have h_half_succ : ((Polynomial.eval (1 / 2 : ℝ) (ascPochhammer ℝ (n + 1)) : ℝ) : ℂ) =
          (1 / 2 : ℂ) * (ascPochhammer ℂ n).eval (3 / 2 : ℂ) := by
        have h1 := Hypergeometric.ascPochhammer_eval_succ_left n (1 / 2 : ℝ)
        rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by ring] at h1; rw [h1]
        have hcast_p : ∀ (m : ℕ) (r : ℝ),
            ((Polynomial.eval r (ascPochhammer ℝ m) : ℝ) : ℂ) =
              (ascPochhammer ℂ m).eval (r : ℂ) := by
          intro m r; induction m with
          | zero => simp
          | succ k ih => simp [ascPochhammer_succ_eval, ih]
        rw [Complex.ofReal_mul, hcast_p n (3 / 2 : ℝ)]; push_cast; ring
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
      obtain ⟨h2mq_ne, h2pq_ne⟩ := pochhammer_two_pm_ne_zero hq_nonint n
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
      rw [h_half_succ, h1mq_succ, h1pq_succ, Nat.factorial_succ]
      push_cast
      field_simp [hn1_ne, hfac_ne, h1mq_ne, h1pq_ne, h2mq_ne, h2pq_ne, h1q2]; ring
    have hprod_c : (∏ j ∈ Finset.Icc 1 (n + 1), (1 - (q : ℂ) ^ 2 / (j : ℂ) ^ 2)⁻¹) =
        ((∏ j ∈ Finset.Icc 1 (n + 1), (1 - q ^ 2 / (j : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hterm_c, hprod_c, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hiter_row := hF_sum.hasSum.prod_fiberwise fun n ↦ (hrow_hasSum n).summable.hasSum
  have htot_eq : (∑' p : ℕ × ℕ, F p) =
      (((1 - (z : ℂ)) / (2 * (1 - (q : ℂ) ^ 2))) *
        Hypergeometric.generalized ![1, 1, (3 / 2 : ℂ)] ![2 - (q : ℂ), 2 + (q : ℂ)]
          ((1 - z : ℝ) : ℂ)).re :=
    (hsum_rows.unique (hiter_row.congr_fun fun n ↦ (hrow_hasSum n).tsum_eq.symm)).symm
  have hcol_sum : ∀ r : ℕ, Summable (fun n : ℕ ↦ F (n, r)) := fun r ↦
    hF_sum.comp_injective fun _ _ h ↦ (Prod.mk.inj h).1
  have hiter_col := hF_sum.prod_symm.hasSum.prod_fiberwise fun r ↦ (hcol_sum r).hasSum
  have hswap_eq : (∑' p : ℕ × ℕ, F p.swap) = ∑' p : ℕ × ℕ, F p := (Equiv.prodComm ℕ ℕ).tsum_eq F
  rw [hswap_eq, htot_eq] at hiter_col
  refine hiter_col.congr_fun fun r ↦ ?_
  dsimp only [Prod.swap, F]; rw [tsum_mul_right]

/-- **Theorem 2.4 (`\label{thm-Apery-zeta-para-MPL}`, Eq. `\eqref{thm-equ-Apery-zeta-para-MPL}`)**:
for every $r \in \mathbb{N}$ and every $z \in (0, 1]$,
$$\sum_{n=1}^\infty \frac{\binom{2n}{n}}{n 4^n} \zeta_n^\star(\{2\}_r)(1 - z)^n =
  -2\mathrm{Li}_{2r+1}\!\left(\frac{\sqrt{z} - 1}{\sqrt{z} + 1}\right).$$ -/
theorem theorem_2_4 (r : ℕ) {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    (∑' n : ℕ,
      (Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) *
        MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 2) * (1 - z) ^ (n + 1)) =
      -2 * MultipleZeta.polylog (2 * r + 1) ((Real.sqrt z - 1) / (Real.sqrt z + 1)) := by
  rcases eq_or_lt_of_le hz1 with rfl | hz_lt
  · simp
  · set s : ℝ := Real.sqrt z
    have hs0 : 0 < s := Real.sqrt_pos.mpr hz0
    have hssq : s ^ 2 = z := Real.sq_sqrt hz0.le
    have hs1 : s < 1 := by nlinarith
    set w : ℝ := (s - 1) / (s + 1)
    have hw_neg : w < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
    have hw_gt : -1 < w := by dsimp only [w]; rw [lt_div_iff₀ (by linarith)]; linarith
    have hw_abs : |w| < 1 := abs_lt.mpr ⟨hw_gt, by linarith⟩
    refine MultipleZeta.eq_of_hasSum_mul_pow_two_mul
      (b := fun k : ℕ ↦ -2 * MultipleZeta.polylog (2 * k + 1) w)
      (g := fun q : ℝ ↦
        (((1 - (z : ℂ)) / (2 * (1 - (q : ℂ) ^ 2))) *
          Hypergeometric.generalized ![1, 1, (3 / 2 : ℂ)] ![2 - (q : ℂ), 2 + (q : ℂ)]
            ((1 - z : ℝ) : ℂ)).re)
      (fun {q} hq0 hq1 ↦ hasSum_apery_param_generating_series hz0.le hz1 hq0 hq1)
      (fun {q} hq0 hq1 ↦ ?_) r
    have hq_nonint : ∀ k : ℤ, k ≠ 0 → (q : ℂ) ≠ k := fun k hk h ↦ by
      have hq_eq : q = (k : ℝ) := by exact_mod_cast h
      rcases le_or_gt k 0 with hk0 | hk0
      · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
        linarith
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
        linarith
    have h23 := theorem_2_3 hq_nonint hz0 hz_lt
    have h1q2 : 1 - (q : ℂ) ^ 2 ≠ 0 := fun h0 ↦ by
      have hq2 : (q : ℝ) ^ 2 = 1 := by exact_mod_cast (by linear_combination -h0 : (q : ℂ) ^ 2 = 1)
      nlinarith
    have hval_eq : (((1 - (z : ℂ)) / (2 * (1 - (q : ℂ) ^ 2))) *
        Hypergeometric.generalized ![1, 1, (3 / 2 : ℂ)] ![2 - (q : ℂ), 2 + (q : ℂ)]
          ((1 - z : ℝ) : ℂ)).re =
        ∑' n : ℕ, -2 * w ^ (n + 1) / ((n + 1 : ℝ) * (1 - q ^ 2 / ((n + 1 : ℝ) ^ 2))) := by
      have h1mz_c : ((1 - z : ℝ) : ℂ) = 1 - (z : ℂ) := by push_cast; rfl
      rw [h23]
      have hmul_eq : ((1 - (z : ℂ)) / (2 * (1 - (q : ℂ) ^ 2))) *
          ((2 * (1 - (q : ℂ) ^ 2) / (1 - (z : ℂ))) * ∑' n : ℕ,
            (((Real.sqrt z - 1) / (Real.sqrt z + 1) : ℝ) : ℂ) ^ (n + 1) *
              (1 / ((q : ℂ) - ((n + 1 : ℕ) : ℂ)) - 1 / ((q : ℂ) + ((n + 1 : ℕ) : ℂ)))) =
          ∑' n : ℕ,
            ((-2 * w ^ (n + 1) / ((n + 1 : ℝ) * (1 - q ^ 2 / ((n + 1 : ℝ) ^ 2))) : ℝ) : ℂ) := by
        have h1mz_ne : 1 - (z : ℂ) ≠ 0 := by
          rw [← h1mz_c]; exact Complex.ofReal_ne_zero.mpr (by linarith : (0 : ℝ) < 1 - z).ne'
        have h1 : ((1 - (z : ℂ)) / (2 * (1 - (q : ℂ) ^ 2))) *
            ((2 * (1 - (q : ℂ) ^ 2) / (1 - (z : ℂ))) * ∑' n : ℕ,
              (((Real.sqrt z - 1) / (Real.sqrt z + 1) : ℝ) : ℂ) ^ (n + 1) *
                (1 / ((q : ℂ) - ((n + 1 : ℕ) : ℂ)) - 1 / ((q : ℂ) + ((n + 1 : ℕ) : ℂ)))) =
            ∑' n : ℕ, (w : ℂ) ^ (n + 1) *
              (1 / ((q : ℂ) - ((n + 1 : ℕ) : ℂ)) - 1 / ((q : ℂ) + ((n + 1 : ℕ) : ℂ))) := by
          field_simp [h1mz_ne, h1q2]; rfl
        rw [h1]
        refine tsum_congr fun n ↦ ?_
        have hn1_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        have hqm : (q : ℂ) - ((n + 1 : ℕ) : ℂ) ≠ 0 := fun h0 ↦ by
          have : q = ((n + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by linear_combination h0 : (q : ℂ) = ((n + 1 : ℕ) : ℂ))
          have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
          linarith
        have hqp : (q : ℂ) + ((n + 1 : ℕ) : ℂ) ≠ 0 := fun h0 ↦ by
          have : q = -((n + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by linear_combination h0 : (q : ℂ) = -((n + 1 : ℕ) : ℂ))
          have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
          linarith
        have hden : 1 - (q : ℂ) ^ 2 / ((n + 1 : ℕ) : ℂ) ^ 2 ≠ 0 := fun h0 ↦ by
          have hq2 : q ^ 2 = ((n + 1 : ℕ) : ℝ) ^ 2 := by
            rw [sub_eq_zero, eq_div_iff (pow_ne_zero 2 hn1_ne)] at h0
            exact_mod_cast (by linear_combination -h0 : (q : ℂ) ^ 2 = ((n + 1 : ℕ) : ℂ) ^ 2)
          have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
          nlinarith
        have h1 : (w : ℂ) ^ (n + 1) *
            (1 / ((q : ℂ) - ((n + 1 : ℕ) : ℂ)) - 1 / ((q : ℂ) + ((n + 1 : ℕ) : ℂ))) =
            (w : ℂ) ^ (n + 1) *
              ((2 * ((n + 1 : ℕ) : ℂ)) / ((q : ℂ) ^ 2 - ((n + 1 : ℕ) : ℂ) ^ 2)) := by
          congr 1; rw [one_div, one_div, inv_sub_inv hqm hqp]; ring
        have h2 :
            ((-2 * w ^ (n + 1) / ((n + 1 : ℝ) * (1 - q ^ 2 / ((n + 1 : ℝ) ^ 2))) : ℝ) : ℂ) =
            (w : ℂ) ^ (n + 1) *
              ((2 * ((n + 1 : ℕ) : ℂ)) / ((q : ℂ) ^ 2 - ((n + 1 : ℕ) : ℂ) ^ 2)) := by
          push_cast
          have hsub : ((n : ℂ) + 1) * (1 - (q : ℂ) ^ 2 / ((n : ℂ) + 1) ^ 2) =
              (((n : ℂ) + 1) ^ 2 - (q : ℂ) ^ 2) / ((n : ℂ) + 1) := by
            field_simp [hn1_ne]
          rw [hsub]; field_simp [hn1_ne]
          rw [show (q : ℂ) ^ 2 - ((n : ℂ) + 1) ^ 2 = -(((n : ℂ) + 1) ^ 2 - (q : ℂ) ^ 2) by ring,
            div_neg]
        exact h1.trans h2.symm
      rw [hmul_eq, ← Complex.ofReal_tsum, Complex.ofReal_re]
    rw [hval_eq]
    let G : ℕ × ℕ → ℝ := fun p ↦
      -2 * (w ^ (p.1 + 1) / ((p.1 + 1 : ℝ) ^ (2 * p.2 + 1))) * q ^ (2 * p.2)
    have hG_sum : Summable G := by
      have hterm_norm : ∀ n k : ℕ, ‖G (n, k)‖ =
          (2 * |w| ^ (n + 1) / (n + 1 : ℝ)) * (q ^ 2 / ((n + 1 : ℝ) ^ 2)) ^ k := fun n k ↦ by
        have hp1_pos : (0 : ℝ) < (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
        dsimp only [G]
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_div (w ^ (n + 1)) ((n + 1 : ℝ) ^ (2 * k + 1)), abs_neg,
          abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_pow w (n + 1), abs_pow q (2 * k),
          abs_of_pos (pow_pos hp1_pos (2 * k + 1)), abs_of_pos hq0,
          div_pow (q ^ 2) ((n + 1 : ℝ) ^ 2) k, ← pow_mul q 2 k,
          ← pow_mul ((n + 1 : ℝ)) 2 k, pow_add ((n + 1 : ℝ)) (2 * k) 1, pow_one]
        field_simp [(by positivity : ((n : ℝ) + 1) ≠ 0)]
      refine Summable.of_norm
        ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun n ↦ ?_, ?_⟩)
      · have hr1 : q ^ 2 / ((n + 1 : ℝ) ^ 2) < 1 := by
          have hlt : q < (n + 1 : ℝ) := hq1.trans_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
          exact (div_lt_one (by positivity)).mpr (pow_lt_pow_left₀ hlt hq0.le (by decide))
        exact (((summable_geometric_of_lt_one (by positivity) hr1).mul_left
            (2 * |w| ^ (n + 1) / (n + 1 : ℝ)))).congr fun k ↦ (hterm_norm n k).symm
      · have hcongr : ∀ n : ℕ, (∑' k : ℕ, ‖G (n, k)‖) =
            (2 * |w| ^ (n + 1) / (n + 1 : ℝ)) * (1 - q ^ 2 / ((n + 1 : ℝ) ^ 2))⁻¹ := fun n ↦ by
          have hr1 : q ^ 2 / ((n + 1 : ℝ) ^ 2) < 1 := by
            have hlt : q < (n + 1 : ℝ) := hq1.trans_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
            exact (div_lt_one (by positivity)).mpr (pow_lt_pow_left₀ hlt hq0.le (by decide))
          simp_rw [hterm_norm n, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr1]
        simp_rw [hcongr]
        have hgeom_w := ((summable_geometric_of_lt_one (abs_nonneg w) hw_abs).comp_injective
          (add_left_injective 1)).mul_left (2 * (1 - q ^ 2)⁻¹)
        refine hgeom_w.of_nonneg_of_le (fun n ↦ ?_) fun n ↦ ?_
        · have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hq_le : q ^ 2 / ((n + 1 : ℝ) ^ 2) ≤ q ^ 2 :=
            div_le_self (sq_nonneg q) (one_le_pow₀ h1)
          have hq2_lt1 : q ^ 2 < 1 := by nlinarith
          have hsub_nn : 0 ≤ 1 - q ^ 2 / ((n + 1 : ℝ) ^ 2) := by linarith
          positivity
        · have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hq_le : q ^ 2 / ((n + 1 : ℝ) ^ 2) ≤ q ^ 2 :=
            div_le_self (sq_nonneg q) (one_le_pow₀ h1)
          have hq2_lt1 : q ^ 2 < 1 := by nlinarith
          have hsub_ge : 1 - q ^ 2 ≤ 1 - q ^ 2 / ((n + 1 : ℝ) ^ 2) := by linarith
          have hden : 1 - q ^ 2 ≤ (n + 1 : ℝ) * (1 - q ^ 2 / ((n + 1 : ℝ) ^ 2)) :=
            hsub_ge.trans (by nlinarith)
          have hinv_le : ((n + 1 : ℝ) * (1 - q ^ 2 / ((n + 1 : ℝ) ^ 2)))⁻¹ ≤ (1 - q ^ 2)⁻¹ :=
            inv_anti₀ (by linarith [hq2_lt1]) hden
          calc
            (2 * |w| ^ (n + 1) / (n + 1 : ℝ)) * (1 - q ^ 2 / ((n + 1 : ℝ) ^ 2))⁻¹
              = (2 * |w| ^ (n + 1)) * ((n + 1 : ℝ) * (1 - q ^ 2 / ((n + 1 : ℝ) ^ 2)))⁻¹ := by
                  rw [div_eq_mul_inv, mul_inv]; ring
            _ ≤ (2 * |w| ^ (n + 1)) * (1 - q ^ 2)⁻¹ :=
                  mul_le_mul_of_nonneg_left hinv_le (by positivity)
            _ = 2 * (1 - q ^ 2)⁻¹ * ((fun n ↦ |w| ^ n) ∘ fun x ↦ x + 1) n := by
                  dsimp only [Function.comp]; ring
    have hrow_G : ∀ n : ℕ, HasSum (fun k : ℕ ↦ G (n, k))
        (-2 * w ^ (n + 1) / ((n + 1 : ℝ) * (1 - q ^ 2 / ((n + 1 : ℝ) ^ 2)))) := by
      intro n
      have hr0 : 0 ≤ q ^ 2 / ((n + 1 : ℝ) ^ 2) := by positivity
      have hr1 : q ^ 2 / ((n + 1 : ℝ) ^ 2) < 1 := by
        have hlt : q < (n + 1 : ℝ) := hq1.trans_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
        exact (div_lt_one (by positivity)).mpr (pow_lt_pow_left₀ hlt hq0.le (by decide))
      refine ((hasSum_geometric_of_lt_one hr0 hr1).mul_left
        (-2 * w ^ (n + 1) / (n + 1 : ℝ))).congr_fun
        (fun k ↦ by
          change -2 * (w ^ (n + 1) / ((n + 1 : ℝ) ^ (2 * k + 1))) * q ^ (2 * k) =
            (-2 * w ^ (n + 1) / (n + 1 : ℝ)) * (q ^ 2 / ((n + 1 : ℝ) ^ 2)) ^ k
          rw [div_pow (q ^ 2) ((n + 1 : ℝ) ^ 2) k, ← pow_mul q 2 k,
            ← pow_mul ((n + 1 : ℝ)) 2 k, pow_add ((n + 1 : ℝ)) (2 * k) 1, pow_one]
          field_simp [(by positivity : ((n : ℝ) + 1) ≠ 0)])
        |>.trans_eq ?_
      rw [← div_eq_mul_inv, div_div]
    have hcol_G : ∀ k : ℕ, HasSum (fun n : ℕ ↦ G (n, k))
        ((-2 * MultipleZeta.polylog (2 * k + 1) w) * q ^ (2 * k)) := fun k ↦
      ((MultipleZeta.hasSum_polylog (2 * k + 1) hw_abs).mul_left (-2)).mul_right (q ^ (2 * k))
    have hcomm := Summable.tsum_comm' hG_sum (fun n ↦ (hrow_G n).summable)
      (fun k ↦ (hcol_G k).summable)
    have htot_G : (∑' n : ℕ, ∑' k : ℕ, G (n, k)) =
        ∑' n : ℕ, -2 * w ^ (n + 1) / ((n + 1 : ℝ) * (1 - q ^ 2 / ((n + 1 : ℝ) ^ 2))) :=
      tsum_congr fun n ↦ (hrow_G n).tsum_eq
    have hcol_summable : Summable (fun k : ℕ ↦ ∑' n : ℕ, G (n, k)) := by
      have hgeom_q :=
        (summable_geometric_of_lt_one (sq_nonneg q) (by nlinarith : q ^ 2 < 1)).mul_left
          (∑' n : ℕ, 2 * |w| ^ (n + 1))
      refine Summable.of_norm (hgeom_q.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
      refine (norm_tsum_le_tsum_norm (hcol_G k).summable.norm).trans ?_
      rw [← tsum_mul_right]
      refine Summable.tsum_le_tsum (fun n ↦ ?_) (hcol_G k).summable.norm
        (((summable_geometric_of_lt_one (abs_nonneg w) hw_abs).comp_injective
          (add_left_injective 1)).mul_left 2 |>.mul_right _)
      have hp1_pos : (0 : ℝ) < (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      dsimp only [G]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_neg, abs_of_pos zero_lt_two, abs_pow,
        abs_of_pos (pow_pos hp1_pos (2 * k + 1)), abs_of_pos (pow_pos hq0 (2 * k)), pow_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (div_le_self (pow_nonneg (abs_nonneg w) _)
          (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))) zero_le_two)
        (pow_nonneg (sq_nonneg q) k)
    have hsum_k : HasSum (fun k : ℕ ↦ ∑' n : ℕ, G (n, k))
        (∑' n : ℕ, -2 * w ^ (n + 1) / ((n + 1 : ℝ) * (1 - q ^ 2 / ((n + 1 : ℝ) ^ 2)))) := by
      convert hcol_summable.hasSum using 1
      exact (hcomm.trans htot_G).symm
    exact hsum_k.congr_fun fun k ↦ (hcol_G k).tsum_eq.symm

/-- **Theorem 2.4 (`\label{thm-Apery-zeta-para-MPL}`, endpoint `(r, z) = (0, 0)`)**:
$$\sum_{n=1}^\infty \frac{\binom{2n}{n}}{n 4^n} = 2\ln 2.$$ -/
theorem theorem_2_4_zero_left :
    (∑' n : ℕ, Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) = 2 * Real.log 2 := by
  have hcont_lhs : ContinuousOn (fun z : ℝ ↦ ∑' n : ℕ,
      (Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) * (1 - z) ^ (n + 1))
      (Set.Icc 0 1) := by
    refine continuousOn_tsum (fun n ↦ ?_) summable_centralBinomHalf_div (fun n z hz ↦ ?_)
    · exact (continuous_const.mul ((continuous_const.sub continuous_id).pow (n + 1))).continuousOn
    · rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (div_nonneg (Real.centralBinomHalf_pos _).le (Nat.cast_nonneg _)),
        abs_pow, abs_of_nonneg (by linarith [hz.2] : 0 ≤ 1 - z)]
      exact mul_le_of_le_one_right
        (div_nonneg (Real.centralBinomHalf_pos _).le (Nat.cast_nonneg _))
        (pow_le_one₀ (by linarith [hz.2]) (by linarith [hz.1]))
  have hlim_lhs : Filter.Tendsto
      (fun z : ℝ ↦ ∑' n : ℕ,
        (Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) *
          MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate 0 2) * (1 - z) ^ (n + 1))
      (𝓝[>] 0)
      (𝓝 (∑' n : ℕ, Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ))) := by
    have h0 := (hcont_lhs.continuousWithinAt
      (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)).tendsto.mono_left
      (nhdsWithin_le_of_mem (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))
        |>.trans (nhdsWithin_mono 0 fun z hz ↦ ⟨le_of_lt hz.1, hz.2.le⟩))
    simpa only [List.replicate_zero, MultipleZeta.unsignedHarmonicStar_nil, mul_one,
      sub_zero, one_pow] using h0
  have hlim_rhs : Filter.Tendsto
      (fun z : ℝ ↦
        -2 * MultipleZeta.polylog (2 * 0 + 1) ((Real.sqrt z - 1) / (Real.sqrt z + 1)))
      (𝓝[>] 0) (𝓝 (2 * Real.log 2)) := by
    have hcont :
        ContinuousAt (fun z : ℝ ↦ 2 * Real.log (2 / (Real.sqrt z + 1))) 0 := by
      refine ContinuousAt.mul continuousAt_const (Real.continuousAt_log ?_ |>.comp
        (continuousAt_const.div (Real.continuous_sqrt.continuousAt.add continuousAt_const)
          (by positivity)))
      norm_num
    have hev_rhs : (fun z : ℝ ↦ 2 * Real.log (2 / (Real.sqrt z + 1))) =ᶠ[𝓝[>] 0]
        (fun z : ℝ ↦
          -2 * MultipleZeta.polylog (2 * 0 + 1) ((Real.sqrt z - 1) / (Real.sqrt z + 1))) := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with z hz
      set s : ℝ := Real.sqrt z
      have hs0 : 0 < s := Real.sqrt_pos.mpr hz.1
      have hssq : s ^ 2 = z := Real.sq_sqrt hz.1.le
      have hs1 : s < 1 := by nlinarith [hz.2, sq_nonneg s]
      set w : ℝ := (s - 1) / (s + 1)
      have hw_abs : |w| < 1 := abs_lt.mpr
        ⟨by dsimp only [w]; rw [lt_div_iff₀ (by linarith)]; linarith,
         (div_neg_of_neg_of_pos (by linarith) (by linarith)).trans zero_lt_one⟩
      have hpl : MultipleZeta.polylog 1 w = -Real.log (1 - w) := by
        exact ((MultipleZeta.hasSum_polylog 1 hw_abs).congr_fun fun n ↦ by simp).unique
          (Real.hasSum_pow_div_log_of_abs_lt_one hw_abs)
      have h1mw : 1 - w = 2 / (s + 1) := by
        dsimp only [w]; field_simp [(by linarith : s + 1 ≠ 0)]; ring
      simp only [Nat.mul_zero, Nat.zero_add, hpl, h1mw]; ring
    simpa using hcont.continuousWithinAt.tendsto.congr' hev_rhs
  have hev_eq : (fun z : ℝ ↦ ∑' n : ℕ,
        (Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) *
          MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate 0 2) *
            (1 - z) ^ (n + 1)) =ᶠ[𝓝[>] 0]
      (fun z : ℝ ↦
        -2 * MultipleZeta.polylog (2 * 0 + 1) ((Real.sqrt z - 1) / (Real.sqrt z + 1))) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with z hz
    exact theorem_2_4 0 hz.1 hz.2.le
  exact tendsto_nhds_unique (hlim_lhs.congr' hev_eq) hlim_rhs

/-- **Theorem 2.4 (`\label{thm-Apery-zeta-para-MPL}`, closed interval `[0, 1]` for $r \ge 1$)**:
for every positive integer $r \ge 1$ and every $z \in [0, 1]$,
$$\sum_{n=1}^\infty \frac{\binom{2n}{n}}{n 4^n} \zeta_n^\star(\{2\}_r)(1 - z)^n =
  -2\mathrm{Li}_{2r+1}\!\left(\frac{\sqrt{z} - 1}{\sqrt{z} + 1}\right).$$ -/
theorem theorem_2_4_of_one_le {r : ℕ} (hr : 1 ≤ r) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (∑' n : ℕ,
      (Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) *
        MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 2) * (1 - z) ^ (n + 1)) =
      -2 * MultipleZeta.polylog (2 * r + 1) ((Real.sqrt z - 1) / (Real.sqrt z + 1)) := by
  rcases eq_or_lt_of_le hz0 with rfl | hz_pos
  · simp only [sub_zero, one_pow, mul_one, Real.sqrt_zero, zero_sub, zero_add, neg_div,
      div_self one_ne_zero]
    rw [theorem_2_2 hr]
    let si := MultipleZeta.SignedIndex.ofNeg (by omega : 1 ≤ 2 * r + 1)
    let e : {k : Fin 1 → ℕ // StrictAnti k} ≃ ℕ :=
      { toFun := fun k ↦ k.1 0
        invFun := fun n ↦ ⟨fun _ ↦ n, fun i j hij ↦
          (lt_irrefl (0 : Fin 1) (by rwa [Fin.eq_zero i, Fin.eq_zero j] at hij)).elim⟩
        left_inv := fun k ↦ Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i])
        right_inv := fun _ ↦ rfl }
    have hpoly_euler : MultipleZeta.polylog (2 * r + 1) (-1) = MultipleZeta.eulerSum [si] := by
      rw [MultipleZeta.polylog_def,
        MultipleZeta.eulerSum_eq_tsum (by simp [si]; omega), ← e.tsum_eq]
      refine tsum_congr fun n ↦ ?_
      simp [e, si, MultipleZeta.eulerSumTerm_def]
    have hzeta := congrArg Complex.re
      (MultipleZeta.eulerSum_neg_eq_riemannZeta (by omega : 2 ≤ 2 * r + 1))
    have hpow_c : (2 : ℂ) ^ (1 - ((2 * r + 1 : ℕ) : ℤ)) =
        (((4 : ℝ)⁻¹ ^ r : ℝ) : ℂ) := by
      have hexp : 1 - ((2 * r + 1 : ℕ) : ℤ) = -((2 * r : ℕ) : ℤ) := by push_cast; ring
      rw [hexp, zpow_neg, zpow_natCast, pow_mul (2 : ℂ) 2 r,
        show (2 : ℂ) ^ 2 = ((4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_pow,
        ← Complex.ofReal_inv, inv_pow]
    rw [hpow_c, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.re_ofReal_mul] at hzeta
    change MultipleZeta.eulerSum [si] =
      ((4 : ℝ)⁻¹ ^ r - 1) * (riemannZeta ((2 * r + 1 : ℕ) : ℂ)).re at hzeta
    rw [hpoly_euler, hzeta]
    ring
  · exact theorem_2_4 r hz_pos hz1

end ParametricPolylogarithm

end Papers.arxiv_2510_09052

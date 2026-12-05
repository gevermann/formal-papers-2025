module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elías Moreno, J. J. Serrano-Pérez, F.
   Torres-Ruiz, "Consistency of Bayes factors for linear models", arXiv:2505.11705 (v1),
   https://arxiv.org/abs/2505.11705, DOI: https://doi.org/10.1007/s13398-024-01685-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11705.DeterministicLaplace

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sublinear Deterministic Bayes-Factor Bounds (`0 < b ≤ 1`)

Deterministic upper and lower bounds in the sublinear ($b < 1$) and null-scale ($1 - b = O(p/n)$
or $O(1/n)$) regimes for all Bayes factors (proved under standard Lean axioms) for
`arXiv:2505.11705v1`.

## Main declarations

- **Liang hyper-$g/n$ null bounds**: `bayesFactorLiang_one_le`,
  `bayesFactorLiang_le_exp_div_sqrt`, and `bayesFactorLiang_le_exp_growing_p`.
- **Robust class $\mathcal{R}$, `LiangUnscaled`, and `CG`**: `robustNullBaseline`,
  `robustNullBaseline_pos`, `robustNullBaseline_le_bayesFactorRobust`,
  `bayesFactorRobust_le_rpow_mul_baseline`, `inv_add_one_le_bayesFactorLiangUnscaled`,
  `bayesFactorLiangUnscaled_le_rpow_div`, `two_div_add_two_le_bayesFactorCG`, and
  `bayesFactorCG_le_rpow_mul`.
- **Null-scale upper bounds and alternative-scale lower bounds**: `bayesFactor*_le_of_nullScale`
  and `bayesFactor*_ge_of_b_le` for `FS`, `IPH`, `IP`, `Bayarri`, `ZS`, and `Liang`.

## Source correspondence

From `Consistency_of_Bayes_factors_for_linear_models.tex`
(`arXiv:2505.11705v1`): Section 3.3.3 and Section 4.1 (`\label{asymptoticLRM0b0}`, Corollary 1,
and Appendix A.2 `\label{secA2}`).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti
open scoped Topology

namespace Papers.arxiv_2505_11705

/-! ### Section 3: Sublinear Deterministic Bounds (`0 < b ≤ 1`) -/

section SublinearBounds

private lemma rpow_neg_half_sub_one_le_exp {n : ℕ} {b C : ℝ} (hn : 1 ≤ n) (hb₀ : 0 < b)
    (hC : ((n : ℝ) - 1) * (1 - b) / (2 * b) ≤ C) :
    b ^ (-(((n : ℝ) - 1) / 2)) ≤ Real.exp C := by
  have hexp_nn : 0 ≤ ((n : ℝ) - 1) / 2 := by linarith [(Nat.one_le_cast (α := ℝ)).mpr hn]
  have hinv : b⁻¹ ≤ Real.exp ((1 - b) / b) := by
    simpa [show (1 - b) / b + 1 = b⁻¹ by field_simp [hb₀.ne']; ring] using
      Real.add_one_le_exp ((1 - b) / b)
  calc b ^ (-(((n : ℝ) - 1) / 2)) = (b⁻¹) ^ (((n : ℝ) - 1) / 2) := by
        rw [Real.rpow_neg hb₀.le, ← Real.inv_rpow hb₀.le]
    _ ≤ (Real.exp ((1 - b) / b)) ^ (((n : ℝ) - 1) / 2) :=
        Real.rpow_le_rpow (inv_nonneg.mpr hb₀.le) hinv hexp_nn
    _ = Real.exp (((n : ℝ) - 1) * (1 - b) / (2 * b)) := by rw [← Real.exp_mul]; congr 1; ring
    _ ≤ Real.exp C := Real.exp_le_exp.mpr hC

private lemma rpow_neg_half_sub_one_mul_rpow_le_exp {n p : ℕ} {b K A : ℝ} (hn : 1 ≤ n)
    (hb₀ : 1 / 2 ≤ b) (hb₁ : b ≤ 1) (hA : 0 < A) (hK : ((n : ℝ) - 1) * (1 - b) ≤ K * (p : ℝ)) :
    b ^ (-(((n : ℝ) - 1) / 2)) * A ^ (-((p : ℝ) / 2)) ≤ (Real.exp K / Real.sqrt A) ^ p := by
  have hnum_nn : 0 ≤ ((n : ℝ) - 1) * (1 - b) :=
    mul_nonneg (by linarith [(Nat.one_le_cast (α := ℝ)).mpr hn]) (by linarith)
  have hb_exp : b ^ (-(((n : ℝ) - 1) / 2)) ≤ Real.exp (K * (p : ℝ)) :=
    rpow_neg_half_sub_one_le_exp hn (by linarith) ((div_le_self hnum_nn (by linarith)).trans hK)
  have hrhs : (Real.exp K / Real.sqrt A) ^ p = Real.exp (K * (p : ℝ)) * A ^ (-((p : ℝ) / 2)) := by
    rw [div_pow, ← Real.exp_nat_mul, mul_comm (p : ℝ) K, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast _ p, ← Real.rpow_mul hA.le, div_eq_mul_inv, ← Real.rpow_neg hA.le]
    congr 2; ring
  rw [hrhs]; exact mul_le_mul_of_nonneg_right hb_exp (by positivity)

private lemma integrableOn_bayesFactorIP_gPriorKernel {n p : ℕ} {b : ℝ} (hn : 1 ≤ n)
    (hb : 0 < b) :
    IntegrableOn
      (fun φ : ℝ ↦ gPriorKernel n p b ((n : ℝ) / ((p : ℝ) + 2) / Real.sin φ ^ 2))
      (Set.Ioc 0 (Real.pi / 2)) := by
  have horig := ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp
    (intervalIntegrable_bayesFactorIP (p := p) hn hb)).const_mul (((p : ℝ) + 2) ^ ((p : ℝ) / 2))
  exact IntegrableOn.congr_fun horig (fun φ hφ ↦ bayesFactorIP_integrand_eq_gPriorKernel hb.le
    (Real.sin_pos_of_pos_of_lt_pi hφ.1 (lt_of_le_of_lt hφ.2 (by linarith [Real.pi_pos]))))
    measurableSet_Ioc

/-- Uniform null-point upper bound `bayesFactorLiang n p 1 ≤ 2 / √n` for `1 ≤ n` and `1 ≤ p`. -/
theorem bayesFactorLiang_one_le {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    bayesFactorLiang n p 1 ≤ 2 / Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
  have hint_full := integrableOn_bayesFactorLiang (p := p) hn zero_lt_one
  have hint_Ioc := hint_full.mono_set (Set.Ioc_subset_Ioi_self : Set.Ioc 0 (n : ℝ) ⊆ Set.Ioi 0)
  have hint_Ioi := hint_full.mono_set (Set.Ioi_subset_Ioi hn_pos.le)
  have hsplit : ∫ g in Set.Ioi (0 : ℝ),
        gPriorKernel n p 1 g * (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ) =
      (∫ g in Set.Ioc 0 (n : ℝ), gPriorKernel n p 1 g * (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ)) +
      (∫ g in Set.Ioi (n : ℝ), gPriorKernel n p 1 g * (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hn_pos.le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_Ioc hint_Ioi]
  have hIoc_le : ∫ g in Set.Ioc 0 (n : ℝ),
        gPriorKernel n p 1 g * (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have hdom : IntegrableOn (fun g : ℝ ↦ (1 + g) ^ (-1 / 2 : ℝ)) (Set.Ioc 0 (n : ℝ)) :=
      ((continuous_const.add continuous_id).continuousOn.rpow_const fun g hg ↦
        Or.inl (by dsimp; linarith [hg.1])).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hmono : ∫ g in Set.Ioc 0 (n : ℝ),
          gPriorKernel n p 1 g * (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ) ≤
        ∫ g in Set.Ioc 0 (n : ℝ), (1 + g) ^ (-1 / 2 : ℝ) := by
      refine setIntegral_mono_on hint_Ioc hdom measurableSet_Ioc fun g hg ↦ ?_
      have hk := gPriorKernel_le_rpow_inv (p := p) hn zero_lt_one le_rfl hg.1.le
      rw [Real.one_rpow, one_mul] at hk
      have hk' := hk.trans (Real.rpow_le_rpow_of_exponent_le (by linarith [hg.1])
        (by linarith [hp1] : -((p : ℝ) / 2) ≤ (-1 / 2 : ℝ)))
      have hgn : (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [div_nonneg hg.1.le hn_pos.le])
          (by norm_num)
      exact (mul_le_of_le_one_right (gPriorKernel_pos zero_lt_one hg.1.le).le hgn).trans hk'
    have hd : ∀ x ∈ Set.uIcc 0 (n : ℝ),
        HasDerivAt (fun t : ℝ ↦ 2 * (1 + t) ^ (1 / 2 : ℝ)) ((1 + x) ^ (-1 / 2 : ℝ)) x := fun x hx ↦
      (((hasDerivAt_id' x).const_add (1 : ℝ)).rpow_const (p := 1 / 2)
        (Or.inl (by linarith [(Set.uIcc_of_le hn_pos.le ▸ hx).1]))).const_mul 2 |>.congr_deriv
        (by rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]; ring)
    have hint_val : ∫ g in Set.Ioc 0 (n : ℝ), (1 + g) ^ (-1 / 2 : ℝ) =
        2 * Real.sqrt (1 + (n : ℝ)) - 2 := by
      rw [← intervalIntegral.integral_of_le hn_pos.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          hd ((intervalIntegrable_iff_integrableOn_Ioc_of_le hn_pos.le).mpr hdom),
        Real.sqrt_eq_rpow]
      norm_num
    have hsq : Real.sqrt (1 + (n : ℝ)) ≤ Real.sqrt (n : ℝ) + 1 :=
      Real.sqrt_le_iff.mpr
        ⟨by positivity, by nlinarith [Real.sq_sqrt hn_pos.le, Real.sqrt_nonneg n]⟩
    exact hmono.trans (by linarith [hint_val, hsq])
  have hIoi_le : ∫ g in Set.Ioi (n : ℝ),
        gPriorKernel n p 1 g * (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h0 := integrableOn_one_add_rpow_neg_three_halves (by norm_num : (-1 : ℝ) < 0)
    have hscale_int : IntegrableOn (fun g : ℝ ↦ (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ)) (Set.Ioi 0) := by
      simpa [div_eq_inv_mul] using (integrableOn_Ioi_comp_mul_left_iff
        (fun u : ℝ ↦ (1 + u) ^ (-3 / 2 : ℝ)) 0 (inv_pos.mpr hn_pos)).mpr (by simpa using h0)
    have hmono : ∫ g in Set.Ioi (n : ℝ),
          gPriorKernel n p 1 g * (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ) ≤
        (n : ℝ) ^ (-1 / 2 : ℝ) * ∫ g in Set.Ioi (n : ℝ), (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint_Ioi
        ((hscale_int.mono_set (Set.Ioi_subset_Ioi hn_pos.le)).const_mul _) measurableSet_Ioi
        fun g hg ↦ ?_
      have hgn : (n : ℝ) < g := mem_Ioi.mp hg
      have hk : gPriorKernel n p 1 g ≤ (n : ℝ) ^ (-1 / 2 : ℝ) := by
        have h1 := gPriorKernel_le_rpow_inv (p := p) hn zero_lt_one le_rfl (lt_trans hn_pos hgn).le
        rw [Real.one_rpow, one_mul] at h1
        exact h1.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by linarith [hp1] : -((p : ℝ) / 2) ≤ (-1 / 2 : ℝ))).trans
          (Real.rpow_le_rpow_of_nonpos hn_pos (by linarith : (n : ℝ) ≤ 1 + g) (by norm_num)))
      have hgn_nn : 0 ≤ 1 + g / (n : ℝ) := by
        have hg0 : 0 < g := hn_pos.trans hgn; positivity
      exact mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hgn_nn _)
    have hsub : ∫ g in Set.Ioi (n : ℝ), (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ) ≤
        ∫ g in Set.Ioi (0 : ℝ), (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ) := by
      refine setIntegral_mono_set hscale_int ?_ (Set.Ioi_subset_Ioi hn_pos.le).eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with g hg
      have hg0 : 0 < g := mem_Ioi.mp hg; exact Real.rpow_nonneg (by positivity) _
    have hcomp := integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ (1 + u) ^ (-3 / 2 : ℝ)) 0 (inv_pos.mpr hn_pos)
    rw [mul_zero, smul_eq_mul, inv_inv, show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num,
      integral_Ioi_one_add_rpow_neg (by norm_num : (1 : ℝ) < 3 / 2)] at hcomp
    have h0_val : ∫ g in Set.Ioi (0 : ℝ), (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ) = 2 * (n : ℝ) := by
      rw [← setIntegral_congr_fun measurableSet_Ioi fun g _ ↦ by rw [div_eq_inv_mul]]
      calc ∫ g in Set.Ioi (0 : ℝ), (1 + (n : ℝ)⁻¹ * g) ^ (-3 / 2 : ℝ)
          = (n : ℝ) * ((n : ℝ)⁻¹ *
              ∫ g in Set.Ioi (0 : ℝ), (1 + (n : ℝ)⁻¹ * g) ^ (-3 / 2 : ℝ)) := by
              rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
        _ = (n : ℝ) * 2 := by
            rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num, hcomp, ← mul_assoc,
              mul_inv_cancel₀ hn_pos.ne', one_mul]; norm_num
        _ = 2 * (n : ℝ) := mul_comm _ _
    have hcalc : (n : ℝ) ^ (-1 / 2 : ℝ) * (2 * (n : ℝ)) = 2 * Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow, mul_left_comm]; congr 1
      conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]; norm_num
    exact hmono.trans ((mul_le_mul_of_nonneg_left (hsub.trans_eq h0_val) (by positivity)).trans_eq
      hcalc)
  rw [bayesFactorLiang_def, hsplit]
  calc 1 / (2 * (n : ℝ)) * ((∫ g in Set.Ioc 0 (n : ℝ), _) + ∫ g in Set.Ioi (n : ℝ), _)
      ≤ 1 / (2 * (n : ℝ)) * (2 * Real.sqrt (n : ℝ) + 2 * Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hIoc_le hIoi_le) (by positivity)
    _ = 2 / Real.sqrt (n : ℝ) := by
        rw [← two_mul, show 1 / (2 * (n : ℝ)) * (2 * (2 * Real.sqrt (n : ℝ))) =
          2 * Real.sqrt (n : ℝ) / (n : ℝ) by ring, div_eq_div_iff hn_pos.ne'
          (Real.sqrt_ne_zero'.mpr hn_pos), mul_assoc, Real.mul_self_sqrt hn_pos.le]

/-- Fixed-`p` null-scale upper bound for `bayesFactorLiang n p b`. -/
theorem bayesFactorLiang_le_exp_div_sqrt {n p : ℕ} {b C : ℝ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hb₀ : 0 < b) (hb₁ : b ≤ 1) (hC : ((n : ℝ) - 1) * (1 - b) / (2 * b) ≤ C) :
    bayesFactorLiang n p b ≤ 2 * Real.exp C / Real.sqrt (n : ℝ) := by
  have hle1 : bayesFactorLiang n p b ≤ b ^ (-(((n : ℝ) - 1) / 2)) * bayesFactorLiang n p 1 := by
    rw [bayesFactorLiang_def, bayesFactorLiang_def, mul_left_comm (b ^ _) (1 / (2 * (n : ℝ)))]
    conv_rhs => rw [← integral_const_mul (b ^ (-(((n : ℝ) - 1) / 2)))]
    refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (integrableOn_bayesFactorLiang hn hb₀)
      ((integrableOn_bayesFactorLiang (p := p) hn zero_lt_one).const_mul _) measurableSet_Ioi
      fun g hg ↦ ?_) (by positivity)
    have hg0 : 0 < g := mem_Ioi.mp hg
    have hk := gPriorKernel_le_rpow_inv (p := p) hn hb₀ hb₁ hg0.le
    rw [show (1 + g) ^ (-((p : ℝ) / 2)) = gPriorKernel n p 1 g by
      rw [gPriorKernel_def, mul_one, ← Real.rpow_sub (by linarith)]; congr 1; ring] at hk
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg (by positivity) _)
  exact (hle1.trans (mul_le_mul (rpow_neg_half_sub_one_le_exp hn hb₀ hC)
    (bayesFactorLiang_one_le hn hp) (bayesFactorLiang_pos hn zero_lt_one).le
    (by positivity))).trans_eq (by ring)

private lemma log_add_one_ge_div_sq {g : ℝ} (hg₀ : 0 ≤ g) (hg₃₁ : g ≤ 31) :
    g / (1 + 3 / 4 * g) + (g / (1 + 3 / 4 * g)) ^ 2 / 4 ≤ Real.log (1 + g) := by
  set u : ℝ := g / (1 + 3 / 4 * g)
  have hden_g : 0 < 1 + 3 / 4 * g := by linarith
  have hu₀ : 0 ≤ u := div_nonneg hg₀ hden_g.le
  have hu₁ : u ≤ 124 / 97 := by dsimp [u]; rw [div_le_iff₀ hden_g]; linarith
  set f : ℝ → ℝ := fun t ↦ Real.log (1 + t / 4) - Real.log (1 - 3 / 4 * t) - (t + t ^ 2 / 4)
  have hf_cont : ContinuousOn f (Set.Icc 0 (124 / 97)) :=
    ((ContinuousOn.log (by fun_prop) fun t ht ↦ ne_of_gt (by linarith [ht.1])).sub
      (ContinuousOn.log (by fun_prop) fun t ht ↦ ne_of_gt (by linarith [ht.2]))).sub
      (by fun_prop)
  have hf_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (124 / 97),
      HasDerivAt f (t ^ 2 * (7 + 3 / 2 * t) / ((4 + t) * (4 - 3 * t))) t := fun t ht ↦ by
    have hd1 := (Real.hasDerivAt_log (by linarith [ht.1] : 1 + t / 4 ≠ 0)).comp t
      (by simpa using (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id' t).div_const 4))
    have hd2 := (Real.hasDerivAt_log (by linarith [ht.2] : 1 - 3 / 4 * t ≠ 0)).comp t
      (by simpa using (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).const_mul (3 / 4 : ℝ)))
    have hd3 := (hasDerivAt_id' t).add ((hasDerivAt_pow 2 t).div_const 4)
    refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    have h14 : (1 : ℝ) + t / 4 ≠ 0 := by linarith [ht.1]
    have h34 : (1 : ℝ) - 3 / 4 * t ≠ 0 := by linarith [ht.2]
    have h4t : (4 : ℝ) + t ≠ 0 := by linarith [ht.1]
    have h43 : (4 : ℝ) - 3 * t ≠ 0 := by linarith [ht.2]
    have h43' : (4 : ℝ) - t * 3 ≠ 0 := by linarith [ht.2]
    field_simp [h14, h34, h4t, h43, h43']; ring
  have hmono : MonotoneOn f (Set.Icc 0 (124 / 97)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (124 / 97)) hf_cont
      (by rw [interior_Icc]
          exact fun t ht ↦ (hf_deriv t ht).differentiableAt.differentiableWithinAt)
      (by rw [interior_Icc]; intro t ht; rw [(hf_deriv t ht).deriv]
          exact div_nonneg (mul_nonneg (sq_nonneg t) (by linarith [ht.1]))
            (mul_nonneg (by linarith [ht.1]) (by linarith [ht.2])))
  have hfu : 0 ≤ f u :=
    (by dsimp [f]; simp : f 0 = 0) ▸ hmono ⟨le_rfl, by norm_num⟩ ⟨hu₀, hu₁⟩ hu₀
  have h2u : 0 < 1 - 3 / 4 * u := by linarith
  have hlog_eq : Real.log (1 + g) = Real.log (1 + u / 4) - Real.log (1 - 3 / 4 * u) := by
    rw [← Real.log_div (by linarith) h2u.ne']; congr 1; dsimp [u]; field_simp [hden_g.ne', h2u.ne']
    ring
  dsimp [f] at hfu; linarith

/-- Growing-`p` sublinear null upper bound for `bayesFactorLiang n p b`. -/
theorem bayesFactorLiang_le_exp_growing_p {n p : ℕ} {b η : ℝ} (hn : 1 ≤ n) (hp : 14 ≤ p)
    (hb₀ : 3 / 4 ≤ b) (hb₁ : b ≤ 1) (hη₁ : η ≤ 1)
    (hnb : ((n : ℝ) - 1) * (1 - b) ≤ (1 + η) * (p : ℝ)) :
    bayesFactorLiang n p b ≤ (31 * Real.exp ((p : ℝ) / 2 * η ^ 2) + 2) / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_pos : 0 < b := by linarith
  have hn1 : 0 ≤ ((n : ℝ) - 1) / 2 := by linarith [(Nat.one_le_cast (α := ℝ)).mpr hn]
  have hint_full := integrableOn_bayesFactorLiang (p := p) hn hb_pos
  have hint_Ioc := hint_full.mono_set (Set.Ioc_subset_Ioi_self : Set.Ioc (0 : ℝ) 31 ⊆ Set.Ioi 0)
  have hint_Ioi := hint_full.mono_set (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 31))
  have hsplit : ∫ g in Set.Ioi (0 : ℝ),
        gPriorKernel n p b g * (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ) =
      (∫ g in Set.Ioc (0 : ℝ) 31,
        gPriorKernel n p b g * (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ)) +
      (∫ g in Set.Ioi (31 : ℝ),
        gPriorKernel n p b g * (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 31),
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_Ioc hint_Ioi]
  have hker_ratio : ∀ {g : ℝ}, 0 ≤ g →
      ((1 + g) / (1 + g * b)) ^ (((n : ℝ) - 1) / 2) ≤
        Real.exp (((p : ℝ) / 2) * (1 + η) * (g / (1 + 3 / 4 * g))) := fun {g} hg ↦ by
    have h1gb : 0 < 1 + g * b := by nlinarith
    have h13g : 0 < 1 + 3 / 4 * g := by linarith
    have hratio : (1 + g) / (1 + g * b) ≤ Real.exp ((1 - b) * (g / (1 + 3 / 4 * g))) := by
      have h1 : (1 + g) / (1 + g * b) = 1 + g * (1 - b) / (1 + g * b) := by
        field_simp [h1gb.ne']; ring
      have h2 : g * (1 - b) / (1 + g * b) ≤ (1 - b) * (g / (1 + 3 / 4 * g)) := by
        rw [mul_comm g (1 - b), ← mul_div_assoc]
        exact div_le_div_of_nonneg_left (by nlinarith) h13g (by nlinarith)
      exact h1.symm ▸ (by linarith [Real.add_one_le_exp ((1 - b) * (g / (1 + 3 / 4 * g)))])
    calc ((1 + g) / (1 + g * b)) ^ (((n : ℝ) - 1) / 2)
        ≤ Real.exp ((1 - b) * (g / (1 + 3 / 4 * g))) ^ (((n : ℝ) - 1) / 2) :=
          Real.rpow_le_rpow (div_nonneg (by linarith) h1gb.le) hratio hn1
      _ = Real.exp ((((n : ℝ) - 1) * (1 - b) / 2) * (g / (1 + 3 / 4 * g))) := by
          rw [← Real.exp_mul]; congr 1; ring
      _ ≤ Real.exp (((p : ℝ) / 2) * (1 + η) * (g / (1 + 3 / 4 * g))) :=
          Real.exp_le_exp.mpr (by nlinarith [hnb, div_nonneg hg h13g.le])
  have hker_split : ∀ {g : ℝ}, 0 ≤ g → gPriorKernel n p b g =
      (1 + g) ^ (-((p : ℝ) / 2)) * ((1 + g) / (1 + g * b)) ^ (((n : ℝ) - 1) / 2) := fun {g} hg ↦ by
    have h1g : 0 < 1 + g := by linarith
    rw [gPriorKernel_def, Real.div_rpow h1g.le (by nlinarith : 0 ≤ 1 + g * b), ← mul_div_assoc,
      ← Real.rpow_add h1g]; congr 2; ring
  have hIoc_le : ∫ g in Set.Ioc (0 : ℝ) 31,
        gPriorKernel n p b g * (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ) ≤
      (31 - 0) * Real.exp ((p : ℝ) / 2 * η ^ 2) := by
    refine setIntegral_Ioc_le_const (by norm_num) hint_Ioc fun g hg ↦ ?_
    have hg0 : 0 ≤ g := hg.1.le; set u := g / (1 + 3 / 4 * g)
    have hpow : (1 + g) ^ (-((p : ℝ) / 2)) ≤ Real.exp (-((p : ℝ) / 2) * (u + u ^ 2 / 4)) := by
      rw [Real.rpow_def_of_pos (by linarith), Real.exp_le_exp]
      nlinarith [log_add_one_ge_div_sq hg0 hg.2, Nat.cast_nonneg (α := ℝ) p]
    have hker : gPriorKernel n p b g ≤ Real.exp ((p : ℝ) / 2 * η ^ 2) := by
      rw [hker_split hg0]
      calc (1 + g) ^ (-((p : ℝ) / 2)) * ((1 + g) / (1 + g * b)) ^ (((n : ℝ) - 1) / 2)
          ≤ Real.exp (-((p : ℝ) / 2) * (u + u ^ 2 / 4)) *
              Real.exp (((p : ℝ) / 2) * (1 + η) * u) :=
            mul_le_mul hpow (hker_ratio hg0) (by positivity) (by positivity)
        _ = Real.exp ((p : ℝ) / 2 * (η * u - u ^ 2 / 4)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((p : ℝ) / 2 * η ^ 2) := Real.exp_le_exp.mpr
            (by nlinarith [sq_nonneg (u / 2 - η), Nat.cast_nonneg (α := ℝ) p])
    have hgn : (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [div_nonneg hg0 hn_pos.le]) (by norm_num)
    exact (mul_le_of_le_one_right (gPriorKernel_pos hb_pos hg0).le hgn).trans hker
  have hIoi_le : ∫ g in Set.Ioi (31 : ℝ),
        gPriorKernel n p b g * (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ) ≤ 2 := by
    have h0_int := integrableOn_one_add_rpow_neg_three_halves (by norm_num : (-1 : ℝ) < 0)
    have hmono : ∫ g in Set.Ioi (31 : ℝ),
          gPriorKernel n p b g * (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ) ≤
        ∫ g in Set.Ioi (31 : ℝ), (1 + g) ^ (-3 / 2 : ℝ) := by
      refine setIntegral_mono_on hint_Ioi (h0_int.mono_set (Set.Ioi_subset_Ioi (by norm_num)))
        measurableSet_Ioi fun g hg ↦ ?_
      have hg31 : (31 : ℝ) < g := mem_Ioi.mp hg
      have hg0 : 0 ≤ g := by linarith
      have h1g : 0 < 1 + g := by linarith
      have hp14 : (14 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have hu43 : g / (1 + 3 / 4 * g) ≤ 4 / 3 := by rw [div_le_iff₀ (by linarith)]; linarith
      have hratio_le : ((1 + g) / (1 + g * b)) ^ (((n : ℝ) - 1) / 2) ≤
          Real.exp (((p : ℝ) / 2) * (8 / 3)) := by
        refine (hker_ratio hg0).trans (Real.exp_le_exp.mpr ?_)
        nlinarith [mul_le_mul (by linarith : 1 + η ≤ 2) hu43 (div_nonneg hg0 (by linarith))
          (by norm_num), Nat.cast_nonneg (α := ℝ) p]
      have hlog32 : (17 / 5 : ℝ) < Real.log 32 := by
        rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]
        push_cast; linarith [Real.log_two_gt_d9]
      have hp_split : (1 + g) ^ (-((p : ℝ) / 2)) =
          (1 + g) ^ (-3 / 2 : ℝ) * (1 + g) ^ (-(((p : ℝ) - 3) / 2)) := by
        rw [← Real.rpow_add h1g]; congr 1; ring
      have hp_tail : (1 + g) ^ (-(((p : ℝ) - 3) / 2)) ≤
          Real.exp (-(((p : ℝ) - 3) / 2) * (17 / 5)) := by
        refine (Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 32)
          (by linarith : (32 : ℝ) ≤ 1 + g) (by linarith)).trans ?_
        rw [Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]; nlinarith
      have hker : gPriorKernel n p b g ≤ (1 + g) ^ (-3 / 2 : ℝ) := by
        rw [hker_split hg0, hp_split, mul_assoc]
        refine mul_le_of_le_one_right (Real.rpow_nonneg h1g.le _) ?_
        calc (1 + g) ^ (-(((p : ℝ) - 3) / 2)) * ((1 + g) / (1 + g * b)) ^ (((n : ℝ) - 1) / 2)
            ≤ Real.exp (-(((p : ℝ) - 3) / 2) * (17 / 5)) * Real.exp (((p : ℝ) / 2) * (8 / 3)) :=
              mul_le_mul hp_tail hratio_le (by positivity) (by positivity)
          _ = Real.exp ((153 - 11 * (p : ℝ)) / 30) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hgn : (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [div_nonneg hg0 hn_pos.le]) (by norm_num)
      exact (mul_le_of_le_one_right (gPriorKernel_pos hb_pos hg0).le hgn).trans hker
    have htail : ∫ g in Set.Ioi (31 : ℝ), (1 + g) ^ (-3 / 2 : ℝ) ≤
        ∫ g in Set.Ioi (0 : ℝ), (1 + g) ^ (-3 / 2 : ℝ) := by
      refine setIntegral_mono_set h0_int ?_
        (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 31)).eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with g hg
      exact Real.rpow_nonneg (by linarith [mem_Ioi.mp hg]) _
    have hval0 : ∫ g in Set.Ioi (0 : ℝ), (1 + g) ^ (-3 / 2 : ℝ) = 2 := by
      rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num]
      simpa [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] using
        integral_Ioi_one_add_rpow_neg (by norm_num : (1 : ℝ) < 3 / 2)
    exact hmono.trans (htail.trans_eq hval0)
  rw [bayesFactorLiang_def, hsplit]
  calc 1 / (2 * (n : ℝ)) * ((∫ g in Set.Ioc (0 : ℝ) 31, _) + ∫ g in Set.Ioi (31 : ℝ), _)
      ≤ 1 / (2 * (n : ℝ)) * (31 * Real.exp ((p : ℝ) / 2 * η ^ 2) + 2) :=
        mul_le_mul_of_nonneg_left (add_le_add (by linarith [hIoc_le]) hIoi_le) (by positivity)
    _ = (31 * Real.exp ((p : ℝ) / 2 * η ^ 2) + 2) / (2 * (n : ℝ)) := by ring

section RobustClassR

/-- Positive null-limit baseline `a * d ^ a * ∫_0^∞ (1 + g)^(-p/2) (g + d)^(-(a + 1)) dg` for
class `ℛ` (`ρ = d / (d + n)`). -/
def robustNullBaseline (a d : ℝ) (p : ℕ) : ℝ :=
  a * d ^ a * ∫ g in Set.Ioi (0 : ℝ), (1 + g) ^ (-((p : ℝ) / 2)) * (g + d) ^ (-(a + 1))
lemma robustNullBaseline_def (a d : ℝ) (p : ℕ) :
    robustNullBaseline a d p =
      a * d ^ a * ∫ g in Set.Ioi (0 : ℝ), (1 + g) ^ (-((p : ℝ) / 2)) * (g + d) ^ (-(a + 1)) :=
  by rfl

private lemma integrableOn_robustNullBaseline {a d : ℝ} (p : ℕ) (ha : 0 < a) (hd : 0 < d) :
    IntegrableOn (fun g : ℝ ↦ (1 + g) ^ (-((p : ℝ) / 2)) * (g + d) ^ (-(a + 1))) (Set.Ioi 0) := by
  refine (integrableOn_add_rpow_Ioi_of_lt (a := -(a + 1)) (m := d) (by linarith)
    (by linarith)).mono' ((Measurable.stronglyMeasurable (by fun_prop)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with g hg
  have hg0 : 0 < g := mem_Ioi.mp hg
  have h1 : (1 + g) ^ (-((p : ℝ) / 2)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr (by positivity))
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
    (Real.rpow_nonneg (by linarith) _)), mul_comm]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (by linarith) _) h1

/-- Strict positivity of `robustNullBaseline a d p` for `0 < a` and `0 < d`. -/
theorem robustNullBaseline_pos {a d : ℝ} (p : ℕ) (ha : 0 < a) (hd : 0 < d) :
    0 < robustNullBaseline a d p := by
  rw [robustNullBaseline_def]
  refine mul_pos (mul_pos ha (Real.rpow_pos_of_pos hd a))
    ((setIntegral_pos_iff_support_of_nonneg_ae ?_ (integrableOn_robustNullBaseline p ha hd)).mpr ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with g hg
    have hg0 : 0 < g := mem_Ioi.mp hg
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
  · rw [Set.inter_eq_right.mpr fun g hg ↦ (mul_pos (Real.rpow_pos_of_pos
      (by linarith [mem_Ioi.mp hg]) _) (Real.rpow_pos_of_pos
      (by linarith [mem_Ioi.mp hg]) _)).ne', Real.volume_Ioi]
    simp

/-- Uniform positive lower bound `robustNullBaseline a d p ≤ bayesFactorRobust a d (d / (d + n))`
for all `1 ≤ n` and `0 < b ≤ 1`. -/
theorem robustNullBaseline_le_bayesFactorRobust {a d : ℝ} {n p : ℕ} {b : ℝ} (ha : 0 < a)
    (hd : 0 < d) (hn : 1 ≤ n) (hb₀ : 0 < b) (hb₁ : b ≤ 1) :
    robustNullBaseline a d p ≤ bayesFactorRobust a d (d / (d + (n : ℝ))) n p b := by
  have hint := integrableOn_bayesFactorRobust (p := p) (b := b) ha hd le_rfl hn hb₀
  rw [div_mul_cancel₀ d (by positivity), sub_self] at hint
  rw [robustNullBaseline_def, bayesFactorRobust_def, div_mul_cancel₀ d (by positivity), sub_self]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (integrableOn_robustNullBaseline p ha hd)
    hint measurableSet_Ioi fun g hg ↦ mul_le_mul_of_nonneg_right
      (gPriorKernel_ge_rpow hn hb₀ hb₁ (mem_Ioi.mp hg).le)
      (Real.rpow_nonneg (by linarith [mem_Ioi.mp hg]) _))
    (mul_nonneg ha.le (Real.rpow_nonneg hd.le a))

/-- Upper bound `bayesFactorRobust a d (d / (d + n)) n p b ≤ b ^ (-(n - 1)/2) * robustNullBaseline`
for `1 ≤ n` and `0 < b ≤ 1`. -/
theorem bayesFactorRobust_le_rpow_mul_baseline {a d : ℝ} {n p : ℕ} {b : ℝ} (ha : 0 < a)
    (hd : 0 < d) (hn : 1 ≤ n) (hb₀ : 0 < b) (hb₁ : b ≤ 1) :
    bayesFactorRobust a d (d / (d + (n : ℝ))) n p b ≤
      b ^ (-(((n : ℝ) - 1) / 2)) * robustNullBaseline a d p := by
  have hint := integrableOn_bayesFactorRobust (p := p) (b := b) ha hd le_rfl hn hb₀
  rw [div_mul_cancel₀ d (by positivity), sub_self] at hint
  rw [bayesFactorRobust_def, div_mul_cancel₀ d (by positivity), sub_self,
    robustNullBaseline_def, mul_left_comm (b ^ _) (a * d ^ a)]
  conv_rhs => rw [← integral_const_mul (b ^ (-(((n : ℝ) - 1) / 2)))]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hint
    ((integrableOn_robustNullBaseline p ha hd).const_mul _) measurableSet_Ioi fun g hg ↦ ?_)
    (mul_nonneg ha.le (Real.rpow_nonneg hd.le a))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (gPriorKernel_le_rpow_inv hn hb₀ hb₁ (mem_Ioi.mp hg).le)
    (Real.rpow_nonneg (by linarith [mem_Ioi.mp hg]) _)

private lemma integral_gPriorKernel_mul_one_add_rpow_bounds {n p : ℕ} {b q : ℝ}
    (hn : 1 ≤ n) (hb₀ : 0 < b) (hb₁ : b ≤ 1) (hq : 1 < q)
    (hint : IntegrableOn (fun g : ℝ ↦ gPriorKernel n p b g * (1 + g) ^ (-q)) (Set.Ioi 0)) :
    ((p : ℝ) / 2 + q - 1)⁻¹ ≤
        ∫ g in Set.Ioi (0 : ℝ), gPriorKernel n p b g * (1 + g) ^ (-q) ∧
      ∫ g in Set.Ioi (0 : ℝ), gPriorKernel n p b g * (1 + g) ^ (-q) ≤
        b ^ (-(((n : ℝ) - 1) / 2)) * ((p : ℝ) / 2 + q - 1)⁻¹ := by
  have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hdom : IntegrableOn (fun g : ℝ ↦ (1 + g) ^ (-((p : ℝ) / 2 + q))) (Set.Ioi 0) :=
    (integrableOn_add_rpow_Ioi_of_lt (a := -((p : ℝ) / 2 + q)) (m := 1) (by linarith)
      (by norm_num)).congr_fun (fun g _ ↦ by rw [add_comm 1 g]) measurableSet_Ioi
  have hval : ∫ g in Set.Ioi (0 : ℝ), (1 + g) ^ (-((p : ℝ) / 2 + q)) = ((p : ℝ) / 2 + q - 1)⁻¹ :=
    integral_Ioi_one_add_rpow_neg (by linarith)
  refine ⟨?_, ?_⟩
  · rw [← hval]
    refine setIntegral_mono_on hdom hint measurableSet_Ioi fun g hg ↦ ?_
    have h1g : 0 < 1 + g := by linarith [mem_Ioi.mp hg]
    rw [neg_add, Real.rpow_add h1g]
    exact mul_le_mul_of_nonneg_right (gPriorKernel_ge_rpow hn hb₀ hb₁ (mem_Ioi.mp hg).le)
      (Real.rpow_nonneg h1g.le _)
  · rw [← hval, ← integral_const_mul]
    refine setIntegral_mono_on hint (hdom.const_mul _) measurableSet_Ioi fun g hg ↦ ?_
    have h1g : 0 < 1 + g := by linarith [mem_Ioi.mp hg]
    rw [neg_add, Real.rpow_add h1g, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (gPriorKernel_le_rpow_inv hn hb₀ hb₁ (mem_Ioi.mp hg).le)
      (Real.rpow_nonneg h1g.le _)

/-- Uniform positive lower bound `1 / (p + 1) ≤ bayesFactorLiangUnscaled n p b`. -/
theorem inv_add_one_le_bayesFactorLiangUnscaled {n p : ℕ} {b : ℝ} (hn : 1 ≤ n)
    (hb₀ : 0 < b) (hb₁ : b ≤ 1) : 1 / ((p : ℝ) + 1) ≤ bayesFactorLiangUnscaled n p b := by
  have hint : IntegrableOn (fun g : ℝ ↦ gPriorKernel n p b g * (1 + g) ^ (-(3 / 2 : ℝ)))
      (Set.Ioi 0) :=
    (integrableOn_bayesFactorLiangUnscaled (p := p) hn hb₀).congr_fun
      (fun g _ ↦ by rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num]) measurableSet_Ioi
  have h := (integral_gPriorKernel_mul_one_add_rpow_bounds hn hb₀ hb₁
    (by norm_num : (1 : ℝ) < 3 / 2) hint).1
  rw [bayesFactorLiangUnscaled_def]
  calc 1 / ((p : ℝ) + 1) = (1 / 2 : ℝ) * ((p : ℝ) / 2 + 3 / 2 - 1)⁻¹ := by
        rw [show (p : ℝ) / 2 + 3 / 2 - 1 = ((p : ℝ) + 1) / 2 by ring, inv_div]; ring
    _ ≤ (1 / 2 : ℝ) * ∫ g in Set.Ioi (0 : ℝ), gPriorKernel n p b g * (1 + g) ^ (-3 / 2 : ℝ) := by
        rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num]
        exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- Upper bound `bayesFactorLiangUnscaled n p b ≤ b ^ (-(n - 1)/2) / (p + 1)`. -/
theorem bayesFactorLiangUnscaled_le_rpow_div {n p : ℕ} {b : ℝ} (hn : 1 ≤ n)
    (hb₀ : 0 < b) (hb₁ : b ≤ 1) :
    bayesFactorLiangUnscaled n p b ≤ b ^ (-(((n : ℝ) - 1) / 2)) / ((p : ℝ) + 1) := by
  have hint : IntegrableOn (fun g : ℝ ↦ gPriorKernel n p b g * (1 + g) ^ (-(3 / 2 : ℝ)))
      (Set.Ioi 0) :=
    (integrableOn_bayesFactorLiangUnscaled (p := p) hn hb₀).congr_fun
      (fun g _ ↦ by rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num]) measurableSet_Ioi
  have h := (integral_gPriorKernel_mul_one_add_rpow_bounds hn hb₀ hb₁
    (by norm_num : (1 : ℝ) < 3 / 2) hint).2
  rw [bayesFactorLiangUnscaled_def, show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num]
  calc (1 / 2 : ℝ) * ∫ g in Set.Ioi (0 : ℝ), gPriorKernel n p b g * (1 + g) ^ (-(3 / 2 : ℝ))
      ≤ (1 / 2 : ℝ) * (b ^ (-(((n : ℝ) - 1) / 2)) * ((p : ℝ) / 2 + 3 / 2 - 1)⁻¹) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
    _ = b ^ (-(((n : ℝ) - 1) / 2)) / ((p : ℝ) + 1) := by
        rw [show (p : ℝ) / 2 + 3 / 2 - 1 = ((p : ℝ) + 1) / 2 by ring, inv_div]; ring

/-- Uniform positive lower bound `2 / (p + 2) ≤ bayesFactorCG n p b`. -/
theorem two_div_add_two_le_bayesFactorCG {n p : ℕ} {b : ℝ} (hn : 1 ≤ n)
    (hb₀ : 0 < b) (hb₁ : b ≤ 1) : 2 / ((p : ℝ) + 2) ≤ bayesFactorCG n p b := by
  have h := (integral_gPriorKernel_mul_one_add_rpow_bounds (p := p) hn hb₀ hb₁
    (by norm_num : (1 : ℝ) < 2) (integrableOn_bayesFactorCG hn hb₀)).1
  rw [bayesFactorCG_def]
  calc 2 / ((p : ℝ) + 2) = ((p : ℝ) / 2 + 2 - 1)⁻¹ := by
        rw [show (p : ℝ) / 2 + 2 - 1 = ((p : ℝ) + 2) / 2 by ring, inv_div]
    _ ≤ _ := h

/-- Upper bound `bayesFactorCG n p b ≤ b ^ (-(n - 1)/2) * (2 / (p + 2))`. -/
theorem bayesFactorCG_le_rpow_mul {n p : ℕ} {b : ℝ} (hn : 1 ≤ n)
    (hb₀ : 0 < b) (hb₁ : b ≤ 1) :
    bayesFactorCG n p b ≤ b ^ (-(((n : ℝ) - 1) / 2)) * (2 / ((p : ℝ) + 2)) := by
  have h := (integral_gPriorKernel_mul_one_add_rpow_bounds (p := p) hn hb₀ hb₁
    (by norm_num : (1 : ℝ) < 2) (integrableOn_bayesFactorCG hn hb₀)).2
  rw [bayesFactorCG_def]
  calc ∫ g in Set.Ioi (0 : ℝ), gPriorKernel n p b g * (1 + g) ^ (-2 : ℝ)
      ≤ b ^ (-(((n : ℝ) - 1) / 2)) * ((p : ℝ) / 2 + 2 - 1)⁻¹ := h
    _ = b ^ (-(((n : ℝ) - 1) / 2)) * (2 / ((p : ℝ) + 2)) := by
        rw [show (p : ℝ) / 2 + 2 - 1 = ((p : ℝ) + 2) / 2 by ring, inv_div]

end RobustClassR

section SublinearNullBounds

/-- Sublinear null-scale upper bound for `bayesFactorFS n p b`. -/
theorem bayesFactorFS_le_of_nullScale {n p : ℕ} {b K : ℝ} (hn : 1 ≤ n) (hb₀ : 1 / 2 ≤ b)
    (hb₁ : b ≤ 1) (hK : ((n : ℝ) - 1) * (1 - b) ≤ K * (p : ℝ)) :
    bayesFactorFS n p b ≤ (Real.exp K / Real.sqrt (1 + (n : ℝ))) ^ p := by
  rw [bayesFactorFS_eq_gPriorKernel]
  exact (gPriorKernel_le_rpow_inv (p := p) hn (by linarith) hb₁ (Nat.cast_nonneg n)).trans
    (rpow_neg_half_sub_one_mul_rpow_le_exp hn hb₀ hb₁ (by positivity) hK)

/-- Sublinear null-scale upper bound for `bayesFactorIPH n p b`. -/
theorem bayesFactorIPH_le_of_nullScale {n p : ℕ} {b K : ℝ} (hn : 1 ≤ n) (hb₀ : 1 / 2 ≤ b)
    (hb₁ : b ≤ 1) (hK : ((n : ℝ) - 1) * (1 - b) ≤ K * (p : ℝ)) :
    bayesFactorIPH n p b ≤ (Real.exp K / Real.sqrt (1 + 2 * (n : ℝ) / ((p : ℝ) + 1))) ^ p := by
  rw [bayesFactorIPH_eq_gPriorKernel]
  exact (gPriorKernel_le_rpow_inv (p := p) hn (by linarith) hb₁ (by positivity)).trans
    (rpow_neg_half_sub_one_mul_rpow_le_exp hn hb₀ hb₁ (by positivity) hK)

/-- Sublinear null-scale upper bound for `bayesFactorIP n p b`. -/
theorem bayesFactorIP_le_of_nullScale {n p : ℕ} {b K : ℝ} (hn : 1 ≤ n) (hb₀ : 1 / 2 ≤ b)
    (hb₁ : b ≤ 1) (hK : ((n : ℝ) - 1) * (1 - b) ≤ K * (p : ℝ)) :
    bayesFactorIP n p b ≤ (Real.exp K / Real.sqrt (1 + (n : ℝ) / ((p : ℝ) + 2))) ^ p := by
  have hb_pos : 0 < b := by linarith
  have hpi : (0 : ℝ) < Real.pi / 2 := by positivity
  set M : ℝ := b ^ (-(((n : ℝ) - 1) / 2)) * (1 + (n : ℝ) / ((p : ℝ) + 2)) ^ (-((p : ℝ) / 2))
  rw [bayesFactorIP_eq_integral_gPriorKernel n p hb_pos.le, intervalIntegral.integral_of_le hpi.le]
  have hmono := setIntegral_Ioc_le_const hpi.le
    (integrableOn_bayesFactorIP_gPriorKernel (p := p) hn hb_pos) fun φ hφ ↦ by
    have hsin_pos : 0 < Real.sin φ :=
      Real.sin_pos_of_pos_of_lt_pi hφ.1 (lt_of_le_of_lt hφ.2 (by linarith [Real.pi_pos]))
    have hsin2 : (n : ℝ) / ((p : ℝ) + 2) ≤ (n : ℝ) / ((p : ℝ) + 2) / Real.sin φ ^ 2 :=
      le_div_self (by positivity) (pow_pos hsin_pos 2) (Real.sin_sq_le_one φ)
    have hbase : 1 + (n : ℝ) / ((p : ℝ) + 2) ≤ 1 + (n : ℝ) / ((p : ℝ) + 2) / Real.sin φ ^ 2 := by
      linarith [hsin2]
    have hr := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + (n : ℝ) / ((p : ℝ) + 2))
      hbase (neg_nonpos.mpr (by positivity : 0 ≤ (p : ℝ) / 2))
    exact (gPriorKernel_le_rpow_inv hn hb_pos hb₁ (by positivity)).trans
      (mul_le_mul_of_nonneg_left hr (by positivity))
  calc (Real.pi / 2)⁻¹ * ∫ φ in Set.Ioc 0 (Real.pi / 2),
        gPriorKernel n p b ((n : ℝ) / ((p : ℝ) + 2) / Real.sin φ ^ 2)
      ≤ (Real.pi / 2)⁻¹ * ((Real.pi / 2 - 0) * M) := mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = M := by field_simp [hpi.ne']; ring
    _ ≤ (Real.exp K / Real.sqrt (1 + (n : ℝ) / ((p : ℝ) + 2))) ^ p :=
        rpow_neg_half_sub_one_mul_rpow_le_exp hn hb₀ hb₁ (by positivity) hK

/-- Sublinear null-scale upper bound for `bayesFactorBayarri n p b` (`p ≤ n`). -/
theorem bayesFactorBayarri_le_of_nullScale {n p : ℕ} {b K : ℝ} (hn : 1 ≤ n) (hpn : p ≤ n)
    (hb₀ : 1 / 2 ≤ b) (hb₁ : b ≤ 1) (hK : ((n : ℝ) - 1) * (1 - b) ≤ K * (p : ℝ)) :
    bayesFactorBayarri n p b ≤
      (Real.exp K / Real.sqrt ((1 + (n : ℝ)) / (1 + (p : ℝ)))) ^ p := by
  have hb_pos : 0 < b := by linarith
  set a₀ : ℝ := (1 + (n : ℝ)) / (1 + (p : ℝ))
  have ha₀ : 1 ≤ a₀ :=
    (one_le_div (by positivity)).mpr (by exact_mod_cast Nat.add_le_add_left hpn 1)
  have hint_one : (1 / 2 : ℝ) * a₀ ^ (1 / 2 : ℝ) *
      ∫ g in Set.Ioi (a₀ - 1), (1 + g) ^ (-3 / 2 : ℝ) = 1 := by
    rw [integral_Ioi_one_add_rpow (by linarith : -1 < a₀ - 1) (by norm_num),
      show 1 + (a₀ - 1) = a₀ by ring, show (-3 / 2 + 1 : ℝ) = -1 / 2 by norm_num,
      show (1 / 2 : ℝ) * a₀ ^ (1 / 2 : ℝ) * (-a₀ ^ (-1 / 2 : ℝ) / (-1 / 2)) =
        a₀ ^ (1 / 2 : ℝ) * a₀ ^ (-1 / 2 : ℝ) by ring,
      ← Real.rpow_add (by linarith), show (1 / 2 : ℝ) + (-1 / 2) = 0 by norm_num, Real.rpow_zero]
  set M : ℝ := b ^ (-(((n : ℝ) - 1) / 2)) * a₀ ^ (-((p : ℝ) / 2))
  have hmono : ∫ g in Set.Ioi (a₀ - 1), gPriorKernel n p b g * (1 + g) ^ (-3 / 2 : ℝ) ≤
      M * ∫ g in Set.Ioi (a₀ - 1), (1 + g) ^ (-3 / 2 : ℝ) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_bayesFactorBayarri hn hpn hb_pos)
      ((integrableOn_one_add_rpow_neg_three_halves (by linarith)).const_mul M)
      measurableSet_Ioi fun g hg ↦ ?_
    have hg0 : a₀ - 1 < g := mem_Ioi.mp hg
    have h1g : 0 < 1 + g := by linarith
    have hk := (gPriorKernel_le_rpow_inv (p := p) hn hb_pos hb₁ (by linarith)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < a₀)
        (by linarith) (neg_nonpos.mpr (by positivity : 0 ≤ (p : ℝ) / 2))) (by positivity))
    exact mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg h1g.le _)
  rw [bayesFactorBayarri_def]
  calc (1 / 2 : ℝ) * a₀ ^ (1 / 2 : ℝ) *
        ∫ g in Set.Ioi (a₀ - 1), gPriorKernel n p b g * (1 + g) ^ (-3 / 2 : ℝ)
      ≤ M * ((1 / 2 : ℝ) * a₀ ^ (1 / 2 : ℝ) *
          ∫ g in Set.Ioi (a₀ - 1), (1 + g) ^ (-3 / 2 : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ (1 / 2 : ℝ) * a₀ ^ (1 / 2 : ℝ))
        linarith [this]
    _ = M := by rw [hint_one, mul_one]
    _ ≤ (Real.exp K / Real.sqrt a₀) ^ p :=
        rpow_neg_half_sub_one_mul_rpow_le_exp hn hb₀ hb₁ (by positivity) hK

private lemma zs_unit_integral {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) / 2) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) *
      ∫ g in Set.Ioi (0 : ℝ), g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * g)) = 1 := by
  have heq : EqOn (gPriorZS n) (fun g : ℝ ↦ ((n : ℝ) / 2) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) *
      (g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * g)))) (Set.Ioi 0) := fun g hg ↦ by
    rw [gPriorZS_def, ite_eq_left_iff.mpr fun h ↦ absurd (mem_Ioi.mp hg) h]; ring
  rw [← integral_const_mul, ← setIntegral_congr_fun measurableSet_Ioi heq]
  exact integral_gPriorZS hn

private lemma zs_half_integral {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) / 2) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) *
      ∫ g in Set.Ioi (0 : ℝ), g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (4 * g)) = Real.sqrt 2 := by
  have hcomp := integral_comp_mul_left_Ioi
    (fun g : ℝ ↦ g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (4 * g))) 0 (by norm_num : (0 : ℝ) < 1 / 2)
  rw [mul_zero, smul_eq_mul] at hcomp
  have heq : ∫ x in Set.Ioi (0 : ℝ),
        ((1 / 2 : ℝ) * x) ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (4 * ((1 / 2 : ℝ) * x))) =
      (1 / 2 : ℝ) ^ (-3 / 2 : ℝ) *
        ∫ x in Set.Ioi (0 : ℝ), x ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * x)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [Real.mul_rpow (by positivity) (mem_Ioi.mp hx).le, mul_assoc,
      show 4 * ((1 / 2 : ℝ) * x) = 2 * x by ring]
  have hinv : ∫ g in Set.Ioi (0 : ℝ), g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (4 * g)) =
      (1 / 2 : ℝ) ^ (-1 / 2 : ℝ) *
        ∫ x in Set.Ioi (0 : ℝ), x ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * x)) := by
    calc ∫ g in Set.Ioi (0 : ℝ), g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (4 * g))
        = (1 / 2 : ℝ) * ((1 / 2 : ℝ)⁻¹ *
            ∫ g in Set.Ioi (0 : ℝ), g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (4 * g))) := by ring
      _ = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (-3 / 2 : ℝ) *
            ∫ x in Set.Ioi (0 : ℝ), x ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * x))) := by
          rw [← hcomp, heq]
      _ = (1 / 2 : ℝ) ^ (-1 / 2 : ℝ) *
            ∫ x in Set.Ioi (0 : ℝ), x ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * x)) := by
          rw [← mul_assoc]; congr 1
          conv_lhs => lhs; rw [← Real.rpow_one (1 / 2 : ℝ)]
          rw [← Real.rpow_add (by norm_num)]; norm_num
  rw [hinv, mul_left_comm, zs_unit_integral hn, mul_one,
    show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
    one_div, Real.inv_rpow (by norm_num), inv_inv, Real.sqrt_eq_rpow]
  norm_num

/-- Sublinear null-scale upper bound for `bayesFactorZS n p b`. -/
theorem bayesFactorZS_le_of_nullScale {n p : ℕ} {b K : ℝ} (hn : 1 ≤ n) (hb₀ : 1 / 2 ≤ b)
    (hb₁ : b ≤ 1) (hK : ((n : ℝ) - 1) * (1 - b) ≤ K * (p : ℝ)) :
    bayesFactorZS n p b ≤
      Real.sqrt 2 * Real.exp (K * (p : ℝ) - Real.sqrt ((n : ℝ) * ((p : ℝ) + 1)) / 4) +
        (Real.exp K / Real.sqrt (1 + Real.sqrt ((n : ℝ) / ((p : ℝ) + 1)))) ^ p := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_pos : 0 < b := by linarith
  set g₀ : ℝ := Real.sqrt ((n : ℝ) / ((p : ℝ) + 1))
  have hg₀ : 0 < g₀ := Real.sqrt_pos.mpr (by positivity)
  set cZS : ℝ := ((n : ℝ) / 2) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2)
  have hcZS : 0 ≤ cZS := by dsimp [cZS]; positivity
  have hint_full := integrableOn_bayesFactorZS (p := p) hn hb_pos
  have hsub_Ioc : Set.Ioc 0 g₀ ⊆ Set.Ioi 0 := Set.Ioc_subset_Ioi_self
  have hsplit : ∫ g in Set.Ioi (0 : ℝ),
        gPriorKernel n p b g * g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * g)) =
      (∫ g in Set.Ioc 0 g₀,
        gPriorKernel n p b g * g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * g))) +
      (∫ g in Set.Ioi g₀,
        gPriorKernel n p b g * g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * g))) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hg₀.le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_full.mono_set hsub_Ioc) (hint_full.mono_set (Set.Ioi_subset_Ioi hg₀.le))]
  have hnum_nn : 0 ≤ ((n : ℝ) - 1) * (1 - b) :=
    mul_nonneg (by linarith [(Nat.one_le_cast (α := ℝ)).mpr hn]) (by linarith)
  have hb_exp : b ^ (-(((n : ℝ) - 1) / 2)) ≤ Real.exp (K * (p : ℝ)) :=
    rpow_neg_half_sub_one_le_exp hn hb_pos ((div_le_self hnum_nn (by linarith)).trans hK)
  have hzs0 : IntegrableOn (fun g : ℝ ↦ g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * g)))
      (Set.Ioi 0) :=
    (integrableOn_bayesFactorZS (n := n) (p := 0) hn zero_lt_one).congr_fun (fun g hg ↦ by
      dsimp only; rw [gPriorKernel_def, Nat.cast_zero, sub_zero, mul_one,
        div_self (Real.rpow_pos_of_pos (by linarith [mem_Ioi.mp hg]) _).ne', one_mul])
      measurableSet_Ioi
  have hIoc_le : cZS * ∫ g in Set.Ioc 0 g₀,
        gPriorKernel n p b g * g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * g)) ≤
      Real.sqrt 2 * Real.exp (K * (p : ℝ) - Real.sqrt ((n : ℝ) * ((p : ℝ) + 1)) / 4) := by
    have hscaled : IntegrableOn
        (fun x : ℝ ↦ ((1 / 2 : ℝ) * x) ^ (-3 / 2 : ℝ) *
          Real.exp (-(n : ℝ) / (4 * ((1 / 2 : ℝ) * x))))
        (Set.Ioi 0) :=
      IntegrableOn.congr_fun (hzs0.const_mul ((1 / 2 : ℝ) ^ (-3 / 2 : ℝ))) (fun x hx ↦ by
        rw [Real.mul_rpow (by positivity) (mem_Ioi.mp hx).le, mul_assoc,
          show 4 * ((1 / 2 : ℝ) * x) = 2 * x by ring]) measurableSet_Ioi
    have hdom_all : IntegrableOn (fun g : ℝ ↦ g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (4 * g)))
        (Set.Ioi 0) := by
      simpa [mul_zero] using (integrableOn_Ioi_comp_mul_left_iff
        (fun g : ℝ ↦ g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (4 * g))) 0
        (by norm_num : (0 : ℝ) < 1 / 2)).mp hscaled
    have hsqrt_prod : (n : ℝ) / (4 * g₀) = Real.sqrt ((n : ℝ) * ((p : ℝ) + 1)) / 4 := by
      have hmul : Real.sqrt ((n : ℝ) * ((p : ℝ) + 1)) * g₀ = (n : ℝ) := by
        rw [← Real.sqrt_mul (by positivity),
          show (n : ℝ) * ((p : ℝ) + 1) * ((n : ℝ) / ((p : ℝ) + 1)) = (n : ℝ) ^ 2 by
            field_simp [show (p : ℝ) + 1 ≠ 0 by positivity], Real.sqrt_sq hn_pos.le]
      field_simp [hg₀.ne']; linarith [hmul]
    set A₁ : ℝ := Real.exp (K * (p : ℝ) - Real.sqrt ((n : ℝ) * ((p : ℝ) + 1)) / 4)
    have hmono1 : ∫ g in Set.Ioc 0 g₀,
          gPriorKernel n p b g * g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * g)) ≤
        A₁ * ∫ g in Set.Ioc 0 g₀, g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (4 * g)) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hint_full.mono_set hsub_Ioc)
        ((hdom_all.mono_set hsub_Ioc).const_mul A₁) measurableSet_Ioc fun g hg ↦ ?_
      have hg0 : 0 < g := hg.1
      have hk : gPriorKernel n p b g ≤ Real.exp (K * (p : ℝ)) :=
        (gPriorKernel_le_rpow_inv hn hb_pos hb₁ hg0.le).trans
          ((mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos
            (by linarith) (neg_nonpos.mpr (by positivity)))).trans hb_exp)
      have hexp_split : Real.exp (-(n : ℝ) / (2 * g)) =
          Real.exp (-(n : ℝ) / (4 * g)) * Real.exp (-(n : ℝ) / (4 * g)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp_g : Real.exp (-(n : ℝ) / (4 * g)) ≤
          Real.exp (-(Real.sqrt ((n : ℝ) * ((p : ℝ) + 1)) / 4)) := by
        rw [← hsqrt_prod, Real.exp_le_exp, neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_left hn_pos.le (mul_pos (by norm_num) hg0)
          (mul_le_mul_of_nonneg_left hg.2 (by norm_num) : 4 * g ≤ 4 * g₀))
      calc gPriorKernel n p b g * g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * g))
          = (gPriorKernel n p b g * Real.exp (-(n : ℝ) / (4 * g))) *
              (g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (4 * g))) := by rw [hexp_split]; ring
        _ ≤ (Real.exp (K * (p : ℝ)) * Real.exp (-(Real.sqrt ((n : ℝ) * ((p : ℝ) + 1)) / 4))) *
              (g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (4 * g))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hk hexp_g (Real.exp_pos _).le (by positivity))
              (by positivity)
        _ = A₁ * (g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (4 * g))) := by
            dsimp [A₁]; rw [← Real.exp_add, sub_eq_add_neg]
    have hsub : ∫ g in Set.Ioc 0 g₀, g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (4 * g)) ≤
        ∫ g in Set.Ioi 0, g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (4 * g)) := by
      refine setIntegral_mono_set hdom_all ?_ hsub_Ioc.eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with g hg
      have hg0 : 0 < g := mem_Ioi.mp hg; exact mul_nonneg (by positivity) (Real.exp_pos _).le
    calc cZS * ∫ g in Set.Ioc 0 g₀, _
        ≤ (cZS * ∫ g in Set.Ioi 0, g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (4 * g))) * A₁ := by
          have := mul_le_mul_of_nonneg_left (hmono1.trans (mul_le_mul_of_nonneg_left hsub
            (by positivity))) hcZS
          linarith [this]
      _ = Real.sqrt 2 * A₁ := by rw [zs_half_integral hn]
  have hIoi_le : cZS * ∫ g in Set.Ioi g₀,
        gPriorKernel n p b g * g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * g)) ≤
      (Real.exp K / Real.sqrt (1 + g₀)) ^ p := by
    have h1g₀ : 0 < 1 + g₀ := by linarith
    set M : ℝ := b ^ (-(((n : ℝ) - 1) / 2)) * (1 + g₀) ^ (-((p : ℝ) / 2))
    have hmono2 : ∫ g in Set.Ioi g₀,
          gPriorKernel n p b g * g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * g)) ≤
        M * ∫ g in Set.Ioi g₀, g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * g)) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hint_full.mono_set (Set.Ioi_subset_Ioi hg₀.le))
        ((hzs0.mono_set (Set.Ioi_subset_Ioi hg₀.le)).const_mul M) measurableSet_Ioi fun g hg ↦ ?_
      have hg0 : g₀ < g := mem_Ioi.mp hg
      have hr := Real.rpow_le_rpow_of_nonpos h1g₀ (by linarith : 1 + g₀ ≤ 1 + g)
        (neg_nonpos.mpr (by positivity : 0 ≤ (p : ℝ) / 2))
      have hk := (gPriorKernel_le_rpow_inv hn hb_pos hb₁ (lt_trans hg₀ hg0).le).trans
        (mul_le_mul_of_nonneg_left hr (by positivity))
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hk (mul_nonneg (Real.rpow_nonneg
        (lt_trans hg₀ hg0).le _) (Real.exp_pos _).le)
    have hsub : ∫ g in Set.Ioi g₀, g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * g)) ≤
        ∫ g in Set.Ioi 0, g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * g)) := by
      refine setIntegral_mono_set hzs0 ?_ (Set.Ioi_subset_Ioi hg₀.le).eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with g hg
      have hg0 : 0 < g := mem_Ioi.mp hg; exact mul_nonneg (by positivity) (Real.exp_pos _).le
    calc cZS * ∫ g in Set.Ioi g₀, _
        ≤ M * (cZS * ∫ g in Set.Ioi 0, g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * g))) := by
          have := mul_le_mul_of_nonneg_left (hmono2.trans (mul_le_mul_of_nonneg_left hsub
            (by positivity))) hcZS
          linarith [this]
      _ = M := by rw [zs_unit_integral hn, mul_one]
      _ ≤ (Real.exp K / Real.sqrt (1 + g₀)) ^ p :=
          rpow_neg_half_sub_one_mul_rpow_le_exp hn hb₀ hb₁ (by positivity) hK
  rw [bayesFactorZS_def, hsplit, mul_add]
  exact add_le_add hIoc_le hIoi_le

end SublinearNullBounds

section SublinearAltBounds

private lemma gPriorKernel_ge_of_le_of_b_le {n p : ℕ} {b c g M : ℝ} (hn : 1 ≤ n)
    (hb₀ : 0 < b) (hbc : b ≤ c) (hc₁ : c < 1) (hg₁ : 1 ≤ g) (hgM : g ≤ M) :
    (1 + M) ^ (-((p : ℝ) / 2)) * (2 / (1 + c)) ^ (((n : ℝ) - 1) / 2) ≤ gPriorKernel n p b g := by
  have hc₀ : 0 < c := lt_of_lt_of_le hb₀ hbc
  have h1c : 0 < 1 + c := by linarith
  have h1g : 0 < 1 + g := by linarith
  have h1gb : 0 < 1 + g * b := by nlinarith
  have hexp : 0 ≤ ((n : ℝ) - 1) / 2 := by linarith [(Nat.one_le_cast (α := ℝ)).mpr hn]
  have hker : gPriorKernel n p b g =
      (1 + g) ^ (-((p : ℝ) / 2)) * ((1 + g) / (1 + g * b)) ^ (((n : ℝ) - 1) / 2) := by
    rw [gPriorKernel_def, Real.div_rpow h1g.le h1gb.le, ← mul_div_assoc, ← Real.rpow_add h1g]
    congr 2; ring
  have hp_le := Real.rpow_le_rpow_of_nonpos h1g (by linarith : 1 + g ≤ 1 + M)
    (neg_nonpos.mpr (by positivity : 0 ≤ (p : ℝ) / 2))
  have hratio : 2 / (1 + c) ≤ (1 + g) / (1 + g * b) := by
    rw [div_le_div_iff₀ h1c h1gb]; nlinarith [show 1 + g * b ≤ 1 + g * c by nlinarith]
  rw [hker]; exact mul_le_mul hp_le (Real.rpow_le_rpow (by positivity) hratio hexp)
    (by positivity) (by positivity)

private lemma gPriorKernel_ge_on_Ioc_n_two_n {n p : ℕ} {b c g : ℝ} (hn : 1 ≤ n)
    (hb₀ : 0 < b) (hbc : b ≤ c) (hc₁ : c < 1) (hg : g ∈ Set.Ioc (n : ℝ) (2 * (n : ℝ))) :
    (3 * (n : ℝ)) ^ (-((p : ℝ) / 2)) * (2 / (1 + c)) ^ (((n : ℝ) - 1) / 2) ≤
      gPriorKernel n p b g := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + 2 * (n : ℝ))
    (by linarith [(Nat.one_le_cast (α := ℝ)).mpr hn] : 1 + 2 * (n : ℝ) ≤ 3 * (n : ℝ))
    (neg_nonpos.mpr (by positivity : 0 ≤ (p : ℝ) / 2))
  have h1c : 0 < 1 + c := by linarith [lt_of_lt_of_le hb₀ hbc]
  exact (mul_le_mul_of_nonneg_right hpow (by positivity)).trans
    (gPriorKernel_ge_of_le_of_b_le hn hb₀ hbc hc₁ ((Nat.one_le_cast.mpr hn).trans hg.1.le) hg.2)

/-- Sublinear alternative-scale lower bound for `bayesFactorFS n p b`. -/
theorem bayesFactorFS_ge_of_b_le {n p : ℕ} {b c : ℝ} (hn : 1 ≤ n) (hb₀ : 0 < b) (hbc : b ≤ c)
    (hc₁ : c < 1) :
    (1 + (n : ℝ)) ^ (-((p : ℝ) / 2)) * (2 / (1 + c)) ^ (((n : ℝ) - 1) / 2) ≤
      bayesFactorFS n p b := by
  rw [bayesFactorFS_eq_gPriorKernel]
  exact gPriorKernel_ge_of_le_of_b_le hn hb₀ hbc hc₁ (Nat.one_le_cast.mpr hn) le_rfl

/-- Sublinear alternative-scale lower bound for `bayesFactorIPH n p b`. -/
theorem bayesFactorIPH_ge_of_b_le {n p : ℕ} {b c : ℝ} (hpn : 2 * (p + 1) ≤ n) (hb₀ : 0 < b)
    (hbc : b ≤ c) (hc₁ : c < 1) :
    (3 * (n : ℝ) / ((p : ℝ) + 1)) ^ (-((p : ℝ) / 2)) * (2 / (1 + c)) ^ (((n : ℝ) - 1) / 2) ≤
      bayesFactorIPH n p b := by
  have hn : 1 ≤ n := by omega
  have h1c : 0 < 1 + c := by linarith [lt_of_lt_of_le hb₀ hbc]
  have hp1 : (p : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : p + 1 ≤ n)
  have h1g : 1 ≤ 2 * (n : ℝ) / ((p : ℝ) + 1) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h3 : 1 + 2 * (n : ℝ) / ((p : ℝ) + 1) ≤ 3 * (n : ℝ) / ((p : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity), add_mul, one_mul,
      div_mul_cancel₀ _ (by positivity : (p : ℝ) + 1 ≠ 0)]; linarith
  have hpow := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + 2 * (n : ℝ) / ((p : ℝ) + 1))
    h3 (neg_nonpos.mpr (by positivity : 0 ≤ (p : ℝ) / 2))
  rw [bayesFactorIPH_eq_gPriorKernel]
  exact (mul_le_mul_of_nonneg_right hpow (by positivity)).trans
    (gPriorKernel_ge_of_le_of_b_le hn hb₀ hbc hc₁ h1g le_rfl)

/-- Sublinear alternative-scale lower bound for `bayesFactorIP n p b`. -/
theorem bayesFactorIP_ge_of_b_le {n p : ℕ} {b c : ℝ} (hpn : 2 * (p + 2) ≤ n) (hb₀ : 0 < b)
    (hbc : b ≤ c) (hc₁ : c < 1) :
    (1 / 2 : ℝ) * (3 * (n : ℝ) / ((p : ℝ) + 2)) ^ (-((p : ℝ) / 2)) *
        (2 / (1 + c)) ^ (((n : ℝ) - 1) / 2) ≤
      bayesFactorIP n p b := by
  have hn : 1 ≤ n := by omega
  have h1c : 0 < 1 + c := by linarith [lt_of_lt_of_le hb₀ hbc]
  have hp2 : (p : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : p + 2 ≤ n)
  have hpi : (0 : ℝ) < Real.pi / 2 := by positivity
  rw [bayesFactorIP_eq_integral_gPriorKernel n p hb₀.le, intervalIntegral.integral_of_le hpi.le]
  have hint_full := integrableOn_bayesFactorIP_gPriorKernel (p := p) hn hb₀
  have hsub : Set.Ioc (Real.pi / 4) (Real.pi / 2) ⊆ Set.Ioc 0 (Real.pi / 2) :=
    Set.Ioc_subset_Ioc (by positivity) le_rfl
  set L : ℝ := (3 * (n : ℝ) / ((p : ℝ) + 2)) ^ (-((p : ℝ) / 2)) *
    (2 / (1 + c)) ^ (((n : ℝ) - 1) / 2)
  have hsub_le := setIntegral_Ioc_ge_const (by linarith [Real.pi_pos])
    (hint_full.mono_set hsub) fun φ hφ ↦ by
    have hsin_ge : Real.sqrt 2 / 2 ≤ Real.sin φ := by
      rw [← Real.sin_pi_div_four]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hφ.2 hφ.1.le
    have hsin_sq_ge : 1 / 2 ≤ Real.sin φ ^ 2 := by
      rw [show (1 / 2 : ℝ) = (Real.sqrt 2 / 2) ^ 2 by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num]
      exact pow_le_pow_left₀ (by positivity) hsin_ge 2
    have hsin_sq_pos : 0 < Real.sin φ ^ 2 := by linarith
    have hg1 : 1 ≤ (n : ℝ) / ((p : ℝ) + 2) / Real.sin φ ^ 2 :=
      ((one_le_div (by positivity)).mpr hp2).trans
        (le_div_self (by positivity) hsin_sq_pos (Real.sin_sq_le_one φ))
    have hgM : (n : ℝ) / ((p : ℝ) + 2) / Real.sin φ ^ 2 ≤ 2 * (n : ℝ) / ((p : ℝ) + 2) := by
      rw [div_le_iff₀ hsin_sq_pos]
      have hm := mul_le_mul_of_nonneg_left hsin_sq_ge
        (by positivity : 0 ≤ 2 * (n : ℝ) / ((p : ℝ) + 2))
      linarith [hm, show 2 * (n : ℝ) / ((p : ℝ) + 2) * (1 / 2 : ℝ) =
        (n : ℝ) / ((p : ℝ) + 2) by ring]
    have h1M : 1 + 2 * (n : ℝ) / ((p : ℝ) + 2) ≤ 3 * (n : ℝ) / ((p : ℝ) + 2) := by
      rw [le_div_iff₀ (by positivity), add_mul, one_mul,
        div_mul_cancel₀ _ (by positivity : (p : ℝ) + 2 ≠ 0)]; linarith
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + 2 * (n : ℝ) / ((p : ℝ) + 2))
      h1M (neg_nonpos.mpr (by positivity : 0 ≤ (p : ℝ) / 2))
    exact (mul_le_mul_of_nonneg_right hpow (by positivity)).trans
      (gPriorKernel_ge_of_le_of_b_le hn hb₀ hbc hc₁ hg1 hgM)
  have hfull_ge : ∫ φ in Set.Ioc (Real.pi / 4) (Real.pi / 2),
        gPriorKernel n p b ((n : ℝ) / ((p : ℝ) + 2) / Real.sin φ ^ 2) ≤
      ∫ φ in Set.Ioc 0 (Real.pi / 2),
        gPriorKernel n p b ((n : ℝ) / ((p : ℝ) + 2) / Real.sin φ ^ 2) := by
    refine setIntegral_mono_set hint_full ?_ hsub.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ _
    exact (gPriorKernel_pos hb₀ (div_nonneg (by positivity) (sq_nonneg _))).le
  calc (1 / 2 : ℝ) * (3 * (n : ℝ) / ((p : ℝ) + 2)) ^ (-((p : ℝ) / 2)) *
        (2 / (1 + c)) ^ (((n : ℝ) - 1) / 2)
      = (Real.pi / 2)⁻¹ * ((Real.pi / 2 - Real.pi / 4) * L) := by
        dsimp [L]; field_simp [Real.pi_ne_zero]; ring
    _ ≤ (Real.pi / 2)⁻¹ * ∫ φ in Set.Ioc 0 (Real.pi / 2), _ :=
        mul_le_mul_of_nonneg_left (hsub_le.trans hfull_ge) (by positivity)

/-- Sublinear alternative-scale lower bound for `bayesFactorBayarri n p b`. -/
theorem bayesFactorBayarri_ge_of_b_le {n p : ℕ} {b c : ℝ} (hpn : 2 * (p + 1) ≤ n) (hb₀ : 0 < b)
    (hbc : b ≤ c) (hc₁ : c < 1) :
    (1 / 4 : ℝ) * (2 * ((1 + (n : ℝ)) / (1 + (p : ℝ)))) ^ (-((p : ℝ) / 2)) *
        (2 / (1 + c)) ^ (((n : ℝ) - 1) / 2) ≤
      bayesFactorBayarri n p b := by
  have hn : 1 ≤ n := by omega
  have hpn' : p ≤ n := by omega
  have h1c : 0 < 1 + c := by linarith [lt_of_lt_of_le hb₀ hbc]
  set a₀ : ℝ := (1 + (n : ℝ)) / (1 + (p : ℝ))
  have ha₀ : 2 ≤ a₀ := by
    rw [le_div_iff₀ (by positivity)]
    have h2 : ((2 * (p + 1) : ℕ) : ℝ) ≤ ((1 + n : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at h2; linarith
  have hle : a₀ - 1 ≤ 2 * a₀ - 1 := by linarith
  have hsub : Set.Ioc (a₀ - 1) (2 * a₀ - 1) ⊆ Set.Ioi (a₀ - 1) := Set.Ioc_subset_Ioi_self
  have hdom_sub := (integrableOn_one_add_rpow_neg_three_halves (by linarith)).mono_set hsub
  have hsub_val : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * a₀ ^ (1 / 2 : ℝ) *
      ∫ g in Set.Ioc (a₀ - 1) (2 * a₀ - 1), (1 + g) ^ (-3 / 2 : ℝ) := by
    have hd : ∀ x ∈ Set.uIcc (a₀ - 1) (2 * a₀ - 1),
        HasDerivAt (fun t : ℝ ↦ -2 * (1 + t) ^ (-1 / 2 : ℝ)) ((1 + x) ^ (-3 / 2 : ℝ)) x :=
      fun x hx ↦
        (((hasDerivAt_id' x).const_add (1 : ℝ)).rpow_const (p := -1 / 2)
          (Or.inl (by linarith [(Set.uIcc_of_le hle ▸ hx).1]))).const_mul (-2) |>.congr_deriv
          (by rw [show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num]; ring)
    have hint_eq : ∫ g in Set.Ioc (a₀ - 1) (2 * a₀ - 1), (1 + g) ^ (-3 / 2 : ℝ) =
        2 * a₀ ^ (-1 / 2 : ℝ) - 2 * (2 * a₀) ^ (-1 / 2 : ℝ) := by
      rw [← intervalIntegral.integral_of_le hle, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr hdom_sub),
        show 1 + (a₀ - 1) = a₀ by ring, show 1 + (2 * a₀ - 1) = 2 * a₀ by ring]; ring
    have ha_cancel : a₀ ^ (1 / 2 : ℝ) * a₀ ^ (-1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add (by linarith), show (1 / 2 : ℝ) + (-1 / 2) = 0 by norm_num,
        Real.rpow_zero]
    have h2 : (1 / 2 : ℝ) * a₀ ^ (1 / 2 : ℝ) * (2 * (2 * a₀) ^ (-1 / 2 : ℝ)) =
        (2 : ℝ) ^ (-1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by linarith)]
      calc _ = (2 : ℝ) ^ (-1 / 2 : ℝ) * (a₀ ^ (1 / 2 : ℝ) * a₀ ^ (-1 / 2 : ℝ)) := by ring
        _ = (2 : ℝ) ^ (-1 / 2 : ℝ) := by rw [ha_cancel, mul_one]
    have h2le : (2 : ℝ) ^ (-1 / 2 : ℝ) ≤ 3 / 4 := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        ← Real.sqrt_eq_rpow]
      exact (inv_anti₀ (by norm_num) ((Real.le_sqrt (by norm_num) (by norm_num)).mpr
        (by norm_num) : (4 / 3 : ℝ) ≤ Real.sqrt 2)).trans_eq (by norm_num)
    rw [hint_eq, mul_sub, show (1 / 2 : ℝ) * a₀ ^ (1 / 2 : ℝ) * (2 * a₀ ^ (-1 / 2 : ℝ)) =
      a₀ ^ (1 / 2 : ℝ) * a₀ ^ (-1 / 2 : ℝ) by ring, ha_cancel, h2]; linarith
  set L : ℝ := (2 * a₀) ^ (-((p : ℝ) / 2)) * (2 / (1 + c)) ^ (((n : ℝ) - 1) / 2)
  have hint_full := integrableOn_bayesFactorBayarri hn hpn' hb₀
  have hsub_int : L * ∫ g in Set.Ioc (a₀ - 1) (2 * a₀ - 1), (1 + g) ^ (-3 / 2 : ℝ) ≤
      ∫ g in Set.Ioc (a₀ - 1) (2 * a₀ - 1), gPriorKernel n p b g * (1 + g) ^ (-3 / 2 : ℝ) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hdom_sub.const_mul L) (hint_full.mono_set hsub) measurableSet_Ioc
      fun g hg ↦ ?_
    have hk := gPriorKernel_ge_of_le_of_b_le (p := p) hn hb₀ hbc hc₁ (by linarith [hg.1]) hg.2
    rw [show 1 + (2 * a₀ - 1) = 2 * a₀ by ring] at hk
    exact mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg (by linarith [hg.1]) _)
  have hfull_ge : ∫ g in Set.Ioc (a₀ - 1) (2 * a₀ - 1),
        gPriorKernel n p b g * (1 + g) ^ (-3 / 2 : ℝ) ≤
      ∫ g in Set.Ioi (a₀ - 1), gPriorKernel n p b g * (1 + g) ^ (-3 / 2 : ℝ) := by
    refine setIntegral_mono_set hint_full ?_ hsub.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with g hg
    have hg0 : 0 ≤ g := by linarith [mem_Ioi.mp hg]
    exact mul_nonneg (gPriorKernel_pos hb₀ hg0).le (Real.rpow_nonneg (by linarith) _)
  rw [bayesFactorBayarri_def]
  calc (1 / 4 : ℝ) * (2 * a₀) ^ (-((p : ℝ) / 2)) * (2 / (1 + c)) ^ (((n : ℝ) - 1) / 2)
      = (1 / 4 : ℝ) * L := by dsimp [L]; ring
    _ ≤ ((1 / 2 : ℝ) * a₀ ^ (1 / 2 : ℝ) *
          ∫ g in Set.Ioc (a₀ - 1) (2 * a₀ - 1), (1 + g) ^ (-3 / 2 : ℝ)) * L :=
        mul_le_mul_of_nonneg_right hsub_val (by dsimp [L]; positivity)
    _ = (1 / 2 : ℝ) * a₀ ^ (1 / 2 : ℝ) *
          (L * ∫ g in Set.Ioc (a₀ - 1) (2 * a₀ - 1), (1 + g) ^ (-3 / 2 : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hsub_int.trans hfull_ge) (by positivity)

/-- Sublinear alternative-scale lower bound for `bayesFactorZS n p b`. -/
theorem bayesFactorZS_ge_of_b_le {n p : ℕ} {b c : ℝ} (hn : 1 ≤ n) (hb₀ : 0 < b) (hbc : b ≤ c)
    (hc₁ : c < 1) :
    (4 * Real.Gamma (1 / 2) * Real.exp (1 / 2))⁻¹ * (3 * (n : ℝ)) ^ (-((p : ℝ) / 2)) *
        (2 / (1 + c)) ^ (((n : ℝ) - 1) / 2) ≤
      bayesFactorZS n p b := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1c : 0 < 1 + c := by linarith [lt_of_lt_of_le hb₀ hbc]
  have hint_full := integrableOn_bayesFactorZS (p := p) hn hb₀
  have hsub : Set.Ioc (n : ℝ) (2 * (n : ℝ)) ⊆ Set.Ioi 0 := fun _ hg ↦ lt_of_lt_of_le hn_pos hg.1.le
  set L : ℝ := (3 * (n : ℝ)) ^ (-((p : ℝ) / 2)) * (2 / (1 + c)) ^ (((n : ℝ) - 1) / 2)
  set w₀ : ℝ := (2 * (n : ℝ)) ^ (-3 / 2 : ℝ) * Real.exp (-1 / 2)
  have hsub_int := setIntegral_Ioc_ge_const (by linarith : (n : ℝ) ≤ 2 * (n : ℝ))
    (hint_full.mono_set hsub) fun g hg ↦ by
    have hk := gPriorKernel_ge_on_Ioc_n_two_n (p := p) hn hb₀ hbc hc₁ hg
    have hg0 : 0 < g := lt_trans hn_pos hg.1
    have hg_rpow := Real.rpow_le_rpow_of_nonpos hg0 hg.2 (by norm_num : (-3 / 2 : ℝ) ≤ 0)
    have hg_exp : Real.exp (-1 / 2) ≤ Real.exp (-(n : ℝ) / (2 * g)) := by
      rw [Real.exp_le_exp, show (-1 / 2 : ℝ) = -(n : ℝ) / (2 * (n : ℝ)) by
        field_simp [hn_pos.ne'], neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hn_pos.le (by positivity) (by linarith [hg.1])
    have hw_nn : 0 ≤ w₀ := mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
    have hw_le : w₀ ≤ g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * g)) :=
      mul_le_mul hg_rpow hg_exp (Real.exp_pos _).le (Real.rpow_nonneg hg0.le _)
    rw [mul_assoc]
    exact mul_le_mul hk hw_le hw_nn (gPriorKernel_pos hb₀ hg0.le).le
  have hfull_ge : ∫ g in Set.Ioc (n : ℝ) (2 * (n : ℝ)),
        gPriorKernel n p b g * g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * g)) ≤
      ∫ g in Set.Ioi 0,
        gPriorKernel n p b g * g ^ (-3 / 2 : ℝ) * Real.exp (-(n : ℝ) / (2 * g)) := by
    refine setIntegral_mono_set hint_full ?_ hsub.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with g hg
    have hg0 : 0 < g := mem_Ioi.mp hg
    exact mul_nonneg (mul_nonneg (gPriorKernel_pos hb₀ hg0.le).le (by positivity))
      (Real.exp_pos _).le
  have hpre : ((n : ℝ) / 2) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) * ((2 * (n : ℝ) - (n : ℝ)) * w₀) =
      (4 * Real.Gamma (1 / 2) * Real.exp (1 / 2))⁻¹ := by
    have hG_ne : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    dsimp [w₀]
    rw [show 2 * (n : ℝ) - (n : ℝ) = (n : ℝ) by ring, Real.div_rpow hn_pos.le (by norm_num),
      Real.mul_rpow (by norm_num) hn_pos.le, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
      Real.exp_neg]
    have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-3 / 2 : ℝ) = 2⁻¹ := by
      rw [← Real.rpow_add (by norm_num), show (1 / 2 : ℝ) + (-3 / 2) = -1 by norm_num,
        Real.rpow_neg_one]
    have hn_pow : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) * (n : ℝ) ^ (-3 / 2 : ℝ) = 1 := by
      conv_lhs => lhs; rhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
    have h2' : (2 : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    calc (n : ℝ) ^ (1 / 2 : ℝ) / (2 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) *
          ((n : ℝ) * ((2 : ℝ) ^ (-3 / 2 : ℝ) * (n : ℝ) ^ (-3 / 2 : ℝ) * (Real.exp (1 / 2))⁻¹))
        = (((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) * (n : ℝ) ^ (-3 / 2 : ℝ)) *
            ((2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-3 / 2 : ℝ))) /
            ((2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2) *
              Real.exp (1 / 2)) := by field_simp [hG_ne, h2']
      _ = (4 * Real.Gamma (1 / 2) * Real.exp (1 / 2))⁻¹ := by
          rw [hn_pow, h2, ← Real.rpow_add (by norm_num),
            show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
          field_simp [hG_ne]; ring
  rw [bayesFactorZS_def]
  calc (4 * Real.Gamma (1 / 2) * Real.exp (1 / 2))⁻¹ * (3 * (n : ℝ)) ^ (-((p : ℝ) / 2)) *
        (2 / (1 + c)) ^ (((n : ℝ) - 1) / 2)
      = ((n : ℝ) / 2) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) *
          ((2 * (n : ℝ) - (n : ℝ)) * (L * w₀)) := by
        rw [← hpre]; dsimp [L]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hsub_int.trans hfull_ge) (by positivity)

/-- Sublinear alternative-scale lower bound for `bayesFactorLiang n p b`. -/
theorem bayesFactorLiang_ge_of_b_le {n p : ℕ} {b c : ℝ} (hn : 1 ≤ n) (hb₀ : 0 < b) (hbc : b ≤ c)
    (hc₁ : c < 1) :
    (1 / 2 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) * (3 * (n : ℝ)) ^ (-((p : ℝ) / 2)) *
        (2 / (1 + c)) ^ (((n : ℝ) - 1) / 2) ≤
      bayesFactorLiang n p b := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1c : 0 < 1 + c := by linarith [lt_of_lt_of_le hb₀ hbc]
  have hint_full := integrableOn_bayesFactorLiang (p := p) hn hb₀
  have hsub : Set.Ioc (n : ℝ) (2 * (n : ℝ)) ⊆ Set.Ioi 0 := fun _ hg ↦ lt_of_lt_of_le hn_pos hg.1.le
  set L : ℝ := (3 : ℝ) ^ (-3 / 2 : ℝ) * (3 * (n : ℝ)) ^ (-((p : ℝ) / 2)) *
    (2 / (1 + c)) ^ (((n : ℝ) - 1) / 2)
  have hsub_int := setIntegral_Ioc_ge_const (by linarith : (n : ℝ) ≤ 2 * (n : ℝ))
    (hint_full.mono_set hsub) fun g hg ↦ by
    have hg0 : 0 ≤ g := (lt_trans hn_pos hg.1).le
    have hk := gPriorKernel_ge_on_Ioc_n_two_n (p := p) hn hb₀ hbc hc₁ hg
    have hgn : (3 : ℝ) ^ (-3 / 2 : ℝ) ≤ (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [(div_le_iff₀ hn_pos).mpr hg.2])
        (by norm_num)
    calc L = ((3 * (n : ℝ)) ^ (-((p : ℝ) / 2)) * (2 / (1 + c)) ^ (((n : ℝ) - 1) / 2)) *
            (3 : ℝ) ^ (-3 / 2 : ℝ) := by dsimp [L]; ring
      _ ≤ gPriorKernel n p b g * (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ) :=
          mul_le_mul hk hgn (Real.rpow_nonneg (by norm_num) _) (gPriorKernel_pos hb₀ hg0).le
  have hfull_ge : ∫ g in Set.Ioc (n : ℝ) (2 * (n : ℝ)),
        gPriorKernel n p b g * (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ) ≤
      ∫ g in Set.Ioi 0, gPriorKernel n p b g * (1 + g / (n : ℝ)) ^ (-3 / 2 : ℝ) := by
    refine setIntegral_mono_set hint_full ?_ hsub.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with g hg
    have hg0 : 0 < g := mem_Ioi.mp hg
    exact mul_nonneg (gPriorKernel_pos hb₀ hg0.le).le (Real.rpow_nonneg (by positivity) _)
  rw [bayesFactorLiang_def]
  calc (1 / 2 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) * (3 * (n : ℝ)) ^ (-((p : ℝ) / 2)) *
        (2 / (1 + c)) ^ (((n : ℝ) - 1) / 2)
      = (1 / (2 * (n : ℝ))) * ((2 * (n : ℝ) - (n : ℝ)) * L) := by
        dsimp [L]; field_simp [hn_pos.ne']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hsub_int.trans hfull_ge) (by positivity)

end SublinearAltBounds

end SublinearBounds

end Papers.arxiv_2505_11705

end


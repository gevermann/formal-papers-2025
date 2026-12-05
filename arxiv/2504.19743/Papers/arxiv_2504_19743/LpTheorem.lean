module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjun Jin, "Generalized Hilbert matrix
   operators acting on weighted sequence spaces", arXiv:2504.19743,
   https://arxiv.org/abs/2504.19743. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19743.LpLowerBound

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Necessity and Sharp Norm Theorem (Theorem 1.3) for $H_\mu^{\alpha,\beta}$ on Weighted $\ell^p$

This module formalizes Proposition 3.2 and Theorem 1.3 of the paper:

* `constMeasLp_lt_top_and_le_norm_of_bounded` (**Proposition 3.2**): if
  $H_\mu^{\alpha,\beta} : \ell_{w_1}^p \to \ell_{w_2}^p$ is well-defined and bounded, then
  $\mathcal{C}_\mu(\beta, p) < \infty$ and $\|H_\mu^{\alpha,\beta}\| \ge \mathcal{C}_\mu(\beta, p)$.
* `genHilbertOp_bounded_lp_iff` and `norm_genHilbertOp_lp_eq` (**Theorem 1.3**):
  complete characterization of boundedness and exact operator norm
  $\|H_\mu^{\alpha,\beta}\| = \mathcal{C}_\mu(\beta, p)$ for $1 \le p < \infty$.

## Source correspondence

* `GH-25-R-2-sub.tex`:
  - `\label{ii}` (Proposition 3.2): `constMeasLp_lt_top_and_le_norm_of_bounded`.
  - `\label{main}` (Theorem 1.3): `genHilbertOp_bounded_lp_iff`, `norm_genHilbertOp_lp_eq`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2504_19743

section LpMainTheorem

/-- **Proposition 3.2**: if $H_\mu^{\alpha,\beta}$ is well-defined and bounded
from $\ell_{w_1}^p$ into $\ell_{w_2}^p$, then $\mathcal{C}_\mu(\beta, p) < \infty$ and
$\mathcal{C}_\mu(\beta, p) \le \|H_\mu^{\alpha,\beta}\|$. -/
theorem constMeasLp_lt_top_and_le_norm_of_bounded {μ : Measure ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Ioo (0 : ℝ) 1))]
    {α β p : ℝ} (hα : -1 < α) (hβ : -1 < β) (hβα : -1 < β - α) (hp : 1 ≤ p)
    [Fact (∀ n, 0 < weightLp1 α β p n)] [Fact (∀ n, 0 < weightLp2 α β p n)] [Fact (1 ≤ p)]
    (hwd : WellDefinedGenHilbertLp μ α β (weightLp1 α β p) p)
    (hbdd : IsBoundedWeightedLpOp (weightLp1 α β p) (weightLp2 α β p) p (genHilbertOp μ α β)) :
    constMeasLp μ β p < ⊤ ∧ constMeasLpReal μ β p ≤ ‖hbdd.toCLM‖ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hβ1 : 0 < β + 1 := by linarith
  have h_rho_delta : ∀ (ρ δ : ℝ), 0 < ρ → ρ < 1 / 2 → 0 < δ → δ < 1 / 2 →
      (1 - ρ) ^ (2 + 1 / p) *
        (∫ t in Set.Icc δ (1 - δ), constMeasLpIntegrand β p t ∂μ) ≤ ‖hbdd.toCLM‖ := by
    intro ρ δ hρ0 hρ1 hδ0 hδ1
    have h1ρ : 0 < 1 - ρ := by linarith
    have hfin_cc : IsFiniteMeasure (μ.restrict (Set.Icc δ (1 - δ))) := by
      refine ⟨lt_of_le_of_lt ?_ (measure_lt_top (μ.restrict (Set.Ioo (0 : ℝ) 1)) Set.univ)⟩
      simp only [Measure.restrict_apply_univ]
      exact measure_mono fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨N₀, hN₀⟩ := claim_lower_bound_majorantIntegral μ hα hβ hβα hp hρ0 hρ1 hδ0 hδ1
    obtain ⟨eps₁, heps₁_pos, heps₁_lt, htail⟩ :=
      exists_eps_tail_rpow_series_ge hp hβ hρ0 (by linarith) N₀
    let epsSeq : ℕ → ℝ := fun k ↦ eps₁ / ((k : ℝ) + 1)
    have heps_pos : ∀ k : ℕ, 0 < epsSeq k := fun k ↦ by dsimp [epsSeq]; positivity
    have heps_le : ∀ k : ℕ, epsSeq k ≤ eps₁ := fun k ↦
      div_le_self heps₁_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have h_step : ∀ k : ℕ,
        (1 - ρ) ^ (2 + 1 / p) *
          (∫ t in Set.Icc δ (1 - δ),
            (1 - t) ^ (-(1 - 1 / p) * (β + 1) + epsSeq k) *
              t ^ (-(1 / p) * (β + 1) - epsSeq k) ∂μ) ≤ ‖hbdd.toCLM‖ := by
      intro k
      set eps : ℝ := epsSeq k
      have heps0 : 0 < eps := heps_pos k
      have heps1 : eps < (1 / p) * (β + 1) := (heps_le k).trans_lt heps₁_lt
      let a : WeightedSeqLp (weightLp1 α β p) p :=
        ⟨testSeqLp α β p eps, memWeightedSeqLp_testSeqLp hα hβ hp0 heps0⟩
      have ha_ne : a ≠ 0 := by
        intro h0
        have h00 := DFunLike.congr_fun h0 0
        rw [WeightedSeqLp.zero_apply] at h00
        have hpos := testSeqLpReal_pos hα hβ p eps 0
        have hre := congrArg Complex.re h00
        change (testSeqLp α β p eps 0).re = (0 : ℂ).re at hre
        rw [testSeqLp_def, Complex.ofReal_re, Complex.zero_re] at hre
        linarith
      have hsumA : ∀ n : ℕ, Summable fun m : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) 1,
          genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ ∂μ := by
        intro n
        have hwd_n := hwd a a.mem n
        have hcongr : (fun m : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) 1,
            genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ ∂μ) =
            fun m : ℕ ↦ Complex.re (genHilbertTerm μ α β a n m) := by
          ext m
          have ha_m : a m = ((testSeqLpReal α β p eps m : ℝ) : ℂ) := rfl
          have hterm_eq : genHilbertTerm μ α β a n m =
              ((∫ t in Set.Ioo (0 : ℝ) 1, genHilbertKernel α β m n * t ^ m * (1 - t) ^ n *
                testSeqLpReal α β p eps m ∂μ : ℝ) : ℂ) := by
            rw [genHilbertTerm_def, ← integral_complex_ofReal]
            refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
            rw [ha_m]; simp only [Complex.ofReal_mul]
          rw [hterm_eq, Complex.ofReal_re]
          refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
          rw [ha_m, Complex.norm_real,
            Real.norm_of_nonneg (testSeqLpReal_pos hα hβ p eps m).le]
        rw [hcongr]
        exact Complex.reCLM.summable hwd_n
      let I_eps : ℝ := ∫ t in Set.Icc δ (1 - δ),
        (1 - t) ^ (-(1 - 1 / p) * (β + 1) + eps) *
          t ^ (-(1 / p) * (β + 1) - eps) ∂μ
      have hI_nonneg : 0 ≤ I_eps := setIntegral_nonneg measurableSet_Icc fun t ht ↦
        mul_nonneg (Real.rpow_nonneg (by linarith [ht.2]) _)
          (Real.rpow_nonneg (by linarith [ht.1]) _)
      have hTa_rpow : (1 - ρ) ^ (2 * p + 1) * I_eps ^ p * ‖a‖ ^ p ≤ ‖hbdd.toCLM a‖ ^ p := by
        have hnorm_Ta := (hbdd.toCLM a).norm_rpow_eq_tsum
        have htail_Ta : (∑' n : ℕ, weightLp2 α β p (n + (N₀ + 1)) *
            ‖hbdd.toCLM a (n + (N₀ + 1))‖ ^ p) ≤ ‖hbdd.toCLM a‖ ^ p := by
          rw [hnorm_Ta, ← (hbdd.toCLM a).summable.sum_add_tsum_nat_add (N₀ + 1)]
          exact le_add_of_nonneg_left (Finset.sum_nonneg fun n _ ↦
            mul_nonneg (weightLp2_pos hβ hβα p n).le (Real.rpow_nonneg (norm_nonneg _) _))
        have hterm_Ta : ∀ n : ℕ,
            (1 - ρ) ^ (2 * p) * I_eps ^ p *
              (weightLp1 α β p (n + (N₀ + 1)) * ‖a (n + (N₀ + 1))‖ ^ p) ≤
            weightLp2 α β p (n + (N₀ + 1)) * ‖hbdd.toCLM a (n + (N₀ + 1))‖ ^ p := by
          intro n
          set m : ℕ := n + (N₀ + 1)
          have hm_ge : N₀ ≤ m := by omega
          have hclaim := hN₀ eps heps0 heps1 m hm_ge (hsumA m)
          have hTa_m : ‖hbdd.toCLM a m‖ = majorantIntegral μ α β (testSeqLp α β p eps) m := by
            rw [hbdd.toCLM_apply]
            have hof := genHilbertOp_ofReal_eq_majorantIntegral μ α β
              (fun k ↦ (testSeqLpReal_pos hα hβ p eps k).le) m
            change ‖genHilbertOp μ α β (fun k ↦ ((testSeqLpReal α β p eps k : ℝ) : ℂ)) m‖ = _
            rw [hof, Complex.norm_real,
              Real.norm_of_nonneg (majorantIntegral_nonneg hα hβ hβα μ _ m)]
            rfl
          have hpow := Real.rpow_le_rpow
            (mul_nonneg (mul_nonneg (sq_nonneg _)
              (mul_nonneg (Real.rpow_nonneg (weightLp1_pos hα hβ p m).le _)
                (testSeqLpReal_pos hα hβ p eps m).le)) hI_nonneg)
            hclaim hp0.le
          have h_lhs_rpow :
              ((1 - ρ) ^ 2 * (weightLp1 α β p m ^ (1 / p) * testSeqLpReal α β p eps m) *
                  I_eps) ^ p =
                ((1 - ρ) ^ (2 * p) * I_eps ^ p) *
                  (weightLp1 α β p m * testSeqLpReal α β p eps m ^ p) := by
            rw [Real.mul_rpow (mul_nonneg (sq_nonneg _)
                  (mul_nonneg (Real.rpow_nonneg (weightLp1_pos hα hβ p m).le _)
                    (testSeqLpReal_pos hα hβ p eps m).le)) hI_nonneg,
              Real.mul_rpow (sq_nonneg _)
                (mul_nonneg (Real.rpow_nonneg (weightLp1_pos hα hβ p m).le _)
                  (testSeqLpReal_pos hα hβ p eps m).le),
              Real.mul_rpow (Real.rpow_nonneg (weightLp1_pos hα hβ p m).le _)
                (testSeqLpReal_pos hα hβ p eps m).le,
              ← Real.rpow_mul (weightLp1_pos hα hβ p m).le,
              one_div_mul_cancel hp0.ne', Real.rpow_one,
              ← Real.rpow_natCast (1 - ρ) 2, ← Real.rpow_mul h1ρ.le]
            have h2p : (2 : ℕ) * p = 2 * p := by norm_num
            rw [h2p]; ring
          have h_rhs_rpow :
              (weightLp2 α β p m ^ (1 / p) *
                  majorantIntegral μ α β (testSeqLp α β p eps) m) ^ p =
                weightLp2 α β p m * majorantIntegral μ α β (testSeqLp α β p eps) m ^ p := by
            rw [Real.mul_rpow (Real.rpow_nonneg (weightLp2_pos hβ hβα p m).le _)
                (majorantIntegral_nonneg hα hβ hβα μ _ m),
              ← Real.rpow_mul (weightLp2_pos hβ hβα p m).le,
              one_div_mul_cancel hp0.ne', Real.rpow_one]
          have ha_norm : ‖a m‖ = testSeqLpReal α β p eps m := by
            change ‖((testSeqLpReal α β p eps m : ℝ) : ℂ)‖ = _
            rw [Complex.norm_real,
              Real.norm_of_nonneg (testSeqLpReal_pos hα hβ p eps m).le]
          rw [ha_norm, hTa_m, ← h_lhs_rpow, ← h_rhs_rpow]
          exact hpow
        have htail_a := htail eps heps0 (heps_le k)
        have hsum_tail_a : (∑' n : ℕ, weightLp1 α β p (n + (N₀ + 1)) * ‖a (n + (N₀ + 1))‖ ^ p) =
            ∑' n : ℕ, (((n + N₀ + 1 : ℕ) : ℝ) + β + 1) ^ (-1 - p * eps) := by
          refine tsum_congr fun n ↦ ?_
          change weightLp1 α β p (n + (N₀ + 1)) * ‖testSeqLp α β p eps (n + (N₀ + 1))‖ ^ p = _
          rw [weightLp1_mul_norm_testSeqLp_rpow hα hβ hp0 eps (n + (N₀ + 1)), ← Nat.add_assoc]
        have hsum_all_a : (∑' n : ℕ, ((n : ℝ) + β + 1) ^ (-1 - p * eps)) = ‖a‖ ^ p := by
          rw [a.norm_rpow_eq_tsum]
          refine tsum_congr fun n ↦ ?_
          exact (weightLp1_mul_norm_testSeqLp_rpow hα hβ hp0 eps n).symm
        have hsum_lhs : Summable fun n : ℕ ↦
            (1 - ρ) ^ (2 * p) * I_eps ^ p *
              (weightLp1 α β p (n + (N₀ + 1)) * ‖a (n + (N₀ + 1))‖ ^ p) :=
          ((summable_nat_add_iff (N₀ + 1)).mpr a.summable).mul_left _
        have hsum_rhs : Summable fun n : ℕ ↦
            weightLp2 α β p (n + (N₀ + 1)) * ‖hbdd.toCLM a (n + (N₀ + 1))‖ ^ p :=
          (summable_nat_add_iff (N₀ + 1)).mpr (hbdd.toCLM a).summable
        calc
          (1 - ρ) ^ (2 * p + 1) * I_eps ^ p * ‖a‖ ^ p
            = ((1 - ρ) ^ (2 * p) * I_eps ^ p) * ((1 - ρ) * ‖a‖ ^ p) := by
              rw [Real.rpow_add h1ρ, Real.rpow_one]; ring
          _ ≤ ((1 - ρ) ^ (2 * p) * I_eps ^ p) *
                (∑' n : ℕ, weightLp1 α β p (n + (N₀ + 1)) * ‖a (n + (N₀ + 1))‖ ^ p) := by
              rw [hsum_tail_a, ← hsum_all_a]
              exact mul_le_mul_of_nonneg_left htail_a
                (mul_nonneg (Real.rpow_nonneg h1ρ.le _) (Real.rpow_nonneg hI_nonneg _))
          _ = ∑' n : ℕ, (1 - ρ) ^ (2 * p) * I_eps ^ p *
                (weightLp1 α β p (n + (N₀ + 1)) * ‖a (n + (N₀ + 1))‖ ^ p) :=
              (tsum_mul_left).symm
          _ ≤ ∑' n : ℕ, weightLp2 α β p (n + (N₀ + 1)) * ‖hbdd.toCLM a (n + (N₀ + 1))‖ ^ p :=
              Summable.tsum_le_tsum hterm_Ta hsum_lhs hsum_rhs
          _ ≤ ‖hbdd.toCLM a‖ ^ p := htail_Ta
      have hTa_norm : (1 - ρ) ^ (2 + 1 / p) * I_eps * ‖a‖ ≤ ‖hbdd.toCLM a‖ := by
        have h1 := Real.rpow_le_rpow
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg h1ρ.le _) (Real.rpow_nonneg hI_nonneg _))
            (Real.rpow_nonneg (norm_nonneg a) _)) hTa_rpow (by positivity : 0 ≤ 1 / p)
        rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg h1ρ.le _) (Real.rpow_nonneg hI_nonneg _))
            (Real.rpow_nonneg (norm_nonneg a) _),
          Real.mul_rpow (Real.rpow_nonneg h1ρ.le _) (Real.rpow_nonneg hI_nonneg _),
          ← Real.rpow_mul h1ρ.le, ← Real.rpow_mul hI_nonneg,
          ← Real.rpow_mul (norm_nonneg a), ← Real.rpow_mul (norm_nonneg _),
          mul_one_div_cancel hp0.ne', Real.rpow_one, Real.rpow_one, Real.rpow_one] at h1
        have hexp_rho : (2 * p + 1) * (1 / p) = 2 + 1 / p := by
          field_simp [hp0.ne']
        rwa [hexp_rho] at h1
      exact hbdd.le_norm_toCLM_of_witness ha_ne hTa_norm
    -- Dominated convergence as k → ∞ (epsSeq k → 0+)
    let F : ℕ → ℝ → ℝ := fun k t ↦
      (1 - t) ^ (-(1 - 1 / p) * (β + 1) + epsSeq k) * t ^ (-(1 / p) * (β + 1) - epsSeq k)
    have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) (μ.restrict (Set.Icc δ (1 - δ))) := by
      intro k
      have hcont : ContinuousOn (F k) (Set.Icc δ (1 - δ)) := by
        refine ContinuousOn.mul ?_ ?_
        · exact (continuous_const.sub continuous_id).continuousOn.rpow_const fun t ht ↦
            Or.inl (by dsimp at ht ⊢; linarith [ht.2])
        · exact continuous_id.continuousOn.rpow_const fun t ht ↦
            Or.inl (by dsimp at ht ⊢; linarith [ht.1])
      exact hcont.aestronglyMeasurable measurableSet_Icc
    let bound_fn : ℝ → ℝ := fun _ ↦ δ ^ (-(β + 1) - 2 * eps₁)
    have h_bound_int : Integrable bound_fn (μ.restrict (Set.Icc δ (1 - δ))) :=
      integrable_const _
    have hF_dom : ∀ k : ℕ, ∀ᵐ t ∂(μ.restrict (Set.Icc δ (1 - δ))), ‖F k t‖ ≤ bound_fn t := by
      intro k
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun t ht ↦ ?_
      dsimp [F, bound_fn]
      have ht_pos : 0 < t := by linarith [ht.1]
      have h1t_pos : 0 < 1 - t := by linarith [ht.2]
      have h1t_ge : δ ≤ 1 - t := by linarith [ht.2]
      have h1 : (1 - t) ^ (-(1 - 1 / p) * (β + 1) + epsSeq k) ≤
          δ ^ (-(1 - 1 / p) * (β + 1) - eps₁) := by
        have h_exp_le : -(1 - 1 / p) * (β + 1) - eps₁ ≤ -(1 - 1 / p) * (β + 1) + epsSeq k := by
          linarith [heps_pos k, heps₁_pos]
        have h_exp_nonpos : -(1 - 1 / p) * (β + 1) - eps₁ ≤ 0 := by
          have h1p : 0 ≤ 1 - 1 / p := sub_nonneg.mpr (div_le_self zero_le_one hp)
          have hterm_nn : 0 ≤ (1 - 1 / p) * (β + 1) := mul_nonneg h1p hβ1.le
          linarith [heps₁_pos]
        calc
          (1 - t) ^ (-(1 - 1 / p) * (β + 1) + epsSeq k)
            ≤ (1 - t) ^ (-(1 - 1 / p) * (β + 1) - eps₁) :=
              Real.rpow_le_rpow_of_exponent_ge h1t_pos (by linarith [ht.1]) h_exp_le
          _ ≤ δ ^ (-(1 - 1 / p) * (β + 1) - eps₁) :=
              Real.rpow_le_rpow_of_nonpos hδ0 h1t_ge h_exp_nonpos
      have h2 : t ^ (-(1 / p) * (β + 1) - epsSeq k) ≤ δ ^ (-(1 / p) * (β + 1) - eps₁) := by
        have h_exp_le : -(1 / p) * (β + 1) - eps₁ ≤ -(1 / p) * (β + 1) - epsSeq k := by
          linarith [heps_le k]
        have h_exp_nonpos : -(1 / p) * (β + 1) - eps₁ ≤ 0 := by
          have hterm_nn : 0 ≤ (1 / p) * (β + 1) := mul_nonneg (by positivity) hβ1.le
          linarith [heps₁_pos]
        calc
          t ^ (-(1 / p) * (β + 1) - epsSeq k)
            ≤ t ^ (-(1 / p) * (β + 1) - eps₁) :=
              Real.rpow_le_rpow_of_exponent_ge ht_pos (by linarith [ht.2]) h_exp_le
          _ ≤ δ ^ (-(1 / p) * (β + 1) - eps₁) :=
              Real.rpow_le_rpow_of_nonpos hδ0 ht.1 h_exp_nonpos
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg h1t_pos.le _)
        (Real.rpow_nonneg ht_pos.le _))]
      calc
        (1 - t) ^ (-(1 - 1 / p) * (β + 1) + epsSeq k) * t ^ (-(1 / p) * (β + 1) - epsSeq k)
          ≤ δ ^ (-(1 - 1 / p) * (β + 1) - eps₁) * δ ^ (-(1 / p) * (β + 1) - eps₁) :=
            mul_le_mul h1 h2 (Real.rpow_nonneg ht_pos.le _) (Real.rpow_nonneg hδ0.le _)
        _ = δ ^ (-(β + 1) - 2 * eps₁) := by
            rw [← Real.rpow_add hδ0]
            congr 1; ring
    have heps_tendsto : Tendsto epsSeq atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hF_lim : ∀ᵐ t ∂(μ.restrict (Set.Icc δ (1 - δ))),
        Tendsto (fun k : ℕ ↦ F k t) atTop (𝓝 (constMeasLpIntegrand β p t)) := by
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun t ht ↦ ?_
      dsimp [F]
      rw [constMeasLpIntegrand_def]
      have ht_pos : 0 < t := by linarith [ht.1]
      have h1t_pos : 0 < 1 - t := by linarith [ht.2]
      have h1 : Tendsto (fun k : ℕ ↦ (1 - t) ^ (-(1 - 1 / p) * (β + 1) + epsSeq k))
          atTop (𝓝 ((1 - t) ^ (-(1 - 1 / p) * (β + 1)))) := by
        have h := (tendsto_const_nhds (x := 1 - t)).rpow
          ((tendsto_const_nhds (x := -(1 - 1 / p) * (β + 1))).add heps_tendsto)
          (Or.inl h1t_pos.ne')
        simpa only [add_zero] using h
      have h2 : Tendsto (fun k : ℕ ↦ t ^ (-(1 / p) * (β + 1) - epsSeq k))
          atTop (𝓝 (t ^ (-(1 / p) * (β + 1)))) := by
        have h := (tendsto_const_nhds (x := t)).rpow
          ((tendsto_const_nhds (x := -(1 / p) * (β + 1))).sub heps_tendsto)
          (Or.inl ht_pos.ne')
        simpa only [sub_zero] using h
      exact h1.mul h2
    have h_dct :=
      tendsto_integral_of_dominated_convergence bound_fn hF_meas h_bound_int hF_dom hF_lim
    have h_mul_dct := h_dct.const_mul ((1 - ρ) ^ (2 + 1 / p))
    exact le_of_tendsto h_mul_dct (Eventually.of_forall h_step)
  -- Monotone convergence as δ → 0+
  have h_rho_only : ∀ (ρ : ℝ), 0 < ρ → ρ < 1 / 2 →
      constMeasLp μ β p ≤ ENNReal.ofReal (‖hbdd.toCLM‖ / (1 - ρ) ^ (2 + 1 / p)) := by
    intro ρ hρ0 hρ1
    have h1ρ : 0 < 1 - ρ := by linarith
    have h1ρ_pow_pos : 0 < (1 - ρ) ^ (2 + 1 / p) := Real.rpow_pos_of_pos h1ρ _
    let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 3)
    have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ by dsimp [δ]; positivity
    have hδ_lt : ∀ k : ℕ, δ k < 1 / 2 := fun k ↦ by
      dsimp [δ]
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    let g : ℕ → ℝ → ℝ≥0∞ := fun k ↦
      (Set.Icc (δ k) (1 - δ k)).indicator fun t ↦ ENNReal.ofReal (constMeasLpIntegrand β p t)
    have hg_meas : ∀ k : ℕ, Measurable (g k) := fun k ↦
      (ENNReal.measurable_ofReal.comp (measurable_constMeasLpIntegrand β p)).indicator
        measurableSet_Icc
    have hg_mono : Monotone g := by
      intro k l hkl t
      dsimp [g]
      have hδ_anti : δ l ≤ δ k := by
        dsimp [δ]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr)
      by_cases ht : t ∈ Set.Icc (δ k) (1 - δ k)
      · have htl : t ∈ Set.Icc (δ l) (1 - δ l) := ⟨hδ_anti.trans ht.1, by linarith [ht.2]⟩
        simp [ht, htl]
      · simp [ht]
    have hg_lim : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        Tendsto (fun k : ℕ ↦ g k t) atTop (𝓝 (ENNReal.ofReal (constMeasLpIntegrand β p t))) := by
      intro t ht
      have hδ_lim : Tendsto δ atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hev : ∀ᶠ k : ℕ in atTop, δ k < min t (1 - t) :=
        (tendsto_order.mp hδ_lim).2 (min t (1 - t)) (lt_min ht.1 (sub_pos.mpr ht.2))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with k hk
      have htk : t ∈ Set.Icc (δ k) (1 - δ k) :=
        ⟨(hk.trans_le (min_le_left _ _)).le, by linarith [hk.trans_le (min_le_right _ _)]⟩
      simp [g, htk]
    have hmct := lintegral_tendsto_of_tendsto_of_monotone (μ := μ.restrict (Set.Ioo (0 : ℝ) 1))
      (fun k ↦ (hg_meas k).aemeasurable)
      (Eventually.of_forall fun _ _ _ hkl ↦ hg_mono hkl _)
      (by rw [ae_restrict_iff' measurableSet_Ioo]; exact Eventually.of_forall hg_lim)
    rw [constMeasLp_def]
    refine le_of_tendsto hmct (Eventually.of_forall fun k ↦ ?_)
    have hδk_pos : 0 < δ k := hδ_pos k
    have hδk_lt : δ k < 1 / 2 := hδ_lt k
    have hsub : Set.Icc (δ k) (1 - δ k) ⊆ Set.Ioo (0 : ℝ) 1 :=
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hlint_eq : (∫⁻ t in Set.Ioo (0 : ℝ) 1, g k t ∂μ) =
        ∫⁻ t in Set.Icc (δ k) (1 - δ k), ENNReal.ofReal (constMeasLpIntegrand β p t) ∂μ := by
      dsimp [g]
      rw [lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
        Set.inter_eq_left.mpr hsub]
    rw [hlint_eq]
    have h_int_cc := h_rho_delta ρ (δ k) hρ0 hρ1 hδk_pos hδk_lt
    have h_div_cc : (∫ t in Set.Icc (δ k) (1 - δ k), constMeasLpIntegrand β p t ∂μ) ≤
        ‖hbdd.toCLM‖ / (1 - ρ) ^ (2 + 1 / p) :=
      (le_div_iff₀' h1ρ_pow_pos).mpr h_int_cc
    have hfin_cc : IsFiniteMeasure (μ.restrict (Set.Icc (δ k) (1 - δ k))) := by
      refine ⟨lt_of_le_of_lt ?_ (measure_lt_top (μ.restrict (Set.Ioo (0 : ℝ) 1)) Set.univ)⟩
      simp only [Measure.restrict_apply_univ]
      exact measure_mono hsub
    have hint_on_cc : IntegrableOn (constMeasLpIntegrand β p) (Set.Icc (δ k) (1 - δ k)) μ := by
      rw [IntegrableOn]
      refine Integrable.of_bound (measurable_constMeasLpIntegrand β p).aestronglyMeasurable
        (δ k ^ (-(β + 1))) ?_
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun t ht ↦ ?_
      rw [Real.norm_of_nonneg (constMeasLpIntegrand_nonneg β p (hsub ht)), constMeasLpIntegrand_def]
      have h1 : (1 - t) ^ (-(1 - 1 / p) * (β + 1)) ≤ δ k ^ (-(1 - 1 / p) * (β + 1)) := by
        have h1p : 0 ≤ 1 - 1 / p := sub_nonneg.mpr (div_le_self zero_le_one hp)
        have hexp1 : -(1 - 1 / p) * (β + 1) ≤ 0 := by nlinarith [h1p, hβ1]
        exact Real.rpow_le_rpow_of_nonpos hδk_pos (by linarith [ht.2]) hexp1
      have h2 : t ^ (-(1 / p) * (β + 1)) ≤ δ k ^ (-(1 / p) * (β + 1)) := by
        have hexp2 : -(1 / p) * (β + 1) ≤ 0 := by
          have h1p : 0 ≤ 1 / p := one_div_nonneg.mpr hp0.le
          nlinarith [h1p, hβ1]
        exact Real.rpow_le_rpow_of_nonpos hδk_pos ht.1 hexp2
      calc
        (1 - t) ^ (-(1 - 1 / p) * (β + 1)) * t ^ (-(1 / p) * (β + 1))
          ≤ δ k ^ (-(1 - 1 / p) * (β + 1)) * δ k ^ (-(1 / p) * (β + 1)) :=
            mul_le_mul h1 h2 (Real.rpow_nonneg (by linarith [ht.1]) _)
              (Real.rpow_nonneg hδk_pos.le _)
        _ = δ k ^ (-(β + 1)) := by
            rw [← Real.rpow_add hδk_pos]; congr 1; ring
    have hae_cc : ∀ᵐ t ∂(μ.restrict (Set.Icc (δ k) (1 - δ k))),
        0 ≤ constMeasLpIntegrand β p t := by
      rw [ae_restrict_iff' measurableSet_Icc]
      exact Eventually.of_forall fun t ht ↦ constMeasLpIntegrand_nonneg β p (hsub ht)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on_cc hae_cc]
    exact ENNReal.ofReal_le_ofReal h_div_cc
  have hfin : constMeasLp μ β p < ⊤ :=
    (h_rho_only (1 / 4) (by norm_num) (by norm_num)).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hfin, ?_⟩
  -- Let ρ = 1 / (k + 3) → 0+
  let ρ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 3)
  have hρ_pos : ∀ k : ℕ, 0 < ρ k := fun k ↦ by dsimp [ρ]; positivity
  have hρ_lt : ∀ k : ℕ, ρ k < 1 / 2 := fun k ↦ by
    dsimp [ρ]
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h_real_seq : ∀ k : ℕ,
      constMeasLpReal μ β p ≤ ‖hbdd.toCLM‖ / (1 - ρ k) ^ (2 + 1 / p) := by
    intro k
    have h1 := h_rho_only (ρ k) (hρ_pos k) (hρ_lt k)
    rw [← toReal_constMeasLp hfin]
    have h1ρ : 0 < 1 - ρ k := by linarith [hρ_lt k]
    have h_rhs_nn : 0 ≤ ‖hbdd.toCLM‖ / (1 - ρ k) ^ (2 + 1 / p) :=
      div_nonneg (norm_nonneg _) (Real.rpow_nonneg h1ρ.le _)
    exact (ENNReal.le_ofReal_iff_toReal_le hfin.ne h_rhs_nn).mp h1
  have hρ_lim : Tendsto ρ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h_rhs_lim : Tendsto (fun k : ℕ ↦ ‖hbdd.toCLM‖ / (1 - ρ k) ^ (2 + 1 / p))
      atTop (𝓝 ‖hbdd.toCLM‖) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 - ρ k) ^ (2 + 1 / p)) atTop (𝓝 1) := by
      have h0 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hρ_lim).rpow
        (tendsto_const_nhds (x := 2 + 1 / p)) (Or.inl (by norm_num : (1 : ℝ) - 0 ≠ 0))
      simpa only [sub_zero, Real.one_rpow] using h0
    have h2 : Tendsto (fun k : ℕ ↦ ‖hbdd.toCLM‖ * ((1 - ρ k) ^ (2 + 1 / p))⁻¹)
        atTop (𝓝 (‖hbdd.toCLM‖ * 1⁻¹)) :=
      tendsto_const_nhds.mul (h1.inv₀ one_ne_zero)
    simpa only [div_eq_mul_inv, inv_one, mul_one] using h2
  exact ge_of_tendsto h_rhs_lim (Eventually.of_forall h_real_seq)

/-- **Theorem 1.3 (`\label{main}`, boundedness equivalence)**: let $\mu$ be a positive finite
Borel measure on $(0, 1)$, $1 \le p < \infty$, and $\alpha, \beta > -1$, $\beta - \alpha > -1$.
Then $H_\mu^{\alpha,\beta}$ is well-defined and bounded from $\ell_{w_1}^p$ into $\ell_{w_2}^p$
if and only if $\mathcal{C}_\mu(\beta, p) < \infty$. -/
theorem genHilbertOp_bounded_lp_iff {μ : Measure ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Ioo (0 : ℝ) 1))]
    {α β p : ℝ} (hα : -1 < α) (hβ : -1 < β) (hβα : -1 < β - α) (hp : 1 ≤ p)
    [Fact (∀ n, 0 < weightLp1 α β p n)] [Fact (∀ n, 0 < weightLp2 α β p n)] [Fact (1 ≤ p)] :
    (WellDefinedGenHilbertLp μ α β (weightLp1 α β p) p ∧
      IsBoundedWeightedLpOp (weightLp1 α β p) (weightLp2 α β p) p (genHilbertOp μ α β)) ↔
      constMeasLp μ β p < ⊤ :=
  ⟨fun ⟨hwd, hbdd⟩ ↦ (constMeasLp_lt_top_and_le_norm_of_bounded hα hβ hβα hp hwd hbdd).1,
    fun hfin ↦ ⟨(isBoundedWeightedLpOp_genHilbertOp hα hβ hβα hp hfin).1,
      (isBoundedWeightedLpOp_genHilbertOp hα hβ hβα hp hfin).2.1⟩⟩

/-- **Theorem 1.3 (`\label{main}`, exact operator norm)**: when $H_\mu^{\alpha,\beta}$ is
bounded from $\ell_{w_1}^p$ into $\ell_{w_2}^p$, its operator norm equals
$\mathcal{C}_\mu(\beta, p)$. -/
theorem norm_genHilbertOp_lp_eq {μ : Measure ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Ioo (0 : ℝ) 1))]
    {α β p : ℝ} (hα : -1 < α) (hβ : -1 < β) (hβα : -1 < β - α) (hp : 1 ≤ p)
    [Fact (∀ n, 0 < weightLp1 α β p n)] [Fact (∀ n, 0 < weightLp2 α β p n)] [Fact (1 ≤ p)]
    (hwd : WellDefinedGenHilbertLp μ α β (weightLp1 α β p) p)
    (hbdd : IsBoundedWeightedLpOp (weightLp1 α β p) (weightLp2 α β p) p (genHilbertOp μ α β)) :
    ‖hbdd.toCLM‖ = constMeasLpReal μ β p := by
  have hfin := (constMeasLp_lt_top_and_le_norm_of_bounded hα hβ hβα hp hwd hbdd).1
  have hle : ‖hbdd.toCLM‖ ≤ constMeasLpReal μ β p :=
    hbdd.norm_toCLM_le (constMeasLpReal_nonneg μ β p)
      (isBoundedWeightedLpOp_genHilbertOp hα hβ hβα hp hfin).2.2
  have hge : constMeasLpReal μ β p ≤ ‖hbdd.toCLM‖ :=
    (constMeasLp_lt_top_and_le_norm_of_bounded hα hβ hβα hp hwd hbdd).2
  exact le_antisymm hle hge

end LpMainTheorem

end Papers.arxiv_2504_19743

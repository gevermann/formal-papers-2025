module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiyuan Cui, Fuzhou Gong, "The log-Sobolev
   inequality and correlation functions for the renormalization of 1D Ising model",
   arXiv:2510.01950, https://arxiv.org/abs/2510.01950. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01950.KernelBounds
public import PaperLib.Analysis.ODE.BihariOsgood

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.ZetaValues
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Operator Trace Bounds, Hilbert–Schmidt Estimates, and Bellman–Grönwall Inequality

Formalizes Corollary `\label{cor:trest}` (`\label{eq:trespt}`, L461–485) and Lemma
`\label{lem:3.2}` (L489–498) of Kaiyuan Cui and Fuzhou Gong (`arXiv:2510.01950v1`), including the
Case-1 disproof `not_qPartialHalfNormSq_half_eq` of the spurious halved series identity
`= (1/2) ∑ ...` at L466 and the exact Hilbert–Schmidt bound `‖Q_{∂ρ}^{1/2}‖₂² ≤ 1 / (48 ρ²)`
(`qPartialHalfNormSq_le`) for the true (unhalved) norm square `qPartialHalfNormSq ρ`.

## Main declarations

* `trQ_le`, `trQ_le_rpow_three_fourths`, `trQ_ge_of_mem_Ioo` (`\label{cor:trest}`, L465)
* `qPartialHalfVec_L2_normSq`, `tsum_qPartialHalfVec_L2_normSq`, `qPartialHalfNormSq_pos`,
  `not_qPartialHalfNormSq_half_eq`, `qPartialHalfNormSq_le` (`\label{cor:trest}`, L466)
* `gronwall_le_add_integral_exp` (`\label{lem:3.2}`, L489–498)
-/

open MeasureTheory Filter Set Real
open scoped BigOperators Topology

namespace Papers.arxiv_2510_01950

public section

/-! ### 1. Trace bounds for `Q_ρ` -/

/-- Upper bound `Tr(Q_ρ) ≤ 1 / (12 ρ)` for all `ρ > 0` (`\label{cor:trest}`, L465). -/
theorem trQ_le {ρ : ℝ} (hρ : 0 < ρ) : trQ ρ ≤ 1 / (12 * ρ) := by
  rw [trQ_def]
  have hzeta : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2 := by
    simpa [one_div] using (summable_nat_add_iff 1).mpr hasSum_zeta_two.summable
  have hs_inv : Summable fun k : ℕ ↦ 1 / (2 * dirichletEig k * ρ) := by
    have h := hzeta.mul_left (1 / (2 * π ^ 2 * ρ))
    refine h.congr fun k ↦ ?_
    rw [dirichletEig_apply]; field_simp
  have hbd : ∀ k : ℕ, Real.exp (-2 * dirichletEig k * ρ) ≤ 1 / (2 * dirichletEig k * ρ) :=
    fun k ↦ by
      have h := exp_neg_div_le_self (a := 2 * dirichletEig k) (ρ := 1 / ρ)
        (mul_pos two_pos (dirichletEig_pos k)) (one_div_pos.mpr hρ)
      have harg1 : -(2 * dirichletEig k) / (1 / ρ) = -2 * dirichletEig k * ρ := by field_simp
      have harg2 : (1 / ρ) / (2 * dirichletEig k) = 1 / (2 * dirichletEig k * ρ) := by field_simp
      rwa [harg1, harg2] at h
  have hsum_rhs : ∑' k : ℕ, 1 / (2 * dirichletEig k * ρ) = 1 / (12 * ρ) := by
    have hz := hasSum_zeta_two.tsum_eq
    have hsplit := hasSum_zeta_two.summable.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, div_zero, zero_add, hz] at hsplit
    have h1 : ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 = π ^ 2 / 6 := by
      simpa only [Nat.cast_add, Nat.cast_one] using hsplit
    calc ∑' k : ℕ, 1 / (2 * dirichletEig k * ρ)
        = ∑' k : ℕ, (1 / (2 * π ^ 2 * ρ)) * (1 / ((k : ℝ) + 1) ^ 2) :=
          tsum_congr fun k ↦ by rw [dirichletEig_apply]; field_simp
      _ = (1 / (2 * π ^ 2 * ρ)) * ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 := tsum_mul_left
      _ = (1 / (2 * π ^ 2 * ρ)) * (π ^ 2 / 6) := by rw [h1]
      _ = 1 / (12 * ρ) := by
          have hpi_ne : π ≠ 0 := pi_ne_zero
          field_simp; ring
  have hs_exp : Summable fun k : ℕ ↦ Real.exp (-2 * dirichletEig k * ρ) :=
    (summable_exp_neg_dirichletEig (by positivity : 0 < 2 * ρ)).congr fun k ↦ by
      congr 1; ring
  exact (hs_exp.tsum_le_tsum hbd hs_inv).trans_eq hsum_rhs

/-- Asymptotic trace bound `Tr(Q_ρ) ≤ C ρ^{-3/4}` for all `ρ > 0` (used in `eq:renrela` to bound
the linear Gaussian variance by `O(T^{3/4} / T) = O(T^{-1/4}) → 0`). -/
theorem trQ_le_rpow_three_fourths {ρ : ℝ} (hρ : 0 < ρ) :
    trQ ρ ≤ (3 / (8 * π ^ 2)) ^ (3 / 4 : ℝ) *
      (∑' k : ℕ, ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ))) * ρ ^ (-(3 / 4 : ℝ)) := by
  rw [trQ_def]
  have hs_k : Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
    have h := (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).comp_injective
      Nat.succ_injective
    refine h.congr fun k ↦ ?_
    rw [Function.comp_apply, Real.rpow_neg (by positivity)]; push_cast; rfl
  let c : ℝ := (3 / (8 * π ^ 2)) ^ (3 / 4 : ℝ) * ρ ^ (-(3 / 4 : ℝ))
  have hs_rhs : Summable fun k : ℕ ↦ c * ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := hs_k.mul_left c
  have hbd : ∀ k : ℕ, Real.exp (-2 * dirichletEig k * ρ) ≤ c * ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) :=
    fun k ↦ by
      let y : ℝ := 2 * dirichletEig k * ρ
      have hy_pos : 0 < y := mul_pos (mul_pos two_pos (dirichletEig_pos k)) hρ
      have hlin : (4 / 3 : ℝ) * y ≤ Real.exp ((4 / 3 : ℝ) * y) := by
        linarith [Real.add_one_le_exp ((4 / 3 : ℝ) * y)]
      have hpow : ((4 / 3 : ℝ) * y) ^ (3 / 4 : ℝ) ≤ Real.exp y := by
        calc ((4 / 3 : ℝ) * y) ^ (3 / 4 : ℝ)
            ≤ (Real.exp ((4 / 3 : ℝ) * y)) ^ (3 / 4 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hlin (by norm_num)
          _ = Real.exp y := by
              rw [← Real.exp_mul, show (4 / 3 : ℝ) * y * (3 / 4) = y by ring]
      have hy_inv : Real.exp (-y) ≤ ((4 / 3 : ℝ) * y) ^ (-(3 / 4 : ℝ)) := by
        rw [Real.exp_neg, Real.rpow_neg (by positivity), ← one_div, ← one_div]
        exact one_div_le_one_div_of_le (by positivity) hpow
      have hrhs_eq : ((4 / 3 : ℝ) * y) ^ (-(3 / 4 : ℝ)) = c * ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have h1 : (4 / 3 : ℝ) * y = (8 * π ^ 2 / 3) * (((k : ℝ) + 1) ^ 2 * ρ) := by
          dsimp [y]; rw [dirichletEig_apply]; ring
        have h38 : ((8 * π ^ 2 / 3 : ℝ) ^ (-(3 / 4 : ℝ))) = (3 / (8 * π ^ 2)) ^ (3 / 4 : ℝ) := by
          rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
        rw [h1, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) hρ.le, h38,
          ← Real.rpow_natCast ((k : ℝ) + 1) 2, ← Real.rpow_mul hk1.le]
        dsimp [c]
        rw [show (2 : ℝ) * (-(3 / 4 : ℝ)) = -(3 / 2 : ℝ) by norm_num]
        ring
      rw [show (-2 * dirichletEig k * ρ : ℝ) = -y by dsimp [y]; ring]
      exact hy_inv.trans_eq hrhs_eq
  have hs_exp : Summable fun k : ℕ ↦ Real.exp (-2 * dirichletEig k * ρ) :=
    (summable_exp_neg_dirichletEig (by positivity : 0 < 2 * ρ)).congr fun k ↦ by
      congr 1; ring
  calc ∑' k : ℕ, Real.exp (-2 * dirichletEig k * ρ)
      ≤ ∑' k : ℕ, c * ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := hs_exp.tsum_le_tsum hbd hs_rhs
    _ = c * ∑' k : ℕ, ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := tsum_mul_left
    _ = (3 / (8 * π ^ 2)) ^ (3 / 4 : ℝ) *
          (∑' k : ℕ, ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ))) * ρ ^ (-(3 / 4 : ℝ)) := by
        dsimp [c]; ring

/-- Lower bound `exp(-2π²) / (4π² + 1) * ρ^{-1/2} ≤ Tr(Q_ρ)` for `ρ ∈ (0, 1)`
(`\label{cor:trest}`, L465). -/
theorem trQ_ge_of_mem_Ioo {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    Real.exp (-2 * π ^ 2) / (4 * π ^ 2 + 1) * ρ ^ (-(1 / 2 : ℝ)) ≤ trQ ρ := by
  have hρ0 : 0 < ρ := hρ.1
  have hρ1 : ρ < 1 := hρ.2
  let f : ℝ → ℝ := fun x ↦ Real.exp (-2 * (x * π) ^ 2 * ρ)
  have hf_int : IntegrableOn f (Ici 1) := by
    have h := (integrableOn_Ioi_exp_neg_mul_sq_iff.mpr (by positivity : 0 < 2 * π ^ 2 * ρ)).mono_set
      (Ici_subset_Ioi.mpr (by norm_num : (0 : ℝ) < 1))
    refine h.congr_fun (fun x _ ↦ ?_) measurableSet_Ici
    dsimp [f]; ring_nf
  have hf_le_sum : ∫ x in Ici (1 : ℝ), f x ≤ trQ ρ := by
    have hpiece : ∀ k : ℕ,
        ∫ x in ((k : ℝ) + 1)..((k : ℝ) + 2), f x ≤ Real.exp (-2 * dirichletEig k * ρ) := fun k ↦ by
      rw [intervalIntegral.integral_of_le (by linarith)]
      have hi : IntegrableOn f (Ioc ((k : ℝ) + 1) ((k : ℝ) + 2)) :=
        (by dsimp [f]; fun_prop : Continuous f).continuousOn.integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      calc ∫ x in Ioc ((k : ℝ) + 1) ((k : ℝ) + 2), f x
          ≤ ∫ _ in Ioc ((k : ℝ) + 1) ((k : ℝ) + 2), Real.exp (-2 * dirichletEig k * ρ) := by
            refine setIntegral_mono_on hi (integrableOn_const (by simp)) measurableSet_Ioc
              fun x hx ↦ ?_
            dsimp [f]; rw [Real.exp_le_exp, dirichletEig_apply]
            have hxk : (k : ℝ) + 1 ≤ x := hx.1.le
            have h0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
            have hsq : ((k : ℝ) + 1) ^ 2 ≤ x ^ 2 := by nlinarith
            have hpi2 : (((k : ℝ) + 1) * π) ^ 2 ≤ (x * π) ^ 2 := by
              rw [mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_right hsq (sq_nonneg π)
            nlinarith
        _ = Real.exp (-2 * dirichletEig k * ρ) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]
            ring
    have hu : (⋃ k : ℕ, Ioc ((k : ℝ) + 1) ((k : ℝ) + 2)) = Ioi (1 : ℝ) := by
      ext x
      simp only [mem_iUnion, mem_Ioc, mem_Ioi]
      constructor
      · rintro ⟨k, hk1, _⟩; exact lt_of_le_of_lt (by linarith [Nat.cast_nonneg (α := ℝ) k]) hk1
      · intro hx
        refine ⟨Nat.ceil x - 2, ?_, ?_⟩
        · by_cases h0 : x ≤ 2
          · have hc : Nat.ceil x ≤ 2 := Nat.ceil_le.mpr (by exact_mod_cast h0)
            have hc2 : Nat.ceil x = 2 ∨ Nat.ceil x < 2 := (lt_or_eq_of_le hc).symm
            rcases hc2 with h2 | h2
            · rw [h2]; norm_num; exact hx
            · have hge1 : 1 < Nat.ceil x := Nat.lt_ceil.mpr (by simpa using hx)
              omega
          · have hx2 : (2 : ℝ) < x := lt_of_not_ge h0
            have hc2 : 2 < Nat.ceil x := Nat.lt_ceil.mpr (by simpa using hx2)
            have hdiff : ((Nat.ceil x - 2 : ℕ) : ℝ) = (Nat.ceil x : ℝ) - 2 := by
              rw [Nat.cast_sub hc2.le]; norm_num
            rw [hdiff]
            have hlt : (Nat.ceil x : ℝ) - 1 < x := by
              have h := Nat.ceil_lt_add_one (by linarith : 0 ≤ x)
              linarith
            linarith
        · by_cases h0 : x ≤ 2
          · have hc : Nat.ceil x ≤ 2 := Nat.ceil_le.mpr (by exact_mod_cast h0)
            have hsub : Nat.ceil x - 2 = 0 := Nat.sub_eq_zero_of_le hc
            rw [hsub]; norm_num; exact h0
          · have hc2 : 2 < Nat.ceil x := Nat.lt_ceil.mpr (by simpa using lt_of_not_ge h0)
            have hdiff : ((Nat.ceil x - 2 : ℕ) : ℝ) = (Nat.ceil x : ℝ) - 2 := by
              rw [Nat.cast_sub hc2.le]; norm_num
            rw [hdiff]
            have hle_c : x ≤ Nat.ceil x := Nat.le_ceil x
            linarith
    have hdisj : Pairwise fun i j : ℕ ↦
        Disjoint (Ioc ((i : ℝ) + 1) ((i : ℝ) + 2)) (Ioc ((j : ℝ) + 1) ((j : ℝ) + 2)) := by
      intro i j hij
      rw [Set.disjoint_iff]
      rintro x ⟨hxi, hxj⟩
      rcases lt_trichotomy i j with hlt | rfl | hlt
      · have hij1 : (i : ℝ) + 2 ≤ (j : ℝ) + 1 := by exact_mod_cast (by omega : i + 2 ≤ j + 1)
        linarith [hxi.2, hxj.1]
      · exact (hij rfl).elim
      · have hji1 : (j : ℝ) + 2 ≤ (i : ℝ) + 1 := by exact_mod_cast (by omega : j + 2 ≤ i + 1)
        linarith [hxj.2, hxi.1]
    have hf_Ioi : IntegrableOn f (Ioi 1) := hf_int.mono_set Ioi_subset_Ici_self
    have hhas : HasSum (fun k : ℕ ↦ ∫ x in Ioc ((k : ℝ) + 1) ((k : ℝ) + 2), f x)
        (∫ x in Ioi (1 : ℝ), f x) := by
      rw [← hu] at hf_Ioi ⊢
      exact hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj hf_Ioi
    rw [integral_Ici_eq_integral_Ioi, ← hhas.tsum_eq, trQ_def]
    refine hhas.summable.tsum_le_tsum (fun k ↦ ?_) ?_
    · rw [← intervalIntegral.integral_of_le (by linarith)]
      exact hpiece k
    · exact (summable_exp_neg_dirichletEig (by positivity : 0 < 2 * ρ)).congr fun k ↦ by
        congr 1; ring
  let c : ℝ := 2 * π * Real.sqrt ρ
  have hc_pos : 0 < c := by positivity
  have hcov : ∫ x in Ici (1 : ℝ), f x = c⁻¹ * ∫ u in Ici c, Real.exp (-u ^ 2 / 2) := by
    rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
    have h := MeasureTheory.integral_comp_mul_left_Ioi (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2))
      (1 : ℝ) hc_pos
    rw [mul_one] at h
    have hfeq : f = fun x ↦ Real.exp (-(c * x) ^ 2 / 2) := by
      ext x; dsimp [f, c]
      congr 1
      have hsq : (2 * π * Real.sqrt ρ) ^ 2 = 4 * π ^ 2 * ρ := by
        rw [mul_pow, Real.sq_sqrt hρ0.le]; ring
      calc -2 * (x * π) ^ 2 * ρ
          = -((4 * π ^ 2 * ρ) * x ^ 2) / 2 := by ring
        _ = -((2 * π * Real.sqrt ρ) ^ 2 * x ^ 2) / 2 := by rw [hsq]
        _ = -(2 * π * Real.sqrt ρ * x) ^ 2 / 2 := by rw [← mul_pow]
    rw [hfeq, h, smul_eq_mul]
  have hc_le_2pi : c ≤ 2 * π := by
    have hs : Real.sqrt ρ ≤ 1 := Real.sqrt_le_one.mpr hρ1.le
    dsimp [c]; nlinarith [pi_pos]
  have hmono_int : ∫ u in Ici (2 * π), Real.exp (-u ^ 2 / 2) ≤
      ∫ u in Ici c, Real.exp (-u ^ 2 / 2) := by
    refine setIntegral_mono_set ?_ (Eventually.of_forall fun u ↦ (Real.exp_pos _).le)
      (Eventually.of_forall fun _ (hu : 2 * π ≤ _) ↦ hc_le_2pi.trans hu)
    have h := (integrableOn_Ioi_exp_neg_mul_sq_iff.mpr (by norm_num : (0 : ℝ) < 1 / 2)).mono_set
      (Ici_subset_Ioi.mpr (by positivity : (0 : ℝ) < c))
    refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ici
    ring_nf
  have hmills : (2 * π) / (4 * π ^ 2 + 1) * Real.exp (-2 * π ^ 2) ≤
      ∫ u in Ici (2 * π), Real.exp (-u ^ 2 / 2) := by
    let F : ℝ → ℝ := fun u ↦ -(u / (u ^ 2 + 1)) * Real.exp (-u ^ 2 / 2)
    have hF_deriv : ∀ u : ℝ,
        HasDerivAt F (((u ^ 4 + 2 * u ^ 2 - 1) / (u ^ 2 + 1) ^ 2) * Real.exp (-u ^ 2 / 2)) u :=
      fun u ↦ by
        have hden : u ^ 2 + 1 ≠ 0 := by positivity
        have hd1 : HasDerivAt (fun t : ℝ ↦ -(t / (t ^ 2 + 1)))
            ((u ^ 2 - 1) / (u ^ 2 + 1) ^ 2) u := by
          refine (((hasDerivAt_id u).div ((hasDerivAt_pow 2 u).add_const 1)
            hden).neg).congr_deriv ?_
          dsimp only [id_eq]; field_simp; ring
        have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2))
            (-u * Real.exp (-u ^ 2 / 2)) u := by
          refine (((hasDerivAt_pow 2 u).neg.div_const 2).exp).congr_deriv ?_
          simp only [Pi.neg_apply]; ring_nf
        refine (hd1.mul hd2).congr_deriv ?_
        field_simp; ring
    have hF_le : ∀ u : ℝ, ((u ^ 4 + 2 * u ^ 2 - 1) / (u ^ 2 + 1) ^ 2) * Real.exp (-u ^ 2 / 2) ≤
        Real.exp (-u ^ 2 / 2) := fun u ↦ by
      refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
      rw [div_le_one (by positivity)]
      nlinarith [sq_nonneg u]
    have hF_lim : Tendsto F atTop (𝓝 0) := by
      have hratio : Tendsto (fun u : ℝ ↦ -(u / (u ^ 2 + 1))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun u : ℝ ↦ -u⁻¹ / (1 + (u ^ 2)⁻¹)) atTop (𝓝 0) := by
          have hn : Tendsto (fun u : ℝ ↦ -u⁻¹) atTop (𝓝 (0 : ℝ)) := by
            simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
          have hd : Tendsto (fun u : ℝ ↦ (1 : ℝ) + (u ^ 2)⁻¹) atTop (𝓝 1) := by
            have hpow : Tendsto (fun u : ℝ ↦ (u ^ 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
              (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
            simpa using tendsto_const_nhds.add hpow
          have hdiv := hn.div hd one_ne_zero
          rw [zero_div] at hdiv
          exact hdiv.congr fun _ ↦ rfl
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
        field_simp
      have hexp : Tendsto (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        have h1 : Tendsto (fun u : ℝ ↦ -(u ^ 2 / 2)) atTop atBot :=
          tendsto_neg_atBot_iff.mpr
            ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2))
        exact h1.congr fun u ↦ by ring
      simpa [F] using hratio.mul hexp
    have hg_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) (Ici (2 * π)) := by
      have h := (integrableOn_Ioi_exp_neg_mul_sq_iff.mpr (by norm_num : (0 : ℝ) < 1 / 2)).mono_set
        (Ici_subset_Ioi.mpr (by positivity : (0 : ℝ) < 2 * π))
      refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ici
      ring_nf
    have hstep : ∀ b : ℝ, 2 * π ≤ b →
        F b - F (2 * π) ≤ ∫ u in (2 * π)..b, Real.exp (-u ^ 2 / 2) := fun b hb ↦ by
      let G' : ℝ → ℝ := fun u ↦ ((u ^ 4 + 2 * u ^ 2 - 1) / (u ^ 2 + 1) ^ 2) * Real.exp (-u ^ 2 / 2)
      have hG'_cont : Continuous G' :=
        ((by fun_prop : Continuous fun u : ℝ ↦ u ^ 4 + 2 * u ^ 2 - 1).div
          (by fun_prop) (fun u ↦ by positivity)).mul (by fun_prop)
      have hG'_int : IntervalIntegrable G' volume (2 * π) b :=
        hG'_cont.continuousOn.intervalIntegrable
      have hexp_int : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) volume (2 * π) b :=
        (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)).continuousOn.intervalIntegrable
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hF_deriv u) hG'_int]
      exact intervalIntegral.integral_mono_on hb hG'_int hexp_int fun u _ ↦ hF_le u
    have hlim_int : Tendsto (fun b : ℝ ↦ ∫ u in (2 * π)..b, Real.exp (-u ^ 2 / 2))
        atTop (𝓝 (∫ u in Ioi (2 * π), Real.exp (-u ^ 2 / 2))) :=
      intervalIntegral_tendsto_integral_Ioi (2 * π) (hg_int.mono_set Ioi_subset_Ici_self) tendsto_id
    have hlim_sub : Tendsto (fun b : ℝ ↦ F b - F (2 * π)) atTop (𝓝 (-F (2 * π))) := by
      simpa using hF_lim.sub tendsto_const_nhds
    have hle_oi : -F (2 * π) ≤ ∫ u in Ioi (2 * π), Real.exp (-u ^ 2 / 2) :=
      le_of_tendsto_of_tendsto hlim_sub hlim_int
        ((eventually_ge_atTop (2 * π)).mono fun b hb ↦ hstep b hb)
    have hF_eq : -F (2 * π) = (2 * π) / (4 * π ^ 2 + 1) * Real.exp (-2 * π ^ 2) := by
      dsimp [F]; ring_nf
    rwa [integral_Ici_eq_integral_Ioi, ← hF_eq]
  have hcombine : Real.exp (-2 * π ^ 2) / (4 * π ^ 2 + 1) * ρ ^ (-(1 / 2 : ℝ)) ≤
      c⁻¹ * ∫ u in Ici c, Real.exp (-u ^ 2 / 2) := by
    have hmul := mul_le_mul_of_nonneg_left (hmills.trans hmono_int) (inv_nonneg.mpr hc_pos.le)
    refine le_trans ?_ hmul
    dsimp [c]
    rw [Real.rpow_neg hρ0.le, ← Real.sqrt_eq_rpow]
    have hpi_ne : π ≠ 0 := pi_ne_zero
    have hsqrt_ne : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.mpr hρ0).ne'
    apply le_of_eq
    field_simp
  exact hcombine.trans (hcov.symm.trans_le hf_le_sum)

/-! ### 2. Hilbert–Schmidt norm square of `Q_{∂ρ}^{1/2}` (`\label{cor:trest}`, L466) -/

/-- `L²((0, 1))` squared norm of `qPartialHalfVec ρ k`:
`∫₀¹ (Q_{∂ρ}^{1/2} e_k)(x)² dx = dirichletEig k * exp(-2 dirichletEig k ρ)` (`\label{sec:2.2}`,
L458). -/
theorem qPartialHalfVec_L2_normSq (ρ : ℝ) (k : ℕ) :
    ∫ x in (0 : ℝ)..1, (qPartialHalfVec ρ k x) ^ 2 =
      dirichletEig k * Real.exp (-2 * dirichletEig k * ρ) := by
  have ha : 2 * (((k : ℝ) + 1) * π) ≠ 0 := by positivity
  have hcos_int : ∫ x in (0 : ℝ)..1, (Real.cos (((k : ℝ) + 1) * π * x)) ^ 2 = 1 / 2 := by
    have heq : ∀ x : ℝ, (Real.cos (((k : ℝ) + 1) * π * x)) ^ 2 =
        1 / 2 + (1 / 2) * Real.cos (2 * (((k : ℝ) + 1) * π) * x) := fun x ↦ by
      rw [Real.cos_sq]; ring
    simp_rw [heq]
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 / 2 : ℝ)) volume 0 1 := intervalIntegrable_const
    have h2 : IntervalIntegrable (fun x : ℝ ↦ 1 / 2 * Real.cos (2 * (((k : ℝ) + 1) * π) * x))
        volume 0 1 := (by fun_prop : Continuous fun x : ℝ ↦ _).continuousOn.intervalIntegrable
    have hc_int : ∫ x in (0 : ℝ)..1, Real.cos (2 * (((k : ℝ) + 1) * π) * x) = 0 := by
      let G : ℝ → ℝ := fun x ↦ Real.sin (2 * (((k : ℝ) + 1) * π) * x) / (2 * (((k : ℝ) + 1) * π))
      have hGd : ∀ x ∈ uIcc (0 : ℝ) 1,
          HasDerivAt G (Real.cos (2 * (((k : ℝ) + 1) * π) * x)) x := fun x _ ↦ by
        have h1 := (Real.hasDerivAt_sin (2 * (((k : ℝ) + 1) * π) * x)).comp x
          ((hasDerivAt_id x).const_mul (2 * (((k : ℝ) + 1) * π)))
        refine (h1.div_const (2 * (((k : ℝ) + 1) * π))).congr_deriv ?_
        field_simp
      have hc_int' : IntervalIntegrable
          (fun x : ℝ ↦ Real.cos (2 * (((k : ℝ) + 1) * π) * x)) volume 0 1 :=
        (by fun_prop : Continuous fun x : ℝ ↦ _).continuousOn.intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGd hc_int']
      have hsin1 : Real.sin (2 * (((k : ℝ) + 1) * π) * 1) = 0 := by
        rw [mul_one, show 2 * (((k : ℝ) + 1) * π) = ((2 * (k + 1) : ℕ) : ℝ) * π by push_cast; ring]
        exact Real.sin_nat_mul_pi _
      simp only [G, mul_zero, Real.sin_zero, zero_div, sub_zero]
      rw [hsin1, zero_div]
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, one_mul, intervalIntegral.integral_const_mul, hc_int, mul_zero, add_zero]
  have hsq : ∀ x : ℝ, (qPartialHalfVec ρ k x) ^ 2 =
      2 * (dirichletEig k * Real.exp (-2 * dirichletEig k * ρ)) *
        (Real.cos (((k : ℝ) + 1) * π * x)) ^ 2 := fun x ↦ by
    rw [qPartialHalfVec_apply, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
      dirichletEig_apply, ← Real.exp_nat_mul]
    push_cast; ring_nf
  simp_rw [hsq, intervalIntegral.integral_const_mul, hcos_int]
  ring

/-- Sum of `L²((0, 1))` squared norms equals `qPartialHalfNormSq ρ`. -/
theorem tsum_qPartialHalfVec_L2_normSq (ρ : ℝ) :
    (∑' k : ℕ, ∫ x in (0 : ℝ)..1, (qPartialHalfVec ρ k x) ^ 2) = qPartialHalfNormSq ρ := by
  simp_rw [qPartialHalfVec_L2_normSq, qPartialHalfNormSq_def]

private lemma sq_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x ^ 2 ≤ Real.exp x := by
  have hsum3 : ∀ t : ℝ, 0 ≤ t → 1 + t + t ^ 2 / 2 ≤ Real.exp t := fun t ht ↦ by
    have h := Real.sum_le_exp_of_nonneg ht 3
    simpa [Finset.sum_range_succ, Nat.factorial] using h
  by_cases hx2 : x ≤ 2
  · have h3 := hsum3 x hx
    nlinarith
  · have hx_gt : 2 < x := lt_of_not_ge hx2
    have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have h := hsum3 1 zero_le_one
      linarith
    have he_half : x ≤ Real.exp (x / 2) := by
      have hadd : Real.exp (x / 2) = Real.exp 1 * Real.exp (x / 2 - 1) := by
        rw [← Real.exp_add]; congr 1; ring
      have hlin : x / 2 ≤ Real.exp (x / 2 - 1) := by
        linarith [Real.add_one_le_exp (x / 2 - 1)]
      rw [hadd]
      nlinarith
    calc x ^ 2 ≤ (Real.exp (x / 2)) ^ 2 := pow_le_pow_left₀ hx he_half 2
      _ = Real.exp x := by
          rw [sq, ← Real.exp_add]; congr 1; ring

private lemma summable_qPartialHalfNormSq {ρ : ℝ} (hρ : 0 < ρ) :
    Summable fun k : ℕ ↦ dirichletEig k * Real.exp (-2 * dirichletEig k * ρ) := by
  have hzeta : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2 := by
    simpa [one_div] using (summable_nat_add_iff 1).mpr hasSum_zeta_two.summable
  have hs_inv : Summable fun k : ℕ ↦ 1 / (4 * dirichletEig k * ρ ^ 2) := by
    have h := hzeta.mul_left (1 / (4 * π ^ 2 * ρ ^ 2))
    refine h.congr fun k ↦ ?_
    rw [dirichletEig_apply]; field_simp
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (dirichletEig_nonneg k) (Real.exp_pos _).le)
    (fun k ↦ ?_) hs_inv
  let y : ℝ := 2 * dirichletEig k * ρ
  have hy_pos : 0 < y := mul_pos (mul_pos two_pos (dirichletEig_pos k)) hρ
  have hexp_inv : Real.exp (-y) ≤ 1 / y ^ 2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (sq_pos_of_pos hy_pos) (sq_le_exp_of_nonneg hy_pos.le)
  calc dirichletEig k * Real.exp (-2 * dirichletEig k * ρ)
      = dirichletEig k * Real.exp (-y) := by congr 2; ring
    _ ≤ dirichletEig k * (1 / y ^ 2) :=
        mul_le_mul_of_nonneg_left hexp_inv (dirichletEig_nonneg k)
    _ = 1 / (4 * dirichletEig k * ρ ^ 2) := by
        have hde : dirichletEig k ≠ 0 := (dirichletEig_pos k).ne'
        dsimp [y]; field_simp; ring

private lemma exp_one_ge_65_div_24 : (65 / 24 : ℝ) ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg zero_le_one 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_succ,
    Nat.factorial_zero] at h
  norm_num at h
  exact h

private lemma qPartialHalfNormSq_le_of_one_le {ρ : ℝ} (hρ : 0 < ρ)
    (ha : 1 ≤ 2 * π ^ 2 * ρ) :
    qPartialHalfNormSq ρ ≤ 1 / (48 * ρ ^ 2) := by
  let a : ℝ := 2 * π ^ 2 * ρ
  have ha_pos : 0 < a := by positivity
  have h0_exp : a ^ 2 ≤ 4 * (24 / 65 : ℝ) ^ 2 * Real.exp a := by
    have hlin : a / 2 ≤ Real.exp (a / 2 - 1) := by
      linarith [Real.add_one_le_exp (a / 2 - 1)]
    have he : Real.exp (a / 2) = Real.exp 1 * Real.exp (a / 2 - 1) := by
      rw [← Real.exp_add]; congr 1; ring
    have hhalf : (65 / 24 : ℝ) * (a / 2) ≤ Real.exp (a / 2) := by
      rw [he]; nlinarith [exp_one_ge_65_div_24, Real.exp_pos (a / 2 - 1)]
    have hsq : ((65 / 24 : ℝ) * (a / 2)) ^ 2 ≤ (Real.exp (a / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hhalf 2
    have hexp_sq : (Real.exp (a / 2)) ^ 2 = Real.exp a := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    linarith
  have h0_bd : dirichletEig 0 * Real.exp (-2 * dirichletEig 0 * ρ) ≤
      (4 * (24 / 65 : ℝ) ^ 2) / (4 * π ^ 2 * ρ ^ 2) := by
    have ha_eq : -2 * dirichletEig 0 * ρ = -a := by
      dsimp [a]; rw [dirichletEig_apply]; ring
    rw [ha_eq, Real.exp_neg, ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have hde0 : dirichletEig 0 = π ^ 2 := by rw [dirichletEig_apply]; ring
    have hpow_eq : dirichletEig 0 * (4 * π ^ 2 * ρ ^ 2) = a ^ 2 := by
      rw [hde0]; dsimp [a]; ring
    rw [hpow_eq]; exact h0_exp
  let C : ℝ := 16 * (24 / 65 : ℝ) ^ 4 / (4 * π ^ 2 * ρ ^ 2)
  have hk_bd : ∀ k : ℕ,
      dirichletEig (k + 1) * Real.exp (-2 * dirichletEig (k + 1) * ρ) ≤
        C * (1 / ((k : ℝ) + 2) ^ 2) := fun k ↦ by
    let y : ℝ := 2 * dirichletEig (k + 1) * ρ
    have hy_pos : 0 < y := mul_pos (mul_pos two_pos (dirichletEig_pos (k + 1))) hρ
    have hy_eq : y = ((k : ℝ) + 2) ^ 2 * a := by
      dsimp [y, a]; rw [dirichletEig_apply]; push_cast; ring
    have hk4 : (4 : ℝ) ≤ ((k : ℝ) + 2) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hy4 : 4 ≤ y := by rw [hy_eq]; nlinarith
    have hlin : y / 4 ≤ Real.exp (y / 2 - 2) := by
      linarith [Real.add_one_le_exp (y / 2 - 2)]
    have he : Real.exp (y / 2) = Real.exp 1 ^ 2 * Real.exp (y / 2 - 2) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have he2 : (65 / 24 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 :=
      pow_le_pow_left₀ (by norm_num) exp_one_ge_65_div_24 2
    have hhalf : (65 / 24 : ℝ) ^ 2 * (y / 4) ≤ Real.exp (y / 2) := by
      rw [he]; exact mul_le_mul he2 hlin (by positivity) (by positivity)
    have hsq : ((65 / 24 : ℝ) ^ 2 * (y / 4)) ^ 2 ≤ (Real.exp (y / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hhalf 2
    have hexp_sq : (Real.exp (y / 2)) ^ 2 = Real.exp y := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hy_exp : y ^ 2 ≤ 16 * (24 / 65 : ℝ) ^ 4 * Real.exp y := by linarith
    have hrhs_eq : C * (1 / ((k : ℝ) + 2) ^ 2) =
        16 * (24 / 65 : ℝ) ^ 4 / (4 * dirichletEig (k + 1) * ρ ^ 2) := by
      dsimp [C]; rw [dirichletEig_apply]; push_cast
      have hpi : π ≠ 0 := pi_ne_zero
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp; ring
    rw [hrhs_eq, show -2 * dirichletEig (k + 1) * ρ = -y by dsimp [y]; ring,
      Real.exp_neg, ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.exp_pos _)
        (mul_pos (mul_pos (by norm_num) (dirichletEig_pos (k + 1))) (sq_pos_of_pos hρ))]
    have hpow_eq : dirichletEig (k + 1) * (4 * dirichletEig (k + 1) * ρ ^ 2) = y ^ 2 := by
      dsimp [y]; ring
    rw [hpow_eq]; exact hy_exp
  have hs_term := summable_qPartialHalfNormSq hρ
  have hs_shift : Summable fun k : ℕ ↦
      dirichletEig (k + 1) * Real.exp (-2 * dirichletEig (k + 1) * ρ) :=
    hs_term.comp_injective Nat.succ_injective
  have hs_z2 : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 2) ^ 2 := by
    simpa [one_div] using (summable_nat_add_iff 2).mpr hasSum_zeta_two.summable
  have hzeta2 : ∑' k : ℕ, 1 / ((k : ℝ) + 2) ^ 2 = π ^ 2 / 6 - 1 := by
    have hz := hasSum_zeta_two.tsum_eq
    have hsplit := hasSum_zeta_two.summable.sum_add_tsum_nat_add 2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
      Nat.cast_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
      one_pow, div_one, zero_add, hz] at hsplit
    have h2 : ∑' k : ℕ, 1 / ((k : ℝ) + 2) ^ 2 =
        ∑' k : ℕ, (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 := by
      refine tsum_congr fun k ↦ ?_; push_cast; rfl
    linarith
  have htail : ∑' k : ℕ, dirichletEig (k + 1) * Real.exp (-2 * dirichletEig (k + 1) * ρ) ≤
      16 * (24 / 65 : ℝ) ^ 4 * (π ^ 2 / 6 - 1) / (4 * π ^ 2 * ρ ^ 2) := by
    calc ∑' k : ℕ, dirichletEig (k + 1) * Real.exp (-2 * dirichletEig (k + 1) * ρ)
        ≤ ∑' k : ℕ, C * (1 / ((k : ℝ) + 2) ^ 2) :=
          hs_shift.tsum_le_tsum hk_bd (hs_z2.mul_left C)
      _ = C * ∑' k : ℕ, 1 / ((k : ℝ) + 2) ^ 2 := tsum_mul_left
      _ = 16 * (24 / 65 : ℝ) ^ 4 * (π ^ 2 / 6 - 1) / (4 * π ^ 2 * ρ ^ 2) := by
          rw [hzeta2]; dsimp [C]; ring
  have hpi2_lo : (3.14 : ℝ) ^ 2 < π ^ 2 := by nlinarith [Real.pi_gt_d2]
  have hpi2_hi : π ^ 2 < (3.15 : ℝ) ^ 2 := by nlinarith [Real.pi_lt_d2, Real.pi_gt_d2]
  have hnum : 4 * (24 / 65 : ℝ) ^ 2 + 16 * (24 / 65 : ℝ) ^ 4 * (π ^ 2 / 6 - 1) ≤ π ^ 2 / 12 := by
    linarith
  rw [qPartialHalfNormSq_def, hs_term.tsum_eq_zero_add]
  calc dirichletEig 0 * Real.exp (-2 * dirichletEig 0 * ρ) +
        ∑' k : ℕ, dirichletEig (k + 1) * Real.exp (-2 * dirichletEig (k + 1) * ρ)
      ≤ (4 * (24 / 65 : ℝ) ^ 2) / (4 * π ^ 2 * ρ ^ 2) +
          16 * (24 / 65 : ℝ) ^ 4 * (π ^ 2 / 6 - 1) / (4 * π ^ 2 * ρ ^ 2) :=
        add_le_add h0_bd htail
    _ = (4 * (24 / 65 : ℝ) ^ 2 + 16 * (24 / 65 : ℝ) ^ 4 * (π ^ 2 / 6 - 1)) /
          (4 * π ^ 2 * ρ ^ 2) := by ring
    _ ≤ (π ^ 2 / 12) / (4 * π ^ 2 * ρ ^ 2) := div_le_div_of_nonneg_right hnum (by positivity)
    _ = 1 / (48 * ρ ^ 2) := by
        have hpi : π ≠ 0 := pi_ne_zero
        field_simp; ring

private lemma sq_mul_exp_neg_le {a : ℝ} (ha : 0 < a) (x : ℝ) :
    x ^ 2 * Real.exp (-a * x ^ 2) ≤ 1 / (a * Real.exp 1) := by
  have h1 : a * x ^ 2 ≤ Real.exp (a * x ^ 2 - 1) := by
    linarith [Real.add_one_le_exp (a * x ^ 2 - 1)]
  have he : Real.exp (a * x ^ 2) = Real.exp 1 * Real.exp (a * x ^ 2 - 1) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : a * Real.exp 1 * x ^ 2 ≤ Real.exp (a * x ^ 2) := by
    rw [he]; nlinarith [Real.exp_pos 1]
  rw [show -a * x ^ 2 = -(a * x ^ 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith

private lemma hasDerivAt_sq_mul_exp_neg (a x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ 2 * Real.exp (-a * t ^ 2))
      (2 * x * (1 - a * x ^ 2) * Real.exp (-a * x ^ 2)) x := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    refine (hasDerivAt_pow 2 x).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t ^ 2))
      (-a * (2 * x) * Real.exp (-a * x ^ 2)) x := by
    refine ((hasDerivAt_pow 2 x).const_mul (-a)).exp.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  exact (hd1.mul hd2).congr_deriv (by ring)

private lemma sq_mul_exp_neg_monotoneOn {a : ℝ} (ha : 0 < a) :
    MonotoneOn (fun x : ℝ ↦ x ^ 2 * Real.exp (-a * x ^ 2)) (Icc 0 (1 / Real.sqrt a)) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / Real.sqrt a)) (by fun_prop)
    (fun x _ ↦ (hasDerivAt_sq_mul_exp_neg a x).hasDerivWithinAt) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hx0 : 0 ≤ x := hx.1.le
  have hxc : x ≤ 1 / Real.sqrt a := hx.2.le
  have hsq : x ^ 2 ≤ (1 / Real.sqrt a) ^ 2 := by nlinarith
  rw [one_div, inv_pow, Real.sq_sqrt ha.le] at hsq
  have hax : a * x ^ 2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hsq ha.le
    rwa [mul_inv_cancel₀ ha.ne'] at h
  exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hax)) (Real.exp_pos _).le

private lemma sq_mul_exp_neg_antitoneOn {a : ℝ} (ha : 0 < a) :
    AntitoneOn (fun x : ℝ ↦ x ^ 2 * Real.exp (-a * x ^ 2)) (Ici (1 / Real.sqrt a)) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (1 / Real.sqrt a)) (by fun_prop)
    (fun x _ ↦ (hasDerivAt_sq_mul_exp_neg a x).hasDerivWithinAt) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hc0 : 0 ≤ 1 / Real.sqrt a := by positivity
  have hxc : 1 / Real.sqrt a ≤ x := hx.le
  have hsq : (1 / Real.sqrt a) ^ 2 ≤ x ^ 2 := by nlinarith
  rw [one_div, inv_pow, Real.sq_sqrt ha.le] at hsq
  have hax : 1 ≤ a * x ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hsq ha.le
    rwa [mul_inv_cancel₀ ha.ne'] at h
  have hx0 : 0 ≤ x := hc0.trans hxc
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hax)) (Real.exp_pos _).le

private lemma intervalIntegral_sq_mul_exp_neg_le {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    ∫ x in (0 : ℝ)..R, x ^ 2 * Real.exp (-a * x ^ 2) ≤
      Real.sqrt π / (4 * a * Real.sqrt a) := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2 * Real.exp (-a * x ^ 2)
  let G : ℝ → ℝ := fun x ↦ -x * Real.exp (-a * x ^ 2)
  have hG_deriv : ∀ x ∈ uIcc (0 : ℝ) R,
      HasDerivAt G (2 * a * f x - Real.exp (-a * x ^ 2)) x := fun x _ ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t ^ 2))
        (-a * (2 * x) * Real.exp (-a * x ^ 2)) x := by
      refine ((hasDerivAt_pow 2 x).const_mul (-a)).exp.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      ring
    exact (hd1.mul hd2).congr_deriv (by dsimp [f]; ring)
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ 2 * a * f x) volume 0 R :=
    (by dsimp [f]; fun_prop : Continuous _).continuousOn.intervalIntegrable
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ Real.exp (-a * x ^ 2)) volume 0 R :=
    (by fun_prop : Continuous _).continuousOn.intervalIntegrable
  have hftc : G R - G 0 =
      2 * a * (∫ x in (0 : ℝ)..R, f x) - ∫ x in (0 : ℝ)..R, Real.exp (-a * x ^ 2) := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hi1.sub hi2),
      intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
  have hG_nonpos : G R - G 0 ≤ 0 := by
    dsimp [G]
    rw [neg_zero, zero_mul, sub_zero, neg_mul, neg_nonpos]
    exact mul_nonneg hR (Real.exp_pos _).le
  have hexp_le : ∫ x in (0 : ℝ)..R, Real.exp (-a * x ^ 2) ≤ Real.sqrt (π / a) / 2 := by
    rw [intervalIntegral.integral_of_le hR, ← integral_gaussian_Ioi a]
    exact setIntegral_mono_set (integrableOn_Ioi_exp_neg_mul_sq_iff.mpr ha)
      (Eventually.of_forall fun x ↦ (Real.exp_pos _).le)
      (Eventually.of_forall fun _ (hx : _ ∈ Ioc 0 R) ↦ hx.1)
  have h2a : 2 * a * ∫ x in (0 : ℝ)..R, f x ≤ Real.sqrt (π / a) / 2 := by linarith
  calc ∫ x in (0 : ℝ)..R, f x
      ≤ (Real.sqrt (π / a) / 2) / (2 * a) := (le_div_iff₀' (by positivity)).mpr h2a
    _ = Real.sqrt π / (4 * a * Real.sqrt a) := by
        rw [Real.sqrt_div pi_pos.le]; ring

private lemma sum_range_sq_mul_exp_neg_le {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ 2 * Real.exp (-a * ((k : ℝ) + 1) ^ 2) ≤
      Real.sqrt π / (4 * a * Real.sqrt a) + 1 / (a * Real.exp 1) := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2 * Real.exp (-a * x ^ 2)
  let c : ℝ := 1 / Real.sqrt a
  have hsqa_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsqa_lt1 : Real.sqrt a < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith)
  have hc1 : 1 < c := one_lt_one_div hsqa_pos hsqa_lt1
  have hc0 : 0 ≤ c := by positivity
  let M : ℕ := Nat.floor c
  have hM1 : 1 ≤ M := Nat.floor_pos.mpr hc1.le
  have hMc : (M : ℝ) ≤ c := Nat.floor_le hc0
  have hcM1 : c < (M : ℝ) + 1 := Nat.lt_floor_add_one c
  let K : ℕ := max M N
  have hMK : M ≤ K := le_max_left M N
  have hNK : N ≤ K := le_max_right M N
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hf_int : ∀ u v : ℝ, IntervalIntegrable f volume u v := fun u v ↦
    hf_cont.continuousOn.intervalIntegrable
  have hf_mono : MonotoneOn f (Icc 0 c) := sq_mul_exp_neg_monotoneOn ha
  have hf_anti : AntitoneOn f (Ici c) := sq_mul_exp_neg_antitoneOn ha
  have h_sub : ∑ k ∈ Finset.range N, f ((k : ℝ) + 1) ≤
      ∑ k ∈ Finset.range K, f ((k : ℝ) + 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNK)
      (fun _ _ _ ↦ by dsimp [f]; positivity)
  have h_left : ∑ k ∈ Finset.range (M - 1), f ((k : ℝ) + 1) ≤
      ∫ x in (1 : ℝ)..(M : ℝ), f x := by
    have h_eq : ∑ k ∈ Finset.range (M - 1), f ((k : ℝ) + 1) =
        ∑ m ∈ Finset.Ico 1 M, f (m : ℝ) := by
      have h0 : ∑ k ∈ Finset.Ico 0 (M - 1), f ((k + 1 : ℕ) : ℝ) =
          ∑ m ∈ Finset.Ico (0 + 1) (M - 1 + 1), f (m : ℝ) :=
        Finset.sum_Ico_add' (fun m : ℕ ↦ f (m : ℝ)) 0 (M - 1) 1
      rw [← Nat.Ico_zero_eq_range]
      simp only [zero_add, Nat.sub_add_cancel hM1, Nat.cast_add, Nat.cast_one] at h0
      exact h0
    have h_cmp := MonotoneOn.sum_le_integral_Ico (f := f) hM1
      (hf_mono.mono fun x hx ↦ ⟨by linarith [hx.1], hx.2.trans hMc⟩)
    rw [Nat.cast_one] at h_cmp
    exact h_eq.trans_le h_cmp
  have h_01 : 0 ≤ ∫ x in (0 : ℝ)..1, f x :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ by dsimp [f]; positivity
  have h_K : ∑ k ∈ Finset.range K, f ((k : ℝ) + 1) ≤
      (∫ x in (0 : ℝ)..(K : ℝ), f x) + 1 / (a * Real.exp 1) := by
    by_cases hKM : K = M
    · have hsplit : ∑ k ∈ Finset.range K, f ((k : ℝ) + 1) =
          (∑ k ∈ Finset.range (M - 1), f ((k : ℝ) + 1)) + f (M : ℝ) := by
        rw [hKM]
        conv_lhs => rw [← Nat.sub_add_cancel hM1, Finset.sum_range_succ]
        rw [Nat.cast_sub hM1, Nat.cast_one, sub_add_cancel]
      have hM_bd : f (M : ℝ) ≤ 1 / (a * Real.exp 1) := sq_mul_exp_neg_le ha _
      have hadd : (∫ x in (0 : ℝ)..1, f x) + (∫ x in (1 : ℝ)..(M : ℝ), f x) =
          ∫ x in (0 : ℝ)..(K : ℝ), f x := by
        rw [hKM]
        exact intervalIntegral.integral_add_adjacent_intervals (hf_int 0 1) (hf_int 1 (M : ℝ))
      linarith
    · have hM1_K : M + 1 ≤ K := by omega
      have hsplit : ∑ k ∈ Finset.range K, f ((k : ℝ) + 1) =
          (∑ k ∈ Finset.range (M - 1), f ((k : ℝ) + 1)) +
            (f (M : ℝ) + f ((M : ℝ) + 1)) +
            ∑ k ∈ Finset.Ico (M + 1) K, f ((k : ℝ) + 1) := by
        rw [← Finset.sum_range_add_sum_Ico _ hM1_K, Finset.sum_range_succ]
        conv_lhs =>
          arg 1; arg 1
          rw [← Nat.sub_add_cancel hM1, Finset.sum_range_succ]
        rw [Nat.cast_sub hM1, Nat.cast_one, sub_add_cancel]
        ring
      have h_min_pt : ∀ x ∈ Icc (M : ℝ) ((M : ℝ) + 1),
          min (f (M : ℝ)) (f ((M : ℝ) + 1)) ≤ f x := fun x hx ↦ by
        rcases le_or_gt x c with hxc | hcx
        · exact (min_le_left _ _).trans
            (hf_mono ⟨Nat.cast_nonneg M, hMc⟩ ⟨(Nat.cast_nonneg M).trans hx.1, hxc⟩ hx.1)
        · exact (min_le_right _ _).trans (hf_anti hcx.le hcM1.le hx.2)
      have h_min_int : min (f (M : ℝ)) (f ((M : ℝ) + 1)) ≤
          ∫ x in (M : ℝ)..((M : ℝ) + 1), f x := by
        calc min (f (M : ℝ)) (f ((M : ℝ) + 1))
            = ∫ _ in (M : ℝ)..((M : ℝ) + 1), min (f (M : ℝ)) (f ((M : ℝ) + 1)) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          _ ≤ ∫ x in (M : ℝ)..((M : ℝ) + 1), f x :=
              intervalIntegral.integral_mono_on (by linarith)
                intervalIntegrable_const (hf_int (M : ℝ) ((M : ℝ) + 1)) h_min_pt
      have h_max_bd : max (f (M : ℝ)) (f ((M : ℝ) + 1)) ≤ 1 / (a * Real.exp 1) :=
        max_le (sq_mul_exp_neg_le ha _) (sq_mul_exp_neg_le ha _)
      have h_mid : f (M : ℝ) + f ((M : ℝ) + 1) ≤
          (∫ x in (M : ℝ)..((M : ℝ) + 1), f x) + 1 / (a * Real.exp 1) := by
        have hmm := min_add_max (f (M : ℝ)) (f ((M : ℝ) + 1))
        linarith
      have h_right : ∑ k ∈ Finset.Ico (M + 1) K, f ((k : ℝ) + 1) ≤
          ∫ x in ((M : ℝ) + 1)..(K : ℝ), f x := by
        have h_eq : ∑ k ∈ Finset.Ico (M + 1) K, f ((k : ℝ) + 1) =
            ∑ k ∈ Finset.Ico (M + 1) K, f ((k + 1 : ℕ) : ℝ) :=
          Finset.sum_congr rfl fun k _ ↦ by push_cast; rfl
        have h_int_eq : ∫ x in ((M : ℝ) + 1)..(K : ℝ), f x =
            ∫ x in ((M + 1 : ℕ) : ℝ)..(K : ℝ), f x := by
          push_cast; rfl
        rw [h_eq, h_int_eq]
        refine AntitoneOn.sum_le_integral_Ico (f := f) hM1_K (hf_anti.mono ?_)
        intro x hx
        exact le_trans (by push_cast; exact hcM1.le) hx.1
      have hadd1 : (∫ x in (0 : ℝ)..1, f x) + (∫ x in (1 : ℝ)..(M : ℝ), f x) =
          ∫ x in (0 : ℝ)..(M : ℝ), f x :=
        intervalIntegral.integral_add_adjacent_intervals (hf_int 0 1) (hf_int 1 (M : ℝ))
      have hadd2 : (∫ x in (0 : ℝ)..(M : ℝ), f x) + (∫ x in (M : ℝ)..((M : ℝ) + 1), f x) =
          ∫ x in (0 : ℝ)..((M : ℝ) + 1), f x :=
        intervalIntegral.integral_add_adjacent_intervals
          (hf_int 0 (M : ℝ)) (hf_int (M : ℝ) ((M : ℝ) + 1))
      have hadd3 : (∫ x in (0 : ℝ)..((M : ℝ) + 1), f x) +
          (∫ x in ((M : ℝ) + 1)..(K : ℝ), f x) = ∫ x in (0 : ℝ)..(K : ℝ), f x :=
        intervalIntegral.integral_add_adjacent_intervals
          (hf_int 0 ((M : ℝ) + 1)) (hf_int ((M : ℝ) + 1) (K : ℝ))
      linarith
  have h_int_bd : ∫ x in (0 : ℝ)..(K : ℝ), f x ≤ Real.sqrt π / (4 * a * Real.sqrt a) :=
    intervalIntegral_sq_mul_exp_neg_le ha (Nat.cast_nonneg K)
  linarith

private lemma qPartialHalfNormSq_le_of_lt_one {ρ : ℝ} (hρ : 0 < ρ)
    (ha1 : 2 * π ^ 2 * ρ < 1) :
    qPartialHalfNormSq ρ ≤ 1 / (48 * ρ ^ 2) := by
  let a : ℝ := 2 * π ^ 2 * ρ
  have ha : 0 < a := by positivity
  have hs_term := summable_qPartialHalfNormSq hρ
  have h_eq : ∀ k : ℕ, dirichletEig k * Real.exp (-2 * dirichletEig k * ρ) =
      π ^ 2 * (((k : ℝ) + 1) ^ 2 * Real.exp (-a * ((k : ℝ) + 1) ^ 2)) := fun k ↦ by
    rw [dirichletEig_apply,
      show -2 * (((k : ℝ) + 1) * π) ^ 2 * ρ = -a * ((k : ℝ) + 1) ^ 2 by dsimp [a]; ring]
    ring
  have hs_f : Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2 * Real.exp (-a * ((k : ℝ) + 1) ^ 2) := by
    have h := hs_term.mul_left (π ^ 2)⁻¹
    refine h.congr fun k ↦ ?_
    rw [h_eq k, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 pi_ne_zero), one_mul]
  have h_tsum : ∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * Real.exp (-a * ((k : ℝ) + 1) ^ 2) ≤
      Real.sqrt π / (4 * a * Real.sqrt a) + 1 / (a * Real.exp 1) :=
    le_of_tendsto' hs_f.hasSum.tendsto_sum_nat (sum_range_sq_mul_exp_neg_le ha ha1)
  have hq_eq : qPartialHalfNormSq ρ =
      π ^ 2 * ∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * Real.exp (-a * ((k : ℝ) + 1) ^ 2) := by
    rw [qPartialHalfNormSq_def]
    calc ∑' k : ℕ, dirichletEig k * Real.exp (-2 * dirichletEig k * ρ)
        = ∑' k : ℕ, π ^ 2 * (((k : ℝ) + 1) ^ 2 * Real.exp (-a * ((k : ℝ) + 1) ^ 2)) :=
          tsum_congr h_eq
      _ = π ^ 2 * ∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * Real.exp (-a * ((k : ℝ) + 1) ^ 2) :=
          tsum_mul_left
  have hρ_eq : ρ = a / (2 * π ^ 2) := by
    dsimp [a]; have hpi : π ≠ 0 := pi_ne_zero; field_simp
  have h_t1 : π ^ 2 * (Real.sqrt π / (4 * a * Real.sqrt a)) * ρ ^ 2 =
      (1 / (4 * π ^ 2)) * (Real.sqrt π * Real.sqrt a / 4) := by
    calc π ^ 2 * (Real.sqrt π / (4 * a * Real.sqrt a)) * ρ ^ 2
        = π ^ 2 * (Real.sqrt π / (4 * a * Real.sqrt a)) * (a / (2 * π ^ 2)) ^ 2 := by
          rw [hρ_eq]
      _ = (1 / (4 * π ^ 2)) * (Real.sqrt π * (a / Real.sqrt a) / 4) := by
          have hpi : π ≠ 0 := pi_ne_zero
          have ha_ne : a ≠ 0 := ha.ne'
          have hsa_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
          field_simp; norm_num
      _ = (1 / (4 * π ^ 2)) * (Real.sqrt π * Real.sqrt a / 4) := by
          have hdiv : a / Real.sqrt a = Real.sqrt a := by
            rw [div_eq_iff (Real.sqrt_pos.mpr ha).ne', Real.mul_self_sqrt ha.le]
          rw [hdiv]
  have h_t2 : π ^ 2 * (1 / (a * Real.exp 1)) * ρ ^ 2 =
      (1 / (4 * π ^ 2)) * (a / Real.exp 1) := by
    rw [hρ_eq]
    have hpi : π ≠ 0 := pi_ne_zero
    have ha_ne : a ≠ 0 := ha.ne'
    have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    field_simp; ring
  have hsqrt_pi : Real.sqrt π < 1.78 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_d2])
  have hsqrt_a : Real.sqrt a < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith)
  have hbd1 : Real.sqrt π * Real.sqrt a / 4 ≤ 1.78 / 4 := by
    nlinarith [Real.sqrt_nonneg π, Real.sqrt_nonneg a]
  have hbd2 : a / Real.exp 1 ≤ 24 / 65 :=
    (div_le_iff₀ (Real.exp_pos 1)).mpr (by nlinarith [exp_one_ge_65_div_24])
  have hpi2_lo : (3.14 : ℝ) ^ 2 < π ^ 2 := by nlinarith [Real.pi_gt_d2]
  have hnum : (1.78 : ℝ) / 4 + 24 / 65 ≤ π ^ 2 / 12 := by linarith
  have hprod : qPartialHalfNormSq ρ * ρ ^ 2 ≤ 1 / 48 := by
    calc qPartialHalfNormSq ρ * ρ ^ 2
        ≤ π ^ 2 * (Real.sqrt π / (4 * a * Real.sqrt a) + 1 / (a * Real.exp 1)) * ρ ^ 2 := by
          rw [hq_eq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h_tsum (sq_nonneg π)) (sq_nonneg ρ)
      _ = π ^ 2 * (Real.sqrt π / (4 * a * Real.sqrt a)) * ρ ^ 2 +
            π ^ 2 * (1 / (a * Real.exp 1)) * ρ ^ 2 := by ring
      _ = (1 / (4 * π ^ 2)) * (Real.sqrt π * Real.sqrt a / 4 + a / Real.exp 1) := by
          rw [h_t1, h_t2]; ring
      _ ≤ (1 / (4 * π ^ 2)) * (1.78 / 4 + 24 / 65) :=
          mul_le_mul_of_nonneg_left (add_le_add hbd1 hbd2) (by positivity)
      _ ≤ (1 / (4 * π ^ 2)) * (π ^ 2 / 12) :=
          mul_le_mul_of_nonneg_left hnum (by positivity)
      _ = 1 / 48 := by have hpi : π ≠ 0 := pi_ne_zero; field_simp; ring
  exact (le_div_iff₀ (by positivity)).mpr (by linarith [hprod])

/-- Summability and exact paper upper bound `‖Q_{∂ρ}^{1/2}‖₂² ≤ 1 / (48 ρ²)` for the true
(unhalved) Hilbert–Schmidt norm square `qPartialHalfNormSq ρ` for all `0 < ρ` (`\label{cor:trest}`,
L466; `not_qPartialHalfNormSq_half_eq` disproves only the intermediate halved series identity). -/
theorem qPartialHalfNormSq_le {ρ : ℝ} (hρ : 0 < ρ) :
    qPartialHalfNormSq ρ ≤ 1 / (48 * ρ ^ 2) := by
  by_cases ha : 1 ≤ 2 * π ^ 2 * ρ
  · exact qPartialHalfNormSq_le_of_one_le hρ ha
  · exact qPartialHalfNormSq_le_of_lt_one hρ (lt_of_not_ge ha)

/-- Strict positivity `0 < qPartialHalfNormSq ρ` for `0 < ρ`. -/
theorem qPartialHalfNormSq_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < qPartialHalfNormSq ρ := by
  rw [qPartialHalfNormSq_def]
  have hs_term := summable_qPartialHalfNormSq hρ
  have h0_pos : 0 < dirichletEig 0 * Real.exp (-2 * dirichletEig 0 * ρ) :=
    mul_pos (dirichletEig_pos 0) (Real.exp_pos _)
  exact lt_of_lt_of_le h0_pos
    (hs_term.le_tsum 0 fun k _ ↦ mul_nonneg (dirichletEig_nonneg k) (Real.exp_pos _).le)

/-- Case-1 erratum witness (`\label{cor:trest}`, L466): the Hilbert–Schmidt norm square of
`Q_{∂ρ}^{1/2}` defined at L458 (`∑_k ‖Q_{∂ρ}^{1/2} e_k‖_{L²}²`) differs from the halved series
on L466 by a factor of `2` for every `ρ > 0`. -/
theorem not_qPartialHalfNormSq_half_eq {ρ : ℝ} (hρ : 0 < ρ) :
    (∑' k : ℕ, ∫ x in (0 : ℝ)..1, (qPartialHalfVec ρ k x) ^ 2) ≠
      (1 / 2 : ℝ) * qPartialHalfNormSq ρ := by
  rw [tsum_qPartialHalfVec_L2_normSq]
  have hpos := qPartialHalfNormSq_pos hρ
  linarith

/-! ### 3. Bellman–Grönwall integral inequality -/

/-- Bellman–Grönwall inequality (`\label{lem:3.2}`, L489–498): if `u, α, β` are continuous on
`[0, T]` with `0 ≤ β` and `u(t) ≤ α(t) + ∫₀ᵗ β(s) u(s) ds` for `t ∈ [0, T]`, then
`u(t) ≤ α(t) + ∫₀ᵗ α(τ) β(τ) exp(∫_τᵗ β(s) ds) dτ`. -/
theorem gronwall_le_add_integral_exp {T : ℝ} {u α β : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 T)) (hα : ContinuousOn α (Icc 0 T))
    (hβ : ContinuousOn β (Icc 0 T)) (hβ₀ : ∀ t ∈ Icc 0 T, 0 ≤ β t)
    (hle : ∀ t ∈ Icc 0 T, u t ≤ α t + ∫ s in (0 : ℝ)..t, β s * u s) :
    ∀ t ∈ Icc 0 T,
      u t ≤ α t + ∫ τ in (0 : ℝ)..t, α τ * β τ * Real.exp (∫ s in τ..t, β s) :=
  ODE.le_add_integral_exp_of_le_add_integral_mul hu hα hβ hβ₀ hle

end

end Papers.arxiv_2510_01950

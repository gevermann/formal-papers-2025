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

public import Papers.arxiv_2510_01950.TraceAndGronwallBounds
public import PaperLib.Probability.StochasticPartialDifferentialEquation.MildSemilinear
public import PaperLib.Probability.StochasticPartialDifferentialEquation.DissipativeMild
public import PaperLib.Probability.StochasticPartialDifferentialEquation.SpectralGalerkin
public import PaperLib.Probability.VariationalSPDE.CylindricalElem
public import PaperLib.Probability.VariationalSPDE.CylindricalIntegral
public import PaperLib.Probability.VariationalSPDE.CylindricalWiener
public import PaperLib.Probability.VariationalSPDE.Solution
public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckCovariance
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.SpecialFunctions.Gaussian.LatticeSum
import TauCeti.Probability.BrownianMotion.Martingale

/-!
# Spatial Rescaling, Mild SPDE `(2.4)` Formulation, and Linear OU Mode Law

This module formalizes:
1. The Case-1 Dirichlet reflection erratum in `rhoM` (`L256`), together with the repaired rescaled
   kernel `rhoMRepaired` and its identity
   `√(2M) * rhoMRepaired M ρ (2Mx - M) (2My - M) = rhoTilde ρ x y`.
2. The Dirichlet Laplacian semigroup `spdeSemigroup K M`, the Nemytskii drift
   `spdeDriftOp ε δ γ K` (with global Lipschitz, dissipativity, one-sided energy bounds, exact
   linear simplification at `ε = 1`, and interior linear coincidence on `[-(1 - δ), 1 - δ]`).
3. The canonical `ℱ 0`-measurable full-measure path event `goodBrownianEvent B`, colored Wiener
   process `wRho`, pathwise stochastic convolution `spdeStocConv`, and globally unique continuous,
   strongly adapted mild solution `spdeMildSol` of SPDE `(2.4)`.
4. At `ε = 1`, exact identification of every modal coordinate
   `sineBasis.repr (spdeMildSol 1 δ γ K M ρ u₀ B t ω) k` with Doob's pathwise Ornstein–Uhlenbeck
   process `ornsteinUhlenbeckPathwise`, yielding exact Gaussian marginal laws, modal variances,
   and mutual independence `iIndepFun` across all modes `k : ℕ`.

## Main declarations

* `not_rhoM_neg_self_eq_zero`, `rhoMRepaired`, `sqrt_two_mul_rhoMRepaired`
* `spdeEigenvalue`, `spdeSemigroup`, `spdeDriftFun`, `spdeDriftOp`, `norm_spdeDriftOp_sub_le`,
  `inner_sub_spdeDriftOp_sub_le`, `uPotential_one`, `drift_one`, `spdeDriftOp_one`,
  `uPotential_eq_neg_mul_of_abs_le`, `spdeDriftFun_eq_linear_of_abs_le`
* `brownianSupNorm`, `goodBrownianEvent`, `ae_mem_goodBrownianEvent`,
  `measurableSet_goodBrownianEvent_zero`, `wRho`, `spdeStocConv`, `spdeMildSol`,
  `isMildSemilinearSolution_spdeMildSol`, `existsUnique_isMildSemilinearSolution_spde`
* `ouModeDamping`, `ouModeSigma`, `ouModeVar`, `repr_spdeMildSol_one`,
  `hasLaw_repr_spdeMildSol_one`, `variance_repr_spdeMildSol_one`,
  `iIndepFun_repr_spdeMildSol_one`
-/

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped BigOperators InnerProductSpace NNReal ENNReal Topology

namespace Papers.arxiv_2510_01950

public section

/-! ### 1. Rescaling erratum in `rhoM` (`L256`) and repaired rescaled kernel -/

/-- Counterexample showing the paper's `L256` formula `rhoM` fails Dirichlet boundary vanishing
at `x = -M` due to missing `+ 2M` inside `4Mn + y + x`: at `M = 1, ρ = 1 / 64, x = -1, y = 1 / 2`,
the `n = 0` reflection term equals `-exp(-1) < -1 / 3` and dominates the first sum (`< 1 / 3`). -/
theorem not_rhoM_neg_self_eq_zero :
    rhoM 1 (1 / 64) (-1) (1 / 2) < 0 ∧ rhoM 1 (1 / 64) (-1) (1 / 2) ≠ 0 := by
  have hpref : 0 < (8 * (1 : ℝ) * π * (1 / 64)) ^ (-(1 / 2 : ℝ)) := by positivity
  have hexp1 : (1 / 4 : ℝ) ≤ Real.exp (-1 : ℝ) := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hsq := pow_le_pow_left₀ (by positivity) hhalf 2
    rw [← Real.exp_nat_mul] at hsq
    exact (by norm_num : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ 2).trans
      (hsq.trans_eq (by congr 1; ring))
  have heq : (16 : ℝ) * 1 ^ 2 * (1 / 64) = 1 / 4 := by norm_num
  have hsum_pos : Summable fun n : ℤ ↦
      Real.exp (-(4 * (1 : ℝ) * n + 1 / 2 - (-1)) ^ 2 / (16 * 1 ^ 2 * (1 / 64))) := by
    refine (Real.summable_abs_pow_mul_exp_neg_sub_sq_div 0 (-(3 / 8))
      (by norm_num : (0 : ℝ) < 1 / 64)).congr fun n ↦ ?_
    simp only [pow_zero, one_mul, sub_neg_eq_add]
    congr 1; ring
  have hsum_neg : Summable fun n : ℤ ↦
      Real.exp (-(4 * (1 : ℝ) * n + 1 / 2 + (-1)) ^ 2 / (16 * 1 ^ 2 * (1 / 64))) := by
    refine (Real.summable_abs_pow_mul_exp_neg_sub_sq_div 0 (1 / 8)
      (by norm_num : (0 : ℝ) < 1 / 64)).congr fun n ↦ ?_
    simp only [pow_zero, one_mul]
    congr 1; ring
  have hlower : (1 / 4 : ℝ) ≤ ∑' n : ℤ,
      Real.exp (-(4 * (1 : ℝ) * n + 1 / 2 + (-1)) ^ 2 / (16 * 1 ^ 2 * (1 / 64))) := by
    have hle0 := hsum_neg.le_tsum (0 : ℤ) fun k _ ↦ (Real.exp_pos _).le
    have h0 : -(4 * (1 : ℝ) * ((0 : ℤ) : ℝ) + 1 / 2 + (-1)) ^ 2 / (16 * 1 ^ 2 * (1 / 64)) = -1 := by
      norm_num
    change Real.exp (-(4 * (1 : ℝ) * ((0 : ℤ) : ℝ) + 1 / 2 + (-1)) ^ 2 /
      (16 * 1 ^ 2 * (1 / 64))) ≤ _ at hle0
    rw [h0] at hle0
    exact hexp1.trans hle0
  have hbound_pos : ∀ n : ℤ,
      Real.exp (-(4 * (1 : ℝ) * n + 1 / 2 - (-1)) ^ 2 / (16 * 1 ^ 2 * (1 / 64))) ≤
        (1 / 10 : ℝ) * (1 / 4 : ℝ) ^ Int.natAbs n := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have h9 : (10 : ℝ) ≤ Real.exp 9 := by linarith [Real.add_one_le_exp (9 : ℝ)]
      have hexp9 : Real.exp (-9) ≤ 1 / 10 := by
        rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
        exact h9
      have harg0 : -(4 * (1 : ℝ) * (0 : ℤ) + 1 / 2 - (-1)) ^ 2 / (16 * 1 ^ 2 * (1 / 64)) = -9 := by
        norm_num
      rw [harg0, Int.natAbs_zero, pow_zero, mul_one]
      exact hexp9
    · have hna : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have hmin : (5 / 2 : ℝ) * |(n : ℝ)| ≤ |4 * (1 : ℝ) * n + 1 / 2 - (-1)| := by
        have htri := abs_sub_abs_le_abs_sub (4 * (n : ℝ)) (-(3 / 2))
        have h4abs : |4 * (n : ℝ)| = 4 * |(n : ℝ)| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        have h32 : |(-(3 / 2) : ℝ)| = 3 / 2 := by norm_num
        have heq_sub : 4 * (n : ℝ) - -(3 / 2) = 4 * (1 : ℝ) * n + 1 / 2 - (-1) := by ring
        rw [h4abs, h32, heq_sub] at htri
        linarith
      have hsq : (25 : ℝ) * (n : ℝ) ^ 2 ≤
          4 * (4 * (1 : ℝ) * n + 1 / 2 - (-1)) ^ 2 := by
        have hm := mul_self_le_mul_self (by positivity : 0 ≤ (5 / 2 : ℝ) * |(n : ℝ)|) hmin
        nlinarith [sq_abs (n : ℝ), sq_abs (4 * (1 : ℝ) * n + 1 / 2 - (-1))]
      have hnat : (Int.natAbs n : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hcast : (Int.natAbs n : ℝ) = |(n : ℝ)| :=
          (Nat.cast_natAbs n).trans (Int.cast_abs (R := ℝ))
        rw [hcast, ← sq_abs (n : ℝ)]
        nlinarith
      have hneg_exp : -(4 * (1 : ℝ) * n + 1 / 2 - (-1)) ^ 2 / (16 * 1 ^ 2 * (1 / 64)) ≤
          -25 * (Int.natAbs n : ℝ) := by
        rw [heq]; linarith
      have hexp25 : Real.exp (-25) ≤ (1 / 40 : ℝ) := by
        rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
        have h5 : (6 : ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp (5 : ℝ)]
        have hp5 : (6 : ℝ) ^ 5 ≤ Real.exp 5 ^ 5 := pow_le_pow_left₀ (by positivity) h5 5
        rw [← Real.exp_nat_mul, show (5 : ℕ) * (5 : ℝ) = 25 by norm_num] at hp5
        exact (by norm_num : (40 : ℝ) ≤ (6 : ℝ) ^ 5).trans hp5
      have hk1 : 1 ≤ Int.natAbs n := Int.natAbs_pos.mpr hn
      have hpow_le : (1 / 40 : ℝ) ^ Int.natAbs n ≤
          (1 / 10 : ℝ) * (1 / 4 : ℝ) ^ Int.natAbs n := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk1)
        rw [hm, pow_succ', pow_succ']
        have hle1 : (1 / 40 : ℝ) ^ m ≤ (1 / 4 : ℝ) ^ m :=
          pow_le_pow_left₀ (by positivity) (by norm_num) m
        nlinarith
      calc Real.exp (-(4 * (1 : ℝ) * n + 1 / 2 - (-1)) ^ 2 / (16 * 1 ^ 2 * (1 / 64)))
          ≤ Real.exp (-25 * (Int.natAbs n : ℝ)) := Real.exp_le_exp.mpr hneg_exp
        _ = (Real.exp (-25)) ^ Int.natAbs n := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (1 / 40 : ℝ) ^ Int.natAbs n := pow_le_pow_left₀ (Real.exp_pos _).le hexp25 _
        _ ≤ (1 / 10 : ℝ) * (1 / 4 : ℝ) ^ Int.natAbs n := hpow_le
  have hgeom : Summable fun k : ℕ ↦ (1 / 4 : ℝ) ^ k :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hZ0 : Summable fun n : ℤ ↦ (1 / 4 : ℝ) ^ Int.natAbs n :=
    summable_int_iff_summable_nat_and_neg.mpr ⟨hgeom,
      hgeom.congr fun k ↦ by simp [Int.natAbs_neg, Int.natAbs_natCast]⟩
  have hZ : Summable fun n : ℤ ↦ (1 / 10 : ℝ) * (1 / 4 : ℝ) ^ Int.natAbs n := hZ0.mul_left _
  have htsum_bound : ∑' n : ℤ,
      Real.exp (-(4 * (1 : ℝ) * n + 1 / 2 - (-1)) ^ 2 / (16 * 1 ^ 2 * (1 / 64))) < 1 / 4 := by
    have hle := hsum_pos.tsum_le_tsum hbound_pos hZ
    have hsplit := tsum_int_split_zero_neg_one (fun n : ℤ ↦ (1 / 4 : ℝ) ^ Int.natAbs n) hZ0
    have hg1 : ∑' k : ℕ, (1 / 4 : ℝ) ^ k = 4 / 3 := by
      rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num
    have hp1 : ∑' k : ℕ, (1 / 4 : ℝ) ^ Int.natAbs ((k : ℤ) + 1) = 1 / 3 := by
      have heq : (fun k : ℕ ↦ (1 / 4 : ℝ) ^ Int.natAbs ((k : ℤ) + 1)) =
          fun k : ℕ ↦ (1 / 4 : ℝ) ^ k * (1 / 4 : ℝ) := funext fun k ↦ by
        rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast, pow_succ]
      rw [heq, tsum_mul_right, hg1]; norm_num
    have hp2 : ∑' k : ℕ, (1 / 4 : ℝ) ^ Int.natAbs (-((k : ℤ) + 2)) = 1 / 12 := by
      have heq : (fun k : ℕ ↦ (1 / 4 : ℝ) ^ Int.natAbs (-((k : ℤ) + 2))) =
          fun k : ℕ ↦ (1 / 4 : ℝ) ^ k * (1 / 16 : ℝ) := funext fun k ↦ by
        rw [Int.natAbs_neg, show ((k : ℤ) + 2) = ((k + 2 : ℕ) : ℤ) by push_cast; rfl,
          Int.natAbs_natCast, pow_add]; norm_num
      rw [heq, tsum_mul_right, hg1]; norm_num
    have hf01 : (1 / 4 : ℝ) ^ Int.natAbs (0 : ℤ) + (1 / 4 : ℝ) ^ Int.natAbs (-1 : ℤ) = 5 / 4 := by
      norm_num
    rw [tsum_mul_left, hsplit, hf01, hp1, hp2] at hle
    linarith
  have hneg : rhoM 1 (1 / 64) (-1) (1 / 2) < 0 := by
    rw [rhoM_apply, hsum_pos.tsum_sub hsum_neg]
    exact mul_neg_of_pos_of_neg hpref (sub_neg.mpr (htsum_bound.trans_le hlower))
  exact ⟨hneg, hneg.ne⟩

/-- Repaired Dirichlet heat kernel on `[-M, M]` (`\label{sec:2.1}`, L256), fixing the missing
`+ 2M` inside the reflection sum by rescaling `rhoTilde`. -/
noncomputable def rhoMRepaired (M ρ x y : ℝ) : ℝ :=
  (2 * M) ^ (-(1 / 2 : ℝ)) * rhoTilde ρ ((x + M) / (2 * M)) ((y + M) / (2 * M))

/-- Definitional identity for `rhoMRepaired`. -/
theorem rhoMRepaired_def (M ρ : ℝ) :
    rhoMRepaired M ρ = fun x y ↦
      (2 * M) ^ (-(1 / 2 : ℝ)) * rhoTilde ρ ((x + M) / (2 * M)) ((y + M) / (2 * M)) := by rfl

/-- Pointwise evaluation for `rhoMRepaired`. -/
@[simp, grind =] theorem rhoMRepaired_apply (M ρ x y : ℝ) :
    rhoMRepaired M ρ x y =
      (2 * M) ^ (-(1 / 2 : ℝ)) * rhoTilde ρ ((x + M) / (2 * M)) ((y + M) / (2 * M)) := by rfl

/-- Right-endpoint Dirichlet vanishing `\tilde{ρ}(1, y) = 0`. -/
@[simp] theorem rhoTilde_one_left (ρ y : ℝ) : rhoTilde ρ 1 y = 0 := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · rw [rhoTilde_apply]
    rcases eq_or_lt_of_le hρ with rfl | hneg
    · simp
    · have h4 : 4 * π * ρ < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
      have hrpow : (4 * π * ρ) ^ (-(1 / 2 : ℝ)) = 0 := by
        rw [Real.rpow_def_of_neg h4, neg_mul, Real.cos_neg,
          show (1 / 2 : ℝ) * π = π / 2 by ring, Real.cos_pi_div_two, mul_zero]
      rw [hrpow, zero_mul]
  · simp only [rhoTilde_apply]
    have hsum1 : Summable fun n : ℤ ↦ Real.exp (-(2 * (n : ℝ) + y - 1) ^ 2 / (4 * ρ)) := by
      refine (Real.summable_abs_pow_mul_exp_neg_sub_sq_div 0 (-(y - 1) / 2) hρ).congr fun n ↦ ?_
      simp only [pow_zero, one_mul]; congr 1; field_simp; ring
    have hsum2 : Summable fun n : ℤ ↦ Real.exp (-(2 * (n : ℝ) + y + 1) ^ 2 / (4 * ρ)) := by
      refine (Real.summable_abs_pow_mul_exp_neg_sub_sq_div 0 (-(y + 1) / 2) hρ).congr fun n ↦ ?_
      simp only [pow_zero, one_mul]; congr 1; field_simp; ring
    rw [hsum1.tsum_sub hsum2]
    have hshift : (∑' n : ℤ, Real.exp (-(2 * (n : ℝ) + y - 1) ^ 2 / (4 * ρ))) =
        ∑' n : ℤ, Real.exp (-(2 * (n : ℝ) + y + 1) ^ 2 / (4 * ρ)) := by
      refine ((Equiv.addRight (1 : ℤ)).tsum_eq
        (fun n : ℤ ↦ Real.exp (-(2 * (n : ℝ) + y - 1) ^ 2 / (4 * ρ)))).symm.trans ?_
      refine tsum_congr fun n ↦ ?_
      change Real.exp (-(2 * ((n + 1 : ℤ) : ℝ) + y - 1) ^ 2 / (4 * ρ)) = _
      push_cast; congr 2; ring
    rw [hshift, sub_self, mul_zero]

/-- Right-endpoint Dirichlet vanishing `\tilde{ρ}(x, 1) = 0`. -/
@[simp] theorem rhoTilde_one_right (ρ x : ℝ) : rhoTilde ρ x 1 = 0 := by
  rw [rhoTilde_symm, rhoTilde_one_left]

/-- Dirichlet boundary vanishing of `rhoMRepaired` at `x = -M`. -/
theorem rhoMRepaired_neg_left (M ρ y : ℝ) : rhoMRepaired M ρ (-M) y = 0 := by
  simp [rhoMRepaired_apply]

/-- Dirichlet boundary vanishing of `rhoMRepaired` at `x = M` (`M ≠ 0`). -/
theorem rhoMRepaired_pos_left {M : ℝ} (hM : M ≠ 0) (ρ y : ℝ) : rhoMRepaired M ρ M y = 0 := by
  rw [rhoMRepaired_apply, show (M + M) / (2 * M) = 1 by field_simp [hM]; ring, rhoTilde_one_left,
    mul_zero]

/-- Exact spatial rescaling identity `√(2M) * rhoMRepaired M ρ (2Mx - M) (2My - M) = rhoTilde ρ x y`
for `0 < M` (`\label{sec:2.1}`, L280). -/
theorem sqrt_two_mul_rhoMRepaired {M : ℝ} (hM : 0 < M) (ρ x y : ℝ) :
    Real.sqrt (2 * M) * rhoMRepaired M ρ (2 * M * x - M) (2 * M * y - M) = rhoTilde ρ x y := by
  have h2M : 0 < 2 * M := by positivity
  have hx : (2 * M * x - M + M) / (2 * M) = x := by field_simp [h2M.ne']; ring
  have hy : (2 * M * y - M + M) / (2 * M) = y := by field_simp [h2M.ne']; ring
  rw [rhoMRepaired_apply, hx, hy, ← mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add h2M]; norm_num

/-! ### 2. SPDE `(2.4)` semigroup, nonlinear drift, and exact linear OU regime -/

/-- Scaled Dirichlet Laplacian eigenvalue `K / (4 M²) * ((k + 1) π)²` of `- (K / (4 M²)) Δ`. -/
noncomputable def spdeEigenvalue (K M : ℝ) (k : ℕ) : ℝ := K / (4 * M ^ 2) * dirichletEig k

/-- Definitional identity for `spdeEigenvalue`. -/
theorem spdeEigenvalue_def (K M : ℝ) :
    spdeEigenvalue K M = fun k : ℕ ↦ K / (4 * M ^ 2) * dirichletEig k := by rfl

/-- Pointwise evaluation of `spdeEigenvalue`. -/
@[simp, grind =] theorem spdeEigenvalue_apply (K M : ℝ) (k : ℕ) :
    spdeEigenvalue K M k = K / (4 * M ^ 2) * dirichletEig k := by rfl

/-- Nonnegativity of `spdeEigenvalue K M k` for `0 ≤ K`. -/
theorem spdeEigenvalue_nonneg {K : ℝ} (hK : 0 ≤ K) (M : ℝ) (k : ℕ) : 0 ≤ spdeEigenvalue K M k :=
  mul_nonneg (div_nonneg hK (by positivity)) (dirichletEig_nonneg k)

/-- Lower bound `K * π² / (4 M²) ≤ spdeEigenvalue K M k` for `0 ≤ K`. -/
theorem spdeEigenvalue_ge {K : ℝ} (hK : 0 ≤ K) (M : ℝ) (k : ℕ) :
    K * π ^ 2 / (4 * M ^ 2) ≤ spdeEigenvalue K M k := by
  rw [spdeEigenvalue_apply, show K * π ^ 2 / (4 * M ^ 2) = K / (4 * M ^ 2) * π ^ 2 by ring]
  exact mul_le_mul_of_nonneg_left (pi_sq_le_dirichletEig k) (div_nonneg hK (by positivity))

/-- Strict positivity `0 < spdeEigenvalue K M k` for `0 < K` and `M ≠ 0`. -/
theorem spdeEigenvalue_pos {K M : ℝ} (hK : 0 < K) (hM : M ≠ 0) (k : ℕ) :
    0 < spdeEigenvalue K M k :=
  mul_pos (div_pos hK (by positivity)) (dirichletEig_pos k)

/-- Heat semigroup `S(t) = exp(t * (K / (4 M²)) Δ)` on `StateSpace`. -/
noncomputable def spdeSemigroup (K M : ℝ) (hK : 0 ≤ K) :
    TauCeti.Semigroups.StronglyContinuousSemigroup StateSpace :=
  sineBasis.spectralSemigroup (spdeEigenvalue K M) (spdeEigenvalue_nonneg hK M)

/-- Definitional identity for `spdeSemigroup`. -/
theorem spdeSemigroup_def (K M : ℝ) (hK : 0 ≤ K) : spdeSemigroup K M hK =
    sineBasis.spectralSemigroup (spdeEigenvalue K M) (spdeEigenvalue_nonneg hK M) := by rfl

/-- Negative growth bound `-(K π² / (4 M²))` of `spdeSemigroup K M hK`. -/
theorem spdeSemigroup_hasGrowthBound {K : ℝ} (hK : 0 ≤ K) (M : ℝ) :
    (spdeSemigroup K M hK).HasGrowthBound (-(K * π ^ 2 / (4 * M ^ 2))) 1 := by
  refine TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl fun t ht ↦ ?_
  rw [spdeSemigroup_def, HilbertBasis.spectralSemigroup_realOperator, one_mul]
  exact sineBasis.norm_spectralSemigroupOp_le_exp (spdeEigenvalue_nonneg hK M)
    (spdeEigenvalue_ge hK M) ht

/-- Scalar drift nonlinearity `x ↦ 2 K x + b(x)` of SPDE `(2.4)`. -/
noncomputable def spdeDriftFun (ε δ γ K x : ℝ) : ℝ := 2 * K * x + drift ε δ γ x

/-- Definitional identity for `spdeDriftFun`. -/
theorem spdeDriftFun_def (ε δ γ K : ℝ) :
    spdeDriftFun ε δ γ K = fun x ↦ 2 * K * x + drift ε δ γ x := by rfl

/-- Pointwise evaluation for `spdeDriftFun`. -/
@[simp, grind =] theorem spdeDriftFun_apply (ε δ γ K x : ℝ) :
    spdeDriftFun ε δ γ K x = 2 * K * x + drift ε δ γ x := by rfl

/-- Vanishing at zero `spdeDriftFun ε δ γ K 0 = 0`. -/
theorem spdeDriftFun_zero (ε δ γ K : ℝ) : spdeDriftFun ε δ γ K 0 = 0 := by
  simp [spdeDriftFun_apply, drift_zero]

/-- Odd symmetry `spdeDriftFun ε δ γ K (-x) = -spdeDriftFun ε δ γ K x`. -/
theorem spdeDriftFun_neg (ε δ γ K x : ℝ) :
    spdeDriftFun ε δ γ K (-x) = -spdeDriftFun ε δ γ K x := by
  simp only [spdeDriftFun_apply, drift_neg]; ring

/-- Nonnegative global Lipschitz constant `2 |K| + max ε⁻¹ 0 + |1 - γ|` for `spdeDriftOp`. -/
noncomputable def spdeDriftLipConst (ε γ K : ℝ) : ℝ := 2 * |K| + max ε⁻¹ 0 + |1 - γ|

/-- Nonnegativity of `spdeDriftLipConst`. -/
theorem spdeDriftLipConst_nonneg (ε γ K : ℝ) : 0 ≤ spdeDriftLipConst ε γ K := by
  dsimp [spdeDriftLipConst]; positivity

/-- Lipschitz bound on `spdeDriftFun`. -/
theorem abs_spdeDriftFun_sub_le {ε δ γ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (K x y : ℝ) :
    |spdeDriftFun ε δ γ K x - spdeDriftFun ε δ γ K y| ≤
      spdeDriftLipConst ε γ K * |x - y| := by
  rw [spdeDriftFun_apply, spdeDriftFun_apply,
    show 2 * K * x + drift ε δ γ x - (2 * K * y + drift ε δ γ y) =
      2 * K * (x - y) + (drift ε δ γ x - drift ε δ γ y) by ring]
  have h1 : |2 * K * (x - y)| = 2 * |K| * |x - y| := by
    rw [abs_mul, abs_mul, abs_of_pos two_pos]
  have h2 := abs_drift_sub_le (γ := γ) hε hε1 hδ x y
  have hmax : max ε⁻¹ 0 = ε⁻¹ := max_eq_left (inv_nonneg.mpr hε.le)
  calc |2 * K * (x - y) + (drift ε δ γ x - drift ε δ γ y)|
      ≤ |2 * K * (x - y)| + |drift ε δ γ x - drift ε δ γ y| := abs_add_le _ _
    _ ≤ 2 * |K| * |x - y| + (ε⁻¹ + |1 - γ|) * |x - y| := add_le_add h1.le h2
    _ = spdeDriftLipConst ε γ K * |x - y| := by rw [spdeDriftLipConst, hmax]; ring

/-- Membership of `x ↦ spdeDriftFun ε δ γ K (u x)` in `L²((0, 1))`. -/
theorem memLp_spdeDriftFun {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (γ K : ℝ) (u : StateSpace) :
    MemLp (fun x ↦ spdeDriftFun ε δ γ K (u x)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hcont : Continuous (spdeDriftFun ε δ γ K) :=
    (continuous_const.mul continuous_id).add (contDiff_drift (n := 1) hε.ne' hδ).continuous
  have haesm : AEStronglyMeasurable (fun x ↦ spdeDriftFun ε δ γ K (u x))
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
  refine (MemLp.const_mul (Lp.memLp u).norm (spdeDriftLipConst ε γ K)).mono' haesm
    (Eventually.of_forall fun x ↦ ?_)
  have hbd := abs_spdeDriftFun_sub_le (γ := γ) hε hε1 hδ K (u x) 0
  simpa only [spdeDriftFun_zero, sub_zero, Real.norm_eq_abs, Pi.mul_apply, abs_abs] using hbd

/-- Nemytskii drift operator `F(u) = 2Ku + b(u)` on `StateSpace` for SPDE `(2.4)`. -/
noncomputable def spdeDriftOp (ε δ γ K : ℝ) (u : StateSpace) : StateSpace :=
  if h : 0 < ε ∧ ε ≤ 1 ∧ 0 < δ then
    (memLp_spdeDriftFun h.1 h.2.1 h.2.2 γ K u).toLp _
  else 0

/-- Almost-everywhere evaluation of `spdeDriftOp`. -/
theorem spdeDriftOp_ae_eq {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (γ K : ℝ) (u : StateSpace) :
    (spdeDriftOp ε δ γ K u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ spdeDriftFun ε δ γ K (u x) := by
  simp only [spdeDriftOp, hε, hε1, hδ, and_self, ↓reduceDIte]
  exact MemLp.coeFn_toLp _

/-- Vanishing at zero `spdeDriftOp ε δ γ K 0 = 0`. -/
@[simp]
theorem spdeDriftOp_zero (ε δ γ K : ℝ) : spdeDriftOp ε δ γ K 0 = 0 := by
  by_cases h : 0 < ε ∧ ε ≤ 1 ∧ 0 < δ
  · simp only [spdeDriftOp, h.1, h.2.1, h.2.2, and_self, ↓reduceDIte]
    apply Lp.ext
    filter_upwards [(memLp_spdeDriftFun h.1 h.2.1 h.2.2 γ K 0).coeFn_toLp,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with x hx hx0
    have hu0 : (0 : StateSpace) x = 0 := by simpa using hx0
    rw [hx, hu0]
    simp [spdeDriftFun_apply, drift_zero]
  · simp [spdeDriftOp, h]

/-- Global Lipschitz bound `‖F u - F v‖ ≤ spdeDriftLipConst ε γ K * ‖u - v‖` on `StateSpace`. -/
theorem norm_spdeDriftOp_sub_le (ε δ γ K : ℝ) (u v : StateSpace) :
    ‖spdeDriftOp ε δ γ K u - spdeDriftOp ε δ γ K v‖ ≤
      spdeDriftLipConst ε γ K * ‖u - v‖ := by
  by_cases h : 0 < ε ∧ ε ≤ 1 ∧ 0 < δ
  · let μ := volume.restrict (Ioo (0 : ℝ) 1)
    let w : StateSpace := spdeDriftOp ε δ γ K u - spdeDriftOp ε δ γ K v
    let z : StateSpace := spdeDriftLipConst ε γ K • (u - v)
    have hFu := spdeDriftOp_ae_eq h.1 h.2.1 h.2.2 γ K u
    have hFv := spdeDriftOp_ae_eq h.1 h.2.1 h.2.2 γ K v
    have hsub : (w : ℝ → ℝ) =ᵐ[μ]
        fun x ↦ spdeDriftFun ε δ γ K (u x) - spdeDriftFun ε δ γ K (v x) := by
      filter_upwards [Lp.coeFn_sub (spdeDriftOp ε δ γ K u) (spdeDriftOp ε δ γ K v),
        hFu, hFv] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have hL : 0 ≤ spdeDriftLipConst ε γ K := spdeDriftLipConst_nonneg ε γ K
    have hscale : (z : ℝ → ℝ) =ᵐ[μ]
        fun x ↦ spdeDriftLipConst ε γ K * (u x - v x) := by
      filter_upwards [Lp.coeFn_smul (spdeDriftLipConst ε γ K) (u - v),
        Lp.coeFn_sub u v] with x h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.sub_apply]
    have hw_sq : ‖w‖ ^ 2 = ∫ x, inner ℝ (w x) (w x) ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def w w]
    have hz_sq : ‖z‖ ^ 2 = ∫ x, inner ℝ (z x) (z x) ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def z z]
    have hsq_le : ‖w‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [hw_sq, hz_sq]
      refine integral_mono_ae (L2.integrable_inner w w) (L2.integrable_inner z z) ?_
      filter_upwards [hsub, hscale] with x hx1 hx2
      simp only [RCLike.inner_apply, conj_trivial]
      rw [hx1, hx2]
      have hbd := abs_spdeDriftFun_sub_le (γ := γ) h.1 h.2.1 h.2.2 K (u x) (v x)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hbd 2
      rw [sq_abs, mul_pow, sq_abs] at hsq
      nlinarith
    have hle_norm : ‖w‖ ≤ ‖z‖ := le_of_sq_le_sq hsq_le (norm_nonneg z)
    simpa only [w, z, norm_smul, Real.norm_of_nonneg hL] using hle_norm
  · simp only [spdeDriftOp, h, ↓reduceDIte, sub_self, norm_zero]
    exact mul_nonneg (spdeDriftLipConst_nonneg ε γ K) (norm_nonneg _)

/-- Continuity of `(t, u) ↦ spdeDriftOp ε δ γ K u` for `MildSemilinear`. -/
theorem continuous_spdeDriftOp (ε δ γ K : ℝ) :
    Continuous (Function.uncurry fun (_ : ℝ≥0) u ↦ spdeDriftOp ε δ γ K u) := by
  have hlip : LipschitzWith (spdeDriftLipConst ε γ K).toNNReal (spdeDriftOp ε δ γ K) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (spdeDriftLipConst_nonneg ε γ K)]
      exact norm_spdeDriftOp_sub_le ε δ γ K u v
  exact hlip.continuous.comp continuous_snd

/-- Dissipativity inner-product bound `⟪u - v, F u - F v⟫ ≤ (2K + 1 - γ - ε) * ‖u - v‖²`. -/
theorem inner_sub_spdeDriftOp_sub_le {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (γ K : ℝ) (u v : StateSpace) :
    ⟪u - v, spdeDriftOp ε δ γ K u - spdeDriftOp ε δ γ K v⟫_ℝ ≤
      (2 * K + 1 - γ - ε) * ‖u - v‖ ^ 2 := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  rw [L2.inner_def]
  have hsub_F : ⇑(spdeDriftOp ε δ γ K u - spdeDriftOp ε δ γ K v) =ᵐ[μ]
      fun x ↦ spdeDriftFun ε δ γ K (u x) - spdeDriftFun ε δ γ K (v x) := by
    filter_upwards [Lp.coeFn_sub (spdeDriftOp ε δ γ K u) (spdeDriftOp ε δ γ K v),
      spdeDriftOp_ae_eq hε hε1 hδ γ K u, spdeDriftOp_ae_eq hε hε1 hδ γ K v] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hsub_u : ⇑(u - v) =ᵐ[μ] fun x ↦ u x - v x := Lp.coeFn_sub u v
  have hint_lhs : Integrable (fun x ↦ inner ℝ ((u - v) x)
      ((spdeDriftOp ε δ γ K u - spdeDriftOp ε δ γ K v) x)) μ :=
    L2.integrable_inner _ _
  have hint_rhs : Integrable (fun x ↦ (2 * K + 1 - γ - ε) * ((u - v) x) ^ 2) μ := by
    simpa [pow_two, inner_self_eq_norm_sq_to_K] using
      ((L2.integrable_inner (𝕜 := ℝ) (u - v) (u - v)).const_mul (2 * K + 1 - γ - ε))
  have hmono : ∫ x, inner ℝ ((u - v) x)
        ((spdeDriftOp ε δ γ K u - spdeDriftOp ε δ γ K v) x) ∂μ ≤
      ∫ x, (2 * K + 1 - γ - ε) * ((u - v) x) ^ 2 ∂μ := by
    refine integral_mono_ae hint_lhs hint_rhs ?_
    filter_upwards [hsub_F, hsub_u] with x hxF hxu
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hxF, hxu, spdeDriftFun_apply, spdeDriftFun_apply]
    have hd := mul_drift_sub_le (γ := γ) hε hε1 hδ (u x) (v x)
    nlinarith [mul_self_nonneg (u x - v x)]
  refine hmono.trans_eq ?_
  rw [integral_const_mul]
  congr 1
  have hself : ⟪u - v, u - v⟫_ℝ = ∫ x, inner ℝ ((u - v) x) ((u - v) x) ∂μ :=
    L2.inner_def (u - v) (u - v)
  rw [real_inner_self_eq_norm_sq] at hself
  refine Eq.trans ?_ hself.symm
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [pow_two]

/-- One-sided inner-product bound `⟪u, F u⟫ ≤ (2K + 1 - γ - ε) * ‖u‖²`. -/
theorem inner_spdeDriftOp_self_le {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (γ K : ℝ) (u : StateSpace) :
    ⟪u, spdeDriftOp ε δ γ K u⟫_ℝ ≤ (2 * K + 1 - γ - ε) * ‖u‖ ^ 2 := by
  simpa only [sub_zero, spdeDriftOp_zero] using inner_sub_spdeDriftOp_sub_le hε hε1 hδ γ K u 0

/-- One-sided inner-product bound in terms of `c1Const`: `2 * ⟪u, F u⟫ ≤ c1Const ε γ K * ‖u‖²`. -/
theorem two_mul_inner_spdeDriftOp_self_le_c1 {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (γ K : ℝ) (u : StateSpace) :
    2 * ⟪u, spdeDriftOp ε δ γ K u⟫_ℝ ≤ c1Const ε γ K * ‖u‖ ^ 2 := by
  have h1 := inner_spdeDriftOp_self_le hε hε1 hδ γ K u
  have hinv : 0 ≤ ε⁻¹ + ε := by positivity
  rw [c1Const_def]; nlinarith [sq_nonneg ‖u‖]

/-- At `ε = 1`, `uPotential 1 δ x = -x` (`\label{sec:4}`, linear Gaussian OU case). -/
@[simp] theorem uPotential_one (δ : ℝ) (hδ : 0 < δ) (x : ℝ) : uPotential 1 δ x = -x := by
  have hc := hasDerivAt_uPotential (ε := 1) (δ := δ) one_ne_zero hδ
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ uPotential 1 δ s + s) 0 t := fun t ↦ by
    have ht := hc t; simp only [inv_one, sub_self, zero_mul, add_zero] at ht
    exact (ht.add (hasDerivAt_id t)).congr_deriv (by ring)
  have hx := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) x 0
  rw [uPotential_zero 1 δ, add_zero] at hx; linarith

/-- At `ε = 1`, `drift 1 δ γ x = -γ * x`. -/
@[simp] theorem drift_one (δ γ : ℝ) (hδ : 0 < δ) (x : ℝ) : drift 1 δ γ x = -γ * x := by
  rw [drift_apply, uPotential_one δ hδ x]; ring

/-- At `ε = 1`, `spdeDriftOp 1 δ γ K u = (2 * K - γ) • u` (exact linear Ornstein–Uhlenbeck). -/
theorem spdeDriftOp_one (δ γ K : ℝ) (hδ : 0 < δ) (u : StateSpace) :
    spdeDriftOp 1 δ γ K u = (2 * K - γ) • u := by
  apply Lp.ext
  filter_upwards [spdeDriftOp_ae_eq zero_lt_one le_rfl hδ γ K u,
    Lp.coeFn_smul (2 * K - γ) u] with x hx1 hx2
  rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, spdeDriftFun_apply, drift_one δ γ hδ (u x)]; ring

/-- On the flat-slope core `|x| ≤ 1 - δ` (`0 < δ ≤ 1`), `U_{ε,δ}(x) = -ε * x` exact. -/
theorem uPotential_eq_neg_mul_of_abs_le {ε δ x : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hx : |x| ≤ 1 - δ) :
    uPotential ε δ x = -ε * x := by
  rcases eq_or_lt_of_le (abs_nonneg x) with h0 | hx_pos
  · have hx0 : x = 0 := abs_eq_zero.mp h0.symm
    subst hx0; simp
  · wlog hpos : 0 < x with H
    · have hneg : x < 0 := lt_of_le_of_ne (le_of_not_gt hpos) (abs_pos.mp hx_pos)
      have habs : |-x| ≤ 1 - δ := by rwa [abs_neg]
      have h := H hε hδ hδ1 habs (by rwa [abs_neg]) (by linarith)
      rw [uPotential_neg] at h
      linarith
    have hcont : ContinuousOn (uPotential ε δ) (Icc 0 x) :=
      (contDiff_uPotential (n := 1) hε.ne' hδ).continuous.continuousOn
    have hder : ∀ t ∈ Ioo 0 x, HasDerivAt (uPotential ε δ) (deriv (uPotential ε δ) t) t :=
      fun t _ ↦ (hasDerivAt_uPotential hε.ne' hδ t).congr_deriv
        (deriv_uPotential_eq hε.ne' hδ t).symm
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (uPotential ε δ)
      (deriv (uPotential ε δ)) hpos hcont hder
    have hc_le : c ≤ 1 - δ := by
      have hx_le : x ≤ 1 - δ := (le_abs_self x).trans hx
      exact hc_mem.2.le.trans hx_le
    have hc_ge : -1 + δ ≤ c := by linarith [hc_mem.1]
    have hpw := deriv_uPotential_piecewise_of_delta_le_one hε hδ hδ1 c
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (by linarith)),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hc_le),
      ite_eq_left_iff.mpr fun h ↦ absurd hc_ge h] at hpw
    rw [uPotential_zero, sub_zero, sub_zero] at hc_eq
    have hdiv : uPotential ε δ x / x = -ε := hc_eq.symm.trans hpw
    exact (div_eq_iff hpos.ne').mp hdiv

/-- On `|x| ≤ 1 - δ` (`0 < δ ≤ 1`), `spdeDriftFun ε δ γ K x = (2 * K + 1 - γ - ε) * x`. -/
theorem spdeDriftFun_eq_linear_of_abs_le {ε δ γ K x : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hx : |x| ≤ 1 - δ) :
    spdeDriftFun ε δ γ K x = (2 * K + 1 - γ - ε) * x := by
  rw [spdeDriftFun_apply, drift_apply, uPotential_eq_neg_mul_of_abs_le hε hδ hδ1 hx]
  ring

/-- Global difference bound between `spdeDriftFun ε δ γ K` and its linear core
`(2 * K + 1 - γ - ε) * x` for `0 < ε ≤ 1, 0 < δ`: bounded by `2 * ε⁻¹ * |x|`, and `0` on
`|x| ≤ 1 - δ` when `δ ≤ 1`. -/
theorem abs_spdeDriftFun_sub_linear_le {ε δ γ K x : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) :
    |spdeDriftFun ε δ γ K x - (2 * K + 1 - γ - ε) * x| ≤ 2 * ε⁻¹ * |x| := by
  have heq : spdeDriftFun ε δ γ K x - (2 * K + 1 - γ - ε) * x =
      uPotential ε δ x + ε * x := by
    rw [spdeDriftFun_apply, drift_apply]; ring
  rw [heq]
  have hu := abs_uPotential_sub_le hε hε1 hδ x 0
  rw [uPotential_zero, sub_zero, sub_zero] at hu
  have hε_le_inv : ε ≤ ε⁻¹ := hε1.trans ((one_le_inv₀ hε).mpr hε1)
  calc |uPotential ε δ x + ε * x|
      ≤ |uPotential ε δ x| + |ε * x| := abs_add_le _ _
    _ = |uPotential ε δ x| + ε * |x| := by rw [abs_mul, abs_of_pos hε]
    _ ≤ ε⁻¹ * |x| + ε⁻¹ * |x| := add_le_add hu (mul_le_mul_of_nonneg_right hε_le_inv (abs_nonneg x))
    _ = 2 * ε⁻¹ * |x| := by ring

/-! ### 3. Pathwise good Brownian event, colored Wiener process, and mild SPDE `(2.4)` -/

/-- Running supremum `sup_{t ≤ N} |B_k(t, ω) - B_k(0, ω)|` on `[0, N]`. -/
noncomputable def brownianSupNorm {Ω : Type*} (B : ℕ → ℝ≥0 → Ω → ℝ) (N k : ℕ) (ω : Ω) : ℝ :=
  sSup ((fun t : ℝ≥0 ↦ |B k t ω - B k 0 ω|) '' Iic (N : ℝ≥0))

/-- Nonnegativity of `brownianSupNorm`. -/
theorem brownianSupNorm_nonneg {Ω : Type*} (B : ℕ → ℝ≥0 → Ω → ℝ) (N k : ℕ) (ω : Ω) :
    0 ≤ brownianSupNorm B N k ω := by
  unfold brownianSupNorm
  by_cases hbdd : BddAbove ((fun t : ℝ≥0 ↦ |B k t ω - B k 0 ω|) '' Iic (N : ℝ≥0))
  · exact le_trans (by simp) (le_csSup hbdd ⟨(0 : ℝ≥0), by simp, rfl⟩)
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Bound `|B_k(t, ω) - B_k(0, ω)| ≤ brownianSupNorm B N k ω` when `t ≤ N` and `B_k(·, ω)` is
continuous. -/
theorem abs_sub_le_brownianSupNorm {Ω : Type*} {B : ℕ → ℝ≥0 → Ω → ℝ} {N k : ℕ} {ω : Ω}
    (hc : Continuous fun s : ℝ≥0 ↦ B k s ω) {t : ℝ≥0} (ht : t ≤ (N : ℝ≥0)) :
    |B k t ω - B k 0 ω| ≤ brownianSupNorm B N k ω := by
  have hcomp : IsCompact (Iic (N : ℝ≥0)) := by rw [← Icc_bot]; exact isCompact_Icc
  have hcont : ContinuousOn (fun s : ℝ≥0 ↦ |B k s ω - B k 0 ω|) (Iic (N : ℝ≥0)) :=
    (hc.sub continuous_const).abs.continuousOn
  exact le_csSup (hcomp.image_of_continuousOn hcont).bddAbove ⟨t, ht, rfl⟩

/-- Canonical pathwise full-measure event on which all coordinate Brownian paths are continuous
and grow at most quadratically in mode index `k` on every compact horizon `[0, N]`. -/
def goodBrownianEvent {Ω : Type*} (B : ℕ → ℝ≥0 → Ω → ℝ) : Set Ω :=
  {ω | (∀ k : ℕ, Continuous fun t : ℝ≥0 ↦ B k t ω) ∧
    ∀ N : ℕ, Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-4 : ℝ) * (brownianSupNorm B N k ω) ^ 2}

/-- Explicit polynomial growth constant on `goodBrownianEvent B`. -/
noncomputable def goodBrownianConst {Ω : Type*} (B : ℕ → ℝ≥0 → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt (∑' k : ℕ, ((k : ℝ) + 1) ^ (-4 : ℝ) * (brownianSupNorm B N k ω) ^ 2)

/-- On `goodBrownianEvent B`, `|B_k(t, ω) - B_k(0, ω)| ≤ goodBrownianConst B N ω * (k + 1)²`
for all `t ≤ N` and `k : ℕ`. -/
theorem abs_sub_le_goodBrownianConst {Ω : Type*} {B : ℕ → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hω : ω ∈ goodBrownianEvent B) {N : ℕ} {t : ℝ≥0} (ht : t ≤ (N : ℝ≥0)) (k : ℕ) :
    |B k t ω - B k 0 ω| ≤ goodBrownianConst B N ω * ((k : ℝ) + 1) ^ 2 := by
  have hle1 := abs_sub_le_brownianSupNorm (hω.1 k) ht
  have hs := hω.2 N
  have hterm : ((k : ℝ) + 1) ^ (-4 : ℝ) * (brownianSupNorm B N k ω) ^ 2 ≤
      ∑' j : ℕ, ((j : ℝ) + 1) ^ (-4 : ℝ) * (brownianSupNorm B N j ω) ^ 2 :=
    hs.le_tsum k fun j _ ↦ by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hterm (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1) ^ (4 : ℝ))
  have hcancel : ((k : ℝ) + 1) ^ (4 : ℝ) * (((k : ℝ) + 1) ^ (-4 : ℝ) *
      (brownianSupNorm B N k ω) ^ 2) = (brownianSupNorm B N k ω) ^ 2 := by
    rw [← mul_assoc, ← Real.rpow_add hk_pos, add_neg_cancel, Real.rpow_zero, one_mul]
  rw [hcancel] at hmul
  have hsq_rhs : ((k : ℝ) + 1) ^ (4 : ℝ) *
      (∑' j : ℕ, ((j : ℝ) + 1) ^ (-4 : ℝ) * (brownianSupNorm B N j ω) ^ 2) =
      (goodBrownianConst B N ω * ((k : ℝ) + 1) ^ 2) ^ 2 := by
    have hnn : 0 ≤ ∑' j : ℕ, ((j : ℝ) + 1) ^ (-4 : ℝ) * (brownianSupNorm B N j ω) ^ 2 :=
      tsum_nonneg fun _ ↦ by positivity
    have hk4 : ((k : ℝ) + 1) ^ (4 : ℝ) = (((k : ℝ) + 1) ^ 2) ^ 2 := by
      rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; ring
    rw [goodBrownianConst, mul_pow, Real.sq_sqrt hnn, hk4, mul_comm]
  rw [hsq_rhs] at hmul
  have hsup_le : brownianSupNorm B N k ω ≤ goodBrownianConst B N ω * ((k : ℝ) + 1) ^ 2 := by
    have h1 := Real.sqrt_le_sqrt hmul
    rwa [Real.sqrt_sq (brownianSupNorm_nonneg B N k ω),
      Real.sqrt_sq (by unfold goodBrownianConst; positivity)] at h1
  exact hle1.trans hsup_le

/-- Doob `L²` maximal bound `E[brownianSupNorm B N k ^ 2] ≤ 4 * N` under
`IsNormalCylindricalBrownian ℱ B P`. -/
theorem memLp_and_integral_brownianSupNorm_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsNormalCylindricalBrownian ℱ B P) (N k : ℕ) :
    MemLp (brownianSupNorm B N k) 2 P ∧
      ∫ ω, (brownianSupNorm B N k ω) ^ 2 ∂P ≤ 4 * (N : ℝ) := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hfilt := hB.isCylindricalPreBrownian.isFilteredPreBrownianReal k
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ B k t ω - B k 0 ω
  have hM_mart : Martingale M ℱ P := by
    refine ⟨fun t ↦ (hfilt.adapted.stronglyAdapted t).sub
      ((hfilt.adapted.stronglyAdapted 0).mono (ℱ.mono zero_le)), fun s t hst ↦ ?_⟩
    have h1 := hfilt.martingale.2 s t hst
    have h0_sm : StronglyMeasurable[ℱ s] (B k 0) :=
      (hfilt.adapted.stronglyAdapted 0).mono (ℱ.mono zero_le)
    have h0_int : Integrable (B k 0) P := hfilt.integrable_eval 0
    have hlin := MeasureTheory.condExp_sub (m := ℱ s) (hfilt.integrable_eval t) h0_int
    have h0_ce : P[B k 0 | ℱ s] = B k 0 :=
      condExp_of_stronglyMeasurable (ℱ.le s) h0_sm h0_int
    filter_upwards [h1, hlin] with ω hω1 hω2
    change (P[B k t - B k 0 | ℱ s]) ω = B k s ω - B k 0 ω
    rw [hω2, Pi.sub_apply, hω1, h0_ce]
  have hcont : ∀ ω, ContinuousOn (fun t ↦ M t ω) (Iic (N : ℝ≥0)) := fun ω ↦
    ((hB.continuous_path k ω).sub continuous_const).continuousOn
  have hMN : MemLp (M (N : ℝ≥0)) 2 P :=
    (hfilt.memLp_eval (N : ℝ≥0) (by simp)).sub (hfilt.memLp_eval 0 (by simp))
  have hdoob := memLp_and_integral_sq_sSup_norm_Iic_le_of_martingale (N : ℝ≥0) hM_mart hcont hMN
  have heq : (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖M t ω‖) '' Iic (N : ℝ≥0))) =
      brownianSupNorm B N k := by
    ext ω; simp [brownianSupNorm, M, Real.norm_eq_abs]
  rw [heq] at hdoob
  have hint_N : ∫ ω, ‖M (N : ℝ≥0) ω‖ ^ 2 ∂P = (N : ℝ) := by
    have hlaw := hfilt.hasLaw_sub_of_le (zero_le : (0 : ℝ≥0) ≤ (N : ℝ≥0))
    have hcomp := hlaw.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    have hg_sq : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (N : ℝ≥0) = (N : ℝ) := by
      have hv := variance_eq_sub (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (N : ℝ≥0)) 2)
      simp only [variance_id_gaussianReal, NNReal.coe_natCast, id_eq, integral_id_gaussianReal,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Pi.pow_apply] at hv
      exact hv.symm
    simp only [Function.comp_apply, Pi.sub_apply, tsub_zero, hg_sq] at hcomp
    simpa only [M, Real.norm_eq_abs, sq_abs] using hcomp
  rw [hint_N] at hdoob
  exact hdoob

/-- Almost-sure membership `∀ᵐ ω ∂P, ω ∈ goodBrownianEvent B` under
`IsNormalCylindricalBrownian ℱ B P`. -/
theorem ae_mem_goodBrownianEvent {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsNormalCylindricalBrownian ℱ B P) :
    ∀ᵐ ω ∂P, ω ∈ goodBrownianEvent B := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hN : ∀ N : ℕ, ∀ᵐ ω ∂P,
      Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-4 : ℝ) * (brownianSupNorm B N k ω) ^ 2 := by
    intro N
    let g : ℕ → Ω → ℝ≥0∞ := fun k ω ↦
      ENNReal.ofReal (((k : ℝ) + 1) ^ (-4 : ℝ) * (brownianSupNorm B N k ω) ^ 2)
    have hg_meas : ∀ k : ℕ, AEMeasurable (g k) P := fun k ↦ by
      have hm :=
        (memLp_and_integral_brownianSupNorm_sq_le hB N k).1.aestronglyMeasurable.aemeasurable
      exact ((hm.pow_const 2).const_mul _).ennreal_ofReal
    have hlint_lt : (∫⁻ ω, ∑' k : ℕ, g k ω ∂P) < ⊤ := by
      rw [lintegral_tsum hg_meas]
      have hs_inv : Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-4 : ℝ) * (4 * (N : ℝ)) := by
        have h := (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 4)).comp_injective
          Nat.succ_injective
        refine (h.congr fun k ↦ ?_).mul_right _
        rw [Function.comp_apply, Real.rpow_neg (by positivity)]; push_cast; rfl
      let uNN : ℕ → ℝ≥0 := fun k ↦ ⟨((k : ℝ) + 1) ^ (-4 : ℝ) * (4 * (N : ℝ)), by positivity⟩
      have hle : ∑' k : ℕ, ∫⁻ ω, g k ω ∂P ≤ ∑' k : ℕ, (uNN k : ℝ≥0∞) := by
        refine tsum_le_tsum fun k ↦ ?_
        obtain ⟨hmem, hbd⟩ := memLp_and_integral_brownianSupNorm_sq_le hB N k
        have hint : Integrable (fun ω ↦
            ((k : ℝ) + 1) ^ (-4 : ℝ) * (brownianSupNorm B N k ω) ^ 2) P :=
          hmem.integrable_sq.const_mul _
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun ω ↦ by positivity), integral_const_mul]
        have hmul := mul_le_mul_of_nonneg_left hbd
          (by positivity : 0 ≤ ((k : ℝ) + 1) ^ (-4 : ℝ))
        exact (ENNReal.ofReal_le_ofReal hmul).trans_eq (ENNReal.ofReal_eq_coe_nnreal (uNN k).2)
      refine lt_of_le_of_lt hle ?_
      rw [lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable]
      exact NNReal.summable_coe.mp hs_inv
    have hae_fin : ∀ᵐ ω ∂P, (∑' k : ℕ, g k ω) < ⊤ := ae_lt_top' (AEMeasurable.tsum hg_meas)
      hlint_lt.ne
    filter_upwards [hae_fin] with ω hω
    let fNN : ℕ → ℝ≥0 := fun k ↦
      ⟨((k : ℝ) + 1) ^ (-4 : ℝ) * (brownianSupNorm B N k ω) ^ 2,
        mul_nonneg (by positivity) (sq_nonneg _)⟩
    have heq_g : ∀ k, g k ω = (fNN k : ℝ≥0∞) := fun k ↦
      ENNReal.ofReal_eq_coe_nnreal (fNN k).2
    simp_rw [heq_g] at hω
    have hs_nn : Summable fNN := ENNReal.tsum_coe_ne_top_iff_summable.mp hω.ne
    exact NNReal.summable_coe.mpr hs_nn
  filter_upwards [ae_all_iff.mpr hN] with ω hω
  exact ⟨fun k ↦ hB.continuous_path k ω, hω⟩

/-- The full-measure set `goodBrownianEvent B` belongs to `ℱ 0` (by `P`-null completeness of
`IsNormalCylindricalBrownian`). -/
theorem measurableSet_goodBrownianEvent_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsNormalCylindricalBrownian ℱ B P) :
    MeasurableSet[ℱ 0] (goodBrownianEvent B) := by
  have hcompl_null : P (goodBrownianEvent B)ᶜ = 0 :=
    ae_iff.mp (ae_mem_goodBrownianEvent hB)
  have hmeas_sup : ∀ N k : ℕ, Measurable (brownianSupNorm B N k) := fun N k ↦ by
    have hm := measurable_sSup_norm_image_Iic (T := (N : ℝ≥0))
      (X := fun t ω ↦ B k t ω - B k 0 ω)
      (fun t _ ↦ ((hB.isCylindricalPreBrownian.stronglyAdapted k t).mono (ℱ.le t)).sub
        ((hB.isCylindricalPreBrownian.stronglyAdapted k 0).mono (ℱ.le 0)))
      (fun ω ↦ ((hB.continuous_path k ω).sub continuous_const).continuousOn)
    unfold brownianSupNorm
    simpa only [Real.norm_eq_abs] using hm
  have hmeas_good : MeasurableSet (goodBrownianEvent B) := by
    have heq : goodBrownianEvent B =
        ⋂ N : ℕ, {ω | (∑' k : ℕ, ENNReal.ofReal
          (((k : ℝ) + 1) ^ (-4 : ℝ) * (brownianSupNorm B N k ω) ^ 2)) < ⊤} := by
      ext ω
      simp only [goodBrownianEvent, mem_iInter]
      constructor
      · rintro ⟨_, h2⟩ N
        let fNN : ℕ → ℝ≥0 := fun k ↦
          ⟨((k : ℝ) + 1) ^ (-4 : ℝ) * (brownianSupNorm B N k ω) ^ 2,
            mul_nonneg (by positivity) (sq_nonneg _)⟩
        have hg : (fun k : ℕ ↦ ENNReal.ofReal
            (((k : ℝ) + 1) ^ (-4 : ℝ) * (brownianSupNorm B N k ω) ^ 2)) =
            fun k : ℕ ↦ (fNN k : ℝ≥0∞) :=
          funext fun k ↦ ENNReal.ofReal_eq_coe_nnreal (fNN k).2
        change (∑' k : ℕ, ENNReal.ofReal _) < ⊤
        rw [hg, lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable]
        exact NNReal.summable_coe.mp (h2 N)
      · intro h
        refine ⟨fun k ↦ hB.continuous_path k ω, fun N ↦ ?_⟩
        let fNN : ℕ → ℝ≥0 := fun k ↦
          ⟨((k : ℝ) + 1) ^ (-4 : ℝ) * (brownianSupNorm B N k ω) ^ 2,
            mul_nonneg (by positivity) (sq_nonneg _)⟩
        have hN : (∑' k : ℕ, ENNReal.ofReal
            (((k : ℝ) + 1) ^ (-4 : ℝ) * (brownianSupNorm B N k ω) ^ 2)) < ⊤ := h N
        have hg : (fun k : ℕ ↦ ENNReal.ofReal
            (((k : ℝ) + 1) ^ (-4 : ℝ) * (brownianSupNorm B N k ω) ^ 2)) =
            fun k : ℕ ↦ (fNN k : ℝ≥0∞) :=
          funext fun k ↦ ENNReal.ofReal_eq_coe_nnreal (fNN k).2
        rw [hg, lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable] at hN
        exact NNReal.summable_coe.mpr hN
    rw [heq]
    refine MeasurableSet.iInter fun N ↦ ?_
    have hm_tsum : Measurable fun ω ↦ ∑' k : ℕ, ENNReal.ofReal
        (((k : ℝ) + 1) ^ (-4 : ℝ) * (brownianSupNorm B N k ω) ^ 2) :=
      Measurable.tsum fun k ↦
        (((hmeas_sup N k).pow_const 2).const_mul _).ennreal_ofReal
    exact measurableSet_lt hm_tsum measurable_const
  have hc0 : MeasurableSet[ℱ 0] (goodBrownianEvent B)ᶜ :=
    hB.measurableSet_zero_of_null hmeas_good.compl hcompl_null
  simpa using hc0.compl

private lemma summable_poly_mul_exp_neg_dirichletEig (m : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ m * Real.exp (-dirichletEig k * ρ) := by
  let c : ℝ := π ^ 2 * ρ
  have hc : 0 < c := mul_pos (sq_pos_of_pos pi_pos) hρ
  have hexp_dom : ∀ k : ℕ,
      ((k : ℝ) + 1) ^ m * Real.exp (-dirichletEig k * ρ) ≤
        ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp (-((k : ℝ) + 1) * (c / 2)) := by
    intro k
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    let u : ℝ := (c / 2) * ((k : ℝ) + 1) ^ 2
    have hu_nn : 0 ≤ u := by positivity
    have hterm : u ^ m / (m.factorial : ℝ) ≤ Real.exp u := by
      have hsum := Real.sum_le_exp_of_nonneg hu_nn (m + 1)
      have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
      exact (Finset.single_le_sum (fun j _ ↦ by positivity) hmem).trans hsum
    have hpow_le : ((k : ℝ) + 1) ^ m ≤ ((k : ℝ) + 1) ^ (2 * m) :=
      pow_le_pow_right₀ hk1 (by omega)
    have hu_pow : (c / 2) ^ m * ((k : ℝ) + 1) ^ m ≤ (m.factorial : ℝ) * Real.exp u := by
      have h1 : (c / 2) ^ m * ((k : ℝ) + 1) ^ m ≤ u ^ m := by
        dsimp [u]; rw [mul_pow, ← pow_mul]; gcongr
      have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
      linarith [(div_le_iff₀ hfac_pos).mp hterm]
    have hdiv : ((k : ℝ) + 1) ^ m ≤ ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp u := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    calc ((k : ℝ) + 1) ^ m * Real.exp (-dirichletEig k * ρ)
        ≤ (((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp u) *
            Real.exp (-dirichletEig k * ρ) :=
          mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le
      _ = ((m.factorial : ℝ) / (c / 2) ^ m) *
            Real.exp (u - dirichletEig k * ρ) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp (-((k : ℝ) + 1) * (c / 2)) := by
          gcongr
          dsimp [u, c]; rw [dirichletEig_apply]
          have hsq : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
          nlinarith
  have hgeo : Summable fun k : ℕ ↦
      ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp (-((k : ℝ) + 1) * (c / 2)) := by
    have hr : Real.exp (-(c / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hg := ((summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left
      (Real.exp (-(c / 2)))).mul_left ((m.factorial : ℝ) / (c / 2) ^ m)
    refine hg.congr fun k ↦ ?_
    congr 1
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  exact Summable.of_nonneg_of_le (fun k ↦ by positivity) hexp_dom hgeo

/-- Modal coordinate of `W^ρ(t, ω)` (`\label{eq:1.5}`, L443), gated by `goodBrownianEvent B` and
`0 < ρ`. -/
noncomputable def wRhoMode {Ω : Type*} (B : ℕ → ℝ≥0 → Ω → ℝ) (ρ : ℝ) (k : ℕ) (t : ℝ≥0)
    (ω : Ω) : ℝ :=
  if 0 < ρ then
    (goodBrownianEvent B).indicator
      (fun ω' ↦ Real.exp (-dirichletEig k * ρ) * (B k t ω' - B k 0 ω')) ω
  else 0

/-- Square-summability of `wRhoMode B ρ · t ω` in `ℓ²(ℕ)`. -/
theorem memℓp_wRhoMode {Ω : Type*} (B : ℕ → ℝ≥0 → Ω → ℝ) (ρ : ℝ) (t : ℝ≥0) (ω : Ω) :
    Memℓp (fun k : ℕ ↦ wRhoMode B ρ k t ω) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  by_cases h : 0 < ρ ∧ ω ∈ goodBrownianEvent B
  · let N : ℕ := Nat.ceil (t : ℝ)
    have htN : t ≤ (N : ℝ≥0) := by exact_mod_cast Nat.le_ceil (t : ℝ)
    have hs := (summable_poly_mul_exp_neg_dirichletEig 4 (mul_pos two_pos h.1)).mul_left
      ((goodBrownianConst B N ω) ^ 2)
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hs
    simp only [wRhoMode, h.1, ↓reduceIte, Set.indicator_of_mem h.2]
    have hbd := abs_sub_le_goodBrownianConst h.2 htN k
    have hsq : (B k t ω - B k 0 ω) ^ 2 ≤ (goodBrownianConst B N ω * ((k : ℝ) + 1) ^ 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
    calc (Real.exp (-dirichletEig k * ρ) * (B k t ω - B k 0 ω)) ^ 2
        = Real.exp (-dirichletEig k * (2 * ρ)) * (B k t ω - B k 0 ω) ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      _ ≤ Real.exp (-dirichletEig k * (2 * ρ)) *
            (goodBrownianConst B N ω * ((k : ℝ) + 1) ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
      _ = (goodBrownianConst B N ω) ^ 2 *
            (((k : ℝ) + 1) ^ 4 * Real.exp (-dirichletEig k * (2 * ρ))) := by ring
  · refine summable_zero.congr fun k ↦ ?_
    by_cases hρ : 0 < ρ
    · have hω : ω ∉ goodBrownianEvent B := fun hm ↦ h ⟨hρ, hm⟩
      simp [wRhoMode, hρ, Set.indicator_of_notMem hω]
    · simp [wRhoMode, hρ]

/-- Colored `StateSpace`-valued Wiener process `W^ρ(t, ω) = ∑_{k≥0} e^{-λ_k ρ} B_k(t) e_k`
(`\label{eq:1.5}`, L443). -/
noncomputable def wRho {Ω : Type*} (B : ℕ → ℝ≥0 → Ω → ℝ) (ρ : ℝ) (t : ℝ≥0) (ω : Ω) :
    StateSpace :=
  sineBasis.repr.symm ⟨fun k ↦ wRhoMode B ρ k t ω, memℓp_wRhoMode B ρ t ω⟩

/-- Basis coordinate identity `sineBasis.repr (wRho B ρ t ω) k = wRhoMode B ρ k t ω`. -/
@[simp] theorem repr_wRho {Ω : Type*} (B : ℕ → ℝ≥0 → Ω → ℝ) (ρ : ℝ) (t : ℝ≥0) (ω : Ω) (k : ℕ) :
    sineBasis.repr (wRho B ρ t ω) k = wRhoMode B ρ k t ω := by simp [wRho]

/-- Modal coordinate of the stochastic convolution `W_L^ρ(t, ω)` (`L597`), defined pathwise via
Doob's Ornstein–Uhlenbeck formula on `goodBrownianEvent B`. -/
noncomputable def stocConvMode {Ω : Type*} (K M ρ : ℝ) (B : ℕ → ℝ≥0 → Ω → ℝ) (k : ℕ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  if 0 ≤ K ∧ 0 < ρ then
    (goodBrownianEvent B).indicator
      (fun ω' ↦ ornsteinUhlenbeckPathwise (spdeEigenvalue K M k) 0
        (Real.exp (-dirichletEig k * ρ)) 0 (B k) t ω') ω
  else 0

/-- Bound `|stocConvMode K M ρ B k t ω| ≤ 2 * exp(-dirichletEig k * ρ) * C * (k + 1)²` on
`[0, N]` for `ω ∈ goodBrownianEvent B`. -/
theorem abs_stocConvMode_le {Ω : Type*} {K M ρ : ℝ} {B : ℕ → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hK : 0 ≤ K) (hρ : 0 < ρ) (hω : ω ∈ goodBrownianEvent B) {N : ℕ} {t : ℝ≥0}
    (ht : t ≤ (N : ℝ≥0)) (k : ℕ) :
    |stocConvMode K M ρ B k t ω| ≤
      2 * goodBrownianConst B N ω * (((k : ℝ) + 1) ^ 2 * Real.exp (-dirichletEig k * ρ)) := by
  simp only [stocConvMode, hK, hρ, and_self, ↓reduceIte, Set.indicator_of_mem hω,
    ornsteinUhlenbeckPathwise_apply, sub_zero, mul_zero, add_zero, zero_add]
  let α : ℝ := spdeEigenvalue K M k
  let σ : ℝ := Real.exp (-dirichletEig k * ρ)
  let Msup : ℝ := goodBrownianConst B N ω * ((k : ℝ) + 1) ^ 2
  have hα_nn : 0 ≤ α := spdeEigenvalue_nonneg hK M k
  have hσ_nn : 0 ≤ σ := (Real.exp_pos _).le
  have hM_nn : 0 ≤ Msup := by dsimp [Msup, goodBrownianConst]; positivity
  have ht_bd : |B k t ω - B k 0 ω| ≤ Msup := abs_sub_le_goodBrownianConst hω ht k
  have hint_bd : |α * σ * ∫ s in (0 : ℝ)..(t : ℝ),
      Real.exp (-α * ((t : ℝ) - s)) * (B k s.toNNReal ω - B k 0 ω)| ≤ σ * Msup := by
    rcases eq_or_lt_of_le hα_nn with hα0 | hα_pos
    · rw [← hα0]; simp [mul_nonneg hσ_nn hM_nn]
    · rw [abs_mul, abs_mul, abs_of_pos hα_pos, abs_of_nonneg hσ_nn,
        intervalIntegral.integral_of_le t.coe_nonneg]
      have hint_abs : |∫ s in Ioc (0 : ℝ) (t : ℝ),
          Real.exp (-α * ((t : ℝ) - s)) * (B k s.toNNReal ω - B k 0 ω)| ≤
          ∫ s in Ioc (0 : ℝ) (t : ℝ), Msup * Real.exp (-α * ((t : ℝ) - s)) := by
        refine abs_integral_le_integral_abs.trans ?_
        refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun s hs ↦ ?_
        · exact ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-α * ((t : ℝ) - s))).mul
            (((hω.1 k).comp continuous_real_toNNReal).sub continuous_const)).abs.integrableOn_Ioc
        · exact ((by fun_prop : Continuous fun s : ℝ ↦
            Msup * Real.exp (-α * ((t : ℝ) - s)))).integrableOn_Ioc
        · rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
          have hsN : s.toNNReal ≤ (N : ℝ≥0) :=
            (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht
          exact mul_le_mul_of_nonneg_right (abs_sub_le_goodBrownianConst hω hsN k)
            (Real.exp_pos _).le
      have hexp_int : ∫ s in Ioc (0 : ℝ) (t : ℝ), Real.exp (-α * ((t : ℝ) - s)) ≤ α⁻¹ := by
        rw [← intervalIntegral.integral_of_le t.coe_nonneg]
        let G : ℝ → ℝ := fun s ↦ α⁻¹ * Real.exp (-α * ((t : ℝ) - s))
        have hGd : ∀ s ∈ uIcc (0 : ℝ) (t : ℝ),
            HasDerivAt G (Real.exp (-α * ((t : ℝ) - s))) s := fun s _ ↦ by
          have hd := ((((hasDerivAt_id s).const_sub (t : ℝ)).const_mul (-α)).exp).const_mul α⁻¹
          dsimp only [id] at hd
          refine hd.congr_deriv ?_
          field_simp [hα_pos.ne']
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGd
          ((by fun_prop : Continuous fun s : ℝ ↦
            Real.exp (-α * ((t : ℝ) - s))).intervalIntegrable 0 (t : ℝ))]
        dsimp [G]
        rw [sub_self, mul_zero, Real.exp_zero, mul_one]
        linarith [mul_nonneg (inv_nonneg.mpr hα_pos.le) (Real.exp_pos (-α * ((t : ℝ) - 0))).le]
      calc α * σ * |∫ s in Ioc (0 : ℝ) (t : ℝ),
            Real.exp (-α * ((t : ℝ) - s)) * (B k s.toNNReal ω - B k 0 ω)|
          ≤ α * σ * ∫ s in Ioc (0 : ℝ) (t : ℝ), Msup * Real.exp (-α * ((t : ℝ) - s)) :=
            mul_le_mul_of_nonneg_left hint_abs (mul_nonneg hα_pos.le hσ_nn)
        _ = α * σ * (Msup * ∫ s in Ioc (0 : ℝ) (t : ℝ), Real.exp (-α * ((t : ℝ) - s))) := by
            rw [integral_const_mul]
        _ ≤ α * σ * (Msup * α⁻¹) := by gcongr
        _ = σ * Msup := by field_simp [hα_pos.ne']
  have h1 : |σ * (B k t ω - B k 0 ω)| ≤ σ * Msup := by
    rw [abs_mul, abs_of_nonneg hσ_nn]
    exact mul_le_mul_of_nonneg_left ht_bd hσ_nn
  have htri : |σ * (B k t ω - B k 0 ω) -
      α * σ * ∫ s in (0 : ℝ)..(t : ℝ),
        Real.exp (-α * ((t : ℝ) - s)) * (B k s.toNNReal ω - B k 0 ω)| ≤
      2 * (σ * Msup) := by
    calc |σ * (B k t ω - B k 0 ω) -
          α * σ * ∫ s in (0 : ℝ)..(t : ℝ),
            Real.exp (-α * ((t : ℝ) - s)) * (B k s.toNNReal ω - B k 0 ω)|
        ≤ |σ * (B k t ω - B k 0 ω)| +
            |α * σ * ∫ s in (0 : ℝ)..(t : ℝ),
              Real.exp (-α * ((t : ℝ) - s)) * (B k s.toNNReal ω - B k 0 ω)| := abs_sub _ _
      _ ≤ σ * Msup + σ * Msup := add_le_add h1 hint_bd
      _ = 2 * (σ * Msup) := by ring
  refine htri.trans_eq ?_
  dsimp [σ, Msup]; ring

/-- Square-summability of `stocConvMode K M ρ B · t ω` in `ℓ²(ℕ)`. -/
theorem memℓp_stocConvMode {Ω : Type*} (K M ρ : ℝ) (B : ℕ → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    Memℓp (fun k : ℕ ↦ stocConvMode K M ρ B k t ω) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  by_cases h : 0 ≤ K ∧ 0 < ρ ∧ ω ∈ goodBrownianEvent B
  · let N : ℕ := Nat.ceil (t : ℝ)
    have htN : t ≤ (N : ℝ≥0) := by exact_mod_cast Nat.le_ceil (t : ℝ)
    have hs := (summable_poly_mul_exp_neg_dirichletEig 4
      (mul_pos two_pos h.2.1)).mul_left ((2 * goodBrownianConst B N ω) ^ 2)
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hs
    have hbd := abs_stocConvMode_le (M := M) h.1 h.2.1 h.2.2 htN k
    calc (stocConvMode K M ρ B k t ω) ^ 2 = |stocConvMode K M ρ B k t ω| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * goodBrownianConst B N ω *
            (((k : ℝ) + 1) ^ 2 * Real.exp (-dirichletEig k * ρ))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hbd 2
      _ = (2 * goodBrownianConst B N ω) ^ 2 *
            (((k : ℝ) + 1) ^ 4 * Real.exp (-dirichletEig k * (2 * ρ))) := by
          rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← Real.exp_nat_mul]
          congr 3; push_cast; ring
  · refine summable_zero.congr fun k ↦ ?_
    by_cases hKρ : 0 ≤ K ∧ 0 < ρ
    · have hω : ω ∉ goodBrownianEvent B := fun hm ↦ h ⟨hKρ.1, hKρ.2, hm⟩
      simp [stocConvMode, hKρ.1, hKρ.2, Set.indicator_of_notMem hω]
    · simp [stocConvMode, hKρ]

/-- Pathwise stochastic convolution `W_L^ρ(t, ω) ∈ StateSpace` (`L597`). -/
noncomputable def spdeStocConv {Ω : Type*} (K M ρ : ℝ) (B : ℕ → ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (ω : Ω) : StateSpace :=
  sineBasis.repr.symm ⟨fun k ↦ stocConvMode K M ρ B k t ω, memℓp_stocConvMode K M ρ B t ω⟩

/-- Basis coordinate identity `sineBasis.repr (spdeStocConv K M ρ B t ω) k = stocConvMode ...`. -/
@[simp] theorem repr_spdeStocConv {Ω : Type*} (K M ρ : ℝ) (B : ℕ → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω)
    (k : ℕ) :
    sineBasis.repr (spdeStocConv K M ρ B t ω) k = stocConvMode K M ρ B k t ω := by
  simp [spdeStocConv]

/-- At `t = 0`, `spdeStocConv K M ρ B 0 ω = 0`. -/
@[simp] theorem spdeStocConv_zero {Ω : Type*} (K M ρ : ℝ) (B : ℕ → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    spdeStocConv K M ρ B 0 ω = 0 := by
  apply sineBasis.repr.injective; ext k
  by_cases hKρ : 0 ≤ K ∧ 0 < ρ
  · by_cases hω : ω ∈ goodBrownianEvent B
    · simp [stocConvMode, hKρ.1, hKρ.2, Set.indicator_of_mem hω]
    · simp [stocConvMode, hKρ.1, hKρ.2, Set.indicator_of_notMem hω]
  · simp [stocConvMode, hKρ]

/-- Sample-path continuity `Continuous fun t : ℝ≥0 ↦ spdeStocConv K M ρ B t ω` for every `ω : Ω`. -/
theorem continuous_spdeStocConv {Ω : Type*} (K M ρ : ℝ) (B : ℕ → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Continuous fun t : ℝ≥0 ↦ spdeStocConv K M ρ B t ω := by
  by_cases h : 0 ≤ K ∧ 0 < ρ ∧ ω ∈ goodBrownianEvent B
  · rw [continuous_iff_continuousAt]; intro t₀
    let N : ℕ := Nat.ceil ((t₀ : ℝ) + 1) + 1
    have ht₀_lt : t₀ < (N : ℝ≥0) := by
      exact_mod_cast (by linarith [Nat.le_ceil ((t₀ : ℝ) + 1)] :
        (t₀ : ℝ) < (Nat.ceil ((t₀ : ℝ) + 1) : ℝ) + 1)
    have heq_sum : ∀ t : ℝ≥0, spdeStocConv K M ρ B t ω =
        ∑' k : ℕ, stocConvMode K M ρ B k t ω • sineBasis k := fun t ↦
      (sineBasis.hasSum_repr (spdeStocConv K M ρ B t ω)).tsum_eq.symm.trans
        (tsum_congr fun k ↦ by rw [repr_spdeStocConv])
    let f : ℕ → ℝ≥0 → StateSpace := fun k t ↦
      stocConvMode K M ρ B k (min t (N : ℝ≥0)) ω • sineBasis k
    have hf_cont : ∀ k : ℕ, Continuous (f k) := fun k ↦ by
      have hc : Continuous fun s : ℝ≥0 ↦ stocConvMode K M ρ B k s ω := by
        simp only [stocConvMode, h.1, h.2.1, and_self, ↓reduceIte, Set.indicator_of_mem h.2.2]
        exact continuous_ornsteinUhlenbeckPathwise _ _ _ _ (h.2.2.1 k)
      exact (hc.comp (continuous_id.min continuous_const)).smul continuous_const
    have hu_sum : Summable fun k : ℕ ↦
        2 * goodBrownianConst B N ω * (((k : ℝ) + 1) ^ 2 * Real.exp (-dirichletEig k * ρ)) :=
      (summable_poly_mul_exp_neg_dirichletEig 2 h.2.1).mul_left _
    have hf_bd : ∀ k t, ‖f k t‖ ≤
        2 * goodBrownianConst B N ω * (((k : ℝ) + 1) ^ 2 * Real.exp (-dirichletEig k * ρ)) :=
      fun k t ↦ by
        dsimp [f]; rw [norm_smul, sineBasis.orthonormal.norm_eq_one k, mul_one, Real.norm_eq_abs]
        exact abs_stocConvMode_le h.1 h.2.1 h.2.2 (min_le_right t (N : ℝ≥0)) k
    refine ((continuous_tsum hf_cont hu_sum hf_bd).continuousAt (x := t₀)).congr ?_
    filter_upwards [Iio_mem_nhds ht₀_lt] with t ht
    rw [heq_sum t]; refine tsum_congr fun k ↦ ?_
    dsimp [f]; rw [show min t (N : ℝ≥0) = t from min_eq_left (le_of_lt ht)]
  · have hzero : (fun t : ℝ≥0 ↦ spdeStocConv K M ρ B t ω) = fun _ ↦ 0 := by
      ext t : 1; apply sineBasis.repr.injective; ext k
      by_cases hKρ : 0 ≤ K ∧ 0 < ρ
      · have hω : ω ∉ goodBrownianEvent B := fun hm ↦ h ⟨hKρ.1, hKρ.2, hm⟩
        simp [stocConvMode, hKρ.1, hKρ.2, Set.indicator_of_notMem hω]
      · simp [stocConvMode, hKρ]
    rw [hzero]; exact continuous_const

/-- Strong adaptedness of `spdeStocConv` under `IsNormalCylindricalBrownian ℱ B P`. -/
theorem stronglyAdapted_spdeStocConv {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsNormalCylindricalBrownian ℱ B P) (K M ρ : ℝ) :
    StronglyAdapted ℱ (spdeStocConv K M ρ B) := by
  intro t
  by_cases h : 0 ≤ K ∧ 0 < ρ
  · have hg0 : MeasurableSet[ℱ t] (goodBrownianEvent B) :=
      ℱ.mono zero_le _ (measurableSet_goodBrownianEvent_zero hB)
    have hmode : ∀ k : ℕ, StronglyMeasurable[ℱ t] (fun ω ↦ stocConvMode K M ρ B k t ω) := fun k ↦ by
      have hou := stronglyAdapted_ornsteinUhlenbeckPathwise (spdeEigenvalue K M k) 0
        (Real.exp (-dirichletEig k * ρ)) 0 (hB.isCylindricalPreBrownian.stronglyAdapted k)
        (fun ω ↦ hB.continuous_path k ω) t
      simp only [stocConvMode, h.1, h.2, and_self, ↓reduceIte]
      exact hou.indicator hg0
    have hlim : ∀ ω : Ω, Tendsto
        (fun N : ℕ ↦ ∑ k ∈ Finset.range N, stocConvMode K M ρ B k t ω • sineBasis k)
        atTop (𝓝 (spdeStocConv K M ρ B t ω)) := fun ω ↦ by
      have hhas := sineBasis.hasSum_repr (spdeStocConv K M ρ B t ω)
      simp_rw [repr_spdeStocConv] at hhas
      exact hhas.tendsto_sum_nat
    refine stronglyMeasurable_of_tendsto atTop (fun N ↦ ?_) (tendsto_pi_nhds.mpr hlim)
    have hsm := Finset.stronglyMeasurable_sum (Finset.range N)
      fun k _ ↦ (hmode k).smul_const (sineBasis k)
    have hfn : (∑ k ∈ Finset.range N, fun ω ↦ stocConvMode K M ρ B k t ω • sineBasis k) =
        fun ω ↦ ∑ k ∈ Finset.range N, stocConvMode K M ρ B k t ω • sineBasis k :=
      funext fun ω ↦ Finset.sum_apply ω _ _
    rwa [hfn] at hsm
  · have hzero : spdeStocConv K M ρ B t = fun _ ↦ 0 := by
      ext ω : 1; apply sineBasis.repr.injective; ext k; simp [stocConvMode, h]
    rw [hzero]; exact stronglyMeasurable_const

/-- Pathwise mild solution `X(t, ω) ∈ StateSpace` of SPDE `(2.4)` (`\label{eq:2.4}`, L298–306)
starting from `u₀ : StateSpace`. -/
noncomputable def spdeMildSol {Ω : Type*} (ε δ γ K M ρ : ℝ) (u₀ : StateSpace)
    (B : ℕ → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : StateSpace :=
  if hK : 0 ≤ K then
    mildSemilinearSolution (spdeSemigroup K M hK) (fun _ ↦ spdeDriftOp ε δ γ K)
      u₀ (fun s ↦ spdeStocConv K M ρ B s ω) t
  else u₀

/-- At `t = 0`, `spdeMildSol ε δ γ K M ρ u₀ B 0 ω = u₀`. -/
@[simp]
theorem spdeMildSol_zero {Ω : Type*} (ε δ γ K M ρ : ℝ) (u₀ : StateSpace)
    (B : ℕ → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    spdeMildSol ε δ γ K M ρ u₀ B 0 ω = u₀ := by
  by_cases hK : 0 ≤ K
  · simp [spdeMildSol, hK, mildSemilinearSolution_apply_zero]
  · simp [spdeMildSol, hK]

/-- `spdeMildSol` solves `IsMildSemilinearSolution` pathwise for every `ω : Ω` when `0 ≤ K`. -/
theorem isMildSemilinearSolution_spdeMildSol {Ω : Type*} (ε δ γ : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (M ρ : ℝ) (u₀ : StateSpace) (B : ℕ → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    IsMildSemilinearSolution (spdeSemigroup K M hK) (fun _ ↦ spdeDriftOp ε δ γ K)
      u₀ (fun s ↦ spdeStocConv K M ρ B s ω)
      (fun t ↦ spdeMildSol ε δ γ K M ρ u₀ B t ω) := by
  have heq : (fun t ↦ spdeMildSol ε δ γ K M ρ u₀ B t ω) =
      mildSemilinearSolution (spdeSemigroup K M hK) (fun _ ↦ spdeDriftOp ε δ γ K)
        u₀ (fun s ↦ spdeStocConv K M ρ B s ω) := by
    ext t; simp [spdeMildSol, hK]
  rw [heq]
  exact isMildSemilinearSolution_mildSemilinearSolution (spdeSemigroup K M hK)
    (continuous_spdeDriftOp ε δ γ K) (spdeDriftLipConst_nonneg ε γ K)
    (fun _ ↦ norm_spdeDriftOp_sub_le ε δ γ K) u₀ (continuous_spdeStocConv K M ρ B ω)

/-- Global pathwise existence and uniqueness of the mild solution to SPDE `(2.4)` (`L605`). -/
theorem existsUnique_isMildSemilinearSolution_spde {Ω : Type*} (ε δ γ : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (M ρ : ℝ) (u₀ : StateSpace) (B : ℕ → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    ∃! u : ℝ≥0 → StateSpace,
      IsMildSemilinearSolution (spdeSemigroup K M hK) (fun _ ↦ spdeDriftOp ε δ γ K)
        u₀ (fun s ↦ spdeStocConv K M ρ B s ω) u :=
  existsUnique_isMildSemilinearSolution (spdeSemigroup K M hK)
    (continuous_spdeDriftOp ε δ γ K) (spdeDriftLipConst_nonneg ε γ K)
    (fun _ ↦ norm_spdeDriftOp_sub_le ε δ γ K) u₀ (continuous_spdeStocConv K M ρ B ω)

/-- Sample-path continuity `Continuous fun t : ℝ≥0 ↦ spdeMildSol ε δ γ K M ρ u₀ B t ω` for all
`ω : Ω`. -/
theorem continuous_spdeMildSol {Ω : Type*} (ε δ γ K M ρ : ℝ) (u₀ : StateSpace)
    (B : ℕ → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Continuous fun t : ℝ≥0 ↦ spdeMildSol ε δ γ K M ρ u₀ B t ω := by
  by_cases hK : 0 ≤ K
  · exact (isMildSemilinearSolution_spdeMildSol ε δ γ hK M ρ u₀ B ω).continuous
  · have heq : (fun t : ℝ≥0 ↦ spdeMildSol ε δ γ K M ρ u₀ B t ω) = fun _ ↦ u₀ := by
      ext t; simp [spdeMildSol, hK]
    rw [heq]
    exact continuous_const

/-- Strong adaptedness of `spdeMildSol` under `IsNormalCylindricalBrownian ℱ B P`. -/
theorem stronglyAdapted_spdeMildSol {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsNormalCylindricalBrownian ℱ B P) (ε δ γ K M ρ : ℝ) (u₀ : StateSpace) :
    StronglyAdapted ℱ (spdeMildSol ε δ γ K M ρ u₀ B) := by
  by_cases hK : 0 ≤ K
  · have heq : spdeMildSol ε δ γ K M ρ u₀ B = fun t ω ↦
        mildSemilinearSolution (spdeSemigroup K M hK) (fun _ ↦ spdeDriftOp ε δ γ K)
          u₀ (fun s ↦ spdeStocConv K M ρ B s ω) t := by
      ext t ω; simp [spdeMildSol, hK]
    rw [heq]
    exact stronglyAdapted_mildSemilinearSolution (spdeSemigroup K M hK)
      (continuous_spdeDriftOp ε δ γ K) (spdeDriftLipConst_nonneg ε γ K)
      (fun _ ↦ norm_spdeDriftOp_sub_le ε δ γ K) (ξ := fun _ ↦ u₀) stronglyMeasurable_const
      (stronglyAdapted_spdeStocConv hB K M ρ) (continuous_spdeStocConv K M ρ B)
  · intro t
    have heq : spdeMildSol ε δ γ K M ρ u₀ B t = fun _ ↦ u₀ := by
      ext ω; simp [spdeMildSol, hK]
    rw [heq]
    exact stronglyMeasurable_const

/-! ### 4. Exact linear Ornstein–Uhlenbeck mode identification at `ε = 1` -/

/-- Modal damping rate `spdeEigenvalue K M k + γ - 2 * K` of mode `k` in the linear (`ε = 1`)
Ornstein–Uhlenbeck regime. -/
noncomputable def ouModeDamping (K M γ : ℝ) (k : ℕ) : ℝ := spdeEigenvalue K M k + γ - 2 * K

/-- Definitional identity for `ouModeDamping`. -/
@[simp, grind =] theorem ouModeDamping_apply (K M γ : ℝ) (k : ℕ) :
    ouModeDamping K M γ k = spdeEigenvalue K M k + γ - 2 * K := by rfl

/-- Modal noise volatility `exp(-dirichletEig k * ρ)` of mode `k`. -/
noncomputable def ouModeSigma (ρ : ℝ) (k : ℕ) : ℝ := Real.exp (-dirichletEig k * ρ)

/-- Definitional identity for `ouModeSigma`. -/
@[simp, grind =] theorem ouModeSigma_apply (ρ : ℝ) (k : ℕ) :
    ouModeSigma ρ k = Real.exp (-dirichletEig k * ρ) := by rfl

/-- Modal Ornstein–Uhlenbeck variance at time `t` in the `ε = 1` linear regime. -/
noncomputable def ouModeVar (K M γ ρ : ℝ) (t : ℝ) (k : ℕ) : ℝ≥0 :=
  ornsteinUhlenbeckVar (ouModeDamping K M γ k) (ouModeSigma ρ k) t

/-- Definitional identity for `ouModeVar`. -/
@[simp, grind =] theorem ouModeVar_apply (K M γ ρ : ℝ) (t : ℝ) (k : ℕ) :
    ouModeVar K M γ ρ t k = ornsteinUhlenbeckVar (ouModeDamping K M γ k) (ouModeSigma ρ k) t := by
  rfl

/-- Exact pathwise identification of every Fourier sine coordinate of `spdeMildSol 1 δ γ K M ρ u₀`
on `goodBrownianEvent B` with Doob's pathwise Ornstein–Uhlenbeck process. -/
theorem repr_spdeMildSol_one {Ω : Type*} {δ : ℝ} (hδ : 0 < δ) (γ : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (M : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (u₀ : StateSpace) {B : ℕ → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hω : ω ∈ goodBrownianEvent B) (t : ℝ≥0) (k : ℕ) :
    sineBasis.repr (spdeMildSol 1 δ γ K M ρ u₀ B t ω) k =
      ornsteinUhlenbeckPathwise (ouModeDamping K M γ k) 0 (ouModeSigma ρ k)
        (sineBasis.repr u₀ k) (B k) t ω := by
  let Y : ℝ≥0 → ℝ := fun s ↦ sineBasis.repr (spdeMildSol 1 δ γ K M ρ u₀ B s ω) k
  have hY_cont : Continuous Y := by
    have heq : Y = fun s ↦ ⟪sineBasis k, spdeMildSol 1 δ γ K M ρ u₀ B s ω⟫_ℝ := by
      ext s; exact sineBasis.repr_apply_apply _ k
    rw [heq]
    exact continuous_const.inner (continuous_spdeMildSol 1 δ γ K M ρ u₀ B ω)
  suffices hY_eq : Y = fun s ↦ ornsteinUhlenbeckPathwise (ouModeDamping K M γ k) 0
      (ouModeSigma ρ k) (sineBasis.repr u₀ k) (B k) s ω from congr_fun hY_eq t
  refine eq_ornsteinUhlenbeckPathwise_of_integral_eq (ouModeDamping K M γ k) 0
    (ouModeSigma ρ k) (sineBasis.repr u₀ k) (hω.1 k) hY_cont fun r ↦ ?_
  let α : ℝ := spdeEigenvalue K M k
  have hsol := (isMildSemilinearSolution_spdeMildSol 1 δ γ hK M ρ u₀ B ω).eq_at r
  rw [mildSemilinearPicard_of_apply_zero_eq_zero _ _ _ (spdeStocConv_zero K M ρ B ω)] at hsol
  let L : StateSpace →L[ℝ] ℝ := innerSL ℝ (sineBasis k)
  have hL_apply : ∀ v : StateSpace, L v = sineBasis.repr v k := fun v ↦ by
    rw [innerSL_apply_apply, sineBasis.repr_apply_apply]
  have hcoord : ∀ τ : ℝ≥0, Y τ = Real.exp (-α * (τ : ℝ)) * sineBasis.repr u₀ k +
      (2 * K - γ) * (∫ s in (0 : ℝ)..(τ : ℝ), Real.exp (-α * ((τ : ℝ) - s)) * Y s.toNNReal) +
      ornsteinUhlenbeckPathwise α 0 (ouModeSigma ρ k) 0 (B k) τ ω := fun τ ↦ by
    have hτ := congrArg L ((isMildSemilinearSolution_spdeMildSol 1 δ γ hK M ρ u₀ B ω).eq_at τ)
    rw [mildSemilinearPicard_of_apply_zero_eq_zero _ _ _ (spdeStocConv_zero K M ρ B ω),
      map_add, map_add] at hτ
    simp_rw [hL_apply] at hτ
    rw [repr_spdeStocConv] at hτ
    have hsemi : sineBasis.repr ((spdeSemigroup K M hK) τ u₀) k =
        Real.exp (-α * (τ : ℝ)) * sineBasis.repr u₀ k := by
      rw [spdeSemigroup_def, HilbertBasis.spectralSemigroup_apply,
        HilbertBasis.repr_spectralSemigroupOp, max_eq_left τ.coe_nonneg]
    have hF_cont : Continuous (spdeDriftOp 1 δ γ K) :=
      (continuous_spdeDriftOp 1 δ γ K).comp ((continuous_const (y := (0 : ℝ≥0))).prodMk
        continuous_id)
    have hduhamel_cont : Continuous fun s : ℝ ↦
        (spdeSemigroup K M hK).realOperator ((τ : ℝ) - s)
          (spdeDriftOp 1 δ γ K (spdeMildSol 1 δ γ K M ρ u₀ B s.toNNReal ω)) := by
      simp_rw [spdeSemigroup_def, HilbertBasis.spectralSemigroup_realOperator]
      exact continuous_spectral_duhamel sineBasis (spdeEigenvalue K M)
        (spdeEigenvalue_nonneg hK M)
        (hF_cont.comp ((continuous_spdeMildSol 1 δ γ K M ρ u₀ B ω).comp continuous_real_toNNReal))
        (τ : ℝ)
    have hcomm :=
      L.intervalIntegral_comp_comm (hduhamel_cont.intervalIntegrable (μ := volume) 0 (τ : ℝ))
    have hduhamel_eq : L (∫ s in (0 : ℝ)..(τ : ℝ),
        (spdeSemigroup K M hK).realOperator ((τ : ℝ) - s)
          (spdeDriftOp 1 δ γ K (spdeMildSol 1 δ γ K M ρ u₀ B s.toNNReal ω))) =
        (2 * K - γ) * ∫ s in (0 : ℝ)..(τ : ℝ),
          Real.exp (-α * ((τ : ℝ) - s)) * Y s.toNNReal := by
      rw [← hcomm, ← intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_of_le τ.coe_nonneg,
        intervalIntegral.integral_of_le τ.coe_nonneg]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      change L ((spdeSemigroup K M hK).realOperator ((τ : ℝ) - s)
        (spdeDriftOp 1 δ γ K (spdeMildSol 1 δ γ K M ρ u₀ B s.toNNReal ω))) = _
      rw [spdeDriftOp_one δ γ K hδ, map_smul, map_smul, smul_eq_mul, hL_apply, spdeSemigroup_def,
        HilbertBasis.spectralSemigroup_realOperator, HilbertBasis.repr_spectralSemigroupOp,
        max_eq_left (sub_nonneg.mpr hs.2)]
    rw [hL_apply] at hduhamel_eq
    have hstoc : stocConvMode K M ρ B k τ ω =
        ornsteinUhlenbeckPathwise α 0 (ouModeSigma ρ k) 0 (B k) τ ω := by
      simp [stocConvMode, hK, hρ, Set.indicator_of_mem hω, α, ouModeSigma]
    change sineBasis.repr (spdeMildSol 1 δ γ K M ρ u₀ B τ ω) k = _
    rw [hτ, hsemi, hduhamel_eq, hstoc]
  let D : ℝ → ℝ := fun τ ↦ Real.exp (-α * τ) *
    (sineBasis.repr u₀ k + (2 * K - γ) * ∫ s in (0 : ℝ)..τ, Real.exp (α * s) * Y s.toNNReal)
  have hD_eq : ∀ τ : ℝ≥0, D (τ : ℝ) = Real.exp (-α * (τ : ℝ)) * sineBasis.repr u₀ k +
      (2 * K - γ) * ∫ s in (0 : ℝ)..(τ : ℝ), Real.exp (-α * ((τ : ℝ) - s)) * Y s.toNNReal :=
    fun τ ↦ by
      dsimp [D]
      rw [mul_add, ← mul_assoc, mul_comm (Real.exp (-α * (τ : ℝ))) (2 * K - γ), mul_assoc,
        ← intervalIntegral.integral_const_mul]
      congr 2
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hD_deriv : ∀ τ : ℝ, HasDerivAt D (-α * D τ + (2 * K - γ) * Y τ.toNNReal) τ := fun τ ↦ by
    let F : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, Real.exp (α * s) * Y s.toNNReal
    have hf_cont : Continuous fun s : ℝ ↦ Real.exp (α * s) * Y s.toNNReal :=
      (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (α * s)).mul
        (hY_cont.comp continuous_real_toNNReal)
    have hFd : HasDerivAt F (Real.exp (α * τ) * Y τ.toNNReal) τ :=
      (intervalIntegral.integral_hasStrictDerivAt_right (hf_cont.intervalIntegrable 0 τ)
        (hf_cont.stronglyMeasurableAtFilter volume _) hf_cont.continuousAt).hasDerivAt
    have hexp_d : HasDerivAt (fun u : ℝ ↦ Real.exp (-α * u)) (-α * Real.exp (-α * τ)) τ := by
      simpa [mul_comm] using ((hasDerivAt_id τ).const_mul (-α)).exp
    have hprod := hexp_d.mul ((hFd.const_mul (2 * K - γ)).const_add (sineBasis.repr u₀ k))
    refine hprod.congr_deriv ?_
    dsimp [D, F]
    have h1 : Real.exp (-α * τ) * Real.exp (α * τ) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    linear_combination (2 * K - γ) * Y τ.toNNReal * h1
  have hD_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hD_deriv τ)
    (((continuous_const.mul ((by fun_prop : Continuous D))).add
      (continuous_const.mul (hY_cont.comp continuous_real_toNNReal))).intervalIntegrable 0 (r : ℝ))
  have hD0 : D 0 = sineBasis.repr u₀ k := by simp [D]
  have hz_int := ornsteinUhlenbeckPathwise_eq_integral α 0 (ouModeSigma ρ k) 0 (hω.1 k) r
  have hint_split : ∫ s in (0 : ℝ)..(r : ℝ),
      (-α * (D s + ornsteinUhlenbeckPathwise α 0 (ouModeSigma ρ k) 0 (B k) s.toNNReal ω) +
        (2 * K - γ) * Y s.toNNReal) =
      (D (r : ℝ) - sineBasis.repr u₀ k) +
        (-α * ∫ s in (0 : ℝ)..(r : ℝ),
          ornsteinUhlenbeckPathwise α 0 (ouModeSigma ρ k) 0 (B k) s.toNNReal ω) := by
    have hi1 : IntervalIntegrable (fun s : ℝ ↦ -α * D s + (2 * K - γ) * Y s.toNNReal)
        volume 0 (r : ℝ) :=
      ((continuous_const.mul (by fun_prop : Continuous D)).add
        (continuous_const.mul (hY_cont.comp continuous_real_toNNReal))).intervalIntegrable 0 (r : ℝ)
    have hi2 : IntervalIntegrable (fun s : ℝ ↦ -α *
        ornsteinUhlenbeckPathwise α 0 (ouModeSigma ρ k) 0 (B k) s.toNNReal ω) volume 0 (r : ℝ) :=
      (continuous_const.mul ((continuous_ornsteinUhlenbeckPathwise α 0 (ouModeSigma ρ k) 0
        (hω.1 k)).comp continuous_real_toNNReal)).intervalIntegrable 0 (r : ℝ)
    have heq_fn : (fun s : ℝ ↦
        -α * (D s + ornsteinUhlenbeckPathwise α 0 (ouModeSigma ρ k) 0 (B k) s.toNNReal ω) +
          (2 * K - γ) * Y s.toNNReal) =
        fun s : ℝ ↦ (-α * D s + (2 * K - γ) * Y s.toNNReal) +
          (-α * ornsteinUhlenbeckPathwise α 0 (ouModeSigma ρ k) 0 (B k) s.toNNReal ω) := by
      ext s; ring
    rw [heq_fn, intervalIntegral.integral_add hi1 hi2, hD_ftc, hD0,
      intervalIntegral.integral_const_mul]
  have hsum_Y : ∫ s in (0 : ℝ)..(r : ℝ), -(ouModeDamping K M γ k) * Y s.toNNReal =
      ∫ s in (0 : ℝ)..(r : ℝ),
        (-α * (D s + ornsteinUhlenbeckPathwise α 0 (ouModeSigma ρ k) 0 (B k) s.toNNReal ω) +
          (2 * K - γ) * Y s.toNNReal) := by
    rw [intervalIntegral.integral_of_le r.coe_nonneg, intervalIntegral.integral_of_le r.coe_nonneg]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hs_eq : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1.le
    have hYs := hcoord s.toNNReal
    have hDs := hD_eq s.toNNReal
    rw [hs_eq] at hYs hDs
    rw [ouModeDamping_apply, ← show α = spdeEigenvalue K M k from rfl, hYs, ← hDs]
    ring
  rw [intervalIntegral.integral_const_mul] at hsum_Y
  have hr_eq := hcoord r
  rw [← hD_eq r] at hr_eq
  simp only [sub_zero, zero_sub] at hz_int ⊢
  linarith [hr_eq, hz_int, hint_split, hsum_Y]

/-- Gaussian marginal law of mode `k` of `spdeMildSol 1 δ γ K M ρ u₀` when
`0 < ouModeDamping K M γ k`. -/
theorem hasLaw_repr_spdeMildSol_one {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsNormalCylindricalBrownian ℱ B P) {δ : ℝ} (hδ : 0 < δ) (γ : ℝ) {K : ℝ}
    (hK : 0 ≤ K) (M : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (u₀ : StateSpace) (t : ℝ≥0) {k : ℕ}
    (hdamp : 0 < ouModeDamping K M γ k) :
    HasLaw (fun ω ↦ sineBasis.repr (spdeMildSol 1 δ γ K M ρ u₀ B t ω) k)
      (gaussianReal (ornsteinUhlenbeckMean (ouModeDamping K M γ k) 0 (t : ℝ)
        (sineBasis.repr u₀ k)) (ouModeVar K M γ ρ (t : ℝ) k)) P := by
  have hlaw := (hB.isBrownianReal k).hasLaw_ornsteinUhlenbeckPathwise hdamp 0
    (ouModeSigma ρ k) (sineBasis.repr u₀ k) t
  refine hlaw.congr ?_
  filter_upwards [ae_mem_goodBrownianEvent hB] with ω hω
  exact repr_spdeMildSol_one hδ γ hK M hρ u₀ hω t k

/-- Exact modal variance of `spdeMildSol 1 δ γ K M ρ u₀` at `ε = 1` when
`0 < ouModeDamping K M γ k`. -/
theorem variance_repr_spdeMildSol_one {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsNormalCylindricalBrownian ℱ B P) {δ : ℝ} (hδ : 0 < δ) (γ : ℝ) {K : ℝ}
    (hK : 0 ≤ K) (M : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (u₀ : StateSpace) (t : ℝ≥0) {k : ℕ}
    (hdamp : 0 < ouModeDamping K M γ k) :
    Var[fun ω ↦ sineBasis.repr (spdeMildSol 1 δ γ K M ρ u₀ B t ω) k; P] =
      (ouModeVar K M γ ρ (t : ℝ) k : ℝ) := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hlaw := hasLaw_repr_spdeMildSol_one hB hδ γ hK M hρ u₀ t hdamp
  have hvar_id : Var[id; gaussianReal
      (ornsteinUhlenbeckMean (ouModeDamping K M γ k) 0 (t : ℝ) (sineBasis.repr u₀ k))
      (ouModeVar K M γ ρ (t : ℝ) k)] = (ouModeVar K M γ ρ (t : ℝ) k : ℝ) := by
    simp [variance_id_gaussianReal]
  have hmap := variance_id_map hlaw.aemeasurable
  rw [hlaw.map_eq] at hmap
  exact hmap.symm.trans hvar_id

private noncomputable def ouPathApprox (γ σ x₀ : ℝ) (t : ℝ≥0) (m : ℕ) (p : ℝ≥0 → ℝ) : ℝ :=
  Real.exp (-γ * (t : ℝ)) * x₀ + σ * (p t - p 0) -
    γ * σ * (((t : ℝ) / (2 ^ m : ℝ)) * ∑ j ∈ Finset.range (2 ^ m),
      Real.exp (-γ * ((t : ℝ) - ((j : ℝ) / (2 ^ m : ℝ)) * (t : ℝ))) *
        (p (((j : ℝ≥0) / (2 ^ m : ℝ≥0)) * t) - p 0))

private lemma measurable_ouPathApprox (γ σ x₀ : ℝ) (t : ℝ≥0) (m : ℕ) :
    Measurable (ouPathApprox γ σ x₀ t m) := by
  unfold ouPathApprox
  refine ((measurable_const.add (measurable_const.mul
    ((measurable_pi_apply t).sub (measurable_pi_apply 0)))).sub
      (measurable_const.mul (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
        measurable_const.mul ((measurable_pi_apply _).sub (measurable_pi_apply 0))))))

private noncomputable def ouPathFunctional (γ σ x₀ : ℝ) (t : ℝ≥0) : (ℝ≥0 → ℝ) → ℝ :=
  {p | CauchySeq fun m ↦ ouPathApprox γ σ x₀ t m p}.indicator fun p ↦
    limUnder atTop fun m ↦ ouPathApprox γ σ x₀ t m p

private lemma measurable_ouPathFunctional (γ σ x₀ : ℝ) (t : ℝ≥0) :
    Measurable (ouPathFunctional γ σ x₀ t) := by
  let S : Set (ℝ≥0 → ℝ) := {p | CauchySeq fun m ↦ ouPathApprox γ σ x₀ t m p}
  have hS_eq : S = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ (m : ℕ) (_ : N ≤ m) (n : ℕ) (_ : N ≤ n),
      {p : ℝ≥0 → ℝ | ‖ouPathApprox γ σ x₀ t m p - ouPathApprox γ σ x₀ t n p‖ <
        1 / ((k : ℝ) + 1)} := by
    ext p; simp only [S, Metric.cauchySeq_iff, dist_eq_norm, mem_ofPred, mem_iInter, mem_iUnion]
    refine ⟨fun hc k ↦ hc (1 / ((k : ℝ) + 1)) (by positivity), fun hc ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := hc (Nat.ceil ε⁻¹)
    refine ⟨N, fun m hm n hn ↦ (hN m hm n hn).trans ?_⟩
    have hinv := inv_strictAnti₀ (inv_pos.mpr hε) ((Nat.le_ceil ε⁻¹).trans_lt (lt_add_one _))
    rwa [inv_inv, ← one_div] at hinv
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ measurableSet_lt
          (((measurable_ouPathApprox γ σ x₀ t m).sub (measurable_ouPathApprox γ σ x₀ t n)).norm)
          measurable_const
  have hlim : ∀ p : ℝ≥0 → ℝ, Tendsto (fun m : ℕ ↦ S.indicator (ouPathApprox γ σ x₀ t m) p) atTop
      (𝓝 (ouPathFunctional γ σ x₀ t p)) := fun p ↦ by
    change Tendsto _ atTop (𝓝 (S.indicator (fun q ↦ limUnder atTop fun m ↦
      ouPathApprox γ σ x₀ t m q) p))
    by_cases hp : p ∈ S
    · simp only [Set.indicator_of_mem hp]; exact hp.tendsto_limUnder
    · simp only [Set.indicator_of_notMem hp]; exact tendsto_const_nhds
  exact (stronglyMeasurable_of_tendsto atTop
    (fun m ↦ ((measurable_ouPathApprox γ σ x₀ t m).indicator hS_meas).stronglyMeasurable)
    (tendsto_pi_nhds.mpr hlim)).measurable

private lemma ouPathFunctional_eq_of_continuous (γ σ x₀ : ℝ) (t : ℝ≥0) {p : ℝ≥0 → ℝ}
    (hp : Continuous p) :
    ouPathFunctional γ σ x₀ t p =
      ornsteinUhlenbeckPathwise γ 0 σ x₀ (fun s (_ : Unit) ↦ p s) t () := by
  have hlim : Tendsto (fun m : ℕ ↦ ouPathApprox γ σ x₀ t m p) atTop
      (𝓝 (ornsteinUhlenbeckPathwise γ 0 σ x₀ (fun s (_ : Unit) ↦ p s) t ())) := by
    unfold ouPathApprox
    rw [ornsteinUhlenbeckPathwise_apply]
    simp only [sub_zero, zero_add]
    refine (tendsto_const_nhds.add tendsto_const_nhds).sub (tendsto_const_nhds.mul ?_)
    rcases eq_or_ne t 0 with rfl | ht0
    · simp
    · have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
      let G : ℝ → ℝ := fun u ↦ Real.exp (-γ * ((t : ℝ) - u * (t : ℝ))) *
        (p ((u * (t : ℝ)).toNNReal) - p 0)
      have hG_cont : ContinuousOn G (Icc (0 : ℝ) 1) :=
        ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-γ * ((t : ℝ) - u * (t : ℝ)))).mul
          ((hp.comp (continuous_real_toNNReal.comp
            (continuous_id.mul continuous_const))).sub continuous_const)).continuousOn
      have hriem := (TauCeti.PDE.tendsto_riemannSum_range_zero_one hG_cont).comp
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      have hmul := hriem.const_mul (t : ℝ)
      have hint_eq : (t : ℝ) * (∫ u in (0 : ℝ)..1, G u) =
          ∫ s in (0 : ℝ)..(t : ℝ),
            Real.exp (-γ * ((t : ℝ) - s)) * (p s.toNNReal - p 0) := by
        have hcomp := intervalIntegral.integral_comp_mul_right
          (fun s : ℝ ↦ Real.exp (-γ * ((t : ℝ) - s)) * (p s.toNNReal - p 0))
          ht_pos.ne' (a := (0 : ℝ)) (b := 1)
        simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
        calc (t : ℝ) * ∫ u in (0 : ℝ)..1, G u
            = (t : ℝ) * ((t : ℝ)⁻¹ * ∫ s in (0 : ℝ)..(t : ℝ),
                Real.exp (-γ * ((t : ℝ) - s)) * (p s.toNNReal - p 0)) := by
              rw [← hcomp]
          _ = ∫ s in (0 : ℝ)..(t : ℝ),
                Real.exp (-γ * ((t : ℝ) - s)) * (p s.toNNReal - p 0) := by
              rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul]
      rw [← hint_eq]
      refine hmul.congr fun m ↦ ?_
      dsimp only [Function.comp_apply, G]
      rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, div_eq_mul_inv]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 2
      have hcoe : (((j : ℝ) / (2 ^ m : ℝ)) * (t : ℝ)).toNNReal =
          ((j : ℝ≥0) / (2 ^ m : ℝ≥0)) * t := by
        apply NNReal.eq
        rw [Real.coe_toNNReal _ (by positivity)]
        push_cast; rfl
      rw [hcoe]
  rw [ouPathFunctional, Set.indicator_of_mem hlim.cauchySeq]
  exact hlim.limUnder_eq

/-- Mutual independence `iIndepFun` across all modes `k : ℕ` of the modal coordinates of
`spdeMildSol 1 δ γ K M ρ u₀ B t` under `IsNormalCylindricalBrownian ℱ B P`. -/
theorem iIndepFun_repr_spdeMildSol_one {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsNormalCylindricalBrownian ℱ B P) {δ : ℝ} (hδ : 0 < δ) (γ : ℝ) {K : ℝ}
    (hK : 0 ≤ K) (M : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (u₀ : StateSpace) (t : ℝ≥0) :
    iIndepFun (fun (k : ℕ) ω ↦ sineBasis.repr (spdeMildSol 1 δ γ K M ρ u₀ B t ω) k) P := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hind_path := hB.iIndepFun.comp
    (fun k ↦ ouPathFunctional (ouModeDamping K M γ k) (ouModeSigma ρ k) (sineBasis.repr u₀ k) t)
    (fun k ↦ measurable_ouPathFunctional _ _ _ _)
  refine hind_path.congr fun k ↦ ?_
  filter_upwards [ae_mem_goodBrownianEvent hB] with ω hω
  dsimp only [Function.comp_apply]
  rw [ouPathFunctional_eq_of_continuous _ _ _ t (hB.continuous_path k ω),
    repr_spdeMildSol_one hδ γ hK M hρ u₀ hω t k]
  rfl

end

end Papers.arxiv_2510_01950



/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchao He, Mengda Wu, Yonghui Xia, Meirong
   Zhang, "A novel and application-oriented inverse nodal problem for Sturm-Liouville
   operators", arXiv:2505.19129, https://arxiv.org/abs/2505.19129. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.SturmLiouvilleNodal.NodalKernel
public import PaperLib.MeasureTheory.Function.LpSmooth
public import Papers.arxiv_2505_19129.Basic

import PaperLib.Analysis.ODE.SturmLiouvilleNodal.NodeDerivative
import PaperLib.Analysis.ODE.SturmLiouvilleNodal.WeakContinuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2505_19129.EllipticCase
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Verified Counterexamples and Sharpness Witnesses for `arXiv:2505.19129`

Machine-checked Lean counterexamples refuting each documented mathematical omission, domain issue,
sign discrepancy, and formula discrepancy in Y. He, M. Wu, Y. Xia, and M. Zhang, *A novel and
application-oriented inverse nodal problem for Sturm-Liouville operators* (`INP20250626.tex`,
arXiv v2), together with the threshold sharpness refutation of monotonicity of `lowerNodalV p (-1)`
for `1 < p < 3 / 2`:

1. **Section 2.1 (Theorem 2.2) & Section 2.2 (Theorem 2.3)**: nonexistence of any optimal nodal
   potential whenever `T_* ∉ Ioo 0 1` (with concrete endpoint witnesses `T_* = 0` and `T_* = 1`),
   and nonexistence of a nonzero Lagrange multiplier `c ≠ 0` at the trivial node `T_* = 1 / 2`,
   `q₀ = 0` where `q_hat = q₀`.
2. **Section 3.2 (Theorem 3.2)**: omission of the hypothesis that `q₀` is almost everywhere constant
   breaks Theorem 3.2 in two ways: (a) a non-constant `q₀` with `T_{1,2}(q₀) = 1 / 4 ∈ (0, 1 / 2)`
   attains `q_hat = q₀` with no nonzero multiplier, and (b) even when `T_{1,2}(q₀) ≠ T_*` (so
   `q_hat ≠ q₀` and a nonzero multiplier exists), perturbing a non-constant `q₀` with
   `T_{1,2}(q₀) = 1 / 4` slightly upward in the `ODE.slNodeGradKernel` direction yields
   `T_* ∈ (0, 1 / 2)` and an optimal potential `q_hat ≠ q₀` whose Lagrange multiplier satisfies
   `c > 0` (`sign c = +1 ≠ -1`).
3. **Section 3.2 (Remark 3.3)**: at `T_* = 1 / 2` for the nonzero constant target
   `q₀ = Lp.const 2 _ 1`, the unique optimal potential is `q_hat = q₀ ≠ 0`, not `0`.
4. **Section 3.3 (Theorem 3.7) & Section 3.4**: the mismatch function `G` cannot be evaluated over
   all `μ ∈ ℝ⁺` (explicit low and high spectral parameters `μ = π²` and `μ = 20 * π²` lie outside
   `nodalSpectralWindow 1 2 (1 / 4)` and map outside the admissible parameter domains), `G` is
   strictly increasing rather than decreasing when `1 / 2 < T_* < 1` (`T_* = 3 / 4`), and the
   product-rule minus sign in the proof of Theorem 3.7 fails at `p = 2, α = 1`.
5. **Section 3.4**: concrete refutations of all six unrepaired `p = 2, i = 1, m = 2` elliptic
   integral formulas for `lowerNodalU`, `upperNodalU`, `lowerNodalV`, and `upperNodalV`.
6. **Section 3.3 (Theorem 3.7) & Section 4 Monotonicity Threshold Sharpness (`1 < p < 3 / 2`)**:
   refutation of `MonotoneOn (lowerNodalV p (-1)) (Ioi 0)` for every `p ∈ (1, 3 / 2)`, with
   concrete witness `p = 5 / 4`.

## Main declarations

* `not_exists_isOptimalNodalPotential_of_notMem_Ioo`, `not_exists_isOptimalNodalPotential_zero`,
  `not_exists_isOptimalNodalPotential_one`, `not_exists_nonzero_multiplier_at_trivial_node`.
* `counterexample_ep_sign_nonconstant_trivial`,
  `counterexample_ep_sign_nonconstant_pos_multiplier`.
* `counterexample_remark_nonzero_const_target`.
* `counterexample_spectral_domain_low`, `counterexample_spectral_domain_high`,
  `counterexample_mismatchG_not_strictAnti_of_half_lt`, `counterexample_product_rule_sign_typo`.
* `counterexample_lowerNodalU_two_neg_one_unrepaired`,
  `counterexample_upperNodalU_two_neg_one_unrepaired`,
  `counterexample_lowerNodalU_two_one_unrepaired`,
  `counterexample_upperNodalU_two_one_unrepaired`,
  `counterexample_lowerNodalV_two_one_negated`, `counterexample_upperNodalV_two_one_negated`.
* `not_monotoneOn_lowerNodalV_neg_one_of_lt_three_halves`,
  `not_monotoneOn_lowerNodalV_five_quarters_neg_one`.

## Source correspondence

Corresponds directly to `INP20250626.tex` (arXiv v2), as detailed in `README.md`:
* Section 2.1 (Theorem 2.2) & Section 2.2 (Theorem 2.3):
  `not_exists_isOptimalNodalPotential_of_notMem_Ioo`, `not_exists_isOptimalNodalPotential_zero`,
  `not_exists_isOptimalNodalPotential_one`, `not_exists_nonzero_multiplier_at_trivial_node`.
* Section 3.2 (Theorem 3.2): `counterexample_ep_sign_nonconstant_trivial`,
  `counterexample_ep_sign_nonconstant_pos_multiplier`.
* Section 3.2 (Remark 3.3): `counterexample_remark_nonzero_const_target`.
* Section 3.3 (Theorem 3.7) & Section 3.4: `counterexample_spectral_domain_low`,
  `counterexample_spectral_domain_high`, `counterexample_mismatchG_not_strictAnti_of_half_lt`,
  `counterexample_product_rule_sign_typo`.
* Section 3.4: `counterexample_lowerNodalU_two_neg_one_unrepaired`,
  `counterexample_upperNodalU_two_neg_one_unrepaired`,
  `counterexample_lowerNodalU_two_one_unrepaired`,
  `counterexample_upperNodalU_two_one_unrepaired`,
  `counterexample_lowerNodalV_two_one_negated`, `counterexample_upperNodalV_two_one_negated`.
* Section 3.3 (Theorem 3.7) & Section 4 (`p > 3 / 2` monotonicity threshold):
  `not_monotoneOn_lowerNodalV_neg_one_of_lt_three_halves`,
  `not_monotoneOn_lowerNodalV_five_quarters_neg_one`.
-/

public section

open Filter Function MeasureTheory ODE Set
open scoped ENNReal Topology

namespace Papers.«arxiv_2505_19129»

/-! ### 1. Erratum 1: Boundary Nonexistence and Degenerate Multiplier at Trivial Nodes -/

section Erratum1

private lemma not_ae_eq_zero_mul_slNodeGradKernel {p : ℝ≥0∞} [Fact (1 ≤ p)] {i m : ℕ}
    (hi : 1 ≤ i) (him : i < m) (u : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) {c : ℝ}
    (hc : c ≠ 0) :
    ¬ ((fun _ : ℝ ↦ (0 : ℝ)) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
        fun x ↦ c * slNodeGradKernel u 0 1 i m x) := by
  intro hae
  have hzero : slNodeFDeriv p 0 1 i m u = 0 := by
    ext h
    have hmul : c * slNodeFDeriv p 0 1 i m u h = 0 := by
      rw [slNodeFDeriv_apply, ← integral_const_mul]
      have hae_h : (fun x ↦ c * (slNodeGradKernel u 0 1 i m x * h x)) =ᵐ[volume.restrict (Icc 0 1)]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [hae] with x hx
        rw [← mul_assoc, ← hx, zero_mul]
      rw [integral_congr_ae hae_h, integral_zero]
    exact (mul_eq_zero.mp hmul).resolve_left hc
  exact slNodeFDeriv_ne_zero p zero_lt_one hi him u hzero

/-- Boundary nonexistence of optimal nodal potentials: whenever `1 ≤ p`, `1 ≤ i < m`, and
`T_star ∉ Ioo 0 1`, the feasible nodal set is empty and no optimal nodal potential exists for any
target `q₀ ∈ Lp ℝ p (volume.restrict (Icc 0 1))`. -/
theorem not_exists_isOptimalNodalPotential_of_notMem_Ioo {p : ℝ≥0∞} [Fact (1 ≤ p)] {i m : ℕ}
    {T_star : ℝ} (hi : 1 ≤ i) (him : i < m) (hT : T_star ∉ Ioo (0 : ℝ) 1)
    (q₀ : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) :
    ¬ ∃ q_hat, IsOptimalNodalPotential p i m T_star q₀ q_hat := by
  rintro ⟨q_hat, hopt⟩
  exact hT (mem_Ioo_of_mem_nodalConstraintSet hi him hopt.mem_nodalConstraintSet)

/-- Nonexistence of an optimal nodal potential at the left endpoint `T_star = 0` (`p = 2, i = 1,
m = 2, q₀ = 0`). -/
theorem not_exists_isOptimalNodalPotential_zero :
    ¬ ∃ q_hat, IsOptimalNodalPotential 2 1 2 0 0 q_hat :=
  not_exists_isOptimalNodalPotential_of_notMem_Ioo le_rfl one_lt_two (by norm_num) 0

/-- Nonexistence of an optimal nodal potential at the right endpoint `T_star = 1` (`p = 2, i = 1,
m = 2, q₀ = 0`). -/
theorem not_exists_isOptimalNodalPotential_one :
    ¬ ∃ q_hat, IsOptimalNodalPotential 2 1 2 1 0 q_hat :=
  not_exists_isOptimalNodalPotential_of_notMem_Ioo le_rfl one_lt_two (by norm_num) 0

/-- Degenerate Lagrange multiplier at a trivial feasible target: at `p = 2, i = 1, m = 2,
T_star = 1 / 2, q₀ = 0`, the potential `0` is optimal, yet no nonzero scalar `c ≠ 0` satisfies
either the normalized Euler–Lagrange relation or `Real.lpDualPower 2 (0 - 0) =ᵐ c * K(0)`. -/
theorem not_exists_nonzero_multiplier_at_trivial_node :
    let μ₀ := volume.restrict (Icc (0 : ℝ) 1)
    let q₀ : Lp ℝ 2 μ₀ := 0
    IsOptimalNodalPotential 2 1 2 (1 / 2) q₀ q₀ ∧
      (¬ ∃ c : ℝ, c ≠ 0 ∧
        (fun x ↦ ‖q₀ - q₀‖ ^ (1 - (2 : ℝ)) * Real.lpDualPower 2 (q₀ x - q₀ x)) =ᵐ[μ₀]
          fun x ↦ c * slNodeGradKernel q₀ 0 1 1 2 x) ∧
      (¬ ∃ c : ℝ, c ≠ 0 ∧
        (fun x ↦ Real.lpDualPower 2 (q₀ x - q₀ x)) =ᵐ[μ₀]
          fun x ↦ c * slNodeGradKernel q₀ 0 1 1 2 x) := by
  intro μ₀ q₀
  refine ⟨isOptimalNodalPotential_two_one_two_half_zero, ?_, ?_⟩
  · rintro ⟨c, hc, hae⟩
    refine not_ae_eq_zero_mul_slNodeGradKernel le_rfl one_lt_two q₀ hc ?_
    simpa only [sub_self, Real.lpDualPower_zero, mul_zero] using hae
  · rintro ⟨c, hc, hae⟩
    refine not_ae_eq_zero_mul_slNodeGradKernel le_rfl one_lt_two q₀ hc ?_
    simpa only [sub_self, Real.lpDualPower_zero] using hae

end Erratum1

/-! ### 2. Erratum 2: Failure of Theorem `\label{ep_sign}` for Non-Constant `q₀` -/

section Erratum2

private lemma not_ae_const_of_slDirichletNode_eq_quarter
    {q₀ : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))}
    (hq₀ : slDirichletNode q₀ 0 1 1 2 = 1 / 4) :
    ¬ ∃ c₀ : ℝ, q₀ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ c₀ := by
  rintro ⟨c₀, hc₀⟩
  have hhalf := slDirichletNode_eq_div_of_ae_eq_const le_rfl one_lt_two hc₀
  norm_num at hhalf
  linarith

/-- Trivial non-constant target counterexample to negative multiplier sign below `1 / 2`: there
exists a non-constant `q₀ ∈ Lp ℝ 2 (volume.restrict (Icc 0 1))` with `T_star = 1 / 4 ∈ (0, 1 / 2)`
for which `q_hat = q₀` is optimal and no nonzero Lagrange multiplier exists. -/
theorem counterexample_ep_sign_nonconstant_trivial :
    let μ₀ := volume.restrict (Icc (0 : ℝ) 1)
    ∃ q₀ : Lp ℝ 2 μ₀,
      (¬ ∃ c₀ : ℝ, q₀ =ᵐ[μ₀] fun _ ↦ c₀) ∧
      (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) ∧
      IsOptimalNodalPotential 2 1 2 (1 / 4) q₀ q₀ ∧
      ¬ ∃ c : ℝ, c ≠ 0 ∧
        (fun x ↦ ‖q₀ - q₀‖ ^ (1 - (2 : ℝ)) * Real.lpDualPower 2 (q₀ x - q₀ x)) =ᵐ[μ₀]
          fun x ↦ c * slNodeGradKernel q₀ 0 1 1 2 x := by
  intro μ₀
  obtain ⟨q₀, hq₀⟩ := nodalConstraintSet_nonempty 2 le_rfl one_lt_two
    (by norm_num : (1 / 4 : ℝ) ∈ Ioo 0 1)
  rw [mem_nodalConstraintSet_iff] at hq₀
  refine ⟨q₀, not_ae_const_of_slDirichletNode_eq_quarter hq₀, by norm_num,
    isOptimalNodalPotential_self hq₀, ?_⟩
  rintro ⟨c, hc, hae⟩
  refine not_ae_eq_zero_mul_slNodeGradKernel le_rfl one_lt_two q₀ hc ?_
  simpa only [sub_self, Real.lpDualPower_zero, mul_zero] using hae

private lemma tendsto_toLp_of_tendstoUniformlyOn_Icc_zero_one {ι : Type*} {l : Filter ι}
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ}
    (hF_mem : ∀ i, MemLp (F i) 2 (volume.restrict (Icc (0 : ℝ) 1)))
    (hf_mem : MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)))
    (hunif : TendstoUniformlyOn F f l (Icc (0 : ℝ) 1)) :
    Tendsto (fun i ↦ (hF_mem i).toLp (F i)) l (𝓝 (hf_mem.toLp f)) := by
  let μ₀ := volume.restrict (Icc (0 : ℝ) 1)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif) (ε / 2) (half_pos hε)] with i hi
  rw [dist_eq_norm]
  have hdiff_mem : MemLp (fun x ↦ F i x - f x) 2 μ₀ := (hF_mem i).sub hf_mem
  have hsub_ae : (((hF_mem i).toLp (F i) - hf_mem.toLp f : Lp ℝ 2 μ₀) : ℝ → ℝ) =ᵐ[μ₀]
      fun x ↦ F i x - f x := by
    filter_upwards [Lp.coeFn_sub ((hF_mem i).toLp (F i)) (hf_mem.toLp f),
      (hF_mem i).coeFn_toLp, hf_mem.coeFn_toLp] with x hsub hFi hf
    rw [hsub, Pi.sub_apply, hFi, hf]
  have hnorm_sq : ‖(hF_mem i).toLp (F i) - hf_mem.toLp f‖ ^ 2 ≤ (ε / 2) ^ 2 := by
    have hrpow :=
      (Lp.integral_norm_rpow_eq_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
        ((hF_mem i).toLp (F i) - hf_mem.toLp f)).symm
    rw [ENNReal.toReal_ofNat, Real.rpow_two] at hrpow
    rw [hrpow]
    have hcongr : (fun x ↦ ‖((hF_mem i).toLp (F i) - hf_mem.toLp f) x‖ ^ (2 : ℝ)) =ᵐ[μ₀]
        fun x ↦ (F i x - f x) ^ 2 := by
      filter_upwards [hsub_ae] with x hx
      rw [hx, Real.norm_eq_abs, Real.rpow_two, sq_abs]
    rw [integral_congr_ae hcongr]
    have hint : Integrable (fun x ↦ (F i x - f x) ^ 2) μ₀ := by
      have h := hdiff_mem.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
      simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs] using h
    calc ∫ x, (F i x - f x) ^ 2 ∂μ₀
        ≤ ∫ _ : ℝ, (ε / 2) ^ 2 ∂μ₀ := by
          refine integral_mono_ae hint (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
          have hlt : |F i x - f x| < ε / 2 := by
            simpa only [Real.dist_eq, abs_sub_comm] using hi x hx
          rw [← sq_abs (F i x - f x)]
          exact sq_le_sq' (by linarith [abs_nonneg (F i x - f x)]) hlt.le
      _ = (ε / 2) ^ 2 := by
          simp [μ₀, Real.volume_real_Icc_of_le zero_le_one]
  nlinarith [norm_nonneg ((hF_mem i).toLp (F i) - hf_mem.toLp f)]

private lemma exists_ray_optimal_asymptotics
    {q₀ : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))}
    (hq₀ : slDirichletNode q₀ 0 1 1 2 = 1 / 4) :
    let μ₀ := volume.restrict (Icc (0 : ℝ) 1)
    let K_lp : Lp ℝ 2 μ₀ → Lp ℝ 2 μ₀ := fun u ↦
      (memLp_slNodeGradKernel (lpIntegrableOn u) 2).toLp (slNodeGradKernel u 0 1 1 2)
    0 < ‖K_lp q₀‖ ∧
    ∃ (q_hat : Lp ℝ 2 μ₀) (T_star : ℝ),
      T_star ∈ Ioo (1 / 4 : ℝ) (1 / 2) ∧
      IsOptimalNodalPotential 2 1 2 T_star q₀ q_hat ∧
      ‖K_lp q_hat‖ ≤ 2 * ‖K_lp q₀‖ ∧
      ‖K_lp q₀‖ ^ 2 / 2 ≤ slNodeFDeriv 2 0 1 1 2 q₀ (K_lp q_hat) ∧
      |slDirichletNode q_hat 0 1 1 2 - slDirichletNode q₀ 0 1 1 2 -
          slNodeFDeriv 2 0 1 1 2 q₀ (q_hat - q₀)| ≤
        (‖K_lp q₀‖ / 8) * ‖q_hat - q₀‖ := by
  intro μ₀ K_lp
  have h2_gt : (1 : ℝ≥0∞) < 2 := by norm_num
  have h2_top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  let F : Lp ℝ 2 μ₀ → ℝ := fun u ↦ slDirichletNode u 0 1 1 2
  let F' : Lp ℝ 2 μ₀ → StrongDual ℝ (Lp ℝ 2 μ₀) := slNodeFDeriv 2 0 1 1 2
  let K : Lp ℝ 2 μ₀ → ℝ → ℝ := fun u ↦ slNodeGradKernel u 0 1 1 2
  have hK_mem : ∀ u : Lp ℝ 2 μ₀, MemLp (K u) 2 μ₀ := fun u ↦
    memLp_slNodeGradKernel (lpIntegrableOn u) 2
  have hK₀_pair : F' q₀ (K_lp q₀) = ‖K_lp q₀‖ ^ 2 := by
    rw [slNodeFDeriv_apply]
    have hrpow :=
      (Lp.integral_norm_rpow_eq_norm_rpow two_ne_zero h2_top (K_lp q₀)).symm
    rw [ENNReal.toReal_ofNat, Real.rpow_two] at hrpow
    rw [hrpow]
    refine integral_congr_ae ?_
    filter_upwards [(hK_mem q₀).coeFn_toLp] with x hx
    rw [hx, Real.norm_eq_abs, Real.rpow_two, sq_abs, sq]
  have hK₀_norm_pos : 0 < ‖K_lp q₀‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hK0_ae : K q₀ =ᵐ[μ₀] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(hK_mem q₀).coeFn_toLp, Lp.coeFn_zero ℝ 2 μ₀] with x hx h0x
      change (K_lp q₀ : ℝ → ℝ) x = K q₀ x at hx
      rw [← hx, h0, h0x]
      rfl
    have hF'0 : F' q₀ = 0 := by
      ext h
      rw [slNodeFDeriv_apply, zero_apply]
      have hae : (fun x ↦ K q₀ x * h x) =ᵐ[μ₀] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hK0_ae] with x hx
        rw [hx, zero_mul]
      rw [integral_congr_ae hae, integral_zero]
    exact slNodeFDeriv_ne_zero 2 zero_lt_one le_rfl one_lt_two q₀ hF'0
  have hK₀_pair_pos : 0 < F' q₀ (K_lp q₀) := by
    rw [hK₀_pair]
    exact sq_pos_of_pos hK₀_norm_pos
  let γ : ℝ → Lp ℝ 2 μ₀ := fun t ↦ q₀ + t • K_lp q₀
  have hγ_deriv : HasDerivAt γ (K_lp q₀) 0 := by
    have hsmul : HasDerivAt (fun t : ℝ ↦ t • K_lp q₀) ((1 : ℝ) • K_lp q₀) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const (K_lp q₀)
    simpa only [one_smul] using hsmul.const_add q₀
  have hF_deriv_γ0 : HasFDerivAt F (F' q₀) (γ 0) := by
    simpa only [γ, zero_smul, add_zero] using
      hasFDerivAt_slDirichletNode_lp 2 zero_lt_one le_rfl one_lt_two q₀
  have hFγ_deriv : HasDerivAt (F ∘ γ) (F' q₀ (K_lp q₀)) 0 :=
    hF_deriv_γ0.comp_hasDerivAt 0 hγ_deriv
  have hslope : Tendsto (fun t : ℝ ↦ (F (γ t) - F q₀) / t) (𝓝[>] 0) (𝓝 (F' q₀ (K_lp q₀))) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp hFγ_deriv).mono_left
      (nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt (mem_Ioi.mp ht)))
    simpa [Function.comp_apply, γ, smul_eq_mul, div_eq_inv_mul] using h
  have hFγ_cont : Tendsto (fun t : ℝ ↦ F (γ t)) (𝓝[>] 0) (𝓝 (1 / 4)) := by
    have h : Tendsto (fun t : ℝ ↦ F (γ t)) (𝓝[>] 0) (𝓝 (F (γ 0))) :=
      hFγ_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h0 : F (γ 0) = 1 / 4 := by
      simp only [γ, zero_smul, add_zero, F]
      exact hq₀
    rwa [h0] at h
  have hT_gt : ∀ᶠ t : ℝ in 𝓝[>] 0, (1 / 4 : ℝ) < F (γ t) := by
    filter_upwards [self_mem_nhdsWithin, hslope.eventually (lt_mem_nhds hK₀_pair_pos)] with t ht hst
    have hmul : 0 < ((F (γ t) - F q₀) / t) * t := mul_pos hst (mem_Ioi.mp ht)
    rw [div_mul_cancel₀ _ (mem_Ioi.mp ht).ne'] at hmul
    change (1 / 4 : ℝ) < F (γ t)
    linarith [show F q₀ = 1 / 4 from hq₀]
  have hT_lt : ∀ᶠ t : ℝ in 𝓝[>] 0, F (γ t) < 1 / 2 :=
    hFγ_cont.eventually (gt_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2))
  classical
  let q_opt : ℝ → Lp ℝ 2 μ₀ := fun t ↦
    if h : F (γ t) ∈ Ioo (0 : ℝ) 1 then
      (exists_isMinOn_norm_sub_slDirichletNode_eq h2_gt h2_top zero_lt_one le_rfl one_lt_two
        h q₀).choose
    else q₀
  have hq_opt_prop : ∀ t : ℝ, F (γ t) ∈ Ioo (0 : ℝ) 1 →
      IsOptimalNodalPotential 2 1 2 (F (γ t)) q₀ (q_opt t) ∧
        ‖q_opt t - q₀‖ ≤ |t| * ‖K_lp q₀‖ := by
    intro t ht
    have hspec :=
      (exists_isMinOn_norm_sub_slDirichletNode_eq h2_gt h2_top zero_lt_one le_rfl one_lt_two
        ht q₀).choose_spec
    have hqeq : q_opt t =
        (exists_isMinOn_norm_sub_slDirichletNode_eq h2_gt h2_top zero_lt_one le_rfl one_lt_two
          ht q₀).choose := dite_eq_left ht
    rw [hqeq]
    have hopt : IsOptimalNodalPotential 2 1 2 (F (γ t)) q₀
        (exists_isMinOn_norm_sub_slDirichletNode_eq h2_gt h2_top zero_lt_one le_rfl one_lt_two
          ht q₀).choose := ⟨hspec.1, hspec.2⟩
    refine ⟨hopt, ?_⟩
    have hle := hopt.norm_sub_le (q := γ t) rfl
    have hnorm_γ : ‖γ t - q₀‖ = |t| * ‖K_lp q₀‖ := by
      rw [show γ t - q₀ = t • K_lp q₀ by dsimp [γ]; abel, norm_smul, Real.norm_eq_abs]
    rwa [hnorm_γ] at hle
  have hq_opt_tend : Tendsto q_opt (𝓝[>] 0) (𝓝 q₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound_tend : Tendsto (fun t : ℝ ↦ |t| * ‖K_lp q₀‖) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ |t| * ‖K_lp q₀‖) :=
        continuous_abs.mul continuous_const
      have h : Tendsto (fun t : ℝ ↦ |t| * ‖K_lp q₀‖) (𝓝[>] 0) (𝓝 (|(0 : ℝ)| * ‖K_lp q₀‖)) :=
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using h
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_tend
    filter_upwards [hT_gt, hT_lt] with t hgt hlt
    exact (hq_opt_prop t ⟨by linarith, by linarith⟩).2
  have hK_unif : TendstoUniformlyOn (fun t ↦ K (q_opt t)) (K q₀) (𝓝[>] 0) (Icc (0 : ℝ) 1) := by
    have hl1_tend : Tendsto (fun t ↦ lpToL1CLM 2 0 1 (q_opt t)) (𝓝[>] 0)
        (𝓝 (lpToL1CLM 2 0 1 q₀)) :=
      ((lpToL1CLM 2 0 1).continuous.tendsto q₀).comp hq_opt_tend
    have hunif0 := tendstoUniformlyOn_slNodeGradKernel_l1 zero_lt_one le_rfl one_lt_two
      (lpToL1CLM 2 0 1 q₀)
    rw [Metric.tendstoUniformlyOn_iff] at hunif0 ⊢
    intro ε hε
    filter_upwards [hl1_tend.eventually (hunif0 ε hε)] with t ht x hx
    have h1 := eqOn_slNodeGradKernel_of_ae_eq (i := 1) (m := 2) zero_le_one
      (lpIntegrableOn (lpToL1CLM 2 0 1 q₀)) (coeFn_lpToL1CLM 2 0 1 q₀) hx
    have h2 := eqOn_slNodeGradKernel_of_ae_eq (i := 1) (m := 2) zero_le_one
      (lpIntegrableOn (lpToL1CLM 2 0 1 (q_opt t))) (coeFn_lpToL1CLM 2 0 1 (q_opt t)) hx
    simpa only [K, h1, h2] using ht x hx
  have hK_lp_tend : Tendsto (fun t ↦ K_lp (q_opt t)) (𝓝[>] 0) (𝓝 (K_lp q₀)) :=
    tendsto_toLp_of_tendstoUniformlyOn_Icc_zero_one (fun t ↦ hK_mem (q_opt t)) (hK_mem q₀) hK_unif
  have hK_norm_le : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖K_lp (q_opt t)‖ ≤ 2 * ‖K_lp q₀‖ := by
    filter_upwards [(continuous_norm.continuousAt.tendsto.comp hK_lp_tend).eventually
      (gt_mem_nhds (by linarith : ‖K_lp q₀‖ < 2 * ‖K_lp q₀‖))] with t ht
    exact ht.le
  have hF'K_ge : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖K_lp q₀‖ ^ 2 / 2 ≤ F' q₀ (K_lp (q_opt t)) := by
    have hlim : Tendsto (fun t ↦ F' q₀ (K_lp (q_opt t))) (𝓝[>] 0) (𝓝 (‖K_lp q₀‖ ^ 2)) := by
      have h : Tendsto (fun t ↦ F' q₀ (K_lp (q_opt t))) (𝓝[>] 0) (𝓝 (F' q₀ (K_lp q₀))) :=
        ((F' q₀).continuous.tendsto (K_lp q₀)).comp hK_lp_tend
      rwa [hK₀_pair] at h
    filter_upwards [hlim.eventually
      (lt_mem_nhds (by nlinarith [hK₀_norm_pos] : ‖K_lp q₀‖ ^ 2 / 2 < ‖K_lp q₀‖ ^ 2))] with t ht
    exact ht.le
  have hF_rem : ∀ᶠ t : ℝ in 𝓝[>] 0,
      |F (q_opt t) - F q₀ - F' q₀ (q_opt t - q₀)| ≤ (‖K_lp q₀‖ / 8) * ‖q_opt t - q₀‖ := by
    have hlittle :=
      ((hasFDerivAt_slDirichletNode_lp 2 zero_lt_one le_rfl one_lt_two q₀).isLittleO.bound
        (by positivity : 0 < ‖K_lp q₀‖ / 8))
    filter_upwards [hq_opt_tend.eventually hlittle] with t ht
    simpa only [F, F', Real.norm_eq_abs] using ht
  obtain ⟨t, hgt, hlt, hKnorm, hF'K, hrem⟩ :=
    (hT_gt.and (hT_lt.and (hK_norm_le.and (hF'K_ge.and hF_rem)))).exists
  exact ⟨hK₀_norm_pos, q_opt t, F (γ t), ⟨hgt, hlt⟩,
    (hq_opt_prop t ⟨by linarith, by linarith⟩).1, hKnorm, hF'K, hrem⟩

private lemma multiplier_pos_of_ray_asymptotics
    {q₀ q_hat : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))} {T_star c : ℝ}
    (hq₀ : slDirichletNode q₀ 0 1 1 2 = 1 / 4)
    (hT_gt : (1 / 4 : ℝ) < T_star)
    (hopt : IsOptimalNodalPotential 2 1 2 T_star q₀ q_hat)
    (hnorm_pos : 0 < ‖q_hat - q₀‖) (hc_ne : c ≠ 0)
    (hae_dual :
      (fun x ↦ ‖q_hat - q₀‖ ^ (1 - (2 : ℝ)) * Real.lpDualPower 2 (q_hat x - q₀ x))
        =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun x ↦ c * slNodeGradKernel q_hat 0 1 1 2 x)
    (hK₀_norm_pos : 0 < ‖(memLp_slNodeGradKernel (lpIntegrableOn q₀) 2).toLp
      (slNodeGradKernel q₀ 0 1 1 2)‖)
    (hKnorm : ‖(memLp_slNodeGradKernel (lpIntegrableOn q_hat) 2).toLp
        (slNodeGradKernel q_hat 0 1 1 2)‖ ≤
      2 * ‖(memLp_slNodeGradKernel (lpIntegrableOn q₀) 2).toLp (slNodeGradKernel q₀ 0 1 1 2)‖)
    (hF'K : ‖(memLp_slNodeGradKernel (lpIntegrableOn q₀) 2).toLp
        (slNodeGradKernel q₀ 0 1 1 2)‖ ^ 2 / 2 ≤
      slNodeFDeriv 2 0 1 1 2 q₀
        ((memLp_slNodeGradKernel (lpIntegrableOn q_hat) 2).toLp
          (slNodeGradKernel q_hat 0 1 1 2)))
    (hrem : |slDirichletNode q_hat 0 1 1 2 - slDirichletNode q₀ 0 1 1 2 -
        slNodeFDeriv 2 0 1 1 2 q₀ (q_hat - q₀)| ≤
      (‖(memLp_slNodeGradKernel (lpIntegrableOn q₀) 2).toLp
          (slNodeGradKernel q₀ 0 1 1 2)‖ / 8) * ‖q_hat - q₀‖) :
    0 < c := by
  let μ₀ := volume.restrict (Icc (0 : ℝ) 1)
  let K_lp : Lp ℝ 2 μ₀ → Lp ℝ 2 μ₀ := fun u ↦
    (memLp_slNodeGradKernel (lpIntegrableOn u) 2).toLp (slNodeGradKernel u 0 1 1 2)
  by_contra hle
  have hc_neg : c < 0 := lt_of_le_of_ne (not_lt.mp hle) hc_ne
  have hvec_eq : q_hat - q₀ = (‖q_hat - q₀‖ * c) • K_lp q_hat := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub q_hat q₀, hae_dual,
      Lp.coeFn_smul (‖q_hat - q₀‖ * c) (K_lp q_hat),
      (memLp_slNodeGradKernel (lpIntegrableOn q_hat) 2).coeFn_toLp] with x hsub hdual hsmul hKx
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hKx]
    have hpow : ‖q_hat - q₀‖ ^ (1 - (2 : ℝ)) = ‖q_hat - q₀‖⁻¹ := by
      rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    rw [hpow, Real.lpDualPower_two] at hdual
    have hmul := congrArg (‖q_hat - q₀‖ * ·) hdual
    rw [← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul] at hmul
    linarith
  have hnorm_eq : |c| * ‖K_lp q_hat‖ = 1 := by
    have hn := congrArg (fun u : Lp ℝ 2 μ₀ ↦ ‖u‖) hvec_eq
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hnorm_pos, mul_assoc] at hn
    have hmul : ‖q_hat - q₀‖ * (|c| * ‖K_lp q_hat‖) = ‖q_hat - q₀‖ * 1 := by linarith
    exact mul_left_cancel₀ hnorm_pos.ne' hmul
  have hKnorm_pos : 0 < ‖K_lp q_hat‖ := by
    by_contra h0
    have h0' : ‖K_lp q_hat‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
    rw [h0', mul_zero] at hnorm_eq
    norm_num at hnorm_eq
  have habs_c_ge : (2 * ‖K_lp q₀‖)⁻¹ ≤ |c| := by
    have hinv : |c| = ‖K_lp q_hat‖⁻¹ := eq_inv_of_mul_eq_one_left hnorm_eq
    rw [hinv]
    exact inv_anti₀ hKnorm_pos hKnorm
  have hprod_ge : ‖K_lp q₀‖ / 4 ≤ |c| * slNodeFDeriv 2 0 1 1 2 q₀ (K_lp q_hat) := by
    calc ‖K_lp q₀‖ / 4
        = (2 * ‖K_lp q₀‖)⁻¹ * (‖K_lp q₀‖ ^ 2 / 2) := by
          field_simp [hK₀_norm_pos.ne']
          ring
      _ ≤ |c| * slNodeFDeriv 2 0 1 1 2 q₀ (K_lp q_hat) :=
          mul_le_mul habs_c_ge hF'K (by positivity) (abs_nonneg c)
  have hderiv_eq : slNodeFDeriv 2 0 1 1 2 q₀ (q_hat - q₀) =
      -(‖q_hat - q₀‖ * (|c| * slNodeFDeriv 2 0 1 1 2 q₀ (K_lp q_hat))) := by
    conv_lhs => rw [hvec_eq]
    rw [map_smul, smul_eq_mul, abs_of_neg hc_neg]
    ring
  have hderiv_le : slNodeFDeriv 2 0 1 1 2 q₀ (q_hat - q₀) ≤ -(‖K_lp q₀‖ / 4) * ‖q_hat - q₀‖ := by
    rw [hderiv_eq]
    nlinarith
  have hF_pos : 0 < slDirichletNode q_hat 0 1 1 2 - slDirichletNode q₀ 0 1 1 2 := by
    rw [hopt.node_eq, hq₀]
    linarith
  have hrem_upper : slDirichletNode q_hat 0 1 1 2 - slDirichletNode q₀ 0 1 1 2 ≤
      slNodeFDeriv 2 0 1 1 2 q₀ (q_hat - q₀) + (‖K_lp q₀‖ / 8) * ‖q_hat - q₀‖ := by
    linarith [(abs_le.mp hrem).2]
  nlinarith

/-- Non-trivial sign-reversal counterexample for non-constant targets below `1 / 2`: there exist
a non-constant `q₀ ∈ Lp ℝ 2 (volume.restrict (Icc 0 1))`, a node `T_star ∈ Ioo 0 (1 / 2)` with
`slDirichletNode q₀ 0 1 1 2 ≠ T_star`, and an optimal nodal potential `q_hat ≠ q₀` whose Lagrange
multiplier `c` is strictly positive (`0 < c`). -/
theorem counterexample_ep_sign_nonconstant_pos_multiplier :
    let μ₀ := volume.restrict (Icc (0 : ℝ) 1)
    ∃ (q₀ q_hat : Lp ℝ 2 μ₀) (T_star : ℝ),
      (¬ ∃ c₀ : ℝ, q₀ =ᵐ[μ₀] fun _ ↦ c₀) ∧
      T_star ∈ Ioo (0 : ℝ) (1 / 2) ∧
      slDirichletNode q₀ 0 1 1 2 ≠ T_star ∧
      IsOptimalNodalPotential 2 1 2 T_star q₀ q_hat ∧
      q_hat ≠ q₀ ∧
      ∃ c : ℝ, 0 < c ∧
        (fun x ↦ ‖q_hat - q₀‖ ^ (1 - (2 : ℝ)) * Real.lpDualPower 2 (q_hat x - q₀ x)) =ᵐ[μ₀]
          fun x ↦ c * slNodeGradKernel q_hat 0 1 1 2 x := by
  intro μ₀
  have h2_gt : (1 : ℝ≥0∞) < 2 := by norm_num
  have h2_top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  obtain ⟨q₀, hq₀⟩ := nodalConstraintSet_nonempty 2 le_rfl one_lt_two
    (by norm_num : (1 / 4 : ℝ) ∈ Ioo 0 1)
  rw [mem_nodalConstraintSet_iff] at hq₀
  obtain ⟨hK₀_norm_pos, q_hat, T_star, ⟨hT_gt, hT_lt⟩, hopt, hKnorm, hF'K, hrem⟩ :=
    exists_ray_optimal_asymptotics hq₀
  have hT_Ioo : T_star ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith, hT_lt⟩
  have hnode_ne : slDirichletNode q₀ 0 1 1 2 ≠ T_star := by
    rw [hq₀]
    linarith
  have hq_ne : q_hat ≠ q₀ := hopt.ne_of_node_ne hnode_ne
  have hnorm_pos : 0 < ‖q_hat - q₀‖ := hopt.norm_sub_pos_of_node_ne hnode_ne
  have hmin : IsMinOn (fun u : Lp ℝ 2 μ₀ ↦ ‖u - q₀‖)
      {u | slDirichletNode u 0 1 1 2 = slDirichletNode q_hat 0 1 1 2} q_hat := by
    have heq : {u : Lp ℝ 2 μ₀ | slDirichletNode u 0 1 1 2 = slDirichletNode q_hat 0 1 1 2} =
        nodalConstraintSet 2 1 2 T_star := by
      ext u
      rw [mem_ofPred_eq, mem_nodalConstraintSet_iff, hopt.node_eq]
    rw [heq]
    exact hopt.isMinOn
  obtain ⟨c, hc_ne, -, hae_dual, -⟩ :=
    MeasureTheory.Lp.exists_multiplier_of_isMinOn_norm_sub (p := 2) (q := 2) h2_gt h2_top hq_ne
      (memLp_slNodeGradKernel (lpIntegrableOn q_hat) 2)
      (fun h ↦ slNodeFDeriv_apply 2 0 1 1 2 q_hat h)
      (hasStrictFDerivAt_slDirichletNode_lp 2 zero_lt_one le_rfl one_lt_two q_hat)
      (slNodeFDeriv_ne_zero 2 zero_lt_one le_rfl one_lt_two q_hat) hmin
  simp only [ENNReal.toReal_ofNat] at hae_dual
  have hc_pos : 0 < c :=
    multiplier_pos_of_ray_asymptotics hq₀ hT_gt hopt hnorm_pos hc_ne hae_dual hK₀_norm_pos
      hKnorm hF'K hrem
  exact ⟨q₀, q_hat, T_star, not_ae_const_of_slDirichletNode_eq_quarter hq₀, hT_Ioo,
    hnode_ne, hopt, hq_ne, c, hc_pos, hae_dual⟩

end Erratum2

/-! ### 3. Erratum 3: Remark 4.3 at `T_* = i / m` for Nonzero Constant Targets -/

section Erratum3

/-- Optimal potential at the free node `T_star = 1 / 2` for a nonzero constant target: for
`q₀ = Lp.const 2 _ 1`, the unique optimal nodal potential is `q₀` itself (so `q₀ ≠ 0` and `0` is
not optimal). -/
theorem counterexample_remark_nonzero_const_target :
    let q₀ : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
      Lp.const 2 (volume.restrict (Icc (0 : ℝ) 1)) 1
    IsOptimalNodalPotential 2 1 2 (1 / 2) q₀ q₀ ∧
      q₀ ≠ 0 ∧
      ¬ IsOptimalNodalPotential 2 1 2 (1 / 2) q₀ 0 := by
  intro q₀
  have hiff : ∀ q_hat, IsOptimalNodalPotential 2 1 2 (1 / 2) q₀ q_hat ↔ q_hat = q₀ := fun q_hat ↦ by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using
      isOptimalNodalPotential_div_const_lp_iff (p := 2) le_rfl one_lt_two (1 : ℝ) (q_hat := q_hat)
  have hq₀_ne : q₀ ≠ 0 := by
    intro h0
    have hae : (fun _ : ℝ ↦ (1 : ℝ)) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Lp.coeFn_const 2 (volume.restrict (Icc (0 : ℝ) 1)) (1 : ℝ),
        Lp.coeFn_zero ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))] with x h1 h2
      change (q₀ : ℝ → ℝ) x = 1 at h1
      rw [← h1, h0, h2]
      rfl
    have hint := integral_congr_ae hae
    simp [Real.volume_real_Icc_of_le zero_le_one] at hint
  refine ⟨(hiff q₀).mpr rfl, hq₀_ne, ?_⟩
  rw [hiff 0]
  exact hq₀_ne.symm

end Erratum3

/-! ### 4. Erratum 4: Spectral Domain, Sign Reversal (`T_* > 1 / 2`), and Product-Rule Typo -/

section Erratum4

/-- Lower spectral-window boundary counterexample: at `p = 2, i = 1, m = 2, T_star = 1 / 4`, the
positive spectral parameter `μ = π² > 0` lies outside `ODE.nodalSpectralWindow 1 2 (1 / 4)` and
sends `ODE.upperNodalTInv 2 (-1)` outside `Ioo 0 1`. -/
theorem counterexample_spectral_domain_low :
    0 < Real.pi ^ 2 ∧
      Real.pi ^ 2 ∉ nodalSpectralWindow 1 2 (1 / 4) ∧
      upperNodalTInv 2 (-1) (Real.sqrt (Real.pi ^ 2) * (1 - 1 / 4) / 2) ∉ Ioo (0 : ℝ) 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨sq_pos_of_pos hpi, not_mem_nodalSpectralWindow_one_two_quarter_pi_sq, ?_⟩
  rw [Real.sqrt_sq hpi.le, upperNodalTInv_neg_one_mem_Ioo_iff one_lt_two (by positivity)]
  linarith

/-- Upper spectral-window boundary counterexample: at `p = 2, i = 1, m = 2, T_star = 1 / 4`, the
positive spectral parameter `μ = 20 * π² > 0` lies outside `ODE.nodalSpectralWindow 1 2 (1 / 4)`
and sends `ODE.lowerNodalTInv 2 (-1)` outside `Ioi 0`. -/
theorem counterexample_spectral_domain_high :
    0 < 20 * Real.pi ^ 2 ∧
      20 * Real.pi ^ 2 ∉ nodalSpectralWindow 1 2 (1 / 4) ∧
      lowerNodalTInv 2 (-1) (Real.sqrt (20 * Real.pi ^ 2) * (1 / 4) / 2) ∉ Ioi (0 : ℝ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_sq : 0 < Real.pi ^ 2 := sq_pos_of_pos hpi
  refine ⟨by positivity, ?_, ?_⟩
  · rw [nodalSpectralWindow_eq_Ioo_of_lt_div le_rfl one_lt_two (by norm_num) (by norm_num), mem_Ioo]
    intro ⟨_, hhi⟩
    norm_num at hhi
    nlinarith
  · rw [mem_Ioi, lowerNodalTInv_neg_one_pos_iff one_lt_two (by positivity)]
    have h4lt : (4 : ℝ) < Real.sqrt 20 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hsq : Real.sqrt (20 * Real.pi ^ 2) = Real.sqrt 20 * Real.pi := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hpi.le]
    rw [hsq]
    nlinarith

/-- Sign reversal of `ODE.nodalMismatchG` above `1 / 2`: for `p = 2, i = 1, m = 2` and
`T_star = 3 / 4 ∈ Ioo (1 / 2) 1`, the mismatch function `ODE.nodalMismatchG 2 1 2 (3 / 4)` has
strictly positive derivative at `4 * π²` and is not strictly decreasing on
`ODE.nodalSpectralWindow 1 2 (3 / 4)`. -/
theorem counterexample_mismatchG_not_strictAnti_of_half_lt :
    (3 / 4 : ℝ) ∈ Ioo (1 / 2) 1 ∧
      0 < deriv (nodalMismatchG 2 1 2 (3 / 4)) (4 * Real.pi ^ 2) ∧
      ¬ StrictAntiOn (nodalMismatchG 2 1 2 (3 / 4)) (nodalSpectralWindow 1 2 (3 / 4)) := by
  refine ⟨by norm_num, deriv_nodalMismatchG_two_three_quarters_pos, fun hanti ↦ ?_⟩
  have hpi_sq : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have h4 : 4 * Real.pi ^ 2 ∈ nodalSpectralWindow 1 2 (3 / 4) :=
    mem_nodalSpectralWindow_one_two_three_quarters
  have h9 : 9 * Real.pi ^ 2 ∈ nodalSpectralWindow 1 2 (3 / 4) := by
    rw [nodalSpectralWindow_eq_Ioo_of_div_lt le_rfl one_lt_two (by norm_num) (by norm_num), mem_Ioo]
    norm_num
    constructor <;> nlinarith
  have hlt : 4 * Real.pi ^ 2 < 9 * Real.pi ^ 2 := by nlinarith
  have hinc := strictMonoOn_nodalMismatchG_two_of_half_lt (by norm_num) (by norm_num) h4 h9 hlt
  have hdec := hanti h4 h9 hlt
  linarith

/-- Product-rule sign refutation for `ODE.lowerNodalV`: at `p = 2, α = 1`, replacing the
product-rule `+` with `-` in `deriv (ODE.lowerNodalV 2 (-1)) 1` yields a strictly different value
because `deriv (ODE.halfWaveMoment 2 2) 1 < 0`. -/
theorem counterexample_product_rule_sign_typo :
    deriv (lowerNodalV 2 (-1)) 1 ≠
      ((2 : ℝ) - 1) * (1 : ℝ) ^ ((2 : ℝ) - 2) * halfWaveMoment 2 2 1 -
        (1 : ℝ) ^ ((2 : ℝ) - 1) * deriv (halfWaveMoment 2 2) 1 := by
  have heq : lowerNodalV 2 (-1) = fun α : ℝ ↦ α ^ ((2 : ℝ) - 1) * halfWaveMoment 2 2 α := by
    ext α
    rw [lowerNodalV_eq_mul_halfWaveMoment, show -(-1 : ℝ) * α = α by ring]
  have hd_pow : HasDerivAt (fun α : ℝ ↦ α ^ ((2 : ℝ) - 1))
      (((2 : ℝ) - 1) * (1 : ℝ) ^ ((2 : ℝ) - 2)) 1 := by
    simpa [show ((2 : ℝ) - 1) - 1 = 2 - 2 by ring] using
      Real.hasDerivAt_rpow_const (p := (2 : ℝ) - 1) (x := (1 : ℝ)) (Or.inl one_ne_zero)
  have hd_M : HasDerivAt (halfWaveMoment 2 2) (deriv (halfWaveMoment 2 2) 1) 1 :=
    (hasDerivAt_halfWaveMoment 2 one_lt_two
      (by norm_num : (-1 : ℝ) < 1)).differentiableAt.hasDerivAt
  have hd_V : deriv (lowerNodalV 2 (-1)) 1 =
      ((2 : ℝ) - 1) * (1 : ℝ) ^ ((2 : ℝ) - 2) * halfWaveMoment 2 2 1 +
        (1 : ℝ) ^ ((2 : ℝ) - 1) * deriv (halfWaveMoment 2 2) 1 := by
    rw [heq]
    exact (hd_pow.mul hd_M).deriv
  have hneg : deriv (halfWaveMoment 2 2) 1 < 0 :=
    deriv_halfWaveMoment_neg 2 one_lt_two (by norm_num : (-1 : ℝ) < 1)
  rw [hd_V]
  intro h
  norm_num at h
  linarith

end Erratum4

/-! ### 5. Erratum 5: Unrepaired `p = 2, i = 1, m = 2` Elliptic Integral Formulas -/

section Erratum5

/-- Refutation of the elliptic expression for `ODE.lowerNodalU 2 (-1)` omitting `Real.sqrt` and
`1 / α ^ 2`, evaluated at `α = 2 > 0`. -/
theorem counterexample_lowerNodalU_two_neg_one_unrepaired :
    lowerNodalU 2 (-1) 2 ≠
      (4 + 2 * (2 : ℝ)) / 3 *
        ((4 + 2) * TauCeti.Real.ellipticKParam (-(2 : ℝ) / (2 + 2)) -
          4 * TauCeti.Real.ellipticEParam (-(2 : ℝ) / (2 + 2))) := by
  have hpos : 0 < lowerNodalU 2 (-1) 2 := by
    rw [lowerNodalU_two_eq_halfWaveMoment, show -(-1 : ℝ) * 2 = 2 by ring]
    exact halfWaveMoment_pos 4 one_lt_two (by norm_num)
  rw [lowerNodalU_two_neg_one (by norm_num) two_ne_zero] at hpos ⊢
  set C : ℝ := (4 + 2) * TauCeti.Real.ellipticKParam (-(2 : ℝ) / (2 + 2)) -
    4 * TauCeti.Real.ellipticEParam (-(2 : ℝ) / (2 + 2))
  have hC_ne : C ≠ 0 := fun hC ↦ by rw [hC, mul_zero] at hpos; exact lt_irrefl 0 hpos
  intro heq
  have hcoeff := mul_right_cancel₀ hC_ne heq
  norm_num at hcoeff
  have hsq : Real.sqrt 8 = 32 := by linarith
  have hsq2 := congrArg (· ^ 2) hsq
  rw [Real.sq_sqrt (by norm_num)] at hsq2
  norm_num at hsq2

/-- Refutation of the elliptic expression for `ODE.upperNodalU 2 (-1)` omitting `1 / β ^ 2`,
evaluated at `β = 1 / 2 ∈ Ioo 0 1`. -/
theorem counterexample_upperNodalU_two_neg_one_unrepaired :
    upperNodalU 2 (-1) (1 / 2) ≠
      Real.sqrt (4 - 2 * (1 / 2 : ℝ)) / 3 *
        ((4 - 1 / 2) * TauCeti.Real.ellipticKParam ((1 / 2 : ℝ) / (2 - 1 / 2)) -
          4 * TauCeti.Real.ellipticEParam ((1 / 2 : ℝ) / (2 - 1 / 2))) := by
  have hpos : 0 < upperNodalU 2 (-1) (1 / 2) := by
    rw [upperNodalU_two_eq_halfWaveMoment, show (-1 : ℝ) * (1 / 2) = -(1 / 2) by ring]
    exact halfWaveMoment_pos 4 one_lt_two (by norm_num)
  rw [upperNodalU_two_neg_one (by norm_num) (by norm_num)] at hpos ⊢
  set C : ℝ := (4 - 1 / 2) * TauCeti.Real.ellipticKParam ((1 / 2 : ℝ) / (2 - 1 / 2)) -
    4 * TauCeti.Real.ellipticEParam ((1 / 2 : ℝ) / (2 - 1 / 2))
  have hC_ne : C ≠ 0 := fun hC ↦ by rw [hC, mul_zero] at hpos; exact lt_irrefl 0 hpos
  intro heq
  have hcoeff := mul_right_cancel₀ hC_ne heq
  norm_num at hcoeff
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Refutation of the elliptic expression for `ODE.lowerNodalU 2 1` omitting `Real.sqrt` and
`1 / α ^ 2`, evaluated at `α = 1 / 2 ∈ Ioo 0 1`. -/
theorem counterexample_lowerNodalU_two_one_unrepaired :
    lowerNodalU 2 1 (1 / 2) ≠
      (4 - 2 * (1 / 2 : ℝ)) / 3 *
        ((4 - 1 / 2) * TauCeti.Real.ellipticKParam ((1 / 2 : ℝ) / (2 - 1 / 2)) -
          4 * TauCeti.Real.ellipticEParam ((1 / 2 : ℝ) / (2 - 1 / 2))) := by
  have hpos : 0 < lowerNodalU 2 1 (1 / 2) := by
    rw [lowerNodalU_two_eq_halfWaveMoment, show -(1 : ℝ) * (1 / 2) = -(1 / 2) by ring]
    exact halfWaveMoment_pos 4 one_lt_two (by norm_num)
  rw [lowerNodalU_two_one (by norm_num) (by norm_num)] at hpos ⊢
  set C : ℝ := (4 - 1 / 2) * TauCeti.Real.ellipticKParam ((1 / 2 : ℝ) / (2 - 1 / 2)) -
    4 * TauCeti.Real.ellipticEParam ((1 / 2 : ℝ) / (2 - 1 / 2))
  have hC_ne : C ≠ 0 := fun hC ↦ by rw [hC, mul_zero] at hpos; exact lt_irrefl 0 hpos
  intro heq
  have hcoeff := mul_right_cancel₀ hC_ne heq
  norm_num at hcoeff
  have hsq : Real.sqrt 3 = 3 / 4 := by linarith
  have hsq2 := congrArg (· ^ 2) hsq
  rw [Real.sq_sqrt (by norm_num)] at hsq2
  norm_num at hsq2

/-- Refutation of the elliptic expression for `ODE.upperNodalU 2 1` omitting `1 / β ^ 2`,
evaluated at `β = 2 > 0`. -/
theorem counterexample_upperNodalU_two_one_unrepaired :
    upperNodalU 2 1 2 ≠
      Real.sqrt (4 + 2 * (2 : ℝ)) / 3 *
        ((4 + 2) * TauCeti.Real.ellipticKParam (-(2 : ℝ) / (2 + 2)) -
          4 * TauCeti.Real.ellipticEParam (-(2 : ℝ) / (2 + 2))) := by
  have hpos : 0 < upperNodalU 2 1 2 := by
    rw [upperNodalU_two_eq_halfWaveMoment, one_mul]
    exact halfWaveMoment_pos 4 one_lt_two (by norm_num)
  rw [upperNodalU_two_one (by norm_num) two_ne_zero] at hpos ⊢
  set C : ℝ := (4 + 2) * TauCeti.Real.ellipticKParam (-(2 : ℝ) / (2 + 2)) -
    4 * TauCeti.Real.ellipticEParam (-(2 : ℝ) / (2 + 2))
  have hC_ne : C ≠ 0 := fun hC ↦ by rw [hC, mul_zero] at hpos; exact lt_irrefl 0 hpos
  intro heq
  have hcoeff := mul_right_cancel₀ hC_ne heq
  norm_num at hcoeff
  have hsqrt_pos : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Refutation of the negated elliptic expression for `ODE.lowerNodalV 2 1`, evaluated at
`α = 1 / 2 ∈ Ioo 0 1` where `ODE.lowerNodalV 2 1 (1 / 2) > 0`. -/
theorem counterexample_lowerNodalV_two_one_negated :
    lowerNodalV 2 1 (1 / 2) ≠
      Real.sqrt (4 - 2 * (1 / 2 : ℝ)) *
        (-TauCeti.Real.ellipticKParam ((1 / 2 : ℝ) / (2 - 1 / 2)) +
          TauCeti.Real.ellipticEParam ((1 / 2 : ℝ) / (2 - 1 / 2))) := by
  have hpos : 0 < lowerNodalV 2 1 (1 / 2) := lowerNodalV_two_one_pos (by norm_num)
  have heq := lowerNodalV_two_one (α := 1 / 2) (by norm_num) (by norm_num)
  intro h
  linarith

/-- Refutation of the negated elliptic expression for `ODE.upperNodalV 2 1`, evaluated at
`β = 1 > 0` where `ODE.upperNodalV 2 1 1 > 0`. -/
theorem counterexample_upperNodalV_two_one_negated :
    upperNodalV 2 1 1 ≠
      Real.sqrt (4 + 2 * (1 : ℝ)) *
        (TauCeti.Real.ellipticKParam (-(1 : ℝ) / (2 + 1)) -
          TauCeti.Real.ellipticEParam (-(1 : ℝ) / (2 + 1))) := by
  have hpos : 0 < upperNodalV 2 1 1 := upperNodalV_two_one_pos zero_lt_one
  have heq := upperNodalV_two_one (β := 1) zero_le_one
  intro h
  linarith

end Erratum5

/-! ### 6. Section 5 / 7 Monotonicity Threshold Sharpness (`1 < p < 3 / 2`) -/

section MonotonicityThresholdSharpness

/-- Sharpness of the monotonicity threshold `p = 3 / 2`: for every `1 < p < 3 / 2`,
`ODE.lowerNodalV p (-1)` fails to be monotone on `Ioi 0`. -/
theorem not_monotoneOn_lowerNodalV_neg_one_of_lt_three_halves {p : ℝ} (hp1 : 1 < p)
    (hp2 : p < 3 / 2) :
    ¬ MonotoneOn (lowerNodalV p (-1)) (Ioi 0) := by
  intro hmono
  refine not_monotoneOn_halfWaveScaledV_Ioi_zero_of_lt_three_halves hp1 hp2 ?_
  intro α₁ hα₁ α₂ hα₂ hle
  have h1 : halfWaveScaledV p α₁ = lowerNodalV p (-1) α₁ := by
    rw [lowerNodalV_eq_halfWaveScaledV (Or.inl rfl) (mem_Ioi.mp hα₁).le,
      show -(-1 : ℝ) * α₁ = α₁ by ring]
  have h2 : halfWaveScaledV p α₂ = lowerNodalV p (-1) α₂ := by
    rw [lowerNodalV_eq_halfWaveScaledV (Or.inl rfl) (mem_Ioi.mp hα₂).le,
      show -(-1 : ℝ) * α₂ = α₂ by ring]
  rw [h1, h2]
  exact hmono hα₁ hα₂ hle

/-- Concrete monotonicity threshold counterexample at `p = 5 / 4 ∈ (1, 3 / 2)`:
`¬ MonotoneOn (ODE.lowerNodalV (5 / 4) (-1)) (Ioi 0)`. -/
theorem not_monotoneOn_lowerNodalV_five_quarters_neg_one :
    ¬ MonotoneOn (lowerNodalV (5 / 4) (-1)) (Ioi 0) :=
  not_monotoneOn_lowerNodalV_neg_one_of_lt_three_halves (by norm_num) (by norm_num)

end MonotonicityThresholdSharpness

end Papers.«arxiv_2505_19129»

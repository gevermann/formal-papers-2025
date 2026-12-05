/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indranil Ghosh, Hammed Olawale Fatoyinbo,
   "Fractional order induced bifurcations in Caputo-type denatured Morris-Lecar neurons",
   arXiv:2502.17798, https://arxiv.org/abs/2502.17798. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17798.SingleCell

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Numerical Benchmarks for Single-Cell 2D Caputo Morris–Lecar Model

Formalizes the parameter-specific Section 4 equilibrium and Hopf transition verifications for
`DMLParams.paperDefault` (`\eqref{eq:param}`, Table `tab:ITable`, Figs. `fig:eqPoints` and
`fig:BIF_I_2D`) from `arXiv:2502.17798`:

1. **Critical points of `IInf` under `\eqref{eq:param}`**: `exists_twoExtremaData_paperDefault`
   (`x_max ∈ (0, 1/4)` and `x_min ∈ (1/4, 1/2)`).
2. **Lower-branch stable benchmark (`I = 0.0001 < I_min`)**:
   `paperDefault_branch_example_I_0001` (`x* ∈ (-0.089, -0.088)`, order-independent Matignon
   stability for `β ∈ [0, 1]`, and `β = 1` local asymptotic stability).
3. **Upper-branch Hopf benchmarks (`I = 0.019` and `I = 0.022`)**:
   `paperDefault_hopf_transition_at_I_0019` (`x* ∈ (0.4074, 0.4081)`, `betaStar2D ∈ (0.98, 0.99)`)
   and `paperDefault_hopf_transition_at_I_0022` (`x* ∈ (0.4165, 0.4175)`,
   `betaStar2D ∈ (0.986, 0.989)`).

## Source correspondence

* `main.tex` (`arXiv:2502.17798`, Section 4):
  `\eqref{eq:param}`, Table `tab:ITable`, Fig. `fig:eqPoints`, Fig. `fig:BIF_I_2D`.
-/

public section

namespace Papers.arxiv_2502_17798

open Filter Matrix Set Topology

/-! ### 1. Critical Points of `IInf` under `\eqref{eq:param}` -/

section PaperDefaultVerification

private lemma paperDefault_deriv_neg_at_quarter :
    IInfDeriv DMLParams.paperDefault (1 / 4) < 0 := by
  have hle : Real.exp (5.276 * (1 / 4 : ℝ)) < 4 := by
    have h1 : (5.276 * (1 / 4 : ℝ)) ≤ 1.32 := by norm_num
    have h4 := Real.exp_bound (x := (1.32 / 2 : ℝ)) (n := 5) (by norm_num) (by norm_num)
    have hpow : Real.exp (1.32 : ℝ) = (Real.exp (1.32 / 2 : ℝ)) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [abs_le] at h4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h4
    have hp2 : (Real.exp (1.32 / 2 : ℝ)) ^ 2 ≤ (1.94 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 2
    rw [← hpow] at hp2
    exact (Real.exp_le_exp.mpr h1).trans_lt (by linarith)
  simp only [IInfDeriv_def, DMLParams.paperDefault_def]
  nlinarith

private lemma paperDefault_deriv_pos_zero :
    0 < IInfDeriv DMLParams.paperDefault 0 := by
  simp [IInfDeriv_def, DMLParams.paperDefault_def]
  norm_num

private lemma paperDefault_deriv_pos_half :
    0 < IInfDeriv DMLParams.paperDefault (1 / 2) := by
  have hgt : (4 : ℝ) < Real.exp (5.276 * (1 / 2 : ℝ)) := by
    have h1 : (2.638 : ℝ) ≤ 5.276 * (1 / 2 : ℝ) := by norm_num
    have h2 : (2.319 : ℝ) ^ 2 ≤ Real.exp (2.638 : ℝ) := by
      have hlin := Real.add_one_le_exp (2.638 / 2 : ℝ)
      have hsq : Real.exp (2.638 : ℝ) = (Real.exp (2.638 / 2 : ℝ)) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hsq]
      exact pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have h3 : Real.exp (2.638 : ℝ) ≤ Real.exp (5.276 * (1 / 2 : ℝ)) := Real.exp_le_exp.mpr h1
    nlinarith
  simp only [IInfDeriv_def, DMLParams.paperDefault_def]
  nlinarith

/-- For the paper's numerical parameter set `\eqref{eq:param}`, `IInf` genuinely has two critical
points `xMax ∈ (0, 1/4)` and `xMin ∈ (1/4, 1/2)`. -/
theorem exists_twoExtremaData_paperDefault :
    ∃ e : TwoExtremaData DMLParams.paperDefault,
      e.xMax ∈ Ioo 0 (1 / 4) ∧ e.xMin ∈ Ioo (1 / 4) (1 / 2) := by
  have hc : ContinuousOn (IInfDeriv DMLParams.paperDefault) univ :=
    (continuous_IInfDeriv DMLParams.paperDefault).continuousOn
  obtain ⟨xMax, hxMaxIcc, hxMax0⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (hc.mono (subset_univ _))
    ⟨paperDefault_deriv_neg_at_quarter.le, paperDefault_deriv_pos_zero.le⟩
  obtain ⟨xMin, hxMinIcc, hxMin0⟩ := intermediate_value_Icc (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
    (hc.mono (subset_univ _))
    ⟨paperDefault_deriv_neg_at_quarter.le, paperDefault_deriv_pos_half.le⟩
  have hxMax_Ioo : xMax ∈ Ioo 0 (1 / 4) :=
    ⟨lt_of_le_of_ne hxMaxIcc.1 fun h ↦ by
        have hx := congrArg (IInfDeriv DMLParams.paperDefault) h
        linarith [paperDefault_deriv_pos_zero],
     lt_of_le_of_ne hxMaxIcc.2 fun h ↦ by
        have hx := congrArg (IInfDeriv DMLParams.paperDefault) h
        linarith [paperDefault_deriv_neg_at_quarter]⟩
  have hxMin_Ioo : xMin ∈ Ioo (1 / 4) (1 / 2) :=
    ⟨lt_of_le_of_ne hxMinIcc.1 fun h ↦ by
        have hx := congrArg (IInfDeriv DMLParams.paperDefault) h
        linarith [paperDefault_deriv_neg_at_quarter],
     lt_of_le_of_ne hxMinIcc.2 fun h ↦ by
        have hx := congrArg (IInfDeriv DMLParams.paperDefault) h
        linarith [paperDefault_deriv_pos_half]⟩
  exact ⟨⟨xMax, xMin, hxMax_Ioo.2.trans hxMin_Ioo.1, hxMax0, hxMin0⟩, hxMax_Ioo, hxMin_Ioo⟩

end PaperDefaultVerification

/-! ### 2. Numerical Equilibrium and Hopf Benchmarks (`I ∈ {0.0001, 0.019, 0.022}`) -/

section NumericalHopfWitness

private lemma exp_bounds_215 :
    Real.exp (5.276 * 0.4074) < 8.581 ∧ (8.610 : ℝ) < Real.exp (5.276 * 0.4081) := by
  have h1 : 5.276 * (0.4074 : ℝ) ≤ 2.1495 := by norm_num
  have h2 : (2.1531 : ℝ) ≤ 5.276 * 0.4081 := by norm_num
  have hhi : Real.exp 2.1495 < (8.581 : ℝ) := by
    have h4 := Real.exp_bound (x := (2.1495 / 4 : ℝ)) (n := 7) (by norm_num) (by norm_num)
    have hpow : Real.exp (2.1495 : ℝ) = (Real.exp (2.1495 / 4 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [abs_le] at h4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h4
    have hp4 : (Real.exp (2.1495 / 4 : ℝ)) ^ 4 ≤ (1.71151 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 4
    rw [← hpow] at hp4
    nlinarith
  have hlo : (8.610 : ℝ) < Real.exp 2.1531 := by
    have hpow : Real.exp (2.1531 : ℝ) = (Real.exp (2.1531 / 4 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hterm := Real.sum_le_exp_of_nonneg (x := (2.1531 / 4 : ℝ)) (by norm_num) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at hterm
    have hp4 : (1.71301 : ℝ) ^ 4 ≤ (Real.exp (2.1531 / 4 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 4
    rw [← hpow] at hp4
    nlinarith
  exact ⟨(Real.exp_le_exp.mpr h1).trans_lt hhi, hlo.trans_le (Real.exp_le_exp.mpr h2)⟩

private lemma exp_bounds_215_lo :
    (8.578 : ℝ) < Real.exp (5.276 * 0.4074) ∧ Real.exp (5.276 * 0.4081) < 8.615 := by
  have h1 : (2.1494 : ℝ) ≤ 5.276 * 0.4074 := by norm_num
  have h2 : 5.276 * (0.4081 : ℝ) ≤ 2.1532 := by norm_num
  have hlo : (8.578 : ℝ) < Real.exp 2.1494 := by
    have hpow : Real.exp (2.1494 : ℝ) = (Real.exp (2.1494 / 4 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hterm := Real.sum_le_exp_of_nonneg (x := (2.1494 / 4 : ℝ)) (by norm_num) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at hterm
    have hp4 : (1.71142 : ℝ) ^ 4 ≤ (Real.exp (2.1494 / 4 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 4
    rw [← hpow] at hp4
    nlinarith
  have hhi : Real.exp 2.1532 < (8.615 : ℝ) := by
    have h4 := Real.exp_bound (x := (2.1532 / 4 : ℝ)) (n := 6) (by norm_num) (by norm_num)
    have hpow : Real.exp (2.1532 : ℝ) = (Real.exp (2.1532 / 4 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [abs_le] at h4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h4
    have hp4 : (Real.exp (2.1532 / 4 : ℝ)) ^ 4 ≤ (1.7131 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 4
    rw [← hpow] at hp4
    nlinarith
  exact ⟨hlo.trans_le (Real.exp_le_exp.mpr h1), (Real.exp_le_exp.mpr h2).trans_lt hhi⟩

private lemma cos_049pi_gt :
    (0.030 : ℝ) < Real.cos (0.98 * Real.pi / 2) := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  rw [show 0.98 * Real.pi / 2 = Real.pi / 2 - 0.01 * Real.pi by ring, Real.cos_pi_div_two_sub]
  have hx_pos : 0 < (0.01 : ℝ) * Real.pi := by positivity
  have hle : (0.01 : ℝ) * Real.pi - ((0.01 : ℝ) * Real.pi) ^ 3 / 6 <
      Real.sin ((0.01 : ℝ) * Real.pi) :=
    Real.sin_gt_sub_cube hx_pos
  have hpi_ub3 : ((0.01 : ℝ) * Real.pi) ^ 3 < (0.032 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ (by nlinarith [hpi_hi]) hx_pos.le (by norm_num)
  linarith

private lemma cos_0495pi_lt :
    Real.cos (0.99 * Real.pi / 2) < (0.016 : ℝ) := by
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  rw [show 0.99 * Real.pi / 2 = Real.pi / 2 - 0.005 * Real.pi by ring, Real.cos_pi_div_two_sub]
  have hx_nn : 0 ≤ (0.005 : ℝ) * Real.pi := by positivity
  have hle := Real.sin_le hx_nn
  linarith

private lemma paperDefault_IMax_lt_0019 (e : TwoExtremaData DMLParams.paperDefault)
    (he_pos : 0 < e.xMax) : IInf DMLParams.paperDefault e.xMax < 0.019 := by
  have hp := DMLParams.paperDefault_positive
  have hderiv := e.deriv_xMax
  simp only [IInfDeriv_def, DMLParams.paperDefault_def] at hderiv
  have hIexp : 0.0041 * Real.exp (5.276 * e.xMax) / 0.3 =
      e.xMax * (2 - 3 * e.xMax) / 5.276 := by
    field_simp
    linarith
  have h052 : e.xMax < 0.052 := by
    have hneg052 : IInfDeriv DMLParams.paperDefault 0.052 < 0 := by
      have hexp052 : Real.exp (5.276 * 0.052) < 1.324 := by
        have h1 : (5.276 * (0.052 : ℝ)) ≤ 0.28 := by norm_num
        have h4 := Real.exp_bound (x := (0.28 : ℝ)) (n := 4) (by norm_num) (by norm_num)
        rw [abs_le] at h4
        norm_num [Finset.sum_range_succ, Nat.factorial] at h4
        exact (Real.exp_le_exp.mpr h1).trans_lt (by linarith)
      simp only [IInfDeriv_def, DMLParams.paperDefault_def]
      nlinarith
    by_contra hge
    have hle : 0.052 ≤ e.xMax := not_lt.mp hge
    rcases eq_or_lt_of_le hle with h | h
    · simp only [IInfDeriv_def, DMLParams.paperDefault_def] at hneg052
      have hx := h ▸ hderiv
      linarith
    · have hgt := e.IInfDeriv_pos_left hp h
      simp only [IInfDeriv_def, DMLParams.paperDefault_def] at hgt hneg052
      linarith
  have hx_quad : e.xMax * (2 - 3 * e.xMax) / 5.276 - e.xMax ^ 2 * (1 - e.xMax) < 0.019 := by
    have hsub_nn : 0 ≤ e.xMax ^ 2 * (1 - e.xMax) := by
      have : 0 ≤ 1 - e.xMax := by linarith
      positivity
    have hquad : e.xMax * (2 - 3 * e.xMax) ≤ 0.052 * (2 - 3 * 0.052) := by
      nlinarith [mul_pos (show 0 < 0.052 - e.xMax by linarith)
        (show 0 < 2 / 3 - 0.052 - e.xMax by linarith)]
    have hdiv : e.xMax * (2 - 3 * e.xMax) / 5.276 ≤ 0.052 * (2 - 3 * 0.052) / 5.276 :=
      div_le_div_of_nonneg_right hquad (by norm_num)
    linarith
  simp only [IInf_def, DMLParams.paperDefault_def]
  rw [hIexp]
  exact hx_quad

/-- Under `\eqref{eq:param}` (`DMLParams.paperDefault`) and stimulation current `I = 0.019`:
- There is a unique equilibrium `u* = ![x*, y*]` with `x* ∈ (0.4074, 0.4081)`;
- At `(x*, y*)`, `0 < tau2D` and `0 < delta2D`, so classical integer-order stability (`β = 1`)
  fails;
- The critical fractional order satisfies `betaStar2D ∈ (0.98, 0.99)`, so the linearized system
  is Matignon-stable at `β = 0.98` and unstable at `β = 0.99` and `β = 1` (confirming Figure 3
  and Table 1 / Section 4 of `arXiv:2502.17798`). -/
theorem paperDefault_hopf_transition_at_I_0019 :
    ∃ x₀ : ℝ, x₀ ∈ Ioo 0.4074 0.4081 ∧
      IsEq2D DMLParams.paperDefault 0.019 ![x₀, yInf DMLParams.paperDefault x₀] ∧
      (∀ u : Fin 2 → ℝ, IsEq2D DMLParams.paperDefault 0.019 u →
        u = ![x₀, yInf DMLParams.paperDefault x₀]) ∧
      0 < tau2D DMLParams.paperDefault x₀ ∧
      0 < delta2D DMLParams.paperDefault x₀ ∧
      betaStar2D DMLParams.paperDefault x₀ ∈ Ioo 0.98 0.99 ∧
      (dml2DJacobian DMLParams.paperDefault x₀).IsMatignonStable 0.98 ∧
      ¬ (dml2DJacobian DMLParams.paperDefault x₀).IsMatignonStable 0.99 ∧
      ¬ (dml2DJacobian DMLParams.paperDefault x₀).IsMatignonStable 1 := by
  have hp := DMLParams.paperDefault_positive
  have hb_tight := exp_bounds_215
  have hb_wide := exp_bounds_215_lo
  have hlo_I : IInf DMLParams.paperDefault 0.4074 < 0.019 := by
    have hhi_exp : Real.exp (5.276 * 0.4074) < 8.581 := hb_tight.1
    simp only [IInf_def, DMLParams.paperDefault_def]
    norm_num
    linarith
  have hhi_I : 0.019 < IInf DMLParams.paperDefault 0.4081 := by
    have hlo_exp : (8.610 : ℝ) < Real.exp (5.276 * 0.4081) := hb_tight.2
    simp only [IInf_def, DMLParams.paperDefault_def]
    norm_num
    linarith
  obtain ⟨x₀, hx₀Icc, hx₀eq⟩ := intermediate_value_Icc (by norm_num : (0.4074 : ℝ) ≤ 0.4081)
    ((continuous_IInf DMLParams.paperDefault).continuousOn.mono (subset_univ _))
    ⟨hlo_I.le, hhi_I.le⟩
  have hx₀_Ioo : x₀ ∈ Ioo 0.4074 0.4081 :=
    ⟨lt_of_le_of_ne hx₀Icc.1 fun h ↦ by
        have hx := congrArg (IInf DMLParams.paperDefault) h
        linarith,
     lt_of_le_of_ne hx₀Icc.2 fun h ↦ by
        have hx := congrArg (IInf DMLParams.paperDefault) h
        linarith⟩
  have hx₀_gt : (0.4074 : ℝ) < x₀ := hx₀_Ioo.1
  have hx₀_lt : x₀ < 0.4081 := hx₀_Ioo.2
  have hexp_lo : (8.578 : ℝ) < Real.exp (5.276 * x₀) :=
    hb_wide.1.trans_le (Real.exp_le_exp.mpr (by nlinarith))
  have hexp_hi : Real.exp (5.276 * x₀) < 8.615 :=
    (Real.exp_le_exp.mpr (by nlinarith)).trans_lt hb_wide.2
  have hτ_lo : (0.016 : ℝ) < tau2D DMLParams.paperDefault x₀ := by
    simp only [tau2D_def, DMLParams.paperDefault_def]; nlinarith
  have hτ_hi : tau2D DMLParams.paperDefault x₀ < 0.0175 := by
    simp only [tau2D_def, DMLParams.paperDefault_def]; nlinarith
  have hδ_lo : (0.089 : ℝ) < delta2D DMLParams.paperDefault x₀ := by
    simp only [delta2D_def, DMLParams.paperDefault_def]; nlinarith
  have hδ_hi : delta2D DMLParams.paperDefault x₀ < 0.093 := by
    simp only [delta2D_def, DMLParams.paperDefault_def]; nlinarith
  obtain ⟨e, he_max, _⟩ := exists_twoExtremaData_paperDefault
  have heq_x₀ : IsEq2D DMLParams.paperDefault 0.019 ![x₀, yInf DMLParams.paperDefault x₀] :=
    (isEq2D_iff_IInf hp.2.2.ne' 0.019 _).mpr ⟨rfl, hx₀eq⟩
  have hI_gt_max : IInf DMLParams.paperDefault e.xMax < 0.019 :=
    paperDefault_IMax_lt_0019 e he_max.1
  have huniq : ∀ u : Fin 2 → ℝ, IsEq2D DMLParams.paperDefault 0.019 u →
      u = ![x₀, yInf DMLParams.paperDefault x₀] := by
    have htri := (e.eq2D_branch_trichotomy hp 0.019).2.1 hI_gt_max
    exact fun u hu ↦ htri.unique hu heq_x₀
  have hδ_pos : 0 < delta2D DMLParams.paperDefault x₀ := by linarith
  have hτ_pos : 0 < tau2D DMLParams.paperDefault x₀ := by linarith
  have hsqrt_lo : (0.298 : ℝ) < Real.sqrt (delta2D DMLParams.paperDefault x₀) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hsqrt_hi : Real.sqrt (delta2D DMLParams.paperDefault x₀) < (0.305 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hstab_98 : (dml2DJacobian DMLParams.paperDefault x₀).IsMatignonStable 0.98 := by
    rw [eqStab2D_iff ⟨by norm_num, by norm_num⟩]
    refine ⟨hδ_pos, ?_⟩
    have hcos := cos_049pi_gt
    nlinarith
  have hnot_99 : ¬ (dml2DJacobian DMLParams.paperDefault x₀).IsMatignonStable 0.99 := by
    rw [eqStab2D_iff ⟨by norm_num, by norm_num⟩]
    rintro ⟨_, hlt⟩
    have hcos := cos_0495pi_lt
    have hcos_nn : 0 ≤ Real.cos (0.99 * Real.pi / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    nlinarith
  have hnot_1 : ¬ (dml2DJacobian DMLParams.paperDefault x₀).IsMatignonStable 1 := by
    rw [eqStab2D_iff ⟨by norm_num, by norm_num⟩]
    rintro ⟨_, hlt⟩
    have hpi2 : Real.cos (1 * Real.pi / 2) = 0 := by simp [Real.cos_pi_div_two]
    rw [hpi2, mul_zero] at hlt
    linarith
  have hβ_mem : betaStar2D DMLParams.paperDefault x₀ ∈ Ioo 0.98 0.99 := by
    have h098 : (0.98 : ℝ) < betaStar2D DMLParams.paperDefault x₀ := by
      rw [← ((betaStar2D_classification hδ_pos).2 hτ_pos.le).2 0.98 ⟨by norm_num, by norm_num⟩]
      exact hstab_98
    have h099 : betaStar2D DMLParams.paperDefault x₀ ≤ 0.99 := by
      by_contra hlt
      have h1 : (0.99 : ℝ) < betaStar2D DMLParams.paperDefault x₀ := not_le.mp hlt
      exact hnot_99
        ((((betaStar2D_classification hδ_pos).2 hτ_pos.le).2 0.99 ⟨by norm_num, by norm_num⟩).mpr
          h1)
    have h099_lt : betaStar2D DMLParams.paperDefault x₀ < 0.99 := by
      rcases eq_or_lt_of_le h099 with heq | hlt
      · exfalso
        have hcos0 : Real.cos (betaStar2D DMLParams.paperDefault x₀ * Real.pi / 2) =
            tau2D DMLParams.paperDefault x₀ /
              (2 * Real.sqrt (delta2D DMLParams.paperDefault x₀)) := by
          rw [betaStar2D_def, matignonCriticalOrder_def]
          have hr_lt : tau2D DMLParams.paperDefault x₀ /
              (2 * Real.sqrt (delta2D DMLParams.paperDefault x₀)) < 1 := by
            rw [div_lt_one (by positivity)]
            nlinarith
          have hr_nn : -1 ≤ tau2D DMLParams.paperDefault x₀ /
              (2 * Real.sqrt (delta2D DMLParams.paperDefault x₀)) := by
            have : 0 ≤ tau2D DMLParams.paperDefault x₀ /
                (2 * Real.sqrt (delta2D DMLParams.paperDefault x₀)) :=
              div_nonneg hτ_pos.le (by positivity)
            linarith
          rw [min_eq_right hr_lt.le,
            show ((2 / Real.pi) * Real.arccos _) * Real.pi / 2 = Real.arccos _ by
              field_simp [Real.pi_ne_zero],
            Real.cos_arccos hr_nn hr_lt.le]
        rw [heq] at hcos0
        have hcos := cos_0495pi_lt
        have hdiv : tau2D DMLParams.paperDefault x₀ /
            (2 * Real.sqrt (delta2D DMLParams.paperDefault x₀)) < 0.016 := by linarith
        rw [div_lt_iff₀ (by positivity)] at hdiv
        nlinarith
      · exact hlt
    exact ⟨h098, h099_lt⟩
  exact ⟨x₀, hx₀_Ioo, heq_x₀, huniq, hτ_pos, hδ_pos, hβ_mem, hstab_98, hnot_99, hnot_1⟩

/-- Lower-branch numerical benchmark (`main.tex:282`, Fig. 2(a)) under `\eqref{eq:param}` and
`I = 0.0001`: `0.0001 < IInf paperDefault e.xMin`, so there is a unique equilibrium `![x₀, yInf x₀]`
with `x₀ ∈ (-0.089, -0.088)`, `tau2D < 0`, `delta2D > 0`, order-independent Matignon stability for
all `β ∈ [0, 1]`, and `β = 1` local asymptotic stability of `dml2DField`. -/
theorem paperDefault_branch_example_I_0001 :
    (∀ e : TwoExtremaData DMLParams.paperDefault,
      0.0001 < IInf DMLParams.paperDefault e.xMin) ∧
    ∃ x₀ : ℝ, x₀ ∈ Ioo (-0.089 : ℝ) (-0.088) ∧
      IsEq2D DMLParams.paperDefault 0.0001 ![x₀, yInf DMLParams.paperDefault x₀] ∧
      (∀ u : Fin 2 → ℝ, IsEq2D DMLParams.paperDefault 0.0001 u →
        u = ![x₀, yInf DMLParams.paperDefault x₀]) ∧
      tau2D DMLParams.paperDefault x₀ < 0 ∧
      0 < delta2D DMLParams.paperDefault x₀ ∧
      (∀ β ∈ Set.Icc (0 : ℝ) 1, (dml2DJacobian DMLParams.paperDefault x₀).IsMatignonStable β) ∧
      ODE.IsLocallyAsymptoticallyStable (dml2DField DMLParams.paperDefault 0.0001)
        ![x₀, yInf DMLParams.paperDefault x₀] := by
  have hp := DMLParams.paperDefault_positive
  have hIMin_gt : ∀ e : TwoExtremaData DMLParams.paperDefault,
      0.0001 < IInf DMLParams.paperDefault e.xMin := by
    intro e
    have hd_284 : IInfDeriv DMLParams.paperDefault 0.284 < 0 := by
      have h1 : (5.276 * (0.284 : ℝ)) ≤ 1.4984 := by norm_num
      have h4 := Real.exp_bound (x := (1.4984 / 4 : ℝ)) (n := 7) (by norm_num) (by norm_num)
      have hpow : Real.exp (1.4984 : ℝ) = (Real.exp (1.4984 / 4 : ℝ)) ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [abs_le] at h4
      norm_num [Finset.sum_range_succ, Nat.factorial] at h4
      have hp4 : (Real.exp (1.4984 / 4 : ℝ)) ^ 4 ≤ (1.45445 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 4
      rw [← hpow] at hp4
      have hexp : Real.exp (5.276 * 0.284) < 4.476 :=
        (Real.exp_le_exp.mpr h1).trans_lt (by linarith)
      simp only [IInfDeriv_def, DMLParams.paperDefault_def]
      nlinarith
    have hd_288 : 0 < IInfDeriv DMLParams.paperDefault 0.288 := by
      have h1 : (1.5194 : ℝ) ≤ 5.276 * 0.288 := by norm_num
      have hpow : Real.exp (1.5194 : ℝ) = (Real.exp (1.5194 / 4 : ℝ)) ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hterm := Real.sum_le_exp_of_nonneg (x := (1.5194 / 4 : ℝ)) (by norm_num) 6
      norm_num [Finset.sum_range_succ, Nat.factorial] at hterm
      have hp4 : (1.462 : ℝ) ^ 4 ≤ (Real.exp (1.5194 / 4 : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 4
      rw [← hpow] at hp4
      have hexp : (4.56 : ℝ) < Real.exp (5.276 * 0.288) :=
        (by linarith : (4.56 : ℝ) < Real.exp 1.5194).trans_le (Real.exp_le_exp.mpr h1)
      simp only [IInfDeriv_def, DMLParams.paperDefault_def]
      nlinarith
    have hxMax_lt : e.xMax < 0.284 := by
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with h | h
      · linarith [h ▸ e.deriv_xMax, hd_284]
      · linarith [e.IInfDeriv_pos_left hp h, hd_284]
    have hxMin_gt : 0.284 < e.xMin := by
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with h | h
      · linarith [h ▸ e.deriv_xMin, hd_284]
      · linarith [e.IInfDeriv_pos_right hp h, hd_284]
    have hxMin_lt : e.xMin < 0.288 := by
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with h | h
      · linarith [h ▸ e.deriv_xMin, hd_288]
      · exact absurd hd_288 (not_lt.mpr (e.IInfDeriv_neg_between hp
          ⟨by linarith, h⟩).le)
    have hexp_min : (4.47 : ℝ) < Real.exp (5.276 * e.xMin) := by
      have h1 : (1.4983 : ℝ) ≤ 5.276 * e.xMin := by nlinarith
      have hpow : Real.exp (1.4983 : ℝ) = (Real.exp (1.4983 / 4 : ℝ)) ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hterm := Real.sum_le_exp_of_nonneg (x := (1.4983 / 4 : ℝ)) (by norm_num) 6
      norm_num [Finset.sum_range_succ, Nat.factorial] at hterm
      have hp4 : (1.4543 : ℝ) ^ 4 ≤ (Real.exp (1.4983 / 4 : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 4
      rw [← hpow] at hp4
      exact (by linarith : (4.47 : ℝ) < Real.exp 1.4983).trans_le (Real.exp_le_exp.mpr h1)
    have hpoly_ub : e.xMin ^ 2 * (1 - e.xMin) ≤ 0.288 ^ 2 * (1 - 0.284) := by
      have hsq : e.xMin ^ 2 ≤ 0.288 ^ 2 := by nlinarith
      have hlin : 1 - e.xMin ≤ 1 - 0.284 := by linarith
      exact mul_le_mul hsq hlin (by linarith) (by positivity)
    have hpoly_val : e.xMin ^ 2 * (1 - e.xMin) ≤ 0.0595 := hpoly_ub.trans (by norm_num)
    have hdiv_lo : (0.061 : ℝ) < 0.0041 * Real.exp (5.276 * e.xMin) / 0.3 := by
      rw [lt_div_iff₀ (by norm_num)]
      linarith [hexp_min]
    simp only [IInf_def, DMLParams.paperDefault_def]
    linarith [hdiv_lo, hpoly_val]
  have hexp_lo_089 : Real.exp (5.276 * (-0.089)) < 0.62535 := by
    have harg : 5.276 * (-0.089 : ℝ) ≤ -0.4695 := by norm_num
    have h1 : Real.exp (-0.4695 : ℝ) = (Real.exp (0.4695 : ℝ))⁻¹ := Real.exp_neg 0.4695
    have hterm := Real.sum_le_exp_of_nonneg (x := (0.4695 : ℝ)) (by norm_num) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at hterm
    have hinv : (Real.exp (0.4695 : ℝ))⁻¹ < 0.62535 := by
      rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    exact (Real.exp_le_exp.mpr harg).trans_lt (h1.symm ▸ hinv)
  have hexp_hi_088 : (0.6285 : ℝ) < Real.exp (5.276 * (-0.088)) := by
    have harg : (-0.4643 : ℝ) ≤ 5.276 * (-0.088) := by norm_num
    have h1 : Real.exp (-0.4643 : ℝ) = (Real.exp (0.4643 : ℝ))⁻¹ := Real.exp_neg 0.4643
    have h4 := Real.exp_bound (x := (0.4643 : ℝ)) (n := 6) (by norm_num) (by norm_num)
    rw [abs_le] at h4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h4
    have hinv : (0.6285 : ℝ) < (Real.exp (0.4643 : ℝ))⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
      linarith
    exact hinv.trans_le (h1 ▸ Real.exp_le_exp.mpr harg)
  have hlo_I : IInf DMLParams.paperDefault (-0.089) < 0.0001 := by
    simp only [IInf_def, DMLParams.paperDefault_def]
    norm_num
    linarith
  have hhi_I : 0.0001 < IInf DMLParams.paperDefault (-0.088) := by
    simp only [IInf_def, DMLParams.paperDefault_def]
    norm_num
    linarith
  obtain ⟨x₀, hx₀Icc, hx₀eq⟩ := intermediate_value_Icc (by norm_num : (-0.089 : ℝ) ≤ -0.088)
    ((continuous_IInf DMLParams.paperDefault).continuousOn.mono (subset_univ _))
    ⟨hlo_I.le, hhi_I.le⟩
  have hx₀_Ioo : x₀ ∈ Ioo (-0.089 : ℝ) (-0.088) :=
    ⟨lt_of_le_of_ne hx₀Icc.1 fun h ↦ by
        have hx := congrArg (IInf DMLParams.paperDefault) h
        linarith,
     lt_of_le_of_ne hx₀Icc.2 fun h ↦ by
        have hx := congrArg (IInf DMLParams.paperDefault) h
        linarith⟩
  have heq_x₀ : IsEq2D DMLParams.paperDefault 0.0001 ![x₀, yInf DMLParams.paperDefault x₀] :=
    (isEq2D_iff_IInf hp.2.2.ne' 0.0001 _).mpr ⟨rfl, hx₀eq⟩
  obtain ⟨e, _, _⟩ := exists_twoExtremaData_paperDefault
  have huniq : ∀ u : Fin 2 → ℝ, IsEq2D DMLParams.paperDefault 0.0001 u →
      u = ![x₀, yInf DMLParams.paperDefault x₀] := by
    have htri := (e.eq2D_branch_trichotomy hp 0.0001).1 (hIMin_gt e)
    exact fun u hu ↦ htri.unique hu heq_x₀
  have hτ_neg : tau2D DMLParams.paperDefault x₀ < 0 := by
    have hx_gt : (-0.089 : ℝ) < x₀ := hx₀_Ioo.1
    have hx_lt : x₀ < -0.088 := hx₀_Ioo.2
    simp only [tau2D_def, DMLParams.paperDefault_def]
    nlinarith
  have hδ_pos : 0 < delta2D DMLParams.paperDefault x₀ := by
    have hx_neg : x₀ < 0 := by linarith [hx₀_Ioo.2]
    have hx_quad : x₀ * (2 - 3 * x₀) < 0 := by nlinarith
    have hexp_pos : 0 < Real.exp (5.276 * x₀) := Real.exp_pos _
    simp only [delta2D_def, DMLParams.paperDefault_def]
    nlinarith
  have hob := betaStar2D_outer_branch hp e heq_x₀ (Or.inl (hIMin_gt e))
  have hstab_all : ∀ β ∈ Set.Icc (0 : ℝ) 1,
      (dml2DJacobian DMLParams.paperDefault x₀).IsMatignonStable β := by
    intro β hβ
    rcases eq_or_lt_of_le hβ.1 with rfl | hβ0
    · rw [eqStab2D_iff ⟨le_rfl, zero_le_one⟩]
      refine ⟨hδ_pos, ?_⟩
      have hlt0 : tau2D DMLParams.paperDefault x₀ <
          2 * Real.sqrt (delta2D DMLParams.paperDefault x₀) := by
        nlinarith [Real.sqrt_nonneg (delta2D DMLParams.paperDefault x₀)]
      simpa using hlt0
    · exact (hob.2.1 hτ_neg).1 β ⟨hβ0, hβ.2⟩
  exact ⟨hIMin_gt, x₀, hx₀_Ioo, heq_x₀, huniq, hτ_neg, hδ_pos, hstab_all, (hob.2.1 hτ_neg).2⟩

private lemma exp_bounds_220 :
    Real.exp (5.276 * 0.4165) < 9.005 ∧ (9.048 : ℝ) < Real.exp (5.276 * 0.4175) ∧
      (9.001 : ℝ) < Real.exp (5.276 * 0.4165) ∧ Real.exp (5.276 * 0.4175) < 9.054 := by
  have h1u : 5.276 * (0.4165 : ℝ) ≤ 2.1975 := by norm_num
  have h2l : (2.2027 : ℝ) ≤ 5.276 * 0.4175 := by norm_num
  have h1l : (2.1974 : ℝ) ≤ 5.276 * 0.4165 := by norm_num
  have h2u : 5.276 * (0.4175 : ℝ) ≤ 2.2028 := by norm_num
  have hhi1 : Real.exp 2.1975 < (9.005 : ℝ) := by
    have h4 := Real.exp_bound (x := (2.1975 / 4 : ℝ)) (n := 7) (by norm_num) (by norm_num)
    have hpow : Real.exp (2.1975 : ℝ) = (Real.exp (2.1975 / 4 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [abs_le] at h4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h4
    have hp4 : (Real.exp (2.1975 / 4 : ℝ)) ^ 4 ≤ (1.7322 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 4
    rw [← hpow] at hp4
    nlinarith
  have hlo2 : (9.048 : ℝ) < Real.exp 2.2027 := by
    have hpow : Real.exp (2.2027 : ℝ) = (Real.exp (2.2027 / 4 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hterm := Real.sum_le_exp_of_nonneg (x := (2.2027 / 4 : ℝ)) (by norm_num) 7
    norm_num [Finset.sum_range_succ, Nat.factorial] at hterm
    have hp4 : (1.73439 : ℝ) ^ 4 ≤ (Real.exp (2.2027 / 4 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 4
    rw [← hpow] at hp4
    nlinarith
  have hlo1 : (9.001 : ℝ) < Real.exp 2.1974 := by
    have hpow : Real.exp (2.1974 : ℝ) = (Real.exp (2.1974 / 4 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hterm := Real.sum_le_exp_of_nonneg (x := (2.1974 / 4 : ℝ)) (by norm_num) 7
    norm_num [Finset.sum_range_succ, Nat.factorial] at hterm
    have hp4 : (1.73212 : ℝ) ^ 4 ≤ (Real.exp (2.1974 / 4 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 4
    rw [← hpow] at hp4
    nlinarith
  have hhi2 : Real.exp 2.2028 < (9.054 : ℝ) := by
    have h4 := Real.exp_bound (x := (2.2028 / 4 : ℝ)) (n := 7) (by norm_num) (by norm_num)
    have hpow : Real.exp (2.2028 : ℝ) = (Real.exp (2.2028 / 4 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [abs_le] at h4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h4
    have hp4 : (Real.exp (2.2028 / 4 : ℝ)) ^ 4 ≤ (1.7346 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 4
    rw [← hpow] at hp4
    nlinarith
  exact ⟨(Real.exp_le_exp.mpr h1u).trans_lt hhi1, hlo2.trans_le (Real.exp_le_exp.mpr h2l),
    hlo1.trans_le (Real.exp_le_exp.mpr h1l), (Real.exp_le_exp.mpr h2u).trans_lt hhi2⟩

private lemma cos_0493pi_gt :
    (0.021 : ℝ) < Real.cos (0.986 * Real.pi / 2) := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  rw [show 0.986 * Real.pi / 2 = Real.pi / 2 - 0.007 * Real.pi by ring, Real.cos_pi_div_two_sub]
  have hx_pos : 0 < (0.007 : ℝ) * Real.pi := by positivity
  have hle : (0.007 : ℝ) * Real.pi - ((0.007 : ℝ) * Real.pi) ^ 3 / 6 <
      Real.sin ((0.007 : ℝ) * Real.pi) :=
    Real.sin_gt_sub_cube hx_pos
  have hpi_ub3 : ((0.007 : ℝ) * Real.pi) ^ 3 < (0.022 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ (by nlinarith [hpi_hi]) hx_pos.le (by norm_num)
  linarith

private lemma cos_04945pi_lt :
    Real.cos (0.989 * Real.pi / 2) < (0.0175 : ℝ) := by
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  rw [show 0.989 * Real.pi / 2 = Real.pi / 2 - 0.0055 * Real.pi by ring, Real.cos_pi_div_two_sub]
  have hx_nn : 0 ≤ (0.0055 : ℝ) * Real.pi := by positivity
  have hle := Real.sin_le hx_nn
  linarith

/-- Upper-branch Hopf numerical benchmark (`main.tex:397`, Fig. 4(b)) under `\eqref{eq:param}`
and `I = 0.022`: unique equilibrium `![x₀, yInf x₀]` with `x₀ ∈ (0.4165, 0.4175)`, `0 < tau2D`,
`0 < delta2D`, `betaStar2D ∈ (0.986, 0.989)`, Matignon-stable at `β = 0.986`, and unstable at
`β = 0.989` and `β = 1`. -/
theorem paperDefault_hopf_transition_at_I_0022 :
    ∃ x₀ : ℝ, x₀ ∈ Ioo 0.4165 0.4175 ∧
      IsEq2D DMLParams.paperDefault 0.022 ![x₀, yInf DMLParams.paperDefault x₀] ∧
      (∀ u : Fin 2 → ℝ, IsEq2D DMLParams.paperDefault 0.022 u →
        u = ![x₀, yInf DMLParams.paperDefault x₀]) ∧
      0 < tau2D DMLParams.paperDefault x₀ ∧
      0 < delta2D DMLParams.paperDefault x₀ ∧
      betaStar2D DMLParams.paperDefault x₀ ∈ Ioo 0.986 0.989 ∧
      (dml2DJacobian DMLParams.paperDefault x₀).IsMatignonStable 0.986 ∧
      ¬ (dml2DJacobian DMLParams.paperDefault x₀).IsMatignonStable 0.989 ∧
      ¬ (dml2DJacobian DMLParams.paperDefault x₀).IsMatignonStable 1 := by
  have hp := DMLParams.paperDefault_positive
  have hb := exp_bounds_220
  have hlo_I : IInf DMLParams.paperDefault 0.4165 < 0.022 := by
    have hhi_exp : Real.exp (5.276 * 0.4165) < 9.005 := hb.1
    simp only [IInf_def, DMLParams.paperDefault_def]
    norm_num
    linarith
  have hhi_I : 0.022 < IInf DMLParams.paperDefault 0.4175 := by
    have hlo_exp : (9.048 : ℝ) < Real.exp (5.276 * 0.4175) := hb.2.1
    simp only [IInf_def, DMLParams.paperDefault_def]
    norm_num
    linarith
  obtain ⟨x₀, hx₀Icc, hx₀eq⟩ := intermediate_value_Icc (by norm_num : (0.4165 : ℝ) ≤ 0.4175)
    ((continuous_IInf DMLParams.paperDefault).continuousOn.mono (subset_univ _))
    ⟨hlo_I.le, hhi_I.le⟩
  have hx₀_Ioo : x₀ ∈ Ioo 0.4165 0.4175 :=
    ⟨lt_of_le_of_ne hx₀Icc.1 fun h ↦ by
        have hx := congrArg (IInf DMLParams.paperDefault) h
        linarith,
     lt_of_le_of_ne hx₀Icc.2 fun h ↦ by
        have hx := congrArg (IInf DMLParams.paperDefault) h
        linarith⟩
  have hx₀_gt : (0.4165 : ℝ) < x₀ := hx₀_Ioo.1
  have hx₀_lt : x₀ < 0.4175 := hx₀_Ioo.2
  have hexp_lo : (9.001 : ℝ) < Real.exp (5.276 * x₀) :=
    hb.2.2.1.trans_le (Real.exp_le_exp.mpr (by nlinarith))
  have hexp_hi : Real.exp (5.276 * x₀) < 9.054 :=
    (Real.exp_le_exp.mpr (by nlinarith)).trans_lt hb.2.2.2
  have hxquad_lo : (0.3120 : ℝ) < x₀ * (2 - 3 * x₀) := by
    have : 0 < (0.4175 - x₀) * (x₀ + 0.4175 - 2 / 3) := by nlinarith
    linarith
  have hxquad_hi : x₀ * (2 - 3 * x₀) < 0.3126 := by
    have : 0 < (x₀ - 0.4165) * (x₀ + 0.4165 - 2 / 3) := by nlinarith
    linarith
  have hτ_lo : (0.0120 : ℝ) < tau2D DMLParams.paperDefault x₀ := by
    simp only [tau2D_def, DMLParams.paperDefault_def]; linarith
  have hτ_hi : tau2D DMLParams.paperDefault x₀ < 0.0126 := by
    simp only [tau2D_def, DMLParams.paperDefault_def]; linarith
  have hδ_lo : (0.100 : ℝ) < delta2D DMLParams.paperDefault x₀ := by
    simp only [delta2D_def, DMLParams.paperDefault_def]; linarith
  have hδ_hi : delta2D DMLParams.paperDefault x₀ < 0.103 := by
    simp only [delta2D_def, DMLParams.paperDefault_def]; linarith
  obtain ⟨e, he_max, _⟩ := exists_twoExtremaData_paperDefault
  have heq_x₀ : IsEq2D DMLParams.paperDefault 0.022 ![x₀, yInf DMLParams.paperDefault x₀] :=
    (isEq2D_iff_IInf hp.2.2.ne' 0.022 _).mpr ⟨rfl, hx₀eq⟩
  have hI_gt_max : IInf DMLParams.paperDefault e.xMax < 0.022 :=
    (paperDefault_IMax_lt_0019 e he_max.1).trans (by norm_num)
  have huniq : ∀ u : Fin 2 → ℝ, IsEq2D DMLParams.paperDefault 0.022 u →
      u = ![x₀, yInf DMLParams.paperDefault x₀] := by
    have htri := (e.eq2D_branch_trichotomy hp 0.022).2.1 hI_gt_max
    exact fun u hu ↦ htri.unique hu heq_x₀
  have hδ_pos : 0 < delta2D DMLParams.paperDefault x₀ := by linarith
  have hτ_pos : 0 < tau2D DMLParams.paperDefault x₀ := by linarith
  have hsqrt_lo : (0.316 : ℝ) < Real.sqrt (delta2D DMLParams.paperDefault x₀) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hsqrt_hi : Real.sqrt (delta2D DMLParams.paperDefault x₀) < (0.321 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hstab_986 : (dml2DJacobian DMLParams.paperDefault x₀).IsMatignonStable 0.986 := by
    rw [eqStab2D_iff ⟨by norm_num, by norm_num⟩]
    refine ⟨hδ_pos, ?_⟩
    have hcos := cos_0493pi_gt
    nlinarith
  have hnot_989 : ¬ (dml2DJacobian DMLParams.paperDefault x₀).IsMatignonStable 0.989 := by
    rw [eqStab2D_iff ⟨by norm_num, by norm_num⟩]
    rintro ⟨_, hlt⟩
    have hcos := cos_04945pi_lt
    have hcos_nn : 0 ≤ Real.cos (0.989 * Real.pi / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    nlinarith
  have hnot_1 : ¬ (dml2DJacobian DMLParams.paperDefault x₀).IsMatignonStable 1 := by
    rw [eqStab2D_iff ⟨by norm_num, by norm_num⟩]
    rintro ⟨_, hlt⟩
    have hpi2 : Real.cos (1 * Real.pi / 2) = 0 := by simp [Real.cos_pi_div_two]
    rw [hpi2, mul_zero] at hlt
    linarith
  have hβ_mem : betaStar2D DMLParams.paperDefault x₀ ∈ Ioo 0.986 0.989 := by
    have h986 : (0.986 : ℝ) < betaStar2D DMLParams.paperDefault x₀ := by
      rw [← ((betaStar2D_classification hδ_pos).2 hτ_pos.le).2 0.986 ⟨by norm_num, by norm_num⟩]
      exact hstab_986
    have h989 : betaStar2D DMLParams.paperDefault x₀ ≤ 0.989 := by
      by_contra hlt
      exact hnot_989 ((((betaStar2D_classification hδ_pos).2 hτ_pos.le).2 0.989
        ⟨by norm_num, by norm_num⟩).mpr (not_le.mp hlt))
    have h989_lt : betaStar2D DMLParams.paperDefault x₀ < 0.989 := by
      rcases eq_or_lt_of_le h989 with heq | hlt
      · exfalso
        have hcos0 : Real.cos (betaStar2D DMLParams.paperDefault x₀ * Real.pi / 2) =
            tau2D DMLParams.paperDefault x₀ /
              (2 * Real.sqrt (delta2D DMLParams.paperDefault x₀)) := by
          rw [betaStar2D_def, matignonCriticalOrder_def]
          have hr_lt : tau2D DMLParams.paperDefault x₀ /
              (2 * Real.sqrt (delta2D DMLParams.paperDefault x₀)) < 1 := by
            rw [div_lt_one (by positivity)]
            nlinarith
          have hr_nn : -1 ≤ tau2D DMLParams.paperDefault x₀ /
              (2 * Real.sqrt (delta2D DMLParams.paperDefault x₀)) := by
            have : 0 ≤ tau2D DMLParams.paperDefault x₀ /
                (2 * Real.sqrt (delta2D DMLParams.paperDefault x₀)) :=
              div_nonneg hτ_pos.le (by positivity)
            linarith
          rw [min_eq_right hr_lt.le,
            show ((2 / Real.pi) * Real.arccos _) * Real.pi / 2 = Real.arccos _ by
              field_simp [Real.pi_ne_zero],
            Real.cos_arccos hr_nn hr_lt.le]
        rw [heq] at hcos0
        have hcos := cos_04945pi_lt
        have hdiv : tau2D DMLParams.paperDefault x₀ /
            (2 * Real.sqrt (delta2D DMLParams.paperDefault x₀)) < 0.0175 := by linarith
        rw [div_lt_iff₀ (by positivity)] at hdiv
        nlinarith
      · exact hlt
    exact ⟨h986, h989_lt⟩
  exact ⟨x₀, hx₀_Ioo, heq_x₀, huniq, hτ_pos, hδ_pos, hβ_mem, hstab_986, hnot_989, hnot_1⟩

end NumericalHopfWitness

end Papers.arxiv_2502_17798

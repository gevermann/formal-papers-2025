module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumit Roy, "A mathematical model to predict
   growth and treatment for UPS cancer", arXiv:2512.21620 (v3),
   https://arxiv.org/abs/2512.21620. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2512_21620.Defs
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Analysis.ODE.Gronwall

/-!
# Preoperative Gompertz–Necrosis Tumor Growth Dynamics

This module formalizes Section 2 of Sumit Roy,
*A mathematical model to predict growth and treatment for UPS cancer* (`arXiv:2512.21620v3`,
`FINAL_afterreview2_unmarked_.tex:182-369`), analyzing the Gompertz–necrosis tumor growth ODE
`(2.1)`, finite-time extinction bounds, strict asymptotic upper bound `K - δ`, existence and
uniqueness of equilibria, basin convergence, linearized convergence rate at equilibrium, and
Table 2 parameter verification for UPS.

## Main declarations

* `gompertzReducedRhs_strictMonoOn`, `gompertzReducedRhs_strictAntiOn`,
  `gompertzReducedRhs_peak`, `gompertzReducedRhs_le_peak`: unimodal analysis of the reduced
  factor `g(V) = r_g V^{1/3} ln(K / V) - λ` with global maximum `3 r_g e^{-1} K^{1/3} - λ` at
  `V = K e^{-3}`.
* `gompertzNecrosis_cubeRoot_le`, `gompertzNecrosis_finiteTimeExtinction_of_subthreshold`,
  `gompertzNecrosis_finiteTimeExtinction_of_lt_Vmin`,
  `gompertzNecrosis_finiteTimeExtinction_of_supercritical_lam`,
  `exists_neg_net_growth_without_extinction`, `theorem_2_1_part_i_refuted`: cube-root
  differential inequality, finite-time extinction below the unstable threshold (or for
  supercritical necrosis), and global trajectory counterexample refuting the unqualified part (i)
  statement.
* `gompertzNecrosis_strict_upper_bound`, `gompertzNecrosis_eventually_le_sub_carryCap`,
  `gompertzNecrosis_eventually_le_sub_carryCap_witness`: strict trapping below `K`, uniform
  asymptotic upper bound `V(t) ≤ K - δ` and `limsup V atTop ≤ K - δ < K` (Theorem 2.1(ii)), and
  non-vacuity witness.
* `existsUnique_gompertzNecrosis_equilibria`, `gompertzNecrosis_tendsto_stable_equilibrium`:
  existence and uniqueness of `V_min ∈ (0, K e^{-3})` and `V_∞ ∈ (K e^{-3}, K)` and global
  convergence on `(V_min, K)`.
* `gompertzNecrosis_linearizedRate_eq`, `ups_table2_biphasic_witness`: linearized convergence
  rate `α = -f'(V_∞)` and Table 2 UPS parameter verification.

## Source correspondence

* Theorem 2.1 (`FINAL_afterreview2_unmarked_.tex:192-210`): `gompertzNecrosis_cubeRoot_le`,
  `gompertzNecrosis_finiteTimeExtinction_of_subthreshold`,
  `gompertzNecrosis_eventually_le_sub_carryCap`,
  `gompertzNecrosis_eventually_le_sub_carryCap_witness`,
  `exists_neg_net_growth_without_extinction`, `theorem_2_1_part_i_refuted`,
  `existsUnique_gompertzNecrosis_equilibria`, `gompertzNecrosis_strict_upper_bound`,
  `gompertzNecrosis_tendsto_stable_equilibrium`.
* Theorem 2.2 (`\label{thm_preop}`, `FINAL_afterreview2_unmarked_.tex:275-280`):
  `gompertzNecrosis_linearizedRate_eq`.
* Table 2 (`\label{tab:params}`, `FINAL_afterreview2_unmarked_.tex:351-365`):
  `ups_table2_biphasic_witness`.

## Formalization notes

In `FINAL_afterreview2_unmarked_.tex:192-208`, `v3` adds Theorem 2.1(ii) establishing
`V(t) ≤ K - δ` for all large `t` and `limsup_{t → ∞} V(t) ≤ K - δ < K` uniformly in
`V(0) ∈ (0, K)` (`gompertzNecrosis_eventually_le_sub_carryCap`). Meanwhile, Theorem 2.1(i)
(`FINAL_afterreview2_unmarked_.tex:192-196`) retains the statement that entering the region
`r_g V ln(K / V) < λ V^{2/3}` implies finite-time extinction at `V = 0`. For
`0 < λ < 3 r_g e^{-1} K^{1/3}`, that region consists of two disconnected components `(0, V_min)`
and `(V_∞, ∞)`: trajectories starting in `(V_∞, K)` have negative net growth rate yet remain
positive for all `t ≥ 0` and converge monotonically down to `V_∞ > 0`
(`exists_neg_net_growth_without_extinction`, `theorem_2_1_part_i_refuted`). Finite-time
extinction requires `V(0) < K e^{-3}` with `g(V(0)) < 0` (i.e., `V(0) ∈ (0, V_min)`), or
supercritical necrosis `λ > 3 r_g e^{-1} K^{1/3}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_21620

open Filter Set Topology
open scoped NNReal

/-! ### 1. Unimodal Analysis of the Reduced Growth Factor and Extinction Dynamics -/

/-- The reduced growth factor `g(V) = r_g V^{1/3} ln(K / V) - λ` is strictly increasing on
`(0, K e^{-3}]` whenever `r_g > 0` and `K > 0`. -/
theorem gompertzReducedRhs_strictMonoOn {r_g K : ℝ} (hr : 0 < r_g) (hK : 0 < K) (lam : ℝ) :
    StrictMonoOn (gompertzReducedRhs r_g K lam) (Ioc 0 (K * Real.exp (-3))) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioc 0 (K * Real.exp (-3)))
    (f' := fun V ↦ ((1 : ℝ) / 3) * r_g * V ^ (-(2 : ℝ) / 3) * (Real.log (K / V) - 3))
    ?_ ?_ ?_
  · intro V hV
    exact (hasDerivAt_gompertzReducedRhs hK hV.1).continuousAt.continuousWithinAt
  · intro V hV
    rw [interior_Ioc] at hV
    exact (hasDerivAt_gompertzReducedRhs hK hV.1).hasDerivWithinAt
  · intro V hV
    rw [interior_Ioc] at hV
    have hV_pos : 0 < V := hV.1
    have hlt : Real.exp 3 < K / V := by
      rw [lt_div_iff₀ hV_pos]
      have hmul : V * Real.exp 3 < (K * Real.exp (-3)) * Real.exp 3 :=
        mul_lt_mul_of_pos_right hV.2 (Real.exp_pos 3)
      have hexp : Real.exp (-3) * Real.exp 3 = 1 := by
        rw [← Real.exp_add]; simp
      linarith [show K * Real.exp (-3) * Real.exp 3 = K by rw [mul_assoc, hexp, mul_one]]
    have hlog : 3 < Real.log (K / V) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 3) hlt
    have hrpow : 0 < V ^ (-(2 : ℝ) / 3) := Real.rpow_pos_of_pos hV_pos _
    have hsub : 0 < Real.log (K / V) - 3 := sub_pos.mpr hlog
    positivity

/-- The reduced growth factor `g(V) = r_g V^{1/3} ln(K / V) - λ` is strictly decreasing on
`[K e^{-3}, ∞)` whenever `r_g > 0` and `K > 0`. -/
theorem gompertzReducedRhs_strictAntiOn {r_g K : ℝ} (hr : 0 < r_g) (hK : 0 < K) (lam : ℝ) :
    StrictAntiOn (gompertzReducedRhs r_g K lam) (Ici (K * Real.exp (-3))) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici (K * Real.exp (-3)))
    (f' := fun V ↦ ((1 : ℝ) / 3) * r_g * V ^ (-(2 : ℝ) / 3) * (Real.log (K / V) - 3))
    ?_ ?_ ?_
  · intro V hV
    have hV_pos : 0 < V := lt_of_lt_of_le (mul_pos hK (Real.exp_pos (-3))) hV
    exact (hasDerivAt_gompertzReducedRhs hK hV_pos).continuousAt.continuousWithinAt
  · intro V hV
    rw [interior_Ici] at hV
    have hV_pos : 0 < V := lt_trans (mul_pos hK (Real.exp_pos (-3))) hV
    exact (hasDerivAt_gompertzReducedRhs hK hV_pos).hasDerivWithinAt
  · intro V hV
    rw [interior_Ici] at hV
    have hV_pos : 0 < V := lt_trans (mul_pos hK (Real.exp_pos (-3))) hV
    have hlt : K / V < Real.exp 3 := by
      rw [div_lt_iff₀ hV_pos]
      have hmul : (K * Real.exp (-3)) * Real.exp 3 < V * Real.exp 3 :=
        mul_lt_mul_of_pos_right hV (Real.exp_pos 3)
      have hexp : Real.exp (-3) * Real.exp 3 = 1 := by
        rw [← Real.exp_add]; simp
      linarith [show K * Real.exp (-3) * Real.exp 3 = K by rw [mul_assoc, hexp, mul_one]]
    have hlog : Real.log (K / V) < 3 := by
      simpa [Real.log_exp] using Real.log_lt_log (div_pos hK hV_pos) hlt
    have hrpow : 0 < V ^ (-(2 : ℝ) / 3) := Real.rpow_pos_of_pos hV_pos _
    have hsub : Real.log (K / V) - 3 < 0 := sub_neg.mpr hlog
    exact mul_neg_of_pos_of_neg (by positivity) hsub

/-- At `V = K e^{-3}`, the reduced growth factor `g` attains `gompertzMaxThreshold r_g K - λ`. -/
theorem gompertzReducedRhs_peak {r_g K : ℝ} (hK : 0 < K) (lam : ℝ) :
    gompertzReducedRhs r_g K lam (K * Real.exp (-3)) = gompertzMaxThreshold r_g K - lam := by
  rw [gompertzReducedRhs_apply, gompertzMaxThreshold_def]
  have hdiv : K / (K * Real.exp (-3)) = Real.exp 3 := by
    rw [div_mul_cancel_left₀ hK.ne', Real.exp_neg, inv_inv]
  have hpow : (K * Real.exp (-3)) ^ ((1 : ℝ) / 3) = K ^ ((1 : ℝ) / 3) * Real.exp (-1) := by
    rw [Real.mul_rpow hK.le (Real.exp_pos (-3)).le, ← Real.exp_mul]
    norm_num
  rw [hdiv, Real.log_exp, hpow]
  ring

/-- Global upper bound `g(V) ≤ gompertzMaxThreshold r_g K - λ` for all `V > 0`. -/
theorem gompertzReducedRhs_le_peak {r_g K : ℝ} (hr : 0 < r_g) (hK : 0 < K) (lam : ℝ)
    {V : ℝ} (hV : 0 < V) :
    gompertzReducedRhs r_g K lam V ≤ gompertzMaxThreshold r_g K - lam := by
  rw [← gompertzReducedRhs_peak (r_g := r_g) hK lam]
  rcases le_total V (K * Real.exp (-3)) with hle | hge
  · exact (gompertzReducedRhs_strictMonoOn hr hK lam).monotoneOn
      ⟨hV, hle⟩ ⟨mul_pos hK (Real.exp_pos (-3)), le_rfl⟩ hle
  · exact (gompertzReducedRhs_strictAntiOn hr hK lam).antitoneOn le_rfl hge hge

/-- Strict upper bound `g(V) < gompertzMaxThreshold r_g K - λ` for all `V > 0` with
`V ≠ K e^{-3}`. -/
theorem gompertzReducedRhs_lt_peak {r_g K : ℝ} (hr : 0 < r_g) (hK : 0 < K) (lam : ℝ)
    {V : ℝ} (hV : 0 < V) (hne : V ≠ K * Real.exp (-3)) :
    gompertzReducedRhs r_g K lam V < gompertzMaxThreshold r_g K - lam := by
  rw [← gompertzReducedRhs_peak (r_g := r_g) hK lam]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact gompertzReducedRhs_strictMonoOn hr hK lam
      ⟨hV, hlt.le⟩ ⟨mul_pos hK (Real.exp_pos (-3)), le_rfl⟩ hlt
  · exact gompertzReducedRhs_strictAntiOn hr hK lam le_rfl hgt.le hgt

/-- At carrying capacity `V = K`, the reduced growth factor equals `-λ`. -/
theorem gompertzReducedRhs_self {r_g K : ℝ} (hK : 0 < K) (lam : ℝ) :
    gompertzReducedRhs r_g K lam K = -lam := by
  simp [gompertzReducedRhs_apply, div_self hK.ne']

/-- At carrying capacity `V = K`, the Gompertz–necrosis vector field equals `-λ K^{2/3}`. -/
theorem gompertzNecrosisRhs_self {r_g K : ℝ} (hK : 0 < K) (lam : ℝ) :
    gompertzNecrosisRhs r_g K lam K = -lam * K ^ ((2 : ℝ) / 3) := by
  rw [gompertzNecrosisRhs_eq_rpow_mul_reduced r_g K lam hK.le, gompertzReducedRhs_self hK lam]
  ring

/-- As `V → 0⁺`, the reduced growth factor `g(V)` converges to `-λ`. -/
theorem tendsto_gompertzReducedRhs_nhdsGT_zero {r_g K : ℝ} (hK : 0 < K) (lam : ℝ) :
    Tendsto (gompertzReducedRhs r_g K lam) (𝓝[>] 0) (𝓝 (-lam)) := by
  have h1 : Tendsto (fun V : ℝ ↦ V ^ ((1 : ℝ) / 3)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun V : ℝ ↦ V ^ ((1 : ℝ) / 3)) :=
      Real.continuous_rpow_const (by norm_num)
    have h0 := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [Real.zero_rpow (by norm_num : ((1 : ℝ) / 3) ≠ 0)] at h0
  have h2 : Tendsto (fun V : ℝ ↦ Real.log V * V ^ ((1 : ℝ) / 3)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_log_mul_rpow_nhdsGT_zero (by norm_num)
  have h3 : Tendsto (fun V : ℝ ↦ r_g * (Real.log K * V ^ ((1 : ℝ) / 3) -
      Real.log V * V ^ ((1 : ℝ) / 3)) - lam) (𝓝[>] 0)
      (𝓝 (r_g * (Real.log K * 0 - 0) - lam)) :=
    ((tendsto_const_nhds.mul h1).sub h2).const_mul r_g |>.sub_const lam
  have hev : (fun V : ℝ ↦ r_g * (Real.log K * V ^ ((1 : ℝ) / 3) -
      Real.log V * V ^ ((1 : ℝ) / 3)) - lam) =ᶠ[𝓝[>] 0] gompertzReducedRhs r_g K lam := by
    filter_upwards [self_mem_nhdsWithin] with V (hV : 0 < V)
    rw [gompertzReducedRhs_apply, Real.log_div hK.ne' hV.ne']
    ring
  simpa using h3.congr' hev

/-- **Cube-root differential inequality and extinction time bound**: if `V` is a positive solution
of the Gompertz–necrosis ODE on `[0, T]` with `g(V(t)) ≤ -c` for all `t ∈ [0, T]`, then
`V(T)^{1/3} ≤ V(0)^{1/3} - (c / 3) T`, forcing `T ≤ 3 V(0)^{1/3} / c` when `c > 0`. -/
theorem gompertzNecrosis_cubeRoot_le {r_g K lam c T : ℝ} {V : ℝ → ℝ} (hT : 0 ≤ T)
    (hV_pos : ∀ t ∈ Icc 0 T, 0 < V t)
    (hV_deriv : ∀ t ∈ Icc 0 T, HasDerivAt V (gompertzNecrosisRhs r_g K lam (V t)) t)
    (hg_le : ∀ t ∈ Icc 0 T, gompertzReducedRhs r_g K lam (V t) ≤ -c) :
    (V T) ^ ((1 : ℝ) / 3) ≤ (V 0) ^ ((1 : ℝ) / 3) - (c / 3) * T ∧
      (0 < c → T ≤ 3 * (V 0) ^ ((1 : ℝ) / 3) / c) := by
  let W : ℝ → ℝ := fun t ↦ (V t) ^ ((1 : ℝ) / 3) + (c / 3) * t
  have hW_deriv : ∀ t ∈ Icc 0 T, HasDerivAt W
      (((1 : ℝ) / 3) * gompertzReducedRhs r_g K lam (V t) + c / 3) t := by
    intro t ht
    have hVt := hV_pos t ht
    have hrpow : HasDerivAt (fun s ↦ (V s) ^ ((1 : ℝ) / 3))
        ((((1 : ℝ) / 3) * (V t) ^ (((1 : ℝ) / 3) - 1)) *
          gompertzNecrosisRhs r_g K lam (V t)) t :=
      (Real.hasDerivAt_rpow_const (Or.inl hVt.ne')).comp t (hV_deriv t ht)
    have hlin : HasDerivAt (fun s ↦ (c / 3) * s) (c / 3) t := by
      simpa using (hasDerivAt_id t).const_mul (c / 3)
    refine (hrpow.add hlin).congr_deriv ?_
    rw [gompertzNecrosisRhs_eq_rpow_mul_reduced r_g K lam hVt.le]
    have hexp : ((1 : ℝ) / 3) - 1 = -(2 : ℝ) / 3 := by norm_num
    have hcancel : (V t) ^ (-(2 : ℝ) / 3) * (V t) ^ ((2 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add hVt]; norm_num
    calc
      ((1 : ℝ) / 3) * (V t) ^ (((1 : ℝ) / 3) - 1) *
          ((V t) ^ ((2 : ℝ) / 3) * gompertzReducedRhs r_g K lam (V t)) + c / 3
          = ((1 : ℝ) / 3) * ((V t) ^ (-(2 : ℝ) / 3) * (V t) ^ ((2 : ℝ) / 3)) *
              gompertzReducedRhs r_g K lam (V t) + c / 3 := by rw [hexp]; ring
      _ = ((1 : ℝ) / 3) * gompertzReducedRhs r_g K lam (V t) + c / 3 := by rw [hcancel, mul_one]
  have hW_anti : AntitoneOn W (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (f' := fun t ↦ ((1 : ℝ) / 3) * gompertzReducedRhs r_g K lam (V t) + c / 3) ?_ ?_ ?_
    · exact fun t ht ↦ (hW_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hW_deriv t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      have hgt := hg_le t (interior_subset ht)
      linarith
  have hWT : W T ≤ W 0 := hW_anti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  have hmain : (V T) ^ ((1 : ℝ) / 3) ≤ (V 0) ^ ((1 : ℝ) / 3) - (c / 3) * T := by
    dsimp [W] at hWT
    linarith
  refine ⟨hmain, fun hc ↦ ?_⟩
  have hVT_pos : 0 < (V T) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (hV_pos T ⟨hT, le_rfl⟩) _
  rw [le_div_iff₀ hc]
  linarith

/-- **Sub-threshold finite-time extinction**: if `0 < V(0) < K e^{-3}` and `g(V(0)) < 0`, then
any positive solution on `[0, T]` remains decreasing (`V(t) ≤ V(0)`) with `g(V(t)) ≤ g(V(0)) < 0`
and terminates before `T ≤ 3 V(0)^{1/3} / (-g(V(0)))`. -/
theorem gompertzNecrosis_finiteTimeExtinction_of_subthreshold {r_g K lam T : ℝ} {V : ℝ → ℝ}
    (hr : 0 < r_g) (hK : 0 < K) (hT : 0 ≤ T)
    (hV0_mem : V 0 ∈ Ioo 0 (K * Real.exp (-3)))
    (hg0 : gompertzReducedRhs r_g K lam (V 0) < 0)
    (hV_pos : ∀ t ∈ Icc 0 T, 0 < V t)
    (hV_deriv : ∀ t ∈ Icc 0 T, HasDerivAt V (gompertzNecrosisRhs r_g K lam (V t)) t) :
    (∀ t ∈ Icc 0 T, V t ≤ V 0 ∧ gompertzReducedRhs r_g K lam (V t) ≤
      gompertzReducedRhs r_g K lam (V 0)) ∧
      T ≤ 3 * (V 0) ^ ((1 : ℝ) / 3) / (-gompertzReducedRhs r_g K lam (V 0)) := by
  have hV_cont : ContinuousOn V (Icc 0 T) :=
    fun t ht ↦ (hV_deriv t ht).continuousAt.continuousWithinAt
  have hV_le_V0 : ∀ t ∈ Icc 0 T, V t ≤ V 0 := by
    intro t ht
    by_contra hnot
    have hgt : V 0 < V t := not_le.mp hnot
    have hg_cont : ContinuousAt (gompertzReducedRhs r_g K lam) (V 0) :=
      (hasDerivAt_gompertzReducedRhs hK hV0_mem.1).continuousAt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hg_cont
      ((-gompertzReducedRhs r_g K lam (V 0)) / 2) (by linarith)
    let B : ℝ := min (V 0 + δ / 2) ((V 0 + V t) / 2)
    have hV0_lt_B : V 0 < B := lt_min (by linarith) (by linarith)
    have hB_lt_Vt : B < V t := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hB_lt_δ : B < V 0 + δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let S₁ : Set ℝ := {s ∈ Icc 0 t | V s ≤ V 0}
    have hS₁ : IsClosed S₁ :=
      (hV_cont.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    let t₁ : ℝ := sSup S₁
    have ht₁ : t₁ ∈ S₁ := hS₁.csSup_mem ⟨0, ⟨le_rfl, ht.1⟩, le_rfl⟩ ⟨t, fun _ hs ↦ hs.1.2⟩
    have ht₁_lt_t : t₁ < t := lt_of_le_of_ne ht₁.1.2 (fun h ↦ by linarith [h ▸ ht₁.2])
    let S₂ : Set ℝ := {s ∈ Icc t₁ t | B ≤ V s}
    have hS₂ : IsClosed S₂ :=
      (hV_cont.mono fun _ (hu : _ ∈ Icc t₁ t) ↦ ⟨ht₁.1.1.trans hu.1, hu.2.trans ht.2⟩)
        |>.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let t₂ : ℝ := sInf S₂
    have ht₂ : t₂ ∈ S₂ :=
      hS₂.csInf_mem ⟨t, ⟨ht₁_lt_t.le, le_rfl⟩, hB_lt_Vt.le⟩ ⟨t₁, fun _ hs ↦ hs.1.1⟩
    have ht₁_lt_t₂ : t₁ < t₂ := lt_of_le_of_ne ht₂.1.1 (fun h ↦ by linarith [h ▸ ht₂.2, ht₁.2])
    have hsub : Icc t₁ t₂ ⊆ Icc 0 T :=
      fun _ hu ↦ ⟨ht₁.1.1.trans hu.1, (hu.2.trans ht₂.1.2).trans ht.2⟩
    have hanti : AntitoneOn V (Icc t₁ t₂) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₁ t₂)
        (f' := fun s ↦ gompertzNecrosisRhs r_g K lam (V s))
        (hV_cont.mono hsub) (fun s hs ↦ (hV_deriv s (hsub (interior_subset hs))).hasDerivWithinAt)
        ?_
      intro s hs
      rw [interior_Icc] at hs
      have hs_mem : s ∈ Icc t₁ t₂ := Ioo_subset_Icc_self hs
      have hVs_lt_B : V s < B := by
        by_contra hge
        have hmem_S₂ : s ∈ S₂ := ⟨⟨hs.1.le, hs.2.le.trans ht₂.1.2⟩, not_lt.mp hge⟩
        exact (not_le_of_gt hs.2) (csInf_le ⟨t₁, fun _ h ↦ h.1.1⟩ hmem_S₂)
      have hVs_pos : 0 < V s := hV_pos s (hsub hs_mem)
      have hVs_gt_V0 : V 0 < V s := by
        by_contra hle
        have hmem_S₁ : s ∈ S₁ := ⟨⟨ht₁.1.1.trans hs.1.le, hs.2.le.trans ht₂.1.2⟩,
          not_lt.mp hle⟩
        exact (not_le_of_gt hs.1) (le_csSup ⟨t, fun _ h ↦ h.1.2⟩ hmem_S₁)
      have hdist : dist (V s) (V 0) < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hVs_gt_V0)]
        linarith
      have hg_neg : gompertzReducedRhs r_g K lam (V s) ≤ 0 := by
        have hb := hball hdist
        rw [Real.dist_eq] at hb
        linarith [(abs_lt.mp hb).2]
      rw [gompertzNecrosisRhs_eq_rpow_mul_reduced r_g K lam hVs_pos.le]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hVs_pos.le _) hg_neg
    have hVt₂_le : V t₂ ≤ V t₁ := hanti ⟨le_rfl, ht₁_lt_t₂.le⟩ ⟨ht₁_lt_t₂.le, le_rfl⟩ ht₁_lt_t₂.le
    linarith [ht₁.2, ht₂.2]
  have hg_le : ∀ t ∈ Icc 0 T,
      gompertzReducedRhs r_g K lam (V t) ≤ gompertzReducedRhs r_g K lam (V 0) := by
    intro t ht
    exact (gompertzReducedRhs_strictMonoOn hr hK lam).monotoneOn
      ⟨hV_pos t ht, (hV_le_V0 t ht).trans hV0_mem.2.le⟩
      ⟨hV0_mem.1, hV0_mem.2.le⟩ (hV_le_V0 t ht)
  have hc_pos : 0 < -gompertzReducedRhs r_g K lam (V 0) := neg_pos.mpr hg0
  have hT_bound := (gompertzNecrosis_cubeRoot_le hT hV_pos hV_deriv
    (fun t ht ↦ by linarith [hg_le t ht])).2 hc_pos
  exact ⟨fun t ht ↦ ⟨hV_le_V0 t ht, hg_le t ht⟩, hT_bound⟩

/-- **Finite-time extinction below the unstable equilibrium `V_min`**: if `V_min ∈ (0, K e^{-3})`
satisfies `g(V_min) = 0` and `0 < V(0) < V_min`, then `g(V(0)) < 0`, every positive trajectory on
`[0, T]` remains decreasing (`V(t) ≤ V(0)`) with `g(V(t)) ≤ g(V(0)) < 0`, and
`T ≤ 3 V(0)^{1/3} / (-g(V(0)))`. -/
theorem gompertzNecrosis_finiteTimeExtinction_of_lt_Vmin {r_g K lam V_min T : ℝ} {V : ℝ → ℝ}
    (hr : 0 < r_g) (hK : 0 < K)
    (hVmin_mem : V_min ∈ Ioo 0 (K * Real.exp (-3)))
    (hVmin_g : gompertzReducedRhs r_g K lam V_min = 0)
    (hT : 0 ≤ T)
    (hV0_mem : V 0 ∈ Ioo 0 V_min)
    (hV_pos : ∀ t ∈ Icc 0 T, 0 < V t)
    (hV_deriv : ∀ t ∈ Icc 0 T, HasDerivAt V (gompertzNecrosisRhs r_g K lam (V t)) t) :
    gompertzReducedRhs r_g K lam (V 0) < 0 ∧
      (∀ t ∈ Icc 0 T, V t ≤ V 0 ∧ gompertzReducedRhs r_g K lam (V t) ≤
        gompertzReducedRhs r_g K lam (V 0)) ∧
      T ≤ 3 * (V 0) ^ ((1 : ℝ) / 3) / (-gompertzReducedRhs r_g K lam (V 0)) := by
  have hV0_sub : V 0 ∈ Ioo 0 (K * Real.exp (-3)) :=
    ⟨hV0_mem.1, hV0_mem.2.trans hVmin_mem.2⟩
  have hg0 : gompertzReducedRhs r_g K lam (V 0) < 0 :=
    (gompertzReducedRhs_strictMonoOn hr hK lam
      ⟨hV0_sub.1, hV0_sub.2.le⟩ ⟨hVmin_mem.1, hVmin_mem.2.le⟩ hV0_mem.2).trans_eq hVmin_g
  exact ⟨hg0, gompertzNecrosis_finiteTimeExtinction_of_subthreshold
    hr hK hT hV0_sub hg0 hV_pos hV_deriv⟩

/-- **Unconditional finite-time extinction under supercritical necrosis**: when
`λ > 3 r_g e^{-1} K^{1/3}`, every positive trajectory terminates before
`T ≤ 3 V(0)^{1/3} / (λ - 3 r_g e^{-1} K^{1/3})`. -/
theorem gompertzNecrosis_finiteTimeExtinction_of_supercritical_lam {r_g K lam T : ℝ} {V : ℝ → ℝ}
    (hr : 0 < r_g) (hK : 0 < K) (hlam : gompertzMaxThreshold r_g K < lam) (hT : 0 ≤ T)
    (hV_pos : ∀ t ∈ Icc 0 T, 0 < V t)
    (hV_deriv : ∀ t ∈ Icc 0 T, HasDerivAt V (gompertzNecrosisRhs r_g K lam (V t)) t) :
    T ≤ 3 * (V 0) ^ ((1 : ℝ) / 3) / (lam - gompertzMaxThreshold r_g K) := by
  have hc : 0 < lam - gompertzMaxThreshold r_g K := sub_pos.mpr hlam
  refine (gompertzNecrosis_cubeRoot_le hT hV_pos hV_deriv (fun t ht ↦ ?_)).2 hc
  linarith [gompertzReducedRhs_le_peak hr hK lam (hV_pos t ht)]

/-! ### 2. Equilibria, Strict Upper Bound `< K`, and Basin Convergence -/

/-- **Existence and uniqueness of equilibria**: for `0 < λ < 3 r_g e^{-1} K^{1/3}`, there exist
a unique unstable threshold `V_min ∈ (0, K e^{-3})` and a unique stable equilibrium
`V_∞ ∈ (K e^{-3}, K)` where `gompertzNecrosisRhs` vanishes, with `g(V) > 0` precisely on
`(V_min, V_∞)`. -/
theorem existsUnique_gompertzNecrosis_equilibria {r_g K lam : ℝ}
    (hr : 0 < r_g) (hK : 0 < K) (hlam_pos : 0 < lam)
    (hlam_lt : lam < gompertzMaxThreshold r_g K) :
    ∃ V_min ∈ Ioo 0 (K * Real.exp (-3)), ∃ V_inf ∈ Ioo (K * Real.exp (-3)) K,
      gompertzReducedRhs r_g K lam V_min = 0 ∧
      gompertzNecrosisRhs r_g K lam V_min = 0 ∧
      gompertzReducedRhs r_g K lam V_inf = 0 ∧
      gompertzNecrosisRhs r_g K lam V_inf = 0 ∧
      (∀ V > 0, gompertzNecrosisRhs r_g K lam V = 0 ↔ V = V_min ∨ V = V_inf) ∧
      (∀ V > 0, 0 < gompertzReducedRhs r_g K lam V ↔ V ∈ Ioo V_min V_inf) := by
  let Vpeak : ℝ := K * Real.exp (-3)
  have hVpeak_pos : 0 < Vpeak := mul_pos hK (Real.exp_pos (-3))
  have hVpeak_lt_K : Vpeak < K := by
    have hexp : Real.exp (-3) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    simpa [Vpeak] using mul_lt_mul_of_pos_left hexp hK
  have hg_peak : 0 < gompertzReducedRhs r_g K lam Vpeak := by
    rw [gompertzReducedRhs_peak hK lam]; linarith
  have hg_K : gompertzReducedRhs r_g K lam K < 0 := by
    rw [gompertzReducedRhs_self hK lam]; linarith
  obtain ⟨a, ha_neg, ha_Ioo⟩ :=
    ((tendsto_gompertzReducedRhs_nhdsGT_zero (r_g := r_g) hK lam).eventually
      (Iio_mem_nhds (neg_lt_zero.mpr hlam_pos)) |>.and (Ioo_mem_nhdsGT hVpeak_pos)).exists
  have hg_cont : ContinuousOn (gompertzReducedRhs r_g K lam) (Ioi 0) :=
    fun V hV ↦ (hasDerivAt_gompertzReducedRhs hK hV).continuousAt.continuousWithinAt
  obtain ⟨V_min, hVmin_Ioo, hVmin_g⟩ := intermediate_value_Ioo ha_Ioo.2.le
    (hg_cont.mono fun u (hu : u ∈ Icc a Vpeak) ↦ lt_of_lt_of_le ha_Ioo.1 hu.1) ⟨ha_neg, hg_peak⟩
  obtain ⟨V_inf, hVinf_Ioo, hVinf_neg_g⟩ := intermediate_value_Ioo hVpeak_lt_K.le
    (hg_cont.neg.mono fun u (hu : u ∈ Icc Vpeak K) ↦ lt_of_lt_of_le hVpeak_pos hu.1)
    ⟨neg_lt_zero.mpr hg_peak, neg_pos.mpr hg_K⟩
  have hVinf_g : gompertzReducedRhs r_g K lam V_inf = 0 := neg_eq_zero.mp hVinf_neg_g
  have hVmin_mem : V_min ∈ Ioo 0 Vpeak := ⟨ha_Ioo.1.trans hVmin_Ioo.1, hVmin_Ioo.2⟩
  have hVinf_mem : V_inf ∈ Ioo Vpeak K := hVinf_Ioo
  have hVmin_f : gompertzNecrosisRhs r_g K lam V_min = 0 := by
    rw [gompertzNecrosisRhs_eq_rpow_mul_reduced r_g K lam hVmin_mem.1.le, hVmin_g, mul_zero]
  have hVinf_f : gompertzNecrosisRhs r_g K lam V_inf = 0 := by
    rw [gompertzNecrosisRhs_eq_rpow_mul_reduced r_g K lam (hVpeak_pos.trans hVinf_mem.1).le,
      hVinf_g, mul_zero]
  have hsign : ∀ V > 0,
      (V < V_min → gompertzReducedRhs r_g K lam V < 0) ∧
      (V ∈ Ioo V_min V_inf → 0 < gompertzReducedRhs r_g K lam V) ∧
      (V_inf < V → gompertzReducedRhs r_g K lam V < 0) := by
    intro V hV
    refine ⟨fun hlt ↦ ?_, fun hmem ↦ ?_, fun hgt ↦ ?_⟩
    · rw [← hVmin_g]
      exact gompertzReducedRhs_strictMonoOn hr hK lam
        ⟨hV, (hlt.trans hVmin_mem.2).le⟩ ⟨hVmin_mem.1, hVmin_mem.2.le⟩ hlt
    · rcases le_total V Vpeak with hle | hge
      · rw [← hVmin_g]
        exact gompertzReducedRhs_strictMonoOn hr hK lam
          ⟨hVmin_mem.1, hVmin_mem.2.le⟩ ⟨hV, hle⟩ hmem.1
      · rw [← hVinf_g]
        exact gompertzReducedRhs_strictAntiOn hr hK lam hge
          (hVinf_mem.1.le) hmem.2
    · rw [← hVinf_g]
      exact gompertzReducedRhs_strictAntiOn hr hK lam
        hVinf_mem.1.le (hVinf_mem.1.le.trans hgt.le) hgt
  refine ⟨V_min, hVmin_mem, V_inf, hVinf_mem, hVmin_g, hVmin_f, hVinf_g, hVinf_f, ?_, ?_⟩
  · intro V hV
    rw [gompertzNecrosisRhs_eq_rpow_mul_reduced r_g K lam hV.le,
      mul_eq_zero, or_iff_right (Real.rpow_pos_of_pos hV _).ne']
    constructor
    · intro hg0
      by_contra hne
      push Not at hne
      rcases lt_or_gt_of_ne hne.1 with hlt1 | hgt1
      · linarith [(hsign V hV).1 hlt1]
      · rcases lt_or_gt_of_ne hne.2 with hlt2 | hgt2
        · linarith [(hsign V hV).2.1 ⟨hgt1, hlt2⟩]
        · linarith [(hsign V hV).2.2 hgt2]
    · rintro (rfl | rfl) <;> assumption
  · intro V hV
    constructor
    · intro hgpos
      by_contra hnot
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hnot
      rcases hnot with hle1 | hge2
      · rcases eq_or_lt_of_le hle1 with rfl | hlt1
        · linarith
        · linarith [(hsign V hV).1 hlt1]
      · rcases eq_or_lt_of_le hge2 with rfl | hgt2
        · linarith
        · linarith [(hsign V hV).2.2 hgt2]
    · exact (hsign V hV).2.1

/-- Helper: strict scalar barrier comparison on `[0, ∞)`. -/
private lemma lt_of_hasDerivWithinAt_neg_of_ge_Ici {y y' : ℝ → ℝ} {B : ℝ}
    (hyd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt y (y' s) (Ici 0) s)
    (hy0 : y 0 < B) (hdec : ∀ s ∈ Ici (0 : ℝ), B ≤ y s → y' s < 0) :
    ∀ t ∈ Ici (0 : ℝ), y t < B := by
  intro t ht
  by_contra hnot
  have hyt : B ≤ y t := not_lt.mp hnot
  have hy_cont : ContinuousOn y (Icc 0 t) :=
    fun s hs ↦ (hyd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  let S : Set ℝ := {s ∈ Icc 0 t | B ≤ y s}
  have hS : IsClosed S := hy_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tstar : ℝ := sInf S
  have htstar : tstar ∈ S := hS.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hyt⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have htstar_pos : 0 < tstar :=
    lt_of_le_of_ne htstar.1.1 (fun h ↦ by linarith [h ▸ htstar.2])
  have hd_at : HasDerivAt y (y' tstar) tstar :=
    (hyd tstar htstar.1.1).hasDerivAt (Ici_mem_nhds htstar_pos)
  have hslope : Tendsto (slope y tstar) (𝓝[<] tstar) (𝓝 (y' tstar)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd_at).mono_left
      (nhdsWithin_mono tstar (fun _ (hr : _ < tstar) ↦ ne_of_lt hr))
  have hneg : y' tstar < 0 := hdec tstar htstar.1.1 htstar.2
  obtain ⟨s, hs_lt, hs_Ioo⟩ :=
    ((hslope.eventually (Iio_mem_nhds hneg)).and (Ioo_mem_nhdsLT htstar_pos)).exists
  have hs_mem : s ∈ S := by
    refine ⟨⟨hs_Ioo.1.le, hs_Ioo.2.le.trans htstar.1.2⟩, ?_⟩
    rw [slope_def_field] at hs_lt
    have hsub_neg : s - tstar < 0 := sub_neg.mpr hs_Ioo.2
    have hnum_pos : 0 < y s - y tstar := by
      by_contra hle
      have : 0 ≤ (y s - y tstar) / (s - tstar) :=
        div_nonneg_of_nonpos (not_lt.mp hle) hsub_neg.le
      linarith
    linarith [htstar.2]
  exact (not_le_of_gt hs_Ioo.2) (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ hs_mem)

/-- Helper: nonstrict scalar barrier comparison on `[a, b]`. -/
private lemma le_of_hasDerivWithinAt_nonpos_of_gt_Icc {y y' : ℝ → ℝ} {a b B : ℝ}
    (hy : ContinuousOn y (Icc a b))
    (hyd : ∀ s ∈ Ico a b, HasDerivWithinAt y (y' s) (Ici s) s)
    (hya : y a ≤ B) (hdec : ∀ s ∈ Ico a b, B < y s → y' s ≤ 0) :
    ∀ t ∈ Icc a b, y t ≤ B := by
  intro t ht
  by_contra hnot
  have hyt : B < y t := not_le.mp hnot
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  let S : Set ℝ := {s ∈ Icc a t | y s ≤ B}
  have hS : IsClosed S := (hy.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tstar : ℝ := sSup S
  have htstar : tstar ∈ S := hS.csSup_mem ⟨a, ⟨le_rfl, ht.1⟩, hya⟩ ⟨t, fun _ hs ↦ hs.1.2⟩
  have hlt : tstar < t := lt_of_le_of_ne htstar.1.2 (fun h ↦ by linarith [h ▸ htstar.2])
  have hgt_after : ∀ s ∈ Ioc tstar t, B < y s := fun s hs ↦ by
    by_contra hle
    exact (not_le_of_gt hs.1)
      (le_csSup ⟨t, fun _ h ↦ h.1.2⟩ ⟨⟨htstar.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hle⟩)
  have hle_c : ∀ c ∈ Ioo tstar t, y t ≤ y c := fun c hc ↦ by
    have h := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
      (hy.mono (fun _ hr ↦ ⟨htstar.1.1.trans (hc.1.le.trans hr.1), hr.2.trans ht.2⟩))
      (fun s hs ↦ hyd s ⟨htstar.1.1.trans (hc.1.le.trans hs.1), lt_of_lt_of_le hs.2 ht.2⟩)
      (fun s hs ↦ by
        simp only [neg_zero, zero_mul]
        exact hdec s ⟨htstar.1.1.trans (hc.1.le.trans hs.1), lt_of_lt_of_le hs.2 ht.2⟩
          (hgt_after s ⟨hc.1.trans_le hs.1, hs.2.le⟩))
      ⟨hc.2.le, le_rfl⟩
    simpa only [zero_mul, neg_zero, Real.exp_zero, mul_one] using h
  have htend : Tendsto y (𝓝[>] tstar) (𝓝 (y tstar)) :=
    (hy tstar (hsub htstar.1)).mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hlt)
        fun s hs ↦ ⟨htstar.1.1.trans hs.1.le, hs.2.le.trans ht.2⟩))
  have hyt_le : y t ≤ y tstar :=
    ge_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsGT hlt) hle_c)
  linarith [htstar.2]

/-- Helper: nonstrict scalar barrier comparison on `[a, ∞)`. -/
private lemma le_of_hasDerivWithinAt_nonpos_of_gt_Ici {y y' : ℝ → ℝ} {a B : ℝ}
    (hy : ContinuousOn y (Ici a))
    (hyd : ∀ s ∈ Ici a, HasDerivWithinAt y (y' s) (Ici s) s)
    (hya : y a ≤ B) (hdec : ∀ s ∈ Ici a, B < y s → y' s ≤ 0) :
    ∀ t ∈ Ici a, y t ≤ B := fun t ht ↦
  le_of_hasDerivWithinAt_nonpos_of_gt_Icc (hy.mono Icc_subset_Ici_self)
    (fun s hs ↦ hyd s hs.1) hya (fun s hs hgt ↦ hdec s hs.1 hgt) t ⟨ht, le_rfl⟩

/-- **Strict upper bound `< K`**: any trajectory starting with `V(0) < K` remains strictly below
`K` for all `t ≥ 0` whenever `r_g, K, λ > 0`. -/
theorem gompertzNecrosis_strict_upper_bound {r_g K lam : ℝ} {V : ℝ → ℝ}
    (hr : 0 < r_g) (hK : 0 < K) (hlam : 0 < lam) (hV0 : V 0 < K)
    (hV_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt V (gompertzNecrosisRhs r_g K lam (V t)) (Ici 0) t) :
    ∀ t ∈ Ici (0 : ℝ), V t < K := by
  refine lt_of_hasDerivWithinAt_neg_of_ge_Ici hV_deriv hV0 fun s _ hge ↦ ?_
  have hVs_pos : 0 < V s := lt_of_lt_of_le hK hge
  rw [gompertzNecrosisRhs_eq_rpow_mul_reduced r_g K lam hVs_pos.le, gompertzReducedRhs_apply]
  have hdiv : K / V s ≤ 1 := (div_le_one hVs_pos).mpr hge
  have hlog : Real.log (K / V s) ≤ 0 := Real.log_nonpos (div_pos hK hVs_pos).le hdiv
  have hg_neg : r_g * (V s) ^ ((1 : ℝ) / 3) * Real.log (K / V s) - lam < 0 := by
    have hnonpos : r_g * (V s) ^ ((1 : ℝ) / 3) * Real.log (K / V s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hr.le (Real.rpow_nonneg hVs_pos.le _)) hlog
    linarith
  exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hVs_pos _) hg_neg

/-- Helper: `gompertzNecrosisRhs r_g K lam` is Lipschitz on any compact interval
`[a, b] ⊆ (0, ∞)`. -/
private lemma lipschitzOnWith_gompertzNecrosisRhs {r_g K lam a b : ℝ}
    (hK : 0 < K) (ha : 0 < a) (hab : a ≤ b) :
    ∃ L : ℝ≥0, LipschitzOnWith L (gompertzNecrosisRhs r_g K lam) (Icc a b) := by
  let f' : ℝ → ℝ :=
    fun x ↦ r_g * Real.log (K / x) - r_g - ((2 : ℝ) / 3) * lam * x ^ (-(1 : ℝ) / 3)
  have hf'_cont : ContinuousOn f' (Icc a b) := by
    have hdiv : ContinuousOn (fun x : ℝ ↦ K / x) (Icc a b) :=
      continuousOn_const.div continuousOn_id (fun _ hx ↦ (ha.trans_le hx.1).ne')
    have hlog : ContinuousOn (fun x : ℝ ↦ Real.log (K / x)) (Icc a b) :=
      hdiv.log (fun _ hx ↦ (div_pos hK (ha.trans_le hx.1)).ne')
    have hrpow : ContinuousOn (fun x : ℝ ↦ x ^ (-(1 : ℝ) / 3)) (Icc a b) :=
      continuousOn_id.rpow_const (fun _ hx ↦ Or.inl (ha.trans_le hx.1).ne')
    exact ((continuousOn_const.mul hlog).sub continuousOn_const).sub
      (continuousOn_const.mul hrpow)
  obtain ⟨x₀, _, hx₀⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩ hf'_cont.nnNorm
  refine ⟨‖f' x₀‖₊, Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc a b)
    (fun x hx ↦ (hasDerivAt_gompertzNecrosisRhs hK (ha.trans_le hx.1)).hasDerivWithinAt)
    (fun x hx ↦ hx₀ hx)⟩

/-- Helper: a monotone bounded trajectory of `gompertzNecrosisRhs` in `(V_min, V_inf]` converges
to `V_inf`. -/
private lemma tendsto_of_monotone_Ioc {r_g K lam V_min V_inf : ℝ} {V : ℝ → ℝ}
    (hK : 0 < K) (hV_pos : ∀ t ∈ Ici (0 : ℝ), 0 < V t)
    (hV_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt V (gompertzNecrosisRhs r_g K lam (V t)) (Ici 0) t)
    (hV_mem : ∀ t ∈ Ici (0 : ℝ), V t ∈ Ioc V_min V_inf)
    (hV_mono : MonotoneOn V (Ici 0))
    (hg_pos_on : ∀ x ∈ Ioo V_min V_inf, 0 < gompertzReducedRhs r_g K lam x) :
    Tendsto V atTop (𝓝 V_inf) := by
  let W : ℝ → ℝ := fun t ↦ V (max t 0)
  have hW_mono : Monotone W := fun a b hab ↦
    hV_mono (le_max_right a 0) (le_max_right b 0) (max_le_max_right 0 hab)
  have hW_bdd : BddAbove (range W) := ⟨V_inf, by
    rintro _ ⟨t, rfl⟩; exact (hV_mem (max t 0) (le_max_right t 0)).2⟩
  let L : ℝ := sSup (range W)
  have hL_tend : Tendsto V atTop (𝓝 L) := (tendsto_atTop_ciSup hW_mono hW_bdd).congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by simp [W, max_eq_left ht])
  have hW0 : W 0 = V 0 := by simp [W]
  have hL_ge : V_min < L := lt_of_lt_of_le (hV_mem 0 le_rfl).1 (hW0 ▸ le_csSup hW_bdd ⟨0, rfl⟩)
  have hL_le : L ≤ V_inf := csSup_le ⟨W 0, 0, rfl⟩ (by
    rintro _ ⟨t, rfl⟩; exact (hV_mem (max t 0) (le_max_right t 0)).2)
  rcases eq_or_lt_of_le hL_le with rfl | hL_lt
  · exact hL_tend
  · exfalso
    have hL_pos : 0 < L := lt_of_lt_of_le (hV_pos 0 le_rfl) (hW0 ▸ le_csSup hW_bdd ⟨0, rfl⟩)
    have hfL_pos : 0 < gompertzNecrosisRhs r_g K lam L := by
      rw [gompertzNecrosisRhs_eq_rpow_mul_reduced r_g K lam hL_pos.le]
      exact mul_pos (Real.rpow_pos_of_pos hL_pos _) (hg_pos_on L ⟨hL_ge, hL_lt⟩)
    let c : ℝ := gompertzNecrosisRhs r_g K lam L / 2
    have hc_pos : 0 < c := half_pos hfL_pos
    have hf_cont :=
      (hasDerivAt_gompertzNecrosisRhs (r := r_g) (lam := lam) hK hL_pos).continuousAt.tendsto.comp
        hL_tend
    obtain ⟨T₀, hT₀⟩ :=
      eventually_atTop.mp (hf_cont.eventually (Ioi_mem_nhds (half_lt_self hfL_pos)))
    let T : ℝ := max T₀ 0
    have hT_nonneg : 0 ≤ T := le_max_right _ _
    let t₁ : ℝ := T + (V_inf - V T + 1) / c
    have hT_lt_t₁ : T < t₁ := by
      have : 0 < (V_inf - V T + 1) / c := div_pos (by linarith [(hV_mem T hT_nonneg).2]) hc_pos
      linarith
    obtain ⟨ξ, hξ, hslope⟩ :=
      exists_hasDerivAt_eq_slope V (gompertzNecrosisRhs r_g K lam ∘ V) hT_lt_t₁
      (fun s hs ↦ ((hV_deriv s (hT_nonneg.trans hs.1)).continuousWithinAt).mono
        (fun u hu ↦ hT_nonneg.trans hu.1))
      (fun s hs ↦ (hV_deriv s (hT_nonneg.trans hs.1.le)).hasDerivAt
        (Ici_mem_nhds (lt_of_le_of_lt hT_nonneg hs.1)))
    dsimp only [Function.comp_apply] at hslope
    have hfξ : c < gompertzNecrosisRhs r_g K lam (V ξ) :=
      hT₀ ξ ((le_max_left T₀ 0).trans hξ.1.le)
    rw [eq_div_iff (sub_ne_zero.mpr hT_lt_t₁.ne')] at hslope
    have hprod := mul_le_mul_of_nonneg_right hfξ.le (sub_nonneg.mpr hT_lt_t₁.le)
    have hc_eq : c * (t₁ - T) = V_inf - V T + 1 := by
      dsimp [t₁]; rw [add_sub_cancel_left, mul_div_cancel₀ _ hc_pos.ne']
    linarith [(hV_mem t₁ (hT_nonneg.trans hT_lt_t₁.le)).2]

/-- Helper: an antitone bounded trajectory of `gompertzNecrosisRhs` in `[V_inf, K)` converges
to `V_inf`. -/
private lemma tendsto_of_antitone_Ico {r_g K lam V_inf : ℝ} {V : ℝ → ℝ}
    (hK : 0 < K) (hVinf_pos : 0 < V_inf)
    (hV_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt V (gompertzNecrosisRhs r_g K lam (V t)) (Ici 0) t)
    (hV_ge : ∀ t ∈ Ici (0 : ℝ), V_inf ≤ V t)
    (hV_anti : AntitoneOn V (Ici 0))
    (hg_neg_on : ∀ x > V_inf, gompertzReducedRhs r_g K lam x < 0) :
    Tendsto V atTop (𝓝 V_inf) := by
  let W : ℝ → ℝ := fun t ↦ V (max t 0)
  have hW_anti : Antitone W := fun a b hab ↦
    hV_anti (le_max_right a 0) (le_max_right b 0) (max_le_max_right 0 hab)
  have hW_bdd : BddBelow (range W) := ⟨V_inf, by
    rintro _ ⟨t, rfl⟩; exact hV_ge (max t 0) (le_max_right t 0)⟩
  let L : ℝ := sInf (range W)
  have hL_tend : Tendsto V atTop (𝓝 L) := (tendsto_atTop_ciInf hW_anti hW_bdd).congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by simp [W, max_eq_left ht])
  have hL_ge : V_inf ≤ L := le_csInf ⟨W 0, 0, rfl⟩ (by
    rintro _ ⟨t, rfl⟩; exact hV_ge (max t 0) (le_max_right t 0))
  rcases eq_or_lt_of_le hL_ge with rfl | hL_gt
  · exact hL_tend
  · exfalso
    have hL_pos : 0 < L := hVinf_pos.trans hL_gt
    have hfL_neg : gompertzNecrosisRhs r_g K lam L < 0 := by
      rw [gompertzNecrosisRhs_eq_rpow_mul_reduced r_g K lam hL_pos.le]
      exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hL_pos _) (hg_neg_on L hL_gt)
    let c : ℝ := -gompertzNecrosisRhs r_g K lam L / 2
    have hc_pos : 0 < c := half_pos (neg_pos.mpr hfL_neg)
    have hf_cont :=
      (hasDerivAt_gompertzNecrosisRhs (r := r_g) (lam := lam) hK hL_pos).continuousAt.tendsto.comp
        hL_tend
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
      (hf_cont.eventually (Iio_mem_nhds
        (by change gompertzNecrosisRhs r_g K lam L < -(-gompertzNecrosisRhs r_g K lam L / 2)
            linarith [hfL_neg])))
    let T : ℝ := max T₀ 0
    have hT_nonneg : 0 ≤ T := le_max_right _ _
    let t₁ : ℝ := T + (V T - V_inf + 1) / c
    have hT_lt_t₁ : T < t₁ := by
      have : 0 < (V T - V_inf + 1) / c := div_pos (by linarith [hV_ge T hT_nonneg]) hc_pos
      linarith
    obtain ⟨ξ, hξ, hslope⟩ :=
      exists_hasDerivAt_eq_slope V (gompertzNecrosisRhs r_g K lam ∘ V) hT_lt_t₁
      (fun s hs ↦ ((hV_deriv s (hT_nonneg.trans hs.1)).continuousWithinAt).mono
        (fun u hu ↦ hT_nonneg.trans hu.1))
      (fun s hs ↦ (hV_deriv s (hT_nonneg.trans hs.1.le)).hasDerivAt
        (Ici_mem_nhds (lt_of_le_of_lt hT_nonneg hs.1)))
    dsimp only [Function.comp_apply] at hslope
    have hfξ : gompertzNecrosisRhs r_g K lam (V ξ) < -c :=
      hT₀ ξ ((le_max_left T₀ 0).trans hξ.1.le)
    rw [eq_div_iff (sub_ne_zero.mpr hT_lt_t₁.ne')] at hslope
    have hprod := mul_le_mul_of_nonneg_right hfξ.le (sub_nonneg.mpr hT_lt_t₁.le)
    have hc_eq : (-c) * (t₁ - T) = -(V T - V_inf + 1) := by
      dsimp [t₁]; rw [add_sub_cancel_left, neg_mul, mul_div_cancel₀ _ hc_pos.ne']
    linarith [hV_ge t₁ (hT_nonneg.trans hT_lt_t₁.le)]

/-- **Basin of attraction and strict asymptotic upper bound**: for `r_g, K, λ > 0` and equilibria
`V_min ∈ (0, K e^{-3})`, `V_∞ ∈ (K e^{-3}, K)` of `g`, any positive solution starting in
`(V_min, K)` remains strictly below `K` and converges to `V_∞`,
so `limsup_{t → ∞} V(t) = V_∞ < K`. -/
theorem gompertzNecrosis_tendsto_stable_equilibrium {r_g K lam V_min V_inf : ℝ} {V : ℝ → ℝ}
    (hr : 0 < r_g) (hK : 0 < K) (hlam_pos : 0 < lam)
    (hVmin_mem : V_min ∈ Ioo 0 (K * Real.exp (-3)))
    (hVinf_mem : V_inf ∈ Ioo (K * Real.exp (-3)) K)
    (hVmin_g : gompertzReducedRhs r_g K lam V_min = 0)
    (hVinf_g : gompertzReducedRhs r_g K lam V_inf = 0)
    (hV0_mem : V 0 ∈ Ioo V_min K)
    (hV_pos : ∀ t ∈ Ici (0 : ℝ), 0 < V t)
    (hV_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt V (gompertzNecrosisRhs r_g K lam (V t)) (Ici 0) t) :
    (∀ t ∈ Ici (0 : ℝ), V t < K) ∧
      Tendsto V atTop (𝓝 V_inf) ∧
      limsup V atTop = V_inf ∧
      limsup V atTop < K := by
  have hlt_K : ∀ t ∈ Ici (0 : ℝ), V t < K :=
    gompertzNecrosis_strict_upper_bound hr hK hlam_pos hV0_mem.2 hV_deriv
  have hVpeak_pos : 0 < K * Real.exp (-3) := mul_pos hK (Real.exp_pos (-3))
  have hVinf_pos : 0 < V_inf := hVpeak_pos.trans hVinf_mem.1
  have hg_pos_on : ∀ x ∈ Ioo V_min V_inf, 0 < gompertzReducedRhs r_g K lam x := by
    intro x hx
    rcases le_total x (K * Real.exp (-3)) with hle | hge
    · rw [← hVmin_g]
      exact gompertzReducedRhs_strictMonoOn hr hK lam
        ⟨hVmin_mem.1, hVmin_mem.2.le⟩ ⟨hVmin_mem.1.trans hx.1, hle⟩ hx.1
    · rw [← hVinf_g]
      exact gompertzReducedRhs_strictAntiOn hr hK lam hge hVinf_mem.1.le hx.2
  have hg_neg_on : ∀ x > V_inf, gompertzReducedRhs r_g K lam x < 0 := by
    intro x hx
    rw [← hVinf_g]
    exact gompertzReducedRhs_strictAntiOn hr hK lam
      hVinf_mem.1.le (hVinf_mem.1.le.trans hx.le) hx
  have hV_cont : ContinuousOn V (Ici 0) :=
    fun t ht ↦ (hV_deriv t ht).continuousWithinAt
  have hV_rderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt V (gompertzNecrosisRhs r_g K lam (V t)) (Ici t) t :=
    fun t ht ↦ (hV_deriv t ht).mono (Ici_subset_Ici.mpr ht)
  have htend : Tendsto V atTop (𝓝 V_inf) := by
    rcases lt_trichotomy (V 0) V_inf with hlt | heq | hgt
    · have hle_Vinf : ∀ t ∈ Ici (0 : ℝ), V t ≤ V_inf := by
        refine le_of_hasDerivWithinAt_nonpos_of_gt_Ici
          hV_cont hV_rderiv hlt.le fun s hs hgt_s ↦ ?_
        have hVs := hV_pos s hs
        rw [gompertzNecrosisRhs_eq_rpow_mul_reduced r_g K lam hVs.le]
        exact mul_nonpos_of_nonneg_of_nonpos
          (Real.rpow_nonneg hVs.le _) (hg_neg_on (V s) hgt_s).le
      have hneg_trap := ODE.antitoneOn_of_hasDerivWithinAt_nonpos_below_barrier
        (V := fun t ↦ -V t) (V' := fun t ↦ -gompertzNecrosisRhs r_g K lam (V t))
        (a := 0) (B := -V_min) hV_cont.neg (fun s hs ↦ (hV_rderiv s hs).neg)
        (by linarith [hV0_mem.1]) fun s hs hle_neg ↦ by
          have hVs_ge : V_min ≤ V s := by linarith
          have hVs_le : V s ≤ V_inf := hle_Vinf s hs
          have hVs := hV_pos s hs
          have hf_nn : 0 ≤ gompertzNecrosisRhs r_g K lam (V s) := by
            rcases eq_or_lt_of_le hVs_ge with hEq1 | hgt1
            · rw [← hEq1, gompertzNecrosisRhs_eq_rpow_mul_reduced r_g K lam hVmin_mem.1.le,
                hVmin_g, mul_zero]
            · rcases eq_or_lt_of_le hVs_le with hEq2 | hlt2
              · rw [hEq2, gompertzNecrosisRhs_eq_rpow_mul_reduced r_g K lam hVinf_pos.le,
                  hVinf_g, mul_zero]
              · rw [gompertzNecrosisRhs_eq_rpow_mul_reduced r_g K lam hVs.le]
                exact mul_nonneg (Real.rpow_nonneg hVs.le _) (hg_pos_on (V s) ⟨hgt1, hlt2⟩).le
          linarith
      have hmono : MonotoneOn V (Ici 0) := fun s hs t ht hst ↦ by
        have := hneg_trap.2 hs ht hst
        linarith
      exact tendsto_of_monotone_Ioc hK hV_pos hV_deriv
        (fun t ht ↦ ⟨by linarith [hneg_trap.1 t ht], hle_Vinf t ht⟩) hmono hg_pos_on
    · have heq_Ici : ∀ t ∈ Ici (0 : ℝ), V t = V_inf := by
        intro t ht
        obtain ⟨s₀, hs₀, hs₀_min⟩ := isCompact_Icc.exists_isMinOn
          ⟨(0 : ℝ), le_rfl, ht⟩ (hV_cont.mono Icc_subset_Ici_self)
        let a_lo : ℝ := min (V s₀) V_inf
        have ha_pos : 0 < a_lo := lt_min (hV_pos s₀ hs₀.1) hVinf_pos
        have ha_le : a_lo ≤ K := (min_le_right _ _).trans hVinf_mem.2.le
        obtain ⟨L, hLip⟩ :=
          lipschitzOnWith_gompertzNecrosisRhs (r_g := r_g) (lam := lam) hK ha_pos ha_le
        have hVinf_mem_Icc : V_inf ∈ Icc a_lo K := ⟨min_le_right _ _, hVinf_mem.2.le⟩
        have hVinf_f : gompertzNecrosisRhs r_g K lam V_inf = 0 := by
          rw [gompertzNecrosisRhs_eq_rpow_mul_reduced r_g K lam hVinf_pos.le, hVinf_g, mul_zero]
        let E : ℝ → ℝ := fun s ↦ V s - V_inf
        let E' : ℝ → ℝ := fun s ↦ gompertzNecrosisRhs r_g K lam (V s)
        have hE_zero := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
          (K := (L : ℝ)) (a := 0) (b := t) (c := 0) (f := E) (f' := E')
          (fun s hs ↦ ((hV_deriv s hs.1).mono Icc_subset_Ici_self).sub_const V_inf)
          (fun s hs ↦ by
            have hVs_mem : V s ∈ Icc a_lo K :=
              ⟨(min_le_left _ _).trans (hs₀_min hs), (hlt_K s hs.1).le⟩
            have hdist := hLip.dist_le_mul (V s) hVs_mem V_inf hVinf_mem_Icc
            simpa only [E, E', hVinf_f, Real.dist_eq, Real.norm_eq_abs, sub_zero] using hdist)
          ⟨le_rfl, ht⟩ (by simp [E, heq]) t ⟨ht, le_rfl⟩
        exact sub_eq_zero.mp hE_zero
      exact tendsto_const_nhds.congr'
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (heq_Ici t ht).symm)
    · have hge_Vinf : ∀ t ∈ Ici (0 : ℝ), V_inf ≤ V t := by
        intro t ht
        by_contra hnot
        have hlt_inf : V t < V_inf := not_le.mp hnot
        have hsub : Icc 0 t ⊆ Ici 0 := fun _ hu ↦ hu.1
        let S : Set ℝ := {s ∈ Icc 0 t | V_inf ≤ V s}
        have hS : IsClosed S :=
          (hV_cont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
        let tstar : ℝ := sSup S
        have htstar : tstar ∈ S := hS.csSup_mem ⟨0, ⟨le_rfl, ht⟩, by linarith⟩
          ⟨t, fun _ hs ↦ hs.1.2⟩
        have htstar_lt : tstar < t :=
          lt_of_le_of_ne htstar.1.2 (fun h ↦ by linarith [h ▸ htstar.2])
        let B : ℝ := max ((V_min + V_inf) / 2) ((V t + V_inf) / 2)
        have hB_gt_Vmin : V_min < B :=
          lt_of_lt_of_le (by linarith [hVmin_mem.2, hVinf_mem.1]) (le_max_left _ _)
        have hB_lt_Vinf : B < V_inf :=
          max_lt (by linarith [hVmin_mem.2, hVinf_mem.1]) (by linarith)
        have hVt_lt_B : V t < B := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        let S₂ : Set ℝ := {s ∈ Icc tstar t | V s ≤ B}
        have hS₂ : IsClosed S₂ :=
          (hV_cont.mono fun _ (hu : _ ∈ Icc tstar t) ↦ htstar.1.1.trans hu.1)
            |>.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
        let t₂ : ℝ := sInf S₂
        have ht₂ : t₂ ∈ S₂ :=
          hS₂.csInf_mem ⟨t, ⟨htstar_lt.le, le_rfl⟩, hVt_lt_B.le⟩ ⟨tstar, fun _ hs ↦ hs.1.1⟩
        have htstar_lt_t₂ : tstar < t₂ :=
          lt_of_le_of_ne ht₂.1.1 (fun h ↦ by linarith [h ▸ ht₂.2, htstar.2])
        have hmono : MonotoneOn V (Icc tstar t₂) := by
          refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc tstar t₂)
            (hV_cont.mono fun _ hu ↦ htstar.1.1.trans hu.1)
            (fun s hs ↦ by
              rw [interior_Icc] at hs
              exact ((hV_deriv s (htstar.1.1.trans hs.1.le)).hasDerivAt
                (Ici_mem_nhds (lt_of_le_of_lt htstar.1.1 hs.1))).hasDerivWithinAt)
            ?_
          intro s hs
          rw [interior_Icc] at hs
          have hVs_lt_inf : V s < V_inf := by
            by_contra hge
            exact (not_le_of_gt hs.1)
              (le_csSup ⟨t, fun _ h ↦ h.1.2⟩
                ⟨⟨htstar.1.1.trans hs.1.le, hs.2.le.trans ht₂.1.2⟩, not_lt.mp hge⟩)
          have hVs_gt_B : B < V s := by
            by_contra hle
            exact (not_le_of_gt hs.2)
              (csInf_le ⟨tstar, fun _ h ↦ h.1.1⟩
                ⟨⟨hs.1.le, hs.2.le.trans ht₂.1.2⟩, not_lt.mp hle⟩)
          have hVs := hV_pos s (htstar.1.1.trans hs.1.le)
          rw [gompertzNecrosisRhs_eq_rpow_mul_reduced r_g K lam hVs.le]
          exact mul_nonneg (Real.rpow_nonneg hVs.le _)
            (hg_pos_on (V s) ⟨hB_gt_Vmin.trans hVs_gt_B, hVs_lt_inf⟩).le
        have hle_t₂ := hmono ⟨le_rfl, htstar_lt_t₂.le⟩ ⟨htstar_lt_t₂.le, le_rfl⟩ htstar_lt_t₂.le
        linarith [htstar.2, ht₂.2]
      have hanti : AntitoneOn V (Ici 0) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
          (f' := fun s ↦ gompertzNecrosisRhs r_g K lam (V s)) hV_cont
          (fun s hs ↦ ((hV_deriv s (interior_subset hs)).hasDerivAt
            (Ici_mem_nhds (by rwa [interior_Ici] at hs))).hasDerivWithinAt) ?_
        intro s hs
        rw [interior_Ici] at hs
        have hVs := hV_pos s hs.le
        rcases eq_or_lt_of_le (hge_Vinf s hs.le) with hEq | hgt_inf
        · rw [← hEq, gompertzNecrosisRhs_eq_rpow_mul_reduced r_g K lam hVinf_pos.le,
            hVinf_g, mul_zero]
        · rw [gompertzNecrosisRhs_eq_rpow_mul_reduced r_g K lam hVs.le]
          exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hVs.le _)
            (hg_neg_on (V s) hgt_inf).le
      exact tendsto_of_antitone_Ico hK hVinf_pos hV_deriv hge_Vinf hanti hg_neg_on
  refine ⟨hlt_K, htend, htend.limsup_eq, ?_⟩
  rw [htend.limsup_eq]
  exact hVinf_mem.2

/-- **Uniform strict asymptotic bound below carrying capacity (`v3` Theorem 2.1(ii))**: for
`r_g, K, λ > 0`, there exists `δ ∈ (0, K)` independent of `V(0)` such that every nonnegative
solution starting in `(0, K)` eventually satisfies `V(t) ≤ K - δ` and `limsup V atTop ≤ K - δ`. -/
theorem gompertzNecrosis_eventually_le_sub_carryCap {r_g K lam : ℝ}
    (hr : 0 < r_g) (hK : 0 < K) (hlam : 0 < lam) :
    ∃ δ ∈ Ioo (0 : ℝ) K, ∀ V : ℝ → ℝ,
      V 0 ∈ Ioo 0 K →
      (∀ t ∈ Ici (0 : ℝ), 0 ≤ V t ∧
        HasDerivWithinAt V (gompertzNecrosisRhs r_g K lam (V t)) (Ici 0) t) →
      (∀ᶠ t in atTop, V t ≤ K - δ) ∧ limsup V atTop ≤ K - δ := by
  let c : ℝ := lam * K ^ ((2 : ℝ) / 3) / 2
  have hc_pos : 0 < c := by positivity
  have hfK : gompertzNecrosisRhs r_g K lam K = -2 * c := by
    rw [gompertzNecrosisRhs_self hK lam]
    dsimp [c]
    ring
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp
    (hasDerivAt_gompertzNecrosisRhs (r := r_g) (lam := lam) hK hK).continuousAt c hc_pos
  let δ : ℝ := min (r / 2) (K / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (half_pos hK)
  have hδ_lt_K : δ < K := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hK)
  have hf_Icc : ∀ x ∈ Icc (K - δ) K, gompertzNecrosisRhs r_g K lam x ≤ -c := by
    intro x hx
    have hdist : dist x K < r := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2)]
      linarith [hx.1, min_le_left (r / 2) (K / 2)]
    have hb := hr_ball hdist
    rw [Real.dist_eq, hfK] at hb
    linarith [(abs_lt.mp hb).2]
  refine ⟨δ, ⟨hδ_pos, hδ_lt_K⟩, fun V hV0 hV ↦ ?_⟩
  have hV_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt V (gompertzNecrosisRhs r_g K lam (V t)) (Ici 0) t :=
    fun t ht ↦ (hV t ht).2
  have hV_lt_K : ∀ t ∈ Ici (0 : ℝ), V t < K :=
    gompertzNecrosis_strict_upper_bound hr hK hlam hV0.2 hV_deriv
  have hV_cont : ContinuousOn V (Ici 0) :=
    fun t ht ↦ (hV_deriv t ht).continuousWithinAt
  have hhit : ∃ T ∈ Ici (0 : ℝ), V T ≤ K - δ := by
    by_contra hnot
    push Not at hnot
    let T : ℝ := (V 0 - (K - δ) + 1) / c
    have hT_pos : 0 < T := div_pos (by linarith [hnot 0 le_rfl]) hc_pos
    let W : ℝ → ℝ := fun t ↦ V t + c * t
    have hW_anti : AntitoneOn W (Icc 0 T) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
        (f' := fun s ↦ gompertzNecrosisRhs r_g K lam (V s) + c)
        ((hV_cont.mono Icc_subset_Ici_self).add (continuousOn_const.mul continuousOn_id))
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Icc] at hs
        have hs_at : HasDerivAt V (gompertzNecrosisRhs r_g K lam (V s)) s :=
          (hV_deriv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
        have hlin : HasDerivAt (fun y ↦ c * y) c s := by
          simpa using (hasDerivAt_id s).const_mul c
        exact (hs_at.add hlin).hasDerivWithinAt
      · rw [interior_Icc] at hs
        have hVs_mem : V s ∈ Icc (K - δ) K :=
          ⟨(hnot s hs.1.le).le, (hV_lt_K s hs.1.le).le⟩
        linarith [hf_Icc (V s) hVs_mem]
    have hWT := hW_anti ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩ hT_pos.le
    have hcT : c * T = V 0 - (K - δ) + 1 := by
      dsimp [T]
      rw [mul_div_cancel₀ _ hc_pos.ne']
    dsimp [W] at hWT
    linarith [hnot T hT_pos.le]
  obtain ⟨T, hT_ge, hVT⟩ := hhit
  have hle_after : ∀ t ∈ Ici T, V t ≤ K - δ := by
    refine le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      (hV_cont.mono (Ici_subset_Ici.mpr hT_ge))
      (fun s hs ↦ (hV_deriv s (hT_ge.trans hs)).mono (Ici_subset_Ici.mpr (hT_ge.trans hs)))
      hVT fun s hs hgt ↦ ?_
    exact (hf_Icc (V s) ⟨hgt.le, (hV_lt_K s (hT_ge.trans hs)).le⟩).trans (by linarith)
  have hev : ∀ᶠ t in atTop, V t ≤ K - δ :=
    (eventually_ge_atTop T).mono fun t ht ↦ hle_after t ht
  have hcobdd : atTop.IsCoboundedUnder (· ≤ ·) V :=
    Filter.IsCoboundedUnder.of_frequently_ge (a := 0)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hV t ht).1).frequently
  exact ⟨hev, Filter.limsup_le_of_le hcobdd hev⟩

/-- **Counterexample to unconditional extinction**: when `0 < λ < 3 r_g e^{-1} K^{1/3}`, there
exists an initial volume `V₀ ∈ (V_∞, K)` where the net growth rate `f(V₀) < 0` is strictly
negative, yet a global positive trajectory starting at `V₀` stays above `V_∞ > 0` and converges to
`V_∞` rather than going extinct. -/
theorem exists_neg_net_growth_without_extinction {r_g K lam : ℝ}
    (hr : 0 < r_g) (hK : 0 < K) (hlam_pos : 0 < lam)
    (hlam_lt : lam < gompertzMaxThreshold r_g K) :
    ∃ V_inf ∈ Ioo (K * Real.exp (-3)) K, ∃ V₀ ∈ Ioo V_inf K,
      gompertzNecrosisRhs r_g K lam V₀ < 0 ∧
      ∃ V : ℝ → ℝ, V 0 = V₀ ∧
        (∀ t ∈ Ici (0 : ℝ), V t ∈ Ico V_inf K ∧
          HasDerivAt V (gompertzNecrosisRhs r_g K lam (V t)) t) ∧
        Tendsto V atTop (𝓝 V_inf) := by
  obtain ⟨V_min, hVmin_mem, V_inf, hVinf_mem, hVmin_g, _, hVinf_g, _, _, _⟩ :=
    existsUnique_gompertzNecrosis_equilibria hr hK hlam_pos hlam_lt
  have hVpeak_pos : 0 < K * Real.exp (-3) := mul_pos hK (Real.exp_pos (-3))
  have hVinf_pos : 0 < V_inf := hVpeak_pos.trans hVinf_mem.1
  let V₀ : ℝ := (V_inf + K) / 2
  have hV₀_mem : V₀ ∈ Ioo V_inf K := ⟨by dsimp [V₀]; linarith [hVinf_mem.2],
    by dsimp [V₀]; linarith [hVinf_mem.2]⟩
  have hV₀_pos : 0 < V₀ := hVinf_pos.trans hV₀_mem.1
  have hg_neg_above : ∀ x > V_inf, gompertzReducedRhs r_g K lam x < 0 := by
    intro x hx
    rw [← hVinf_g]
    exact gompertzReducedRhs_strictAntiOn hr hK lam
      hVinf_mem.1.le (hVinf_mem.1.le.trans hx.le) hx
  have hfV₀_neg : gompertzNecrosisRhs r_g K lam V₀ < 0 := by
    rw [gompertzNecrosisRhs_eq_rpow_mul_reduced r_g K lam hV₀_pos.le]
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hV₀_pos _) (hg_neg_above V₀ hV₀_mem.1)
  obtain ⟨L, hLip_on⟩ :=
    lipschitzOnWith_gompertzNecrosisRhs (r_g := r_g) (lam := lam) hK hVinf_pos hV₀_mem.1.le
  let clamp : ℝ → ℝ := fun x ↦ max V_inf (min x V₀)
  have hclamp_mem : ∀ x, clamp x ∈ Icc V_inf V₀ := fun x ↦
    ⟨le_max_left _ _, max_le hV₀_mem.1.le (min_le_right _ _)⟩
  have hclamp_eq : ∀ x ∈ Icc V_inf V₀, clamp x = x := fun x hx ↦ by
    dsimp [clamp]
    rw [min_eq_left hx.2, max_eq_right hx.1]
  have hclamp_lip : LipschitzWith 1 clamp :=
    (LipschitzWith.id.min_const V₀).const_max V_inf
  let v_clamp : ℝ → ℝ := fun x ↦ gompertzNecrosisRhs r_g K lam (clamp x)
  have hv_lip : LipschitzWith L v_clamp := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have h1 := hLip_on.dist_le_mul (clamp x) (hclamp_mem x) (clamp y) (hclamp_mem y)
    have h2 := hclamp_lip.dist_le_mul x y
    simp only [NNReal.coe_one, one_mul] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 L.coe_nonneg)
  let V : ℝ → ℝ := ODE.globalSolution v_clamp hv_lip V₀
  have hV0 : V 0 = V₀ := ODE.globalSolution_zero v_clamp hv_lip V₀
  have hV_cderiv : ∀ t : ℝ, HasDerivAt V (v_clamp (V t)) t :=
    ODE.hasDerivAt_globalSolution v_clamp hv_lip V₀
  have hV_cont : ContinuousOn V (Ici 0) :=
    (ODE.continuous_globalSolution_apply v_clamp hv_lip V₀).continuousOn
  have hV_le_V₀ : ∀ t ∈ Ici (0 : ℝ), V t ≤ V₀ := by
    refine le_of_hasDerivWithinAt_nonpos_of_gt_Ici hV_cont
      (fun s _ ↦ (hV_cderiv s).hasDerivWithinAt) hV0.le fun s _ hgt ↦ ?_
    have hclamp_s : clamp (V s) = V₀ := by
      dsimp [clamp]
      rw [min_eq_right hgt.le, max_eq_right hV₀_mem.1.le]
    simpa [v_clamp, hclamp_s] using hfV₀_neg.le
  have hV_ge_Vinf : ∀ t ∈ Ici (0 : ℝ), V_inf ≤ V t := by
    have hneg_le : ∀ t ∈ Ici (0 : ℝ), -V t ≤ -V_inf := by
      refine le_of_hasDerivWithinAt_nonpos_of_gt_Ici hV_cont.neg
        (fun s _ ↦ (hV_cderiv s).neg.hasDerivWithinAt) (by linarith [hV0, hV₀_mem.1])
        fun s _ hgt ↦ ?_
      have hlt : V s < V_inf := by linarith
      have hclamp_s : clamp (V s) = V_inf := by
        dsimp [clamp]
        rw [min_eq_left (hlt.le.trans hV₀_mem.1.le), max_eq_left hlt.le]
      have hfv : gompertzNecrosisRhs r_g K lam V_inf = 0 := by
        rw [gompertzNecrosisRhs_eq_rpow_mul_reduced r_g K lam hVinf_pos.le, hVinf_g, mul_zero]
      simp only [v_clamp, hclamp_s, hfv, neg_zero, le_refl]
    exact fun t ht ↦ by linarith [hneg_le t ht]
  have hV_deriv_at : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt V (gompertzNecrosisRhs r_g K lam (V t)) t := by
    intro t ht
    have hmem : V t ∈ Icc V_inf V₀ := ⟨hV_ge_Vinf t ht, hV_le_V₀ t ht⟩
    have hveq : v_clamp (V t) = gompertzNecrosisRhs r_g K lam (V t) := by
      dsimp [v_clamp]
      rw [hclamp_eq (V t) hmem]
    exact hveq ▸ hV_cderiv t
  have hV_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt V (gompertzNecrosisRhs r_g K lam (V t)) (Ici 0) t :=
    fun t ht ↦ (hV_deriv_at t ht).hasDerivWithinAt
  have hV0_mem' : V 0 ∈ Ioo V_min K := by
    rw [hV0]
    exact ⟨(hVmin_mem.2.trans hVinf_mem.1).trans hV₀_mem.1, hV₀_mem.2⟩
  have hmain := gompertzNecrosis_tendsto_stable_equilibrium hr hK hlam_pos
    hVmin_mem hVinf_mem hVmin_g hVinf_g hV0_mem'
    (fun t ht ↦ hVinf_pos.trans_le (hV_ge_Vinf t ht)) hV_deriv
  exact ⟨V_inf, hVinf_mem, V₀, hV₀_mem, hfV₀_neg, V, hV0,
    fun t ht ↦ ⟨⟨hV_ge_Vinf t ht, hmain.1 t ht⟩, hV_deriv_at t ht⟩, hmain.2.1⟩

/-- **Non-vacuity witness for Theorem 2.1(ii)**: concrete `(r_g, K, lam, V)` satisfying all
standing hypotheses and conclusions of `gompertzNecrosis_eventually_le_sub_carryCap`. -/
theorem gompertzNecrosis_eventually_le_sub_carryCap_witness :
    ∃ (r_g K lam : ℝ) (V : ℝ → ℝ),
      0 < r_g ∧ 0 < K ∧ 0 < lam ∧
      V 0 ∈ Ioo 0 K ∧
      (∀ t ∈ Ici (0 : ℝ), 0 ≤ V t ∧
        HasDerivWithinAt V (gompertzNecrosisRhs r_g K lam (V t)) (Ici 0) t) ∧
      ∃ δ ∈ Ioo (0 : ℝ) K, (∀ᶠ t in atTop, V t ≤ K - δ) ∧ limsup V atTop ≤ K - δ := by
  have hK : (0 : ℝ) < Real.exp 3 := Real.exp_pos 3
  have hthresh : gompertzMaxThreshold 1 (Real.exp 3) = 3 := by
    rw [gompertzMaxThreshold_def]
    have hpow : (Real.exp 3) ^ ((1 : ℝ) / 3) = Real.exp 1 := by
      rw [← Real.exp_mul]; norm_num
    have hexp : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    rw [hpow, mul_one, mul_assoc, hexp, mul_one]
  obtain ⟨V_inf, hVinf_mem, V₀, hV₀_mem, _, V, hV0, hV_sol, _⟩ :=
    exists_neg_net_growth_without_extinction zero_lt_one hK zero_lt_one
      (by rw [hthresh]; norm_num)
  have hVinf_pos : 0 < V_inf := (mul_pos hK (Real.exp_pos (-3))).trans hVinf_mem.1
  have hV0_Ioo : V 0 ∈ Ioo 0 (Real.exp 3) := by
    rw [hV0]
    exact ⟨hVinf_pos.trans hV₀_mem.1, hV₀_mem.2⟩
  have hV_cond : ∀ t ∈ Ici (0 : ℝ), 0 ≤ V t ∧
      HasDerivWithinAt V (gompertzNecrosisRhs 1 (Real.exp 3) 1 (V t)) (Ici 0) t :=
    fun t ht ↦ ⟨(hVinf_pos.trans_le (hV_sol t ht).1.1).le, (hV_sol t ht).2.hasDerivWithinAt⟩
  obtain ⟨δ, hδ, hforall⟩ := gompertzNecrosis_eventually_le_sub_carryCap zero_lt_one hK zero_lt_one
  exact ⟨1, Real.exp 3, 1, V, zero_lt_one, hK, zero_lt_one, hV0_Ioo, hV_cond,
    δ, hδ, hforall V hV0_Ioo hV_cond⟩

/-- **Refutation of verbatim `v3` Theorem 2.1(i)**: under only `r_g, K, λ > 0`, entering the
region `r_g V ln(K / V) < λ V^{2/3}` does not force finite-time extinction at `V = 0`; there exists
a global positive solution starting in that region that remains strictly positive for all `t ≥ 0`
and converges to `V_∞ > 0`. -/
theorem theorem_2_1_part_i_refuted :
    ∃ r_g K lam : ℝ,
      0 < r_g ∧ 0 < K ∧ 0 < lam ∧
      ∃ V₀ > 0,
        r_g * V₀ * Real.log (K / V₀) < lam * V₀ ^ ((2 : ℝ) / 3) ∧
        ∃ V : ℝ → ℝ,
          V 0 = V₀ ∧
          (∀ t ≥ 0, 0 < V t ∧ HasDerivAt V (gompertzNecrosisRhs r_g K lam (V t)) t) ∧
          ∃ V_inf > 0, Tendsto V atTop (𝓝 V_inf) := by
  have hK : (0 : ℝ) < Real.exp 3 := Real.exp_pos 3
  have hthresh : gompertzMaxThreshold 1 (Real.exp 3) = 3 := by
    rw [gompertzMaxThreshold_def]
    have hpow : (Real.exp 3) ^ ((1 : ℝ) / 3) = Real.exp 1 := by
      rw [← Real.exp_mul]; norm_num
    have hexp : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    rw [hpow, mul_one, mul_assoc, hexp, mul_one]
  obtain ⟨V_inf, hVinf_mem, V₀, hV₀_mem, hfV₀_neg, V, hV0, hV_sol, htend⟩ :=
    exists_neg_net_growth_without_extinction zero_lt_one hK zero_lt_one
      (by rw [hthresh]; norm_num)
  have hVinf_pos : 0 < V_inf := (mul_pos hK (Real.exp_pos (-3))).trans hVinf_mem.1
  have hV₀_pos : 0 < V₀ := hVinf_pos.trans hV₀_mem.1
  have hlt : 1 * V₀ * Real.log (Real.exp 3 / V₀) < 1 * V₀ ^ ((2 : ℝ) / 3) := by
    rw [gompertzNecrosisRhs_apply] at hfV₀_neg
    linarith
  exact ⟨1, Real.exp 3, 1, zero_lt_one, hK, zero_lt_one, V₀, hV₀_pos, hlt, V, hV0,
    fun t ht ↦ ⟨hVinf_pos.trans_le (hV_sol t ht).1.1, (hV_sol t ht).2⟩, V_inf, hVinf_pos, htend⟩

/-! ### 3. Linearized Decay Rate at Equilibrium and Table 2 Parameters -/

/-- **Equilibrium identity and linearized convergence rate**: at any positive equilibrium `V_∞ > 0`
of `gompertzNecrosisRhs r_g K lam` (`r_g, K, lam > 0`), the linearized decay rate
`α = -f'(V_∞)` satisfies both `α = r_g - (1 / 3) λ V_∞^{-1/3}` and
`α = r_g (1 - (1 / 3) ln(K / V_∞))`, and `α > 0` whenever `V_∞ > K e^{-3}`. -/
theorem gompertzNecrosis_linearizedRate_eq {r_g K lam V_inf : ℝ}
    (hr : 0 < r_g) (hK : 0 < K) (hV : 0 < V_inf)
    (heq : gompertzNecrosisRhs r_g K lam V_inf = 0) :
    let alpha : ℝ :=
      -(r_g * Real.log (K / V_inf) - r_g - ((2 : ℝ) / 3) * lam * V_inf ^ (-(1 : ℝ) / 3))
    r_g * Real.log (K / V_inf) = lam * V_inf ^ (-(1 : ℝ) / 3) ∧
      HasDerivAt (gompertzNecrosisRhs r_g K lam) (-alpha) V_inf ∧
      alpha = r_g - ((1 : ℝ) / 3) * lam * V_inf ^ (-(1 : ℝ) / 3) ∧
      alpha = r_g * (1 - ((1 : ℝ) / 3) * Real.log (K / V_inf)) ∧
      (K * Real.exp (-3) < V_inf → 0 < alpha) := by
  intro alpha
  have hlog_eq : r_g * Real.log (K / V_inf) = lam * V_inf ^ (-(1 : ℝ) / 3) := by
    have hg0 : gompertzReducedRhs r_g K lam V_inf = 0 := by
      rw [gompertzNecrosisRhs_eq_rpow_mul_reduced r_g K lam hV.le, mul_eq_zero] at heq
      exact heq.resolve_left (Real.rpow_pos_of_pos hV _).ne'
    rw [gompertzReducedRhs_apply, sub_eq_zero] at hg0
    have hmul := congrArg (· * V_inf ^ (-(1 : ℝ) / 3)) hg0
    have hcancel : V_inf ^ ((1 : ℝ) / 3) * V_inf ^ (-(1 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add hV]; norm_num
    calc
      r_g * Real.log (K / V_inf)
          = r_g * (V_inf ^ ((1 : ℝ) / 3) * V_inf ^ (-(1 : ℝ) / 3)) * Real.log (K / V_inf) := by
              rw [hcancel, mul_one]
      _ = (r_g * V_inf ^ ((1 : ℝ) / 3) * Real.log (K / V_inf)) * V_inf ^ (-(1 : ℝ) / 3) := by ring
      _ = lam * V_inf ^ (-(1 : ℝ) / 3) := hmul
  have hderiv : HasDerivAt (gompertzNecrosisRhs r_g K lam) (-alpha) V_inf := by
    convert hasDerivAt_gompertzNecrosisRhs (r := r_g) (lam := lam) hK hV using 1
    dsimp [alpha]; ring
  have halpha1 : alpha = r_g - ((1 : ℝ) / 3) * lam * V_inf ^ (-(1 : ℝ) / 3) := by
    dsimp [alpha]
    rw [hlog_eq]
    ring
  have halpha2 : alpha = r_g * (1 - ((1 : ℝ) / 3) * Real.log (K / V_inf)) := by
    calc
      alpha = r_g - ((1 : ℝ) / 3) * (lam * V_inf ^ (-(1 : ℝ) / 3)) := by rw [halpha1]; ring
      _ = r_g - ((1 : ℝ) / 3) * (r_g * Real.log (K / V_inf)) := by rw [← hlog_eq]
      _ = r_g * (1 - ((1 : ℝ) / 3) * Real.log (K / V_inf)) := by ring
  refine ⟨hlog_eq, hderiv, halpha1, halpha2, fun hV_gt ↦ ?_⟩
  rw [halpha2]
  have hdiv_lt : K / V_inf < Real.exp 3 := by
    rw [div_lt_iff₀ hV]
    have hmul : (K * Real.exp (-3)) * Real.exp 3 < V_inf * Real.exp 3 :=
      mul_lt_mul_of_pos_right hV_gt (Real.exp_pos 3)
    have hexp : Real.exp (-3) * Real.exp 3 = 1 := by rw [← Real.exp_add]; simp
    linarith [show K * Real.exp (-3) * Real.exp 3 = K by rw [mul_assoc, hexp, mul_one]]
  have hlog_lt : Real.log (K / V_inf) < 3 := by
    simpa [Real.log_exp] using Real.log_lt_log (div_pos hK hV) hdiv_lt
  have hpos : 0 < 1 - ((1 : ℝ) / 3) * Real.log (K / V_inf) := by linarith
  exact mul_pos hr hpos

/-- **Table 2 UPS parameter regime witness**: the UPS parameters
`(r_g, K, λ) = (0.108, 1800, 0.026)` from Table 2 satisfy `0 < r_g`, `0 < K`, `0 < λ`, and the
subcritical biphasic condition `λ < 3 r_g e^{-1} K^{1/3}`, so
`existsUnique_gompertzNecrosis_equilibria` and `exists_neg_net_growth_without_extinction` apply
directly to UPS. -/
theorem ups_table2_biphasic_witness :
    let r_g : ℝ := 0.108
    let K : ℝ := 1800
    let lam : ℝ := 0.026
    0 < r_g ∧ 0 < K ∧ 0 < lam ∧ lam < gompertzMaxThreshold r_g K := by
  intro r_g K lam
  refine ⟨by norm_num [r_g], by norm_num [K], by norm_num [lam], ?_⟩
  rw [gompertzMaxThreshold_def]
  have hpow : (12 : ℝ) < (1800 : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 : ((12 : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) < (1800 : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
    rw [← Real.rpow_mul (by positivity)] at h1
    simpa using h1
  have hexp : (0.36 : ℝ) < Real.exp (-1) := by
    linarith [Real.exp_neg_one_gt_d9]
  have hprod : (0.36 : ℝ) * 12 < Real.exp (-1) * (1800 : ℝ) ^ ((1 : ℝ) / 3) :=
    mul_lt_mul' hexp.le hpow (by positivity) (by positivity)
  dsimp [r_g, K, lam]
  nlinarith

end Papers.arxiv_2512_21620

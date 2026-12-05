module

/-
Source paper attribution (adapted work):
  Title: Neural Operators for Adaptive Control of Traffic Flow Models
  Authors: Kaijing Lyu, Junmin Wang, Yihuai Zhang, Huan Yu
  Copyright (c) 2025 Kaijing Lyu, Junmin Wang, Yihuai Zhang, Huan Yu
  Source: https://arxiv.org/abs/2505.07353 (arXiv:2505.07353v1; DOI: 10.1016/j.ifacol.2025.08.059)
  License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
    https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties.
  Changes: Formalized in Lean 4 as an AI-authored adapted work; no author endorsement implied.
-/

public import Papers.arxiv_2505_07353.KernelPDE
public import Papers.arxiv_2505_07353.LyapunovCore

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unconditional Non-Degenerate Witnesses for `ARZParams` and `ClosedLoopSol`

Constructs an explicit non-degenerate Aw–Rascle–Zhang equilibrium parameter set (`exists_arzParams`)
and an explicit non-trivial analytic `C¹` closed-loop solution (`closedLoopSol_nonvacuity`) of the
2×2 hyperbolic PDE plant, passive identifier, projection update law, and backstepping boundary
controller with nonzero coupling `c ≡ -1`, positive initial norm `S(0) > 0`, and zero kernel error,
proving unconditional joint inhabitance of all hypotheses of Theorem 3 (`arXiv:2505.07353v1`).
-/

namespace Papers.arxiv_2505_07353

public section

noncomputable section

open Set MeasureTheory Filter Topology

/-- Explicit non-degenerate `ARZParams` instance matching the congested traffic regime
(`v_f = 40`, `ρ_m = 160`, `γ₀ = 1`, `ρ₁* = 120`, `τ = 60`, `c₀ = 1/3`,
giving `λ = 10`, `μ = 30`). -/
theorem exists_arzParams :
    ∃ P : ARZParams, 0 < P.lam ∧ 0 < P.mu ∧ P.couplingC 0 < 0 := by
  let P : ARZParams :=
    { v_f := 40
      rho_m := 160
      c0 := 1 / 3
      gamma0 := 1
      rho1_star := 120
      tau := 60
      hv_f := by norm_num
      hrho_m := by norm_num
      hc0 := by norm_num
      hgamma0 := by norm_num
      hrho1_pos := by norm_num
      hrho1_lt := by norm_num
      htau := by norm_num
      hcongested := by norm_num }
  refine ⟨P, ?_, ?_, ?_⟩
  · rw [ARZParams.lam_def, ARZParams.v1Star_def, ARZParams.greenshieldV_def]; dsimp [P]; norm_num
  · rw [ARZParams.mu_def, ARZParams.pressureP_def, ARZParams.v1Star_def, ARZParams.greenshieldV_def]
    dsimp [P]; norm_num
  · rw [ARZParams.couplingC_def]; dsimp [P]
    have h1 : (0 : ℝ) < Real.exp (-(0 / (60 * P.v1Star))) := Real.exp_pos _
    linarith [mul_pos (show (0 : ℝ) < 1 / 60 by norm_num) h1]

/-! ## Explicit `C¹` Compactly-Supported Wave Profile and Analytic Closed-Loop Witness -/

private def bumpPhi (s : ℝ) : ℝ :=
  if 0 ≤ s ∧ s ≤ 1 then s ^ 2 * (1 - s) ^ 2 else 0

private def bumpPhi' (s : ℝ) : ℝ :=
  if 0 ≤ s ∧ s ≤ 1 then 2 * s * (1 - s) * (1 - 2 * s) else 0

private lemma bumpPhi_zero_of_le_zero {s : ℝ} (hs : s ≤ 0) : bumpPhi s = 0 := by
  unfold bumpPhi
  split_ifs with h
  · have h0 : s = 0 := le_antisymm hs h.1
    simp [h0]
  · rfl

private lemma bumpPhi_zero_of_ge_one {s : ℝ} (hs : 1 ≤ s) : bumpPhi s = 0 := by
  unfold bumpPhi
  split_ifs with h
  · have h1 : s = 1 := le_antisymm h.2 hs
    simp [h1]
  · rfl

private lemma continuous_bumpPhi' : Continuous bumpPhi' := by
  have hp : Continuous (fun s : ℝ ↦ 2 * s * (1 - s) * (1 - 2 * s)) := by fun_prop
  have h0 : Continuous (fun _ : ℝ ↦ (0 : ℝ)) := continuous_const
  have h1 : Continuous (fun s : ℝ ↦ if 0 ≤ s then
      (if s ≤ 1 then 2 * s * (1 - s) * (1 - 2 * s) else 0) else 0) := by
    refine Continuous.if_le ?_ h0 h0 continuous_id ?_
    · refine Continuous.if_le hp h0 continuous_id continuous_const ?_
      intro s hs; simp [hs]
    · intro s hs; simp [← hs]
  refine h1.congr fun s ↦ ?_
  unfold bumpPhi'
  by_cases h0s : 0 ≤ s <;> by_cases hs1 : s ≤ 1 <;> simp [h0s, hs1]

private lemma hasDerivAt_bumpPhi (s : ℝ) : HasDerivAt bumpPhi (bumpPhi' s) s := by
  have hpoly : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ y ^ 2 * (1 - y) ^ 2)
      (2 * x * (1 - x) * (1 - 2 * x)) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
      have heq : (fun y : ℝ ↦ y ^ 2) = fun y ↦ y * y := by ext y; ring
      rw [heq]; exact ((hasDerivAt_id x).mul (hasDerivAt_id x)).congr_deriv (by dsimp [id]; ring)
    have h2 : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ 2) (-2 * (1 - x)) x := by
      have hd : HasDerivAt (fun y : ℝ ↦ 1 - y) (0 - 1) x :=
        (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      have heq : (fun y : ℝ ↦ (1 - y) ^ 2) = fun y ↦ (1 - y) * (1 - y) := by ext y; ring
      rw [heq]; exact (hd.mul hd).congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by ring)
  by_cases hlt0 : s < 0
  · have hev : bumpPhi =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt0) fun y hy ↦ bumpPhi_zero_of_le_zero hy.le
    have h' : bumpPhi' s = 0 := by
      unfold bumpPhi'; simp [show ¬(0 ≤ s ∧ s ≤ 1) by intro h; linarith [h.1]]
    rw [h']; exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases hgt1 : 1 < s
    · have hev : bumpPhi =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt1) fun y hy ↦ bumpPhi_zero_of_ge_one hy.le
      have h' : bumpPhi' s = 0 := by
        unfold bumpPhi'; simp [show ¬(0 ≤ s ∧ s ≤ 1) by intro h; linarith [h.2]]
      rw [h']; exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
    · by_cases hs0 : s = 0
      · subst hs0
        have h' : bumpPhi' 0 = 0 := by unfold bumpPhi'; norm_num
        rw [h', hasDerivAt_iff_tendsto_slope_zero]
        have hbd : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖t⁻¹ • (bumpPhi (0 + t) - bumpPhi 0)‖ ≤ |t| := by
          filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num)
            one_pos)] with t ht
          rw [zero_add, bumpPhi_zero_of_le_zero le_rfl, sub_zero, smul_eq_mul, Real.norm_eq_abs,
            abs_mul, abs_inv]
          by_cases ht0 : 0 ≤ t
          · have h1 : bumpPhi t = t ^ 2 * (1 - t) ^ 2 := by
              unfold bumpPhi; simp [ht0, ht.2.le]
            rw [h1, abs_mul, abs_sq, abs_sq]
            have hle1 : (1 - t) ^ 2 ≤ 1 := by nlinarith [ht0, ht.2]
            by_cases hz : t = 0
            · simp [hz]
            · have hne : |t| ≠ 0 := abs_ne_zero.mpr hz
              calc |t|⁻¹ * (t ^ 2 * (1 - t) ^ 2)
                  = (1 - t) ^ 2 * |t| := by rw [← sq_abs t]; field_simp [hne]
                _ ≤ 1 * |t| := mul_le_mul_of_nonneg_right hle1 (abs_nonneg t)
                _ = |t| := one_mul _
          · rw [bumpPhi_zero_of_le_zero (le_of_not_ge ht0), abs_zero, mul_zero]
            exact abs_nonneg t
        have habs : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] 0) (𝓝 0) := by
          simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        exact squeeze_zero_norm' hbd habs
      · by_cases hs1 : s = 1
        · subst hs1
          have h' : bumpPhi' 1 = 0 := by unfold bumpPhi'; norm_num
          rw [h', hasDerivAt_iff_tendsto_slope_zero]
          have hbd : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖t⁻¹ • (bumpPhi (1 + t) - bumpPhi 1)‖ ≤ |t| := by
            filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num)
              one_pos)] with t ht
            rw [bumpPhi_zero_of_ge_one le_rfl, sub_zero, smul_eq_mul, Real.norm_eq_abs,
              abs_mul, abs_inv]
            by_cases ht0 : t ≤ 0
            · have h1 : bumpPhi (1 + t) = (1 + t) ^ 2 * (-t) ^ 2 := by
                unfold bumpPhi
                have hmem : 0 ≤ 1 + t ∧ 1 + t ≤ 1 := ⟨by linarith [ht.1], by linarith⟩
                simp only [hmem, and_self, ↓reduceIte]; ring
              rw [h1, abs_mul, abs_sq, neg_sq, abs_sq]
              have hle1 : (1 + t) ^ 2 ≤ 1 := by nlinarith [ht.1, ht0]
              by_cases hz : t = 0
              · simp [hz]
              · have hne : |t| ≠ 0 := abs_ne_zero.mpr hz
                calc |t|⁻¹ * ((1 + t) ^ 2 * t ^ 2)
                    = (1 + t) ^ 2 * |t| := by rw [← sq_abs t]; field_simp [hne]
                  _ ≤ 1 * |t| := mul_le_mul_of_nonneg_right hle1 (abs_nonneg t)
                  _ = |t| := one_mul _
            · rw [bumpPhi_zero_of_ge_one (by linarith : 1 ≤ 1 + t), abs_zero, mul_zero]
              exact abs_nonneg t
          have habs : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] 0) (𝓝 0) := by
            simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
          exact squeeze_zero_norm' hbd habs
        · have hs_in : s ∈ Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_ne (not_lt.mp hlt0) (Ne.symm hs0), lt_of_le_of_ne (not_lt.mp hgt1) hs1⟩
          have hev : bumpPhi =ᶠ[𝓝 s] fun y : ℝ ↦ y ^ 2 * (1 - y) ^ 2 :=
            Filter.eventually_of_mem (Ioo_mem_nhds hs_in.1 hs_in.2) fun y hy ↦ by
              unfold bumpPhi; simp [hy.1.le, hy.2.le]
          have h' : bumpPhi' s = 2 * s * (1 - s) * (1 - 2 * s) := by
            unfold bumpPhi'; simp [hs_in.1.le, hs_in.2.le]
          rw [h']; exact (hpoly s).congr_of_eventuallyEq hev

private lemma continuous_bumpPhi : Continuous bumpPhi :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_bumpPhi s).continuousAt

/-- Exact closed-form backstepping kernels for `λ = μ = r = 1` and `c ≡ -1`:
`K^u(x, ξ) = K^v(x, ξ) = (1/2) exp(-(1/2)(x - ξ))`. -/
private lemma kernelKu_Kv_const_neg_one :
    EqOn (kernelKu 1 1 1 (fun _ ↦ (-1 : ℝ)))
      (fun p ↦ (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (p.1 - p.2))) kernelTriangle ∧
    EqOn (kernelKv 1 1 1 (fun _ ↦ (-1 : ℝ)))
      (fun p ↦ (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (p.1 - p.2))) kernelTriangle := by
  let K : ℝ × ℝ → ℝ := fun p ↦ (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (p.1 - p.2))
  let Kx : ℝ × ℝ → ℝ := fun p ↦ -(1 / 4 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (p.1 - p.2))
  let Kxi : ℝ × ℝ → ℝ := fun p ↦ (1 / 4 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (p.1 - p.2))
  have hK_fd : ∀ p : ℝ × ℝ, HasFDerivAt K
      (Kx p • ContinuousLinearMap.fst ℝ ℝ ℝ + Kxi p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    intro p
    have hsub : HasFDerivAt (fun q : ℝ × ℝ ↦ -(1 / 2 : ℝ) * (q.1 - q.2))
        ((-(1 / 2 : ℝ)) • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).const_mul _
    have hexp := (Real.hasDerivAt_exp (-(1 / 2 : ℝ) * (p.1 - p.2))).comp_hasFDerivAt p hsub
    refine (hexp.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨dx, dξ⟩
    simp only [add_apply, smul_apply, sub_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Kx, Kxi]
    ring
  have hsol : IsKernelPDESol 1 1 1 (fun _ ↦ (-1 : ℝ)) K K := by
    rw [isKernelPDESol_iff]
    refine ⟨Kx, Kxi, Kx, Kxi, (by fun_prop : Continuous K).continuousOn,
      (by fun_prop : Continuous K).continuousOn, (by fun_prop : Continuous Kx).continuousOn,
      (by fun_prop : Continuous Kxi).continuousOn, (by fun_prop : Continuous Kx).continuousOn,
      (by fun_prop : Continuous Kxi).continuousOn,
      fun p _ ↦ (hK_fd p).hasFDerivWithinAt, fun p _ ↦ (hK_fd p).hasFDerivWithinAt,
      fun p _ ↦ by dsimp [K, Kx, Kxi]; ring, fun p _ ↦ by dsimp [Kx, Kxi]; ring,
      fun x _ ↦ by dsimp [K]; norm_num, fun x _ ↦ by dsimp [K]; norm_num⟩
  rcases hsol.eqOn one_pos one_pos continuousOn_const with ⟨h1, h2⟩
  exact ⟨h1.symm, h2.symm⟩

/-- **Unconditional Non-Degenerate Joint-Hypothesis Witness for Theorem 3** (`arXiv:2505.07353v1`):
there exist concrete system parameters `P` (`λ = μ = r = c̄ = ρ = γ = γ₁ = 1`), nonzero coupling
`c ≡ -1`, kernels `KuHat, KvHat`, and a non-trivial classical closed-loop solution
`sol : ClosedLoopSol P c KuHat KvHat` with `S(0) > 0`, `u(1/2, 0) > 0`, `v(1, 0) > 0`, and
arbitrary accuracy `ε > 0` for the kernel approximation. -/
theorem closedLoopSol_nonvacuity :
    ∃ (P : SystemParams) (c : ℝ → ℝ) (KuHat KvHat : ℝ × ℝ → ℝ → ℝ)
      (sol : ClosedLoopSol P c KuHat KvHat),
      (∀ x ∈ Icc (0 : ℝ) 1, c x ≠ 0) ∧
      0 < sol.u (1 / 2) 0 ∧
      0 < sol.v 1 0 ∧
      0 < stateNormS sol.u sol.v sol.uHat sol.vHat (fun x t ↦ c x - sol.cHat x t) 0 ∧
      ∀ ε : ℝ, 0 < ε → ∀ t ∈ Ici (0 : ℝ), ∀ p ∈ kernelTriangle,
        |KuHat p t - kernelKu P.lam P.mu P.r (fun s ↦ sol.cHat s t) p| ≤ ε ∧
        |KvHat p t - kernelKv P.lam P.mu P.r (fun s ↦ sol.cHat s t) p| ≤ ε := by
  let P : SystemParams :=
    { lam := 1, mu := 1, r := 1, cBar := 1, rho := 1, gamma := 1, gamma1 := 1
      hlam := one_pos, hmu := one_pos, hcBar := zero_le_one, hrho := one_pos,
      hgamma := one_pos, hgamma1 := one_pos }
  let c : ℝ → ℝ := fun _ ↦ (-1 : ℝ)
  let Ku : ℝ × ℝ → ℝ := kernelKu 1 1 1 c
  let Kv : ℝ × ℝ → ℝ := kernelKv 1 1 1 c
  let KuHat : ℝ × ℝ → ℝ → ℝ := fun p _ ↦ Ku p
  let KvHat : ℝ × ℝ → ℝ → ℝ := fun p _ ↦ Kv p
  let u : ℝ → ℝ → ℝ := fun x t ↦ bumpPhi (x - t)
  let ux : ℝ → ℝ → ℝ := fun x t ↦ bumpPhi' (x - t)
  let ut : ℝ → ℝ → ℝ := fun x t ↦ -(bumpPhi' (x - t))
  let v : ℝ → ℝ → ℝ := fun x t ↦ (1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..x, bumpPhi (ξ - t)
  let vx : ℝ → ℝ → ℝ := fun x t ↦ (1 / 2 : ℝ) * bumpPhi (x - t)
  let vt : ℝ → ℝ → ℝ := fun x t ↦ -(1 / 2 : ℝ) * bumpPhi (x - t)
  have hu_c1 : IsC1OnStrip u ux ut := by
    rw [isC1OnStrip_iff]
    refine ⟨(continuous_bumpPhi.comp (continuous_fst.sub continuous_snd)).continuousOn,
      (continuous_bumpPhi'.comp (continuous_fst.sub continuous_snd)).continuousOn,
      (continuous_bumpPhi'.comp (continuous_fst.sub continuous_snd)).neg.continuousOn,
      fun x _ t _ ↦ ?_⟩
    have hsub : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 - q.2)
        (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) (x, t) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have hd := (hasDerivAt_bumpPhi (x - t)).comp_hasFDerivAt (x, t) hsub
    refine hd.hasFDerivWithinAt.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨dx, dt⟩
    simp only [add_apply, smul_apply, sub_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, ux, ut]
    ring
  have hv_eq : ∀ x t : ℝ, 0 ≤ t →
      v x t = (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(x - t), bumpPhi s := fun x t ht ↦ by
    dsimp only [v]
    congr 1
    rw [intervalIntegral.integral_comp_sub_right bumpPhi t, zero_sub]
    have h0 : ∫ s in (-t)..(0 : ℝ), bumpPhi s = 0 := by
      rw [intervalIntegral.integral_congr fun s hs ↦ ?_, intervalIntegral.integral_zero]
      rw [uIcc_of_le (neg_nonpos.mpr ht)] at hs
      exact bumpPhi_zero_of_le_zero hs.2
    have h1 : IntervalIntegrable bumpPhi volume (-t) 0 :=
      continuous_bumpPhi.intervalIntegrable (-t) 0
    have h2 : IntervalIntegrable bumpPhi volume 0 (x - t) :=
      continuous_bumpPhi.intervalIntegrable 0 (x - t)
    have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
    linarith
  have hv_c1 : IsC1OnStrip v vx vt := by
    let F : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..y, bumpPhi s
    have hF_d : ∀ y : ℝ, HasDerivAt F ((1 / 2 : ℝ) * bumpPhi y) y := fun y ↦
      (intervalIntegral.integral_hasDerivAt_right (continuous_bumpPhi.intervalIntegrable 0 y)
        (continuous_bumpPhi.stronglyMeasurableAtFilter _ _)
        continuous_bumpPhi.continuousAt).const_mul (1 / 2 : ℝ)
    have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun y ↦ (hF_d y).continuousAt
    rw [isC1OnStrip_iff]
    refine ⟨(hF_cont.comp (continuous_fst.sub continuous_snd)).continuousOn.congr
        fun q hq ↦ hv_eq q.1 q.2 hq.2,
      (continuous_const.mul
        (continuous_bumpPhi.comp (continuous_fst.sub continuous_snd))).continuousOn,
      (continuous_const.mul
        (continuous_bumpPhi.comp (continuous_fst.sub continuous_snd))).continuousOn,
      fun x hx t ht ↦ ?_⟩
    have hsub : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 - q.2)
        (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) (x, t) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have hd := ((hF_d (x - t)).comp_hasFDerivAt (x, t) hsub).hasFDerivWithinAt (s := spaceTimeStrip)
    have hcongr := hd.congr (fun q hq ↦ hv_eq q.1 q.2 hq.2) (hv_eq x t ht)
    refine hcongr.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨dx, dt⟩
    simp only [add_apply, smul_apply, sub_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, vx, vt]
    ring
  have hcHat_c1 : IsC1OnStrip (fun _ _ : ℝ ↦ (-1 : ℝ)) (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
    rw [isC1OnStrip_iff]
    refine ⟨continuousOn_const, continuousOn_const, continuousOn_const, fun x _ t _ ↦ ?_⟩
    have hfun : (Function.uncurry fun _ _ : ℝ ↦ (-1 : ℝ)) = fun _ : ℝ × ℝ ↦ (-1 : ℝ) := by
      ext ⟨_, _⟩; rfl
    rw [hfun]
    simpa only [zero_smul, add_zero] using hasFDerivWithinAt_const (-1 : ℝ) (x, t) spaceTimeStrip
  have hbc1 : ∀ t ∈ Ici (0 : ℝ), v 1 t = approxControlU KuHat KvHat u v t := by
    intro t _
    rcases kernelKu_Kv_const_neg_one with ⟨hKu_eq, hKv_eq⟩
    rw [approxControlU_def]
    have hcongr : ∫ ξ in (0 : ℝ)..1, (KuHat (1, ξ) t * u ξ t + KvHat (1, ξ) t * v ξ t) =
        ∫ ξ in (0 : ℝ)..1,
          ((1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (1 - ξ)) * bumpPhi (ξ - t) +
            (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (1 - ξ)) * v ξ t) :=
      intervalIntegral.integral_congr fun ξ hξ ↦ by
        rw [uIcc_of_le zero_le_one] at hξ
        have htri : (1, ξ) ∈ kernelTriangle := ⟨hξ.1, hξ.2, le_rfl⟩
        dsimp only [KuHat, KvHat, Ku, Kv, u]
        rw [hKu_eq htri, hKv_eq htri]
    rw [hcongr]
    let G : ℝ → ℝ := fun ξ ↦ Real.exp (-(1 / 2 : ℝ) * (1 - ξ)) * v ξ t
    let G' : ℝ → ℝ := fun ξ ↦
      (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (1 - ξ)) * bumpPhi (ξ - t) +
        (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (1 - ξ)) * v ξ t
    have hv_d : ∀ ξ : ℝ, HasDerivAt (fun y ↦ v y t) ((1 / 2 : ℝ) * bumpPhi (ξ - t)) ξ := fun ξ ↦ by
      have hsub_c : Continuous (fun y ↦ bumpPhi (y - t)) :=
        continuous_bumpPhi.comp (continuous_id.sub continuous_const)
      exact (intervalIntegral.integral_hasDerivAt_right (hsub_c.intervalIntegrable 0 ξ)
        (hsub_c.stronglyMeasurableAtFilter _ _) hsub_c.continuousAt).const_mul (1 / 2 : ℝ)
    have hv_c : Continuous (fun y ↦ v y t) :=
      continuous_iff_continuousAt.mpr fun ξ ↦ (hv_d ξ).continuousAt
    have hG_d : ∀ ξ : ℝ, HasDerivAt G (G' ξ) ξ := fun ξ ↦ by
      have hlin : HasDerivAt (fun y : ℝ ↦ -(1 / 2 : ℝ) * (1 - y)) (1 / 2 : ℝ) ξ :=
        (((hasDerivAt_const ξ (1 : ℝ)).sub (hasDerivAt_id ξ)).const_mul
          (-(1 / 2 : ℝ))).congr_deriv (by ring)
      have he : HasDerivAt (fun y : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * (1 - y)))
          ((1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (1 - ξ))) ξ :=
        (hlin.exp).congr_deriv (by ring)
      exact (he.mul (hv_d ξ)).congr_deriv (by dsimp only [G']; ring)
    have hG'_c : Continuous G' :=
      ((continuous_const.mul (Real.continuous_exp.comp (by fun_prop))).mul
        (continuous_bumpPhi.comp (continuous_id.sub continuous_const))).add
      ((continuous_const.mul (Real.continuous_exp.comp (by fun_prop))).mul hv_c)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ ↦ hG_d ξ)
      (hG'_c.intervalIntegrable 0 1)
    have hv0 : v 0 t = 0 := by simp [v]
    have hG1 : G 1 = v 1 t := by simp [G]
    have hG0 : G 0 = 0 := by simp [G, hv0]
    dsimp only [G'] at hftc
    linarith
  let sol : ClosedLoopSol P c KuHat KvHat :=
    { u := u, ux := ux, ut := ut, v := v, vx := vx, vt := vt,
      uHat := u, uHat_x := ux, uHat_t := ut, vHat := v, vHat_x := vx, vHat_t := vt,
      cHat := fun _ _ ↦ (-1 : ℝ), cHat_x := fun _ _ ↦ 0, cHat_t := fun _ _ ↦ 0,
      c' := fun _ ↦ 0,
      hc_cont := continuousOn_const, hc'_cont := continuousOn_const,
      hc_deriv := fun x _ ↦ hasDerivWithinAt_const x _ (-1 : ℝ),
      hc_bound := fun _ _ ↦ by dsimp [P, c]; norm_num,
      hu_c1 := hu_c1, hv_c1 := hv_c1, huHat_c1 := hu_c1, hvHat_c1 := hv_c1, hcHat_c1 := hcHat_c1,
      hcHat_bound := fun _ _ _ _ ↦ by dsimp [P]; norm_num,
      hKuHat_cont := fun _ _ ↦
        (continuousOn_kernelKu one_pos one_pos 1 continuousOn_const).comp
          (continuousOn_const.prodMk continuousOn_id) fun ξ hξ ↦ ⟨hξ.1, hξ.2, le_rfl⟩,
      hKvHat_cont := fun _ _ ↦
        (continuousOn_kernelKv one_pos one_pos 1 continuousOn_const).comp
          (continuousOn_const.prodMk continuousOn_id) fun ξ hξ ↦ ⟨hξ.1, hξ.2, le_rfl⟩,
      hplant_u := fun _ _ _ _ ↦ by dsimp [P, ux, ut]; ring,
      hplant_v := fun _ _ _ _ ↦ by dsimp [P, c, u, vx, vt]; ring,
      hplant_bc0 := fun t ht ↦ by
        dsimp [P, u, v]; rw [zero_sub, bumpPhi_zero_of_le_zero (neg_nonpos.mpr ht)]; simp,
      hplant_bc1 := hbc1,
      hid_u := fun _ _ _ _ ↦ by dsimp [P, ux, ut]; ring,
      hid_v := fun _ _ _ _ ↦ by dsimp [P, u, vx, vt]; ring,
      hid_bc0 := fun t ht ↦ by
        dsimp [P, u, v]; rw [zero_sub, bumpPhi_zero_of_le_zero (neg_nonpos.mpr ht)]; simp,
      hid_bc1 := hbc1,
      hupdate := fun _ _ _ _ ↦ by simp [projOp_def] }
  have hu_pos : 0 < sol.u (1 / 2) 0 := by
    dsimp [sol, u, bumpPhi]; norm_num
  have hphi_int_pos : 0 < ∫ ξ in (0 : ℝ)..1, bumpPhi ξ := by
    have hpoly_eq : ∫ ξ in (0 : ℝ)..1, bumpPhi ξ =
        ∫ ξ in (0 : ℝ)..1, (ξ ^ 2 - 2 * ξ ^ 3 + ξ ^ 4) :=
      intervalIntegral.integral_congr fun ξ hξ ↦ by
        rw [uIcc_of_le zero_le_one] at hξ
        unfold bumpPhi; simp [hξ.1, hξ.2]; ring
    rw [hpoly_eq]
    have h1 : ∫ ξ in (0 : ℝ)..1, (ξ ^ 2 - 2 * ξ ^ 3 + ξ ^ 4) = (1 : ℝ) / 30 := by
      have hfd : ∀ ξ : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3 - x ^ 4 / 2 + x ^ 5 / 5)
          (ξ ^ 2 - 2 * ξ ^ 3 + ξ ^ 4) ξ := fun ξ ↦ by
        have d2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * ξ) ξ := by
          have heq : (fun x : ℝ ↦ x ^ 2) = fun x ↦ x * x := by ext x; ring
          rw [heq]
          exact ((hasDerivAt_id ξ).mul (hasDerivAt_id ξ)).congr_deriv (by dsimp [id]; ring)
        have d3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * ξ ^ 2) ξ := by
          have heq : (fun x : ℝ ↦ x ^ 3) = fun x ↦ x ^ 2 * x := by ext x; ring
          rw [heq]; exact (d2.mul (hasDerivAt_id ξ)).congr_deriv (by dsimp [id]; ring)
        have d4 : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * ξ ^ 3) ξ := by
          have heq : (fun x : ℝ ↦ x ^ 4) = fun x ↦ x ^ 3 * x := by ext x; ring
          rw [heq]; exact (d3.mul (hasDerivAt_id ξ)).congr_deriv (by dsimp [id]; ring)
        have d5 : HasDerivAt (fun x : ℝ ↦ x ^ 5) (5 * ξ ^ 4) ξ := by
          have heq : (fun x : ℝ ↦ x ^ 5) = fun x ↦ x ^ 4 * x := by ext x; ring
          rw [heq]; exact (d4.mul (hasDerivAt_id ξ)).congr_deriv (by dsimp [id]; ring)
        exact (((d3.div_const 3).sub (d4.div_const 2)).add (d5.div_const 5)).congr_deriv (by ring)
      have hc : Continuous fun ξ : ℝ ↦ ξ ^ 2 - 2 * ξ ^ 3 + ξ ^ 4 := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ ↦ hfd ξ)
        (hc.intervalIntegrable 0 1)]
      norm_num
    linarith
  have hv_pos : 0 < sol.v 1 0 := by
    dsimp [sol, v]
    simp only [sub_zero]
    linarith
  have hS_pos : 0 < stateNormS sol.u sol.v sol.uHat sol.vHat (fun x t ↦ c x - sol.cHat x t) 0 := by
    rw [stateNormS_def]
    have hu_sq_pos : 0 < spatialL2Sq (fun x ↦ sol.u x 0) := by
      rw [spatialL2Sq_def]
      have hcont : Continuous (fun x : ℝ ↦ (sol.u x 0) ^ 2) :=
        (continuous_bumpPhi.comp (continuous_id.sub continuous_const)).pow 2
      have hne : (sol.u (1 / 2) 0) ^ 2 > 0 := sq_pos_of_pos hu_pos
      have hpos_int := intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
        (fun x _ ↦ sq_nonneg _) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hne⟩
      exact hpos_int
    linarith [spatialL2Sq_nonneg (fun x ↦ sol.v x 0), spatialL2Sq_nonneg (fun x ↦ sol.uHat x 0),
      spatialL2Sq_nonneg (fun x ↦ sol.vHat x 0),
      spatialL2Sq_nonneg (fun x ↦ c x - sol.cHat x 0)]
  refine ⟨P, c, KuHat, KvHat, sol, fun _ _ ↦ by norm_num [c], hu_pos, hv_pos, hS_pos,
    fun ε hε _ _ p _ ↦ ?_⟩
  simp [P, KuHat, KvHat, Ku, Kv, sol, c, hε.le]

end

end

end Papers.arxiv_2505_07353

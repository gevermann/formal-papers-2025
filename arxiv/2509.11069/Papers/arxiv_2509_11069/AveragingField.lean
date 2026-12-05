module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Jaure, Christopher Maulen, "Existence
   and uniqueness of Remotely Almost Periodic solutions of differential equations and
   applications", arXiv:2509.11069, https://arxiv.org/abs/2509.11069. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11069.AveragingMollifier

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Mollified Exponential-Filter Corrector Field for Averaging

This module constructs and analyzes the mollified exponential-filter corrector field `U(t, x, ν)`
and homological defect `G(t, x, ν) = ∂_t U(t, x, ν) - f_ν(t, x) + f_avg(x)` for the
Bogolyubov–Mitropolsky averaging transformation in Section 3 of Diego Jaure and Christopher Maulén,
*Existence and uniqueness of Remotely Almost Periodic solutions of differential equations and
applications* (`arXiv:2509.11069v1`).

## Main declarations

- `Papers.arxiv_2509_11069.averaging_field_exists`: constructs the mollified exponential-filter
  corrector field `U`, homological defect `G`, Laplace modulus `ξ(ν)`, mollification scale
  `a(ν)`, and derivative constants `C₁, C₂ ≥ 0`, establishing `C^∞` spatial regularity, joint
  parameter continuity, `RAP` and zero-ergodic-mean preservation for `U`, `∂_t U`, and all spatial
  derivatives, `O(ξ(ν) / a(ν))` and `O(ξ(ν) / a(ν)^2)` derivative bounds, and uniform convergence
  `G → 0` and `D_x G → 0` as `ν → 0⁺`.

## Source correspondence

- Section 3, lines 759–887: construction of `\overline{H}`, the
  radial mollifier `\Delta_a`, the smoothed corrector `U(t, x, \nu)`, and uniform convergence of
  `\nu U`, `\nu \partial U / \partial x`, `G`, and `\partial G / \partial x` as `\nu \to 0^+`.
-/

@[expose] public section

namespace Papers.arxiv_2509_11069

open MeasureTheory
open scoped ContDiff Convolution NNReal Topology

/-! ### Top-level definitions for the mollified exponential-filter corrector -/

section AveragingFieldHelpers

private noncomputable def avgBump (n : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private noncomputable def avgKernel (n : ℕ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  (avgBump n).normed volume

private noncomputable def avgL0 (n : ℕ) :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.lsmul ℝ ℝ

private noncomputable def avgL1 (n : ℕ) := (avgL0 n).precompL (EuclideanSpace ℝ (Fin n))

private noncomputable def avgL2 (n : ℕ) := (avgL1 n).precompL (EuclideanSpace ℝ (Fin n))

private noncomputable def avgC1 (n : ℕ) : ℝ := ‖avgL1 n‖ * ∫ z, ‖fderiv ℝ (avgKernel n) z‖

private noncomputable def avgC2 (n : ℕ) : ℝ :=
  ‖avgL2 n‖ * ∫ z, ‖fderiv ℝ (fderiv ℝ (avgKernel n)) z‖

private noncomputable def avgExtH {n : ℕ} (r_dom : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (f_avg : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  f t (retractBall r_dom x) 0 - f_avg (retractBall r_dom x)

private noncomputable def avgXi {n : ℕ} (r_dom : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (f_avg : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ν : ℝ) : ℝ :=
  uniformLaplaceModulus (Metric.closedBall 0 r_dom) (fun t x ↦ f t x 0 - f_avg x) ν

private noncomputable def avgScale {n : ℕ} (r_dom r : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (f_avg : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ν : ℝ) : ℝ :=
  min ((r_dom - r) / 4) (ν + Real.sqrt (Real.sqrt (avgXi r_dom f f_avg ν)))

private noncomputable def avgBar {n : ℕ} (r_dom : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (f_avg : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (w : EuclideanSpace ℝ (Fin n)) (ν : ℝ) : EuclideanSpace ℝ (Fin n) :=
  expFilter (avgExtH r_dom f f_avg) t w ν

private noncomputable def avgU {n : ℕ} (r_dom r : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (f_avg : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (ν : ℝ) : EuclideanSpace ℝ (Fin n) :=
  scaledConv (avgL0 n) (avgKernel n) (fun w ↦ avgBar r_dom f f_avg t w ν)
    (avgScale r_dom r f f_avg ν) x

private noncomputable def avgHConv {n : ℕ} (r_dom r : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (f_avg : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (ν : ℝ) : EuclideanSpace ℝ (Fin n) :=
  scaledConv (avgL0 n) (avgKernel n) (avgExtH r_dom f f_avg t) (avgScale r_dom r f f_avg ν) x

private noncomputable def avgG {n : ℕ} (r_dom r : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (f_avg : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (ν : ℝ) : EuclideanSpace ℝ (Fin n) :=
  deriv (fun s ↦ avgU r_dom r f f_avg s x ν) t - f t x ν + f_avg x

private noncomputable def avgDH {n : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (f_avg : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (fun w ↦ f t w 0) z - fderiv ℝ f_avg z

private noncomputable def avgDHExt {n : ℕ} (r₂ : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (f_avg : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  avgDH f f_avg t (retractBall r₂ w)

private lemma avgKernel_supp (n : ℕ) : HasCompactSupport (avgKernel n) :=
  (avgBump n).hasCompactSupport_normed

private lemma avgKernel_smooth (n : ℕ) : ContDiff ℝ ∞ (avgKernel n) :=
  (avgBump n).contDiff_normed

private lemma avgKernel_nonneg (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) : 0 ≤ avgKernel n z :=
  (avgBump n).nonneg_normed z

private lemma avgKernel_int (n : ℕ) : ∫ z, avgKernel n z = 1 := (avgBump n).integral_normed

private lemma avgKernel_norm_int (n : ℕ) : ∫ z, ‖avgKernel n z‖ = 1 := by
  simpa [Real.norm_of_nonneg (avgKernel_nonneg n _)] using avgKernel_int n

private lemma avgKernel_ball (n : ℕ) : Function.support (avgKernel n) = Metric.ball 0 1 := by
  dsimp [avgKernel]; simpa [avgBump] using (avgBump n).support_normed_eq (μ := volume)

private lemma avgL0_norm_le (n : ℕ) : ‖avgL0 n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_one (norm_nonneg c)) fun v ↦ by
      simp [avgL0, norm_smul, one_mul]

private lemma avgC1_nonneg (n : ℕ) : 0 ≤ avgC1 n :=
  mul_nonneg (norm_nonneg (avgL1 n)) (integral_nonneg fun _ ↦ norm_nonneg _)

private lemma avgC2_nonneg (n : ℕ) : 0 ≤ avgC2 n :=
  mul_nonneg (norm_nonneg (avgL2 n)) (integral_nonneg fun _ ↦ norm_nonneg _)

/-! ### Staged analysis lemmas for `averaging_field_exists` -/

section StagedFieldAnalysis

variable {n : ℕ} {r_dom ν_max r r₁ r₂ : ℝ}
  {f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
  {f_avg : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

private lemma stage1_extH_and_xi (hSetup : AveragingSetup r_dom ν_max f f_avg) :
    (∃ Bf₀ Bavg, 0 ≤ Bf₀ ∧ 0 ≤ Bavg ∧
      (∀ t, ∀ x ∈ Metric.closedBall 0 r_dom, ‖f t x 0‖ ≤ Bf₀) ∧
      (∀ x ∈ Metric.closedBall 0 r_dom, ‖f_avg x‖ ≤ Bavg) ∧
      (∀ t w, ‖avgExtH r_dom f f_avg t w‖ ≤ Bf₀ + Bavg)) ∧
    IsUniformlyRAPOn Set.univ (avgExtH r_dom f f_avg) ∧
    Continuous (Function.uncurry (avgExtH r_dom f f_avg)) ∧
    (∀ w, HasErgodicMean (fun t ↦ avgExtH r_dom f f_avg t w) 0) ∧
    (∀ x ∈ Metric.closedBall 0 r_dom, ∀ t, ∀ ν > 0,
      ‖expFilter (fun t x ↦ f t x 0 - f_avg x) t x ν‖ ≤ ν⁻¹ * avgXi r_dom f f_avg ν) ∧
    ContinuousOn (avgXi r_dom f f_avg) (Set.Ioi 0) ∧
    Filter.Tendsto (avgXi r_dom f f_avg) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    (∀ ν > 0, 0 ≤ avgXi r_dom f f_avg ν) := by
  let W : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 r_dom
  let H₀ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun t x ↦ f t x 0 - f_avg x
  rcases hSetup.exists_nonneg_bound hSetup.zero_mem_Icc with ⟨Bf₀, hBf₀0, hBf₀⟩
  rcases hSetup.exists_nonneg_bound_avg with ⟨Bavg, hBavg0, hBavg⟩
  let BH : ℝ := Bf₀ + Bavg; have hBH0 : 0 ≤ BH := add_nonneg hBf₀0 hBavg0
  have hH₀_bdd : ∀ t : ℝ, ∀ x ∈ W, ‖H₀ t x‖ ≤ BH := fun t x hx ↦
    (norm_sub_le _ _).trans (add_le_add (hBf₀ t x hx) (hBavg x hx))
  have hH₀_rap : IsUniformlyRAPOn W H₀ := (hSetup.rap 0 hSetup.zero_mem_Icc).sub
    (isUniformlyRAPOn_const_fst hSetup.uniformContinuousOn_avg ⟨Bavg, hBavg⟩)
  have hret_rap : IsUniformlyRAPOn (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
      (fun _ x ↦ retractBall r_dom x) :=
    isUniformlyRAPOn_const_fst
      (lipschitzWith_retractBall hSetup.r_pos).uniformContinuous.uniformContinuousOn
      ⟨r_dom, fun x _ ↦ by
        have hm := retractBall_mem hSetup.r_pos x
        rwa [Metric.mem_closedBall, dist_zero_right] at hm⟩
  have hH_rap : IsUniformlyRAPOn Set.univ (avgExtH r_dom f f_avg) :=
    hH₀_rap.comp_family hret_rap fun _ x _ ↦ retractBall_mem hSetup.r_pos x
  have hH_cont : Continuous (Function.uncurry (avgExtH r_dom f f_avg)) :=
    hH_rap.2.1.continuous.comp (continuous_fst.prodMk (continuous_snd.subtype_mk fun _ ↦ trivial))
  have hH₀_mean : HasUniformMeanOn W H₀ (fun _ ↦ 0) := by
    intro ε hε; rcases hSetup.mean ε hε with ⟨T₀, hT₀, hm⟩
    refine ⟨T₀, hT₀, fun T hT s x hx ↦ ?_⟩
    have hc : Continuous fun u ↦ f (s - u) x 0 :=
      ((hSetup.rap 0 hSetup.zero_mem_Icc).isRemotelyAlmostPeriodic_eval hx).1.1.continuous.comp
        (continuous_const.sub continuous_id)
    rw [sub_zero, intervalIntegral.integral_sub (hc.intervalIntegrable 0 T)
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_sub,
      inv_smul_smul₀ (lt_of_lt_of_le hT₀ hT).ne']
    exact hm T hT s x hx
  have hW_ne : W.Nonempty := ⟨0, Metric.mem_closedBall_self hSetup.r_pos.le⟩
  have hH₀_tcont : ∀ x ∈ W, Continuous fun t ↦ H₀ t x := fun x hx ↦
    (hH₀_rap.isRemotelyAlmostPeriodic_eval hx).1.1.continuous
  rcases tendsto_laplaceAvgModulus_zero_uniformly hW_ne hH₀_tcont hBH0 hH₀_bdd hH₀_mean with
    ⟨hξ_dom, hξ_cont, hξ_lim⟩
  have hξ_nonneg : ∀ ν > 0, 0 ≤ avgXi r_dom f f_avg ν := fun ν hν ↦ by
    have h0_W : (0 : EuclideanSpace ℝ (Fin n)) ∈ W := Metric.mem_closedBall_self hSetup.r_pos.le
    have hle := (norm_nonneg _).trans
      ((norm_expFilter_le hH₀_tcont hBH0 hH₀_bdd 0 h0_W hν).trans
        (mul_le_mul_of_nonneg_left (hξ_dom 0 h0_W ν hν) (inv_nonneg.mpr hν.le)))
    have hm := mul_le_mul_of_nonneg_left hle hν.le
    rwa [mul_zero, mul_inv_cancel_left₀ hν.ne'] at hm
  exact ⟨⟨Bf₀, Bavg, hBf₀0, hBavg0, hBf₀, hBavg,
    fun t w ↦ hH₀_bdd t _ (retractBall_mem hSetup.r_pos w)⟩,
    hH_rap, hH_cont, fun w ↦ hH₀_mean.hasErgodicMean (retractBall_mem hSetup.r_pos w),
    fun x hx t ν hν ↦ (norm_expFilter_le hH₀_tcont hBH0 hH₀_bdd t hx hν).trans
      (mul_le_mul_of_nonneg_left (hξ_dom x hx ν hν) (inv_nonneg.mpr hν.le)),
    hξ_cont, hξ_lim, hξ_nonneg⟩

private lemma stage2_scale_and_bar (hSetup : AveragingSetup r_dom ν_max f f_avg) {BH : ℝ}
    (hr_lt : r < r_dom)
    (hBH0 : 0 ≤ BH) (hH_bdd : ∀ t w, ‖avgExtH r_dom f f_avg t w‖ ≤ BH)
    (hH_rap : IsUniformlyRAPOn Set.univ (avgExtH r_dom f f_avg))
    (hH_cont : Continuous (Function.uncurry (avgExtH r_dom f f_avg)))
    (hH_erg : ∀ w, HasErgodicMean (fun t ↦ avgExtH r_dom f f_avg t w) 0)
    (hξ_dom : ∀ x ∈ Metric.closedBall 0 r_dom, ∀ t, ∀ ν > 0,
      ‖expFilter (fun t x ↦ f t x 0 - f_avg x) t x ν‖ ≤ ν⁻¹ * avgXi r_dom f f_avg ν)
    (hξ_cont : ContinuousOn (avgXi r_dom f f_avg) (Set.Ioi 0))
    (hξ_lim : Filter.Tendsto (avgXi r_dom f f_avg) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hξ_nonneg : ∀ ν > 0, 0 ≤ avgXi r_dom f f_avg ν) :
    (∀ t w, ∀ ν > 0, ‖avgBar r_dom f f_avg t w ν‖ ≤ ν⁻¹ * avgXi r_dom f f_avg ν) ∧
    (∀ t w, ∀ ν > 0, ‖avgBar r_dom f f_avg t w ν‖ ≤ ν⁻¹ * BH) ∧
    ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ avgBar r_dom f f_avg p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) ∧
    (∀ ν > 0, IsUniformlyRAPOn Set.univ (fun t w ↦ avgBar r_dom f f_avg t w ν)) ∧
    (∀ ν > 0, ∀ w, HasErgodicMean (fun t ↦ avgBar r_dom f f_avg t w ν) 0) ∧
    (∀ ν > 0, 0 < avgScale r_dom r f f_avg ν) ∧
    ContinuousOn (avgScale r_dom r f f_avg) (Set.Ioi 0) ∧
    Filter.Tendsto (avgScale r_dom r f f_avg) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Filter.Tendsto (fun ν ↦ avgXi r_dom f f_avg ν / avgScale r_dom r f f_avg ν)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Filter.Tendsto (fun ν ↦ avgXi r_dom f f_avg ν / avgScale r_dom r f f_avg ν ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hdr_pos : 0 < r_dom - r := sub_pos.mpr hr_lt
  have hH_tcont : ∀ w ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
      Continuous fun t ↦ avgExtH r_dom f f_avg t w :=
    fun _ _ ↦ hH_cont.comp (continuous_id.prodMk continuous_const)
  have hs_lim : Filter.Tendsto (fun ν ↦ Real.sqrt (Real.sqrt (avgXi r_dom f f_avg ν)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h := ((Real.continuous_sqrt.comp Real.continuous_sqrt).tendsto 0).comp hξ_lim
    simpa only [Function.comp_def, Real.sqrt_zero] using h
  have ha_pos : ∀ ν > 0, 0 < avgScale r_dom r f f_avg ν := fun ν hν ↦
    lt_min (by linarith) (add_pos_of_pos_of_nonneg hν (Real.sqrt_nonneg _))
  have ha_lim : Filter.Tendsto (avgScale r_dom r f f_avg) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hmin : min ((r_dom - r) / 4) (0 : ℝ) = 0 := min_eq_right (by linarith)
    change Filter.Tendsto
      (fun b ↦ min ((r_dom - r) / 4) (b + Real.sqrt (Real.sqrt (avgXi r_dom f f_avg b))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
    simpa only [id_eq, add_zero, hmin] using
      (tendsto_const_nhds (x := (r_dom - r) / 4)).min (continuousWithinAt_id.tendsto.add hs_lim)
  have hξ_div_a : Filter.Tendsto (fun ν ↦ avgXi r_dom f f_avg ν / avgScale r_dom r f f_avg ν)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine squeeze_zero'
      (Filter.mem_of_superset self_mem_nhdsWithin fun ν hν ↦
        div_nonneg (hξ_nonneg ν hν) (ha_pos ν hν).le)
      (Filter.mem_of_superset self_mem_nhdsWithin fun ν (hν : 0 < ν) ↦
        (le_max_iff.mpr ?_ : avgXi r_dom f f_avg ν / avgScale r_dom r f f_avg ν ≤
          max (4 * avgXi r_dom f f_avg ν / (r_dom - r))
            (Real.sqrt (Real.sqrt (avgXi r_dom f f_avg ν)) ^ 3)))
      (by simpa [hdr_pos.ne'] using
        ((hξ_lim.const_mul 4).div_const (r_dom - r)).max (hs_lim.pow 3))
    let s : ℝ := Real.sqrt (Real.sqrt (avgXi r_dom f f_avg ν))
    have hs4 : s ^ 4 = avgXi r_dom f f_avg ν := by
      calc s ^ 4 = (s ^ 2) ^ 2 := by ring
        _ = Real.sqrt (avgXi r_dom f f_avg ν) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
        _ = avgXi r_dom f f_avg ν := Real.sq_sqrt (hξ_nonneg ν hν)
    rcases min_cases ((r_dom - r) / 4) (ν + s) with ⟨heq, _⟩ | ⟨heq, _⟩
    · left; have hsc : avgScale r_dom r f f_avg ν = (r_dom - r) / 4 := heq
      rw [hsc]; exact le_of_eq (by field_simp [hdr_pos.ne'])
    · right; have hsc : avgScale r_dom r f f_avg ν = ν + s := heq
      rw [hsc]
      by_cases hs0 : s = 0
      · simp [← hs4, hs0]
      · have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
        calc avgXi r_dom f f_avg ν / (ν + s) = s ^ 4 / (ν + s) := by rw [hs4]
          _ ≤ s ^ 4 / s := div_le_div_of_nonneg_left (by positivity) hs_pos (by linarith)
          _ = s ^ 3 := by field_simp [hs0]
  have hξ_div_a2 : Filter.Tendsto (fun ν ↦ avgXi r_dom f f_avg ν / avgScale r_dom r f f_avg ν ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hsqrt_lim : Filter.Tendsto (fun ν ↦ Real.sqrt (avgXi r_dom f f_avg ν))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hξ_lim
      simpa only [Function.comp_def, Real.sqrt_zero] using h
    refine squeeze_zero'
      (Filter.mem_of_superset self_mem_nhdsWithin fun ν hν ↦
        div_nonneg (hξ_nonneg ν hν) (sq_nonneg _))
      (Filter.mem_of_superset self_mem_nhdsWithin fun ν (hν : 0 < ν) ↦
        (le_max_iff.mpr ?_ : avgXi r_dom f f_avg ν / avgScale r_dom r f f_avg ν ^ 2 ≤
          max (16 * avgXi r_dom f f_avg ν / (r_dom - r) ^ 2)
            (Real.sqrt (avgXi r_dom f f_avg ν))))
      (by simpa [hdr_pos.ne'] using
        ((hξ_lim.const_mul 16).div_const ((r_dom - r) ^ 2)).max hsqrt_lim)
    let s : ℝ := Real.sqrt (Real.sqrt (avgXi r_dom f f_avg ν))
    have hs2 : s ^ 2 = Real.sqrt (avgXi r_dom f f_avg ν) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hs4 : s ^ 4 = avgXi r_dom f f_avg ν := by
      calc s ^ 4 = (s ^ 2) ^ 2 := by ring
        _ = avgXi r_dom f f_avg ν := by rw [hs2, Real.sq_sqrt (hξ_nonneg ν hν)]
    rcases min_cases ((r_dom - r) / 4) (ν + s) with ⟨heq, _⟩ | ⟨heq, _⟩
    · left; have hsc : avgScale r_dom r f f_avg ν = (r_dom - r) / 4 := heq
      rw [hsc]; exact le_of_eq (by field_simp [hdr_pos.ne']; norm_num)
    · right; have hsc : avgScale r_dom r f f_avg ν = ν + s := heq
      rw [hsc]
      by_cases hs0 : s = 0
      · simp [← hs4, hs0]
      · have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
        calc avgXi r_dom f f_avg ν / (ν + s) ^ 2 = s ^ 4 / (ν + s) ^ 2 := by rw [hs4]
          _ ≤ s ^ 4 / s ^ 2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hs_pos)
                (pow_le_pow_left₀ hs_pos.le (by linarith) 2)
          _ = Real.sqrt (avgXi r_dom f f_avg ν) := by rw [← hs2]; field_simp [hs0]
  exact ⟨fun t w ν hν ↦ hξ_dom _ (retractBall_mem hSetup.r_pos w) t ν hν,
    fun t w ν hν ↦ norm_expFilter_le_bound hH_tcont hBH0 (fun s z _ ↦ hH_bdd s z) t
      (Set.mem_univ w) hν,
    continuousOn_expFilter_param hH_cont hBH0 hH_bdd,
    fun ν hν ↦ isUniformlyRAPOn_expFilter hH_rap hν,
    fun ν hν w ↦ by
      simpa only [avgBar, smul_zero] using hasErgodicMean_expFilter hH_tcont hBH0
        (fun s z _ ↦ hH_bdd s z) (Set.mem_univ w) hν (hH_erg w),
    ha_pos, continuousOn_const.inf (continuousOn_id.add (Real.continuous_sqrt.comp_continuousOn
      (Real.continuous_sqrt.comp_continuousOn hξ_cont))),
    ha_lim, hξ_div_a, hξ_div_a2⟩

private lemma stage3a_fieldU_spatial {BH : ℝ} (hBH0 : 0 ≤ BH)
    (hξ_nonneg : ∀ ν > 0, 0 ≤ avgXi r_dom f f_avg ν)
    (hHbar_ξ : ∀ t w, ∀ ν > 0, ‖avgBar r_dom f f_avg t w ν‖ ≤ ν⁻¹ * avgXi r_dom f f_avg ν)
    (hHbar_BH : ∀ t w, ∀ ν > 0, ‖avgBar r_dom f f_avg t w ν‖ ≤ ν⁻¹ * BH)
    (hHbar_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ avgBar r_dom f f_avg p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0))
    (hHbar_rap : ∀ ν > 0, IsUniformlyRAPOn Set.univ (fun t w ↦ avgBar r_dom f f_avg t w ν))
    (hHbar_erg : ∀ ν > 0, ∀ w, HasErgodicMean (fun t ↦ avgBar r_dom f f_avg t w ν) 0)
    (ha_pos : ∀ ν > 0, 0 < avgScale r_dom r f f_avg ν)
    (ha_cont : ContinuousOn (avgScale r_dom r f f_avg) (Set.Ioi 0)) :
    ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ avgU r_dom r f f_avg p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) ∧
    (∀ t : ℝ, ∀ ν > 0, ContDiff ℝ ∞ (fun x ↦ avgU r_dom r f f_avg t x ν)) ∧
    (∀ ν > 0, ∀ k : ℕ,
      IsUniformlyRAPOn Set.univ
        (fun t x ↦ iteratedFDeriv ℝ k (fun y ↦ avgU r_dom r f f_avg t y ν) x) ∧
      ∀ x, HasErgodicMean
        (fun t ↦ iteratedFDeriv ℝ k (fun y ↦ avgU r_dom r f f_avg t y ν) x) 0) ∧
    (∀ ν > 0, IsUniformlyRAPOn Set.univ (fun t x ↦ avgU r_dom r f f_avg t x ν)) ∧
    (∀ ν > 0, ∀ x, HasErgodicMean (fun t ↦ avgU r_dom r f f_avg t x ν) 0) ∧
    (∀ ν > 0, ∀ t x, ‖ν • avgU r_dom r f f_avg t x ν‖ ≤ avgXi r_dom f f_avg ν) ∧
    (∀ ν > 0, ∀ t x, ‖ν • fderiv ℝ (fun y ↦ avgU r_dom r f f_avg t y ν) x‖ ≤
      avgC1 n * (avgXi r_dom f f_avg ν / avgScale r_dom r f f_avg ν)) ∧
    (∀ ν > 0, ∀ t x, ‖ν • fderiv ℝ (fderiv ℝ (fun y ↦ avgU r_dom r f f_avg t y ν)) x‖ ≤
      avgC2 n * (avgXi r_dom f f_avg ν / avgScale r_dom r f f_avg ν ^ 2)) ∧
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦
      fderiv ℝ (fun y ↦ avgU r_dom r f f_avg p.1 y p.2.2) p.2.1)
      (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) ∧
    (∀ ν > 0, IsUniformlyRAPOn Set.univ
      (fun t x ↦ fderiv ℝ (fun y ↦ avgU r_dom r f f_avg t y ν) x)) ∧
    (∀ ν > 0, IsUniformlyRAPOn Set.univ
      (fun t x ↦ fderiv ℝ (fderiv ℝ (fun y ↦ avgU r_dom r f f_avg t y ν)) x)) := by
  have hψ_supp := avgKernel_supp n; have hψ_smooth := avgKernel_smooth n
  have hψ_fd1_cont : Continuous (fderiv ℝ (avgKernel n)) :=
    (hψ_smooth.fderiv_right (m := (0 : ℕ)) (by simp)).continuous
  have hψ_fd2_cont : Continuous (fderiv ℝ (fderiv ℝ (avgKernel n))) :=
    ((hψ_smooth.fderiv_right (m := (1 : ℕ)) (by simp)).fderiv_right (m := (0 : ℕ))
      (by simp)).continuous
  have hHbar_w : ∀ t, ∀ ν > 0, Continuous fun w ↦ avgBar r_dom f f_avg t w ν := fun t ν hν ↦
    hHbar_cont.comp_continuous (continuous_const.prodMk (continuous_id.prodMk continuous_const))
      fun _ ↦ ⟨trivial, trivial, hν⟩
  have hHbar_bdd_loc : ∀ ν₀ > 0, ∃ B ≥ 0, ∀ t w ν, ν₀ / 2 < ν →
      ‖avgBar r_dom f f_avg t w ν‖ ≤ B := fun ν₀ hν₀ ↦
    ⟨(ν₀ / 2)⁻¹ * BH, by positivity, fun t w ν hν ↦ (hHbar_BH t w ν ((half_pos hν₀).trans hν)).trans
      (mul_le_mul_of_nonneg_right (inv_anti₀ (half_pos hν₀) hν.le) hBH0)⟩
  have hfderiv_U_eq : ∀ t, ∀ ν > 0, fderiv ℝ (fun y ↦ avgU r_dom r f f_avg t y ν) =
      (avgScale r_dom r f f_avg ν)⁻¹ • scaledConv (avgL1 n) (fderiv ℝ (avgKernel n))
        (fun w ↦ avgBar r_dom f f_avg t w ν) (avgScale r_dom r f f_avg ν) := fun t ν hν ↦
    fderiv_scaledConv (avgL0 n) (ha_pos ν hν) hψ_supp hψ_smooth (hHbar_w t ν hν)
  have hfderiv2_U_eq : ∀ t, ∀ ν > 0, fderiv ℝ (fderiv ℝ (fun y ↦ avgU r_dom r f f_avg t y ν)) =
      (avgScale r_dom r f f_avg ν ^ 2)⁻¹ •
        scaledConv (avgL2 n) (fderiv ℝ (fderiv ℝ (avgKernel n)))
          (fun w ↦ avgBar r_dom f f_avg t w ν) (avgScale r_dom r f f_avg ν) := fun t ν hν ↦ by
    rw [hfderiv_U_eq t ν hν]; ext x v
    have hd := (hasFDerivAt_scaledConv (avgL1 n) (ha_pos ν hν) (hψ_supp.fderiv ℝ)
      (hψ_smooth.fderiv_right (m := ∞) (by simp)) (hHbar_w t ν hν) x).const_smul
      (avgScale r_dom r f f_avg ν)⁻¹
    rw [hd.fderiv]; dsimp only [avgL2]; simp [smul_smul, sq, mul_inv_rev]
  have hDU_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦
      fderiv ℝ (fun y ↦ avgU r_dom r f f_avg p.1 y p.2.2) p.2.1)
      (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) := by
    have hc_conv := continuousOn_scaledConv_param (avgL1 n) (hψ_supp.fderiv ℝ) hψ_fd1_cont
      ha_cont hHbar_cont hHbar_bdd_loc
    have ha_inv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦
        (avgScale r_dom r f f_avg p.2.2)⁻¹) (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) :=
      (ha_cont.comp (continuous_snd.comp continuous_snd).continuousOn
        fun p (hp : p ∈ Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) ↦ hp.2.2).inv₀
        fun p (hp : p ∈ Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) ↦ (ha_pos p.2.2 hp.2.2).ne'
    exact (ha_inv.smul hc_conv).congr fun p hp ↦ by rw [hfderiv_U_eq p.1 p.2.2 hp.2.2]; rfl
  refine ⟨continuousOn_scaledConv_param (avgL0 n) hψ_supp hψ_smooth.continuous ha_cont hHbar_cont
      hHbar_bdd_loc,
    fun t ν hν ↦ contDiff_scaledConv (avgL0 n) (ha_pos ν hν) hψ_supp hψ_smooth (hHbar_w t ν hν),
    fun ν hν k ↦ iteratedFDeriv_scaledConv_rap_and_ergodic (ha_pos ν hν) (hHbar_rap ν hν)
      (hHbar_erg ν hν) k (avgL0 n) hψ_supp hψ_smooth,
    fun ν hν ↦ isUniformlyRAPOn_scaledConv (avgL0 n) (avgScale r_dom r f f_avg ν) hψ_supp
      hψ_smooth.continuous (hHbar_rap ν hν),
    fun ν hν x ↦ hasErgodicMean_zero_scaledConv (g := fun t w ↦ avgBar r_dom f f_avg t w ν)
      (avgL0 n) (avgScale r_dom r f f_avg ν) hψ_supp hψ_smooth.continuous
      (hHbar_cont.comp_continuous (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
        fun _ ↦ ⟨trivial, trivial, hν⟩)
      ⟨ν⁻¹ * BH, by positivity, fun t w ↦ hHbar_BH t w ν hν⟩ (hHbar_erg ν hν) x,
    fun ν hν t x ↦ ?_, fun ν hν t x ↦ ?_, fun ν hν t x ↦ ?_, hDU_cont,
    fun ν hν ↦ ?_, fun ν hν ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hν.le]
    have hb := norm_scaledConv_le (avgL0 n) hψ_supp hψ_smooth.continuous (hHbar_ξ t · ν hν)
      (avgScale r_dom r f f_avg ν) x
    rw [avgKernel_norm_int n, mul_one] at hb
    calc ν * ‖avgU r_dom r f f_avg t x ν‖ ≤ ν * (‖avgL0 n‖ * (ν⁻¹ * avgXi r_dom f f_avg ν)) :=
          mul_le_mul_of_nonneg_left hb hν.le
      _ ≤ ν * (1 * (ν⁻¹ * avgXi r_dom f f_avg ν)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (avgL0_norm_le n)
            (mul_nonneg (inv_nonneg.mpr hν.le) (hξ_nonneg ν hν))) hν.le
      _ = avgXi r_dom f f_avg ν := by field_simp [hν.ne']
  · rw [hfderiv_U_eq t ν hν, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hν.le, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (ha_pos ν hν).le)]
    have hb := norm_scaledConv_le (avgL1 n) (hψ_supp.fderiv ℝ) hψ_fd1_cont (hHbar_ξ t · ν hν)
      (avgScale r_dom r f f_avg ν) x
    calc ν * ((avgScale r_dom r f f_avg ν)⁻¹ *
          ‖scaledConv (avgL1 n) (fderiv ℝ (avgKernel n)) (fun w ↦ avgBar r_dom f f_avg t w ν)
            (avgScale r_dom r f f_avg ν) x‖)
        ≤ ν * ((avgScale r_dom r f f_avg ν)⁻¹ * (avgC1 n * (ν⁻¹ * avgXi r_dom f f_avg ν))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
            (inv_nonneg.mpr (ha_pos ν hν).le)) hν.le
      _ = avgC1 n * (avgXi r_dom f f_avg ν / avgScale r_dom r f f_avg ν) := by
          field_simp [hν.ne', (ha_pos ν hν).ne']
  · rw [hfderiv2_U_eq t ν hν, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hν.le, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    have hb := norm_scaledConv_le (avgL2 n) ((hψ_supp.fderiv ℝ).fderiv ℝ) hψ_fd2_cont
      (hHbar_ξ t · ν hν) (avgScale r_dom r f f_avg ν) x
    calc ν * ((avgScale r_dom r f f_avg ν ^ 2)⁻¹ *
          ‖scaledConv (avgL2 n) (fderiv ℝ (fderiv ℝ (avgKernel n)))
            (fun w ↦ avgBar r_dom f f_avg t w ν) (avgScale r_dom r f f_avg ν) x‖)
        ≤ ν * ((avgScale r_dom r f f_avg ν ^ 2)⁻¹ * (avgC2 n * (ν⁻¹ * avgXi r_dom f f_avg ν))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
            (inv_nonneg.mpr (sq_nonneg _))) hν.le
      _ = avgC2 n * (avgXi r_dom f f_avg ν / avgScale r_dom r f f_avg ν ^ 2) := by
          field_simp [hν.ne', (ha_pos ν hν).ne']
  · have hrap := (isUniformlyRAPOn_scaledConv (avgL1 n) (avgScale r_dom r f f_avg ν)
      (hψ_supp.fderiv ℝ) hψ_fd1_cont (hHbar_rap ν hν)).const_smul (avgScale r_dom r f f_avg ν)⁻¹
    have heq : (fun t x ↦ (avgScale r_dom r f f_avg ν)⁻¹ •
        scaledConv (avgL1 n) (fderiv ℝ (avgKernel n)) (fun w ↦ avgBar r_dom f f_avg t w ν)
          (avgScale r_dom r f f_avg ν) x) =
        fun t x ↦ fderiv ℝ (fun y ↦ avgU r_dom r f f_avg t y ν) x := by
      ext t x v; rw [hfderiv_U_eq t ν hν, Pi.smul_apply]
    rwa [heq] at hrap
  · have hrap := (isUniformlyRAPOn_scaledConv (avgL2 n) (avgScale r_dom r f f_avg ν)
      ((hψ_supp.fderiv ℝ).fderiv ℝ) hψ_fd2_cont (hHbar_rap ν hν)).const_smul
      (avgScale r_dom r f f_avg ν ^ 2)⁻¹
    have heq : (fun t x ↦ (avgScale r_dom r f f_avg ν ^ 2)⁻¹ •
        scaledConv (avgL2 n) (fderiv ℝ (fderiv ℝ (avgKernel n)))
          (fun w ↦ avgBar r_dom f f_avg t w ν) (avgScale r_dom r f f_avg ν) x) =
        fun t x ↦ fderiv ℝ (fderiv ℝ (fun y ↦ avgU r_dom r f f_avg t y ν)) x := by
      ext t x v; rw [hfderiv2_U_eq t ν hν, Pi.smul_apply]
    rwa [heq] at hrap

private lemma stage3b_fieldU_temporal {BH : ℝ} (hBH0 : 0 ≤ BH)
    (hH_bdd : ∀ t w, ‖avgExtH r_dom f f_avg t w‖ ≤ BH)
    (hH_rap : IsUniformlyRAPOn Set.univ (avgExtH r_dom f f_avg))
    (hH_cont : Continuous (Function.uncurry (avgExtH r_dom f f_avg)))
    (hH_erg : ∀ w, HasErgodicMean (fun t ↦ avgExtH r_dom f f_avg t w) 0)
    (hHbar_BH : ∀ t w, ∀ ν > 0, ‖avgBar r_dom f f_avg t w ν‖ ≤ ν⁻¹ * BH)
    (hHbar_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ avgBar r_dom f f_avg p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0))
    (ha_cont : ContinuousOn (avgScale r_dom r f f_avg) (Set.Ioi 0))
    (hU_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ avgU r_dom r f f_avg p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0))
    (hU_rap : ∀ ν > 0, IsUniformlyRAPOn Set.univ (fun t x ↦ avgU r_dom r f f_avg t x ν))
    (hU_erg : ∀ ν > 0, ∀ x, HasErgodicMean (fun t ↦ avgU r_dom r f f_avg t x ν) 0) :
    (∀ t x, ∀ ν > 0, HasDerivAt (fun s ↦ avgU r_dom r f f_avg s x ν)
      (avgHConv r_dom r f f_avg t x ν - ν • avgU r_dom r f f_avg t x ν) t) ∧
    (∀ t x, ∀ ν > 0, deriv (fun s ↦ avgU r_dom r f f_avg s x ν) t =
      avgHConv r_dom r f f_avg t x ν - ν • avgU r_dom r f f_avg t x ν) ∧
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦
      deriv (fun s ↦ avgU r_dom r f f_avg s p.2.1 p.2.2) p.1)
      (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) ∧
    (∀ ν > 0,
      IsUniformlyRAPOn Set.univ (fun t x ↦ deriv (fun s ↦ avgU r_dom r f f_avg s x ν) t) ∧
      ∀ x, HasErgodicMean (fun t ↦ deriv (fun s ↦ avgU r_dom r f f_avg s x ν) t) 0) := by
  have hψ_supp := avgKernel_supp n; have hψ_smooth := avgKernel_smooth n
  have hH_tcont : ∀ w ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
      Continuous fun t ↦ avgExtH r_dom f f_avg t w :=
    fun _ _ ↦ hH_cont.comp (continuous_id.prodMk continuous_const)
  have hHbar_w : ∀ t, ∀ ν > 0, Continuous fun w ↦ avgBar r_dom f f_avg t w ν := fun t ν hν ↦
    hHbar_cont.comp_continuous (continuous_const.prodMk (continuous_id.prodMk continuous_const))
      fun _ ↦ ⟨trivial, trivial, hν⟩
  have hUt_hasDeriv : ∀ t x, ∀ ν > 0, HasDerivAt (fun s ↦ avgU r_dom r f f_avg s x ν)
      (avgHConv r_dom r f f_avg t x ν - ν • avgU r_dom r f f_avg t x ν) t := fun t x ν hν ↦ by
    have hψ_int_vol : Integrable (avgKernel n) volume := (avgBump n).integrable_normed
    have hc_bar : ∀ s, Continuous fun z ↦
        avgBar r_dom f f_avg s (x - avgScale r_dom r f f_avg ν • z) ν := fun s ↦
      (hHbar_w s ν hν).comp
        (continuous_const.sub (continuous_const_smul (avgScale r_dom r f f_avg ν)))
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ)
      (F := fun s z ↦ avgL0 n (avgKernel n z)
        (avgBar r_dom f f_avg s (x - avgScale r_dom r f f_avg ν • z) ν))
      (F' := fun s z ↦ avgL0 n (avgKernel n z)
        (avgExtH r_dom f f_avg s (x - avgScale r_dom r f f_avg ν • z) -
          ν • avgBar r_dom f f_avg s (x - avgScale r_dom r f f_avg ν • z) ν))
      (bound := fun z ↦ avgKernel n z * (2 * BH)) Filter.univ_mem
      (Filter.Eventually.of_forall fun s ↦
        ((avgL0 n).continuous₂.comp₂ hψ_smooth.continuous (hc_bar s)).aestronglyMeasurable)
      (integrable_scaledConv_integrand (avgL0 n) hψ_supp hψ_smooth.continuous
        (hHbar_w t ν hν) (fun w ↦ hHbar_BH t w ν hν) (avgScale r_dom r f f_avg ν) x)
      ((avgL0 n).continuous₂.comp₂ hψ_smooth.continuous
        ((hH_cont.comp (continuous_const.prodMk (continuous_const.sub
          (continuous_const_smul (avgScale r_dom r f f_avg ν))))).sub
            ((hc_bar t).const_smul ν))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z s _ ↦ by
        change ‖avgKernel n z • (avgExtH r_dom f f_avg s (x - avgScale r_dom r f f_avg ν • z) -
          ν • avgBar r_dom f f_avg s (x - avgScale r_dom r f f_avg ν • z) ν)‖ ≤ _
        rw [norm_smul, Real.norm_of_nonneg (avgKernel_nonneg n z)]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (avgKernel_nonneg n z)
        have h1 : ‖ν • avgBar r_dom f f_avg s (x - avgScale r_dom r f f_avg ν • z) ν‖ ≤ BH := by
          rw [norm_smul, Real.norm_of_nonneg hν.le]
          exact (mul_le_mul_of_nonneg_left (hHbar_BH s _ ν hν) hν.le).trans_eq
            (mul_inv_cancel_left₀ hν.ne' BH)
        linarith [hH_bdd s (x - avgScale r_dom r f f_avg ν • z)])
      (hψ_int_vol.mul_const (2 * BH))
      (Filter.Eventually.of_forall fun z s _ ↦ (avgL0 n (avgKernel n z)).hasFDerivAt.comp_hasDerivAt
        s (hasDerivAt_expFilter hH_tcont (fun u w _ ↦ hH_bdd u w) s
          (Set.mem_univ (x - avgScale r_dom r f f_avg ν • z)) hν))).2
    have hsplit : (∫ z, avgL0 n (avgKernel n z)
          (avgExtH r_dom f f_avg t (x - avgScale r_dom r f f_avg ν • z) -
            ν • avgBar r_dom f f_avg t (x - avgScale r_dom r f f_avg ν • z) ν)) =
        avgHConv r_dom r f f_avg t x ν - ν • avgU r_dom r f f_avg t x ν := by
      have hi1 := integrable_scaledConv_integrand (g := avgExtH r_dom f f_avg t) (avgL0 n) hψ_supp
        hψ_smooth.continuous (hH_cont.comp (continuous_const.prodMk continuous_id)) (hH_bdd t)
        (avgScale r_dom r f f_avg ν) x
      have hi2 := integrable_scaledConv_integrand (g := fun w ↦ avgBar r_dom f f_avg t w ν)
        (avgL0 n) hψ_supp hψ_smooth.continuous (hHbar_w t ν hν) (fun w ↦ hHbar_BH t w ν hν)
        (avgScale r_dom r f f_avg ν) x
      have heq_sub : (fun z ↦ avgL0 n (avgKernel n z)
            (avgExtH r_dom f f_avg t (x - avgScale r_dom r f f_avg ν • z) -
              ν • avgBar r_dom f f_avg t (x - avgScale r_dom r f f_avg ν • z) ν)) =
          fun z ↦ avgL0 n (avgKernel n z)
              (avgExtH r_dom f f_avg t (x - avgScale r_dom r f f_avg ν • z)) -
            ν • avgL0 n (avgKernel n z)
              (avgBar r_dom f f_avg t (x - avgScale r_dom r f f_avg ν • z) ν) := by
        ext z; simp [avgL0, smul_sub, smul_comm (avgKernel n z) ν]
      have hi2' : Integrable (fun z ↦ ν • avgL0 n (avgKernel n z)
          (avgBar r_dom f f_avg t (x - avgScale r_dom r f f_avg ν • z) ν)) volume := hi2.smul ν
      rw [heq_sub, integral_sub hi1 hi2', integral_smul]; rfl
    rwa [hsplit] at hd
  have hUt_eq : ∀ t x, ∀ ν > 0, deriv (fun s ↦ avgU r_dom r f f_avg s x ν) t =
      avgHConv r_dom r f f_avg t x ν - ν • avgU r_dom r f f_avg t x ν :=
    fun t x ν hν ↦ (hUt_hasDeriv t x ν hν).deriv
  have hHconv_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ avgHConv r_dom r f f_avg p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) :=
    continuousOn_scaledConv_param (avgL0 n) hψ_supp hψ_smooth.continuous ha_cont
      (hH_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).continuousOn
      fun _ _ ↦ ⟨BH, hBH0, fun t w _ _ ↦ hH_bdd t w⟩
  refine ⟨hUt_hasDeriv, hUt_eq,
    (hHconv_cont.sub ((continuous_snd.comp continuous_snd).continuousOn.smul hU_cont)).congr
      fun p hp ↦ hUt_eq p.1 p.2.1 p.2.2 hp.2.2, fun ν hν ↦ ?_⟩
  have h1_rap := isUniformlyRAPOn_scaledConv (avgL0 n) (avgScale r_dom r f f_avg ν) hψ_supp
    hψ_smooth.continuous hH_rap
  have h1_erg := fun x ↦ hasErgodicMean_zero_scaledConv (avgL0 n) (avgScale r_dom r f f_avg ν)
    hψ_supp hψ_smooth.continuous hH_cont ⟨BH, hBH0, hH_bdd⟩ hH_erg x
  refine ⟨?_, fun x ↦ ?_⟩
  · have hsub := h1_rap.sub ((hU_rap ν hν).const_smul ν)
    have heq_fn : (fun t x ↦
        scaledConv (avgL0 n) (avgKernel n) (avgExtH r_dom f f_avg t)
          (avgScale r_dom r f f_avg ν) x -
          ν • avgU r_dom r f f_avg t x ν) =
        fun t x ↦ deriv (fun s ↦ avgU r_dom r f f_avg s x ν) t := by
      funext t x; exact (hUt_eq t x ν hν).symm
    rwa [heq_fn] at hsub
  · have hc1 : Continuous fun t ↦ avgHConv r_dom r f f_avg t x ν :=
      hHconv_cont.comp_continuous (continuous_id.prodMk (continuous_const.prodMk continuous_const))
        fun _ ↦ ⟨trivial, trivial, hν⟩
    have hc2 : Continuous fun t ↦ ν • avgU r_dom r f f_avg t x ν :=
      (hU_cont.comp_continuous (continuous_id.prodMk (continuous_const.prodMk continuous_const))
        fun _ ↦ ⟨trivial, trivial, hν⟩).const_smul ν
    have hm : HasErgodicMean (fun t ↦ deriv (fun s ↦ avgU r_dom r f f_avg s x ν) t) 0 := by
      have hm0 := (h1_erg x).sub hc1 hc2 ((hU_erg ν hν x).const_smul ν)
      have heq_t : (fun t ↦ avgHConv r_dom r f f_avg t x ν - ν • avgU r_dom r f f_avg t x ν) =
          fun t ↦ deriv (fun s ↦ avgU r_dom r f f_avg s x ν) t :=
        funext fun t ↦ (hUt_eq t x ν hν).symm
      rw [heq_t, smul_zero, sub_zero] at hm0; exact hm0
    exact hm

private lemma stage4a_hasFDerivAt_Hconv {BDH : ℝ}
    (hr₁_pos : 0 < r₁) (hr₂_gt : r₁ < r₂) (hr₂_lt : r₂ < r_dom)
    (hH_bdd : ∀ t w, ‖avgExtH r_dom f f_avg t w‖ ≤ BDH)
    (hH_cont : Continuous (Function.uncurry (avgExtH r_dom f f_avg)))
    (ha_pos : ∀ ν > 0, 0 < avgScale r_dom r f f_avg ν)
    (hBDH : ∀ t, ∀ z ∈ Metric.closedBall 0 r₂, ‖avgDH f f_avg t z‖ ≤ BDH)
    (hDH_ext_rap : IsUniformlyRAPOn Set.univ (avgDHExt r₂ f f_avg))
    (hH_fderiv_ball : ∀ t, ∀ z ∈ Metric.ball 0 r_dom,
      HasFDerivAt (avgExtH r_dom f f_avg t) (avgDH f f_avg t z) z)
    (ν : ℝ) (hν : 0 < ν) (ha_le : avgScale r_dom r f f_avg ν ≤ r₂ - r₁)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.ball 0 r₁) :
    HasFDerivAt (fun y ↦ avgHConv r_dom r f f_avg t y ν)
      (scaledConv (ContinuousLinearMap.lsmul ℝ ℝ) (avgKernel n) (avgDHExt r₂ f f_avg t)
        (avgScale r_dom r f f_avg ν) x) x := by
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans hr₂_gt
  have hmem_K₂ : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₁,
      ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      y - avgScale r_dom r f f_avg ν • z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂ :=
    fun y hy z hz ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hy hz; rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖y - avgScale r_dom r f f_avg ν • z‖ ≤ ‖y‖ + avgScale r_dom r f f_avg ν * ‖z‖ :=
            (norm_sub_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg (ha_pos ν hν).le])
        _ ≤ r₁ + (r₂ - r₁) * 1 := add_le_add hy.le
              (mul_le_mul ha_le hz.le (norm_nonneg _) (by linarith))
        _ = r₂ := by ring
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Metric.ball 0 r₁)
    (F := fun y z ↦ avgKernel n z • avgExtH r_dom f f_avg t (y - avgScale r_dom r f f_avg ν • z))
    (F' := fun y z ↦ avgKernel n z • avgDHExt r₂ f f_avg t (y - avgScale r_dom r f f_avg ν • z))
    (bound := fun z ↦ avgKernel n z * BDH) (Metric.isOpen_ball.mem_nhds hx)
    (Filter.Eventually.of_forall fun y ↦ ((avgKernel_smooth n).continuous.smul
      (hH_cont.comp (continuous_const.prodMk (continuous_const.sub
        (continuous_const_smul (avgScale r_dom r f f_avg ν)))))).aestronglyMeasurable)
    (integrable_scaledConv_integrand (avgL0 n) (avgKernel_supp n) (avgKernel_smooth n).continuous
      (hH_cont.comp (continuous_const.prodMk continuous_id)) (hH_bdd t)
      (avgScale r_dom r f f_avg ν) x)
    ((avgKernel_smooth n).continuous.smul (hDH_ext_rap.2.1.continuous.comp
      (continuous_const.prodMk ((continuous_const.sub
        (continuous_const_smul (avgScale r_dom r f f_avg ν))).subtype_mk
          fun _ ↦ trivial)))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z y _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (avgKernel_nonneg n z)]
      exact mul_le_mul_of_nonneg_left (hBDH t _ (retractBall_mem hr₂_pos _))
        (avgKernel_nonneg n z))
    ((avgBump n).integrable_normed.mul_const BDH)
    (Filter.Eventually.of_forall fun z y hy ↦ by
      by_cases hz : avgKernel n z = 0
      · simp only [hz, zero_smul]; exact hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin n)) y
      · have hyz_K₂ := hmem_K₂ y hy z (by rwa [← avgKernel_ball n, Function.mem_support])
        have hret : avgDHExt r₂ f f_avg t (y - avgScale r_dom r f f_avg ν • z) =
            avgDH f f_avg t (y - avgScale r_dom r f f_avg ν • z) :=
          congrArg (avgDH f f_avg t) (retractBall_of_mem hr₂_pos hyz_K₂)
        rw [hret]
        exact (((hH_fderiv_ball t _ (Metric.closedBall_subset_ball hr₂_lt hyz_K₂)).comp y
          ((hasFDerivAt_id y).sub_const _)).const_smul (avgKernel n z)).congr_fderiv
          (by ext v i; dsimp))

private lemma stage4a_Hconv_fderiv (hSetup : AveragingSetup r_dom ν_max f f_avg) {BH : ℝ}
    (hr₁_pos : 0 < r₁) (hr₂_gt : r₁ < r₂) (hr₂_lt : r₂ < r_dom)
    (hH_bdd : ∀ t w, ‖avgExtH r_dom f f_avg t w‖ ≤ BH)
    (hH_cont : Continuous (Function.uncurry (avgExtH r_dom f f_avg)))
    (ha_pos : ∀ ν > 0, 0 < avgScale r_dom r f f_avg ν) :
    (∃ BDH, 0 ≤ BDH ∧
      (∀ t, ∀ z ∈ Metric.closedBall 0 r₂, ‖avgDH f f_avg t z‖ ≤ BDH)) ∧
    IsUniformlyRAPOn (Metric.closedBall 0 r₂) (avgDH f f_avg) ∧
    IsUniformlyRAPOn Set.univ (avgDHExt r₂ f f_avg) ∧
    (∀ t, ∀ z ∈ Metric.ball 0 r_dom, HasFDerivAt (avgExtH r_dom f f_avg t) (avgDH f f_avg t z) z) ∧
    (∀ ν > 0, avgScale r_dom r f f_avg ν ≤ r₂ - r₁ →
      ∀ t, ∀ x ∈ Metric.ball 0 r₁,
        HasFDerivAt (fun y ↦ avgHConv r_dom r f f_avg t y ν)
          (scaledConv (ContinuousLinearMap.lsmul ℝ ℝ) (avgKernel n) (avgDHExt r₂ f f_avg t)
            (avgScale r_dom r f f_avg ν) x) x) := by
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans hr₂_gt
  have hDf₀_rap_K₂ := hSetup.isUniformlyRAPOn_fderiv hSetup.zero_mem_Icc hr₂_lt
  have hDavg_cont_K₂ : ContinuousOn (fderiv ℝ f_avg) (Metric.closedBall 0 r₂) :=
    hSetup.hasFDerivAt_and_ergodicMean_avg.1.mono (Metric.closedBall_subset_ball hr₂_lt)
  rcases (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂).exists_bound_of_continuousOn
    hDavg_cont_K₂ with ⟨BDavg, hBDavg⟩
  have hDavg_rap_K₂ : IsUniformlyRAPOn (Metric.closedBall 0 r₂) (fun _ z ↦ fderiv ℝ f_avg z) :=
    isUniformlyRAPOn_const_fst
      ((isCompact_closedBall 0 r₂).uniformContinuousOn_of_continuous hDavg_cont_K₂) ⟨BDavg, hBDavg⟩
  have hDH_rap_K₂ : IsUniformlyRAPOn (Metric.closedBall 0 r₂) (avgDH f f_avg) :=
    hDf₀_rap_K₂.sub hDavg_rap_K₂
  rcases hDH_rap_K₂.1 with ⟨CDH, hCDH⟩
  let BDH : ℝ := max (max 0 BH) CDH
  have hBDH : ∀ t, ∀ z ∈ Metric.closedBall 0 r₂, ‖avgDH f f_avg t z‖ ≤ BDH := fun t z hz ↦
    (hCDH t z hz).trans (le_max_right _ CDH)
  have hH_fderiv_ball : ∀ t, ∀ z ∈ Metric.ball 0 r_dom,
      HasFDerivAt (avgExtH r_dom f f_avg t) (avgDH f f_avg t z) z := fun t z hz ↦
    (((hSetup.diff_on t 0 hSetup.zero_mem_Icc z hz).hasFDerivAt).sub
      (hSetup.hasFDerivAt_and_ergodicMean_avg.2 z hz).2).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw ↦
        congrArg (fun u ↦ f t u 0 - f_avg u)
          (retractBall_of_mem hSetup.r_pos (Metric.ball_subset_closedBall hw)))
  have hDH_ext_rap : IsUniformlyRAPOn Set.univ (avgDHExt r₂ f f_avg) :=
    hDH_rap_K₂.comp_family (isUniformlyRAPOn_const_fst
      (lipschitzWith_retractBall hr₂_pos).uniformContinuous.uniformContinuousOn
      ⟨r₂, fun x _ ↦ by
        have hm := retractBall_mem hr₂_pos x; rwa [Metric.mem_closedBall, dist_zero_right] at hm⟩)
      fun _ x _ ↦ retractBall_mem hr₂_pos x
  exact ⟨⟨BDH, (le_max_left 0 BH).trans (le_max_left _ CDH), hBDH⟩, hDH_rap_K₂, hDH_ext_rap,
    hH_fderiv_ball, fun ν hν ha_le t x hx ↦
      stage4a_hasFDerivAt_Hconv hr₁_pos hr₂_gt hr₂_lt
        (fun s w ↦ (hH_bdd s w).trans ((le_max_right 0 BH).trans (le_max_left _ CDH)))
        hH_cont ha_pos hBDH hDH_ext_rap hH_fderiv_ball ν hν ha_le t x hx⟩

private lemma stage4b_G_vanish (hSetup : AveragingSetup r_dom ν_max f f_avg) {BDH : ℝ}
    (hr₁_pos : 0 < r₁) (hr₂_gt : r₁ < r₂) (hr₂_lt : r₂ < r_dom)
    (hH_bdd : ∀ t w, ‖avgExtH r_dom f f_avg t w‖ ≤ BDH)
    (hH_rap : IsUniformlyRAPOn Set.univ (avgExtH r_dom f f_avg))
    (hH_cont : Continuous (Function.uncurry (avgExtH r_dom f f_avg)))
    (hξ_lim : Filter.Tendsto (avgXi r_dom f f_avg) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (ha_pos : ∀ ν > 0, 0 < avgScale r_dom r f f_avg ν)
    (ha_lim : Filter.Tendsto (avgScale r_dom r f f_avg) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hξ_div_a : Filter.Tendsto (fun ν ↦ avgXi r_dom f f_avg ν / avgScale r_dom r f f_avg ν)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hU_smooth : ∀ t, ∀ ν > 0, ContDiff ℝ ∞ (fun x ↦ avgU r_dom r f f_avg t x ν))
    (hνU_le : ∀ ν > 0, ∀ t x, ‖ν • avgU r_dom r f f_avg t x ν‖ ≤ avgXi r_dom f f_avg ν)
    (hνDU_le : ∀ ν > 0, ∀ t x, ‖ν • fderiv ℝ (fun y ↦ avgU r_dom r f f_avg t y ν) x‖ ≤
      avgC1 n * (avgXi r_dom f f_avg ν / avgScale r_dom r f f_avg ν))
    (hUt_eq : ∀ t x, ∀ ν > 0, deriv (fun s ↦ avgU r_dom r f f_avg s x ν) t =
      avgHConv r_dom r f f_avg t x ν - ν • avgU r_dom r f f_avg t x ν)
    (hDH_rap_K₂ : IsUniformlyRAPOn (Metric.closedBall 0 r₂) (avgDH f f_avg))
    (hBDH : ∀ t, ∀ z ∈ Metric.closedBall 0 r₂, ‖avgDH f f_avg t z‖ ≤ BDH)
    (hDH_ext_rap : IsUniformlyRAPOn Set.univ (avgDHExt r₂ f f_avg))
    (hH_fderiv_ball : ∀ t, ∀ z ∈ Metric.ball 0 r_dom,
      HasFDerivAt (avgExtH r_dom f f_avg t) (avgDH f f_avg t z) z)
    (hHconv_fderiv : ∀ ν > 0, avgScale r_dom r f f_avg ν ≤ r₂ - r₁ →
      ∀ t, ∀ x ∈ Metric.ball 0 r₁, HasFDerivAt (fun y ↦ avgHConv r_dom r f f_avg t y ν)
        (scaledConv (ContinuousLinearMap.lsmul ℝ ℝ) (avgKernel n) (avgDHExt r₂ f f_avg t)
          (avgScale r_dom r f f_avg ν) x) x) :
    ∀ ε > 0, ∃ δ > 0, ∀ ν > 0, ν ≤ ν_max → ν < δ → ∀ t : ℝ, ∀ x ∈ Metric.ball 0 r₁,
      ‖avgG r_dom r f f_avg t x ν‖ ≤ ε ∧
      ‖fderiv ℝ (fun y ↦ avgG r_dom r f f_avg t y ν) x‖ ≤ ε := by
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans hr₂_gt
  have hr₁_lt : r₁ < r_dom := hr₂_gt.trans hr₂_lt
  intro ε hε
  rcases Metric.uniformContinuous_iff.mp hH_rap.2.1 (ε / 3) (by positivity) with ⟨η₁, hη₁, hH_uc⟩
  rcases hDH_rap_K₂.equi_space (ε / 3) (by positivity) with ⟨η₂, hη₂, hDH_equi⟩
  rcases hSetup.tendsto_f (ε / 3) (by positivity) with ⟨δ_f, hδ_f, htf⟩
  rcases hSetup.tendsto_fderiv (ε / 3) (by positivity) with ⟨δ_df, hδ_df, htdf⟩
  have hDU_tend : Filter.Tendsto
      (fun ν ↦ avgC1 n * (avgXi r_dom f f_avg ν / avgScale r_dom r f f_avg ν))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [mul_zero] using hξ_div_a.const_mul (avgC1 n)
  have hDU_ev := hDU_tend.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by positivity))
  rcases Metric.mem_nhdsWithin_iff.mp ((ha_lim.eventually (gt_mem_nhds (by positivity :
      0 < min (r₂ - r₁) (min η₁ η₂)))).and ((hξ_lim.eventually (gt_mem_nhds (by positivity :
      0 < ε / 3))).and hDU_ev)) with ⟨δ₀, hδ₀, hball₀⟩
  refine ⟨min δ₀ (min δ_f δ_df), by positivity, fun ν hν hν_max hν_lt t x hx ↦ ?_⟩
  rcases hball₀ ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hν]
                    exact hν_lt.trans_le (min_le_left _ _), hν⟩ with ⟨ha_sm, hξ_sm, hDU_sm⟩
  have ha_r : avgScale r_dom r f f_avg ν ≤ r₂ - r₁ := (ha_sm.trans_le (min_le_left _ _)).le
  have hx_dom : x ∈ Metric.ball 0 r_dom := Metric.ball_subset_ball hr₁_lt.le hx
  have hG_eq_near : ∀ᶠ y in nhds x, avgG r_dom r f f_avg t y ν =
      (avgHConv r_dom r f f_avg t y ν - avgExtH r_dom f f_avg t y) -
        ν • avgU r_dom r f f_avg t y ν - (f t y ν - f t y 0) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    dsimp [avgG, avgExtH]
    rw [hUt_eq t y ν hν, retractBall_of_mem hSetup.r_pos
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball hr₁_lt.le hy))]; abel
  have hGbar_le : ‖avgHConv r_dom r f f_avg t x ν - avgExtH r_dom f f_avg t x‖ ≤ ε / 3 := by
    have hconst : avgExtH r_dom f f_avg t x = ∫ z, avgKernel n z • avgExtH r_dom f f_avg t x :=
      ((avgBump n).integral_normed_smul volume _).symm
    have hi1 := integrable_scaledConv_integrand (avgL0 n) (avgKernel_supp n)
      (avgKernel_smooth n).continuous (hH_cont.comp (continuous_const.prodMk continuous_id))
      (hH_bdd t) (avgScale r_dom r f f_avg ν) x
    change ‖(∫ z, avgKernel n z • avgExtH r_dom f f_avg t (x - avgScale r_dom r f f_avg ν • z)) -
      avgExtH r_dom f f_avg t x‖ ≤ ε / 3
    have hi1' : Integrable
        (fun z ↦ avgKernel n z • avgExtH r_dom f f_avg t (x - avgScale r_dom r f f_avg ν • z))
        volume := hi1
    have hi2 : Integrable (fun z ↦ avgKernel n z • avgExtH r_dom f f_avg t x) volume :=
      (avgBump n).integrable_normed.smul_const _
    rw [hconst, ← integral_sub hi1' hi2]
    calc ‖∫ z, (avgKernel n z • avgExtH r_dom f f_avg t (x - avgScale r_dom r f f_avg ν • z) -
            avgKernel n z • avgExtH r_dom f f_avg t x)‖
        ≤ ∫ z, ‖avgKernel n z • (avgExtH r_dom f f_avg t (x - avgScale r_dom r f f_avg ν • z) -
            avgExtH r_dom f f_avg t x)‖ := by
            simp_rw [← smul_sub]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ z, avgKernel n z * (ε / 3) := integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((avgBump n).integrable_normed.mul_const (ε / 3))
          (Filter.Eventually.of_forall fun z ↦ by
            by_cases hz : avgKernel n z = 0
            · simp [hz]
            · have hz1 : ‖z‖ < 1 := by
                have : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
                  rwa [← avgKernel_ball n, Function.mem_support]
                simpa [Metric.mem_ball, dist_zero_right] using this
              dsimp only; rw [norm_smul, Real.norm_of_nonneg (avgKernel_nonneg n z)]
              refine mul_le_mul_of_nonneg_left ?_ (avgKernel_nonneg n z)
              have hlt := hH_uc (a := (t, ⟨x - avgScale r_dom r f f_avg ν • z, trivial⟩))
                (b := (t, ⟨x, trivial⟩)) (by
                rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq,
                  dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
                  Real.norm_of_nonneg (ha_pos ν hν).le]
                exact (mul_le_of_le_one_right (ha_pos ν hν).le hz1.le).trans_lt
                  ((ha_sm.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)))
              rw [dist_eq_norm] at hlt; exact hlt.le)
      _ = ε / 3 := by rw [integral_mul_const, avgKernel_int n, one_mul]
  have hDGbar_le : ‖scaledConv (ContinuousLinearMap.lsmul ℝ ℝ) (avgKernel n) (avgDHExt r₂ f f_avg t)
      (avgScale r_dom r f f_avg ν) x - avgDH f f_avg t x‖ ≤ ε / 3 := by
    have hconst : avgDH f f_avg t x = ∫ z, avgKernel n z • avgDH f f_avg t x :=
      ((avgBump n).integral_normed_smul volume _).symm
    have hi1 := integrable_scaledConv_integrand (ContinuousLinearMap.lsmul ℝ ℝ) (avgKernel_supp n)
      (avgKernel_smooth n).continuous (hDH_ext_rap.2.1.continuous.comp
        (continuous_const.prodMk (continuous_id.subtype_mk fun _ ↦ trivial)))
      (fun w ↦ hBDH t _ (retractBall_mem hr₂_pos w)) (avgScale r_dom r f f_avg ν) x
    change ‖(∫ z, avgKernel n z • avgDHExt r₂ f f_avg t (x - avgScale r_dom r f f_avg ν • z)) -
      avgDH f f_avg t x‖ ≤ ε / 3
    have hi1' : Integrable
        (fun z ↦ avgKernel n z • avgDHExt r₂ f f_avg t (x - avgScale r_dom r f f_avg ν • z))
        volume := hi1
    have hi2 : Integrable (fun z ↦ avgKernel n z • avgDH f f_avg t x) volume :=
      (avgBump n).integrable_normed.smul_const _
    rw [hconst, ← integral_sub hi1' hi2]
    calc ‖∫ z, (avgKernel n z • avgDHExt r₂ f f_avg t (x - avgScale r_dom r f f_avg ν • z) -
            avgKernel n z • avgDH f f_avg t x)‖
        ≤ ∫ z, ‖avgKernel n z • (avgDHExt r₂ f f_avg t (x - avgScale r_dom r f f_avg ν • z) -
            avgDH f f_avg t x)‖ := by
            simp_rw [← smul_sub]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ z, avgKernel n z * (ε / 3) := integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((avgBump n).integrable_normed.mul_const (ε / 3))
          (Filter.Eventually.of_forall fun z ↦ by
            by_cases hz : avgKernel n z = 0
            · simp [hz]
            · have hz1 : ‖z‖ < 1 := by
                have : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
                  rwa [← avgKernel_ball n, Function.mem_support]
                simpa [Metric.mem_ball, dist_zero_right] using this
              have hxz_K₂ : x - avgScale r_dom r f f_avg ν • z ∈ Metric.closedBall 0 r₂ := by
                rw [Metric.mem_ball, dist_zero_right] at hx
                rw [Metric.mem_closedBall, dist_zero_right]
                calc ‖x - avgScale r_dom r f f_avg ν • z‖
                    ≤ ‖x‖ + avgScale r_dom r f f_avg ν * ‖z‖ :=
                      (norm_sub_le _ _).trans (by
                        rw [norm_smul, Real.norm_of_nonneg (ha_pos ν hν).le])
                  _ ≤ r₁ + (r₂ - r₁) * 1 := add_le_add hx.le
                      (mul_le_mul ha_r hz1.le (norm_nonneg _) (by linarith))
                  _ = r₂ := by ring
              dsimp only; rw [norm_smul, Real.norm_of_nonneg (avgKernel_nonneg n z)]
              refine mul_le_mul_of_nonneg_left ?_ (avgKernel_nonneg n z)
              dsimp [avgDHExt]; rw [retractBall_of_mem hr₂_pos hxz_K₂]
              exact hDH_equi t _ hxz_K₂ x
                (Metric.ball_subset_closedBall (Metric.ball_subset_ball hr₂_gt.le hx)) (by
                rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (ha_pos ν hν).le]
                exact (mul_le_of_le_one_right (ha_pos ν hν).le hz1.le).trans
                  ((ha_sm.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).le))
      _ = ε / 3 := by rw [integral_mul_const, avgKernel_int n, one_mul]
  have hdG : HasFDerivAt (fun y ↦ avgG r_dom r f f_avg t y ν)
      ((scaledConv (ContinuousLinearMap.lsmul ℝ ℝ) (avgKernel n) (avgDHExt r₂ f f_avg t)
        (avgScale r_dom r f f_avg ν) x - avgDH f f_avg t x) -
        ν • fderiv ℝ (fun y ↦ avgU r_dom r f f_avg t y ν) x -
        (fderiv ℝ (fun y ↦ f t y ν) x - fderiv ℝ (fun y ↦ f t y 0) x)) x :=
    ((((hHconv_fderiv ν hν ha_r t x hx).sub (hH_fderiv_ball t x hx_dom)).sub
      (((hU_smooth t ν hν).differentiable (by decide)).differentiableAt.hasFDerivAt.const_smul
        ν)).sub (((hSetup.diff_on t ν ⟨hν.le, hν_max⟩ x hx_dom).hasFDerivAt).sub
          (hSetup.diff_on t 0 hSetup.zero_mem_Icc x hx_dom).hasFDerivAt)).congr_of_eventuallyEq
      hG_eq_near
  refine ⟨?_, ?_⟩
  · rw [hG_eq_near.self_of_nhds]
    have h2 := htf ν ⟨hν.le, hν_max⟩ (hν_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      t x (Metric.ball_subset_closedBall hx_dom)
    exact ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add hGbar_le ((hνU_le ν hν t x).trans hξ_sm.le))) h2)).trans (by linarith)
  · rw [hdG.fderiv]
    have h2 := htdf ν ⟨hν.le, hν_max⟩ (hν_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      t x hx_dom
    exact ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add hDGbar_le ((hνDU_le ν hν t x).trans hDU_sm.le))) h2)).trans (by linarith)

end StagedFieldAnalysis

end AveragingFieldHelpers

/-- **Mollified exponential-filter corrector field for averaging**: given
`AveragingSetup r_dom ν_max f f_avg` and `0 < r < r_dom`, constructs the smooth corrector
`U(t, x, ν)`, homological defect `G(t, x, ν) = ∂_t U(t, x, ν) - f(t, x, ν) + f_avg(x)`, Laplace
mollification scale `a(ν)` satisfying `C^∞` spatial regularity, `RAP` and zero-ergodic-mean
preservation, `O(ξ(ν) / a(ν))` and `O(ξ(ν) / a(ν)^2)` derivative bounds, and uniform convergence
`G → 0` and `D_x G → 0` on `Metric.ball 0 r₁` (`r₁ = (r + r_dom) / 2`) as `ν → 0⁺`. -/
theorem averaging_field_exists {n : ℕ} {r_dom ν_max r : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {f_avg : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hSetup : AveragingSetup r_dom ν_max f f_avg) (hr_pos : 0 < r) (hr_lt : r < r_dom) :
    let r₁ : ℝ := (r + r_dom) / 2
    ∃ (U G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
      (ξ a : ℝ → ℝ) (C₁ C₂ : ℝ),
      0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ ν > 0, 0 ≤ ξ ν) ∧
      ContinuousOn ξ (Set.Ioi 0) ∧
      Filter.Tendsto ξ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      (∀ ν > 0, 0 < a ν) ∧
      ContinuousOn a (Set.Ioi 0) ∧
      Filter.Tendsto a (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Filter.Tendsto (fun ν ↦ ξ ν / a ν) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Filter.Tendsto (fun ν ↦ ξ ν / a ν ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ U p.1 p.2.1 p.2.2)
        (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) ∧
      (∀ t : ℝ, ∀ ν > 0, ContDiff ℝ ∞ (fun x ↦ U t x ν)) ∧
      (∀ ν > 0, ∀ k : ℕ,
        IsUniformlyRAPOn Set.univ
          (fun t x ↦ iteratedFDeriv ℝ k (fun y ↦ U t y ν) x) ∧
        ∀ x, HasErgodicMean
          (fun t ↦ iteratedFDeriv ℝ k (fun y ↦ U t y ν) x) 0) ∧
      (∀ ν > 0, IsUniformlyRAPOn Set.univ (fun t x ↦ U t x ν)) ∧
      (∀ ν > 0, ∀ x, HasErgodicMean (fun t ↦ U t x ν) 0) ∧
      (∀ ν > 0, ∀ t x, ‖ν • U t x ν‖ ≤ ξ ν) ∧
      (∀ ν > 0, ∀ t x, ‖ν • fderiv ℝ (fun y ↦ U t y ν) x‖ ≤ C₁ * (ξ ν / a ν)) ∧
      (∀ ν > 0, ∀ t x, ‖ν • fderiv ℝ (fderiv ℝ (fun y ↦ U t y ν)) x‖ ≤ C₂ * (ξ ν / a ν ^ 2)) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦
        fderiv ℝ (fun y ↦ U p.1 y p.2.2) p.2.1) (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) ∧
      (∀ ν > 0, IsUniformlyRAPOn Set.univ
        (fun t x ↦ fderiv ℝ (fun y ↦ U t y ν) x)) ∧
      (∀ ν > 0, IsUniformlyRAPOn Set.univ
        (fun t x ↦ fderiv ℝ (fderiv ℝ (fun y ↦ U t y ν)) x)) ∧
      (∀ t x, ∀ ν > 0, HasDerivAt (fun s ↦ U s x ν) (deriv (fun s ↦ U s x ν) t) t) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦
        deriv (fun s ↦ U s p.2.1 p.2.2) p.1) (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) ∧
      (∀ ν > 0,
        IsUniformlyRAPOn Set.univ (fun t x ↦ deriv (fun s ↦ U s x ν) t) ∧
        ∀ x, HasErgodicMean (fun t ↦ deriv (fun s ↦ U s x ν) t) 0) ∧
      (∀ t x, ∀ ν > 0, G t x ν = deriv (fun s ↦ U s x ν) t - f t x ν + f_avg x) ∧
      (∀ ν ∈ Set.Ioc 0 ν_max, ∀ t, ∀ x ∈ Metric.ball 0 r₁,
        HasFDerivAt (fun y ↦ G t y ν) (fderiv ℝ (fun y ↦ G t y ν) x) x) ∧
      (∀ ν ∈ Set.Ioc 0 ν_max,
        IsUniformlyRAPOn (Metric.closedBall 0 r)
          (fun t x ↦ fderiv ℝ (fun y ↦ G t y ν) x)) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ ν > 0, ν ≤ ν_max → ν < δ → ∀ t : ℝ,
        ∀ x ∈ Metric.ball 0 r₁,
          ‖G t x ν‖ ≤ ε ∧ ‖fderiv ℝ (fun y ↦ G t y ν) x‖ ≤ ε) := by
  dsimp only
  let r₁ : ℝ := (r + r_dom) / 2; let r₂ : ℝ := (r₁ + r_dom) / 2
  have hr₁_gt : r < r₁ := by dsimp [r₁]; linarith
  have hr₂_gt : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr₂_lt : r₂ < r_dom := by dsimp [r₁, r₂]; linarith
  have hr₁_pos : 0 < r₁ := hr_pos.trans hr₁_gt
  rcases stage1_extH_and_xi hSetup with
    ⟨⟨Bf₀, Bavg, hBf₀0, hBavg0, _, _, hH_bdd⟩, hH_rap, hH_cont, hH_erg,
      hξ_dom, hξ_cont, hξ_lim, hξ_nonneg⟩
  rcases stage2_scale_and_bar hSetup hr_lt (add_nonneg hBf₀0 hBavg0) hH_bdd hH_rap hH_cont hH_erg
      hξ_dom hξ_cont hξ_lim hξ_nonneg with
    ⟨hHbar_ξ, hHbar_BH, hHbar_cont, hHbar_rap, hHbar_erg,
      ha_pos, ha_cont, ha_lim, hξ_div_a, hξ_div_a2⟩
  rcases stage3a_fieldU_spatial (add_nonneg hBf₀0 hBavg0) hξ_nonneg hHbar_ξ hHbar_BH hHbar_cont
      hHbar_rap hHbar_erg ha_pos ha_cont with
    ⟨hU_cont, hU_smooth, hU_iter, hU_rap, hU_erg, hνU_le, hνDU_le, hνD2U_le,
      hDU_cont, hDU_rap, hD2U_rap⟩
  rcases stage3b_fieldU_temporal (add_nonneg hBf₀0 hBavg0) hH_bdd hH_rap hH_cont hH_erg hHbar_BH
      hHbar_cont ha_cont hU_cont hU_rap hU_erg with
    ⟨hUt_hasDeriv, hUt_eq, hUt_cont, hUt_rap_erg⟩
  rcases stage4a_Hconv_fderiv hSetup hr₁_pos hr₂_gt hr₂_lt hH_bdd hH_cont ha_pos with
    ⟨⟨BDH, hBDH0, hBDH⟩, hDH_rap_K₂, hDH_ext_rap, hH_fderiv_ball, hHconv_fderiv⟩
  have hG_vanish := stage4b_G_vanish (BDH := max (Bf₀ + Bavg) BDH) hSetup hr₁_pos hr₂_gt hr₂_lt
    (fun t w ↦ (hH_bdd t w).trans (le_max_left (Bf₀ + Bavg) BDH))
    hH_rap hH_cont hξ_lim ha_pos ha_lim hξ_div_a hU_smooth hνU_le hνDU_le hUt_eq
    hDH_rap_K₂ (fun t z hz ↦ (hBDH t z hz).trans (le_max_right (Bf₀ + Bavg) BDH))
    hDH_ext_rap hH_fderiv_ball hHconv_fderiv
  have hG_hasFDeriv : ∀ ν ∈ Set.Ioc 0 ν_max, ∀ t, ∀ x ∈ Metric.ball 0 r₁,
      HasFDerivAt (fun y ↦ avgG r_dom r f f_avg t y ν)
        (fderiv ℝ (fun y ↦ avgG r_dom r f f_avg t y ν) x) x := fun ν hν t x hx ↦ by
    have ha_le : avgScale r_dom r f f_avg ν ≤ r₂ - r₁ := by
      dsimp [avgScale]; exact (min_le_left _ _).trans (by dsimp [r₁, r₂]; linarith)
    have hx_dom : x ∈ Metric.ball 0 r_dom := Metric.ball_subset_ball (hr₂_gt.trans hr₂_lt).le hx
    have hG_eq : ∀ᶠ y in nhds x, avgG r_dom r f f_avg t y ν =
        (avgHConv r_dom r f f_avg t y ν - avgExtH r_dom f f_avg t y) -
          ν • avgU r_dom r f f_avg t y ν - (f t y ν - f t y 0) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      dsimp [avgG, avgExtH]
      rw [hUt_eq t y ν hν.1, retractBall_of_mem hSetup.r_pos
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (hr₂_gt.trans hr₂_lt).le hy))]
      abel
    have hdG := ((((hHconv_fderiv ν hν.1 ha_le t x hx).sub (hH_fderiv_ball t x hx_dom)).sub
      (((hU_smooth t ν hν.1).differentiable (by decide)).differentiableAt.hasFDerivAt.const_smul
        ν)).sub (((hSetup.diff_on t ν ⟨hν.1.le, hν.2⟩ x hx_dom).hasFDerivAt).sub
          (hSetup.diff_on t 0 hSetup.zero_mem_Icc x hx_dom).hasFDerivAt)).congr_of_eventuallyEq
      hG_eq
    exact hdG.fderiv ▸ hdG
  refine ⟨avgU r_dom r f f_avg, avgG r_dom r f f_avg, avgXi r_dom f f_avg, avgScale r_dom r f f_avg,
    avgC1 n, avgC2 n, avgC1_nonneg n, avgC2_nonneg n, hξ_nonneg, hξ_cont, hξ_lim,
    ha_pos, ha_cont, ha_lim, hξ_div_a, hξ_div_a2, hU_cont, hU_smooth, hU_iter, hU_rap, hU_erg,
    hνU_le, hνDU_le, hνD2U_le, hDU_cont, hDU_rap, hD2U_rap,
    fun t x ν hν ↦ (hUt_hasDeriv t x ν hν).congr_deriv (hUt_eq t x ν hν).symm,
    hUt_cont, hUt_rap_erg, fun _ _ _ _ ↦ rfl, hG_hasFDeriv, fun ν hν ↦ ?_, hG_vanish⟩
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 r
  have ha_le : avgScale r_dom r f f_avg ν ≤ r₂ - r₁ := by
    dsimp [avgScale]; exact (min_le_left _ _).trans (by dsimp [r₁, r₂]; linarith)
  have hconv_DH := (isUniformlyRAPOn_scaledConv (ContinuousLinearMap.lsmul ℝ ℝ)
    (avgScale r_dom r f f_avg ν) (avgKernel_supp n) (avgKernel_smooth n).continuous
    hDH_ext_rap).mono (Set.subset_univ K)
  have hDH_K := hDH_rap_K₂.mono (Metric.closedBall_subset_closedBall (hr₁_gt.trans hr₂_gt).le)
  have hM_K := ((hDU_rap ν hν.1).const_smul ν).mono (Set.subset_univ K)
  have hDf_diff_K := ((hSetup.isUniformlyRAPOn_fderiv ⟨hν.1.le, hν.2⟩ hr₂_lt).sub
    (hSetup.isUniformlyRAPOn_fderiv hSetup.zero_mem_Icc hr₂_lt)).mono
    (Metric.closedBall_subset_closedBall (hr₁_gt.trans hr₂_gt).le)
  have hsum := ((hconv_DH.sub hDH_K).sub hM_K).sub hDf_diff_K
  have heq : ∀ t, ∀ x ∈ K,
      scaledConv (ContinuousLinearMap.lsmul ℝ ℝ) (avgKernel n) (avgDHExt r₂ f f_avg t)
        (avgScale r_dom r f f_avg ν) x - avgDH f f_avg t x -
        ν • fderiv ℝ (fun y ↦ avgU r_dom r f f_avg t y ν) x -
        (fderiv ℝ (fun z ↦ f t z ν) x - fderiv ℝ (fun w ↦ f t w 0) x) =
      fderiv ℝ (fun y ↦ avgG r_dom r f f_avg t y ν) x := by
    intro t x hx
    have hy_b1 : x ∈ Metric.ball 0 r₁ := Metric.closedBall_subset_ball hr₁_gt hx
    have hy_dom : x ∈ Metric.ball 0 r_dom :=
      Metric.ball_subset_ball (hr₂_gt.trans hr₂_lt).le hy_b1
    have hG_eq : (fun z ↦ avgG r_dom r f f_avg t z ν) =ᶠ[nhds x] fun z ↦
        (avgHConv r_dom r f f_avg t z ν - avgExtH r_dom f f_avg t z) -
          ν • avgU r_dom r f f_avg t z ν - (f t z ν - f t z 0) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy_b1] with z hz
      dsimp [avgG, avgExtH]
      rw [hUt_eq t z ν hν.1, retractBall_of_mem hSetup.r_pos
        (Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (hr₂_gt.trans hr₂_lt).le hz))]
      abel
    have hdG := (((hHconv_fderiv ν hν.1 ha_le t x hy_b1).sub
      (hH_fderiv_ball t x hy_dom)).sub (((hU_smooth t ν hν.1).differentiable
      (by decide)).differentiableAt.hasFDerivAt.const_smul ν)).sub
      (((hSetup.diff_on t ν ⟨hν.1.le, hν.2⟩ x hy_dom).hasFDerivAt).sub
        (hSetup.diff_on t 0 hSetup.zero_mem_Icc x hy_dom).hasFDerivAt)
    rw [hG_eq.fderiv_eq]
    exact hdG.fderiv.symm
  refine ⟨?_, ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨C, hC⟩ := hsum.1
    exact ⟨C, fun t x hx ↦ by dsimp only; rw [← heq t x hx]; exact hC t x hx⟩
  · exact (congrArg UniformContinuous
      (funext fun p : ℝ × K ↦ heq p.1 p.2.1 p.2.2)).mp hsum.2.1
  · obtain ⟨L, hL, hrel⟩ := hsum.2.2 ε hε
    refine ⟨L, hL, fun a ↦ ?_⟩
    obtain ⟨τ, ⟨ε', hε', R, hR, hbd⟩, hτ⟩ := hrel a
    exact ⟨τ, ⟨ε', hε', R, hR, fun t ht x hx ↦ by
      dsimp only; rw [← heq (t + τ) x hx, ← heq t x hx]; exact hbd t ht x hx⟩, hτ⟩

end Papers.arxiv_2509_11069

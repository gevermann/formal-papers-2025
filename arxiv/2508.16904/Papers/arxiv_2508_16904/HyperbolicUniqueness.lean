module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minghong Han, Bingsong Long, Hairong Yuan,
   "Uniqueness of transonic shock solutions in general approximate nozzles for steady potential
   flow", arXiv:2508.16904, https://arxiv.org/abs/2508.16904v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16904.Defs
public import Papers.arxiv_2508_16904.GasDynamics
public import Papers.arxiv_2508_16904.GraphGreen

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Divergence Form, Global Mass Conservation, Choking Counterexamples, and Hyperbolic Uniqueness

Divergence-form equivalence of the axisymmetric steady potential flow PDE, global mass flux
conservation across the upstream and downstream domains, positivity and space-likeness of the
upstream shock normal velocity, explicit choking counterexamples on `S²` and general axisymmetric
nozzles `M`, and hyperbolic uniqueness in the upstream supersonic region `Ω⁻` via an exponential
energy-momentum current and 2D graph-domain Green's theorem.
-/

public section

namespace Papers.arxiv_2508_16904

open Filter MeasureTheory Set Topology

/-! ### Part 0: Calculus and periodicity helpers -/

private lemma continuous_mkE2_graph {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun y => mkE2 (f y) y) := by
  have h : (fun y => mkE2 (f y) y) = fun y => f y • e1 + y • e2 := funext fun _ => mkE2_eq_add _ _
  rw [h]; exact (hf.smul continuous_const).add (continuous_id.smul continuous_const)

private lemma continuous_mkE2_const (c : ℝ) : Continuous (fun y => mkE2 c y) :=
  continuous_mkE2_graph continuous_const

private lemma continuous_mkE2_fst (y : ℝ) : Continuous (fun t => mkE2 t y) := by
  have h : (fun t => mkE2 t y) = fun t => t • e1 + y • e2 := funext fun _ => mkE2_eq_add _ _
  rw [h]; exact (continuous_id.smul continuous_const).add continuous_const

private lemma contDiffAt_partial1 {φ : E2 → ℝ} {x : E2} (hφ : ContDiffAt ℝ 2 φ x) :
    ContDiffAt ℝ 1 (partial1 φ) x := by
  rw [show partial1 φ = fun z => ContinuousLinearMap.apply ℝ ℝ e1 (fderiv ℝ φ z) from
    funext (partial1_def φ)]
  exact (ContinuousLinearMap.apply ℝ ℝ e1).contDiff.contDiffAt.comp x
    (hφ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))

private lemma contDiffAt_partial2 {φ : E2 → ℝ} {x : E2} (hφ : ContDiffAt ℝ 2 φ x) :
    ContDiffAt ℝ 1 (partial2 φ) x := by
  rw [show partial2 φ = fun z => ContinuousLinearMap.apply ℝ ℝ e2 (fderiv ℝ φ z) from
    funext (partial2_def φ)]
  exact (ContinuousLinearMap.apply ℝ ℝ e2).contDiff.contDiffAt.comp x
    (hφ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))

private lemma partial1_eq_of_hasDerivAt {f : E2 → ℝ} {x : E2} {v : ℝ}
    (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun t => f (mkE2 t (x 1))) v (x 0)) : partial1 f x = v := by
  rw [partial1_eq_deriv hf, hd.deriv]

private lemma partial2_eq_of_hasDerivAt {f : E2 → ℝ} {x : E2} {v : ℝ}
    (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun y => f (mkE2 (x 0) y)) v (x 1)) : partial2 f x = v := by
  rw [partial2_eq_deriv hf, hd.deriv]

private lemma hasDerivAt_partial1_fst {φ : E2 → ℝ} {x : E2} (hφ : ContDiffAt ℝ 2 φ x) :
    HasDerivAt (fun t => partial1 φ (mkE2 t (x 1))) (partial11 φ x) (x 0) := by
  have h := hasDerivAt_comp_fst (t := x 0) (y := x 1)
    (by rw [mkE2_eta]; exact (contDiffAt_partial1 hφ).differentiableAt (by norm_num))
  simpa [partial1_def, partial11_def, mkE2_eta] using h

private lemma hasDerivAt_partial1_snd {φ : E2 → ℝ} {x : E2} (hφ : ContDiffAt ℝ 2 φ x) :
    HasDerivAt (fun y => partial1 φ (mkE2 (x 0) y)) (partial12 φ x) (x 1) := by
  have h := hasDerivAt_comp_snd (t := x 0) (y := x 1)
    (by rw [mkE2_eta]; exact (contDiffAt_partial1 hφ).differentiableAt (by norm_num))
  simpa [partial2_def, partial12_def, mkE2_eta] using h

private lemma hasDerivAt_partial2_fst {φ : E2 → ℝ} {x : E2} (hφ : ContDiffAt ℝ 2 φ x) :
    HasDerivAt (fun t => partial2 φ (mkE2 t (x 1))) (partial12 φ x) (x 0) := by
  have h := hasDerivAt_comp_fst (t := x 0) (y := x 1)
    (by rw [mkE2_eta]; exact (contDiffAt_partial2 hφ).differentiableAt (by norm_num))
  rw [mkE2_eta, partial1_def, ← partial12_eq_partial21 hφ] at h
  exact h

private lemma hasDerivAt_partial2_snd {φ : E2 → ℝ} {x : E2} (hφ : ContDiffAt ℝ 2 φ x) :
    HasDerivAt (fun y => partial2 φ (mkE2 (x 0) y)) (partial22 φ x) (x 1) := by
  have h := hasDerivAt_comp_snd (t := x 0) (y := x 1)
    (by rw [mkE2_eta]; exact (contDiffAt_partial2 hφ).differentiableAt (by norm_num))
  simpa [partial2_def, partial22_def, mkE2_eta] using h

private lemma contDiffAt_metricGradSq {n : ℝ → ℝ} {φ : E2 → ℝ} {x : E2}
    (hφ : ContDiffAt ℝ 2 φ x) (hn : ContDiffAt ℝ 1 n (x 0)) (hn_ne : n (x 0) ≠ 0) :
    ContDiffAt ℝ 1 (metricGradSq n φ) x := by
  rw [show metricGradSq n φ = fun z => (partial1 φ z) ^ 2 + (partial2 φ z) ^ 2 / (n (z 0)) ^ 2
    from funext (metricGradSq_def n φ)]
  exact ((contDiffAt_partial1 hφ).pow 2).add
    (((contDiffAt_partial2 hφ).pow 2).div ((contDiffAt_of_comp_fst hn).pow 2) (pow_ne_zero 2 hn_ne))

private lemma periodic2_partial1_global {φ : E2 → ℝ} (hper : Periodic2 φ) :
    Periodic2 (partial1 φ) := by
  rw [periodic2_def]; intro x
  have hcomp : (fun z => φ (z + (2 * Real.pi) • e2)) = φ :=
    funext fun z => by rw [← shift2_eq_add]; exact (periodic2_def φ).mp hper z
  rw [partial1_def, partial1_def, shift2_eq_add,
    ← fderiv_comp_add_right ((2 * Real.pi) • e2), hcomp]

private lemma periodic2_partial2_global {φ : E2 → ℝ} (hper : Periodic2 φ) :
    Periodic2 (partial2 φ) := by
  rw [periodic2_def]; intro x
  have hcomp : (fun z => φ (z + (2 * Real.pi) • e2)) = φ :=
    funext fun z => by rw [← shift2_eq_add]; exact (periodic2_def φ).mp hper z
  rw [partial2_def, partial2_def, shift2_eq_add,
    ← fderiv_comp_add_right ((2 * Real.pi) • e2), hcomp]

private lemma periodic2_metricGradSq {n : ℝ → ℝ} {φ : E2 → ℝ} (hper : Periodic2 φ) :
    Periodic2 (metricGradSq n φ) := by
  rw [periodic2_def]; intro x
  rw [metricGradSq_def, metricGradSq_def, shift2_zero,
    (periodic2_def _).mp (periodic2_partial1_global hper) x,
    (periodic2_def _).mp (periodic2_partial2_global hper) x]

/-! ### Part 1: Divergence form equivalence -/

/-- Divergence-form equivalence for the axisymmetric steady potential flow equation:
`∂₁(n ρ ∂₁φ) + ∂₂(ρ ∂₂φ / n) = (n ρ / c²) · potentialFlowOp(φ)`. -/
theorem div_massFlux_eq_potentialFlowOp {γ c₀ : ℝ} {n : ℝ → ℝ} {φ : E2 → ℝ} {x : E2}
    (hγ : 1 < γ) (hφ : ContDiffAt ℝ 2 φ x) (hn : ContDiffAt ℝ 1 n (x 0))
    (hn_pos : 0 < n (x 0)) (hmax : metricGradSq n φ x < maxSpeed γ c₀ ^ 2) :
    partial1 (fun z => n (z 0) * density γ c₀ (metricGradSq n φ z) * partial1 φ z) x
      + partial2 (fun z => density γ c₀ (metricGradSq n φ z) * partial2 φ z / n (z 0)) x
    = n (x 0) * density γ c₀ (metricGradSq n φ x) / sonicSpeedSq γ c₀ (metricGradSq n φ x)
        * potentialFlowOp γ c₀ n φ x := by
  have hn_ne : n (x 0) ≠ 0 := hn_pos.ne'
  have hc2_ne : sonicSpeedSq γ c₀ (metricGradSq n φ x) ≠ 0 :=
    (sonicSpeedSq_pos_of_lt_maxSpeed hγ hmax).ne'
  have hnE_cd : ContDiffAt ℝ 1 (fun z : E2 => n (z 0)) x := contDiffAt_of_comp_fst hn
  have hρ_cd : ContDiffAt ℝ 1 (fun z => density γ c₀ (metricGradSq n φ z)) x :=
    ((contDiffAt_density hγ hmax).of_le (by norm_num)).comp x (contDiffAt_metricGradSq hφ hn hn_ne)
  have hP_diff : DifferentiableAt ℝ
      (fun z => n (z 0) * density γ c₀ (metricGradSq n φ z) * partial1 φ z) x :=
    ((hnE_cd.mul hρ_cd).mul (contDiffAt_partial1 hφ)).differentiableAt (by norm_num)
  have hQ_diff : DifferentiableAt ℝ
      (fun z => density γ c₀ (metricGradSq n φ z) * partial2 φ z / n (z 0)) x :=
    ((hρ_cd.mul (contDiffAt_partial2 hφ)).div hnE_cd hn_ne).differentiableAt (by norm_num)
  have hdn : HasDerivAt n (deriv n (x 0)) (x 0) := (hn.differentiableAt (by norm_num)).hasDerivAt
  have hdp1_fst := hasDerivAt_partial1_fst hφ
  have hdp2_fst := hasDerivAt_partial2_fst hφ
  have hdq_fst := ((hdp1_fst.fun_pow 2).fun_add
    ((hdp2_fst.fun_pow 2).fun_div (hdn.fun_pow 2) (pow_ne_zero 2 hn_ne)))
  have hdq_fst' := hdq_fst.congr_of_eventuallyEq (f₁ := fun t => metricGradSq n φ (mkE2 t (x 1)))
    (Filter.Eventually.of_forall fun t => by dsimp only; rw [metricGradSq_def, mkE2_zero])
  have hdρ_fst := (hasDerivAt_density hγ hmax).comp_of_eq (x 0) hdq_fst' (by simp)
  have hP_val := partial1_eq_of_hasDerivAt hP_diff
    (by simpa [mkE2_zero] using (hdn.fun_mul hdρ_fst).fun_mul hdp1_fst)
  have hdp1_snd := hasDerivAt_partial1_snd hφ
  have hdp2_snd := hasDerivAt_partial2_snd hφ
  have hdq_snd := (hdp1_snd.fun_pow 2).fun_add ((hdp2_snd.fun_pow 2).div_const ((n (x 0)) ^ 2))
  have hdq_snd' := hdq_snd.congr_of_eventuallyEq (f₁ := fun y => metricGradSq n φ (mkE2 (x 0) y))
    (Filter.Eventually.of_forall fun y => by dsimp only; rw [metricGradSq_def, mkE2_zero])
  have hdρ_snd := (hasDerivAt_density hγ hmax).comp_of_eq (x 1) hdq_snd' (by simp)
  have hQ_val := partial2_eq_of_hasDerivAt hQ_diff
    (by simpa [mkE2_zero] using (hdρ_snd.fun_mul hdp2_snd).div_const (n (x 0)))
  rw [hP_val, hQ_val, potentialFlowOp_def]
  field_simp
  ring

/-! ### Part 2: Global mass conservation, shock inflow positivity, and choking counterexamples -/

private lemma contDiffAt_massFlux_components {γ c₀ : ℝ} {n : ℝ → ℝ} {φ : E2 → ℝ} {x : E2}
    (hγ : 1 < γ) (hφ : ContDiffAt ℝ 2 φ x) (hn : ContDiffAt ℝ 1 n (x 0))
    (hn_pos : 0 < n (x 0)) (hmax : metricGradSq n φ x < maxSpeed γ c₀ ^ 2) :
    ContDiffAt ℝ 1 (fun z => n (z 0) * density γ c₀ (metricGradSq n φ z) * partial1 φ z) x ∧
    ContDiffAt ℝ 1 (fun z => density γ c₀ (metricGradSq n φ z) * partial2 φ z / n (z 0)) x := by
  have hnE := contDiffAt_of_comp_fst hn
  have hρ := ((contDiffAt_density hγ hmax).of_le (by norm_num)).comp x
    (contDiffAt_metricGradSq hφ hn hn_pos.ne')
  exact ⟨(hnE.mul hρ).mul (contDiffAt_partial1 hφ),
    (hρ.mul (contDiffAt_partial2 hφ)).div hnE hn_pos.ne'⟩

private lemma periodic2_massFlux {γ c₀ : ℝ} {n : ℝ → ℝ} {φ : E2 → ℝ} (hper : Periodic2 φ) :
    Periodic2 (fun z => n (z 0) * density γ c₀ (metricGradSq n φ z) * partial1 φ z) ∧
    Periodic2 (fun z => density γ c₀ (metricGradSq n φ z) * partial2 φ z / n (z 0)) := by
  refine ⟨?_, ?_⟩ <;> rw [periodic2_def] <;> intro x <;>
    simp only [shift2_zero, (periodic2_def _).mp (periodic2_metricGradSq hper) x,
      (periodic2_def _).mp (periodic2_partial1_global hper) x,
      (periodic2_def _).mp (periodic2_partial2_global hper) x]

/-- Global upstream mass flux conservation across the shock curve `S`:
the integrated mass flux through `S` equals the entry mass flux `2π F(u₀) n(a)`. -/
theorem upstream_mass_flux_integral {γ c₀ a b u₀ : ℝ} {n x_s : ℝ → ℝ} {φm : E2 → ℝ}
    (hγ : 1 < γ) (hn : IsValidNozzleMetric a b n)
    (hxs_per : Function.Periodic x_s (2 * Real.pi))
    (hxs_cd : ContDiff ℝ 1 x_s)
    (hxs_mem : ∀ y : ℝ, a < x_s y ∧ x_s y < b)
    (hφm_per : Periodic2 φm)
    (hφm_cd : ∀ x ∈ closedUpstream a x_s, ContDiffAt ℝ 2 φm x)
    (hφm_max : ∀ x ∈ closedUpstream a x_s, metricGradSq n φm x < maxSpeed γ c₀ ^ 2)
    (hφm_pde : ∀ x ∈ upstreamRegion a x_s, potentialFlowOp γ c₀ n φm x = 0)
    (hφm_in : ∀ y : ℝ, partial1 φm (mkE2 a y) = u₀ ∧ partial2 φm (mkE2 a y) = 0) :
    ∫ y in (0 : ℝ)..(2 * Real.pi),
      n (x_s y) * density γ c₀ (metricGradSq n φm (mkE2 (x_s y) y)) *
        shockNormalDeriv n x_s φm y
    = 2 * Real.pi * massFlux γ c₀ u₀ * n a := by
  obtain ⟨_, hn_cd, hn_pos⟩ := (isValidNozzleMetric_iff a b n).mp hn
  let P : E2 → ℝ := fun z => n (z 0) * density γ c₀ (metricGradSq n φm z) * partial1 φm z
  let Q : E2 → ℝ := fun z => density γ c₀ (metricGradSq n φm z) * partial2 φm z / n (z 0)
  have hPQ_per := periodic2_massFlux (γ := γ) (c₀ := c₀) (n := n) hφm_per
  have hPQ_cd : ∀ x ∈ closedUpstream a x_s, ContDiffAt ℝ 1 P x ∧ ContDiffAt ℝ 1 Q x := by
    intro x hx
    have hx_ab : x 0 ∈ Set.Icc a b :=
      ⟨(mem_closedUpstream.mp hx).1, (mem_closedUpstream.mp hx).2.trans (hxs_mem (x 1)).2.le⟩
    exact contDiffAt_massFlux_components hγ (hφm_cd x hx)
      ((hn_cd (x 0) hx_ab).of_le (by norm_num)) (hn_pos (x 0) hx_ab) (hφm_max x hx)
  have hgreen := green_graph_upstream hxs_per hxs_cd (fun y => (hxs_mem y).1)
    hPQ_per.1 hPQ_per.2 hPQ_cd
  have hdiv_zero : ∀ y : ℝ,
      ∫ t in a..(x_s y), (partial1 P (mkE2 t y) + partial2 Q (mkE2 t y)) = 0 := by
    intro y
    have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc a (x_s y) →
        partial1 P (mkE2 t y) + partial2 Q (mkE2 t y) = 0 := by
      have hne : ∀ᵐ t ∂volume, t ≠ x_s y := by rw [ae_iff]; simp
      filter_upwards [hne] with t ht_ne ht_mem
      rw [Set.uIoc_of_le (hxs_mem y).1.le] at ht_mem
      have ht_oo : a < t ∧ t < x_s y := ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 ht_ne⟩
      have hx_cl : mkE2 t y ∈ closedUpstream a x_s := by
        simpa [mem_closedUpstream] using ⟨ht_oo.1.le, ht_oo.2.le⟩
      have ht_ab : t ∈ Set.Icc a b := ⟨ht_oo.1.le, ht_oo.2.le.trans (hxs_mem y).2.le⟩
      rw [div_massFlux_eq_potentialFlowOp hγ (hφm_cd _ hx_cl)
        (by simpa [mkE2_zero] using (hn_cd t ht_ab).of_le (by norm_num))
        (by simpa [mkE2_zero] using hn_pos t ht_ab) (hφm_max _ hx_cl),
        hφm_pde _ (by simpa [mem_upstreamRegion] using ht_oo), mul_zero]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  have hzero_rhs : ∫ y in (0 : ℝ)..(2 * Real.pi),
      (P (mkE2 (x_s y) y) - deriv x_s y * Q (mkE2 (x_s y) y) - P (mkE2 a y)) = 0 := by
    rw [← hgreen]
    simpa using intervalIntegral.integral_congr (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := fun y => ∫ t in a..(x_s y), (partial1 P (mkE2 t y) + partial2 Q (mkE2 t y)))
      (g := fun _ => (0 : ℝ)) (fun y _ => hdiv_zero y)
  have hPa : ∀ y : ℝ, P (mkE2 a y) = massFlux γ c₀ u₀ * n a := fun y => by
    have hq_a : metricGradSq n φm (mkE2 a y) = u₀ ^ 2 := by
      rw [metricGradSq_def, (hφm_in y).1, (hφm_in y).2]; simp
    simp only [P, mkE2_zero, hq_a, (hφm_in y).1, massFlux_def]; ring
  have hS_eq : ∀ y : ℝ, P (mkE2 (x_s y) y) - deriv x_s y * Q (mkE2 (x_s y) y) =
      n (x_s y) * density γ c₀ (metricGradSq n φm (mkE2 (x_s y) y)) *
        shockNormalDeriv n x_s φm y := fun y => by
    have hn_ne : n (x_s y) ≠ 0 := (hn_pos (x_s y) ⟨(hxs_mem y).1.le, (hxs_mem y).2.le⟩).ne'
    simp only [P, Q, mkE2_zero, shockNormalDeriv_def]; field_simp
  have hcont_flux : Continuous (fun y =>
      n (x_s y) * density γ c₀ (metricGradSq n φm (mkE2 (x_s y) y)) *
        shockNormalDeriv n x_s φm y) := by
    rw [show (fun y => n (x_s y) * density γ c₀ (metricGradSq n φm (mkE2 (x_s y) y)) *
        shockNormalDeriv n x_s φm y) =
        fun y => P (mkE2 (x_s y) y) - deriv x_s y * Q (mkE2 (x_s y) y) from
      funext fun y => (hS_eq y).symm]
    have hmk := continuous_mkE2_graph hxs_cd.continuous
    have hP_on : ContinuousOn P (closedUpstream a x_s) :=
      fun x hx => (hPQ_cd x hx).1.continuousAt.continuousWithinAt
    have hQ_on : ContinuousOn Q (closedUpstream a x_s) :=
      fun x hx => (hPQ_cd x hx).2.continuousAt.continuousWithinAt
    exact (hP_on.comp_continuous hmk fun y => by simp [(hxs_mem y).1.le]).sub
      ((hxs_cd.continuous_deriv (by norm_num)).mul
        (hQ_on.comp_continuous hmk fun y => by simp [(hxs_mem y).1.le]))
  have hsub : ∫ y in (0 : ℝ)..(2 * Real.pi),
      (n (x_s y) * density γ c₀ (metricGradSq n φm (mkE2 (x_s y) y)) *
        shockNormalDeriv n x_s φm y - massFlux γ c₀ u₀ * n a) = 0 :=
    (intervalIntegral.integral_congr fun y _ => by rw [hS_eq y, hPa y]).trans hzero_rhs
  rw [intervalIntegral.integral_sub (hcont_flux.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hsub
  linarith

/-- On the shock curve `S`, the upstream shock normal derivative is everywhere strictly positive
and space-like (`c_m² (1 + (x_s')² / n²) < (shockNormalDeriv)^2`). -/
theorem shockNormalDeriv_supersonic_pos {γ c₀ a b u₀ : ℝ} {n x_s : ℝ → ℝ} {φm φp : E2 → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀) (hn : IsValidNozzleMetric a b n)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀))
    (hxs_per : Function.Periodic x_s (2 * Real.pi))
    (hxs_cd : ContDiff ℝ 1 x_s)
    (hxs_mem : ∀ y : ℝ, a < x_s y ∧ x_s y < b)
    (hφm_per : Periodic2 φm)
    (hφm_cd : ∀ x ∈ closedUpstream a x_s, ContDiffAt ℝ 2 φm x)
    (hφp_cd : ∀ x ∈ closedDownstream b x_s, ContDiffAt ℝ 2 φp x)
    (hmatch : ∀ y : ℝ, φm (mkE2 (x_s y) y) = φp (mkE2 (x_s y) y))
    (hφm_sup : ∀ x ∈ closedUpstream a x_s,
      critSonicSpeed γ c₀ ^ 2 < metricGradSq n φm x ∧
      metricGradSq n φm x < maxSpeed γ c₀ ^ 2)
    (hφp_sub : ∀ x ∈ closedDownstream b x_s,
      metricGradSq n φp x < critSonicSpeed γ c₀ ^ 2)
    (hφm_pde : ∀ x ∈ upstreamRegion a x_s, potentialFlowOp γ c₀ n φm x = 0)
    (hφm_in : ∀ y : ℝ, partial1 φm (mkE2 a y) = u₀ ∧ partial2 φm (mkE2 a y) = 0)
    (hrh : ∀ y : ℝ,
      density γ c₀ (metricGradSq n φm (mkE2 (x_s y) y)) * shockNormalDeriv n x_s φm y =
      density γ c₀ (metricGradSq n φp (mkE2 (x_s y) y)) * shockNormalDeriv n x_s φp y) :
    ∀ y : ℝ,
      0 < shockNormalDeriv n x_s φm y ∧
      sonicSpeedSq γ c₀ (metricGradSq n φm (mkE2 (x_s y) y)) *
        (1 + (deriv x_s y) ^ 2 / (n (x_s y)) ^ 2) < (shockNormalDeriv n x_s φm y) ^ 2 := by
  obtain ⟨hab, hn_cd, hn_pos⟩ := (isValidNozzleMetric_iff a b n).mp hn
  have hspace : ∀ y : ℝ,
      sonicSpeedSq γ c₀ (metricGradSq n φm (mkE2 (x_s y) y)) *
        (1 + (deriv x_s y) ^ 2 / (n (x_s y)) ^ 2) < (shockNormalDeriv n x_s φm y) ^ 2 := by
    intro y
    set p := mkE2 (x_s y) y
    have hp_up : p ∈ closedUpstream a x_s := by simp [p, (hxs_mem y).1.le]
    have hp_dn : p ∈ closedDownstream b x_s := by simp [p, (hxs_mem y).2.le]
    have hn_ne : n (x_s y) ≠ 0 := (hn_pos (x_s y) ⟨(hxs_mem y).1.le, (hxs_mem y).2.le⟩).ne'
    have hcurve_d : HasDerivAt (fun s => mkE2 (x_s s) s) (deriv x_s y • e1 + (1 : ℝ) • e2) y := by
      rw [show (fun s => mkE2 (x_s s) s) = fun s => x_s s • e1 + s • e2 from
        funext fun _ => mkE2_eq_add _ _]
      exact ((hxs_cd.differentiable (by norm_num) y).hasDerivAt.smul_const e1).add
        ((hasDerivAt_id y).smul_const e2)
    have htan_d : ∀ {φ : E2 → ℝ}, DifferentiableAt ℝ φ p →
        HasDerivAt (fun s => φ (mkE2 (x_s s) s)) (deriv x_s y * partial1 φ p + partial2 φ p) y :=
      fun hd => by
        have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq y hcurve_d rfl
        rw [fderiv_apply_eq hd] at h; simpa [Function.comp_def, mul_comm] using h
    have hdm := htan_d ((hφm_cd p hp_up).differentiableAt (by norm_num))
    have hdp := htan_d ((hφp_cd p hp_dn).differentiableAt (by norm_num))
    have htan : deriv x_s y * partial1 φm p + partial2 φm p =
        deriv x_s y * partial1 φp p + partial2 φp p := by
      rw [show (fun s => φm (mkE2 (x_s s) s)) = fun s => φp (mkE2 (x_s s) s) from funext hmatch]
        at hdm
      exact hdm.unique hdp
    set N := Real.sqrt (1 + (deriv x_s y) ^ 2 / (n (x_s y)) ^ 2)
    have hN_sq_pos : 0 < 1 + (deriv x_s y) ^ 2 / (n (x_s y)) ^ 2 := by positivity
    have hN_pos : 0 < N := Real.sqrt_pos.mpr hN_sq_pos
    have hN_ne : N ≠ 0 := hN_pos.ne'
    have hN_sq : N ^ 2 = 1 + (deriv x_s y) ^ 2 / (n (x_s y)) ^ 2 := Real.sq_sqrt hN_sq_pos.le
    set v_t := (deriv x_s y * partial1 φm p + partial2 φm p) / (n (x_s y) * N)
    set v_nm := shockNormalDeriv n x_s φm y / N
    set v_np := shockNormalDeriv n x_s φp y / N
    have hqm : metricGradSq n φm p = v_t ^ 2 + v_nm ^ 2 := by
      simp only [metricGradSq_def, v_t, v_nm, shockNormalDeriv_def, p, mkE2_zero]
      field_simp; rw [hN_sq]; field_simp; ring
    have hqp : metricGradSq n φp p = v_t ^ 2 + v_np ^ 2 := by
      simp only [metricGradSq_def, v_t, v_np, shockNormalDeriv_def, p, mkE2_zero]
      rw [htan]; field_simp; rw [hN_sq]; field_simp; ring
    have hrh_v : density γ c₀ (v_t ^ 2 + v_nm ^ 2) * v_nm =
        density γ c₀ (v_t ^ 2 + v_np ^ 2) * v_np := by
      rw [← hqm, ← hqp]; simp only [v_nm, v_np]; have h := hrh y; field_simp; linarith
    have hob := oblique_shock_normal_supersonic hγ
      (hqm ▸ (hφm_sup p hp_up).1) (hqm ▸ (hφm_sup p hp_up).2) (hqp ▸ hφp_sub p hp_dn) hrh_v
    rw [← hqm] at hob
    have hmul := mul_lt_mul_of_pos_right hob (sq_pos_of_pos hN_pos)
    rwa [show v_nm ^ 2 * N ^ 2 = (shockNormalDeriv n x_s φm y) ^ 2 by simp only [v_nm]; field_simp,
      hN_sq] at hmul
  have hne_zero : ∀ y : ℝ, shockNormalDeriv n x_s φm y ≠ 0 := by
    intro y hy
    have hs := hspace y
    rw [hy, zero_pow (by norm_num : 2 ≠ 0)] at hs
    have hc2 := sonicSpeedSq_pos_of_lt_maxSpeed hγ
      (hφm_sup (mkE2 (x_s y) y) (by simp [(hxs_mem y).1.le])).2
    have hfac : 0 < 1 + (deriv x_s y) ^ 2 / (n (x_s y)) ^ 2 := by positivity
    nlinarith [mul_pos hc2 hfac]
  have hmk_s := continuous_mkE2_graph hxs_cd.continuous
  have hn_on : ContinuousOn n (Set.Icc a b) :=
    fun t ht => (hn_cd t ht).continuousAt.continuousWithinAt
  have hn_xs : Continuous (fun y => n (x_s y)) :=
    hn_on.comp_continuous hxs_cd.continuous fun y => ⟨(hxs_mem y).1.le, (hxs_mem y).2.le⟩
  have hcont_snd : Continuous (shockNormalDeriv n x_s φm) := by
    rw [show shockNormalDeriv n x_s φm = fun y => partial1 φm (mkE2 (x_s y) y) -
        deriv x_s y / (n (x_s y)) ^ 2 * partial2 φm (mkE2 (x_s y) y) from
      funext (shockNormalDeriv_def n x_s φm)]
    refine (ContinuousOn.comp_continuous
        (fun x hx => (contDiffAt_partial1 (hφm_cd x hx)).continuousAt.continuousWithinAt)
        hmk_s fun y => by simp [(hxs_mem y).1.le]).sub
      (((hxs_cd.continuous_deriv (by norm_num)).div (hn_xs.pow 2)
        fun y => pow_ne_zero 2 (hn_pos (x_s y) ⟨(hxs_mem y).1.le, (hxs_mem y).2.le⟩).ne').mul
        (ContinuousOn.comp_continuous
          (fun x hx => (contDiffAt_partial2 (hφm_cd x hx)).continuousAt.continuousWithinAt)
          hmk_s fun y => by simp [(hxs_mem y).1.le]))
  have hpos_all : ∀ y : ℝ, 0 < shockNormalDeriv n x_s φm y := by
    by_contra hnot; push Not at hnot; obtain ⟨y₀, hy₀_le⟩ := hnot
    have hy₀_neg : shockNormalDeriv n x_s φm y₀ < 0 := lt_of_le_of_ne hy₀_le (hne_zero y₀)
    have hall_neg : ∀ y : ℝ, shockNormalDeriv n x_s φm y < 0 := by
      intro y; by_contra hge; push Not at hge
      have hy_pos : 0 < shockNormalDeriv n x_s φm y := lt_of_le_of_ne hge (hne_zero y).symm
      have h0 : (0 : ℝ) ∈ Set.Icc (shockNormalDeriv n x_s φm y₀) (shockNormalDeriv n x_s φm y) :=
        ⟨hy₀_neg.le, hy_pos.le⟩
      rcases le_total y₀ y with hle | hle
      · obtain ⟨z, _, hz⟩ := intermediate_value_Icc hle hcont_snd.continuousOn h0
        exact hne_zero z hz
      · obtain ⟨z, _, hz⟩ := intermediate_value_Icc' hle hcont_snd.continuousOn h0
        exact hne_zero z hz
    have hint := upstream_mass_flux_integral hγ hn hxs_per hxs_cd hxs_mem hφm_per hφm_cd
      (fun x hx => (hφm_sup x hx).2) hφm_pde hφm_in
    have hcont_integrand : Continuous (fun y =>
        n (x_s y) * density γ c₀ (metricGradSq n φm (mkE2 (x_s y) y)) *
          shockNormalDeriv n x_s φm y) := by
      have hn_s := hn_on.comp_continuous hxs_cd.continuous
        fun y => ⟨(hxs_mem y).1.le, (hxs_mem y).2.le⟩
      have hq_on : ContinuousOn (metricGradSq n φm) (closedUpstream a x_s) := fun x hx => by
        have hx_ab : x 0 ∈ Set.Icc a b :=
          ⟨(mem_closedUpstream.mp hx).1, (mem_closedUpstream.mp hx).2.trans (hxs_mem (x 1)).2.le⟩
        exact (contDiffAt_metricGradSq (hφm_cd x hx) ((hn_cd (x 0) hx_ab).of_le (by norm_num))
          (hn_pos (x 0) hx_ab).ne').continuousAt.continuousWithinAt
      exact (hn_s.mul ((continuous_density hγ).comp
        (hq_on.comp_continuous hmk_s fun y => by simp [(hxs_mem y).1.le]))).mul hcont_snd
    have hint_le : ∫ y in (0 : ℝ)..(2 * Real.pi),
        n (x_s y) * density γ c₀ (metricGradSq n φm (mkE2 (x_s y) y)) *
          shockNormalDeriv n x_s φm y ≤ 0 := by
      have hmono := intervalIntegral.integral_mono_on (μ := volume)
        (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
        (hcont_integrand.intervalIntegrable _ _) intervalIntegrable_const fun y _ =>
        mul_nonpos_of_nonneg_of_nonpos
          (mul_pos (hn_pos (x_s y) ⟨(hxs_mem y).1.le, (hxs_mem y).2.le⟩)
            (density_pos hγ (hφm_sup (mkE2 (x_s y) y) (by simp [(hxs_mem y).1.le])).2)).le
          (hall_neg y).le
      simpa using hmono
    have hF_pos := massFlux_pos hγ ((critSonicSpeed_pos hγ hc₀).trans hu₀.1) hu₀.2
    have hna_pos := hn_pos a ⟨le_rfl, hab.le⟩
    have hpos_rhs : 0 < 2 * Real.pi * massFlux γ c₀ u₀ * n a := by positivity
    linarith
  exact fun y => ⟨hpos_all y, hspace y⟩

/-- Global mass conservation inequality (necessary non-choking condition at the exit):
any transonic shock solution must satisfy `F(u₀) n(a) ≤ F(c_*) n(b)`. -/
theorem global_mass_conservation_ineq {γ c₀ a b u₀ c₁ : ℝ} {n x_s : ℝ → ℝ} {φ : E2 → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀) (hn : IsValidNozzleMetric a b n)
    (hc₁ : c₁ ∈ Set.Ioo 0 (critSonicSpeed γ c₀))
    (hsol : IsTransonicShockSolution γ c₀ a b n u₀ c₁ x_s φ) :
    massFlux γ c₀ u₀ * n a ≤ massFlux γ c₀ (critSonicSpeed γ c₀) * n b := by
  obtain ⟨hab, hn_cd, hn_pos⟩ := (isValidNozzleMetric_iff a b n).mp hn
  obtain ⟨hxs_per, hxs_cd, hxs_mem, _, _, φm, φp, hφm_per, hφp_per, hφm_cd, hφp_cd,
    _, _, hφm_sup, hφp_sub, hφm_pde, hφp_pde, hφm_in, hφp_out, _, _, hrh⟩ :=
    (isTransonicShockSolution_iff γ c₀ a b n u₀ c₁ x_s φ).mp hsol
  have hup := upstream_mass_flux_integral hγ hn hxs_per hxs_cd hxs_mem hφm_per hφm_cd
    (fun x hx => (hφm_sup x hx).2) hφm_pde hφm_in
  let Pp : E2 → ℝ := fun z => n (z 0) * density γ c₀ (metricGradSq n φp z) * partial1 φp z
  let Qp : E2 → ℝ := fun z => density γ c₀ (metricGradSq n φp z) * partial2 φp z / n (z 0)
  have hPQp_per := periodic2_massFlux (γ := γ) (c₀ := c₀) (n := n) hφp_per
  have hcrit_lt_max_sq : critSonicSpeed γ c₀ ^ 2 < maxSpeed γ c₀ ^ 2 := by
    nlinarith [critSonicSpeed_pos hγ hc₀, critSonicSpeed_lt_maxSpeed hγ hc₀]
  have hPQp_cd : ∀ x ∈ closedDownstream b x_s, ContDiffAt ℝ 1 Pp x ∧ ContDiffAt ℝ 1 Qp x := by
    intro x hx
    have hx_ab : x 0 ∈ Set.Icc a b :=
      ⟨(hxs_mem (x 1)).1.le.trans (mem_closedDownstream.mp hx).1, (mem_closedDownstream.mp hx).2⟩
    exact contDiffAt_massFlux_components hγ (hφp_cd x hx)
      ((hn_cd (x 0) hx_ab).of_le (by norm_num)) (hn_pos (x 0) hx_ab)
      ((hφp_sub x hx).trans hcrit_lt_max_sq)
  have hgreen_dn := green_graph_downstream hxs_per hxs_cd (fun y => (hxs_mem y).2)
    hPQp_per.1 hPQp_per.2 hPQp_cd
  have hdiv_dn_zero : ∀ y : ℝ,
      ∫ t in (x_s y)..b, (partial1 Pp (mkE2 t y) + partial2 Qp (mkE2 t y)) = 0 := by
    intro y
    have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (x_s y) b →
        partial1 Pp (mkE2 t y) + partial2 Qp (mkE2 t y) = 0 := by
      have hne : ∀ᵐ t ∂volume, t ≠ b := by rw [ae_iff]; simp
      filter_upwards [hne] with t ht_ne ht_mem
      rw [Set.uIoc_of_le (hxs_mem y).2.le] at ht_mem
      have ht_oo : x_s y < t ∧ t < b := ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 ht_ne⟩
      have hx_cl : mkE2 t y ∈ closedDownstream b x_s := by
        simpa [mem_closedDownstream] using ⟨ht_oo.1.le, ht_oo.2.le⟩
      have ht_ab : t ∈ Set.Icc a b := ⟨(hxs_mem y).1.le.trans ht_oo.1.le, ht_oo.2.le⟩
      rw [div_massFlux_eq_potentialFlowOp hγ (hφp_cd _ hx_cl)
        (by simpa [mkE2_zero] using (hn_cd t ht_ab).of_le (by norm_num))
        (by simpa [mkE2_zero] using hn_pos t ht_ab)
        ((hφp_sub _ hx_cl).trans hcrit_lt_max_sq),
        hφp_pde _ (by simpa [mem_downstreamRegion] using ht_oo), mul_zero]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  have hdn_rhs_zero : ∫ y in (0 : ℝ)..(2 * Real.pi),
      (Pp (mkE2 b y) - (Pp (mkE2 (x_s y) y) - deriv x_s y * Qp (mkE2 (x_s y) y))) = 0 := by
    rw [← hgreen_dn]
    simpa using intervalIntegral.integral_congr (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := fun y => ∫ t in (x_s y)..b, (partial1 Pp (mkE2 t y) + partial2 Qp (mkE2 t y)))
      (g := fun _ => (0 : ℝ)) (fun y _ => hdiv_dn_zero y)
  have hPp_on : ContinuousOn Pp (closedDownstream b x_s) :=
    fun x hx => (hPQp_cd x hx).1.continuousAt.continuousWithinAt
  have hQp_on : ContinuousOn Qp (closedDownstream b x_s) :=
    fun x hx => (hPQp_cd x hx).2.continuousAt.continuousWithinAt
  have hPpb_cont : Continuous (fun y => Pp (mkE2 b y)) :=
    hPp_on.comp_continuous (continuous_mkE2_const b) fun y => by simp [(hxs_mem y).2.le]
  have hS_cont : Continuous (fun y => Pp (mkE2 (x_s y) y) - deriv x_s y * Qp (mkE2 (x_s y) y)) :=
    (hPp_on.comp_continuous (continuous_mkE2_graph hxs_cd.continuous)
      fun y => by simp [(hxs_mem y).2.le]).sub
      ((hxs_cd.continuous_deriv (by norm_num)).mul
        (hQp_on.comp_continuous (continuous_mkE2_graph hxs_cd.continuous)
          fun y => by simp [(hxs_mem y).2.le]))
  rw [intervalIntegral.integral_sub (hPpb_cont.intervalIntegrable _ _)
      (hS_cont.intervalIntegrable _ _)] at hdn_rhs_zero
  have hS_eq : ∀ y : ℝ, Pp (mkE2 (x_s y) y) - deriv x_s y * Qp (mkE2 (x_s y) y) =
      n (x_s y) * density γ c₀ (metricGradSq n φm (mkE2 (x_s y) y)) *
        shockNormalDeriv n x_s φm y := fun y => by
    have hn_ne : n (x_s y) ≠ 0 := (hn_pos (x_s y) ⟨(hxs_mem y).1.le, (hxs_mem y).2.le⟩).ne'
    have h1 : Pp (mkE2 (x_s y) y) - deriv x_s y * Qp (mkE2 (x_s y) y) =
        n (x_s y) * (density γ c₀ (metricGradSq n φp (mkE2 (x_s y) y)) *
          shockNormalDeriv n x_s φp y) := by
      simp only [Pp, Qp, mkE2_zero, shockNormalDeriv_def]; field_simp
    rw [h1, ← hrh y]; ring
  have hout_eq : ∫ y in (0 : ℝ)..(2 * Real.pi), Pp (mkE2 b y) =
      2 * Real.pi * massFlux γ c₀ u₀ * n a := by
    have h2 : ∫ y in (0 : ℝ)..(2 * Real.pi),
        (Pp (mkE2 (x_s y) y) - deriv x_s y * Qp (mkE2 (x_s y) y)) =
        2 * Real.pi * massFlux γ c₀ u₀ * n a := by
      rw [← hup]; exact intervalIntegral.integral_congr fun y _ => hS_eq y
    linarith
  have hnb_pos : 0 < n b := hn_pos b ⟨hab.le, le_rfl⟩
  have hρc1_pos : 0 < density γ c₀ (c₁ ^ 2) :=
    density_pos hγ (lt_trans (by nlinarith [hc₁.1, hc₁.2]) hcrit_lt_max_sq)
  have hPpb_le : ∀ y ∈ Set.Icc (0 : ℝ) (2 * Real.pi), Pp (mkE2 b y) ≤ massFlux γ c₀ c₁ * n b := by
    intro y _
    have hq_b := hφp_out y
    have hp1_le : partial1 φp (mkE2 b y) ≤ c₁ := by
      have hsq : (partial1 φp (mkE2 b y)) ^ 2 ≤ c₁ ^ 2 := by
        rw [← hq_b, metricGradSq_def]
        linarith [div_nonneg (sq_nonneg (partial2 φp (mkE2 b y))) (sq_nonneg (n (mkE2 b y 0)))]
      nlinarith [hc₁.1]
    simp only [Pp, mkE2_zero, hq_b, massFlux_def]
    linarith [mul_le_mul_of_nonneg_left hp1_le (mul_pos hnb_pos hρc1_pos).le]
  have hint_le := intervalIntegral.integral_mono_on (μ := volume) (by positivity)
    (hPpb_cont.intervalIntegrable _ _) intervalIntegrable_const hPpb_le
  rw [hout_eq, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
  have hF_le := massFlux_le_crit hγ hc₀ hc₁.1.le
    (hc₁.2.le.trans (critSonicSpeed_lt_maxSpeed hγ hc₀).le)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  exact (show massFlux γ c₀ u₀ * n a ≤ massFlux γ c₀ c₁ * n b by nlinarith).trans
    (mul_le_mul_of_nonneg_right hF_le hnb_pos.le)

private lemma counterexample_params_eval :
    let γ : ℝ := 2; let c₀ : ℝ := Real.sqrt (3 / 2); let u₀ : ℝ := 6 / 5
    1 < γ ∧ 0 < c₀ ∧ critSonicSpeed γ c₀ = 1 ∧ maxSpeed γ c₀ = Real.sqrt 3 ∧
    critSonicSpeed γ c₀ < u₀ ∧ u₀ < maxSpeed γ c₀ ∧
    massFlux γ c₀ (critSonicSpeed γ c₀) = 1 / 2 ∧ massFlux γ c₀ u₀ = 117 / 250 := by
  dsimp only
  have hc0_pos : 0 < Real.sqrt (3 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have hc0_sq : (Real.sqrt (3 / 2)) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have hcrit : critSonicSpeed 2 (Real.sqrt (3 / 2)) = 1 := by
    rw [critSonicSpeed_def, hc0_sq]; norm_num
  have hmax : maxSpeed 2 (Real.sqrt (3 / 2)) = Real.sqrt 3 := by
    rw [maxSpeed_def, hc0_sq]; norm_num
  have hu_lt : (6 / 5 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hFc : massFlux 2 (Real.sqrt (3 / 2)) (critSonicSpeed 2 (Real.sqrt (3 / 2))) = 1 / 2 := by
    rw [hcrit, massFlux_def, density_def, sonicSpeedSq_def, hc0_sq]; norm_num
  have hFu : massFlux 2 (Real.sqrt (3 / 2)) (6 / 5) = 117 / 250 := by
    rw [massFlux_def, density_def, sonicSpeedSq_def, hc0_sq]; norm_num
  exact ⟨by norm_num, hc0_pos, hcrit, hmax, by rw [hcrit]; norm_num, by rw [hmax]; exact hu_lt,
    hFc, hFu⟩

/-- Case-1 choking counterexample on the unit 2-sphere `S²`: without the non-choking condition
`F(u₀) sin θ₀ < F(c_*) sin θ₁`, no transonic shock solution exists for `θ₀ = π/3`, `θ₁ = 5π/6`,
`γ = 2`, `c₀ = √(3/2)`, `u₀ = 6/5`. -/
theorem counterexample_sphere_choking :
    let γ : ℝ := 2
    let c₀ : ℝ := Real.sqrt (3 / 2)
    let θ₀ : ℝ := Real.pi / 3
    let θ₁ : ℝ := 5 * Real.pi / 6
    let u₀ : ℝ := 6 / 5
    1 < γ ∧ 0 < c₀ ∧ 0 < θ₀ ∧ θ₀ < Real.pi / 2 ∧ Real.pi / 2 < θ₁ ∧ θ₁ < Real.pi ∧
    critSonicSpeed γ c₀ < u₀ ∧ u₀ < maxSpeed γ c₀ ∧
    ∀ cθ₁ ∈ Set.Ioo 0 (critSonicSpeed γ c₀), ∀ θ_s φ,
      ¬ IsSphereTransonicShockSolution γ c₀ θ₀ θ₁ u₀ cθ₁ θ_s φ := by
  dsimp only
  obtain ⟨hγ, hc₀, _, _, hcu, hum, hFc, hFu⟩ := counterexample_params_eval
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨hγ, hc₀, by linarith, by linarith, by linarith, by linarith, hcu, hum, ?_⟩
  intro cθ₁ hcθ₁ θ_s φ hsol
  have hn : IsValidNozzleMetric (Real.pi / 3) (5 * Real.pi / 6) Real.sin :=
    (isValidNozzleMetric_iff ..).mpr ⟨by linarith, fun _ _ => Real.contDiff_sin.contDiffAt,
      fun _ ht => Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])⟩
  have hineq := global_mass_conservation_ineq hγ hc₀ hn hcθ₁
    ((isSphereTransonicShockSolution_iff ..).mp hsol)
  have hsin1 : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
    rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub, Real.sin_pi_div_six]
  rw [hFu, hFc, Real.sin_pi_div_three, hsin1] at hineq
  have hsqrt3 : (125 / 117 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- Case-1 choking counterexample on a general axisymmetric nozzle `M = [0, 1] × S¹` with
`n(t) = 2 - t`: without the non-choking condition `F(u₀) n(a) < F(c_*) n(b)`, no transonic shock
solution exists for `γ = 2`, `c₀ = √(3/2)`, `u₀ = 6/5`. -/
theorem counterexample_manifold_choking :
    let γ : ℝ := 2
    let c₀ : ℝ := Real.sqrt (3 / 2)
    let u₀ : ℝ := 6 / 5
    1 < γ ∧ 0 < c₀ ∧
    IsValidNozzleMetric 0 1 (fun t => 2 - t) ∧
    critSonicSpeed γ c₀ < u₀ ∧ u₀ < maxSpeed γ c₀ ∧
    ∀ c₁ ∈ Set.Ioo 0 (critSonicSpeed γ c₀), ∀ x_s φ,
      ¬ IsTransonicShockSolution γ c₀ 0 1 (fun t => 2 - t) u₀ c₁ x_s φ := by
  dsimp only
  obtain ⟨hγ, hc₀, _, _, hcu, hum, hFc, hFu⟩ := counterexample_params_eval
  have hn : IsValidNozzleMetric 0 1 (fun t => 2 - t) := (isValidNozzleMetric_iff ..).mpr
    ⟨by norm_num, fun _ _ => (contDiff_const.sub contDiff_id).contDiffAt,
      fun _ ht => by linarith [ht.2]⟩
  refine ⟨hγ, hc₀, hn, hcu, hum, fun c₁ hc₁ x_s φ hsol => ?_⟩
  have hineq := global_mass_conservation_ineq hγ hc₀ hn hc₁ hsol
  rw [hFu, hFc] at hineq; norm_num at hineq

/-! ### Part 3: Hyperbolic uniqueness in the upstream supersonic region `Ω⁻` -/

private lemma periodic2_shift_int {f : E2 → ℝ} (hper : Periodic2 f) (k : ℤ) (x : E2) :
    f (shift2 x ((k : ℝ) * (2 * Real.pi))) = f x := by
  have hstep := (periodic2_def f).mp hper
  have hadd : ∀ z : E2, ∀ s t : ℝ, shift2 (shift2 z s) t = shift2 z (s + t) := fun z s t => by
    ext i; fin_cases i <;> simp [shift2_def, add_assoc]
  induction k using Int.induction_on generalizing x with
  | zero =>
    rw [show shift2 x ((0 : ℤ) * (2 * Real.pi)) = x by ext i; fin_cases i <;> simp [shift2_def]]
  | succ n ih =>
    rw [show (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
        ((n : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi by push_cast; ring, ← hadd, hstep, ih]
  | pred n ih =>
    have h2 := hstep (shift2 x (((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)))
    rw [hadd, show ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
        ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, ih] at h2
    exact h2.symm

private lemma shift2_into_strip {x_s : ℝ → ℝ} (hxs_per : Function.Periodic x_s (2 * Real.pi))
    (x : E2) :
    ∃ k : ℤ, ∃ y' ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      x_s y' = x_s (x 1) ∧ mkE2 (x 0) y' = shift2 x (((-k : ℤ) : ℝ) * (2 * Real.pi)) := by
  have hT : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊x 1 / (2 * Real.pi)⌋
  let y' : ℝ := x 1 - (k : ℝ) * (2 * Real.pi)
  refine ⟨k, y', ⟨by linarith [(le_div_iff₀ hT).mp (Int.floor_le (x 1 / (2 * Real.pi)))],
      by linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one (x 1 / (2 * Real.pi)))]⟩,
    by simpa [y', sub_add_cancel] using (hxs_per.int_mul k y').symm, ?_⟩
  ext i; fin_cases i
  · simp [shift2_zero]
  · simp only [Fin.mk_one, mkE2_one, shift2_one, y', Int.cast_neg]; ring

private lemma exists_periodic_bounds_closedUpstream {a : ℝ} {x_s : ℝ → ℝ} {f : E2 → ℝ}
    (hxs_per : Function.Periodic x_s (2 * Real.pi))
    (hxs_cont : Continuous x_s) (hxs_gt : ∀ y : ℝ, a < x_s y)
    (hf_per : Periodic2 f) (hf_cont : ContinuousOn f (closedUpstream a x_s)) :
    ∃ m M : ℝ, (∃ x ∈ closedUpstream a x_s, f x = m) ∧
      ∀ x ∈ closedUpstream a x_s, m ≤ f x ∧ f x ≤ M := by
  let Φ : ℝ × ℝ → E2 := fun p => mkE2 (a + p.2 * (x_s p.1 - a)) p.1
  let B0 : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) 1
  have hΦ_cont : Continuous Φ := by
    rw [show Φ = fun p => (a + p.2 * (x_s p.1 - a)) • e1 + p.1 • e2 from
      funext fun _ => mkE2_eq_add _ _]
    exact ((continuous_const.add (continuous_snd.mul ((hxs_cont.comp continuous_fst).sub
      continuous_const))).smul continuous_const).add (continuous_fst.smul continuous_const)
  have hΦ_sub : Φ '' B0 ⊆ closedUpstream a x_s := by
    rintro _ ⟨p, hp, rfl⟩
    rw [mem_closedUpstream]; simp only [Φ, mkE2_zero, mkE2_one]
    constructor <;> nlinarith [hxs_gt p.1, hp.2.1, hp.2.2]
  have hK_comp : IsCompact (Φ '' B0) := (isCompact_Icc.prod isCompact_Icc).image hΦ_cont
  have hK_ne : (Φ '' B0).Nonempty :=
    ⟨Φ (0, 0), (0, 0), ⟨⟨le_rfl, by positivity⟩, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩
  obtain ⟨x_min, hx_min_K, hmin⟩ := hK_comp.exists_isMinOn hK_ne (hf_cont.mono hΦ_sub)
  obtain ⟨x_max, _, hmax⟩ := hK_comp.exists_isMaxOn hK_ne (hf_cont.mono hΦ_sub)
  refine ⟨f x_min, f x_max, ⟨x_min, hΦ_sub hx_min_K, rfl⟩, fun x hx => ?_⟩
  obtain ⟨k, y', hy'_mem, hxs_eq, hsh⟩ := shift2_into_strip hxs_per x
  have hx' := mem_closedUpstream.mp hx
  have hden : 0 < x_s y' - a := by linarith [hxs_gt y']
  let s : ℝ := (x 0 - a) / (x_s y' - a)
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hx'.1]) hden.le,
      (div_le_one hden).mpr (by rw [hxs_eq]; linarith [hx'.2])⟩
  have hΦ_eq : Φ (y', s) = shift2 x (((-k : ℤ) : ℝ) * (2 * Real.pi)) := by
    rw [← hsh]; simp only [Φ, s]; congr 1; field_simp [hden.ne']; ring
  have hmem_K : shift2 x (((-k : ℤ) : ℝ) * (2 * Real.pi)) ∈ Φ '' B0 :=
    ⟨(y', s), ⟨hy'_mem, hs_mem⟩, hΦ_eq⟩
  rw [← periodic2_shift_int hf_per (-k) x]
  exact ⟨hmin hmem_K, hmax hmem_K⟩

private lemma continuous_strip_integral {a : ℝ} {x_s : ℝ → ℝ} {f : E2 → ℝ}
    (hxs_cont : Continuous x_s) (hxs_gt : ∀ y : ℝ, a < x_s y)
    (hf_cont : ContinuousOn f (closedUpstream a x_s)) :
    Continuous (fun y => ∫ t in a..(x_s y), f (mkE2 t y)) := by
  have hcov : (fun y => ∫ t in a..(x_s y), f (mkE2 t y)) =
      fun y => (x_s y - a) * ∫ s in (0 : ℝ)..1, f (mkE2 ((x_s y - a) * s + a) y) :=
    funext fun y => by
      simpa using (intervalIntegral.mul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
        (c := x_s y - a) (d := a) (f := fun t => f (mkE2 t y))).symm
  rw [hcov]
  refine (hxs_cont.sub continuous_const).mul ?_
  let G : ℝ → ℝ → ℝ := fun y s => f (mkE2 ((x_s y - a) * s + a) y)
  have hΦ_cont : Continuous (fun p : ℝ × ℝ => mkE2 ((x_s p.1 - a) * p.2 + a) p.1) := by
    rw [show (fun p : ℝ × ℝ => mkE2 ((x_s p.1 - a) * p.2 + a) p.1) =
        fun p => ((x_s p.1 - a) * p.2 + a) • e1 + p.1 • e2 from funext fun _ => mkE2_eq_add _ _]
    exact ((((hxs_cont.comp continuous_fst).sub continuous_const).mul continuous_snd
      |>.add continuous_const).smul continuous_const).add (continuous_fst.smul continuous_const)
  have hG_cont : ContinuousOn G.uncurry ((univ : Set ℝ) ×ˢ Set.uIcc (0 : ℝ) 1) := by
    refine hf_cont.comp hΦ_cont.continuousOn fun p hp => ?_
    have hs : p.2 ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le (zero_le_one' ℝ)] using hp.2
    rw [mem_closedUpstream]; simp only [mkE2_zero, mkE2_one]
    constructor <;> nlinarith [hxs_gt p.1, hs.1, hs.2]
  exact continuousOn_univ.mp (contDiffOn_zero.mp
    (((contDiffOn_zero (𝕜 := ℝ)).mpr hG_cont).parametric_intervalIntegral isOpen_univ))

/-- First component of the hyperbolic energy-momentum current associated with multiplier `(X1, X2)`
and wave metric `(g11, g12, g22)`. -/
private noncomputable def emFlux1 (X1 X2 g11 g12 g22 ψ : E2 → ℝ) (x : E2) : ℝ :=
  let ξ1 := partial1 ψ x; let ξ2 := partial2 ψ x
  (X1 x * ξ1 + X2 x * ξ2) * (g11 x * ξ1 + g12 x * ξ2) -
    (1 / 2) * X1 x * (g11 x * ξ1 ^ 2 + 2 * g12 x * ξ1 * ξ2 + g22 x * ξ2 ^ 2)

/-- Second component of the hyperbolic energy-momentum current. -/
private noncomputable def emFlux2 (X1 X2 g11 g12 g22 ψ : E2 → ℝ) (x : E2) : ℝ :=
  let ξ1 := partial1 ψ x; let ξ2 := partial2 ψ x
  (X1 x * ξ1 + X2 x * ξ2) * (g12 x * ξ1 + g22 x * ξ2) -
    (1 / 2) * X2 x * (g11 x * ξ1 ^ 2 + 2 * g12 x * ξ1 * ξ2 + g22 x * ξ2 ^ 2)

private lemma contDiffAt_emFlux {X1 X2 g11 g12 g22 ψ : E2 → ℝ} {x : E2}
    (hX1 : ContDiffAt ℝ 1 X1 x) (hX2 : ContDiffAt ℝ 1 X2 x)
    (hg11 : ContDiffAt ℝ 1 g11 x) (hg12 : ContDiffAt ℝ 1 g12 x)
    (hg22 : ContDiffAt ℝ 1 g22 x) (hψ : ContDiffAt ℝ 2 ψ x) :
    ContDiffAt ℝ 1 (emFlux1 X1 X2 g11 g12 g22 ψ) x ∧
    ContDiffAt ℝ 1 (emFlux2 X1 X2 g11 g12 g22 ψ) x := by
  have hξ1 := contDiffAt_partial1 hψ; have hξ2 := contDiffAt_partial2 hψ
  have hXξ := (hX1.mul hξ1).add (hX2.mul hξ2)
  have hqf := ((hg11.mul (hξ1.pow 2)).add
    (((contDiffAt_const (c := (2 : ℝ))).mul hg12).mul hξ1 |>.mul hξ2)).add (hg22.mul (hξ2.pow 2))
  exact ⟨(hXξ.mul ((hg11.mul hξ1).add (hg12.mul hξ2))).sub
      (((contDiffAt_const (c := (1 / 2 : ℝ))).mul hX1).mul hqf),
    (hXξ.mul ((hg12.mul hξ1).add (hg22.mul hξ2))).sub
      (((contDiffAt_const (c := (1 / 2 : ℝ))).mul hX2).mul hqf)⟩

private lemma emFlux_div {X1 X2 g11 g12 g22 ψ : E2 → ℝ} {x : E2}
    (hX1 : ContDiffAt ℝ 1 X1 x) (hX2 : ContDiffAt ℝ 1 X2 x)
    (hg11 : ContDiffAt ℝ 1 g11 x) (hg12 : ContDiffAt ℝ 1 g12 x)
    (hg22 : ContDiffAt ℝ 1 g22 x) (hψ : ContDiffAt ℝ 2 ψ x) :
    partial1 (emFlux1 X1 X2 g11 g12 g22 ψ) x + partial2 (emFlux2 X1 X2 g11 g12 g22 ψ) x =
      (X1 x * partial1 ψ x + X2 x * partial2 ψ x) *
        (g11 x * partial11 ψ x + 2 * g12 x * partial12 ψ x + g22 x * partial22 ψ x)
      + ((partial1 X1 x * partial1 ψ x + partial1 X2 x * partial2 ψ x) *
          (g11 x * partial1 ψ x + g12 x * partial2 ψ x)
        + (X1 x * partial1 ψ x + X2 x * partial2 ψ x) *
          (partial1 g11 x * partial1 ψ x + partial1 g12 x * partial2 ψ x)
        + (partial2 X1 x * partial1 ψ x + partial2 X2 x * partial2 ψ x) *
          (g12 x * partial1 ψ x + g22 x * partial2 ψ x)
        + (X1 x * partial1 ψ x + X2 x * partial2 ψ x) *
          (partial2 g12 x * partial1 ψ x + partial2 g22 x * partial2 ψ x)
        - (1 / 2) * (partial1 X1 x + partial2 X2 x) *
          (g11 x * (partial1 ψ x) ^ 2 + 2 * g12 x * partial1 ψ x * partial2 ψ x +
            g22 x * (partial2 ψ x) ^ 2)
        - (1 / 2) * X1 x *
          (partial1 g11 x * (partial1 ψ x) ^ 2 + 2 * partial1 g12 x * partial1 ψ x * partial2 ψ x +
            partial1 g22 x * (partial2 ψ x) ^ 2)
        - (1 / 2) * X2 x *
          (partial2 g11 x * (partial1 ψ x) ^ 2 + 2 * partial2 g12 x * partial1 ψ x * partial2 ψ x +
            partial2 g22 x * (partial2 ψ x) ^ 2)) := by
  have hcd := contDiffAt_emFlux hX1 hX2 hg11 hg12 hg22 hψ
  have hd1 : ∀ {f : E2 → ℝ}, ContDiffAt ℝ 1 f x →
      HasDerivAt (fun t => f (mkE2 t (x 1))) (partial1 f x) (x 0) := fun hf => by
    simpa [mkE2_eta] using hasDerivAt_comp_fst (t := x 0) (y := x 1)
      (by rw [mkE2_eta]; exact hf.differentiableAt (by norm_num))
  have hd2 : ∀ {f : E2 → ℝ}, ContDiffAt ℝ 1 f x →
      HasDerivAt (fun y => f (mkE2 (x 0) y)) (partial2 f x) (x 1) := fun hf => by
    simpa [mkE2_eta] using hasDerivAt_comp_snd (t := x 0) (y := x 1)
      (by rw [mkE2_eta]; exact hf.differentiableAt (by norm_num))
  have hX1_1 := hd1 hX1; have hX2_1 := hd1 hX2
  have hg11_1 := hd1 hg11; have hg12_1 := hd1 hg12; have hg22_1 := hd1 hg22
  have hξ1_1 := hasDerivAt_partial1_fst hψ; have hξ2_1 := hasDerivAt_partial2_fst hψ
  have hp1_eq := partial1_eq_of_hasDerivAt (hcd.1.differentiableAt (by norm_num))
    ((((hX1_1.fun_mul hξ1_1).fun_add (hX2_1.fun_mul hξ2_1)).fun_mul
        ((hg11_1.fun_mul hξ1_1).fun_add (hg12_1.fun_mul hξ2_1))).fun_sub
      ((hX1_1.const_mul (1 / 2)).fun_mul
        (((hg11_1.fun_mul (hξ1_1.fun_pow 2)).fun_add
          (((hg12_1.const_mul 2).fun_mul hξ1_1).fun_mul hξ2_1)).fun_add
          (hg22_1.fun_mul (hξ2_1.fun_pow 2)))))
  have hX1_2 := hd2 hX1; have hX2_2 := hd2 hX2
  have hg11_2 := hd2 hg11; have hg12_2 := hd2 hg12; have hg22_2 := hd2 hg22
  have hξ1_2 := hasDerivAt_partial1_snd hψ; have hξ2_2 := hasDerivAt_partial2_snd hψ
  have hp2_eq := partial2_eq_of_hasDerivAt (hcd.2.differentiableAt (by norm_num))
    ((((hX1_2.fun_mul hξ1_2).fun_add (hX2_2.fun_mul hξ2_2)).fun_mul
        ((hg12_2.fun_mul hξ1_2).fun_add (hg22_2.fun_mul hξ2_2))).fun_sub
      ((hX2_2.const_mul (1 / 2)).fun_mul
        (((hg11_2.fun_mul (hξ1_2.fun_pow 2)).fun_add
          (((hg12_2.const_mul 2).fun_mul hξ1_2).fun_mul hξ2_2)).fun_add
          (hg22_2.fun_mul (hξ2_2.fun_pow 2)))))
  rw [hp1_eq, hp2_eq]; simp only [mkE2_eta]; ring

private lemma emFlux_rem_le {B X1 X2 g11 g12 g22 d1X1 d2X1 d1X2 d2X2
    d1g11 d2g11 d1g12 d2g12 d1g22 d2g22 b1 b2 ξ1 ξ2 : ℝ}
    (hB : 0 ≤ B)
    (hX1 : |X1| ≤ B) (hX2 : |X2| ≤ B)
    (hg11 : |g11| ≤ B) (hg12 : |g12| ≤ B) (hg22 : |g22| ≤ B)
    (hd1X1 : |d1X1| ≤ B) (hd2X1 : |d2X1| ≤ B) (hd1X2 : |d1X2| ≤ B) (hd2X2 : |d2X2| ≤ B)
    (hd1g11 : |d1g11| ≤ B) (hd2g11 : |d2g11| ≤ B) (hd1g12 : |d1g12| ≤ B)
    (hd2g12 : |d2g12| ≤ B) (hd1g22 : |d1g22| ≤ B) (hd2g22 : |d2g22| ≤ B)
    (hb1 : |b1| ≤ B) (hb2 : |b2| ≤ B) :
    -(X1 * ξ1 + X2 * ξ2) * (b1 * ξ1 + b2 * ξ2)
      + ((d1X1 * ξ1 + d1X2 * ξ2) * (g11 * ξ1 + g12 * ξ2)
        + (X1 * ξ1 + X2 * ξ2) * (d1g11 * ξ1 + d1g12 * ξ2)
        + (d2X1 * ξ1 + d2X2 * ξ2) * (g12 * ξ1 + g22 * ξ2)
        + (X1 * ξ1 + X2 * ξ2) * (d2g12 * ξ1 + d2g22 * ξ2)
        - (1 / 2) * (d1X1 + d2X2) * (g11 * ξ1 ^ 2 + 2 * g12 * ξ1 * ξ2 + g22 * ξ2 ^ 2)
        - (1 / 2) * X1 * (d1g11 * ξ1 ^ 2 + 2 * d1g12 * ξ1 * ξ2 + d1g22 * ξ2 ^ 2)
        - (1 / 2) * X2 * (d2g11 * ξ1 ^ 2 + 2 * d2g12 * ξ1 * ξ2 + d2g22 * ξ2 ^ 2))
    ≤ 14 * B ^ 2 * (ξ1 ^ 2 + ξ2 ^ 2) := by
  have hlin : ∀ a b : ℝ, |a| ≤ B → |b| ≤ B → |a * ξ1 + b * ξ2| ≤ B * (|ξ1| + |ξ2|) :=
    fun a b ha hb => by
      calc |a * ξ1 + b * ξ2| ≤ |a| * |ξ1| + |b| * |ξ2| := by
            simpa [abs_mul] using abs_add_le (a * ξ1) (b * ξ2)
        _ ≤ B * |ξ1| + B * |ξ2| :=
            add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
        _ = B * (|ξ1| + |ξ2|) := by ring
  have hprod : ∀ a b c d : ℝ, |a| ≤ B → |b| ≤ B → |c| ≤ B → |d| ≤ B →
      |(a * ξ1 + b * ξ2) * (c * ξ1 + d * ξ2)| ≤ 2 * B ^ 2 * (ξ1 ^ 2 + ξ2 ^ 2) :=
    fun a b c d ha hb hc hd => by
      have hsum : (|ξ1| + |ξ2|) ^ 2 ≤ 2 * (ξ1 ^ 2 + ξ2 ^ 2) := by
        nlinarith [sq_nonneg (|ξ1| - |ξ2|), sq_abs ξ1, sq_abs ξ2]
      calc |(a * ξ1 + b * ξ2) * (c * ξ1 + d * ξ2)|
            = |a * ξ1 + b * ξ2| * |c * ξ1 + d * ξ2| := abs_mul _ _
        _ ≤ (B * (|ξ1| + |ξ2|)) * (B * (|ξ1| + |ξ2|)) :=
            mul_le_mul (hlin a b ha hb) (hlin c d hc hd) (abs_nonneg _)
              (mul_nonneg hB (add_nonneg (abs_nonneg _) (abs_nonneg _)))
        _ = B ^ 2 * (|ξ1| + |ξ2|) ^ 2 := by ring
        _ ≤ B ^ 2 * (2 * (ξ1 ^ 2 + ξ2 ^ 2)) := mul_le_mul_of_nonneg_left hsum (sq_nonneg B)
        _ = 2 * B ^ 2 * (ξ1 ^ 2 + ξ2 ^ 2) := by ring
  have hqmul : ∀ s a b c k : ℝ, 0 ≤ k → |s| ≤ k * B → |a| ≤ B → |b| ≤ B → |c| ≤ B →
      |s * (a * ξ1 ^ 2 + 2 * b * ξ1 * ξ2 + c * ξ2 ^ 2)| ≤ 2 * k * B ^ 2 * (ξ1 ^ 2 + ξ2 ^ 2) :=
    fun s a b c k hk hs ha hb hc => by
      have h2xy : 2 * |ξ1| * |ξ2| ≤ ξ1 ^ 2 + ξ2 ^ 2 := by
        nlinarith [sq_nonneg (|ξ1| - |ξ2|), sq_abs ξ1, sq_abs ξ2]
      have hq : |a * ξ1 ^ 2 + 2 * b * ξ1 * ξ2 + c * ξ2 ^ 2| ≤ 2 * B * (ξ1 ^ 2 + ξ2 ^ 2) := by
        calc |a * ξ1 ^ 2 + 2 * b * ξ1 * ξ2 + c * ξ2 ^ 2|
              ≤ |a| * ξ1 ^ 2 + |b| * (2 * |ξ1| * |ξ2|) + |c| * ξ2 ^ 2 := by
                have h1 := abs_add_le (a * ξ1 ^ 2 + 2 * b * ξ1 * ξ2) (c * ξ2 ^ 2)
                have h2 := abs_add_le (a * ξ1 ^ 2) (2 * b * ξ1 * ξ2)
                have h3 : |a * ξ1 ^ 2| + |2 * b * ξ1 * ξ2| + |c * ξ2 ^ 2| =
                    |a| * ξ1 ^ 2 + |b| * (2 * |ξ1| * |ξ2|) + |c| * ξ2 ^ 2 := by
                  simp [abs_mul, abs_of_nonneg (sq_nonneg ξ1), abs_of_nonneg (sq_nonneg ξ2)]; ring
                linarith
          _ ≤ B * ξ1 ^ 2 + B * (ξ1 ^ 2 + ξ2 ^ 2) + B * ξ2 ^ 2 := by
                linarith [mul_le_mul_of_nonneg_right ha (sq_nonneg ξ1),
                  mul_le_mul hb h2xy (by positivity) hB,
                  mul_le_mul_of_nonneg_right hc (sq_nonneg ξ2)]
          _ = 2 * B * (ξ1 ^ 2 + ξ2 ^ 2) := by ring
      calc |s * (a * ξ1 ^ 2 + 2 * b * ξ1 * ξ2 + c * ξ2 ^ 2)|
            = |s| * |a * ξ1 ^ 2 + 2 * b * ξ1 * ξ2 + c * ξ2 ^ 2| := abs_mul _ _
        _ ≤ (k * B) * (2 * B * (ξ1 ^ 2 + ξ2 ^ 2)) :=
            mul_le_mul hs hq (abs_nonneg _) (mul_nonneg hk hB)
        _ = 2 * k * B ^ 2 * (ξ1 ^ 2 + ξ2 ^ 2) := by ring
  have hq0 := (abs_le.mp (hqmul (-(1 / 2) * (d1X1 + d2X2)) g11 g12 g22 1 zero_le_one
    (by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [abs_add_le d1X1 d2X2])
    hg11 hg12 hg22)).2
  have hq1 := (abs_le.mp (hqmul (-(1 / 2) * X1) d1g11 d1g12 d1g22 (1 / 2) (by norm_num)
    (by rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith)
    hd1g11 hd1g12 hd1g22)).2
  have hq2 := (abs_le.mp (hqmul (-(1 / 2) * X2) d2g11 d2g12 d2g22 (1 / 2) (by norm_num)
    (by rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith)
    hd2g11 hd2g12 hd2g22)).2
  linarith [(abs_le.mp (hprod X1 X2 b1 b2 hX1 hX2 hb1 hb2)).1,
    (abs_le.mp (hprod d1X1 d1X2 g11 g12 hd1X1 hd1X2 hg11 hg12)).2,
    (abs_le.mp (hprod X1 X2 d1g11 d1g12 hX1 hX2 hd1g11 hd1g12)).2,
    (abs_le.mp (hprod d2X1 d2X2 g12 g22 hd2X1 hd2X2 hg12 hg22)).2,
    (abs_le.mp (hprod X1 X2 d2g12 d2g22 hX1 hX2 hd2g12 hd2g22)).2, hq0, hq1, hq2]

private lemma emFlux_bulk_ge {u v nv c2 ξ1 ξ2 : ℝ}
    (hnv : nv ≠ 0) (hc2 : 0 < c2) (hsup : c2 < u ^ 2 + v ^ 2 / nv ^ 2) :
    let q2 := u ^ 2 + v ^ 2 / nv ^ 2
    let X1 := u; let X2 := v / nv ^ 2
    let g11 := u ^ 2 - c2; let g12 := u * v / nv ^ 2; let g22 := (v ^ 2 / nv ^ 2 - c2) / nv ^ 2
    let Xξ := X1 * ξ1 + X2 * ξ2
    let qf := g11 * ξ1 ^ 2 + 2 * g12 * ξ1 * ξ2 + g22 * ξ2 ^ 2
    (1 / 2) * min (q2 - c2) c2 * q2 * min 1 (1 / nv ^ 2) * (ξ1 ^ 2 + ξ2 ^ 2) ≤
      u * (Xξ * (g11 * ξ1 + g12 * ξ2) - (1 / 2) * X1 * qf) +
      v * (Xξ * (g12 * ξ1 + g22 * ξ2) - (1 / 2) * X2 * qf) := by
  dsimp only
  set q2 := u ^ 2 + v ^ 2 / nv ^ 2
  set Xξ := u * ξ1 + v / nv ^ 2 * ξ2
  set ξp := u * (ξ2 / nv) - (v / nv) * ξ1
  have hid : u * (Xξ * ((u ^ 2 - c2) * ξ1 + u * v / nv ^ 2 * ξ2) -
        (1 / 2) * u * ((u ^ 2 - c2) * ξ1 ^ 2 + 2 * (u * v / nv ^ 2) * ξ1 * ξ2 +
          (v ^ 2 / nv ^ 2 - c2) / nv ^ 2 * ξ2 ^ 2)) +
      v * (Xξ * (u * v / nv ^ 2 * ξ1 + (v ^ 2 / nv ^ 2 - c2) / nv ^ 2 * ξ2) -
        (1 / 2) * (v / nv ^ 2) * ((u ^ 2 - c2) * ξ1 ^ 2 + 2 * (u * v / nv ^ 2) * ξ1 * ξ2 +
          (v ^ 2 / nv ^ 2 - c2) / nv ^ 2 * ξ2 ^ 2)) =
      (1 / 2) * (q2 - c2) * Xξ ^ 2 + (1 / 2) * c2 * ξp ^ 2 := by
    simp only [q2, Xξ, ξp]; field_simp; ring
  have hlag : Xξ ^ 2 + ξp ^ 2 = q2 * (ξ1 ^ 2 + ξ2 ^ 2 / nv ^ 2) := by
    simp only [q2, Xξ, ξp]; field_simp; ring
  have hm0 : 0 < min (q2 - c2) c2 := lt_min (by linarith) hc2
  have hstep1 : min (q2 - c2) c2 * (Xξ ^ 2 + ξp ^ 2) ≤ (q2 - c2) * Xξ ^ 2 + c2 * ξp ^ 2 := by
    nlinarith [min_le_left (q2 - c2) c2, min_le_right (q2 - c2) c2, sq_nonneg Xξ, sq_nonneg ξp]
  have hstep2 : min 1 (1 / nv ^ 2) * (ξ1 ^ 2 + ξ2 ^ 2) ≤ ξ1 ^ 2 + ξ2 ^ 2 / nv ^ 2 := by
    have hmul := add_le_add
      (mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) (1 / nv ^ 2)) (sq_nonneg ξ1))
      (mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) (1 / nv ^ 2)) (sq_nonneg ξ2))
    linarith [show (1 / nv ^ 2) * ξ2 ^ 2 = ξ2 ^ 2 / nv ^ 2 by ring]
  rw [hid]
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep2 (hc2.trans hsup).le)
    (show 0 ≤ (1 / 2) * min (q2 - c2) c2 by linarith)
  rw [← hlag] at h3; linarith

private lemma emFlux_bdry_nonneg {u v nv c2 s ξ1 ξ2 : ℝ}
    (hnv : nv ≠ 0) (hc2 : 0 < c2)
    (hvn_pos : 0 < u - s / nv ^ 2 * v)
    (hspace : c2 * (1 + s ^ 2 / nv ^ 2) < (u - s / nv ^ 2 * v) ^ 2) :
    let X1 := u; let X2 := v / nv ^ 2
    let g11 := u ^ 2 - c2; let g12 := u * v / nv ^ 2; let g22 := (v ^ 2 / nv ^ 2 - c2) / nv ^ 2
    let Xξ := X1 * ξ1 + X2 * ξ2
    let qf := g11 * ξ1 ^ 2 + 2 * g12 * ξ1 * ξ2 + g22 * ξ2 ^ 2
    0 ≤ (Xξ * (g11 * ξ1 + g12 * ξ2) - (1 / 2) * X1 * qf) -
      s * (Xξ * (g12 * ξ1 + g22 * ξ2) - (1 / 2) * X2 * qf) := by
  dsimp only
  set vn := u - s / nv ^ 2 * v
  set Xξ := u * ξ1 + v / nv ^ 2 * ξ2
  have hid : 2 * vn *
      ((Xξ * ((u ^ 2 - c2) * ξ1 + u * v / nv ^ 2 * ξ2) -
        (1 / 2) * u * ((u ^ 2 - c2) * ξ1 ^ 2 + 2 * (u * v / nv ^ 2) * ξ1 * ξ2 +
          (v ^ 2 / nv ^ 2 - c2) / nv ^ 2 * ξ2 ^ 2)) -
      s * (Xξ * (u * v / nv ^ 2 * ξ1 + (v ^ 2 / nv ^ 2 - c2) / nv ^ 2 * ξ2) -
        (1 / 2) * (v / nv ^ 2) * ((u ^ 2 - c2) * ξ1 ^ 2 + 2 * (u * v / nv ^ 2) * ξ1 * ξ2 +
          (v ^ 2 / nv ^ 2 - c2) / nv ^ 2 * ξ2 ^ 2))) =
      (vn ^ 2 - c2 * (1 + s ^ 2 / nv ^ 2)) * Xξ ^ 2 +
        c2 * (u ^ 2 + v ^ 2 / nv ^ 2) * ((s * ξ1 + ξ2) / nv) ^ 2 := by
    simp only [vn, Xξ]; field_simp; ring
  have h1 : 0 ≤ (vn ^ 2 - c2 * (1 + s ^ 2 / nv ^ 2)) * Xξ ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : 0 ≤ c2 * (u ^ 2 + v ^ 2 / nv ^ 2) * ((s * ξ1 + ξ2) / nv) ^ 2 := by positivity
  nlinarith

private lemma contDiffAt_deriv_of_two {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) :
    ContDiffAt ℝ 1 (deriv f) t :=
  (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp t
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))

private lemma continuousAt_deriv_deriv_of_two {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) :
    ContinuousAt (fun s => deriv (deriv f) s) t :=
  (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt.comp
    ((contDiffAt_deriv_of_two hf).continuousAt_fderiv (by norm_num))

private lemma continuousOn_partial1_of_cd1 {S : Set E2} {f : E2 → ℝ}
    (hf : ∀ x ∈ S, ContDiffAt ℝ 1 f x) : ContinuousOn (partial1 f) S := fun x hx => by
  rw [show partial1 f = fun z => ContinuousLinearMap.apply ℝ ℝ e1 (fderiv ℝ f z) from
    funext (partial1_def f)]
  exact ((ContinuousLinearMap.apply ℝ ℝ e1).continuous.continuousAt.comp
    ((hf x hx).continuousAt_fderiv (by norm_num))).continuousWithinAt

private lemma continuousOn_partial2_of_cd1 {S : Set E2} {f : E2 → ℝ}
    (hf : ∀ x ∈ S, ContDiffAt ℝ 1 f x) : ContinuousOn (partial2 f) S := fun x hx => by
  rw [show partial2 f = fun z => ContinuousLinearMap.apply ℝ ℝ e2 (fderiv ℝ f z) from
    funext (partial2_def f)]
  exact ((ContinuousLinearMap.apply ℝ ℝ e2).continuous.continuousAt.comp
    ((hf x hx).continuousAt_fderiv (by norm_num))).continuousWithinAt

private lemma diff_partials_of_sub {φ_sup : ℝ → ℝ} {φm : E2 → ℝ} {c : ℝ} {x : E2}
    (hs : ContDiffAt ℝ 2 φ_sup (x 0)) (hm : ContDiffAt ℝ 2 φm x) :
    partial1 (fun z => φ_sup (z 0) + c - φm z) x = deriv φ_sup (x 0) - partial1 φm x ∧
    partial2 (fun z => φ_sup (z 0) + c - φm z) x = -partial2 φm x ∧
    partial11 (fun z => φ_sup (z 0) + c - φm z) x = deriv (deriv φ_sup) (x 0) - partial11 φm x ∧
    partial12 (fun z => φ_sup (z 0) + c - φm z) x = -partial12 φm x ∧
    partial22 (fun z => φ_sup (z 0) + c - φm z) x = -partial22 φm x := by
  set ψ : E2 → ℝ := fun z => φ_sup (z 0) + c - φm z
  have hp1_at : ∀ z, ContDiffAt ℝ 1 φ_sup (z 0) → ContDiffAt ℝ 1 φm z →
      partial1 ψ z = deriv φ_sup (z 0) - partial1 φm z := fun z hsz hmz => by
    have hd1 :=
      ((contDiffAt_of_comp_fst hsz).add (contDiffAt_const (c := c))).differentiableAt (by norm_num)
    rw [partial1_def, show ψ = (fun w => (φ_sup (w 0) + c) - φm w) from rfl,
      fderiv_fun_sub hd1 (hmz.differentiableAt (by norm_num)), sub_apply, fderiv_add_const,
      ← partial1_def, ← partial1_def, partial1_of_comp_fst hsz]
  have hp2_at : ∀ z, ContDiffAt ℝ 1 φ_sup (z 0) → ContDiffAt ℝ 1 φm z →
      partial2 ψ z = -partial2 φm z := fun z hsz hmz => by
    have hd1 :=
      ((contDiffAt_of_comp_fst hsz).add (contDiffAt_const (c := c))).differentiableAt (by norm_num)
    rw [partial2_def, show ψ = (fun w => (φ_sup (w 0) + c) - φm w) from rfl,
      fderiv_fun_sub hd1 (hmz.differentiableAt (by norm_num)), sub_apply, fderiv_add_const,
      ← partial2_def, ← partial2_def, partial2_of_comp_fst hsz, zero_sub]
  have hev_s : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 1 φ_sup (z 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt.eventually
      (hs.eventually (by norm_num))).mono fun z hz => hz.of_le (by norm_num)
  have hev_m : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 1 φm z :=
    (hm.eventually (by norm_num)).mono fun z hz => hz.of_le (by norm_num)
  have hev_p1 : partial1 ψ =ᶠ[𝓝 x] fun z => deriv φ_sup (z 0) - partial1 φm z :=
    (hev_s.and hev_m).mono fun z ⟨hsz, hmz⟩ => hp1_at z hsz hmz
  have hev_p2 : partial2 ψ =ᶠ[𝓝 x] fun z => -partial2 φm z :=
    (hev_s.and hev_m).mono fun z ⟨hsz, hmz⟩ => hp2_at z hsz hmz
  have hd_ds := (contDiffAt_of_comp_fst (contDiffAt_deriv_of_two hs)).differentiableAt (by norm_num)
  have hd_p1m := (contDiffAt_partial1 hm).differentiableAt (by norm_num)
  exact ⟨hp1_at x (hs.of_le (by norm_num)) (hm.of_le (by norm_num)),
    hp2_at x (hs.of_le (by norm_num)) (hm.of_le (by norm_num)),
    by rw [partial11_def, hev_p1.fderiv_eq, fderiv_fun_sub hd_ds hd_p1m, sub_apply,
      ← partial1_def, ← partial11_def, partial1_of_comp_fst (contDiffAt_deriv_of_two hs)],
    by rw [partial12_def, hev_p1.fderiv_eq, fderiv_fun_sub hd_ds hd_p1m, sub_apply,
      ← partial2_def, ← partial12_def, partial2_of_comp_fst (contDiffAt_deriv_of_two hs), zero_sub],
    by rw [partial22_def, hev_p2.fderiv_eq, fderiv_fun_neg, neg_apply, ← partial22_def]⟩

private lemma diff_wave_eq {γ c₀ c : ℝ} {n φ_sup : ℝ → ℝ} {φm : E2 → ℝ} {x : E2}
    (hφs : ContDiffAt ℝ 2 φ_sup (x 0)) (hφm : ContDiffAt ℝ 2 φm x) (hn_ne : n (x 0) ≠ 0)
    (hm0 : potentialFlowOp γ c₀ n φm x = 0)
    (hs0 : potentialFlowOp γ c₀ n (fun z => φ_sup (z 0)) x = 0) :
    let ψ : E2 → ℝ := fun z => φ_sup (z 0) + c - φm z
    let g11 := (partial1 φm x) ^ 2 - sonicSpeedSq γ c₀ (metricGradSq n φm x)
    let g12 := partial1 φm x * partial2 φm x / (n (x 0)) ^ 2
    let g22 := ((partial2 φm x) ^ 2 / (n (x 0)) ^ 2 -
      sonicSpeedSq γ c₀ (metricGradSq n φm x)) / (n (x 0)) ^ 2
    let b1 := ((γ + 1) / 2) * (deriv φ_sup (x 0) + partial1 φm x) * deriv (deriv φ_sup) (x 0)
      - (deriv n (x 0) / n (x 0)) * (sonicSpeedSq γ c₀ ((deriv φ_sup (x 0)) ^ 2) -
          ((γ - 1) / 2) * (deriv φ_sup (x 0) + partial1 φm x) * partial1 φm x)
    let b2 := ((γ - 1) / 2) * (partial2 φm x / (n (x 0)) ^ 2) * deriv (deriv φ_sup) (x 0)
      - (deriv n (x 0) / n (x 0)) * (1 - (γ - 1) / 2) *
          (partial2 φm x / (n (x 0)) ^ 2) * partial1 φm x
    g11 * partial11 ψ x + 2 * g12 * partial12 ψ x + g22 * partial22 ψ x =
      -(b1 * partial1 ψ x + b2 * partial2 ψ x) := by
  dsimp only
  have hdp := diff_partials_of_sub (c := c) hφs hφm
  rw [potentialFlowOp_def] at hm0 hs0
  rw [partial1_of_comp_fst (hφs.of_le (by norm_num)),
    partial2_of_comp_fst (hφs.of_le (by norm_num)),
    partial11_of_comp_fst hφs, partial12_of_comp_fst hφs, partial22_of_comp_fst hφs] at hs0
  rw [show metricGradSq n (fun z => φ_sup (z 0)) x = (deriv φ_sup (x 0)) ^ 2 by
    rw [metricGradSq_def, partial1_of_comp_fst (hφs.of_le (by norm_num)),
      partial2_of_comp_fst (hφs.of_le (by norm_num))]; simp] at hs0
  rw [hdp.1, hdp.2.1, hdp.2.2.1, hdp.2.2.2.1, hdp.2.2.2.2]
  simp only [sonicSpeedSq_def, metricGradSq_def] at hm0 hs0 ⊢
  rw [eq_neg_iff_add_eq_zero]
  have hsub : ∀ {a b r : ℝ}, a = 0 → b = 0 → r = a - b → r = 0 := fun ha hb hr => by linarith
  exact hsub hm0 hs0 (by field_simp [hn_ne]; ring)

private lemma emFlux_exp_div_eq {lam : ℝ} {φm P Q : E2 → ℝ} {x : E2}
    (hφm : DifferentiableAt ℝ φm x) (hP : DifferentiableAt ℝ P x) (hQ : DifferentiableAt ℝ Q x) :
    partial1 (fun z => Real.exp (-lam * φm z) * P z) x +
      partial2 (fun z => Real.exp (-lam * φm z) * Q z) x =
      Real.exp (-lam * φm x) * ((partial1 P x + partial2 Q x) -
        lam * (partial1 φm x * P x + partial2 φm x * Q x)) := by
  have hexp : DifferentiableAt ℝ (fun z => Real.exp (-lam * φm z)) x :=
    (hφm.const_mul (-lam)).exp
  have hd_exp1 : HasDerivAt (fun t => Real.exp (-lam * φm (mkE2 t (x 1))))
      (-lam * partial1 φm x * Real.exp (-lam * φm x)) (x 0) := by
    simpa [mkE2_eta, mul_comm, mul_assoc, mul_left_comm] using
      ((hasDerivAt_comp_fst (t := x 0) (y := x 1) (by rwa [mkE2_eta])).const_mul (-lam)).exp
  have hd_exp2 : HasDerivAt (fun y => Real.exp (-lam * φm (mkE2 (x 0) y)))
      (-lam * partial2 φm x * Real.exp (-lam * φm x)) (x 1) := by
    simpa [mkE2_eta, mul_comm, mul_assoc, mul_left_comm] using
      ((hasDerivAt_comp_snd (t := x 0) (y := x 1) (by rwa [mkE2_eta])).const_mul (-lam)).exp
  have hp1 := partial1_eq_of_hasDerivAt (hexp.fun_mul hP)
    (hd_exp1.fun_mul (by
      simpa [mkE2_eta] using hasDerivAt_comp_fst (t := x 0) (y := x 1) (by rwa [mkE2_eta])))
  have hp2 := partial2_eq_of_hasDerivAt (hexp.fun_mul hQ)
    (hd_exp2.fun_mul (by
      simpa [mkE2_eta] using hasDerivAt_comp_snd (t := x 0) (y := x 1) (by rwa [mkE2_eta])))
  rw [hp1, hp2]; simp only [mkE2_eta]; ring

private lemma eq_zero_of_green_nonpos {a δ : ℝ} {x_s : ℝ → ℝ} {P Q h_pos : E2 → ℝ}
    (hxs_cont : Continuous x_s) (hxs_gt : ∀ y : ℝ, a < x_s y) (hδ_pos : 0 < δ)
    (hgreen : ∫ y in (0 : ℝ)..(2 * Real.pi),
        ∫ t in a..(x_s y), (partial1 P (mkE2 t y) + partial2 Q (mkE2 t y)) =
      ∫ y in (0 : ℝ)..(2 * Real.pi),
        (P (mkE2 (x_s y) y) - deriv x_s y * Q (mkE2 (x_s y) y) - P (mkE2 a y)))
    (hrhs_nonneg : 0 ≤ ∫ y in (0 : ℝ)..(2 * Real.pi),
      (P (mkE2 (x_s y) y) - deriv x_s y * Q (mkE2 (x_s y) y) - P (mkE2 a y)))
    (hdiv_cont : ContinuousOn (fun z => partial1 P z + partial2 Q z) (closedUpstream a x_s))
    (hh_cont : ContinuousOn h_pos (closedUpstream a x_s))
    (hh_nonneg : ∀ z, 0 ≤ h_pos z)
    (hdiv_le : ∀ x ∈ upstreamRegion a x_s, partial1 P x + partial2 Q x ≤ -δ * h_pos x) :
    ∀ y ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ t ∈ Set.Icc a (x_s y), h_pos (mkE2 t y) = 0 := by
  have hmaps_y : ∀ y, Set.MapsTo (fun t => mkE2 t y) (Set.uIcc a (x_s y)) (closedUpstream a x_s) :=
    fun y t ht => by rw [Set.uIcc_of_le (hxs_gt y).le] at ht; simpa [mem_closedUpstream] using ht
  have houter_le : ∫ y in (0 : ℝ)..(2 * Real.pi),
        ∫ t in a..(x_s y), (partial1 P (mkE2 t y) + partial2 Q (mkE2 t y)) ≤
      ∫ y in (0 : ℝ)..(2 * Real.pi), ∫ t in a..(x_s y), (-δ * h_pos (mkE2 t y)) :=
    intervalIntegral.integral_mono_on (μ := volume) (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
      ((continuous_strip_integral hxs_cont hxs_gt hdiv_cont).intervalIntegrable _ _)
      ((continuous_strip_integral hxs_cont hxs_gt (hh_cont.const_mul (-δ))).intervalIntegrable _ _)
      fun y _ => by
        refine intervalIntegral.integral_mono_ae_restrict (hxs_gt y).le
          (hdiv_cont.comp (continuous_mkE2_fst y).continuousOn (hmaps_y y)).intervalIntegrable
          ((hh_cont.comp (continuous_mkE2_fst y).continuousOn (hmaps_y y)).const_mul
            (-δ)).intervalIntegrable ?_
        have hne_a : ∀ᵐ t ∂(volume.restrict (Set.Icc a (x_s y))), t ≠ a :=
          ae_restrict_of_ae (by rw [ae_iff]; simp)
        have hne_b : ∀ᵐ t ∂(volume.restrict (Set.Icc a (x_s y))), t ≠ x_s y :=
          ae_restrict_of_ae (by rw [ae_iff]; simp)
        filter_upwards [ae_restrict_mem measurableSet_Icc, hne_a, hne_b] with t ht_mem hta htb
        exact hdiv_le (mkE2 t y) (by
          simpa [mem_upstreamRegion] using
            ⟨lt_of_le_of_ne ht_mem.1 hta.symm, lt_of_le_of_ne ht_mem.2 htb⟩)
  have hI_cont := continuous_strip_integral hxs_cont hxs_gt hh_cont
  have hI_nonneg : ∀ y : ℝ, 0 ≤ ∫ t in a..(x_s y), h_pos (mkE2 t y) := fun y => by
    simpa using intervalIntegral.integral_mono_on (μ := volume) (hxs_gt y).le
      intervalIntegrable_const
      (hh_cont.comp (continuous_mkE2_fst y).continuousOn (hmaps_y y)).intervalIntegrable
      (fun t _ => hh_nonneg _)
  have htot_nonpos : ∫ y in (0 : ℝ)..(2 * Real.pi), ∫ t in a..(x_s y), h_pos (mkE2 t y) ≤ 0 := by
    have hpull : (∫ y in (0 : ℝ)..(2 * Real.pi), ∫ t in a..(x_s y), (-δ * h_pos (mkE2 t y))) =
        -δ * ∫ y in (0 : ℝ)..(2 * Real.pi), ∫ t in a..(x_s y), h_pos (mkE2 t y) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ => intervalIntegral.integral_const_mul _ _
    nlinarith [hgreen, hrhs_nonneg, houter_le, hpull]
  intro y hy t ht; by_contra hne
  have hIy_pos : 0 < ∫ s in a..(x_s y), h_pos (mkE2 s y) :=
    intervalIntegral.integral_pos (hxs_gt y)
      (hh_cont.comp (continuous_mkE2_fst y).continuousOn
        fun s hs => by simpa [mem_closedUpstream] using hs)
      (fun s _ => hh_nonneg _) ⟨t, ht, lt_of_le_of_ne (hh_nonneg _) (Ne.symm hne)⟩
  have htot_pos : 0 < ∫ z in (0 : ℝ)..(2 * Real.pi), ∫ s in a..(x_s z), h_pos (mkE2 s z) :=
    intervalIntegral.integral_pos (by positivity) hI_cont.continuousOn
      (fun z _ => hI_nonneg z) ⟨y, hy, hIy_pos⟩
  linarith

/-- Hyperbolic uniqueness in the closed upstream supersonic region `Ω⁻` for an upstream `C²`
extension `φm` satisfying the shock space-like inflow condition: `φm` coincides up to an additive
constant with any 1D `C²` potential flow solution `φ_sup` matching the entry velocity `u₀`. -/
theorem hyperbolic_uniqueness_upstream_of_extension {γ c₀ a b u₀ : ℝ} {n x_s φ_sup : ℝ → ℝ}
    {φm : E2 → ℝ} (hγ : 1 < γ) (hn : IsValidNozzleMetric a b n)
    (hxs_per : Function.Periodic x_s (2 * Real.pi))
    (hxs_cd : ContDiff ℝ 1 x_s)
    (hxs_mem : ∀ y : ℝ, a < x_s y ∧ x_s y < b)
    (hφm_per : Periodic2 φm)
    (hφm_cd : ∀ x ∈ closedUpstream a x_s, ContDiffAt ℝ 2 φm x)
    (hφm_sup : ∀ x ∈ closedUpstream a x_s,
      critSonicSpeed γ c₀ ^ 2 < metricGradSq n φm x ∧
      metricGradSq n φm x < maxSpeed γ c₀ ^ 2)
    (hφm_pde : ∀ x ∈ upstreamRegion a x_s, potentialFlowOp γ c₀ n φm x = 0)
    (hφm_in : ∀ y : ℝ, partial1 φm (mkE2 a y) = u₀ ∧ partial2 φm (mkE2 a y) = 0)
    (hsnd : ∀ y : ℝ,
      0 < shockNormalDeriv n x_s φm y ∧
      sonicSpeedSq γ c₀ (metricGradSq n φm (mkE2 (x_s y) y)) *
        (1 + (deriv x_s y) ^ 2 / (n (x_s y)) ^ 2) < (shockNormalDeriv n x_s φm y) ^ 2)
    (hφ_sup_cd : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 φ_sup t)
    (hφ_sup_in : deriv φ_sup a = u₀)
    (hφ_sup_pde : ∀ x ∈ nozzleStrip a b, potentialFlowOp γ c₀ n (fun z => φ_sup (z 0)) x = 0) :
    ∀ x ∈ closedUpstream a x_s, φm x - φ_sup (x 0) = φm (mkE2 a 0) - φ_sup a := by
  obtain ⟨hab, hn_cd, hn_pos⟩ := (isValidNozzleMetric_iff a b n).mp hn
  have hcl_ab : ∀ x ∈ closedUpstream a x_s, x 0 ∈ Set.Icc a b := fun x hx =>
    ⟨(mem_closedUpstream.mp hx).1, (mem_closedUpstream.mp hx).2.trans (hxs_mem (x 1)).2.le⟩
  let ψ : E2 → ℝ := fun z => φ_sup (z 0) + (φm (mkE2 a 0) - φ_sup a) - φm z
  have hψ_per : Periodic2 ψ := (periodic2_def ψ).mpr fun x => by
    simp only [ψ, shift2_zero, (periodic2_def φm).mp hφm_per x]
  have hψ_cd : ∀ x ∈ closedUpstream a x_s, ContDiffAt ℝ 2 ψ x := fun x hx =>
    ((contDiffAt_of_comp_fst (hφ_sup_cd (x 0) (hcl_ab x hx))).add contDiffAt_const).sub
      (hφm_cd x hx)
  have hψ_in : ∀ y : ℝ, partial1 ψ (mkE2 a y) = 0 ∧ partial2 ψ (mkE2 a y) = 0 ∧
      ψ (mkE2 a y) = 0 := by
    have h12 : ∀ y : ℝ, partial1 ψ (mkE2 a y) = 0 ∧ partial2 ψ (mkE2 a y) = 0 := fun y => by
      have hd := diff_partials_of_sub (c := φm (mkE2 a 0) - φ_sup a)
        (by simpa [mkE2_zero] using hφ_sup_cd a ⟨le_rfl, hab.le⟩)
        (hφm_cd (mkE2 a y) (by simp [(hxs_mem y).1.le]))
      exact ⟨by rw [hd.1, mkE2_zero, hφ_sup_in, (hφm_in y).1, sub_self],
        by rw [hd.2.1, (hφm_in y).2, neg_zero]⟩
    intro y; refine ⟨(h12 y).1, (h12 y).2, ?_⟩
    have hconst : ψ (mkE2 a y) = ψ (mkE2 a 0) :=
      is_const_of_deriv_eq_zero (f := fun s => ψ (mkE2 a s))
        (fun s => (hasDerivAt_comp_snd ((hψ_cd (mkE2 a s)
          (by simp [(hxs_mem s).1.le])).differentiableAt (by norm_num))).differentiableAt)
        (fun s => by
          rw [(hasDerivAt_comp_snd ((hψ_cd (mkE2 a s)
            (by simp [(hxs_mem s).1.le])).differentiableAt (by norm_num))).deriv, (h12 s).2])
        y 0
    rw [hconst]; simp only [ψ, mkE2_zero]; ring
  let X1 : E2 → ℝ := fun z => partial1 φm z
  let X2 : E2 → ℝ := fun z => partial2 φm z / (n (z 0)) ^ 2
  let g11 : E2 → ℝ := fun z => (partial1 φm z) ^ 2 - sonicSpeedSq γ c₀ (metricGradSq n φm z)
  let g12 : E2 → ℝ := fun z => partial1 φm z * partial2 φm z / (n (z 0)) ^ 2
  let g22 : E2 → ℝ := fun z =>
    ((partial2 φm z) ^ 2 / (n (z 0)) ^ 2 - sonicSpeedSq γ c₀ (metricGradSq n φm z)) / (n (z 0)) ^ 2
  let b1 : E2 → ℝ := fun z =>
    ((γ + 1) / 2) * (deriv φ_sup (z 0) + partial1 φm z) * deriv (deriv φ_sup) (z 0)
      - (deriv n (z 0) / n (z 0)) * (sonicSpeedSq γ c₀ ((deriv φ_sup (z 0)) ^ 2) -
          ((γ - 1) / 2) * (deriv φ_sup (z 0) + partial1 φm z) * partial1 φm z)
  let b2 : E2 → ℝ := fun z =>
    ((γ - 1) / 2) * (partial2 φm z / (n (z 0)) ^ 2) * deriv (deriv φ_sup) (z 0)
      - (deriv n (z 0) / n (z 0)) * (1 - (γ - 1) / 2) *
          (partial2 φm z / (n (z 0)) ^ 2) * partial1 φm z
  have hper_all : Periodic2 X1 ∧ Periodic2 X2 ∧ Periodic2 g11 ∧ Periodic2 g12 ∧ Periodic2 g22 ∧
      Periodic2 b1 ∧ Periodic2 b2 := by
    have hp1 := (periodic2_def _).mp (periodic2_partial1_global hφm_per)
    have hp2 := (periodic2_def _).mp (periodic2_partial2_global hφm_per)
    have hq := (periodic2_def _).mp (periodic2_metricGradSq (n := n) hφm_per)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [periodic2_def] <;> intro x <;>
      simp only [X1, X2, g11, g12, g22, b1, b2, shift2_zero, hp1 x, hp2 x, hq x]
  have hcoeff_cd : ∀ x ∈ closedUpstream a x_s,
      ContDiffAt ℝ 1 X1 x ∧ ContDiffAt ℝ 1 X2 x ∧
      ContDiffAt ℝ 1 g11 x ∧ ContDiffAt ℝ 1 g12 x ∧ ContDiffAt ℝ 1 g22 x := by
    intro x hx
    have hx_ab := hcl_ab x hx
    have hn_ne : n (x 0) ≠ 0 := (hn_pos (x 0) hx_ab).ne'
    have hn2_ne : (n (x 0)) ^ 2 ≠ 0 := pow_ne_zero 2 hn_ne
    have hp1 := contDiffAt_partial1 (hφm_cd x hx); have hp2 := contDiffAt_partial2 (hφm_cd x hx)
    have hnE : ContDiffAt ℝ 1 (fun z : E2 => n (z 0)) x :=
      contDiffAt_of_comp_fst ((hn_cd (x 0) hx_ab).of_le (by norm_num))
    have hc2_cd : ContDiffAt ℝ 1 (fun z => sonicSpeedSq γ c₀ (metricGradSq n φm z)) x := by
      rw [show (fun z => sonicSpeedSq γ c₀ (metricGradSq n φm z)) =
        fun z => c₀ ^ 2 - (γ - 1) / 2 * metricGradSq n φm z from
        funext fun _ => sonicSpeedSq_def ..]
      exact contDiffAt_const.sub (contDiffAt_const.mul
        (contDiffAt_metricGradSq (hφm_cd x hx) ((hn_cd (x 0) hx_ab).of_le (by norm_num)) hn_ne))
    exact ⟨hp1, hp2.div (hnE.pow 2) hn2_ne, (hp1.pow 2).sub hc2_cd,
      (hp1.mul hp2).div (hnE.pow 2) hn2_ne,
      (((hp2.pow 2).div (hnE.pow 2) hn2_ne).sub hc2_cd).div (hnE.pow 2) hn2_ne⟩
  have hproj0_cont : Continuous (fun z : E2 => z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have comp0 : ∀ {f : ℝ → ℝ} {x : E2}, ContinuousAt f (x 0) →
      ContinuousAt (fun z : E2 => f (z 0)) x :=
    fun hf => hf.comp_of_eq hproj0_cont.continuousAt rfl
  have hcont_b1 : ContinuousOn b1 (closedUpstream a x_s) := fun x hx => by
    have hx_ab := hcl_ab x hx
    have hds := comp0 (contDiffAt_deriv_of_two (hφ_sup_cd (x 0) hx_ab)).continuousAt
    have hdds := comp0 (continuousAt_deriv_deriv_of_two (hφ_sup_cd (x 0) hx_ab))
    have hdn := comp0 (contDiffAt_deriv_of_two (hn_cd (x 0) hx_ab)).continuousAt
    have hnE := comp0 (hn_cd (x 0) hx_ab).continuousAt
    have hp1 := (contDiffAt_partial1 (hφm_cd x hx)).continuousAt
    have hcs : ContinuousAt (fun z : E2 => sonicSpeedSq γ c₀ ((deriv φ_sup (z 0)) ^ 2)) x := by
      rw [show (fun z : E2 => sonicSpeedSq γ c₀ ((deriv φ_sup (z 0)) ^ 2)) =
        fun z => c₀ ^ 2 - (γ - 1) / 2 * (deriv φ_sup (z 0)) ^ 2 from
        funext fun _ => sonicSpeedSq_def ..]
      exact continuousAt_const.sub (continuousAt_const.mul (hds.pow 2))
    exact (((continuousAt_const.mul (hds.add hp1)).mul hdds).sub
      ((hdn.div hnE (hn_pos (x 0) hx_ab).ne').mul
        (hcs.sub ((continuousAt_const.mul (hds.add hp1)).mul hp1)))).continuousWithinAt
  have hcont_b2 : ContinuousOn b2 (closedUpstream a x_s) := fun x hx => by
    have hx_ab := hcl_ab x hx
    have hdds := comp0 (continuousAt_deriv_deriv_of_two (hφ_sup_cd (x 0) hx_ab))
    have hdn := comp0 (contDiffAt_deriv_of_two (hn_cd (x 0) hx_ab)).continuousAt
    have hnE := comp0 (hn_cd (x 0) hx_ab).continuousAt
    have hp1 := (contDiffAt_partial1 (hφm_cd x hx)).continuousAt
    have hX2c := (hcoeff_cd x hx).2.1.continuousAt
    exact (((continuousAt_const.mul hX2c).mul hdds).sub
      ((((hdn.div hnE (hn_pos (x 0) hx_ab).ne').mul continuousAt_const).mul hX2c).mul
        hp1)).continuousWithinAt
  let tri : (E2 → ℝ) → E2 → ℝ := fun f z => |f z| + |partial1 f z| + |partial2 f z|
  have htri_per : ∀ {f : E2 → ℝ}, Periodic2 f → Periodic2 (tri f) := fun hf =>
    (periodic2_def _).mpr fun x => by
      simp only [tri, (periodic2_def _).mp hf x,
        (periodic2_def _).mp (periodic2_partial1_global hf) x,
        (periodic2_def _).mp (periodic2_partial2_global hf) x]
  have htri_cont : ∀ {f : E2 → ℝ}, (∀ x ∈ closedUpstream a x_s, ContDiffAt ℝ 1 f x) →
      ContinuousOn (tri f) (closedUpstream a x_s) := fun {f} hf =>
    ((show ContinuousOn f (closedUpstream a x_s) from
      fun x hx => (hf x hx).continuousAt.continuousWithinAt).abs.add
      (continuousOn_partial1_of_cd1 hf).abs).add (continuousOn_partial2_of_cd1 hf).abs
  let Sfun : E2 → ℝ := fun z =>
    tri X1 z + tri X2 z + tri g11 z + tri g12 z + tri g22 z + |b1 z| + |b2 z|
  have hS_per : Periodic2 Sfun := (periodic2_def _).mpr fun x => by
    simp only [Sfun, (periodic2_def _).mp (htri_per hper_all.1) x,
      (periodic2_def _).mp (htri_per hper_all.2.1) x,
      (periodic2_def _).mp (htri_per hper_all.2.2.1) x,
      (periodic2_def _).mp (htri_per hper_all.2.2.2.1) x,
      (periodic2_def _).mp (htri_per hper_all.2.2.2.2.1) x,
      (periodic2_def _).mp hper_all.2.2.2.2.2.1 x,
      (periodic2_def _).mp hper_all.2.2.2.2.2.2 x]
  have hS_cont : ContinuousOn Sfun (closedUpstream a x_s) :=
    ((((((htri_cont fun x hx => (hcoeff_cd x hx).1).add
      (htri_cont fun x hx => (hcoeff_cd x hx).2.1)).add
      (htri_cont fun x hx => (hcoeff_cd x hx).2.2.1)).add
      (htri_cont fun x hx => (hcoeff_cd x hx).2.2.2.1)).add
      (htri_cont fun x hx => (hcoeff_cd x hx).2.2.2.2)).add hcont_b1.abs).add hcont_b2.abs
  obtain ⟨_, B, _, hB_bd⟩ := exists_periodic_bounds_closedUpstream hxs_per hxs_cd.continuous
    (fun y => (hxs_mem y).1) hS_per hS_cont
  have hB_nonneg : 0 ≤ B :=
    (show 0 ≤ Sfun (mkE2 a 0) by simp only [Sfun, tri]; positivity).trans
      (hB_bd _ (by simp [(hxs_mem 0).1.le])).2
  let Cfun : E2 → ℝ := fun z =>
    (1 / 2) * min (metricGradSq n φm z - sonicSpeedSq γ c₀ (metricGradSq n φm z))
      (sonicSpeedSq γ c₀ (metricGradSq n φm z)) *
      metricGradSq n φm z * min 1 (1 / (n (z 0)) ^ 2)
  have hC_per : Periodic2 Cfun := (periodic2_def _).mpr fun x => by
    simp only [Cfun, shift2_zero, (periodic2_def _).mp (periodic2_metricGradSq hφm_per) x]
  have hC_cont : ContinuousOn Cfun (closedUpstream a x_s) := fun x hx => by
    have hx_ab := hcl_ab x hx
    have hn_ne : n (x 0) ≠ 0 := (hn_pos (x 0) hx_ab).ne'
    have hq := (contDiffAt_metricGradSq (hφm_cd x hx) ((hn_cd (x 0) hx_ab).of_le (by norm_num))
      hn_ne).continuousAt
    have hc2 : ContinuousAt (fun z => sonicSpeedSq γ c₀ (metricGradSq n φm z)) x := by
      rw [show (fun z => sonicSpeedSq γ c₀ (metricGradSq n φm z)) =
        fun z => c₀ ^ 2 - (γ - 1) / 2 * metricGradSq n φm z from
        funext fun _ => sonicSpeedSq_def ..]
      exact continuousAt_const.sub (continuousAt_const.mul hq)
    exact (((continuousAt_const.mul ((hq.sub hc2).min hc2)).mul hq).mul
      (continuousAt_const.min (continuousAt_const.div
        ((comp0 (hn_cd (x 0) hx_ab).continuousAt).pow 2) (pow_ne_zero 2 hn_ne)))).continuousWithinAt
  obtain ⟨δ, _, ⟨xδ, hxδ, hδ_eq⟩, hδ_bd⟩ := exists_periodic_bounds_closedUpstream
    hxs_per hxs_cd.continuous (fun y => (hxs_mem y).1) hC_per hC_cont
  have hδ_pos : 0 < δ := by
    rw [← hδ_eq]; simp only [Cfun]
    have hsup := hφm_sup xδ hxδ
    have hc2_pos := sonicSpeedSq_pos_of_lt_maxSpeed hγ hsup.2
    have hq_gt := (sonicSpeedSq_lt_iff_gt_crit hγ).mpr hsup.1
    have hq_pos : 0 < metricGradSq n φm xδ := hc2_pos.trans hq_gt
    have hn_p := hn_pos (xδ 0) (hcl_ab xδ hxδ)
    have hm1 : 0 < min (metricGradSq n φm xδ - sonicSpeedSq γ c₀ (metricGradSq n φm xδ))
        (sonicSpeedSq γ c₀ (metricGradSq n φm xδ)) := lt_min (by linarith) hc2_pos
    have hm2 : 0 < min (1 : ℝ) (1 / (n (xδ 0)) ^ 2) := lt_min zero_lt_one (by positivity)
    positivity
  let lam : ℝ := 14 * B ^ 2 / δ + 1
  let P_lam : E2 → ℝ := fun z => Real.exp (-lam * φm z) * emFlux1 X1 X2 g11 g12 g22 ψ z
  let Q_lam : E2 → ℝ := fun z => Real.exp (-lam * φm z) * emFlux2 X1 X2 g11 g12 g22 ψ z
  have hPQ_per : Periodic2 P_lam ∧ Periodic2 Q_lam := by
    refine ⟨?_, ?_⟩ <;> rw [periodic2_def] <;> intro x <;>
      simp only [P_lam, Q_lam, emFlux1, emFlux2, (periodic2_def _).mp hφm_per x,
        (periodic2_def _).mp hper_all.1 x, (periodic2_def _).mp hper_all.2.1 x,
        (periodic2_def _).mp hper_all.2.2.1 x, (periodic2_def _).mp hper_all.2.2.2.1 x,
        (periodic2_def _).mp hper_all.2.2.2.2.1 x,
        (periodic2_def _).mp (periodic2_partial1_global hψ_per) x,
        (periodic2_def _).mp (periodic2_partial2_global hψ_per) x]
  have hPQ_cd : ∀ x ∈ closedUpstream a x_s, ContDiffAt ℝ 1 P_lam x ∧ ContDiffAt ℝ 1 Q_lam x := by
    intro x hx
    have hc := hcoeff_cd x hx
    have hem := contDiffAt_emFlux hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 (hψ_cd x hx)
    have hexp : ContDiffAt ℝ 1 (fun z => Real.exp (-lam * φm z)) x :=
      Real.contDiff_exp.contDiffAt.comp x
        (contDiffAt_const.mul ((hφm_cd x hx).of_le (by norm_num)))
    exact ⟨hexp.mul hem.1, hexp.mul hem.2⟩
  let h_pos : E2 → ℝ := fun z =>
    Real.exp (-lam * φm z) * ((partial1 ψ z) ^ 2 + (partial2 ψ z) ^ 2)
  have hdiv_le : ∀ x ∈ upstreamRegion a x_s,
      partial1 P_lam x + partial2 Q_lam x ≤ -δ * h_pos x := by
    intro x hx
    have hx_cl : x ∈ closedUpstream a x_s :=
      mem_closedUpstream.mpr ⟨(mem_upstreamRegion.mp hx).1.le, (mem_upstreamRegion.mp hx).2.le⟩
    have hx_ab := hcl_ab x hx_cl; have hn_ne : n (x 0) ≠ 0 := (hn_pos (x 0) hx_ab).ne'
    have hc := hcoeff_cd x hx_cl
    have hem_cd := contDiffAt_emFlux hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 (hψ_cd x hx_cl)
    have hdiv_exp := emFlux_exp_div_eq (lam := lam)
      ((hφm_cd x hx_cl).differentiableAt (by norm_num))
      (hem_cd.1.differentiableAt (by norm_num)) (hem_cd.2.differentiableAt (by norm_num))
    have hwave : g11 x * partial11 ψ x + 2 * g12 x * partial12 ψ x + g22 x * partial22 ψ x =
        -(b1 x * partial1 ψ x + b2 x * partial2 ψ x) :=
      diff_wave_eq (hφ_sup_cd (x 0) hx_ab) (hφm_cd x hx_cl) hn_ne
        (hφm_pde x hx) (hφ_sup_pde x (mem_nozzleStrip.mpr hx_ab))
    have hdivA := emFlux_div hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 (hψ_cd x hx_cl)
    rw [hwave] at hdivA
    have hrem : partial1 (emFlux1 X1 X2 g11 g12 g22 ψ) x +
        partial2 (emFlux2 X1 X2 g11 g12 g22 ψ) x ≤
        14 * B ^ 2 * ((partial1 ψ x) ^ 2 + (partial2 ψ x) ^ 2) := by
      rw [hdivA, show (X1 x * partial1 ψ x + X2 x * partial2 ψ x) *
          -(b1 x * partial1 ψ x + b2 x * partial2 ψ x) =
          -(X1 x * partial1 ψ x + X2 x * partial2 ψ x) * (b1 x * partial1 ψ x + b2 x * partial2 ψ x)
          by ring]
      have hSx := (hB_bd x hx_cl).2
      refine emFlux_rem_le hB_nonneg ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals
        refine le_trans ?_ hSx; simp only [Sfun, tri]
        linarith [abs_nonneg (X1 x), abs_nonneg (X2 x), abs_nonneg (g11 x), abs_nonneg (g12 x),
          abs_nonneg (g22 x), abs_nonneg (partial1 X1 x), abs_nonneg (partial2 X1 x),
          abs_nonneg (partial1 X2 x), abs_nonneg (partial2 X2 x), abs_nonneg (partial1 g11 x),
          abs_nonneg (partial2 g11 x), abs_nonneg (partial1 g12 x), abs_nonneg (partial2 g12 x),
          abs_nonneg (partial1 g22 x), abs_nonneg (partial2 g22 x), abs_nonneg (b1 x),
          abs_nonneg (b2 x)]
    have hbulk : δ * ((partial1 ψ x) ^ 2 + (partial2 ψ x) ^ 2) ≤
        partial1 φm x * emFlux1 X1 X2 g11 g12 g22 ψ x +
          partial2 φm x * emFlux2 X1 X2 g11 g12 g22 ψ x := by
      have h1 := emFlux_bulk_ge (u := partial1 φm x) (v := partial2 φm x) (nv := n (x 0))
        (c2 := sonicSpeedSq γ c₀ (metricGradSq n φm x)) (ξ1 := partial1 ψ x) (ξ2 := partial2 ψ x)
        hn_ne (sonicSpeedSq_pos_of_lt_maxSpeed hγ (hφm_sup x hx_cl).2)
        (by rw [← metricGradSq_def]; exact (sonicSpeedSq_lt_iff_gt_crit hγ).mpr (hφm_sup x hx_cl).1)
      have hCeq : Cfun x * ((partial1 ψ x) ^ 2 + (partial2 ψ x) ^ 2) ≤
          partial1 φm x * emFlux1 X1 X2 g11 g12 g22 ψ x +
            partial2 φm x * emFlux2 X1 X2 g11 g12 g22 ψ x := by
        simpa [Cfun, emFlux1, emFlux2, X1, X2, g11, g12, g22, metricGradSq_def] using h1
      exact (mul_le_mul_of_nonneg_right (hδ_bd x hx_cl).1 (by positivity)).trans hCeq
    have hlam_pos : 0 < lam := by simp only [lam]; positivity
    have hlam_eq : 14 * B ^ 2 - lam * δ = -δ := by simp only [lam]; field_simp [hδ_pos.ne']; ring
    rw [hdiv_exp]
    have hbr : (partial1 (emFlux1 X1 X2 g11 g12 g22 ψ) x +
          partial2 (emFlux2 X1 X2 g11 g12 g22 ψ) x) -
        lam * (partial1 φm x * emFlux1 X1 X2 g11 g12 g22 ψ x +
          partial2 φm x * emFlux2 X1 X2 g11 g12 g22 ψ x) ≤
        -δ * ((partial1 ψ x) ^ 2 + (partial2 ψ x) ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left hbulk hlam_pos.le
      have h2 : 14 * B ^ 2 * ((partial1 ψ x) ^ 2 + (partial2 ψ x) ^ 2) -
          lam * (δ * ((partial1 ψ x) ^ 2 + (partial2 ψ x) ^ 2)) =
          -δ * ((partial1 ψ x) ^ 2 + (partial2 ψ x) ^ 2) := by
        calc _ = (14 * B ^ 2 - lam * δ) * ((partial1 ψ x) ^ 2 + (partial2 ψ x) ^ 2) := by ring
          _ = -δ * ((partial1 ψ x) ^ 2 + (partial2 ψ x) ^ 2) := by rw [hlam_eq]
      linarith [hrem, h1, h2]
    simpa [h_pos, mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left hbr (Real.exp_pos _).le
  have hgreen := green_graph_upstream hxs_per hxs_cd (fun y => (hxs_mem y).1)
    hPQ_per.1 hPQ_per.2 hPQ_cd
  have hrhs_nonneg : 0 ≤ ∫ y in (0 : ℝ)..(2 * Real.pi),
      (P_lam (mkE2 (x_s y) y) - deriv x_s y * Q_lam (mkE2 (x_s y) y) - P_lam (mkE2 a y)) := by
    have hP_on : ContinuousOn P_lam (closedUpstream a x_s) :=
      fun x hx => (hPQ_cd x hx).1.continuousAt.continuousWithinAt
    have hQ_on : ContinuousOn Q_lam (closedUpstream a x_s) :=
      fun x hx => (hPQ_cd x hx).2.continuousAt.continuousWithinAt
    have hbdry_cont : Continuous (fun y =>
        P_lam (mkE2 (x_s y) y) - deriv x_s y * Q_lam (mkE2 (x_s y) y) - P_lam (mkE2 a y)) :=
      ((hP_on.comp_continuous (continuous_mkE2_graph hxs_cd.continuous)
          fun y => by simp [(hxs_mem y).1.le]).sub
        ((hxs_cd.continuous_deriv (by norm_num)).mul
          (hQ_on.comp_continuous (continuous_mkE2_graph hxs_cd.continuous)
            fun y => by simp [(hxs_mem y).1.le]))).sub
        (hP_on.comp_continuous (continuous_mkE2_const a) fun y => by simp [(hxs_mem y).1.le])
    have hmono := intervalIntegral.integral_mono_on (μ := volume)
      (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
      intervalIntegrable_const (hbdry_cont.intervalIntegrable _ _) fun y _ => by
        rw [show P_lam (mkE2 a y) = 0 by
          simp [P_lam, emFlux1, (hψ_in y).1, (hψ_in y).2.1], sub_zero]
        set p := mkE2 (x_s y) y
        have hsn := hsnd y; rw [shockNormalDeriv_def] at hsn
        have hbd := emFlux_bdry_nonneg (u := partial1 φm p) (v := partial2 φm p)
          (nv := n (x_s y)) (c2 := sonicSpeedSq γ c₀ (metricGradSq n φm p))
          (s := deriv x_s y) (ξ1 := partial1 ψ p) (ξ2 := partial2 ψ p)
          (hn_pos (x_s y) ⟨(hxs_mem y).1.le, (hxs_mem y).2.le⟩).ne'
          (sonicSpeedSq_pos_of_lt_maxSpeed hγ (hφm_sup p (by simp [p, (hxs_mem y).1.le])).2)
          hsn.1 hsn.2
        rw [show P_lam p - deriv x_s y * Q_lam p = Real.exp (-lam * φm p) *
            (emFlux1 X1 X2 g11 g12 g22 ψ p - deriv x_s y * emFlux2 X1 X2 g11 g12 g22 ψ p) by
          simp only [P_lam, Q_lam]; ring]
        exact mul_nonneg (Real.exp_pos _).le
          (by simpa [emFlux1, emFlux2, X1, X2, g11, g12, g22, p, mkE2_zero] using hbd)
    simpa using hmono
  have h_zero_strip := eq_zero_of_green_nonpos (h_pos := h_pos) hxs_cd.continuous
    (fun y => (hxs_mem y).1) hδ_pos hgreen hrhs_nonneg
    ((continuousOn_partial1_of_cd1 fun x hx => (hPQ_cd x hx).1).add
      (continuousOn_partial2_of_cd1 fun x hx => (hPQ_cd x hx).2))
    (fun x hx => ((Real.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (hφm_cd x hx).continuousAt)).mul
      (((contDiffAt_partial1 (hψ_cd x hx)).continuousAt.pow 2).add
        ((contDiffAt_partial2 (hψ_cd x hx)).continuousAt.pow 2))).continuousWithinAt)
    (fun z => mul_nonneg (Real.exp_pos _).le (by positivity)) hdiv_le
  have hψ_zero_strip : ∀ y ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ t ∈ Set.Icc a (x_s y),
      ψ (mkE2 t y) = 0 := fun y hy t ht => by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => ψ (mkE2 s y))
      (f' := fun _ => (0 : ℝ)) (a := a) (b := t)
      (fun s hs => by
        rw [Set.uIcc_of_le ht.1] at hs
        have hs_cc : s ∈ Set.Icc a (x_s y) := ⟨hs.1, hs.2.trans ht.2⟩
        have hsq := (mul_eq_zero.mp (h_zero_strip y hy s hs_cc)).resolve_left (Real.exp_pos _).ne'
        have hp0 : partial1 ψ (mkE2 s y) = 0 := by
          nlinarith [sq_nonneg (partial1 ψ (mkE2 s y)), sq_nonneg (partial2 ψ (mkE2 s y))]
        simpa [hp0] using hasDerivAt_comp_fst ((hψ_cd (mkE2 s y)
          (by simpa [mem_closedUpstream] using hs_cc)).differentiableAt (by norm_num)))
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero, (hψ_in y).2.2, sub_zero] at hftc
    exact hftc.symm
  intro x hx
  obtain ⟨k, y', hy'_mem, hxs_eq, hsh⟩ := shift2_into_strip hxs_per x
  have hx' := mem_closedUpstream.mp hx
  have hψx : ψ x = 0 := by
    rw [← periodic2_shift_int hψ_per (-k) x, ← hsh]
    exact hψ_zero_strip y' hy'_mem (x 0) ⟨hx'.1, hxs_eq.symm ▸ hx'.2⟩
  simp only [ψ] at hψx; linarith

/-- Hyperbolic uniqueness in the closed upstream supersonic region `Ω⁻` for any transonic shock
solution `(x_s, φ)`: on `closedUpstream a x_s`, `φ` coincides up to an additive constant with any
1D `C²` potential flow solution `φ_sup` matching the entry velocity `u₀`. -/
theorem hyperbolic_uniqueness_upstream {γ c₀ a b u₀ c₁ : ℝ} {n x_s φ_sup : ℝ → ℝ} {φ : E2 → ℝ}
    (hγ : 1 < γ) (hc₀ : 0 < c₀) (hn : IsValidNozzleMetric a b n)
    (hu₀ : u₀ ∈ Set.Ioo (critSonicSpeed γ c₀) (maxSpeed γ c₀))
    (hsol : IsTransonicShockSolution γ c₀ a b n u₀ c₁ x_s φ)
    (hφ_sup_cd : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 φ_sup t)
    (hφ_sup_in : deriv φ_sup a = u₀)
    (hφ_sup_pde : ∀ x ∈ nozzleStrip a b, potentialFlowOp γ c₀ n (fun z => φ_sup (z 0)) x = 0) :
    ∀ x ∈ closedUpstream a x_s, φ x - φ_sup (x 0) = φ (mkE2 a 0) - φ_sup a := by
  obtain ⟨hxs_per, hxs_cd, hxs_mem, _, _, φm, φp, hφm_per, _, hφm_cd, hφp_cd,
    heq_m, heq_p, hφm_sup, hφp_sub, hφm_pde, _, hφm_in, _, _, _, hrh⟩ :=
    (isTransonicShockSolution_iff γ c₀ a b n u₀ c₁ x_s φ).mp hsol
  have hmatch : ∀ y : ℝ, φm (mkE2 (x_s y) y) = φp (mkE2 (x_s y) y) := fun y => by
    have h1 := heq_m (x := mkE2 (x_s y) y) (by simp [(hxs_mem y).1.le])
    have h2 := heq_p (x := mkE2 (x_s y) y) (by simp [(hxs_mem y).2.le])
    linarith
  have hsnd := shockNormalDeriv_supersonic_pos hγ hc₀ hn hu₀ hxs_per hxs_cd hxs_mem
    hφm_per hφm_cd hφp_cd hmatch hφm_sup hφp_sub hφm_pde hφm_in hrh
  have huniq := hyperbolic_uniqueness_upstream_of_extension hγ hn hxs_per hxs_cd hxs_mem
    hφm_per hφm_cd hφm_sup hφm_pde hφm_in hsnd hφ_sup_cd hφ_sup_in hφ_sup_pde
  intro x hx
  have h0 : mkE2 a 0 ∈ closedUpstream a x_s := by simp [(hxs_mem 0).1.le]
  rw [heq_m hx, heq_m h0]
  exact huniq x hx

end Papers.arxiv_2508_16904

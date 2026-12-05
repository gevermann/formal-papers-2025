module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedemann Krannich, "A Benamou-Brenier
   formulation for the multi-marginal optimal transport problem with infimal convolution cost",
   arXiv:2512.12555, https://arxiv.org/abs/2512.12555. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12555.BarycenterEquiv
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Papers.arxiv_2512_12555.InfConvOptimality
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.BenamouBrenier
import TauCeti.MeasureTheory.OptimalTransport.Coupling

/-!
# Barycentric Velocity Equilibrium (Lemma 2.2 and Corollary 2.3)

This module formalizes Section 2 (`\label{velocitysumlma}` and `\label{velocitycor}`) of
Friedemann Krannich, *A Benamou-Brenier formulation for the multi-marginal optimal transport
problem with infimal convolution cost* (`arXiv:2512.12555`) (envelope stationarity and the
non-degenerate AC witness live in `Papers.arxiv_2512_12555.VelocityEquilibriumWitness`):

* `gradient_norm_sq`: explicit computation `∇ c_2(u) = 2 • u` for `c_2(u) = ‖u‖^2`.
* `sum_gradient_cost_transport_ae_eq_zero`: **Lemma 2.2**, proved
  unconditionally by first variation of the `p`-Wasserstein barycenter `ν̄`:
  `∑_{i=1}^N ∇ c_p(T^i(y) - y) = 0` for `ν̄`-almost every `y`.
* `sum_transport_displacement_ae_eq_zero`, `sum_initial_velocity_ae_eq_zero`,
  `sum_initial_momentum_ae_eq_zero`, and
  `exists_minimizer_dynamicalMMOTCost_sq_initial_equilibrium`:
  **Corollary 2.3** for `p = 2`, showing that for optimizers `(ρ̄, v̄)` of
  `dynamicalMMOTCost 2 μ`, the initial velocities `v̄^i_0(y) = T^i(y) - y` and momenta
  `m̄^i_0(y) = ρ₀(y) • v̄^i_0(y)` sum to `0` almost everywhere with respect to `ν̄`.

## Source correspondence

* Lemma 2.2: `sum_gradient_cost_transport_ae_eq_zero`
* Corollary 2.3: `sum_transport_displacement_ae_eq_zero`,
  `sum_initial_velocity_ae_eq_zero`, `sum_initial_momentum_ae_eq_zero`,
  `exists_minimizer_dynamicalMMOTCost_sq_initial_equilibrium`
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2512_12555

section GradientNormSq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- For `p = 2`, the gradient of `c_2(u) = ‖u‖^2` on a real Hilbert space is `2 • u`. -/
theorem gradient_norm_sq (u : E) :
    gradient (fun v : E ↦ ‖v‖ ^ (2 : ℝ)) u = (2 : ℝ) • u := by
  rw [gradient_norm_rpow (show (1 : ℝ) < 2 by norm_num) u]
  simp

private lemma add_one_rpow_le {q : ℝ} (hq0 : 0 ≤ q) {r : ℝ} (hr : 0 ≤ r) :
    (r + 1) ^ q ≤ 2 ^ q * (r ^ q + 1) := by
  have hmax_nonneg : 0 ≤ max r 1 := le_max_of_le_right zero_le_one
  have htri : r + 1 ≤ 2 * max r 1 := by linarith [le_max_left r 1, le_max_right r 1]
  calc (r + 1) ^ q
      ≤ (2 * max r 1) ^ q := Real.rpow_le_rpow (by positivity) htri hq0
    _ = 2 ^ q * (max r 1) ^ q := Real.mul_rpow zero_le_two hmax_nonneg
    _ ≤ 2 ^ q * (r ^ q + 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two q)
        rcases le_total r 1 with hle | hle
        · rw [max_eq_right hle, Real.one_rpow]
          exact le_add_of_nonneg_left (Real.rpow_nonneg hr q)
        · rw [max_eq_left hle]
          exact le_add_of_nonneg_right zero_le_one

private lemma norm_gradient_norm_rpow {q : ℝ} (hq : 1 < q) (w : E) :
    ‖gradient (fun u : E ↦ ‖u‖ ^ q) w‖ = q * ‖w‖ ^ (q - 1) := by
  rw [gradient_norm_rpow hq w, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (zero_lt_one.trans hq).le (Real.rpow_nonneg (norm_nonneg w) _))]
  by_cases hw : w = 0
  · subst hw
    simp [Real.zero_rpow (sub_pos.2 hq).ne']
  · rw [mul_assoc]
    congr 1
    calc ‖w‖ ^ (q - 2) * ‖w‖ = ‖w‖ ^ (q - 2) * ‖w‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ‖w‖ ^ (q - 2 + 1) := (Real.rpow_add (norm_pos_iff.2 hw) _ _).symm
      _ = ‖w‖ ^ (q - 1) := by ring_nf

private lemma norm_gradient_norm_rpow_le {q : ℝ} (hq : 1 < q) {w : E} {M : ℝ}
    (hwM : ‖w‖ ≤ M + 1) (hM : 0 ≤ M) :
    ‖gradient (fun u : E ↦ ‖u‖ ^ q) w‖ ≤ q * 2 ^ q * (M ^ q + 1) := by
  have hq0 : 0 ≤ q := (zero_lt_one.trans hq).le
  calc ‖gradient (fun u : E ↦ ‖u‖ ^ q) w‖
      = q * ‖w‖ ^ (q - 1) := norm_gradient_norm_rpow hq w
    _ ≤ q * (M + 1) ^ (q - 1) := by gcongr
    _ ≤ q * (M + 1) ^ q :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_left hM) (by linarith)) hq0
    _ ≤ q * (2 ^ q * (M ^ q + 1)) := mul_le_mul_of_nonneg_left (add_one_rpow_le hq0 hM) hq0
    _ = q * 2 ^ q * (M ^ q + 1) := by ring

private lemma hasDerivAt_norm_sub_smul_rpow {q : ℝ} (hq : 1 < q) (u v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ‖u - s • v‖ ^ q)
      (-inner ℝ (gradient (fun w : E ↦ ‖w‖ ^ q) (u - t • v)) v) t := by
  have hgrad : HasFDerivAt (fun w : E ↦ ‖w‖ ^ q)
      (InnerProductSpace.toDual ℝ E (gradient (fun w : E ↦ ‖w‖ ^ q) (u - t • v)))
      (u - t • v) := by
    have h1 := hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_norm_rpow hq (u - t • v))
    rwa [← gradient_norm_rpow hq (u - t • v)] at h1
  have hlin : HasDerivAt (fun s : ℝ ↦ u - s • v) (-v) t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_sub u
  simpa [Function.comp_def, map_neg] using hgrad.comp_hasDerivAt t hlin

private lemma abs_slope_norm_sub_smul_rpow_le {q : ℝ} (hq : 1 < q) (u v : E) (hv : ‖v‖ ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    |(‖u - ε • v‖ ^ q - ‖u‖ ^ q) / ε| ≤ q * 2 ^ q * (‖u‖ ^ q + 1) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ ‖u - s • v‖ ^ q) (Icc 0 ε) :=
    (Continuous.rpow_const (continuous_const.sub (continuous_id.smul continuous_const)).norm
      fun _ ↦ Or.inr (zero_lt_one.trans hq).le).continuousOn
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hε0 hcont
    fun t _ ↦ hasDerivAt_norm_sub_smul_rpow hq u v t
  simp only [zero_smul, sub_zero] at hslope
  have hnorm_c : ‖u - c • v‖ ≤ ‖u‖ + 1 := by
    calc ‖u - c • v‖ ≤ ‖u‖ + ‖c • v‖ := norm_sub_le _ _
      _ = ‖u‖ + c * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hc.1.le]
      _ ≤ ‖u‖ + 1 * 1 := by gcongr; exact hc.2.le.trans hε1
      _ = ‖u‖ + 1 := by ring
  calc |(‖u - ε • v‖ ^ q - ‖u‖ ^ q) / ε|
      = |inner ℝ (gradient (fun w : E ↦ ‖w‖ ^ q) (u - c • v)) v| := by
        rw [← hslope, abs_neg]
    _ ≤ ‖gradient (fun w : E ↦ ‖w‖ ^ q) (u - c • v)‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ ≤ (q * 2 ^ q * (‖u‖ ^ q + 1)) * 1 :=
        mul_le_mul (norm_gradient_norm_rpow_le hq hnorm_c (norm_nonneg u)) hv
          (norm_nonneg _) (by positivity)
    _ = q * 2 ^ q * (‖u‖ ^ q + 1) := mul_one _

end GradientNormSq

section VelocityEquilibrium

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma lintegral_enorm_sub_rpow_eq {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    {νbar μi : Measure E} {Ti : E → E} (hTi_meas : Measurable Ti)
    (hTi_opt : TauCeti.IsKantorovichOptimalTransportMap
      (fun z : E × E ↦ edist z.1 z.2 ^ p.toReal) νbar μi Ti) :
    ∫⁻ y, ‖y - Ti y‖ₑ ^ p.toReal ∂νbar = TauCeti.wassersteinEDist p νbar μi ^ p.toReal := by
  have hc_meas : Measurable (fun z : E × E ↦ edist z.1 z.2 ^ p.toReal) := by fun_prop
  have hopt_plan := (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan
    hTi_opt.toHasLaw hc_meas.aemeasurable).1 hTi_opt
  have h1 := hopt_plan.lintegral_enorm_sub_rpow_eq hp0 hp_top
  have h2 : Measurable (fun z : E × E ↦ ‖z.2 - z.1‖ₑ ^ p.toReal) := by fun_prop
  rw [TauCeti.lintegral_graphPlan hTi_meas.aemeasurable h2.aemeasurable] at h1
  simpa only [eNorm_sub_rev] using h1

private lemma integrable_norm_sub_rpow_of_isKantorovichOptimalTransportMap {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) {νbar μi : Measure E} {Ti : E → E}
    (hTi_meas : Measurable Ti)
    (hTi_opt : TauCeti.IsKantorovichOptimalTransportMap
      (fun z : E × E ↦ edist z.1 z.2 ^ p.toReal) νbar μi Ti)
    (hfin : TauCeti.wassersteinEDist p νbar μi ≠ ∞) :
    Integrable (fun y : E ↦ ‖y - Ti y‖ ^ p.toReal) νbar := by
  refine ⟨((measurable_id.sub hTi_meas).norm.pow_const p.toReal).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hcongr : (fun y : E ↦ ‖‖y - Ti y‖ ^ p.toReal‖ₑ) =
      fun y : E ↦ ‖y - Ti y‖ₑ ^ p.toReal := by
    ext y
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _), ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ENNReal.toReal_nonneg]
  rw [hcongr, lintegral_enorm_sub_rpow_eq hp0 hp_top hTi_meas hTi_opt]
  exact ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hfin

/-- **Lemma 2.2** of Krannich (`arXiv:2512.12555`):
Let `1 < p < ∞`, let `ν̄` be a `p`-Wasserstein barycenter of `μ₁, ..., μ_N`, and let `T^i` be
optimal transport maps pushing `ν̄` forward to `μ_i` at finite `p`-Wasserstein distance. Then
`∑_{i=1}^N ∇ c_p(T^i(y) - y) = 0` for `ν̄`-almost every `y`. -/
theorem sum_gradient_cost_transport_ae_eq_zero {N : ℕ} {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ∞) (μ : Fin N → Measure E)
    (νbar : Measure E) [IsProbabilityMeasure νbar]
    (hνbar : IsMinOn (fun ν ↦ ∑ i : Fin N, TauCeti.wassersteinEDist p ν (μ i) ^ p.toReal)
      {ν | IsProbabilityMeasure ν} νbar)
    (T : Fin N → E → E) (hT_meas : ∀ i, Measurable (T i))
    (hT_opt : ∀ i, TauCeti.IsKantorovichOptimalTransportMap
      (fun z : E × E ↦ edist z.1 z.2 ^ p.toReal) νbar (μ i) (T i))
    (hfin : ∀ i, TauCeti.wassersteinEDist p νbar (μ i) ≠ ∞) :
    ∀ᵐ y ∂νbar, ∑ i : Fin N, gradient (fun u : E ↦ ‖u‖ ^ p.toReal) (T i y - y) = 0 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hq : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal (by simp) hp_top).2 hp
  have hq0 : 0 < p.toReal := zero_lt_one.trans hq
  let q := p.toReal
  let g : E → E := fun y ↦ ∑ i : Fin N, gradient (fun u : E ↦ ‖u‖ ^ q) (y - T i y)
  classical
  let ξ : E → E := fun y ↦ if g y = 0 then 0 else (‖g y‖)⁻¹ • g y
  have hg_meas : Measurable g :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (TauCeti.measurable_gradient (fun u : E ↦ ‖u‖ ^ q)).comp (measurable_id.sub (hT_meas i))
  have hξ_meas : Measurable ξ :=
    Measurable.ite (measurableSet_eq_fun hg_meas measurable_const) measurable_const
      ((hg_meas.norm.inv).smul hg_meas)
  have hξ_bound (y : E) : ‖ξ y‖ ≤ 1 := by
    dsimp only [ξ]
    split_ifs with h
    · simp
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
  have hinner_g_ξ (y : E) : inner ℝ (g y) (ξ y) = ‖g y‖ := by
    dsimp only [ξ]
    split_ifs with h
    · simp [h]
    · rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 h), one_mul]
  have hint_u (i : Fin N) : Integrable (fun y : E ↦ ‖y - T i y‖ ^ q) νbar :=
    integrable_norm_sub_rpow_of_isKantorovichOptimalTransportMap hp0 hp_top (hT_meas i) (hT_opt i)
      (hfin i)
  have hint_dom (i : Fin N) : Integrable (fun y : E ↦ q * 2 ^ q * (‖y - T i y‖ ^ q + 1)) νbar :=
    ((hint_u i).add (integrable_const 1)).const_mul _
  have hint_perturbed (i : Fin N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
      Integrable (fun y : E ↦ ‖(y - T i y) - ε • ξ y‖ ^ q) νbar := by
    have hmeas : Measurable (fun y : E ↦ ‖(y - T i y) - ε • ξ y‖ ^ q) :=
      (((measurable_id.sub (hT_meas i)).sub (measurable_const.smul hξ_meas)).norm.pow_const q)
    refine ((hint_u i).add (integrable_const 1)).const_mul (2 ^ q) |>.mono'
      hmeas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    have hnorm_le : ‖(y - T i y) - ε • ξ y‖ ≤ ‖y - T i y‖ + 1 := by
      calc ‖(y - T i y) - ε • ξ y‖ ≤ ‖y - T i y‖ + ‖ε • ξ y‖ := norm_sub_le _ _
        _ = ‖y - T i y‖ + ε * ‖ξ y‖ := by rw [norm_smul, Real.norm_of_nonneg hε0.le]
        _ ≤ ‖y - T i y‖ + 1 * 1 := by gcongr; exact hξ_bound y
        _ = ‖y - T i y‖ + 1 := by ring
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
    exact (Real.rpow_le_rpow (norm_nonneg _) hnorm_le hq0.le).trans
      (add_one_rpow_le hq0.le (norm_nonneg _))
  have hineq : ∀ ε ∈ Ioc (0 : ℝ) 1, 0 ≤ ∑ i : Fin N,
      ∫ y, (‖(y - T i y) - ε • ξ y‖ ^ q - ‖y - T i y‖ ^ q) / ε ∂νbar := by
    intro ε ⟨hε0, hε1⟩
    let Sε : E → E := fun y ↦ y - ε • ξ y
    have hSε_meas : Measurable Sε := measurable_id.sub (measurable_const.smul hξ_meas)
    let νε : Measure E := νbar.map Sε
    have hνε_prob : IsProbabilityMeasure νε :=
      ⟨by rw [Measure.map_apply hSε_meas MeasurableSet.univ, preimage_univ]; exact measure_univ⟩
    have hW_upper (i : Fin N) :
        TauCeti.wassersteinEDist p νε (μ i) ^ q ≤
          ENNReal.ofReal (∫ y, ‖(y - T i y) - ε • ξ y‖ ^ q ∂νbar) := by
      have hπ : TauCeti.IsCoupling (νbar.map fun y ↦ (Sε y, T i y)) νε (μ i) :=
        TauCeti.isCoupling_map_prodMk_of_aemeasurable hSε_meas.aemeasurable
          (hT_meas i).aemeasurable rfl (hT_opt i).map_eq
      have hW_le := TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist hp0 hp_top hπ
      rw [lintegral_map (by fun_prop) (hSε_meas.prodMk (hT_meas i))] at hW_le
      have hsub_eq : (fun y : E ↦ edist (Sε y) (T i y) ^ q) =
          fun y : E ↦ ENNReal.ofReal (‖(y - T i y) - ε • ξ y‖ ^ q) := by
        ext y
        have hpt : Sε y - T i y = (y - T i y) - ε • ξ y := by dsimp only [Sε]; abel
        rw [eDist_eq_eNorm_sub, hpt, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
      rwa [hsub_eq, ← ofReal_integral_eq_lintegral_ofReal (hint_perturbed i hε0 hε1)
        (ae_of_all _ fun y ↦ Real.rpow_nonneg (norm_nonneg _) q)] at hW_le
    have hW_exact (i : Fin N) :
        TauCeti.wassersteinEDist p νbar (μ i) ^ q =
          ENNReal.ofReal (∫ y, ‖y - T i y‖ ^ q ∂νbar) := by
      rw [← lintegral_enorm_sub_rpow_eq hp0 hp_top (hT_meas i) (hT_opt i),
        ofReal_integral_eq_lintegral_ofReal (hint_u i)
          (ae_of_all _ fun y ↦ Real.rpow_nonneg (norm_nonneg _) q)]
      refine lintegral_congr fun y ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
    have hsum_real : ∑ i : Fin N, ∫ y, ‖y - T i y‖ ^ q ∂νbar ≤
        ∑ i : Fin N, ∫ y, ‖(y - T i y) - ε • ξ y‖ ^ q ∂νbar := by
      refine (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ ↦
        integral_nonneg fun y ↦ Real.rpow_nonneg (norm_nonneg _) q)).1 ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ integral_nonneg fun y ↦
          Real.rpow_nonneg (norm_nonneg _) q,
        ENNReal.ofReal_sum_of_nonneg fun i _ ↦ integral_nonneg fun y ↦
          Real.rpow_nonneg (norm_nonneg _) q]
      calc ∑ i : Fin N, ENNReal.ofReal (∫ y, ‖y - T i y‖ ^ q ∂νbar)
          = ∑ i : Fin N, TauCeti.wassersteinEDist p νbar (μ i) ^ q :=
            Finset.sum_congr rfl fun i _ ↦ (hW_exact i).symm
        _ ≤ ∑ i : Fin N, TauCeti.wassersteinEDist p νε (μ i) ^ q := isMinOn_iff.1 hνbar νε hνε_prob
        _ ≤ ∑ i : Fin N, ENNReal.ofReal (∫ y, ‖(y - T i y) - ε • ξ y‖ ^ q ∂νbar) :=
            Finset.sum_le_sum fun i _ ↦ hW_upper i
    have hdiff_nonneg : 0 ≤ ∑ i : Fin N,
        ∫ y, (‖(y - T i y) - ε • ξ y‖ ^ q - ‖y - T i y‖ ^ q) ∂νbar := by
      simp_rw [fun i ↦ integral_sub (hint_perturbed i hε0 hε1) (hint_u i), Finset.sum_sub_distrib]
      exact sub_nonneg.2 hsum_real
    have hdiv : ∑ i : Fin N, ∫ y, (‖(y - T i y) - ε • ξ y‖ ^ q - ‖y - T i y‖ ^ q) / ε ∂νbar =
        (∑ i : Fin N, ∫ y, (‖(y - T i y) - ε • ξ y‖ ^ q - ‖y - T i y‖ ^ q) ∂νbar) / ε := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ integral_div ε _
    rw [hdiv]
    exact div_nonneg hdiff_nonneg hε0.le
  have htend (i : Fin N) :
      Tendsto (fun ε : ℝ ↦ ∫ y, (‖(y - T i y) - ε • ξ y‖ ^ q - ‖y - T i y‖ ^ q) / ε ∂νbar)
        (𝓝[>] 0) (𝓝 (∫ y, -inner ℝ (gradient (fun w : E ↦ ‖w‖ ^ q) (y - T i y)) (ξ y) ∂νbar)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ q * 2 ^ q * (‖y - T i y‖ ^ q + 1)) ?_ ?_ (hint_dom i) ?_
    · refine Eventually.of_forall fun ε ↦ ?_
      have hm : Measurable (fun y : E ↦
          (‖(y - T i y) - ε • ξ y‖ ^ q - ‖y - T i y‖ ^ q) / ε) :=
        ((((measurable_id.sub (hT_meas i)).sub (measurable_const.smul hξ_meas)).norm.pow_const
          q).sub ((measurable_id.sub (hT_meas i)).norm.pow_const q)).div_const ε
      exact hm.aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
      refine ae_of_all _ fun y ↦ ?_
      rw [Real.norm_eq_abs]
      exact abs_slope_norm_sub_smul_rpow_le hq (y - T i y) (ξ y) (hξ_bound y) hε.1 hε.2
    · refine ae_of_all _ fun y ↦ ?_
      have hd := (hasDerivAt_iff_tendsto_slope_zero.1
        (hasDerivAt_norm_sub_smul_rpow hq (y - T i y) (ξ y) 0)).mono_left
        (nhdsWithin_mono 0 fun ε (hε : ε ∈ Ioi (0 : ℝ)) ↦ hε.ne')
      simpa [div_eq_inv_mul] using hd
  have htend_sum :
      Tendsto (fun ε : ℝ ↦
        ∑ i : Fin N, ∫ y, (‖(y - T i y) - ε • ξ y‖ ^ q - ‖y - T i y‖ ^ q) / ε ∂νbar)
        (𝓝[>] 0)
        (𝓝 (∑ i : Fin N,
          ∫ y, -inner ℝ (gradient (fun w : E ↦ ‖w‖ ^ q) (y - T i y)) (ξ y) ∂νbar)) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ htend i
  have hlim_nonneg : 0 ≤ ∑ i : Fin N,
      ∫ y, -inner ℝ (gradient (fun w : E ↦ ‖w‖ ^ q) (y - T i y)) (ξ y) ∂νbar :=
    ge_of_tendsto htend_sum
      (by filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε using hineq ε hε)
  have hint_inner (i : Fin N) :
      Integrable (fun y : E ↦ -inner ℝ (gradient (fun w : E ↦ ‖w‖ ^ q) (y - T i y)) (ξ y))
        νbar := by
    have hm : Measurable
        (fun y : E ↦ -inner ℝ (gradient (fun w : E ↦ ‖w‖ ^ q) (y - T i y)) (ξ y)) :=
      (continuous_inner.measurable.comp
        (((TauCeti.measurable_gradient (fun w : E ↦ ‖w‖ ^ q)).comp
          (measurable_id.sub (hT_meas i))).prodMk hξ_meas)).neg
    refine (hint_dom i).mono' hm.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_neg]
    calc |inner ℝ (gradient (fun w : E ↦ ‖w‖ ^ q) (y - T i y)) (ξ y)|
        ≤ ‖gradient (fun w : E ↦ ‖w‖ ^ q) (y - T i y)‖ * ‖ξ y‖ := abs_real_inner_le_norm _ _
      _ ≤ (q * 2 ^ q * (‖y - T i y‖ ^ q + 1)) * 1 :=
          mul_le_mul (norm_gradient_norm_rpow_le hq (le_add_of_le_of_nonneg le_rfl zero_le_one)
            (norm_nonneg _)) (hξ_bound y) (norm_nonneg _) (by positivity)
      _ = q * 2 ^ q * (‖y - T i y‖ ^ q + 1) := mul_one _
  have hpt_sum : (fun y : E ↦ ∑ i : Fin N,
      -inner ℝ (gradient (fun w : E ↦ ‖w‖ ^ q) (y - T i y)) (ξ y)) = fun y : E ↦ -‖g y‖ := by
    ext y
    rw [Finset.sum_neg_distrib, ← sum_inner, neg_inj]
    exact hinner_g_ξ y
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_inner i, hpt_sum, integral_neg,
    neg_nonneg] at hlim_nonneg
  have hint_norm_g : Integrable (fun y : E ↦ ‖g y‖) νbar := by
    have hneg : Integrable (fun y : E ↦ -‖g y‖) νbar := by
      rw [← hpt_sum]
      exact integrable_finsetSum Finset.univ fun i _ ↦ hint_inner i
    simpa using hneg.neg
  have hae_g_zero : ∀ᵐ y ∂νbar, ‖g y‖ = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun y ↦ norm_nonneg _) hint_norm_g).1
      (le_antisymm hlim_nonneg (integral_nonneg fun y ↦ norm_nonneg _))
  filter_upwards [hae_g_zero] with y hy
  have hflip (u : E) : gradient (fun w : E ↦ ‖w‖ ^ q) (-u) = -gradient (fun w : E ↦ ‖w‖ ^ q) u := by
    rw [gradient_norm_rpow hq (-u), gradient_norm_rpow hq u, norm_neg, smul_neg]
  have hneg_sum : -∑ i : Fin N, gradient (fun u : E ↦ ‖u‖ ^ q) (T i y - y) = 0 := by
    rw [← Finset.sum_neg_distrib]
    refine Eq.trans ?_ (norm_eq_zero.1 hy)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hflip (T i y - y), neg_sub]
  exact neg_eq_zero.1 hneg_sum

private lemma isMinOn_of_dynamicalMMOTCost_sq_optimizer {N : ℕ} (μ : Fin N → Measure E)
    [∀ i, IsProbabilityMeasure (μ i)] (νbar : Measure E) [IsProbabilityMeasure νbar]
    (ρbar : Fin N → ℝ → FiniteMeasure E) (vbar : Fin N → ℝ → E → E)
    (hce : ∀ i, TauCeti.IsContinuityEquation (fun t ↦ (ρbar i t : Measure E)) (vbar i) 0 1)
    (hcont : ∀ i, ContinuousOn (ρbar i) (Icc 0 1))
    (hinit : ∀ i, (ρbar i 0 : Measure E) = νbar)
    (hend : ∀ i, (ρbar i 1 : Measure E) = μ i)
    (hact : (∑ i : Fin N, ∫⁻ t in Ioo 0 1, ∫⁻ x,
      ‖vbar i t x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(ρbar i t : Measure E)) = dynamicalMMOTCost 2 μ) :
    IsMinOn (fun ν ↦ ∑ i : Fin N, TauCeti.wassersteinEDist 2 ν (μ i) ^ (2 : ℝ≥0∞).toReal)
      {ν | IsProbabilityMeasure ν} νbar := by
  refine isMinOn_iff.2 fun ν hν ↦ ?_
  calc ∑ i : Fin N, TauCeti.wassersteinEDist 2 νbar (μ i) ^ (2 : ℝ≥0∞).toReal
      = ∑ i : Fin N, TauCeti.wassersteinEDist 2 (ρbar i 0 : Measure E) (ρbar i 1 : Measure E) ^
          (2 : ℝ≥0∞).toReal := by simp only [hinit, hend]
    _ ≤ ∑ i : Fin N, ∫⁻ t in Ioo 0 1, ∫⁻ x,
          ‖vbar i t x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(ρbar i t : Measure E) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        let _ : IsProbabilityMeasure (ρbar i 0 : Measure E) := (hinit i).symm ▸ inferInstance
        simpa using
          (hce i).wassersteinEDist_rpow_le (p := 2) (hcont i) zero_le_one (by norm_num) (by simp)
    _ = dynamicalMMOTCost 2 μ := hact
    _ = wassersteinBarycenterCost 2 μ :=
        (wassersteinBarycenterCost_eq_dynamicalMMOTCost (by norm_num) (by simp) μ).symm
    _ ≤ ∑ i : Fin N, TauCeti.wassersteinEDist 2 ν (μ i) ^ (2 : ℝ≥0∞).toReal := by
        rw [wassersteinBarycenterCost_def]
        exact iInf₂_le ν hν

/-- At `p = 2`, the transport displacements `T^i(y) - y` from the `2`-barycenter sum to zero
`ν̄`-almost everywhere (Corollary 2.3). -/
theorem sum_transport_displacement_ae_eq_zero {N : ℕ} (μ : Fin N → Measure E)
    (νbar : Measure E) [IsProbabilityMeasure νbar]
    (hνbar : IsMinOn
      (fun ν ↦ ∑ i : Fin N, TauCeti.wassersteinEDist 2 ν (μ i) ^ (2 : ℝ≥0∞).toReal)
      {ν | IsProbabilityMeasure ν} νbar)
    (T : Fin N → E → E) (hT_meas : ∀ i, Measurable (T i))
    (hT_opt : ∀ i, TauCeti.IsKantorovichOptimalTransportMap
      (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal) νbar (μ i) (T i))
    (hfin : ∀ i, TauCeti.wassersteinEDist 2 νbar (μ i) ≠ ∞) :
    ∀ᵐ y ∂νbar, ∑ i : Fin N, (T i y - y) = 0 := by
  have hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hptop : (2 : ℝ≥0∞) ≠ ∞ := by simp
  have hgrad := sum_gradient_cost_transport_ae_eq_zero hp1 hptop μ νbar hνbar T hT_meas hT_opt hfin
  filter_upwards [hgrad] with y hy
  rw [ENNReal.toReal_ofNat] at hy
  rw [Finset.sum_congr rfl fun i _ ↦ gradient_norm_sq (T i y - y), ← Finset.smul_sum] at hy
  exact (smul_eq_zero.1 hy).resolve_left (by norm_num)

/-- **Corollary 2.3 (`\label{velocitycor}`, velocity equilibrium)** of Krannich
(`arXiv:2512.12555`): for `p = 2` and an optimizer `(ρ̄, v̄)` of `dynamicalMMOTCost 2 μ` with
initial marginal `ν̄` and `v̄^i_0(y) = T^i(y) - y` (`ν̄`-a.e.), the initial velocities sum to zero
`ν̄`-almost everywhere: `∑_{i=1}^N v̄^i_0(y) = 0`. -/
theorem sum_initial_velocity_ae_eq_zero {N : ℕ} (μ : Fin N → Measure E)
    [∀ i, IsProbabilityMeasure (μ i)]
    (νbar : Measure E) [IsProbabilityMeasure νbar]
    (T : Fin N → E → E) (hT_meas : ∀ i, Measurable (T i))
    (hT_opt : ∀ i, TauCeti.IsKantorovichOptimalTransportMap
      (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal) νbar (μ i) (T i))
    (hfin : ∀ i, TauCeti.wassersteinEDist 2 νbar (μ i) ≠ ∞)
    (ρbar : Fin N → ℝ → FiniteMeasure E) (vbar : Fin N → ℝ → E → E)
    (hce : ∀ i, TauCeti.IsContinuityEquation (fun t ↦ (ρbar i t : Measure E)) (vbar i) 0 1)
    (hcont : ∀ i, ContinuousOn (ρbar i) (Icc 0 1))
    (hinit : ∀ i, (ρbar i 0 : Measure E) = νbar)
    (hend : ∀ i, (ρbar i 1 : Measure E) = μ i)
    (hact : (∑ i : Fin N, ∫⁻ t in Ioo 0 1, ∫⁻ x,
      ‖vbar i t x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(ρbar i t : Measure E)) = dynamicalMMOTCost 2 μ)
    (hv0 : ∀ i, ∀ᵐ y ∂νbar, vbar i 0 y = T i y - y) :
    ∀ᵐ y ∂νbar, ∑ i : Fin N, vbar i 0 y = 0 := by
  have hνbar := isMinOn_of_dynamicalMMOTCost_sq_optimizer μ νbar ρbar vbar hce hcont hinit hend hact
  have hdisp := sum_transport_displacement_ae_eq_zero μ νbar hνbar T hT_meas hT_opt hfin
  have hv0_all : ∀ᵐ y ∂νbar, ∀ i : Fin N, vbar i 0 y = T i y - y := ae_all_iff.2 hv0
  filter_upwards [hdisp, hv0_all] with y hy hy_v
  rw [Finset.sum_congr rfl fun i _ ↦ hy_v i, hy]

/-- **Corollary 2.3 (`\label{velocitycor}`, momentum equilibrium)** of Krannich
(`arXiv:2512.12555`): for `p = 2`, an optimizer `(ρ̄, v̄)` of `dynamicalMMOTCost 2 μ`, and any
initial scalar density `ρ₀ : E → ℝ`, the initial momenta `m̄^i_0(y) = ρ₀(y) • v̄^i_0(y)` sum to
zero `ν̄`-almost everywhere: `∑_{i=1}^N m̄^i_0(y) = 0`. -/
theorem sum_initial_momentum_ae_eq_zero {N : ℕ} (μ : Fin N → Measure E)
    [∀ i, IsProbabilityMeasure (μ i)]
    (νbar : Measure E) [IsProbabilityMeasure νbar]
    (T : Fin N → E → E) (hT_meas : ∀ i, Measurable (T i))
    (hT_opt : ∀ i, TauCeti.IsKantorovichOptimalTransportMap
      (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal) νbar (μ i) (T i))
    (hfin : ∀ i, TauCeti.wassersteinEDist 2 νbar (μ i) ≠ ∞)
    (ρbar : Fin N → ℝ → FiniteMeasure E) (vbar : Fin N → ℝ → E → E)
    (hce : ∀ i, TauCeti.IsContinuityEquation (fun t ↦ (ρbar i t : Measure E)) (vbar i) 0 1)
    (hcont : ∀ i, ContinuousOn (ρbar i) (Icc 0 1))
    (hinit : ∀ i, (ρbar i 0 : Measure E) = νbar)
    (hend : ∀ i, (ρbar i 1 : Measure E) = μ i)
    (hact : (∑ i : Fin N, ∫⁻ t in Ioo 0 1, ∫⁻ x,
      ‖vbar i t x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(ρbar i t : Measure E)) = dynamicalMMOTCost 2 μ)
    (hv0 : ∀ i, ∀ᵐ y ∂νbar, vbar i 0 y = T i y - y)
    (ρ₀ : E → ℝ) :
    ∀ᵐ y ∂νbar, ∑ i : Fin N, ρ₀ y • vbar i 0 y = 0 := by
  have hvel := sum_initial_velocity_ae_eq_zero μ νbar T hT_meas hT_opt hfin ρbar vbar
    hce hcont hinit hend hact hv0
  filter_upwards [hvel] with y hy
  rw [← Finset.smul_sum, hy, smul_zero]

/-- End-to-end quadratic dynamical minimizer equilibrium: combining
`exists_minimizer_dynamicalMMOTCost` (`p = 2`) with Corollary 2.3 constructs a dynamical optimizer
`(ρ̄, v̄)` for `dynamicalMMOTCost 2 μ` whose initial velocities and initial momenta sum to zero
`ν̄`-almost everywhere. -/
theorem exists_minimizer_dynamicalMMOTCost_sq_initial_equilibrium {N : ℕ}
    (μ : Fin N → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    (νbar : Measure E) [IsProbabilityMeasure νbar]
    (hνbar : IsMinOn
      (fun ν ↦ ∑ i : Fin N, TauCeti.wassersteinEDist 2 ν (μ i) ^ (2 : ℝ≥0∞).toReal)
      {ν | IsProbabilityMeasure ν} νbar)
    (T : Fin N → E → E) (hT_meas : ∀ i, Measurable (T i))
    (hT_opt : ∀ i, TauCeti.IsKantorovichOptimalTransportMap
      (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal) νbar (μ i) (T i))
    (hfin : ∀ i, TauCeti.wassersteinEDist 2 νbar (μ i) ≠ ∞) :
    ∃ vbar : Fin N → ℝ → E → E,
      (∀ i, TauCeti.IsContinuityEquation
        (fun t ↦ (displacementMeasureCurve νbar (hT_meas i) t : Measure E)) (vbar i) 0 1) ∧
      (∀ i, ContinuousOn (displacementMeasureCurve νbar (hT_meas i)) (Icc 0 1)) ∧
      (∀ i, (displacementMeasureCurve νbar (hT_meas i) 0 : Measure E) = νbar) ∧
      (∀ i, (displacementMeasureCurve νbar (hT_meas i) 1 : Measure E) = μ i) ∧
      (∀ i, ∀ᵐ t, t ∈ Ioo (0 : ℝ) 1 → ∀ᵐ y ∂νbar,
        vbar i t (displacementInterp (T i) t y) = T i y - y) ∧
      (∀ i, ∀ᵐ y ∂νbar, vbar i 0 y = T i y - y) ∧
      (∑ i : Fin N, ∫⁻ t in Ioo 0 1, ∫⁻ x, ‖vbar i t x‖ₑ ^ (2 : ℝ≥0∞).toReal
        ∂(displacementMeasureCurve νbar (hT_meas i) t : Measure E)) = dynamicalMMOTCost 2 μ ∧
      (∀ᵐ y ∂νbar, ∑ i : Fin N, vbar i 0 y = 0) ∧
      (∀ ρ₀ : E → ℝ, ∀ᵐ y ∂νbar, ∑ i : Fin N, ρ₀ y • vbar i 0 y = 0) := by
  obtain ⟨vbar, hce, hcont, _, hend, hae_t, hv0, hact⟩ :=
    exists_minimizer_dynamicalMMOTCost (by norm_num) (by simp) μ νbar hνbar T hT_meas hT_opt hfin
  have hinit (i : Fin N) : (displacementMeasureCurve νbar (hT_meas i) 0 : Measure E) = νbar := by
    rw [coe_displacementMeasureCurve]
    have h0 : displacementInterp (T i) 0 = id :=
      funext fun y ↦ displacementInterp_zero (T i) y
    rw [h0, Measure.map_id]
  have hvel := sum_initial_velocity_ae_eq_zero μ νbar T hT_meas hT_opt hfin
    (fun i t ↦ displacementMeasureCurve νbar (hT_meas i) t) vbar hce hcont hinit hend hact hv0
  have hmom (ρ₀ : E → ℝ) := sum_initial_momentum_ae_eq_zero μ νbar T hT_meas hT_opt hfin
    (fun i t ↦ displacementMeasureCurve νbar (hT_meas i) t) vbar hce hcont hinit hend hact hv0 ρ₀
  exact ⟨vbar, hce, hcont, hinit, hend, hae_t, hv0, hact, hvel, hmom⟩

end VelocityEquilibrium

end Papers.arxiv_2512_12555

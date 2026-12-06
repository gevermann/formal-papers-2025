module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Yuehaw Khoo, Lexing Ying, "On a
   spherically lifted spin model at finite temperature", arXiv:2506.02220v1,
   https://arxiv.org/abs/2506.02220v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02220.Model

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Radial Shell Limits onto the Unit Sphere and Dirac Delta

This module establishes Proposition 2.2 of the paper: the radial-shell limit representation of
spherical surface measure on $\mathbb{S}^{n-1}$ for functions continuous on $B(0, 2)$ and the
one-dimensional quadratic-perturbation Dirac delta shell limits at $x = 1$ for functions continuous
on $(1 - \varepsilon, 1 + \varepsilon)$.

## Main declarations

- `tendsto_one_div_mul_integral_indicator_norm_Icc`: radial shell limit onto the unit sphere
  $\mathbb{S}^{n-1}$ for functions continuous on `Metric.ball 0 2` (Proposition 2.2, first
  identity).
- `tendsto_one_div_mul_integral_indicator_Icc_quad_univ`: quadratic-perturbation shell limit over
  all of $\mathbb{R}$ for globally continuous functions (Proposition 2.2, second identity).
- `tendsto_one_div_mul_integral_indicator_Icc_quad`: quadratic-perturbation shell limit on
  $(1 - \min(t, \varepsilon), 1 + \min(t, \varepsilon))$ at $x = 1$ for functions continuous on
  `Ioo (1 - ε) (1 + ε)`.
- `tendsto_one_div_mul_integral_indicator_Icc_quad_Ioo`: quadratic-perturbation shell limit on
  $(1 - \varepsilon, 1 + \varepsilon)$ at $x = 1$ for functions continuous on
  `Ioo (1 - ε) (1 + ε)`.

## Source correspondence

- `main.tex` (Proposition 2.2, Equations (8)-(9), lines 189-208):
  `tendsto_one_div_mul_integral_indicator_norm_Icc`,
  `tendsto_one_div_mul_integral_indicator_Icc_quad_univ`,
  `tendsto_one_div_mul_integral_indicator_Icc_quad`,
  `tendsto_one_div_mul_integral_indicator_Icc_quad_Ioo`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2506_02220

/-! ### Proposition 2.2: Radial Shell Limits onto the Unit Sphere and Dirac Delta -/

/-- Helper: average of a function continuous on `[a, b₀]` (`a < 1 < b₀`) over `(1, 1 + t]`
converges to `g 1` as `t → 0⁺`. -/
private theorem tendsto_one_div_mul_setIntegral_Ioc_one_add
    {a b₀ : ℝ} (ha : a < 1) (hb₀ : 1 < b₀)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b₀)) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ r in Ioc (1 : ℝ) (1 + t), g r)
      (nhdsWithin 0 (Ioi 0)) (nhds (g 1)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hg1 : ContinuousAt g 1 := hg.continuousAt (Icc_mem_nhds ha hb₀)
  have hev := Metric.tendsto_nhds.mp hg1.tendsto (ε / 2) (half_pos hε)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  refine ⟨min δ (b₀ - 1), lt_min hδ_pos (sub_pos.mpr hb₀), fun {t} ht_mem ht_dist ↦ ?_⟩
  have ht_pos : 0 < t := ht_mem
  have ht_lt_min : t < min δ (b₀ - 1) := by
    simpa [Real.dist_eq, abs_of_pos ht_pos] using ht_dist
  have ht_lt_δ : t < δ := lt_of_lt_of_le ht_lt_min (min_le_left _ _)
  have ht_le_b : t ≤ b₀ - 1 := (lt_of_lt_of_le ht_lt_min (min_le_right _ _)).le
  have hsub : Icc (1 : ℝ) (1 + t) ⊆ Icc a b₀ :=
    fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hg_sub : ContinuousOn g (Icc 1 (1 + t)) := hg.mono hsub
  have hint_g : IntegrableOn g (Ioc (1 : ℝ) (1 + t)) :=
    hg_sub.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_c : IntegrableOn (fun _ : ℝ ↦ g 1) (Ioc (1 : ℝ) (1 + t)) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hmeas_Ioc : volume (Ioc (1 : ℝ) (1 + t)) = ENNReal.ofReal t := by
    rw [Real.volume_Ioc, add_sub_cancel_left]
  have hreal_Ioc : volume.real (Ioc (1 : ℝ) (1 + t)) = t := by
    simp [Measure.real, hmeas_Ioc, ENNReal.toReal_ofReal ht_pos.le]
  have hbound : ∀ r ∈ Ioc (1 : ℝ) (1 + t), ‖g r - g 1‖ ≤ ε / 2 := by
    intro r hr
    have hr_dist : dist r 1 < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr.1)]
      linarith [hr.2]
    exact (hδ hr_dist).le
  have hdiff : t⁻¹ * (∫ r in Ioc (1 : ℝ) (1 + t), g r) - g 1 =
      t⁻¹ * ∫ r in Ioc (1 : ℝ) (1 + t), (g r - g 1) := by
    rw [integral_sub hint_g hint_c, setIntegral_const, smul_eq_mul, hreal_Ioc, mul_sub,
      inv_mul_cancel_left₀ ht_pos.ne']
  rw [Real.dist_eq, ← Real.norm_eq_abs, hdiff, norm_mul,
    Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
  have hint_norm : ‖∫ r in Ioc (1 : ℝ) (1 + t), (g r - g 1)‖ ≤ (ε / 2) * t := by
    calc
      ‖∫ r in Ioc (1 : ℝ) (1 + t), (g r - g 1)‖
        ≤ (ε / 2) * volume.real (Ioc (1 : ℝ) (1 + t)) :=
          norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top hbound
      _ = (ε / 2) * t := by rw [hreal_Ioc]
  calc
    t⁻¹ * ‖∫ r in Ioc (1 : ℝ) (1 + t), (g r - g 1)‖
      ≤ t⁻¹ * ((ε / 2) * t) := by gcongr
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- Radial shell limit onto the unit sphere `𝕊^{n-1}` (Proposition 2.2, first identity):
for `n ≥ 1` and `q : EuclideanSpace ℝ (Fin n) → ℝ` continuous on `Metric.ball 0 2`,
`t⁻¹ * ∫ x, {x | ‖x‖ ∈ [1, 1 + t]}.indicator q x` converges as `t → 0⁺` to
`MvPolynomial.sphereSurfaceArea n *
  ∫ θ : sphere 0 1, q θ ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))`.
-/
theorem tendsto_one_div_mul_integral_indicator_norm_Icc (n : ℕ) [NeZero n]
    {q : EuclideanSpace ℝ (Fin n) → ℝ} (hq : ContinuousOn q (Metric.ball 0 2)) :
    Tendsto
      (fun t : ℝ ↦
        t⁻¹ * ∫ x : EuclideanSpace ℝ (Fin n),
          {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ∈ Icc (1 : ℝ) (1 + t)}.indicator q x)
      (nhdsWithin 0 (Ioi 0))
      (nhds (MvPolynomial.sphereSurfaceArea n *
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          q θ ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let g : ℝ → ℝ := fun r ↦
    r ^ (Module.finrank ℝ E - 1) *
      ∫ u : sphere (0 : E) 1, q (r • (u : E)) ∂(volume : Measure E).toSphere
  have hcb_sub : closedBall (0 : E) (3 / 2) ⊆ ball (0 : E) 2 :=
    closedBall_subset_ball (by norm_num)
  have hg_cont : ContinuousOn g (Icc 0 (3 / 2)) := by
    refine ContinuousOn.mul (continuous_pow _).continuousOn ?_
    exact ContinuousOn.integral_toSphere_smul (hq.mono hcb_sub)
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ r in Ioc (1 : ℝ) (1 + t), g r)
      (nhdsWithin 0 (Ioi 0)) (nhds (g 1)) :=
    tendsto_one_div_mul_setIntegral_Ioc_one_add (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 3 / 2) hg_cont
  have hg1 : g 1 = MvPolynomial.sphereSurfaceArea n *
      ∫ θ : sphere (0 : E) 1, q θ ∂TauCeti.Probability.uniformSphereMeasure E := by
    have hmeas_eq : (volume : Measure E).toSphere =
        ENNReal.ofReal (MvPolynomial.sphereSurfaceArea n) •
          TauCeti.Probability.uniformSphereMeasure E :=
      MvPolynomial.toSphere_eq_smul_uniformSphereMeasure (NeZero.pos n)
    simp only [g, one_pow, one_mul, one_smul, hmeas_eq, integral_smul_measure,
      ENNReal.toReal_ofReal (MvPolynomial.sphereSurfaceArea_pos (NeZero.pos n)).le,
      smul_eq_mul]
  rw [← hg1]
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
  have ht_pos : 0 < t := ht.1
  have ht_lt : t < 1 / 2 := ht.2
  congr 1
  have hset_meas : MeasurableSet {x : E | ‖x‖ ∈ Icc (1 : ℝ) (1 + t)} :=
    measurableSet_Icc.preimage continuous_norm.measurable
  have hsub_ball : {x : E | ‖x‖ ∈ Icc (1 : ℝ) (1 + t)} ⊆ closedBall (0 : E) (1 + t) := by
    intro x hx
    simpa [Metric.mem_closedBall] using hx.2
  have hcb_sub2 : closedBall (0 : E) (1 + t) ⊆ ball (0 : E) 2 :=
    closedBall_subset_ball (by linarith [ht_lt])
  have hset_closed : IsClosed {x : E | ‖x‖ ∈ Icc (1 : ℝ) (1 + t)} :=
    isClosed_Icc.preimage continuous_norm
  have hset_comp : IsCompact {x : E | ‖x‖ ∈ Icc (1 : ℝ) (1 + t)} :=
    (isCompact_closedBall (0 : E) (1 + t)).of_isClosed_subset hset_closed hsub_ball
  have hint : Integrable ({x : E | ‖x‖ ∈ Icc (1 : ℝ) (1 + t)}.indicator q) volume :=
    ((hq.mono (hsub_ball.trans hcb_sub2)).integrableOn_compact hset_comp).integrable_indicator
      hset_meas
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint]
  have hradial : ∀ r ∈ Ioi (0 : ℝ),
      r ^ (Module.finrank ℝ E - 1) •
        ∫ u : sphere (0 : E) 1,
          ({x : E | ‖x‖ ∈ Icc (1 : ℝ) (1 + t)}.indicator q) (r • (u : E))
          ∂(volume : Measure E).toSphere =
      (Icc (1 : ℝ) (1 + t)).indicator g r := by
    intro r (hr : 0 < r)
    have hnorm : ∀ u : sphere (0 : E) 1, ‖r • (u : E)‖ = r := by
      intro u
      have hu : ‖(u : E)‖ = 1 := by simp
      rw [norm_smul, Real.norm_of_nonneg hr.le, hu, mul_one]
    by_cases hr_mem : r ∈ Icc (1 : ℝ) (1 + t)
    · rw [indicator_of_mem hr_mem]
      simp only [g, smul_eq_mul]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      have hmem : r • (u : E) ∈ {x : E | ‖x‖ ∈ Icc (1 : ℝ) (1 + t)} := by
        simpa [hnorm u] using hr_mem
      exact indicator_of_mem hmem q
    · rw [indicator_of_notMem hr_mem]
      have hzero : ∫ u : sphere (0 : E) 1,
          ({x : E | ‖x‖ ∈ Icc (1 : ℝ) (1 + t)}.indicator q) (r • (u : E))
          ∂(volume : Measure E).toSphere = 0 := by
        have hfun : ∀ u : sphere (0 : E) 1,
            ({x : E | ‖x‖ ∈ Icc (1 : ℝ) (1 + t)}.indicator q) (r • (u : E)) = 0 := by
          intro u
          have hnmem : r • (u : E) ∉ {x : E | ‖x‖ ∈ Icc (1 : ℝ) (1 + t)} := by
            simpa [hnorm u] using hr_mem
          exact indicator_of_notMem hnmem q
        simp_rw [hfun]
        exact integral_zero _ _
      rw [hzero, smul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hradial,
    setIntegral_indicator measurableSet_Icc,
    inter_eq_right.mpr
      (fun r (hr : r ∈ Icc (1 : ℝ) (1 + t)) ↦ lt_of_lt_of_le zero_lt_one hr.1),
    integral_Icc_eq_integral_Ioc]

/-- Quadratic-perturbation shell limit integrated over all of `ℝ` (Proposition 2.2, second
identity): for `c > 0` and continuous `b : ℝ → ℝ`,
`t⁻¹ * ∫ x : ℝ, (Icc 1 (1 + t + c * t ^ 2)).indicator b x` converges to `b 1` as `t → 0⁺`.
-/
theorem tendsto_one_div_mul_integral_indicator_Icc_quad_univ
    {c : ℝ} (hc : 0 < c) {b : ℝ → ℝ} (hb : Continuous b) :
    Tendsto
      (fun t : ℝ ↦ t⁻¹ * ∫ x : ℝ, (Icc (1 : ℝ) (1 + t + c * t ^ 2)).indicator b x)
      (nhdsWithin 0 (Ioi 0))
      (nhds (b 1)) := by
  let φ : ℝ → ℝ := fun t ↦ t + c * t ^ 2
  have hφ_tendsto : Tendsto φ (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous φ := by fun_prop
      simpa [φ] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      change 0 < t + c * t ^ 2
      positivity
  have h1 : Tendsto (fun t : ℝ ↦ 1 + c * t) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have hcont : Continuous (fun t : ℝ ↦ 1 + c * t) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 := (tendsto_one_div_mul_setIntegral_Ioc_one_add zero_lt_one one_lt_two
    hb.continuousOn).comp hφ_tendsto
  simpa using (h1.mul h2).congr' (by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hφ_pos : 0 < φ t := by
      change 0 < t + c * t ^ 2
      positivity
    have halg : t⁻¹ = (1 + c * t) * (φ t)⁻¹ := by
      dsimp [φ]
      field_simp
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc, Function.comp_apply,
      halg, mul_assoc, show (1 : ℝ) + φ t = 1 + t + c * t ^ 2 by dsimp [φ]; ring])

/-- Quadratic-perturbation shell limit on `(1 - min t ε, 1 + min t ε)` at `x = 1`
(Proposition 2.2, second identity): for `ε > 0`, `c > 0`, and `b : ℝ → ℝ` continuous on
`Ioo (1 - ε) (1 + ε)`, `t⁻¹ * ∫ x in Ioo (1 - min t ε) (1 + min t ε),
(Icc 1 (1 + t + c * t ^ 2)).indicator b x` converges to `b 1` as `t → 0⁺`. -/
theorem tendsto_one_div_mul_integral_indicator_Icc_quad
    {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) {b : ℝ → ℝ}
    (hb : ContinuousOn b (Ioo (1 - ε) (1 + ε))) :
    Tendsto
      (fun t : ℝ ↦
        t⁻¹ * ∫ x in Ioo (1 - min t ε) (1 + min t ε),
          (Icc (1 : ℝ) (1 + t + c * t ^ 2)).indicator b x)
      (nhdsWithin 0 (Ioi 0))
      (nhds (b 1)) := by
  have hsub : Icc (1 - ε / 2) (1 + ε / 2) ⊆ Ioo (1 - ε) (1 + ε) :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine (tendsto_one_div_mul_setIntegral_Ioc_one_add (by linarith : 1 - ε / 2 < 1)
    (by linarith : 1 < 1 + ε / 2) (hb.mono hsub)).congr' ?_
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), t ∈ Ioo 0 ε := Ioo_mem_nhdsGT hε
  filter_upwards [hev] with t ht
  have ht_pos : 0 < t := ht.1
  have ht_lt : t < ε := ht.2
  have hmin : min t ε = t := min_eq_left ht_lt.le
  rw [hmin, setIntegral_indicator measurableSet_Icc]
  have hinter : Ioo (1 - t) (1 + t) ∩ Icc (1 : ℝ) (1 + t + c * t ^ 2) = Ico 1 (1 + t) := by
    ext x
    simp only [mem_inter_iff, mem_Ioo, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨⟨_, hx2⟩, hx3, _⟩
      exact ⟨hx3, hx2⟩
    · rintro ⟨hx1, hx2⟩
      have hquad : 0 < c * t ^ 2 := by positivity
      exact ⟨⟨by linarith, hx2⟩, hx1, by linarith⟩
  rw [hinter, integral_Ico_eq_integral_Ioc]

/-- Variant of the quadratic-perturbation shell limit on `(1 - ε, 1 + ε)` at `x = 1`:
for `ε > 0`, `c > 0`, and `b : ℝ → ℝ` continuous on `Ioo (1 - ε) (1 + ε)`,
`t⁻¹ * ∫ x in Ioo (1 - ε) (1 + ε), (Icc 1 (1 + t + c * t ^ 2)).indicator b x`
converges to `b 1` as `t → 0⁺`. -/
theorem tendsto_one_div_mul_integral_indicator_Icc_quad_Ioo
    {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) {b : ℝ → ℝ}
    (hb : ContinuousOn b (Ioo (1 - ε) (1 + ε))) :
    Tendsto
      (fun t : ℝ ↦
        t⁻¹ * ∫ x in Ioo (1 - ε) (1 + ε),
          (Icc (1 : ℝ) (1 + t + c * t ^ 2)).indicator b x)
      (nhdsWithin 0 (Ioi 0))
      (nhds (b 1)) := by
  let φ : ℝ → ℝ := fun t ↦ t + c * t ^ 2
  have hφ_tendsto : Tendsto φ (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous φ := by fun_prop
      simpa [φ] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      change 0 < t + c * t ^ 2
      positivity
  have h1 : Tendsto (fun t : ℝ ↦ 1 + c * t) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have hcont : Continuous (fun t : ℝ ↦ 1 + c * t) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsub : Icc (1 - ε / 2) (1 + ε / 2) ⊆ Ioo (1 - ε) (1 + ε) :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h2 := (tendsto_one_div_mul_setIntegral_Ioc_one_add (by linarith : 1 - ε / 2 < 1)
    (by linarith : 1 < 1 + ε / 2) (hb.mono hsub)).comp hφ_tendsto
  have hcont : Continuous (fun t : ℝ ↦ t + c * t ^ 2) := by fun_prop
  have hpre : {t : ℝ | t + c * t ^ 2 < ε} ∈ nhds (0 : ℝ) :=
    (isOpen_lt hcont continuous_const).mem_nhds (by simpa using hε)
  simpa using (h1.mul h2).congr' (by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hpre] with t (ht : 0 < t)
      (ht_eps : t + c * t ^ 2 < ε)
    have hφ_pos : 0 < φ t := by
      change 0 < t + c * t ^ 2
      positivity
    have halg : t⁻¹ = (1 + c * t) * (φ t)⁻¹ := by
      dsimp [φ]
      field_simp
    have hinter : Ioo (1 - ε) (1 + ε) ∩ Icc (1 : ℝ) (1 + t + c * t ^ 2) =
        Icc (1 : ℝ) (1 + t + c * t ^ 2) :=
      inter_eq_right.mpr fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [setIntegral_indicator measurableSet_Icc, hinter, integral_Icc_eq_integral_Ioc,
      Function.comp_apply, halg, mul_assoc,
      show (1 : ℝ) + φ t = 1 + t + c * t ^ 2 by dsimp [φ]; ring])

end Papers.arxiv_2506_02220

end

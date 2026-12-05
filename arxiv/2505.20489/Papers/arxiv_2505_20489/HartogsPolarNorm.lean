module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke D. Edholm, Vikram T. Mathew,
   "Arithmetic properties and zeros of the Bergman kernel on a class of quotient domains",
   arXiv:2505.20489, https://arxiv.org/abs/2505.20489, DOI:
   https://doi.org/10.1007/s00209-026-04059-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.BoundedSymmetricDomain.BergmanKernel
public import PaperLib.Geometry.BoundedSymmetricDomain.ReinhardtBasis
public import Papers.arxiv_2505_20489.HartogsTriangle

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Polar $L^2$-Norms, $L^2$-Allowable Indices, and the $\{s = 0\}$ Kernel on $\mathbb{H}_\gamma$

This module computes the exact set of $L^2$-allowable Laurent multi-indices and the exact
polar-coordinate $L^2$-norms of Bergman monomials on every generalized Hartogs triangle
$\mathbb{H}_\gamma$ ($\gamma > 0$), and derives the exact Bergman kernel formula on the variety
$\{s = 0\}$ together with counterexamples documenting the $0 < \gamma < 1$ scope of Section 1.3
of Luke D. Edholm and Vikram T. Mathew, *Arithmetic properties and zeros of the Bergman kernel on
a class of quotient domains* (`main.tex`, `arXiv:2505.20489`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_20489.lintegral_norm_sq_laurentMonomial_hartogsTriangle`: exact polar
  Lebesgue integral of $|z^\alpha|^2$ on $\mathbb{H}_\gamma$ for $\alpha_0 \ge 0$ (finite iff
  $\alpha_1 + 1 + (\alpha_0 + 1)/\gamma > 0$, else $\infty$).
* `mem_l2Allowable_hartogsTriangle_iff`: exact characterization
  $\alpha \in \mathcal{S}_2(\mathbb{H}_\gamma) \iff \alpha_0 \ge 0 \wedge
  \alpha_1 + 1 + (\alpha_0 + 1)/\gamma > 0$.
* `norm_sq_bergmanMonomial_hartogsTriangle`: exact monomial norm formula
  $\|e_\alpha\|_{L^2(\mathbb{H}_\gamma)}^2 =
  \pi^2 / ((\alpha_0 + 1)(\alpha_1 + 1 + (\alpha_0 + 1)/\gamma))$.
* `bergmanKernel_hartogsTriangle_s_zero`: exact closed-form Bergman kernel on $\{s = 0\}$ valid
  for all $\gamma > 0$ with $d = \lceil 1/\gamma \rceil - 1$.
* `bergmanKernel_hartogsTriangle_s_zero_of_one_le`: specialization for $\gamma \ge 1$ ($d = 0$).
* `exists_bergmanKernel_hartogsTriangle_s_zero_eq_zero`: zeros on $\{s = 0\}$ for $\gamma > 2$.
* `bergmanKernel_hartogsTriangle_s_zero_ne_zero`: nonvanishing on $\{s = 0\}$ for
  $1 \le \gamma \le 2$.
* `s_zero_formula_counterexample_half`: counterexample at $\gamma = 1/2$,
  $z_2 = w_2 = 1/2$ showing the $\gamma \ge 1$ formula does not extend to $\gamma < 1$.
* `s_zero_nonvanishing_counterexample_three_quarters`: counterexample at $\gamma = 3/4$,
  $z = (0, 1/\sqrt{2})$, $w = (0, -1/\sqrt{2})$ exhibiting a zero on $\{s = 0\}$ for
  $\gamma \in (0, 2]$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2505.20489`):

* Section 2.2 (`main.tex:521-532`): `mem_l2Allowable_hartogsTriangle_iff`,
  `norm_sq_bergmanMonomial_hartogsTriangle`.
* Section 1.3 (`main.tex:389-396`): `bergmanKernel_hartogsTriangle_s_zero`,
  `bergmanKernel_hartogsTriangle_s_zero_of_one_le`,
  `exists_bergmanKernel_hartogsTriangle_s_zero_eq_zero`,
  `bergmanKernel_hartogsTriangle_s_zero_ne_zero`,
  `s_zero_formula_counterexample_half`,
  `s_zero_nonvanishing_counterexample_three_quarters`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2505_20489

/-! ### 1. Polar-Coordinate `lintegral` Helpers -/

private lemma lintegral_Ioo_rpow {R : ℝ} (hR : 0 < R) (q : ℝ) :
    ∫⁻ r in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ q) ∂volume =
      if -1 < q then ENNReal.ofReal (R ^ (q + 1) / (q + 1)) else ⊤ := by
  by_cases hq : -1 < q
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hq).elim]
    have hint : IntervalIntegrable (fun r : ℝ ↦ r ^ q) volume 0 R :=
      intervalIntegral.intervalIntegrable_rpow' hq
    have hint_Ioc : IntegrableOn (fun r : ℝ ↦ r ^ q) (Set.Ioc 0 R) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp hint
    have hnn : ∀ᵐ r ∂volume.restrict (Set.Ioc (0 : ℝ) R), 0 ≤ r ^ q := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact Real.rpow_nonneg hr.1.le q
    rw [Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_Ioc hnn,
      ← intervalIntegral.integral_of_le hR.le,
      integral_rpow (Or.inl hq), Real.zero_rpow (by linarith), sub_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hq h).elim]
    have hqle : q ≤ -1 := not_lt.mp hq
    let δ : ℝ := min R 1
    have hδ_pos : 0 < δ := lt_min hR one_pos
    have hδ_leR : δ ≤ R := min_le_left R 1
    have hδ_le1 : δ ≤ 1 := min_le_right R 1
    have hge_inv :
        ∫⁻ r in Set.Ioo (0 : ℝ) δ, ENNReal.ofReal r⁻¹ ∂volume ≤
          ∫⁻ r in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ q) ∂volume := by
      calc ∫⁻ r in Set.Ioo (0 : ℝ) δ, ENNReal.ofReal r⁻¹ ∂volume
          ≤ ∫⁻ r in Set.Ioo (0 : ℝ) δ, ENNReal.ofReal (r ^ q) ∂volume := by
            refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ENNReal.ofReal_le_ofReal ?_
            rw [← Real.rpow_neg_one r]
            exact Real.rpow_le_rpow_of_exponent_ge hr.1 (hr.2.le.trans hδ_le1) hqle
        _ ≤ ∫⁻ r in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ q) ∂volume :=
            lintegral_mono_set (Set.Ioo_subset_Ioo_right hδ_leR)
    have htop : ∫⁻ r in Set.Ioo (0 : ℝ) δ, ENNReal.ofReal r⁻¹ ∂volume = ⊤ := by
      by_contra hne
      let I : ℝ≥0∞ := ∫⁻ r in Set.Ioo (0 : ℝ) δ, ENNReal.ofReal r⁻¹ ∂volume
      let c : ℝ≥0 := I.toNNReal
      have hc : (c : ℝ≥0∞) = I := ENNReal.coe_toNNReal hne
      let N : ℝ := (c : ℝ) + 1
      have hN_pos : 0 < N := by positivity
      let ε : ℝ := δ * Real.exp (-N)
      have hε_pos : 0 < ε := mul_pos hδ_pos (Real.exp_pos _)
      have hε_lt : ε < δ := by
        have hexp_lt : Real.exp (-N) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        exact (mul_lt_mul_of_pos_left hexp_lt hδ_pos).trans_eq (mul_one δ)
      have hsub : Set.Ioo ε δ ⊆ Set.Ioo 0 δ := Set.Ioo_subset_Ioo_left hε_pos.le
      have hint_Ioc : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Set.Ioc ε δ) volume := by
        have hcont : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Set.Icc ε δ) :=
          continuousOn_inv₀.mono fun r hr ↦ (lt_of_lt_of_le hε_pos hr.1).ne'
        exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hnn : ∀ᵐ r ∂volume.restrict (Set.Ioc ε δ), 0 ≤ r⁻¹ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        exact inv_nonneg.mpr (hε_pos.trans hr.1).le
      have hval : ∫⁻ r in Set.Ioo ε δ, ENNReal.ofReal r⁻¹ ∂volume = ENNReal.ofReal N := by
        rw [Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
          ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_Ioc hnn,
          ← intervalIntegral.integral_of_le hε_lt.le,
          integral_inv_of_pos hε_pos hδ_pos]
        have hdiv : δ / ε = Real.exp N := by
          simp only [ε]
          rw [div_mul_eq_div_div, div_self hδ_pos.ne', one_div, ← Real.exp_neg, neg_neg]
        rw [hdiv, Real.log_exp]
      have hle : ENNReal.ofReal N ≤ (c : ℝ≥0∞) := by
        rw [← hval, hc]
        exact lintegral_mono_set hsub
      have hle' : N ≤ (c : ℝ) := by
        have := ENNReal.toReal_mono ENNReal.coe_ne_top hle
        simpa [ENNReal.toReal_ofReal hN_pos.le] using this
      linarith
    exact eq_top_iff.mpr (htop ▸ hge_inv)

private lemma lintegral_puncturedBall_rpow {R : ℝ} (hR : 0 < R) (p : ℝ) :
    ∫⁻ z in Metric.ball (0 : ℂ) R \ {0}, ENNReal.ofReal (‖z‖ ^ p) ∂volume =
      if -2 < p then ENNReal.ofReal (2 * Real.pi * R ^ (p + 2) / (p + 2)) else ⊤ := by
  have hmeas : MeasurableSet (Metric.ball (0 : ℂ) R \ {0}) :=
    Metric.isOpen_ball.measurableSet.diff (measurableSet_singleton 0)
  rw [← MeasureTheory.lintegral_indicator hmeas, ← Complex.lintegral_comp_polarCoord_symm]
  have hcongr :
      ∫⁻ q in polarCoord.target,
        ENNReal.ofReal q.1 •
          (Metric.ball (0 : ℂ) R \ {0}).indicator (fun z ↦ ENNReal.ofReal (‖z‖ ^ p))
            (Complex.polarCoord.symm q) ∂volume =
      ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        (Set.Ioo (0 : ℝ) R).indicator (fun r ↦ ENNReal.ofReal (r ^ (p + 1))) q.1 * 1 ∂volume := by
    rw [polarCoord_target]
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun q hq ↦ ?_
    have hr_pos : 0 < q.1 := hq.1
    have hnorm : ‖Complex.polarCoord.symm q‖ = q.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr_pos]
    have hne : Complex.polarCoord.symm q ≠ 0 := norm_pos_iff.mp (hnorm.symm ▸ hr_pos)
    have hmem_iff : Complex.polarCoord.symm q ∈ Metric.ball (0 : ℂ) R \ {0} ↔
        q.1 ∈ Set.Ioo (0 : ℝ) R := by
      simp only [Set.mem_sdiff, Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff,
        Set.mem_Ioo, hnorm, hr_pos, true_and]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hne⟩⟩
    by_cases hmem : q.1 ∈ Set.Ioo (0 : ℝ) R
    · rw [Set.indicator_of_mem (hmem_iff.mpr hmem), Set.indicator_of_mem hmem, smul_eq_mul,
        mul_one, hnorm, ← ENNReal.ofReal_mul hr_pos.le, Real.rpow_add_one hr_pos.ne', mul_comm]
    · rw [Set.indicator_of_notMem (mt hmem_iff.mp hmem), Set.indicator_of_notMem hmem, smul_eq_mul,
        mul_zero, zero_mul]
  rw [hcongr]
  have hmeas_ind : Measurable
      ((Set.Ioo (0 : ℝ) R).indicator (fun r ↦ ENNReal.ofReal (r ^ (p + 1)))) :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const (p + 1))).indicator measurableSet_Ioo
  have hprod :
      ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        (Set.Ioo (0 : ℝ) R).indicator (fun r ↦ ENNReal.ofReal (r ^ (p + 1))) q.1 * 1 ∂volume =
      (∫⁻ r in Set.Ioi (0 : ℝ),
        (Set.Ioo (0 : ℝ) R).indicator (fun r ↦ ENNReal.ofReal (r ^ (p + 1))) r ∂volume) *
      (∫⁻ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ≥0∞) ∂volume) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact MeasureTheory.lintegral_prod_mul hmeas_ind.aemeasurable aemeasurable_const
  rw [hprod]
  have hfirst :
      ∫⁻ r in Set.Ioi (0 : ℝ),
        (Set.Ioo (0 : ℝ) R).indicator (fun r ↦ ENNReal.ofReal (r ^ (p + 1))) r ∂volume =
      ∫⁻ r in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (p + 1)) ∂volume := by
    rw [MeasureTheory.lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_self_of_subset_left Set.Ioo_subset_Ioi_self]
  have hsecond : ∫⁻ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ≥0∞) ∂volume =
      ENNReal.ofReal (2 * Real.pi) := by
    rw [MeasureTheory.setLIntegral_const, one_mul, Real.volume_Ioo]
    congr 1; ring
  rw [hfirst, hsecond, lintegral_Ioo_rpow hR (p + 1)]
  by_cases hp : -2 < p
  · have hp1 : -1 < p + 1 := by linarith
    rw [ite_eq_left_iff.mpr fun h ↦ (h hp1).elim, ite_eq_left_iff.mpr fun h ↦ (h hp).elim]
    have hnn : 0 ≤ R ^ (p + 1 + 1) / (p + 1 + 1) :=
      div_nonneg (Real.rpow_nonneg hR.le _) (by linarith)
    rw [← ENNReal.ofReal_mul hnn]
    congr 1
    have hadd : p + 1 + 1 = p + 2 := by ring
    rw [hadd]
    ring
  · have hp1 : ¬ (-1 < p + 1) := by linarith
    rw [ite_eq_right_iff.mpr fun h ↦ (hp1 h).elim, ite_eq_right_iff.mpr fun h ↦ (hp h).elim]
    have hpi : ENNReal.ofReal (2 * Real.pi) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]
      linarith [Real.pi_pos]
    exact ENNReal.top_mul hpi

private lemma lintegral_ball_norm_pow {R : ℝ} (hR : 0 < R) (k : ℕ) :
    ∫⁻ z in Metric.ball (0 : ℂ) R, ENNReal.ofReal (‖z‖ ^ (2 * k)) ∂volume =
      ENNReal.ofReal (Real.pi * R ^ (2 * (k : ℝ) + 2) / ((k : ℝ) + 1)) := by
  have hae : (Metric.ball (0 : ℂ) R \ {0} : Set ℂ) =ᵐ[volume] Metric.ball (0 : ℂ) R := by
    rw [Filter.eventuallyEqSet_iff]
    have hzero : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [hzero] with z hz
    simp [hz]
  rw [← Measure.restrict_congr_set hae]
  have hcongr :
      ∫⁻ z in Metric.ball (0 : ℂ) R \ {0}, ENNReal.ofReal (‖z‖ ^ (2 * k)) ∂volume =
      ∫⁻ z in Metric.ball (0 : ℂ) R \ {0}, ENNReal.ofReal (‖z‖ ^ (2 * (k : ℝ))) ∂volume := by
    refine setLIntegral_congr_fun
      (Metric.isOpen_ball.measurableSet.diff (measurableSet_singleton 0)) fun z _ ↦ ?_
    congr 1
    rw [← Real.rpow_natCast ‖z‖ (2 * k), Nat.cast_mul, Nat.cast_ofNat]
  rw [hcongr, lintegral_puncturedBall_rpow hR (2 * (k : ℝ))]
  have hk : -2 < 2 * (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [ite_eq_left_iff.mpr fun h ↦ (h hk).elim]
  congr 1
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk1]

/-! ### 2. Exact $L^2$-Allowable Indices and Polar $L^2$-Norms on `hartogsTriangle γ` -/

/-- Exact polar-coordinate Lebesgue integral of `‖laurentMonomial α z‖ ^ 2` over
`hartogsTriangle γ` for `γ > 0` and `0 ≤ α 0`: finite iff `0 < α 1 + 1 + (α 0 + 1) / γ`,
in which case it equals `π² / ((α 0 + 1) * (α 1 + 1 + (α 0 + 1) / γ))`, and `⊤` otherwise. -/
theorem lintegral_norm_sq_laurentMonomial_hartogsTriangle {γ : ℝ} (hγ : 0 < γ)
    {α : Fin 2 → ℤ} (hα0 : 0 ≤ α 0) :
    ∫⁻ z in hartogsTriangle γ, ENNReal.ofReal (‖Complex.laurentMonomial α z‖ ^ 2) ∂volume =
      if (0 : ℝ) < (α 1 : ℝ) + 1 + ((α 0 : ℝ) + 1) / γ then
        ENNReal.ofReal
          (Real.pi ^ 2 / (((α 0 : ℝ) + 1) * ((α 1 : ℝ) + 1 + ((α 0 : ℝ) + 1) / γ)))
      else ⊤ := by
  let k : ℕ := (α 0).toNat
  have hkZ : (k : ℤ) = α 0 := Int.toNat_of_nonneg hα0
  have hkR : (k : ℝ) = (α 0 : ℝ) := by exact_mod_cast hkZ
  let e : EuclideanSpace ℂ (Fin 2) ≃ᵐ ℂ × ℂ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℂ)).symm.trans (MeasurableEquiv.finTwoArrow)
  have he_mp : MeasurePreserving e volume (volume.prod volume) := by
    have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℂ)).symm
        (volume : Measure (EuclideanSpace ℂ (Fin 2))) (volume : Measure (Fin 2 → ℂ)) :=
      PiLp.volume_preserving_symm_measurableEquiv_toLp (fun _ : Fin 2 ↦ ℂ)
    have h2 : MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → ℂ) ≃ᵐ ℂ × ℂ)
        (volume : Measure (Fin 2 → ℂ)) (volume : Measure (ℂ × ℂ)) :=
      MeasureTheory.volume_preserving_finTwoArrow ℂ
    rw [← Measure.volume_eq_prod]
    exact h2.comp h1
  let S : Set (ℂ × ℂ) := {p | ‖p.1‖ ^ γ < ‖p.2‖ ∧ ‖p.2‖ < 1}
  let g : ℂ × ℂ → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (‖p.1‖ ^ (2 * k)) * ENNReal.ofReal (‖p.2 ^ α 1‖ ^ 2)
  have hS_open : IsOpen S := by
    have hc1 : Continuous fun p : ℂ × ℂ ↦ ‖p.1‖ ^ γ :=
      (continuous_fst.norm).rpow_const fun _ ↦ Or.inr hγ.le
    have hc2 : Continuous fun p : ℂ × ℂ ↦ ‖p.2‖ := continuous_snd.norm
    exact (isOpen_lt hc1 hc2).inter (isOpen_lt hc2 continuous_const)
  have hg_meas : Measurable g :=
    (ENNReal.measurable_ofReal.comp (continuous_fst.norm.pow (2 * k)).measurable).mul
      (ENNReal.measurable_ofReal.comp
        (((continuous_snd.measurable.pow_const (α 1)).norm).pow_const 2))
  have hcomp_eq (z : EuclideanSpace ℂ (Fin 2)) :
      (hartogsTriangle γ).indicator
        (fun z : EuclideanSpace ℂ (Fin 2) ↦
          ENNReal.ofReal (‖Complex.laurentMonomial α z‖ ^ 2)) z =
      S.indicator g (e z) := by
    have hmem : z ∈ hartogsTriangle γ ↔ e z ∈ S := by rw [mem_hartogsTriangle_iff]; rfl
    by_cases hz : z ∈ hartogsTriangle γ
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hmem.mp hz)]
      simp only [g, e, MeasurableEquiv.trans_apply, MeasurableEquiv.finTwoArrow_apply]
      rw [Complex.laurentMonomial_apply, Fin.prod_univ_two, norm_mul, mul_pow,
        ENNReal.ofReal_mul (sq_nonneg _)]
      congr 2
      · rw [← hkZ, zpow_natCast, norm_pow, ← pow_mul, mul_comm k 2]; rfl
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt hmem.mpr hz)]
  rw [← MeasureTheory.lintegral_indicator (isOpen_hartogsTriangle hγ).measurableSet]
  simp_rw [hcomp_eq]
  rw [he_mp.lintegral_comp_emb e.measurableEmbedding,
    MeasureTheory.lintegral_prod_symm _ (hg_meas.indicator hS_open.measurableSet).aemeasurable]
  have hinner (z₁ : ℂ) :
      ∫⁻ z₀ : ℂ, S.indicator g (z₀, z₁) ∂volume =
      (Metric.ball (0 : ℂ) 1 \ {0}).indicator
        (fun w : ℂ ↦
          ENNReal.ofReal (Real.pi / ((k : ℝ) + 1)) *
            ENNReal.ofReal (‖w‖ ^ (2 * (α 1 : ℝ) + (2 * (k : ℝ) + 2) / γ))) z₁ := by
    by_cases hz₁ : z₁ ∈ Metric.ball (0 : ℂ) 1 \ {0}
    · rw [Set.indicator_of_mem hz₁]
      have h1lt : ‖z₁‖ < 1 := by simpa [Metric.mem_ball] using hz₁.1
      have h1ne : z₁ ≠ 0 := by simpa using hz₁.2
      have h1pos : 0 < ‖z₁‖ := norm_pos_iff.mpr h1ne
      let R : ℝ := ‖z₁‖ ^ (1 / γ)
      have hR_pos : 0 < R := Real.rpow_pos_of_pos h1pos _
      have hslice : ∀ z₀ : ℂ,
          S.indicator g (z₀, z₁) =
            (Metric.ball (0 : ℂ) R).indicator
              (fun z₀ : ℂ ↦ ENNReal.ofReal (‖z₀‖ ^ (2 * k))) z₀ *
            ENNReal.ofReal (‖z₁ ^ α 1‖ ^ 2) := by
        intro z₀
        have hiff : (z₀, z₁) ∈ S ↔ z₀ ∈ Metric.ball (0 : ℂ) R := by
          simp only [S, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right, h1lt, and_true, R]
          constructor
          · intro hlt
            calc ‖z₀‖ = (‖z₀‖ ^ γ) ^ (1 / γ) := by
                  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hγ.ne', Real.rpow_one]
              _ < ‖z₁‖ ^ (1 / γ) :=
                  Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) _) hlt (one_div_pos.mpr hγ)
          · intro hlt
            calc ‖z₀‖ ^ γ < (‖z₁‖ ^ (1 / γ)) ^ γ :=
                  Real.rpow_lt_rpow (norm_nonneg _) hlt hγ
              _ = ‖z₁‖ := by
                  rw [← Real.rpow_mul h1pos.le, one_div_mul_cancel hγ.ne', Real.rpow_one]
        by_cases h0 : z₀ ∈ Metric.ball (0 : ℂ) R
        · rw [Set.indicator_of_mem (hiff.mpr h0), Set.indicator_of_mem h0]
        · rw [Set.indicator_of_notMem (mt hiff.mp h0), Set.indicator_of_notMem h0, zero_mul]
      simp_rw [hslice]
      have hmeas_ball : Measurable
          ((Metric.ball (0 : ℂ) R).indicator (fun z₀ : ℂ ↦ ENNReal.ofReal (‖z₀‖ ^ (2 * k)))) :=
        (ENNReal.measurable_ofReal.comp
          (continuous_norm.pow (2 * k)).measurable).indicator Metric.isOpen_ball.measurableSet
      rw [MeasureTheory.lintegral_mul_const _ hmeas_ball,
        MeasureTheory.lintegral_indicator Metric.isOpen_ball.measurableSet,
        lintegral_ball_norm_pow hR_pos k]
      have hnorm_z1 : ‖z₁ ^ α 1‖ ^ 2 = ‖z₁‖ ^ (2 * (α 1 : ℝ)) := by
        rw [norm_zpow, ← Real.rpow_intCast ‖z₁‖ (α 1), ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul h1pos.le, Nat.cast_ofNat, mul_comm]
      have hRpow : R ^ (2 * (k : ℝ) + 2) = ‖z₁‖ ^ ((2 * (k : ℝ) + 2) / γ) := by
        rw [← Real.rpow_mul h1pos.le, one_div_mul_eq_div]
      have hfac : Real.pi * R ^ (2 * (k : ℝ) + 2) / ((k : ℝ) + 1) =
          (Real.pi / ((k : ℝ) + 1)) * ‖z₁‖ ^ ((2 * (k : ℝ) + 2) / γ) := by
        rw [hRpow]; ring
      rw [hfac, hnorm_z1,
        ENNReal.ofReal_mul (div_nonneg Real.pi_pos.le (by positivity)),
        mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg h1pos.le _),
        ← Real.rpow_add h1pos, add_comm ((2 * (k : ℝ) + 2) / γ)]
    · rw [Set.indicator_of_notMem hz₁]
      have hzero : ∀ z₀ : ℂ, S.indicator g (z₀, z₁) = 0 := by
        intro z₀
        refine Set.indicator_of_notMem (fun hmem ↦ hz₁ ?_) g
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right]; exact hmem.2
        · rw [Set.mem_singleton_iff]
          intro h0
          have := lt_of_le_of_lt (Real.rpow_nonneg (norm_nonneg z₀) γ) hmem.1
          simp [h0] at this
      simp_rw [hzero, lintegral_zero]
  simp_rw [hinner]
  have hmeas_outer : Measurable
      (fun w : ℂ ↦ ENNReal.ofReal (‖w‖ ^ (2 * (α 1 : ℝ) + (2 * (k : ℝ) + 2) / γ))) :=
    ENNReal.measurable_ofReal.comp (continuous_norm.measurable.pow_const _)
  rw [MeasureTheory.lintegral_indicator
        (Metric.isOpen_ball.measurableSet.diff (measurableSet_singleton 0)),
    MeasureTheory.lintegral_const_mul _ hmeas_outer,
    lintegral_puncturedBall_rpow one_pos (2 * (α 1 : ℝ) + (2 * (k : ℝ) + 2) / γ)]
  have hiff_pos : -2 < 2 * (α 1 : ℝ) + (2 * (k : ℝ) + 2) / γ ↔
      (0 : ℝ) < (α 1 : ℝ) + 1 + ((α 0 : ℝ) + 1) / γ := by
    rw [← hkR]
    constructor <;> intro h <;>
      linarith [show (2 * (k : ℝ) + 2) / γ = 2 * (((k : ℝ) + 1) / γ) by ring]
  by_cases hpos : (0 : ℝ) < (α 1 : ℝ) + 1 + ((α 0 : ℝ) + 1) / γ
  · have hp2 : -2 < 2 * (α 1 : ℝ) + (2 * (k : ℝ) + 2) / γ := hiff_pos.mpr hpos
    rw [ite_eq_left_iff.mpr fun h ↦ (h hp2).elim, ite_eq_left_iff.mpr fun h ↦ (h hpos).elim,
      Real.one_rpow, mul_one,
      ← ENNReal.ofReal_mul (div_nonneg Real.pi_pos.le (by positivity))]
    congr 1
    rw [← hkR]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hden : (α 1 : ℝ) + 1 + ((k : ℝ) + 1) / γ ≠ 0 := by rw [hkR]; exact hpos.ne'
    have hsum : 2 * (α 1 : ℝ) + (2 * (k : ℝ) + 2) / γ + 2 =
        2 * ((α 1 : ℝ) + 1 + ((k : ℝ) + 1) / γ) := by ring
    rw [hsum]
    field_simp [hk1, hden]
  · have hp2 : ¬ (-2 < 2 * (α 1 : ℝ) + (2 * (k : ℝ) + 2) / γ) := mt hiff_pos.mp hpos
    rw [ite_eq_right_iff.mpr fun h ↦ (hp2 h).elim, ite_eq_right_iff.mpr fun h ↦ (hpos h).elim]
    have hne0 : ENNReal.ofReal (Real.pi / ((k : ℝ) + 1)) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact div_pos Real.pi_pos (by positivity)
    exact ENNReal.mul_top hne0

/-- Exact characterization of the $L^2$-allowable multi-indices `Complex.l2Allowable` on
`hartogsTriangle γ` for every `γ > 0`:
`α ∈ l2Allowable (hartogsTriangle γ) ↔ 0 ≤ α 0 ∧ 0 < α 1 + 1 + (α 0 + 1) / γ`. -/
theorem mem_l2Allowable_hartogsTriangle_iff {γ : ℝ} (hγ : 0 < γ) (α : Fin 2 → ℤ) :
    α ∈ Complex.l2Allowable (hartogsTriangle γ) ↔
      0 ≤ α 0 ∧ (0 : ℝ) < (α 1 : ℝ) + 1 + ((α 0 : ℝ) + 1) / γ := by
  rw [Complex.mem_l2Allowable_iff_forall_ne_zero (isOpen_hartogsTriangle hγ)]
  have haxis : (∀ i : Fin 2, α i < 0 → ∀ z ∈ hartogsTriangle γ, z i ≠ 0) ↔ 0 ≤ α 0 := by
    constructor
    · intro h
      by_contra hneg
      push Not at hneg
      have hmem : WithLp.toLp 2 ![0, (1 / 2 : ℂ)] ∈ hartogsTriangle γ := by
        rw [mem_hartogsTriangle_iff]
        simp [Real.zero_rpow hγ.ne']
        norm_num
      exact h 0 hneg _ hmem rfl
    · intro hα0 i hi z hz
      fin_cases i
      · exact absurd hi (not_lt.mpr hα0)
      · exact hartogsTriangle_coord1_ne_zero hz
  rw [haxis]
  refine and_congr_right fun hα0 ↦ ?_
  have hdiff : DifferentiableOn ℂ
      (fun z : EuclideanSpace ℂ (Fin 2) ↦ Complex.laurentMonomial α z) (hartogsTriangle γ) :=
    Complex.differentiableOn_laurentMonomial_lp α (haxis.mpr hα0)
  have haesm : AEStronglyMeasurable
      (fun z : EuclideanSpace ℂ (Fin 2) ↦ Complex.laurentMonomial α z)
      (volume.restrict (hartogsTriangle γ)) :=
    hdiff.continuousOn.aestronglyMeasurable (isOpen_hartogsTriangle hγ).measurableSet
  rw [MeasureTheory.memLp_two_iff_integrable_sq_norm haesm]
  have haesm_sq : AEStronglyMeasurable
      (fun z : EuclideanSpace ℂ (Fin 2) ↦ ‖Complex.laurentMonomial α z‖ ^ 2)
      (volume.restrict (hartogsTriangle γ)) :=
    (haesm.norm).pow 2
  have hfin_iff :
      Integrable (fun z : EuclideanSpace ℂ (Fin 2) ↦ ‖Complex.laurentMonomial α z‖ ^ 2)
        (volume.restrict (hartogsTriangle γ)) ↔
      ∫⁻ z in hartogsTriangle γ,
        ENNReal.ofReal (‖Complex.laurentMonomial α z‖ ^ 2) ∂volume < ⊤ := by
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨haesm_sq, ?_⟩⟩
    · have hf := h.2
      rw [HasFiniteIntegral] at hf
      convert hf using 1
      refine lintegral_congr fun z ↦ ?_
      rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    · rw [HasFiniteIntegral]
      convert h using 1
      refine lintegral_congr fun z ↦ ?_
      rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
  rw [hfin_iff, lintegral_norm_sq_laurentMonomial_hartogsTriangle hγ hα0]
  by_cases hpos : (0 : ℝ) < (α 1 : ℝ) + 1 + ((α 0 : ℝ) + 1) / γ
  · simp [hpos]
  · simp [hpos]

/-- Exact squared $L^2$-norm of every allowable Bergman monomial on `hartogsTriangle γ` (`γ > 0`):
`‖bergmanMonomial (hartogsTriangle γ) α‖ ^ 2 = π² / ((α 0 + 1) * (α 1 + 1 + (α 0 + 1) / γ))`. -/
theorem norm_sq_bergmanMonomial_hartogsTriangle {γ : ℝ} (hγ : 0 < γ)
    (α : Complex.l2Allowable (hartogsTriangle γ)) :
    ‖Complex.bergmanMonomial (hartogsTriangle γ) α‖ ^ 2 =
      Real.pi ^ 2 / (((α.1 0 : ℝ) + 1) * ((α.1 1 : ℝ) + 1 + ((α.1 0 : ℝ) + 1) / γ)) := by
  rw [Complex.norm_sq_bergmanMonomial]
  obtain ⟨hα0, hpos⟩ := (mem_l2Allowable_hartogsTriangle_iff hγ α.1).mp α.2
  have hint : IntegrableOn
      (fun z : EuclideanSpace ℂ (Fin 2) ↦ ‖Complex.laurentMonomial α.1 z‖ ^ 2)
      (hartogsTriangle γ) volume :=
    (MeasureTheory.memLp_two_iff_integrable_sq_norm α.2.2.aestronglyMeasurable).mp α.2.2
  have hnn : ∀ᵐ (z : EuclideanSpace ℂ (Fin 2)) ∂volume.restrict (hartogsTriangle γ),
      0 ≤ ‖Complex.laurentMonomial α.1 z‖ ^ 2 :=
    Filter.Eventually.of_forall fun _ ↦ sq_nonneg _
  have hlint := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn
  rw [lintegral_norm_sq_laurentMonomial_hartogsTriangle hγ hα0,
    ite_eq_left_iff.mpr fun h ↦ (h hpos).elim] at hlint
  have hα0R : (0 : ℝ) ≤ (α.1 0 : ℝ) := by exact_mod_cast hα0
  have hrhs_nn :
      0 ≤ Real.pi ^ 2 / (((α.1 0 : ℝ) + 1) * ((α.1 1 : ℝ) + 1 + ((α.1 0 : ℝ) + 1) / γ)) :=
    div_nonneg (sq_nonneg _) (mul_nonneg (by linarith) hpos.le)
  have hint_nn :
      0 ≤ ∫ z in hartogsTriangle γ, ‖Complex.laurentMonomial α.1 z‖ ^ 2 ∂volume :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have htoReal := congrArg ENNReal.toReal hlint
  rwa [ENNReal.toReal_ofReal hint_nn, ENNReal.toReal_ofReal hrhs_nn] at htoReal

/-! ### 3. Exact `{s = 0}` Bergman Kernel Formula and `0 < γ < 1` Counterexamples -/

private lemma s_zero_index_mem_l2Allowable_iff {γ : ℝ} (hγ : 0 < γ) (k : ℤ) :
    (![0, k] : Fin 2 → ℤ) ∈ Complex.l2Allowable (hartogsTriangle γ) ↔
      -((Nat.ceil (1 / γ) : ℤ)) ≤ k := by
  rw [mem_l2Allowable_hartogsTriangle_iff hγ]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, le_refl, Int.cast_zero, zero_add, true_and]
  have hiff : (0 : ℝ) < (k : ℝ) + 1 + 1 / γ ↔ ((-k - 1 : ℤ) : ℝ) < 1 / γ := by
    push_cast; constructor <;> intro h <;> linarith
  rw [hiff]
  have hceil : ((-k - 1 : ℤ) : ℝ) < 1 / γ ↔ (-k - 1 : ℤ) < (Nat.ceil (1 / γ) : ℤ) := by
    by_cases hm : 0 ≤ -k - 1
    · let n : ℕ := (-k - 1).toNat
      have hn : (n : ℤ) = -k - 1 := Int.toNat_of_nonneg hm
      rw [← hn]
      simp only [Int.cast_natCast, Nat.cast_lt]
      exact Nat.lt_ceil.symm
    · push Not at hm
      have h1 : ((-k - 1 : ℤ) : ℝ) < 1 / γ :=
        lt_trans (by exact_mod_cast hm) (one_div_pos.mpr hγ)
      have h2 : (-k - 1 : ℤ) < (Nat.ceil (1 / γ) : ℤ) :=
        lt_of_lt_of_le hm (Int.natCast_nonneg _)
      exact iff_of_true h1 h2
  rw [hceil]
  omega

/-- Exact closed-form Bergman kernel on the variety `{s = 0}` of `hartogsTriangle γ`, valid for
every `γ > 0`, where `d = ⌈1 / γ⌉ - 1`. -/
theorem bergmanKernel_hartogsTriangle_s_zero {γ : ℝ} (hγ : 0 < γ) {z₂ w₂ : ℂ}
    (hz₂ : 0 < ‖z₂‖ ∧ ‖z₂‖ < 1) (hw₂ : 0 < ‖w₂‖ ∧ ‖w₂‖ < 1) :
    let d : ℕ := Nat.ceil (1 / γ) - 1
    Complex.bergmanKernel volume (hartogsTriangle γ)
      (WithLp.toLp 2 ![0, z₂]) (WithLp.toLp 2 ![0, w₂]) =
      ((((1 : ℝ) - (d : ℝ) * γ : ℝ) : ℂ) +
        (((((d : ℝ) + 1) * γ - 1 : ℝ) : ℂ) * (z₂ * conj w₂))) /
      ((γ : ℂ) * (Real.pi : ℂ) ^ 2 * (z₂ * conj w₂) ^ (d + 1) * (1 - z₂ * conj w₂) ^ 2) := by
  intro d
  have hd_add : d + 1 = Nat.ceil (1 / γ) := by
    have h := hartogsReduceShift_add_one hγ
    rwa [hartogsReduceShift_def] at h
  have hz : WithLp.toLp 2 ![0, z₂] ∈ hartogsTriangle γ := by
    rw [mem_hartogsTriangle_iff]
    simp [Real.zero_rpow hγ.ne', hz₂.1, hz₂.2]
  have hw : WithLp.toLp 2 ![0, w₂] ∈ hartogsTriangle γ := by
    rw [mem_hartogsTriangle_iff]
    simp [Real.zero_rpow hγ.ne', hw₂.1, hw₂.2]
  let t : ℂ := z₂ * conj w₂
  have ht_pos : 0 < ‖t‖ := by
    simp only [t, norm_mul, RCLike.norm_conj]
    exact mul_pos hz₂.1 hw₂.1
  have ht_ne : t ≠ 0 := norm_pos_iff.mp ht_pos
  have ht_lt : ‖t‖ < 1 := by
    simp only [t, norm_mul, RCLike.norm_conj]
    calc ‖z₂‖ * ‖w₂‖ < 1 * 1 := mul_lt_mul'' hz₂.2 hw₂.2 (norm_nonneg _) (norm_nonneg _)
      _ = 1 := one_mul 1
  have h1mt : 1 - t ≠ 0 := by
    intro h0
    have ht1 : t = 1 := (sub_eq_zero.mp h0).symm
    rw [ht1, norm_one] at ht_lt
    exact lt_irrefl 1 ht_lt
  have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let term : Complex.l2Allowable (hartogsTriangle γ) → ℂ := fun α ↦
    (Complex.laurentMonomial α.1 (WithLp.toLp 2 ![0, z₂]) *
      conj (Complex.laurentMonomial α.1 (WithLp.toLp 2 ![0, w₂]))) /
    ((‖Complex.bergmanMonomial (hartogsTriangle γ) α‖ ^ 2 : ℝ) : ℂ)
  have hsum_full : HasSum term
      (Complex.bergmanKernel volume (hartogsTriangle γ)
        (WithLp.toLp 2 ![0, z₂]) (WithLp.toLp 2 ![0, w₂])) :=
    Complex.hasSum_bergmanKernel_laurentMonomial
      (isOpen_hartogsTriangle hγ) (isConnected_hartogsTriangle hγ)
      (isReinhardt_hartogsTriangle γ) hz hw
  let emb : ℕ → Complex.l2Allowable (hartogsTriangle γ) := fun n ↦
    ⟨![0, (n : ℤ) - ((d + 1 : ℕ) : ℤ)],
      (s_zero_index_mem_l2Allowable_iff hγ _).mpr (by omega)⟩
  have hemb_inj : Function.Injective emb := by
    intro n₁ n₂ h
    have h1 : (n₁ : ℤ) - ((d + 1 : ℕ) : ℤ) = (n₂ : ℤ) - ((d + 1 : ℕ) : ℤ) := by
      simpa [emb] using congrArg (fun α : Complex.l2Allowable (hartogsTriangle γ) ↦ α.1 1) h
    omega
  have hzero_off : ∀ α : Complex.l2Allowable (hartogsTriangle γ),
      α ∉ Set.range emb → term α = 0 := by
    intro α hnot
    obtain ⟨hα0, _⟩ := (mem_l2Allowable_hartogsTriangle_iff hγ α.1).mp α.2
    have hα0_ne : α.1 0 ≠ 0 := by
      intro h0
      have hα_eq : α.1 = ![0, α.1 1] := funext (Fin.forall_fin_two.mpr ⟨h0, rfl⟩)
      have hge : -((Nat.ceil (1 / γ) : ℤ)) ≤ α.1 1 :=
        (s_zero_index_mem_l2Allowable_iff hγ (α.1 1)).mp (hα_eq ▸ α.2)
      let n : ℕ := (α.1 1 + ((d + 1 : ℕ) : ℤ)).toNat
      refine hnot ⟨n, Subtype.ext (funext (Fin.forall_fin_two.mpr ⟨h0.symm, ?_⟩))⟩
      have hnn : 0 ≤ α.1 1 + ((d + 1 : ℕ) : ℤ) := by omega
      change (n : ℤ) - ((d + 1 : ℕ) : ℤ) = α.1 1
      simp only [n, Int.toNat_of_nonneg hnn]
      ring
    simp only [term, Complex.laurentMonomial_apply, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [zero_zpow _ hα0_ne, zero_mul, zero_mul, zero_div]
  have hterm_emb (n : ℕ) :
      term (emb n) =
        ((((1 : ℝ) - (d : ℝ) * γ : ℝ) : ℂ) * t ^ n + (γ : ℂ) * ((n : ℂ) * t ^ n)) /
          ((γ : ℂ) * (Real.pi : ℂ) ^ 2 * t ^ (d + 1)) := by
    simp only [term, emb, norm_sq_bergmanMonomial_hartogsTriangle hγ,
      Complex.laurentMonomial_apply, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, zpow_zero, one_mul, map_zpow₀, ← mul_zpow]
    change t ^ ((n : ℤ) - ((d + 1 : ℕ) : ℤ)) /
      (((Real.pi ^ 2 / (((0 : ℤ) + 1 : ℝ) *
        ((((n : ℤ) - ((d + 1 : ℕ) : ℤ) : ℤ) : ℝ) + 1 + (((0 : ℤ) : ℝ) + 1) / γ))) : ℝ) : ℂ) = _
    rw [zpow_sub₀ ht_ne, zpow_natCast, zpow_natCast]
    push_cast
    field_simp [hγC, hpiC, pow_ne_zero (d + 1) ht_ne]
    ring
  have hsum_geom : HasSum (fun n : ℕ ↦ t ^ n) (1 - t)⁻¹ :=
    hasSum_geometric_of_norm_lt_one ht_lt
  have hsum_mul : HasSum (fun n : ℕ ↦ (n : ℂ) * t ^ n) (t / (1 - t) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one ht_lt
  have hsum_num :
      HasSum (fun n : ℕ ↦
        (((1 : ℝ) - (d : ℝ) * γ : ℝ) : ℂ) * t ^ n + (γ : ℂ) * ((n : ℂ) * t ^ n))
        ((((1 : ℝ) - (d : ℝ) * γ : ℝ) : ℂ) * (1 - t)⁻¹ + (γ : ℂ) * (t / (1 - t) ^ 2)) :=
    (hsum_geom.mul_left _).add (hsum_mul.mul_left _)
  have hsum_emb :
      HasSum (term ∘ emb)
        (((((1 : ℝ) - (d : ℝ) * γ : ℝ) : ℂ) * (1 - t)⁻¹ + (γ : ℂ) * (t / (1 - t) ^ 2)) /
          ((γ : ℂ) * (Real.pi : ℂ) ^ 2 * t ^ (d + 1))) := by
    simpa only [Function.comp_def, hterm_emb] using
      hsum_num.div_const ((γ : ℂ) * (Real.pi : ℂ) ^ 2 * t ^ (d + 1))
  have hsum_full' :
      HasSum term
        (((((1 : ℝ) - (d : ℝ) * γ : ℝ) : ℂ) * (1 - t)⁻¹ + (γ : ℂ) * (t / (1 - t) ^ 2)) /
          ((γ : ℂ) * (Real.pi : ℂ) ^ 2 * t ^ (d + 1))) :=
    (hemb_inj.hasSum_iff hzero_off).mp hsum_emb
  rw [hsum_full.unique hsum_full']
  change _ = ((((1 : ℝ) - (d : ℝ) * γ : ℝ) : ℂ) +
      (((((d : ℝ) + 1) * γ - 1 : ℝ) : ℂ) * t)) /
    ((γ : ℂ) * (Real.pi : ℂ) ^ 2 * t ^ (d + 1) * (1 - t) ^ 2)
  push_cast
  field_simp [hγC, hpiC, pow_ne_zero (d + 1) ht_ne, h1mt]
  ring

/-- Specialization of the `{s = 0}` Bergman kernel formula to `1 ≤ γ` (`d = 0`), matching
`main.tex:391`. -/
theorem bergmanKernel_hartogsTriangle_s_zero_of_one_le {γ : ℝ} (hγ : 1 ≤ γ) {z₂ w₂ : ℂ}
    (hz₂ : 0 < ‖z₂‖ ∧ ‖z₂‖ < 1) (hw₂ : 0 < ‖w₂‖ ∧ ‖w₂‖ < 1) :
    Complex.bergmanKernel volume (hartogsTriangle γ)
      (WithLp.toLp 2 ![0, z₂]) (WithLp.toLp 2 ![0, w₂]) =
      (1 + ((γ - 1 : ℝ) : ℂ) * (z₂ * conj w₂)) /
      ((γ : ℂ) * (Real.pi : ℂ) ^ 2 * (z₂ * conj w₂) * (1 - z₂ * conj w₂) ^ 2) := by
  have hγ0 : 0 < γ := lt_of_lt_of_le one_pos hγ
  have hceil : Nat.ceil (1 / γ) = 1 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    exact ⟨by simpa using one_div_pos.mpr hγ0, by simpa using (div_le_one hγ0).mpr hγ⟩
  have h := bergmanKernel_hartogsTriangle_s_zero hγ0 hz₂ hw₂
  dsimp only at h
  rw [hceil] at h
  simpa using h

/-- For `γ > 2`, the Bergman kernel of `hartogsTriangle γ` vanishes at an explicit pair of points
on `{s = 0}`. -/
theorem exists_bergmanKernel_hartogsTriangle_s_zero_eq_zero {γ : ℝ} (hγ : 2 < γ) :
    ∃ z₂ w₂ : ℂ, 0 < ‖z₂‖ ∧ ‖z₂‖ < 1 ∧ 0 < ‖w₂‖ ∧ ‖w₂‖ < 1 ∧
      Complex.bergmanKernel volume (hartogsTriangle γ)
        (WithLp.toLp 2 ![0, z₂]) (WithLp.toLp 2 ![0, w₂]) = 0 := by
  have hgm1_gt1 : 1 < γ - 1 := by linarith
  have hgm1_pos : 0 < γ - 1 := by linarith
  let r : ℝ := Real.sqrt (1 / (γ - 1))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (one_div_pos.mpr hgm1_pos)
  have hr_lt1 : r < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow]
    exact (div_lt_one hgm1_pos).mpr hgm1_gt1
  have hr_sq : r ^ 2 = 1 / (γ - 1) := Real.sq_sqrt (one_div_pos.mpr hgm1_pos).le
  refine ⟨(r : ℂ), -(r : ℂ), ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Complex.norm_real, Real.norm_of_nonneg hr_pos.le] using hr_pos
  · simpa [Complex.norm_real, Real.norm_of_nonneg hr_pos.le] using hr_lt1
  · simpa [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] using hr_pos
  · simpa [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] using hr_lt1
  · have hz₂ : 0 < ‖(r : ℂ)‖ ∧ ‖(r : ℂ)‖ < 1 := by
      simpa [Complex.norm_real, Real.norm_of_nonneg hr_pos.le] using ⟨hr_pos, hr_lt1⟩
    have hw₂ : 0 < ‖-(r : ℂ)‖ ∧ ‖-(r : ℂ)‖ < 1 := by
      simpa [norm_neg] using hz₂
    rw [bergmanKernel_hartogsTriangle_s_zero_of_one_le (by linarith) hz₂ hw₂]
    have hnum : (1 : ℂ) + ((γ - 1 : ℝ) : ℂ) * ((r : ℂ) * conj (-(r : ℂ))) = 0 := by
      simp only [map_neg, Complex.conj_ofReal, mul_neg, ← sq, ← Complex.ofReal_pow, hr_sq,
        ← Complex.ofReal_mul]
      rw [mul_one_div_cancel hgm1_pos.ne', Complex.ofReal_one, add_neg_cancel]
    rw [hnum, zero_div]

/-- For `1 ≤ γ ≤ 2`, the Bergman kernel of `hartogsTriangle γ` is nowhere vanishing on `{s = 0}`. -/
theorem bergmanKernel_hartogsTriangle_s_zero_ne_zero {γ : ℝ} (hγ1 : 1 ≤ γ) (hγ2 : γ ≤ 2)
    {z₂ w₂ : ℂ} (hz₂ : 0 < ‖z₂‖ ∧ ‖z₂‖ < 1) (hw₂ : 0 < ‖w₂‖ ∧ ‖w₂‖ < 1) :
    Complex.bergmanKernel volume (hartogsTriangle γ)
      (WithLp.toLp 2 ![0, z₂]) (WithLp.toLp 2 ![0, w₂]) ≠ 0 := by
  rw [bergmanKernel_hartogsTriangle_s_zero_of_one_le hγ1 hz₂ hw₂]
  have ht_pos : 0 < ‖z₂ * conj w₂‖ := by
    rw [norm_mul, RCLike.norm_conj]; exact mul_pos hz₂.1 hw₂.1
  have ht_lt : ‖z₂ * conj w₂‖ < 1 := by
    rw [norm_mul, RCLike.norm_conj]
    calc ‖z₂‖ * ‖w₂‖ < 1 * 1 := mul_lt_mul'' hz₂.2 hw₂.2 (norm_nonneg _) (norm_nonneg _)
      _ = 1 := one_mul 1
  have hnum_ne : (1 : ℂ) + ((γ - 1 : ℝ) : ℂ) * (z₂ * conj w₂) ≠ 0 := by
    intro h0
    have heq : ((γ - 1 : ℝ) : ℂ) * (z₂ * conj w₂) = -1 := eq_neg_of_add_eq_zero_right h0
    have hnorm := congrArg norm heq
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hγ1), norm_neg,
      norm_one] at hnorm
    have hlt : (γ - 1) * ‖z₂ * conj w₂‖ < 1 := by
      by_cases h1 : γ = 1
      · simp [h1]
      · have hpos : 0 < γ - 1 := sub_pos.mpr (lt_of_le_of_ne hγ1 (Ne.symm h1))
        calc (γ - 1) * ‖z₂ * conj w₂‖ < (γ - 1) * 1 := mul_lt_mul_of_pos_left ht_lt hpos
          _ = γ - 1 := mul_one _
          _ ≤ 1 := by linarith
    linarith
  have hden_ne : (γ : ℂ) * (Real.pi : ℂ) ^ 2 * (z₂ * conj w₂) * (1 - z₂ * conj w₂) ^ 2 ≠ 0 := by
    have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have ht_ne : z₂ * conj w₂ ≠ 0 := norm_pos_iff.mp ht_pos
    have h1mt : 1 - z₂ * conj w₂ ≠ 0 := by
      intro h0
      have ht1 : z₂ * conj w₂ = 1 := (sub_eq_zero.mp h0).symm
      rw [ht1, norm_one] at ht_lt
      exact lt_irrefl 1 ht_lt
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hγC (pow_ne_zero 2 hpiC)) ht_ne)
      (pow_ne_zero 2 h1mt)
  exact div_ne_zero hnum_ne hden_ne

/-- Counterexample to the `0 < γ < 1` remark at `main.tex:391-393`: at `γ = 1/2` and
`z₂ = w₂ = 1/2`, the true Bergman kernel on `hartogsTriangle (1/2)` does not equal the `γ ≥ 1`
formula stated in `main.tex:391` to hold for all `γ > 0`. -/
theorem s_zero_formula_counterexample_half :
    WithLp.toLp 2 ![0, (1 / 2 : ℂ)] ∈ hartogsTriangle (1 / 2 : ℝ) ∧
    Complex.bergmanKernel volume (hartogsTriangle (1 / 2 : ℝ))
      (WithLp.toLp 2 ![0, (1 / 2 : ℂ)]) (WithLp.toLp 2 ![0, (1 / 2 : ℂ)]) ≠
      (1 + (((1 / 2 : ℝ) - 1 : ℝ) : ℂ) * ((1 / 2 : ℂ) * conj (1 / 2 : ℂ))) /
        (((1 / 2 : ℝ) : ℂ) * (Real.pi : ℂ) ^ 2 * ((1 / 2 : ℂ) * conj (1 / 2 : ℂ)) *
          (1 - (1 / 2 : ℂ) * conj (1 / 2 : ℂ)) ^ 2) := by
  have hz₂ : 0 < ‖(1 / 2 : ℂ)‖ ∧ ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hmem : WithLp.toLp 2 ![0, (1 / 2 : ℂ)] ∈ hartogsTriangle (1 / 2 : ℝ) := by
    rw [mem_hartogsTriangle_iff]
    simp
    norm_num
  refine ⟨hmem, ?_⟩
  have htrue := bergmanKernel_hartogsTriangle_s_zero (by norm_num : (0 : ℝ) < 1 / 2) hz₂ hz₂
  dsimp only at htrue
  have hceil : Nat.ceil (1 / (1 / 2 : ℝ)) = 2 := by norm_num
  rw [hceil] at htrue
  rw [htrue]
  intro heq
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hconj : conj (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    simpa using Complex.conj_ofReal (1 / 2 : ℝ)
  rw [hconj] at heq
  have hL : ((((1 : ℝ) - ((2 - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) : ℝ) : ℂ) +
      (((((2 - 1 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) - 1 : ℝ) : ℂ) * ((1 / 2 : ℂ) * (1 / 2 : ℂ))) /
      (((1 / 2 : ℝ) : ℂ) * (Real.pi : ℂ) ^ 2 * ((1 / 2 : ℂ) * (1 / 2 : ℂ)) ^ (2 - 1 + 1) *
        (1 - (1 / 2 : ℂ) * (1 / 2 : ℂ)) ^ 2) = 256 / (9 * (Real.pi : ℂ) ^ 2) := by
    push_cast; field_simp [hpi]; ring
  have hR : (1 + (((1 / 2 : ℝ) - 1 : ℝ) : ℂ) * ((1 / 2 : ℂ) * (1 / 2 : ℂ))) /
      (((1 / 2 : ℝ) : ℂ) * (Real.pi : ℂ) ^ 2 * ((1 / 2 : ℂ) * (1 / 2 : ℂ)) *
        (1 - (1 / 2 : ℂ) * (1 / 2 : ℂ)) ^ 2) = 112 / (9 * (Real.pi : ℂ) ^ 2) := by
    push_cast; field_simp [hpi]; ring
  rw [hL, hR] at heq
  have hmul := congrArg (· * (9 * (Real.pi : ℂ) ^ 2)) heq
  have hden : (9 : ℂ) * (Real.pi : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi)
  rw [div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden] at hmul
  norm_num at hmul

/-- Counterexample to the `0 < γ ≤ 2` remark at `main.tex:395`: at `γ = 3/4 ∈ (0, 2]`, the
Bergman kernel of `hartogsTriangle (3/4)` vanishes on `{s = 0}` at `z = (0, 1/√2)` and
`w = (0, -1/√2)`. -/
theorem s_zero_nonvanishing_counterexample_three_quarters :
    (0 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) ≤ 2 ∧
    let z : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, ((1 / Real.sqrt 2 : ℝ) : ℂ)]
    let w : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, ((-(1 / Real.sqrt 2) : ℝ) : ℂ)]
    z ∈ hartogsTriangle (3 / 4 : ℝ) ∧ w ∈ hartogsTriangle (3 / 4 : ℝ) ∧
      Complex.bergmanKernel volume (hartogsTriangle (3 / 4 : ℝ)) z w = 0 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  dsimp only
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_gt1 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hr_pos : 0 < 1 / Real.sqrt 2 := one_div_pos.mpr hsqrt_pos
  have hr_lt1 : 1 / Real.sqrt 2 < 1 := (div_lt_one hsqrt_pos).mpr hsqrt_gt1
  have hnorm_z : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ = 1 / Real.sqrt 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hnorm_w : ‖((-(1 / Real.sqrt 2) : ℝ) : ℂ)‖ = 1 / Real.sqrt 2 := by
    rw [Complex.ofReal_neg, norm_neg, hnorm_z]
  have hz₂ : 0 < ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ∧ ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ < 1 := by
    rw [hnorm_z]; exact ⟨hr_pos, hr_lt1⟩
  have hw₂ : 0 < ‖((-(1 / Real.sqrt 2) : ℝ) : ℂ)‖ ∧ ‖((-(1 / Real.sqrt 2) : ℝ) : ℂ)‖ < 1 := by
    rw [hnorm_w]; exact ⟨hr_pos, hr_lt1⟩
  have hz_mem : WithLp.toLp 2 ![0, ((1 / Real.sqrt 2 : ℝ) : ℂ)] ∈ hartogsTriangle (3 / 4 : ℝ) := by
    rw [mem_hartogsTriangle_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero,
      Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0), hnorm_z]
    exact ⟨hr_pos, hr_lt1⟩
  have hw_mem : WithLp.toLp 2 ![0, ((-(1 / Real.sqrt 2) : ℝ) : ℂ)] ∈
      hartogsTriangle (3 / 4 : ℝ) := by
    rw [mem_hartogsTriangle_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero,
      Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0), hnorm_w]
    exact ⟨hr_pos, hr_lt1⟩
  refine ⟨hz_mem, hw_mem, ?_⟩
  have htrue := bergmanKernel_hartogsTriangle_s_zero (by norm_num : (0 : ℝ) < 3 / 4) hz₂ hw₂
  dsimp only at htrue
  have hceil : Nat.ceil (1 / (3 / 4 : ℝ)) = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  rw [hceil] at htrue
  rw [htrue]
  have hprod : ((1 / Real.sqrt 2 : ℝ) : ℂ) * conj ((-(1 / Real.sqrt 2) : ℝ) : ℂ) =
      -(1 / 2 : ℂ) := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
    have hR : (1 / Real.sqrt 2) * -(1 / Real.sqrt 2) = -(1 / 2 : ℝ) := by
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [mul_inv_cancel₀ hsqrt_pos.ne',
        show (1 / Real.sqrt 2) * -(1 / Real.sqrt 2) = -((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) by ring,
        show (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * (Real.sqrt 2 ^ 2) = 1 by
          field_simp [hsqrt_pos.ne']]
    rw [hR]; push_cast; rfl
  rw [hprod]
  have hnum : ((((1 : ℝ) - ((2 - 1 : ℕ) : ℝ) * (3 / 4 : ℝ) : ℝ) : ℂ) +
      (((((2 - 1 : ℕ) : ℝ) + 1) * (3 / 4 : ℝ) - 1 : ℝ) : ℂ) * (-(1 / 2 : ℂ))) = 0 := by
    push_cast; norm_num
  rw [hnum, zero_div]

end Papers.arxiv_2505_20489

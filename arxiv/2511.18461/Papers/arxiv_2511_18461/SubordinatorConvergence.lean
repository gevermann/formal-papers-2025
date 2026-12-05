module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longyu Wu, Ji Shu, "Limiting behavior of
   inertial manifolds for stochastic differential equations driven by non-Gaussian Levy noise",
   arXiv:2511.18461 (v1), https://arxiv.org/abs/2511.18461. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2511_18461.SubordinatedLevySpace

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Covariance
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.PointProcess.Poisson.Finite
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.RandomMeasure.LaplaceFunctional

/-!
# $L^q$ Uniform Convergence of the Coupled Subordinator

Proves $L^q$ uniform convergence of the coupled $(\alpha/2)$-stable subordinator
`coupledSubordinator` to the identity map on $[-T, T]$ as $\alpha \to 2^-$ for $q \in (0, 1)$,
supporting Lemma 3.2 (`\label{lem:3-2.2}`) of Wu and Shu (`arXiv:2511.18461v1`).
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2511_18461

/-! ### 2. $L^q$ Uniform Convergence of the Coupled Subordinator as $\alpha \to 2^-$ -/

section SubordinatorConvergence

private lemma lintegral_rpow_setLIntegral_le {A : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    (hAfin : prmIntensity A < ∞) {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∫⁻ π, (∫⁻ x in A, f x ∂π) ^ q ∂prmMeasure ≤ ∫⁻ x in A, (f x) ^ q ∂prmIntensity := by
  have hsum_dirac (n : ℕ) (x : ℕ → ℝ × ℝ) {h : ℝ × ℝ → ℝ≥0∞} (hh : Measurable h) :
      (∫⁻ p, h p ∂(∑ i ∈ Finset.range n, Measure.dirac (x i))) =
        ∑ i ∈ Finset.range n, h (x i) := by
    induction n with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, lintegral_add_measure, ih,
          lintegral_dirac' _ hh]
  have hrpow_sum (n : ℕ) (a : ℕ → ℝ≥0∞) :
      (∑ i ∈ Finset.range n, a i) ^ q ≤ ∑ i ∈ Finset.range n, (a i) ^ q := by
    induction n with
    | zero => simp [ENNReal.zero_rpow_of_pos hq0]
    | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        exact (ENNReal.rpow_add_le_add_rpow _ _ hq0.le hq1).trans (add_le_add_left ih _)
  let resA : Measure (ℝ × ℝ) → Measure (ℝ × ℝ) := fun π ↦ π.restrict A
  have hresA : Measurable resA :=
    Measure.measurable_measure.mpr fun s hs ↦ by
      simp_rw [resA, Measure.restrict_apply hs]
      exact Measure.measurable_measure.mp measurable_id _ (hs.inter hA)
  let g : Measure (ℝ × ℝ) → ℝ≥0∞ := fun ξ ↦ (∫⁻ x, f x ∂ξ) ^ q
  let g1 : Measure (ℝ × ℝ) → ℝ≥0∞ := fun ξ ↦ ∫⁻ x, (f x) ^ q ∂ξ
  have hg : Measurable g := (Measure.measurable_lintegral hf).pow_const q
  have hg1 : Measurable g1 := Measure.measurable_lintegral (hf.pow_const q)
  have hmap_res :
      Measure.map resA prmIntensity.poissonLaw = (prmIntensity.restrict A).poissonLaw := by
    have hP_res : TauCeti.Probability.IsPoissonRandomMeasure prmIntensity.poissonLaw resA
        (prmIntensity.restrict A) := by
      refine TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional hresA fun h hh ↦ ?_
      change prmIntensity.poissonLaw.laplaceFunctional (fun ω ↦ (id ω).restrict A) h = _
      rw [Measure.laplaceFunctional_restrict prmIntensity.poissonLaw id hA h,
        Measure.laplaceFunctional_poissonLaw prmIntensity (hh.indicator hA)]
      congr 2; rw [← lintegral_indicator hA]
      exact lintegral_congr fun x ↦ by
        by_cases hx : x ∈ A <;> simp [hx]
    exact hP_res.map_eq_poissonLaw
  change (∫⁻ π, g (resA π) ∂prmMeasure) ≤ _
  rw [prmMeasure_def, ← lintegral_map hg hresA, hmap_res]
  let μ : Measure (ℝ × ℝ) := prmIntensity.restrict A
  have hμ_fin : IsFiniteMeasure μ := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hlaw_fin : μ.poissonLaw = μ.finitePoissonLawOf := by
    have hP_fin : TauCeti.Probability.IsPoissonRandomMeasure μ.finitePoissonLawOf id μ :=
      TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id
        fun h hh ↦ Measure.laplaceFunctional_finitePoissonLawOf μ hh
    simpa [Measure.map_id] using hP_fin.map_eq_poissonLaw.symm
  change (∫⁻ ξ, g ξ ∂μ.poissonLaw) ≤ ∫⁻ x, (f x) ^ q ∂μ
  by_cases hμ0 : μ univ = 0
  · have hμ_zero : μ = 0 := Measure.measure_univ_eq_zero.mp hμ0
    have hlaw_zero : μ.poissonLaw = Measure.dirac 0 := by
      rw [hlaw_fin, Measure.finitePoissonLawOf_def]
      have h0 : (μ univ).toNNReal = 0 := by simp [hμ0]
      rw [h0, TauCeti.Probability.finitePoissonLaw_zero]
    rw [hlaw_zero, lintegral_dirac' _ hg, hμ_zero]
    simp [g, ENNReal.zero_rpow_of_pos hq0]
  · let r : ℝ≥0 := (μ univ).toNNReal
    let Q : Measure (ℝ × ℝ) := (μ univ)⁻¹ • μ
    have hQ : IsProbabilityMeasure Q :=
      ⟨by simp [Q, ENNReal.inv_mul_cancel hμ0 (measure_lt_top μ univ).ne]⟩
    have hstep : (∫⁻ ξ, g ξ ∂μ.poissonLaw) ≤ ∫⁻ ξ, g1 ξ ∂μ.poissonLaw := by
      rw [hlaw_fin, Measure.finitePoissonLawOf_def μ,
        TauCeti.Probability.lintegral_finitePoissonLaw r Q hg,
        TauCeti.Probability.lintegral_finitePoissonLaw r Q hg1]
      refine lintegral_mono fun n ↦ lintegral_mono fun x ↦ ?_
      dsimp only [g, g1]
      rw [hsum_dirac n x hf, hsum_dirac n x (hf.pow_const q)]
      exact hrpow_sum n fun i ↦ f (x i)
    have hPμ := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw μ
    have heq : (∫⁻ ξ, g1 ξ ∂μ.poissonLaw) = ∫⁻ x, (f x) ^ q ∂μ := by
      simpa only [id_eq, g1] using hPμ.lintegral_lintegral_eq (hf.pow_const q)
    exact hstep.trans_eq heq

private lemma lintegral_Ioc_rpow_le {a p : ℝ} (ha : 0 < a) (hp : -1 < p) :
    ∫⁻ y in Ioc 0 a, ENNReal.ofReal (y ^ p) ≤ ENNReal.ofReal (a ^ (p + 1) / (p + 1)) := by
  have hsub : Ioc 0 a ⊆ Ioo 0 a ∪ {a} := fun y hy ↦
    hy.2.lt_or_eq.imp (fun hlt ↦ ⟨hy.1, hlt⟩) id
  have hsing : (∫⁻ y in ({a} : Set ℝ), ENNReal.ofReal (y ^ p)) = 0 :=
    setLIntegral_measure_zero _ _ (measure_singleton a)
  have hint : IntegrableOn (fun y : ℝ ↦ y ^ p) (Ioo 0 a) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff ha).mpr hp
  have hval : ∫ y in Ioo 0 a, y ^ p = a ^ (p + 1) / (p + 1) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha.le,
      integral_rpow (Or.inl hp), Real.zero_rpow (by linarith : p + 1 ≠ 0), sub_zero]
  calc ∫⁻ y in Ioc 0 a, ENNReal.ofReal (y ^ p)
      ≤ (∫⁻ y in Ioo 0 a, ENNReal.ofReal (y ^ p)) +
          ∫⁻ y in ({a} : Set ℝ), ENNReal.ofReal (y ^ p) :=
        (lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)
    _ = ENNReal.ofReal (a ^ (p + 1) / (p + 1)) := by
        rw [hsing, add_zero, ← hval, ← ofReal_integral_eq_lintegral_ofReal hint
          (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ Real.rpow_nonneg hy.1.le p)]

private lemma lintegral_Ioi_rpow_eq {a p : ℝ} (ha : 0 < a) (hp : p < -1) :
    ∫⁻ y in Ioi a, ENNReal.ofReal (y ^ p) = ENNReal.ofReal (-a ^ (p + 1) / (p + 1)) := by
  have hint : IntegrableOn (fun y : ℝ ↦ y ^ p) (Ioi a) := integrableOn_Ioi_rpow_of_lt hp ha
  rw [← integral_Ioi_rpow_of_lt hp ha, ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun y (hy : a < y) ↦
      Real.rpow_nonneg (ha.trans hy).le p)]

private lemma rpow_le_sq_div_aux {q c x : ℝ} (hq0 : 0 < q) (hq2 : q ≤ 2) (hc : 0 < c)
    (hx : 0 ≤ x) :
    x ^ q ≤ c ^ q * (1 + x ^ 2 / c ^ 2) := by
  rcases le_or_gt x c with hle | hgt
  · calc x ^ q ≤ c ^ q := Real.rpow_le_rpow hx hle hq0.le
      _ ≤ c ^ q * (1 + x ^ 2 / c ^ 2) :=
          le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  · have h1 : 1 ≤ x / c := (one_le_div hc).mpr hgt.le
    calc x ^ q = (c * (x / c)) ^ q := by rw [mul_div_cancel₀ _ hc.ne']
      _ = c ^ q * (x / c) ^ q := Real.mul_rpow hc.le (by positivity)
      _ ≤ c ^ q * (x / c) ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 hq2) (by positivity)
      _ = c ^ q * (x ^ 2 / c ^ 2) := by rw [Real.rpow_two, div_pow]
      _ ≤ c ^ q * (1 + x ^ 2 / c ^ 2) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

private lemma integrable_and_tendsto_pos_sub_coupledSubordinator_rpow {q r : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) :
    (∀ α ∈ Ioo (max 1 (2 * q)) 2,
      Integrable (fun π ↦ |coupledSubordinator α r π - r| ^ q) prmMeasure) ∧
      Tendsto (fun α ↦ ∫ π, |coupledSubordinator α r π - r| ^ q ∂prmMeasure) (𝓝[<] 2) (𝓝 0) := by
  classical
  have hcore : ∀ {α : ℝ}, max 1 (2 * q) < α → α < 2 →
      Integrable (fun π ↦ |coupledSubordinator α r π - r| ^ q) prmMeasure ∧
        ∫ π, |coupledSubordinator α r π - r| ^ q ∂prmMeasure ≤
          r / ((1 - 2 * q / α) * Real.Gamma (1 - α / 2)) +
            2 * (r * (α / (4 - α)) / Real.Gamma (1 - α / 2) + (2 - α) ^ 2) ^ (q / 2) +
            |r * (α / (2 * Real.Gamma (2 - α / 2))) - r| ^ q := by
    intro α hα_lo hα2
    have hα1 : 1 < α := (le_max_left 1 (2 * q)).trans_lt hα_lo
    have h2q : 2 * q < α := (le_max_right 1 (2 * q)).trans_lt hα_lo
    let γ : ℝ := Real.Gamma (1 - α / 2)
    have hγ : 0 < γ := Real.Gamma_pos_of_pos (by linarith)
    let yα : ℝ := γ⁻¹
    have hyα : 0 < yα := inv_pos.mpr hγ
    have hgam_step : Real.Gamma (2 - α / 2) = (1 - α / 2) * γ := by
      simpa [γ, show 2 - α / 2 = (1 - α / 2) + 1 by ring] using
        Real.Gamma_add_one (by linarith : 1 - α / 2 ≠ 0)
    let A : Set (ℝ × ℝ) := Ioc 0 r ×ˢ Ioc 0 yα
    let B : Set (ℝ × ℝ) := Ioc 0 r ×ˢ Ioi yα
    have hA : MeasurableSet A := measurableSet_Ioc.prod measurableSet_Ioc
    have hB : MeasurableSet B := measurableSet_Ioc.prod measurableSet_Ioi
    have hm_jmp : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (subordinatorJump α p.2)) :=
      ((measurable_subordinatorJump_right α).comp measurable_snd).ennreal_ofReal
    -- Large jumps on A = (0, r] × (0, yα]
    have hAfin : prmIntensity A < ∞ := by
      rw [prmIntensity_Ioc_prod measurableSet_Ioc,
        inter_eq_left.mpr Ioc_subset_Ioi_self, Real.volume_Ioc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hLA_bd : ∫⁻ π, (∫⁻ p in A, ENNReal.ofReal (subordinatorJump α p.2) ∂π) ^ q ∂prmMeasure ≤
        ENNReal.ofReal (r / ((1 - 2 * q / α) * γ)) := by
      refine (lintegral_rpow_setLIntegral_le hA hAfin hm_jmp hq.1 hq.2.le).trans ?_
      rw [prmIntensity_def, setLIntegral_prod _ (hm_jmp.pow_const q).aemeasurable]
      simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
      rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self]
      have hcongr : ∫⁻ y in Ioc 0 yα, (ENNReal.ofReal (subordinatorJump α y)) ^ q =
          ENNReal.ofReal (γ ^ (-2 * q / α)) *
            ∫⁻ y in Ioc 0 yα, ENNReal.ofReal (y ^ (-2 * q / α)) := by
        calc ∫⁻ y in Ioc 0 yα, (ENNReal.ofReal (subordinatorJump α y)) ^ q
            = ∫⁻ y in Ioc 0 yα, ENNReal.ofReal (γ ^ (-2 * q / α)) *
                ENNReal.ofReal (y ^ (-2 * q / α)) := by
              refine setLIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
              rw [ENNReal.ofReal_rpow_of_nonneg (subordinatorJump_nonneg α y) hq.1.le,
                subordinatorJump_of_mem (by linarith) hα2 hy.1,
                ← Real.rpow_mul (mul_nonneg hγ.le hy.1.le),
                show (-2 / α) * q = -2 * q / α by ring, Real.mul_rpow hγ.le hy.1.le,
                ENNReal.ofReal_mul (by positivity)]
          _ = ENNReal.ofReal (γ ^ (-2 * q / α)) *
                ∫⁻ y in Ioc 0 yα, ENNReal.ofReal (y ^ (-2 * q / α)) :=
              lintegral_const_mul _ (measurable_id.pow_const _).ennreal_ofReal
      have hp_gt : -1 < -2 * q / α := by
        rw [lt_div_iff₀ (by linarith : 0 < α)]; linarith
      rw [hcongr, mul_comm _ (ENNReal.ofReal r), ← mul_assoc]
      refine (mul_le_mul_of_nonneg_left (lintegral_Ioc_rpow_le hyα hp_gt) zero_le).trans_eq ?_
      rw [← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hy_pow : γ ^ (-2 * q / α) * yα ^ (-2 * q / α + 1) = γ⁻¹ := by
        dsimp only [yα]
        rw [Real.inv_rpow hγ.le, ← Real.rpow_neg hγ.le, ← Real.rpow_add hγ]
        ring_nf; exact Real.rpow_neg_one γ
      have hden_q : 1 - 2 * q / α ≠ 0 := by
        have : 2 * q / α < 1 := (div_lt_one (by linarith : 0 < α)).mpr h2q
        linarith
      calc r * γ ^ (-2 * q / α) * (yα ^ (-2 * q / α + 1) / (-2 * q / α + 1))
          = r * (γ ^ (-2 * q / α) * yα ^ (-2 * q / α + 1)) / (1 - 2 * q / α) := by ring
        _ = r / ((1 - 2 * q / α) * γ) := by
            rw [hy_pow]; field_simp [hγ.ne', hden_q]
    let L_fn : Measure (ℝ × ℝ) → ℝ :=
      fun π ↦ ((∫⁻ p in A, ENNReal.ofReal (subordinatorJump α p.2) ∂π) ^ q).toReal
    have hm_A_lint : Measurable (fun π : Measure (ℝ × ℝ) ↦
        ∫⁻ p in A, ENNReal.ofReal (subordinatorJump α p.2) ∂π) := by
      simp_rw [← lintegral_indicator hA]
      exact Measure.measurable_lintegral (hm_jmp.indicator hA)
    have hL_lt_top : ∫⁻ π, (∫⁻ p in A, ENNReal.ofReal (subordinatorJump α p.2) ∂π) ^ q
        ∂prmMeasure < ∞ := hLA_bd.trans_lt ENNReal.ofReal_lt_top
    have hL_int : Integrable L_fn prmMeasure :=
      integrable_toReal_of_lintegral_ne_top (hm_A_lint.pow_const q).aemeasurable hL_lt_top.ne
    have hL_val : ∫ π, L_fn π ∂prmMeasure ≤ r / ((1 - 2 * q / α) * γ) := by
      rw [integral_toReal (hm_A_lint.pow_const q).aemeasurable
        (ae_lt_top (hm_A_lint.pow_const q) hL_lt_top.ne)]
      have hpos_rhs : 0 ≤ r / ((1 - 2 * q / α) * γ) := by
        have : 0 < 1 - 2 * q / α := by rw [sub_pos, div_lt_one (by linarith)]; exact h2q
        positivity
      exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hLA_bd).trans_eq
        (ENNReal.toReal_ofReal hpos_rhs)
    -- Small jumps on B = (0, r] × (yα, ∞)
    let fB : ℝ × ℝ → ℝ≥0∞ := B.indicator (fun p ↦ ENNReal.ofReal (subordinatorJump α p.2))
    have hfB : Measurable fB := hm_jmp.indicator hB
    have hP := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw prmIntensity
    have hmB_eq : (∫⁻ p, fB p ∂prmIntensity) =
        ENNReal.ofReal (r * (α / (2 * Real.Gamma (2 - α / 2)))) := by
      rw [lintegral_indicator hB, prmIntensity_def, setLIntegral_prod _ hm_jmp.aemeasurable]
      simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
      rw [Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_left.mpr (Ioi_subset_Ioi hyα.le)]
      have hcongr : ∫⁻ y in Ioi yα, ENNReal.ofReal (subordinatorJump α y) =
          ENNReal.ofReal (γ ^ (-2 / α)) * ∫⁻ y in Ioi yα, ENNReal.ofReal (y ^ (-2 / α)) := by
        calc ∫⁻ y in Ioi yα, ENNReal.ofReal (subordinatorJump α y)
            = ∫⁻ y in Ioi yα, ENNReal.ofReal (γ ^ (-2 / α)) * ENNReal.ofReal (y ^ (-2 / α)) := by
              refine setLIntegral_congr_fun measurableSet_Ioi fun y (hy : yα < y) ↦ ?_
              rw [subordinatorJump_of_mem (by linarith) hα2 (hyα.trans hy),
                Real.mul_rpow hγ.le (hyα.trans hy).le, ENNReal.ofReal_mul (by positivity)]
          _ = ENNReal.ofReal (γ ^ (-2 / α)) * ∫⁻ y in Ioi yα, ENNReal.ofReal (y ^ (-2 / α)) :=
              lintegral_const_mul _ (measurable_id.pow_const _).ennreal_ofReal
      have hp1_lt : -2 / α < -1 := by rw [div_lt_iff₀ (by linarith)]; linarith
      rw [hcongr, lintegral_Ioi_rpow_eq hyα hp1_lt, mul_comm _ (ENNReal.ofReal r),
        ← mul_assoc, ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hy_pow : γ ^ (-2 / α) * yα ^ (-2 / α + 1) = γ⁻¹ := by
        dsimp only [yα]
        rw [Real.inv_rpow hγ.le, ← Real.rpow_neg hγ.le, ← Real.rpow_add hγ]
        ring_nf; exact Real.rpow_neg_one γ
      have hden_ne : 2 * Real.Gamma (2 - α / 2) ≠ 0 :=
        mul_ne_zero two_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne'
      have hden2 : -2 / α + 1 ≠ 0 := by
        have h1 : (-2 : ℝ) / α + 1 = (α - 2) / α := by
          field_simp [show α ≠ 0 by linarith]; ring
        rw [h1]; exact div_ne_zero (by linarith) (by linarith)
      have halg : -r * γ⁻¹ / (-2 / α + 1) = r * (α / (2 * Real.Gamma (2 - α / 2))) := by
        rw [hgam_step]
        have h1 : (-2 : ℝ) / α + 1 = -(2 * (1 - α / 2)) / α := by
          field_simp [show α ≠ 0 by linarith]; ring
        rw [h1]
        field_simp [hγ.ne', show (1 - α / 2) ≠ 0 by linarith, show α ≠ 0 by linarith]
      calc r * γ ^ (-2 / α) * (-yα ^ (-2 / α + 1) / (-2 / α + 1))
          = -r * (γ ^ (-2 / α) * yα ^ (-2 / α + 1)) / (-2 / α + 1) := by ring
        _ = -r * γ⁻¹ / (-2 / α + 1) := by rw [hy_pow]
        _ = r * (α / (2 * Real.Gamma (2 - α / 2))) := halg
    have hvB_eq : (∫⁻ p, fB p ^ 2 ∂prmIntensity) =
        ENNReal.ofReal (r * (α / (4 - α)) / γ) := by
      have hcongr0 : (fun p ↦ fB p ^ 2) =
          B.indicator (fun p ↦ ENNReal.ofReal (subordinatorJump α p.2 ^ 2)) := by
        ext p; by_cases hp : p ∈ B
        · simp [fB, indicator_of_mem hp, ENNReal.ofReal_pow (subordinatorJump_nonneg _ _)]
        · simp [fB, indicator_of_notMem hp]
      have hm_jmp2 : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (subordinatorJump α p.2 ^ 2)) :=
        (((measurable_subordinatorJump_right α).comp measurable_snd).pow_const 2).ennreal_ofReal
      rw [hcongr0, lintegral_indicator hB, prmIntensity_def,
        setLIntegral_prod _ hm_jmp2.aemeasurable]
      simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
      rw [Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_left.mpr (Ioi_subset_Ioi hyα.le)]
      have hcongr : ∫⁻ y in Ioi yα, ENNReal.ofReal (subordinatorJump α y ^ 2) =
          ENNReal.ofReal (γ ^ (-4 / α)) * ∫⁻ y in Ioi yα, ENNReal.ofReal (y ^ (-4 / α)) := by
        calc ∫⁻ y in Ioi yα, ENNReal.ofReal (subordinatorJump α y ^ 2)
            = ∫⁻ y in Ioi yα, ENNReal.ofReal (γ ^ (-4 / α)) * ENNReal.ofReal (y ^ (-4 / α)) := by
              refine setLIntegral_congr_fun measurableSet_Ioi fun y (hy : yα < y) ↦ ?_
              rw [subordinatorJump_of_mem (by linarith) hα2 (hyα.trans hy),
                ← Real.rpow_natCast _ 2,
                ← Real.rpow_mul (mul_nonneg hγ.le (hyα.trans hy).le),
                show (-2 / α) * (2 : ℕ) = -4 / α by push_cast; ring,
                Real.mul_rpow hγ.le (hyα.trans hy).le, ENNReal.ofReal_mul (by positivity)]
          _ = ENNReal.ofReal (γ ^ (-4 / α)) * ∫⁻ y in Ioi yα, ENNReal.ofReal (y ^ (-4 / α)) :=
              lintegral_const_mul _ (measurable_id.pow_const _).ennreal_ofReal
      have hp2_lt : -4 / α < -1 := by rw [div_lt_iff₀ (by linarith)]; linarith
      rw [hcongr, lintegral_Ioi_rpow_eq hyα hp2_lt, mul_comm _ (ENNReal.ofReal r),
        ← mul_assoc, ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hy_pow : γ ^ (-4 / α) * yα ^ (-4 / α + 1) = γ⁻¹ := by
        dsimp only [yα]
        rw [Real.inv_rpow hγ.le, ← Real.rpow_neg hγ.le, ← Real.rpow_add hγ]
        ring_nf; exact Real.rpow_neg_one γ
      have halg4 : -r * γ⁻¹ / (-4 / α + 1) = r * (α / (4 - α)) / γ := by
        have h1 : (-4 : ℝ) / α + 1 = -(4 - α) / α := by
          field_simp [show α ≠ 0 by linarith]; ring
        rw [h1]
        field_simp [hγ.ne', show α ≠ 0 by linarith, show 4 - α ≠ 0 by linarith]
      calc r * γ ^ (-4 / α) * (-yα ^ (-4 / α + 1) / (-4 / α + 1))
          = -r * (γ ^ (-4 / α) * yα ^ (-4 / α + 1)) / (-4 / α + 1) := by ring
        _ = -r * γ⁻¹ / (-4 / α + 1) := by rw [hy_pow]
        _ = r * (α / (4 - α)) / γ := halg4
    let μ_α : ℝ := r * (α / (2 * Real.Gamma (2 - α / 2)))
    let V_α : ℝ := r * (α / (4 - α)) / γ
    have hμ_nn : 0 ≤ μ_α := by
      have : 0 < Real.Gamma (2 - α / 2) := Real.Gamma_pos_of_pos (by linarith)
      positivity
    have hV_nn : 0 ≤ V_α := by
      have : 0 < 4 - α := by linarith
      positivity
    let X_B : Measure (ℝ × ℝ) → ℝ≥0∞ := fun π ↦ ∫⁻ p, fB p ∂π
    have hm_XB : Measurable X_B := Measure.measurable_lintegral hfB
    have hXB_l1 : ∫⁻ π, X_B π ∂prmMeasure = ENNReal.ofReal μ_α := by
      rw [prmMeasure_def]
      exact (show (∫⁻ π, X_B π ∂prmIntensity.poissonLaw) = ∫⁻ p, fB p ∂prmIntensity by
        simpa only [id_eq, X_B] using hP.lintegral_lintegral_eq hfB).trans hmB_eq
    have hXB_l2 : ∫⁻ π, X_B π ^ 2 ∂prmMeasure = ENNReal.ofReal (V_α + μ_α ^ 2) := by
      rw [prmMeasure_def]
      have hsq := hP.lintegral_sq_lintegral hfB
      dsimp only [id_eq] at hsq
      change (∫⁻ π, X_B π ^ 2 ∂prmIntensity.poissonLaw) = _
      rw [hsq, hvB_eq, hmB_eq, ← ENNReal.ofReal_pow hμ_nn 2,
        ← ENNReal.ofReal_add hV_nn (sq_nonneg _)]
    let S_fn : Measure (ℝ × ℝ) → ℝ := fun π ↦ (X_B π).toReal
    have hS_int : Integrable S_fn prmMeasure :=
      integrable_toReal_of_lintegral_ne_top hm_XB.aemeasurable
        (hXB_l1 ▸ ENNReal.ofReal_lt_top.ne)
    have hS2_int : Integrable (fun π ↦ S_fn π ^ 2) prmMeasure := by
      have h := integrable_toReal_of_lintegral_ne_top (hm_XB.pow_const 2).aemeasurable
        (hXB_l2 ▸ ENNReal.ofReal_lt_top.ne)
      simpa only [ENNReal.toReal_pow] using h
    have hS_mean : ∫ π, S_fn π ∂prmMeasure = μ_α := by
      rw [integral_toReal hm_XB.aemeasurable
        (ae_lt_top hm_XB (hXB_l1 ▸ ENNReal.ofReal_lt_top.ne)),
        hXB_l1, ENNReal.toReal_ofReal hμ_nn]
    have hS2_mean : ∫ π, S_fn π ^ 2 ∂prmMeasure = V_α + μ_α ^ 2 := by
      have h := integral_toReal (hm_XB.pow_const 2).aemeasurable
        (ae_lt_top (hm_XB.pow_const 2) (hXB_l2 ▸ ENNReal.ofReal_lt_top.ne))
      simp only [ENNReal.toReal_pow] at h
      rw [h, hXB_l2, ENNReal.toReal_ofReal (add_nonneg hV_nn (sq_nonneg _))]
    have hvar_int : Integrable (fun π ↦ (S_fn π - μ_α) ^ 2) prmMeasure := by
      have hlin : (fun π ↦ (S_fn π - μ_α) ^ 2) =
          fun π ↦ S_fn π ^ 2 - 2 * μ_α * S_fn π + μ_α ^ 2 := by ext π; ring
      rw [hlin]
      exact (hS2_int.sub (hS_int.const_mul (2 * μ_α))).add (integrable_const _)
    have hvar_eq : ∫ π, (S_fn π - μ_α) ^ 2 ∂prmMeasure = V_α := by
      have hlin (π : Measure (ℝ × ℝ)) :
          (S_fn π - μ_α) ^ 2 = (S_fn π ^ 2 - 2 * μ_α * S_fn π) + μ_α ^ 2 := by ring
      have hsub_int : Integrable (fun π ↦ S_fn π ^ 2 - 2 * μ_α * S_fn π) prmMeasure :=
        hS2_int.sub (hS_int.const_mul (2 * μ_α))
      have hmul_int : Integrable (fun π ↦ 2 * μ_α * S_fn π) prmMeasure :=
        hS_int.const_mul (2 * μ_α)
      simp_rw [hlin]
      rw [integral_add hsub_int (integrable_const (μ_α ^ 2)),
        integral_sub hS2_int hmul_int, integral_const_mul,
        integral_const, probReal_univ, one_smul, hS2_mean, hS_mean]
      ring
    let c : ℝ := Real.sqrt (V_α + (2 - α) ^ 2)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos hV_nn (by positivity))
    have hc_sq : c ^ 2 = V_α + (2 - α) ^ 2 := Real.sq_sqrt (by positivity)
    have hSq_pt (π : Measure (ℝ × ℝ)) :
        |S_fn π - μ_α| ^ q ≤ c ^ q * (1 + (S_fn π - μ_α) ^ 2 / c ^ 2) := by
      simpa only [sq_abs] using
        rpow_le_sq_div_aux hq.1 (by linarith [hq.2]) hc_pos (abs_nonneg _)
    have hm_Sq : Measurable (fun π ↦ |S_fn π - μ_α| ^ q) :=
      (continuous_abs.measurable.comp (hm_XB.ennreal_toReal.sub measurable_const)).pow_const q
    have hSq_maj : Integrable (fun π ↦ c ^ q * (1 + (S_fn π - μ_α) ^ 2 / c ^ 2)) prmMeasure :=
      ((integrable_const 1).add (hvar_int.div_const (c ^ 2))).const_mul (c ^ q)
    have hSq_int : Integrable (fun π ↦ |S_fn π - μ_α| ^ q) prmMeasure :=
      hSq_maj.mono' hm_Sq.aestronglyMeasurable (.of_forall fun π ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; exact hSq_pt π)
    have hSq_bd : ∫ π, |S_fn π - μ_α| ^ q ∂prmMeasure ≤
        2 * (V_α + (2 - α) ^ 2) ^ (q / 2) := by
      have hc_rpow : c ^ q = (V_α + (2 - α) ^ 2) ^ (q / 2) := by
        dsimp only [c]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), show 1 / 2 * q = q / 2 by ring]
      calc ∫ π, |S_fn π - μ_α| ^ q ∂prmMeasure
          ≤ ∫ π, c ^ q * (1 + (S_fn π - μ_α) ^ 2 / c ^ 2) ∂prmMeasure :=
            integral_mono hSq_int hSq_maj hSq_pt
        _ = c ^ q * (1 + V_α / c ^ 2) := by
            rw [integral_const_mul, integral_add (integrable_const 1) (hvar_int.div_const _),
              integral_const, probReal_univ, one_smul, integral_div, hvar_eq]
        _ ≤ c ^ q * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hle1 : V_α / c ^ 2 ≤ 1 :=
              (div_le_one (sq_pos_of_pos hc_pos)).mpr (hc_sq ▸ le_add_of_nonneg_right (sq_nonneg _))
            linarith
        _ = 2 * (V_α + (2 - α) ^ 2) ^ (q / 2) := by rw [hc_rpow]; ring
    -- Combine L_fn, |S_fn - μ_α|^q, and |μ_α - r|^q on goodPRMSet
    have hm_sub : Measurable (fun π ↦ |coupledSubordinator α r π - r| ^ q) :=
      (continuous_abs.measurable.comp
        ((measurable_uncurry_coupledSubordinator.comp
          ((measurable_const (a := (α, r))).prodMk measurable_id)).sub
            measurable_const)).pow_const q
    have hae_le : ∀ᵐ π ∂prmMeasure, |coupledSubordinator α r π - r| ^ q ≤
        L_fn π + |S_fn π - μ_α| ^ q + |μ_α - r| ^ q := by
      filter_upwards [ae_mem_goodPRMSet] with π hπ
      have hv : 1 < α ∧ α < 2 ∧ π ∈ goodPRMSet := ⟨hα1, hα2, hπ⟩
      have hfin := setLIntegral_subordinatorJump_lt_top hα1 hα2 hπ 0 r
      have hpart : Ioc 0 r ×ˢ Ioi (0 : ℝ) = A ∪ B := by
        ext ⟨t, y⟩
        simp only [A, B, mem_prod, mem_Ioc, mem_Ioi, mem_union]
        exact ⟨fun ⟨ht, hy⟩ ↦ (le_or_gt y yα).imp (fun hle ↦ ⟨ht, hy, hle⟩) (fun hgt ↦ ⟨ht, hgt⟩),
          fun h ↦ h.elim (fun ⟨ht, hy, _⟩ ↦ ⟨ht, hy⟩) (fun ⟨ht, hgt⟩ ↦ ⟨ht, hyα.trans hgt⟩)⟩
      have hdisj : Disjoint A B :=
        Disjoint.set_prod_right
          (disjoint_left.mpr fun _ (h1 : _ ∈ Ioc 0 yα) (h2 : _ ∈ Ioi yα) ↦ not_lt_of_ge h1.2 h2) _ _
      have hfinA : (∫⁻ p in A, ENNReal.ofReal (subordinatorJump α p.2) ∂π) ≠ ∞ :=
        ((lintegral_mono_set (hpart ▸ subset_union_left)).trans_lt hfin).ne
      have hfinB : (∫⁻ p in B, ENNReal.ofReal (subordinatorJump α p.2) ∂π) ≠ ∞ :=
        ((lintegral_mono_set (hpart ▸ subset_union_right)).trans_lt hfin).ne
      have hsplit_sub : coupledSubordinator α r π =
          (∫⁻ p in A, ENNReal.ofReal (subordinatorJump α p.2) ∂π).toReal + S_fn π := by
        rw [coupledSubordinator_eq_nonneg hα1 hα2 hπ hr.le, hpart,
          lintegral_union hB hdisj, ENNReal.toReal_add hfinA hfinB]
        congr 1
        dsimp only [S_fn, X_B, fB]
        rw [lintegral_indicator hB]
      let lA : ℝ := (∫⁻ p in A, ENNReal.ofReal (subordinatorJump α p.2) ∂π).toReal
      have hlA_nn : 0 ≤ lA := ENNReal.toReal_nonneg
      have hlA_rpow : lA ^ q = L_fn π := ENNReal.toReal_rpow _ q
      have htri : |coupledSubordinator α r π - r| ≤ lA + |S_fn π - μ_α| + |μ_α - r| := by
        rw [hsplit_sub]
        have heq : lA + S_fn π - r = (lA + (S_fn π - μ_α)) + (μ_α - r) := by ring
        rw [heq]
        have hstep1 : |lA + (S_fn π - μ_α)| ≤ lA + |S_fn π - μ_α| := by
          calc |lA + (S_fn π - μ_α)| ≤ |lA| + |S_fn π - μ_α| := abs_add_le lA (S_fn π - μ_α)
            _ = lA + |S_fn π - μ_α| := by rw [abs_of_nonneg hlA_nn]
        exact (abs_add_le (lA + (S_fn π - μ_α)) (μ_α - r)).trans (add_le_add hstep1 le_rfl)
      calc |coupledSubordinator α r π - r| ^ q
          ≤ (lA + |S_fn π - μ_α| + |μ_α - r|) ^ q :=
            Real.rpow_le_rpow (abs_nonneg _) htri hq.1.le
        _ ≤ (lA + |S_fn π - μ_α|) ^ q + |μ_α - r| ^ q :=
            Real.rpow_add_le_add_rpow (add_nonneg hlA_nn (abs_nonneg _)) (abs_nonneg _)
              hq.1.le hq.2.le
        _ ≤ lA ^ q + |S_fn π - μ_α| ^ q + |μ_α - r| ^ q :=
            add_le_add
              (Real.rpow_add_le_add_rpow hlA_nn (abs_nonneg (S_fn π - μ_α)) hq.1.le hq.2.le)
              le_rfl
        _ = L_fn π + |S_fn π - μ_α| ^ q + |μ_α - r| ^ q := by rw [hlA_rpow]
    have hmaj_int : Integrable
        (fun π ↦ L_fn π + |S_fn π - μ_α| ^ q + |μ_α - r| ^ q) prmMeasure :=
      (hL_int.add hSq_int).add (integrable_const _)
    have hint_tot : Integrable (fun π ↦ |coupledSubordinator α r π - r| ^ q) prmMeasure :=
      hmaj_int.mono' hm_sub.aestronglyMeasurable (by
        filter_upwards [hae_le] with π hle
        rw [Real.norm_of_nonneg (by positivity)]; exact hle)
    refine ⟨hint_tot, ?_⟩
    have hsum_int : ∫ π, (L_fn π + |S_fn π - μ_α| ^ q + |μ_α - r| ^ q) ∂prmMeasure =
        (∫ π, L_fn π ∂prmMeasure) + (∫ π, |S_fn π - μ_α| ^ q ∂prmMeasure) +
          |μ_α - r| ^ q := by
      have hLS : Integrable (fun π ↦ L_fn π + |S_fn π - μ_α| ^ q) prmMeasure :=
        hL_int.add hSq_int
      rw [integral_add hLS (integrable_const (|μ_α - r| ^ q)),
        integral_add hL_int hSq_int, integral_const, probReal_univ, one_smul]
    calc ∫ π, |coupledSubordinator α r π - r| ^ q ∂prmMeasure
        ≤ ∫ π, (L_fn π + |S_fn π - μ_α| ^ q + |μ_α - r| ^ q) ∂prmMeasure :=
          integral_mono_ae hint_tot hmaj_int hae_le
      _ = (∫ π, L_fn π ∂prmMeasure) + (∫ π, |S_fn π - μ_α| ^ q ∂prmMeasure) +
            |μ_α - r| ^ q := hsum_int
      _ ≤ r / ((1 - 2 * q / α) * γ) + 2 * (V_α + (2 - α) ^ 2) ^ (q / 2) +
            |μ_α - r| ^ q := add_le_add (add_le_add hL_val hSq_bd) le_rfl
  refine ⟨fun α hα ↦ (hcore hα.1 hα.2).1, ?_⟩
  -- Show the deterministic majorant tends to 0 as α → 2⁻
  have hgam_lim : Tendsto (fun α : ℝ ↦ Real.Gamma (2 - α / 2)) (𝓝[<] 2) (𝓝 1) := by
    have hcont : ContinuousAt Real.Gamma 1 :=
      (Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
    have h1 : Tendsto (fun α : ℝ ↦ 2 - α / 2) (𝓝 2) (𝓝 (2 - (2 : ℝ) / 2)) :=
      tendsto_const_nhds.sub (tendsto_id.div_const 2)
    norm_num at h1
    exact Real.Gamma_one ▸ hcont.tendsto.comp (h1.mono_left nhdsWithin_le_nhds)
  have hinv_gam : Tendsto (fun α : ℝ ↦ (Real.Gamma (1 - α / 2))⁻¹) (𝓝[<] 2) (𝓝 0) := by
    have h1 : Tendsto (fun α : ℝ ↦ (1 - α / 2) / Real.Gamma (2 - α / 2)) (𝓝[<] 2) (𝓝 0) := by
      have hn : Tendsto (fun α : ℝ ↦ 1 - α / 2) (𝓝 2) (𝓝 (1 - (2 : ℝ) / 2)) :=
        tendsto_const_nhds.sub (tendsto_id.div_const 2)
      norm_num at hn
      have hdiv := (hn.mono_left (nhdsWithin_le_nhds (s := Iio 2))).div hgam_lim one_ne_zero
      rw [zero_div] at hdiv
      exact hdiv.congr fun _ ↦ rfl
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_two] with α ⟨hα0, hα2⟩
    have hs : 1 - α / 2 ≠ 0 := by linarith
    have hgam : Real.Gamma (2 - α / 2) = (1 - α / 2) * Real.Gamma (1 - α / 2) := by
      simpa [show 2 - α / 2 = (1 - α / 2) + 1 by ring] using Real.Gamma_add_one hs
    have hg_ne : Real.Gamma (1 - α / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [hgam]; field_simp [hs, hg_ne]
  have hid_lt : Tendsto (fun α : ℝ ↦ α) (𝓝[<] 2) (𝓝 2) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht1 : Tendsto (fun α : ℝ ↦ r / ((1 - 2 * q / α) * Real.Gamma (1 - α / 2)))
      (𝓝[<] 2) (𝓝 0) := by
    have hden : Tendsto (fun α : ℝ ↦ 1 - 2 * q / α) (𝓝[<] 2) (𝓝 (1 - q)) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := 2 * q)).div hid_lt two_ne_zero)
      simpa [show 2 * q / 2 = q by ring] using h
    have h := ((tendsto_const_nhds (x := r)).div hden (by linarith [hq.2])).mul hinv_gam
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT
        (max_lt (by norm_num : (1 : ℝ) < 2) (by linarith [hq.2] : 2 * q < 2))]
      with α ⟨hα, _⟩
    have hα0 : α ≠ 0 := by linarith [le_max_left (1 : ℝ) (2 * q)]
    change r / (1 - 2 * q / α) * (Real.Gamma (1 - α / 2))⁻¹ = _
    field_simp [hα0]
  have ht2 : Tendsto (fun α : ℝ ↦
      2 * (r * (α / (4 - α)) / Real.Gamma (1 - α / 2) + (2 - α) ^ 2) ^ (q / 2))
      (𝓝[<] 2) (𝓝 0) := by
    have hbase : Tendsto (fun α : ℝ ↦
        r * (α / (4 - α)) * (Real.Gamma (1 - α / 2))⁻¹ + (2 - α) ^ 2) (𝓝[<] 2) (𝓝 0) := by
      have hf1 : Tendsto (fun α : ℝ ↦ r * (α / (4 - α))) (𝓝[<] 2) (𝓝 (r * (2 / (4 - 2)))) :=
        tendsto_const_nhds.mul (hid_lt.div (tendsto_const_nhds.sub hid_lt) (by norm_num))
      have hf2 : Tendsto (fun α : ℝ ↦ (2 - α) ^ 2) (𝓝[<] 2) (𝓝 ((2 - (2 : ℝ)) ^ 2)) :=
        (tendsto_const_nhds.sub hid_lt).pow 2
      simpa using (hf1.mul hinv_gam).add hf2
    have hq2_nn : 0 ≤ q / 2 := div_nonneg hq.1.le zero_le_two
    have hq2_ne : q / 2 ≠ 0 := div_ne_zero hq.1.ne' two_ne_zero
    have hrpow0 := (Real.continuous_rpow_const hq2_nn).tendsto 0
    rw [Real.zero_rpow hq2_ne] at hrpow0
    have h := (tendsto_const_nhds (x := (2 : ℝ))).mul (hrpow0.comp hbase)
    rw [mul_zero] at h
    exact h.congr (fun α ↦ by simp [Function.comp_apply, div_eq_mul_inv])
  have ht3 : Tendsto (fun α : ℝ ↦ |r * (α / (2 * Real.Gamma (2 - α / 2))) - r| ^ q)
      (𝓝[<] 2) (𝓝 0) := by
    have hmean : Tendsto (fun α : ℝ ↦ r * (α / (2 * Real.Gamma (2 - α / 2))) - r)
        (𝓝[<] 2) (𝓝 (r * (2 / (2 * 1)) - r)) :=
      (tendsto_const_nhds.mul (hid_lt.div (tendsto_const_nhds.mul hgam_lim) (by norm_num))).sub
        tendsto_const_nhds
    have habs : Tendsto (fun α : ℝ ↦ |r * (α / (2 * Real.Gamma (2 - α / 2))) - r|)
        (𝓝[<] 2) (𝓝 0) := by
      have h := continuous_abs.continuousAt.tendsto.comp hmean
      norm_num at h
      exact h.congr fun _ ↦ rfl
    have hrpow0 := (Real.continuous_rpow_const hq.1.le).tendsto 0
    rw [Real.zero_rpow hq.1.ne'] at hrpow0
    exact (hrpow0.comp habs).congr fun _ ↦ rfl
  have hmaj_lim : Tendsto (fun α : ℝ ↦
      r / ((1 - 2 * q / α) * Real.Gamma (1 - α / 2)) +
        2 * (r * (α / (4 - α)) / Real.Gamma (1 - α / 2) + (2 - α) ^ 2) ^ (q / 2) +
        |r * (α / (2 * Real.Gamma (2 - α / 2))) - r| ^ q) (𝓝[<] 2) (𝓝 0) := by
    simpa using (ht1.add ht2).add ht3
  have hmem : Ioo (max 1 (2 * q)) 2 ∈ 𝓝[<] (2 : ℝ) :=
    Ioo_mem_nhdsLT (max_lt one_lt_two (by linarith [hq.2]))
  exact squeeze_zero' (.of_forall fun α ↦ integral_nonneg fun _ ↦ by positivity)
    (by filter_upwards [hmem] with α hα using (hcore hα.1 hα.2).2) hmaj_lim

private lemma integrable_and_tendsto_sub_coupledSubordinator_rpow {q : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    (∀ α ∈ Ioo (max 1 (2 * q)) 2,
      Integrable (fun π ↦ |coupledSubordinator α s π - s| ^ q) prmMeasure) ∧
      Tendsto (fun α ↦ ∫ π, |coupledSubordinator α s π - s| ^ q ∂prmMeasure) (𝓝[<] 2) (𝓝 0) := by
  rcases lt_trichotomy 0 s with hs | rfl | hs
  · exact integrable_and_tendsto_pos_sub_coupledSubordinator_rpow hq hs
  · simp [Real.zero_rpow hq.1.ne']
  · obtain ⟨hint_pos, hlim_pos⟩ :=
      integrable_and_tendsto_pos_sub_coupledSubordinator_rpow hq (neg_pos.mpr hs)
    have hmp := measurePreserving_prmTimeShift s
    have hpt {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (π : Measure (ℝ × ℝ)) :
        |coupledSubordinator α s π - s| ^ q =
          |coupledSubordinator α (-s) (prmTimeShift s π) - (-s)| ^ q := by
      have hcoc := coupledSubordinator_prmTimeShift hα1 hα2 s (-s) π
      rw [add_neg_cancel, coupledSubordinator_zero, zero_sub] at hcoc
      rw [hcoc, show -coupledSubordinator α s π - -s = -(coupledSubordinator α s π - s) by ring,
        abs_neg]
    have hm_pos (α : ℝ) : Measurable (fun π ↦ |coupledSubordinator α (-s) π - (-s)| ^ q) :=
      (continuous_abs.measurable.comp
        ((measurable_uncurry_coupledSubordinator.comp
          ((measurable_const (a := (α, -s))).prodMk measurable_id)).sub
            measurable_const)).pow_const q
    refine ⟨fun α hα ↦ ?_, ?_⟩
    · have hα1 : 1 < α := (le_max_left 1 (2 * q)).trans_lt hα.1
      have hcomp : Integrable (fun π ↦
          |coupledSubordinator α (-s) (prmTimeShift s π) - (-s)| ^ q) prmMeasure :=
        (integrable_map_measure (hm_pos α).aestronglyMeasurable
          hmp.measurable.aemeasurable).mp (hmp.map_eq.symm ▸ hint_pos α hα)
      simpa only [← hpt hα1 hα.2] using hcomp
    · refine hlim_pos.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (one_lt_two : (1 : ℝ) < 2)] with α ⟨hα1, hα2⟩
      calc ∫ π, |coupledSubordinator α (-s) π - (-s)| ^ q ∂prmMeasure
          = ∫ π, |coupledSubordinator α (-s) π - (-s)| ^ q ∂(prmMeasure.map (prmTimeShift s)) := by
            rw [hmp.map_eq]
        _ = ∫ π, |coupledSubordinator α (-s) (prmTimeShift s π) - (-s)| ^ q ∂prmMeasure :=
            integral_map hmp.measurable.aemeasurable (hm_pos α).aestronglyMeasurable
        _ = ∫ π, |coupledSubordinator α s π - s| ^ q ∂prmMeasure := by
            simp_rw [← hpt hα1 hα2]

private lemma bddAbove_abs_sub_coupledSubordinator (α T : ℝ) (π : Measure (ℝ × ℝ)) :
    BddAbove ((fun t ↦ |coupledSubordinator α t π - t|) '' Icc (-T) T) := by
  refine ⟨max |coupledSubordinator α T π| |coupledSubordinator α (-T) π| + |T|, ?_⟩
  rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
  have hmono := monotone_coupledSubordinator α π
  have hlo : -(max |coupledSubordinator α T π| |coupledSubordinator α (-T) π|) ≤
      coupledSubordinator α t π := by
    have h1 : -(max |coupledSubordinator α T π| |coupledSubordinator α (-T) π|) ≤
        -|coupledSubordinator α (-T) π| := neg_le_neg (le_max_right _ _)
    linarith [hmono ht1, neg_abs_le (coupledSubordinator α (-T) π)]
  have hhi : coupledSubordinator α t π ≤
      max |coupledSubordinator α T π| |coupledSubordinator α (-T) π| :=
    (hmono ht2).trans ((le_abs_self _).trans (le_max_left _ _))
  have hf_le : |coupledSubordinator α t π| ≤
      max |coupledSubordinator α T π| |coupledSubordinator α (-T) π| := abs_le.mpr ⟨hlo, hhi⟩
  have ht_abs : |t| ≤ |T| := by
    have hT0 : 0 ≤ T := by linarith
    rw [abs_of_nonneg hT0]
    exact abs_le.mpr ⟨ht1, ht2⟩
  calc |coupledSubordinator α t π - t|
      ≤ |coupledSubordinator α t π| + |t| := abs_sub _ _
    _ ≤ max |coupledSubordinator α T π| |coupledSubordinator α (-T) π| + |T| :=
        add_le_add hf_le ht_abs

private lemma measurable_sup_sub_coupledSubordinator {T : ℝ} (hT : 0 < T) (α : ℝ) :
    Measurable (fun π : Measure (ℝ × ℝ) ↦
      sSup ((fun t ↦ |coupledSubordinator α t π - t|) '' Icc (-T) T)) := by
  let QSet : Type := {r : ℚ // (r : ℝ) ∈ Ico (-T) T}
  let supENN (π : Measure (ℝ × ℝ)) : ℝ≥0∞ :=
    max (ENNReal.ofReal |coupledSubordinator α T π - T|)
      (⨆ r : QSet, ENNReal.ofReal |coupledSubordinator α (r : ℝ) π - (r : ℝ)|)
  have hm_pt (t : ℝ) : Measurable (fun π : Measure (ℝ × ℝ) ↦
      ENNReal.ofReal |coupledSubordinator α t π - t|) :=
    (continuous_abs.measurable.comp
      ((measurable_uncurry_coupledSubordinator.comp
        ((measurable_const (a := (α, t))).prodMk measurable_id)).sub
          measurable_const)).ennreal_ofReal
  have hm_sup : Measurable (fun π ↦ (supENN π).toReal) :=
    ((hm_pt T).max (Measurable.iSup fun r : QSet ↦ hm_pt (r : ℝ))).ennreal_toReal
  convert hm_sup using 1
  ext π
  have hbdd := bddAbove_abs_sub_coupledSubordinator α T π
  have hne : ((fun t ↦ |coupledSubordinator α t π - t|) '' Icc (-T) T).Nonempty :=
    ⟨_, ⟨0, ⟨by linarith, by linarith⟩, rfl⟩⟩
  let S := sSup ((fun t ↦ |coupledSubordinator α t π - t|) '' Icc (-T) T)
  have hS_nn : 0 ≤ S := le_trans (abs_nonneg _) (le_csSup hbdd ⟨0, ⟨by linarith, by linarith⟩, rfl⟩)
  have hle1 : supENN π ≤ ENNReal.ofReal S := by
    refine max_le (ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨T, ⟨by linarith, le_rfl⟩, rfl⟩))
      (iSup_le fun r ↦ ENNReal.ofReal_le_ofReal
        (le_csSup hbdd ⟨(r : ℝ), ⟨r.2.1, r.2.2.le⟩, rfl⟩))
  have hle2 : ENNReal.ofReal S ≤ supENN π := by
    rw [ENNReal.ofReal_le_iff_le_toReal (hle1.trans_lt ENNReal.ofReal_lt_top).ne]
    refine csSup_le hne ?_
    rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    dsimp only
    rcases ht2.eq_or_lt with ht_eq | ht_lt
    · rw [ht_eq, ← ENNReal.toReal_ofReal (abs_nonneg (coupledSubordinator α T π - T))]
      exact ENNReal.toReal_mono (hle1.trans_lt ENNReal.ofReal_lt_top).ne (le_max_left _ _)
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      have hrc : ContinuousWithinAt (fun s : ℝ ↦ |coupledSubordinator α s π - s|) (Ioi t) t :=
        continuous_abs.continuousAt.comp_continuousWithinAt
          (((isCadlag_coupledSubordinator α π).1 t).sub continuousAt_id.continuousWithinAt)
      rw [ContinuousWithinAt, Metric.tendsto_nhds] at hrc
      obtain ⟨δ, hδ, hball⟩ :=
        Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hrc ε hε))
      let s' : ℝ := min T (t + δ)
      have hts' : t < s' := lt_min ht_lt (lt_add_of_pos_right t hδ)
      obtain ⟨r, htr, hrs'⟩ := exists_rat_btwn hts'
      have hr_mem : (r : ℝ) ∈ Ico (-T) T :=
        ⟨ht1.trans htr.le, hrs'.trans_le (min_le_left _ _)⟩
      have hr_dist : dist (r : ℝ) t < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htr)]
        linarith [hrs'.trans_le (min_le_right T (t + δ))]
      have hclose := hball hr_dist htr
      rw [Real.dist_eq] at hclose
      have hlt_r : |coupledSubordinator α t π - t| <
          |coupledSubordinator α (r : ℝ) π - (r : ℝ)| + ε := by
        rw [abs_lt] at hclose
        linarith [hclose.1]
      have hr_le : |coupledSubordinator α (r : ℝ) π - (r : ℝ)| ≤ (supENN π).toReal := by
        rw [← ENNReal.toReal_ofReal (abs_nonneg _)]
        exact ENNReal.toReal_mono (hle1.trans_lt ENNReal.ofReal_lt_top).ne
          ((le_iSup (fun q : QSet ↦
            ENNReal.ofReal |coupledSubordinator α (q : ℝ) π - (q : ℝ)|) ⟨r, hr_mem⟩).trans
              (le_max_right _ _))
      linarith
  exact (le_antisymm hle1 hle2 ▸ ENNReal.toReal_ofReal hS_nn).symm

private lemma sup_sub_coupledSubordinator_rpow_le_grid {T q α : ℝ} (hT : 0 < T)
    (hq : q ∈ Ioo (0 : ℝ) 1) {M : ℕ} (hM : 1 ≤ M) (π : Measure (ℝ × ℝ)) :
    (sSup ((fun t ↦ |coupledSubordinator α t π - t|) '' Icc (-T) T)) ^ q ≤
      (2 * T / (M : ℝ)) ^ q +
        ∑ j ∈ Finset.range (M + 1),
          |coupledSubordinator α (-T + (j : ℝ) * (2 * T / (M : ℝ))) π -
            (-T + (j : ℝ) * (2 * T / (M : ℝ)))| ^ q := by
  let δ : ℝ := 2 * T / (M : ℝ)
  have hM_pos : 0 < (M : ℝ) := by positivity
  have hδ : 0 < δ := div_pos (by positivity) hM_pos
  let g (j : ℕ) : ℝ := -T + (j : ℝ) * δ
  have hbdd := bddAbove_abs_sub_coupledSubordinator α T π
  have hne : ((fun t ↦ |coupledSubordinator α t π - t|) '' Icc (-T) T).Nonempty :=
    ⟨_, ⟨0, ⟨by linarith, by linarith⟩, rfl⟩⟩
  let GSum : ℝ := ∑ j ∈ Finset.range (M + 1), |coupledSubordinator α (g j) π - g j|
  have hGSum_nn : 0 ≤ GSum := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsup_le : sSup ((fun t ↦ |coupledSubordinator α t π - t|) '' Icc (-T) T) ≤ δ + GSum := by
    refine csSup_le hne ?_
    rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    let k : ℕ := min (M - 1) ⌊(t + T) / δ⌋₊
    have hk_lt_M : k < M := (min_le_left _ _).trans_lt (Nat.sub_lt hM zero_lt_one)
    have hk_mem : k ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
    have hk1_mem : k + 1 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
    have ht_brack : g k ≤ t ∧ t ≤ g (k + 1) := by
      rcases ht2.eq_or_lt with ht_eq | ht_lt
      · have hdiv : (T + T) / δ = (M : ℝ) := by
          dsimp only [δ]; field_simp [hM_pos.ne', hT.ne']; ring
        have hk_eq : k = M - 1 := by
          dsimp only [k]
          rw [ht_eq, hdiv, Nat.floor_natCast]
          exact min_eq_left (Nat.sub_le M 1)
        have hgM : g (k + 1) = T := by
          rw [hk_eq, Nat.sub_add_cancel hM]
          dsimp only [g, δ]; field_simp [hM_pos.ne']; ring
        have hgk : g k ≤ T := by
          have : g (k + 1) - g k = δ := by dsimp only [g]; push_cast; ring
          linarith
        exact ⟨by linarith [ht_eq], by linarith [ht_eq, hgM]⟩
      · have hlt_M : (t + T) / δ < (M : ℝ) := by
          dsimp only [δ]
          rw [div_lt_iff₀ hδ]
          have : (M : ℝ) * (2 * T / (M : ℝ)) = 2 * T := mul_div_cancel₀ _ hM_pos.ne'
          linarith
        have hfl_lt : ⌊(t + T) / δ⌋₊ < M :=
          (Nat.floor_lt (div_nonneg (by linarith) hδ.le)).mpr hlt_M
        have hk_eq : k = ⌊(t + T) / δ⌋₊ := min_eq_right (Nat.le_sub_one_of_lt hfl_lt)
        have hlo : (k : ℝ) * δ ≤ t + T := by
          rw [hk_eq]
          exact (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg (by linarith) hδ.le))
        have hhi : t + T < ((k : ℝ) + 1) * δ := by
          rw [hk_eq]
          exact (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((t + T) / δ))
        exact ⟨by dsimp only [g]; linarith, by dsimp only [g]; push_cast; linarith⟩
    have hstep_g : g (k + 1) - g k = δ := by dsimp only [g]; push_cast; ring
    have hmono := monotone_coupledSubordinator α π
    have hup : coupledSubordinator α t π - t ≤
        δ + |coupledSubordinator α (g (k + 1)) π - g (k + 1)| := by
      have h1 := hmono ht_brack.2
      have h2 := le_abs_self (coupledSubordinator α (g (k + 1)) π - g (k + 1))
      linarith [ht_brack.1]
    have hlo : -(δ + |coupledSubordinator α (g k) π - g k|) ≤
        coupledSubordinator α t π - t := by
      have h1 := hmono ht_brack.1
      have h2 := neg_abs_le (coupledSubordinator α (g k) π - g k)
      linarith [ht_brack.2]
    have hk_le_sum : |coupledSubordinator α (g k) π - g k| ≤ GSum :=
      Finset.single_le_sum (f := fun j ↦ |coupledSubordinator α (g j) π - g j|)
        (fun _ _ ↦ abs_nonneg _) hk_mem
    have hk1_le_sum : |coupledSubordinator α (g (k + 1)) π - g (k + 1)| ≤ GSum :=
      Finset.single_le_sum (f := fun j ↦ |coupledSubordinator α (g j) π - g j|)
        (fun _ _ ↦ abs_nonneg _) hk1_mem
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hrpow_fin (n : ℕ) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) :
      (∑ i ∈ Finset.range n, a i) ^ q ≤ ∑ i ∈ Finset.range n, a i ^ q := by
    induction n with
    | zero => simp [Real.zero_rpow hq.1.ne']
    | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        exact (Real.rpow_add_le_add_rpow (Finset.sum_nonneg fun i _ ↦ ha i) (ha m)
          hq.1.le hq.2.le).trans (add_le_add_left ih _)
  have hS_nn : 0 ≤ sSup ((fun t ↦ |coupledSubordinator α t π - t|) '' Icc (-T) T) :=
    le_trans (abs_nonneg _) (le_csSup hbdd ⟨0, ⟨by linarith, by linarith⟩, rfl⟩)
  calc (sSup ((fun t ↦ |coupledSubordinator α t π - t|) '' Icc (-T) T)) ^ q
      ≤ (δ + GSum) ^ q := Real.rpow_le_rpow hS_nn hsup_le hq.1.le
    _ ≤ δ ^ q + GSum ^ q := Real.rpow_add_le_add_rpow hδ.le hGSum_nn hq.1.le hq.2.le
    _ ≤ δ ^ q + ∑ j ∈ Finset.range (M + 1), |coupledSubordinator α (g j) π - g j| ^ q :=
        add_le_add_right (hrpow_fin (M + 1) _ fun _ ↦ abs_nonneg _) _

/-- Fractional moment integrability of
$\sup_{t \in [-T, T]} |S_t^\alpha - t|^q$ under `prmMeasure` for $q \in (0, 1)$ and
$\alpha \in (\max(1, 2q), 2)$. -/
theorem integrable_sup_sub_coupledSubordinator_rpow {T q α : ℝ} (hT : 0 < T)
    (hq : q ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (max 1 (2 * q)) 2) :
    Integrable (fun π ↦
      (sSup ((fun t ↦ |coupledSubordinator α t π - t|) '' Icc (-T) T)) ^ q) prmMeasure := by
  have hm : Measurable (fun π ↦
      (sSup ((fun t ↦ |coupledSubordinator α t π - t|) '' Icc (-T) T)) ^ q) :=
    (measurable_sup_sub_coupledSubordinator hT α).pow_const q
  have hmaj : Integrable (fun π ↦
      (2 * T / ((1 : ℕ) : ℝ)) ^ q +
        ∑ j ∈ Finset.range (1 + 1),
          |coupledSubordinator α (-T + (j : ℝ) * (2 * T / ((1 : ℕ) : ℝ))) π -
            (-T + (j : ℝ) * (2 * T / ((1 : ℕ) : ℝ)))| ^ q) prmMeasure :=
    (integrable_const _).add (integrable_finsetSum _ fun j _ ↦
      (integrable_and_tendsto_sub_coupledSubordinator_rpow hq _).1 α hα)
  refine hmaj.mono' hm.aestronglyMeasurable (.of_forall fun π ↦ ?_)
  have hS_nn : 0 ≤ sSup ((fun t ↦ |coupledSubordinator α t π - t|) '' Icc (-T) T) :=
    le_trans (abs_nonneg _)
      (le_csSup (bddAbove_abs_sub_coupledSubordinator α T π) ⟨0, ⟨by linarith, by linarith⟩, rfl⟩)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hS_nn q)]
  exact sup_sub_coupledSubordinator_rpow_le_grid hT hq le_rfl π

/-- $L^q$ uniform convergence of `coupledSubordinator` to the identity map on $[-T, T]$ as
$\alpha \to 2^-$ for $q \in (0, 1)$ and $T > 0$. -/
theorem tendsto_integral_sup_sub_coupledSubordinator_rpow {T q : ℝ} (hT : 0 < T)
    (hq : q ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun α ↦ ∫ π,
      (sSup ((fun t ↦ |coupledSubordinator α t π - t|) '' Icc (-T) T)) ^ q ∂prmMeasure)
      (𝓝[<] 2) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hstep_lim : Tendsto (fun M : ℕ ↦ (2 * T / ((M + 1 : ℕ) : ℝ)) ^ q) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun M : ℕ ↦ 2 * T / ((M + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hrpow0 := (Real.continuous_rpow_const hq.1.le).tendsto 0
    rw [Real.zero_rpow hq.1.ne'] at hrpow0
    exact hrpow0.comp hdiv
  obtain ⟨M0, hM0⟩ :=
    eventually_atTop.mp (Metric.tendsto_nhds.mp hstep_lim (ε / 2) (half_pos hε))
  let M : ℕ := M0 + 1
  have hM : 1 ≤ M := Nat.le_add_left 1 M0
  have hδ_lt : (2 * T / (M : ℝ)) ^ q < ε / 2 := by
    have h := hM0 M0 le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  let g (j : ℕ) : ℝ := -T + (j : ℝ) * (2 * T / (M : ℝ))
  have hsum_lim : Tendsto (fun α : ℝ ↦
      ∑ j ∈ Finset.range (M + 1),
        ∫ π, |coupledSubordinator α (g j) π - g j| ^ q ∂prmMeasure) (𝓝[<] 2) (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range (M + 1)) fun j _ ↦
      (integrable_and_tendsto_sub_coupledSubordinator_rpow hq (g j)).2
  have hmem_Ioo : Ioo (max 1 (2 * q)) 2 ∈ 𝓝[<] (2 : ℝ) :=
    Ioo_mem_nhdsLT (max_lt one_lt_two (by linarith [hq.2]))
  filter_upwards [hmem_Ioo, Metric.tendsto_nhds.mp hsum_lim (ε / 2) (half_pos hε)] with α hα hsum
  have hint_sup := integrable_sup_sub_coupledSubordinator_rpow hT hq hα
  have hint_j (j : ℕ) := (integrable_and_tendsto_sub_coupledSubordinator_rpow hq (g j)).1 α hα
  have hmaj_int : Integrable (fun π ↦ (2 * T / (M : ℝ)) ^ q +
      ∑ j ∈ Finset.range (M + 1), |coupledSubordinator α (g j) π - g j| ^ q) prmMeasure :=
    (integrable_const _).add (integrable_finsetSum _ fun j _ ↦ hint_j j)
  have hnn_int : 0 ≤ ∫ π,
      (sSup ((fun t ↦ |coupledSubordinator α t π - t|) '' Icc (-T) T)) ^ q ∂prmMeasure :=
    integral_nonneg fun π ↦ Real.rpow_nonneg
      (le_trans (abs_nonneg _) (le_csSup (bddAbove_abs_sub_coupledSubordinator α T π)
        ⟨0, ⟨by linarith, by linarith⟩, rfl⟩)) q
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_int]
  have hle_int : (∫ π,
      (sSup ((fun t ↦ |coupledSubordinator α t π - t|) '' Icc (-T) T)) ^ q ∂prmMeasure) ≤
      (2 * T / (M : ℝ)) ^ q +
        ∑ j ∈ Finset.range (M + 1),
          ∫ π, |coupledSubordinator α (g j) π - g j| ^ q ∂prmMeasure := by
    have hsplit : ∫ π, ((2 * T / (M : ℝ)) ^ q +
        ∑ j ∈ Finset.range (M + 1), |coupledSubordinator α (g j) π - g j| ^ q) ∂prmMeasure =
        (2 * T / (M : ℝ)) ^ q +
          ∑ j ∈ Finset.range (M + 1),
            ∫ π, |coupledSubordinator α (g j) π - g j| ^ q ∂prmMeasure := by
      rw [integral_add (integrable_const _) (integrable_finsetSum _ fun j _ ↦ hint_j j),
        integral_const, probReal_univ, one_smul,
        integral_finsetSum _ fun j _ ↦ hint_j j]
    calc ∫ π, (sSup ((fun t ↦ |coupledSubordinator α t π - t|) '' Icc (-T) T)) ^ q ∂prmMeasure
        ≤ ∫ π, ((2 * T / (M : ℝ)) ^ q +
            ∑ j ∈ Finset.range (M + 1),
              |coupledSubordinator α (g j) π - g j| ^ q) ∂prmMeasure :=
          integral_mono hint_sup hmaj_int (sup_sub_coupledSubordinator_rpow_le_grid hT hq hM)
      _ = (2 * T / (M : ℝ)) ^ q +
            ∑ j ∈ Finset.range (M + 1),
              ∫ π, |coupledSubordinator α (g j) π - g j| ^ q ∂prmMeasure := hsplit
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (M + 1),
      ∫ π, |coupledSubordinator α (g j) π - g j| ^ q ∂prmMeasure :=
    Finset.sum_nonneg fun j _ ↦ integral_nonneg fun _ ↦ by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nn] at hsum
  linarith

end SubordinatorConvergence

end Papers.arxiv_2511_18461

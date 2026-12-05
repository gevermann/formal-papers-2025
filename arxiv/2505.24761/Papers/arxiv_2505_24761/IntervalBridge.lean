module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Zikkos, "On Strong Markushevich bases
   $\{t^{\lambda_n}\}_{n=1}^{\infty}$ in their closed span in $L^2 (0, 1)$ and characterizing a
   subspace of $H^2 (\mathbb{D})$", arXiv:2505.24761, https://arxiv.org/abs/2505.24761. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24761.Defs

import PaperLib.Analysis.Fourier.LuxemburgKorevaar.DirichletSpan
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Exponential Pullback, Luxemburg--Korevaar Distance, and Minimality

Connects the Muntz power system $\{t^{\lambda_n}\}$ in $L^2((0, 1), \mathbb{C})$ with the
exponential system $\{e^{(\lambda_n + 1/2) u}\}$ on $(\log a, 0)$ via the unitary change of
variables $t = e^u$, transfers the Luxemburg--Korevaar quantitative distance lower bound (1.9) to
$(a, 1)$ and $(0, 1)$, and deduces minimality and exactness of `muntzSpanVec` in
`muntzSpanClosure`.

## Main declarations

* `restrictUnitToSubInterval`, `muntzSubIntervalLp`: restriction from `(0, 1)` to `(a, 1)`.
* `expWeightedPullback`, `expWeightedPullback_muntzSubIntervalLp`: unitary equivalence
  `L²((a, 1), ℂ) ≃ₗᵢ[ℂ] L²((log a, 0), ℂ)` mapping `t^λ` to `exp ((λ + 1/2) u)`.
* `luxemburgKorevaar_muntz_dist_sub_ge`, `luxemburgKorevaar_muntz_dist_ge`: quantitative distance
  lower bound `(1 - ε)^Λ_n` on `muntzSubSpanClosure`.
* `isMinimalFamily_muntzSpanVec`, `isExactFamily_muntzSpanVec`: minimality and exactness of
  `muntzSpanVec` in `muntzSpanClosure`.

## Source correspondence

* `EliasZikkos2025_H2DLambda_May30.tex` (`arXiv:2505.24761`):
  - Minimality & exactness of $M_\Lambda$ (L85-95): `isMinimalFamily_muntzSpanVec`,
    `isExactFamily_muntzSpanVec`.
  - Distance lower bound `\ref{distanceresult}` / (1.9) (L395-404):
    `luxemburgKorevaar_muntz_dist_sub_ge`, `luxemburgKorevaar_muntz_dist_ge`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2505_24761

/-! ### 1. Restriction to `(a, 1)` and Unitary Exponential Pullback -/

section Pullback

/-- Restriction linear map from `L²((0, 1), ℂ)` to `L²((a, 1), ℂ)` for `0 ≤ a`. -/
def restrictUnitToSubInterval (a : ℝ) (ha0 : 0 ≤ a) :
    Lp ℂ 2 unitOpenMeasure →L[ℂ] Lp ℂ 2 (volume.restrict (Set.Ioo a 1)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ((Lp.memLp f).mono_measure
          (Measure.restrict_mono (Set.Ioo_subset_Ioo_left ha0) le_rfl)).toLp (f : ℝ → ℂ)
      map_add' := fun f g ↦ by
        apply Lp.ext
        have h1 := ((Lp.memLp (f + g)).mono_measure
          (Measure.restrict_mono (Set.Ioo_subset_Ioo_left ha0) le_rfl)).coeFn_toLp
        have h2 := ((Lp.memLp f).mono_measure
          (Measure.restrict_mono (Set.Ioo_subset_Ioo_left ha0) le_rfl)).coeFn_toLp
        have h3 := ((Lp.memLp g).mono_measure
          (Measure.restrict_mono (Set.Ioo_subset_Ioo_left ha0) le_rfl)).coeFn_toLp
        have hadd := ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_left ha0)
          (Lp.coeFn_add f g)
        filter_upwards [h1, h2, h3, hadd,
          Lp.coeFn_add
            (((Lp.memLp f).mono_measure
              (Measure.restrict_mono (Set.Ioo_subset_Ioo_left ha0) le_rfl)).toLp (f : ℝ → ℂ))
            (((Lp.memLp g).mono_measure
              (Measure.restrict_mono (Set.Ioo_subset_Ioo_left ha0) le_rfl)).toLp (g : ℝ → ℂ))]
          with t ht1 ht2 ht3 htadd htp
        simp only [ht1, htp, ht2, ht3, htadd, Pi.add_apply]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        have h1 := ((Lp.memLp (c • f)).mono_measure
          (Measure.restrict_mono (Set.Ioo_subset_Ioo_left ha0) le_rfl)).coeFn_toLp
        have h2 := ((Lp.memLp f).mono_measure
          (Measure.restrict_mono (Set.Ioo_subset_Ioo_left ha0) le_rfl)).coeFn_toLp
        have hsm := ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_left ha0)
          (Lp.coeFn_smul c f)
        filter_upwards [h1, h2, hsm,
          Lp.coeFn_smul c (((Lp.memLp f).mono_measure
            (Measure.restrict_mono (Set.Ioo_subset_Ioo_left ha0) le_rfl)).toLp (f : ℝ → ℂ))]
          with t ht1 ht2 htsm htp
        simp only [ht1, RingHom.id_apply, htp, ht2, htsm, Pi.smul_apply] }
    1
    (fun f ↦ by
      set g : Lp ℂ 2 (volume.restrict (Set.Ioo a 1)) :=
        ((Lp.memLp f).mono_measure
          (Measure.restrict_mono (Set.Ioo_subset_Ioo_left ha0) le_rfl)).toLp (f : ℝ → ℂ)
      change ‖g‖ ≤ 1 * ‖f‖
      rw [one_mul]
      have hsq_le : ‖g‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        have hg_eq : ‖g‖ ^ 2 = ∫ t in Set.Ioo a 1, ‖(f : ℝ → ℂ) t‖ ^ 2 := by
          rw [← Lp.integral_norm_sq_eq_norm_sq g]
          refine integral_congr_ae ?_
          have hg_ae := ((Lp.memLp f).mono_measure
            (Measure.restrict_mono (Set.Ioo_subset_Ioo_left ha0) le_rfl)).coeFn_toLp
          filter_upwards [hg_ae] with t ht
          rw [ht]
        have hf_eq : ‖f‖ ^ 2 = ∫ t in Set.Ioo (0 : ℝ) 1, ‖(f : ℝ → ℂ) t‖ ^ 2 :=
          (Lp.integral_norm_sq_eq_norm_sq f).symm
        have hf_int : IntegrableOn (fun t : ℝ ↦ ‖(f : ℝ → ℂ) t‖ ^ 2) (Set.Ioo (0 : ℝ) 1) volume :=
          (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f)
        rw [hg_eq, hf_eq]
        exact setIntegral_mono_set hf_int (.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall (Set.Ioo_subset_Ioo_left ha0))
      nlinarith [norm_nonneg g, norm_nonneg f])

/-- Almost-everywhere evaluation of `restrictUnitToSubInterval a ha0 f` on `(a, 1)`. -/
theorem coeFn_restrictUnitToSubInterval_ae (a : ℝ) (ha0 : 0 ≤ a) (f : Lp ℂ 2 unitOpenMeasure) :
    (restrictUnitToSubInterval a ha0 f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a 1)]
      (f : ℝ → ℂ) :=
  ((Lp.memLp f).mono_measure
    (Measure.restrict_mono (Set.Ioo_subset_Ioo_left ha0) le_rfl)).coeFn_toLp

/-- `restrictUnitToSubInterval a ha0` is a contraction (`‖restrict f‖ ≤ ‖f‖`). -/
theorem norm_restrictUnitToSubInterval_le (a : ℝ) (ha0 : 0 ≤ a) (f : Lp ℂ 2 unitOpenMeasure) :
    ‖restrictUnitToSubInterval a ha0 f‖ ≤ ‖f‖ := by
  refine (ContinuousLinearMap.le_opNorm (restrictUnitToSubInterval a ha0) f).trans ?_
  have h : ‖restrictUnitToSubInterval a ha0‖ ≤ 1 := by
    rw [restrictUnitToSubInterval]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact mul_le_of_le_one_left (norm_nonneg f) h

/-- Muntz power vector restricted to `L²((a, 1), ℂ)` for `0 ≤ a` and `-1 / 2 < lam`. -/
def muntzSubIntervalLp (a lam : ℝ) (ha0 : 0 ≤ a) (hlam : -1 / 2 < lam) :
    Lp ℂ 2 (volume.restrict (Set.Ioo a 1)) :=
  restrictUnitToSubInterval a ha0 (muntzUnitLp lam hlam)

/-- Definitional unfolding of `muntzSubIntervalLp`. -/
theorem muntzSubIntervalLp_def (a lam : ℝ) (ha0 : 0 ≤ a) (hlam : -1 / 2 < lam) :
    muntzSubIntervalLp a lam ha0 hlam = restrictUnitToSubInterval a ha0 (muntzUnitLp lam hlam) :=
  by rfl

/-- Almost-everywhere evaluation of `muntzSubIntervalLp` on `(a, 1)`. -/
theorem coeFn_muntzSubIntervalLp_ae (a lam : ℝ) (ha0 : 0 ≤ a) (hlam : -1 / 2 < lam) :
    (muntzSubIntervalLp a lam ha0 hlam : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a 1)]
      muntzPowerFun lam := by
  rw [muntzSubIntervalLp_def]
  exact (coeFn_restrictUnitToSubInterval_ae a ha0 _).trans
    (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_left ha0)
      (coeFn_muntzUnitLp_ae lam hlam))

private lemma exp_image_Ioo_log {a : ℝ} (ha0 : 0 < a) :
    Real.exp '' Set.Ioo (Real.log a) 0 = Set.Ioo a 1 := by
  ext t
  simp only [Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
    refine ⟨?_, by simpa using Real.exp_lt_exp.mpr hu2⟩
    simpa [Real.exp_log ha0] using Real.exp_lt_exp.mpr hu1
  · rintro ⟨hat, ht1⟩
    have ht0 : 0 < t := lt_trans ha0 hat
    refine ⟨Real.log t, ⟨Real.log_lt_log ha0 hat, ?_⟩, Real.exp_log ht0⟩
    simpa using Real.log_lt_log ht0 ht1

private lemma log_image_Ioo {a : ℝ} (ha0 : 0 < a) :
    Real.log '' Set.Ioo a 1 = Set.Ioo (Real.log a) 0 := by
  ext u
  simp only [Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨t, ⟨hat, ht1⟩, rfl⟩
    have ht0 : 0 < t := lt_trans ha0 hat
    exact ⟨Real.log_lt_log ha0 hat, by simpa using Real.log_lt_log ht0 ht1⟩
  · rintro ⟨hu1, hu2⟩
    refine ⟨Real.exp u, ⟨?_, by simpa using Real.exp_lt_exp.mpr hu2⟩, Real.log_exp u⟩
    simpa [Real.exp_log ha0] using Real.exp_lt_exp.mpr hu1

/-- Pushforward of a.e. properties from `(a, 1)` to `(log a, 0)` along `exp`. -/
theorem ae_exp_of_ae {a : ℝ} (ha0 : 0 < a) {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂volume.restrict (Set.Ioo a 1), P t) :
    ∀ᵐ u ∂volume.restrict (Set.Ioo (Real.log a) 0), P (Real.exp u) := by
  rw [ae_iff] at hP ⊢
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hP
  have hlint0 : ∫⁻ t in Set.Ioo a 1, N.indicator (fun _ ↦ (1 : ℝ≥0∞)) t = 0 := by
    rw [lintegral_indicator hN_meas]
    simpa [Measure.restrict_restrict hN_meas] using hN_null
  rw [← exp_image_Ioo_log ha0, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn] at hlint0
  have hmeas_int : Measurable (fun u : ℝ ↦
      ENNReal.ofReal |Real.exp u| * N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Real.exp u)) :=
    (Real.continuous_exp.abs.measurable.ennreal_ofReal).mul
      ((Measurable.indicator measurable_const hN_meas).comp Real.continuous_exp.measurable)
  have hae_zero := (lintegral_eq_zero_iff hmeas_int).mp hlint0
  have hnull_sub : {u : ℝ | ¬ P (Real.exp u)} ⊆
      {u : ℝ | ENNReal.ofReal |Real.exp u| * N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Real.exp u) ≠ 0} :=
    fun u hu hzero ↦ by
      have hpos : ENNReal.ofReal |Real.exp u| ≠ 0 := by
        simp [abs_of_pos (Real.exp_pos u), Real.exp_pos u]
      have hind0 : N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Real.exp u) = 0 :=
        (mul_eq_zero.mp hzero).resolve_left hpos
      have hnotN : Real.exp u ∉ N := fun hmem ↦ by
        rw [Set.indicator_of_mem hmem] at hind0
        exact one_ne_zero hind0
      exact hu (by_contra fun hnotP ↦ hnotN (hN_sub hnotP))
  exact measure_mono_null hnull_sub (ae_iff.mp hae_zero)

/-- Pullback of a.e. properties from `(log a, 0)` to `(a, 1)` along `log`. -/
theorem ae_log_of_ae {a : ℝ} (ha0 : 0 < a) {Q : ℝ → Prop}
    (hQ : ∀ᵐ u ∂volume.restrict (Set.Ioo (Real.log a) 0), Q u) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo a 1), Q (Real.log t) := by
  rw [ae_iff] at hQ ⊢
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hQ
  have hlint0 : ∫⁻ u in Set.Ioo (Real.log a) 0, N.indicator (fun _ ↦ (1 : ℝ≥0∞)) u = 0 := by
    rw [lintegral_indicator hN_meas]
    simpa [Measure.restrict_restrict hN_meas] using hN_null
  have hderiv : ∀ t ∈ Set.Ioo a 1,
      HasDerivWithinAt Real.log t⁻¹ (Set.Ioo a 1) t := fun t ht ↦
    (Real.hasDerivAt_log (lt_trans ha0 ht.1).ne').hasDerivWithinAt
  have hinj : Set.InjOn Real.log (Set.Ioo a 1) := fun t₁ ht₁ t₂ ht₂ h ↦
    Real.log_injOn_pos (lt_trans ha0 ht₁.1) (lt_trans ha0 ht₂.1) h
  rw [← log_image_Ioo ha0, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    hderiv hinj] at hlint0
  have hmeas_int : Measurable (fun t : ℝ ↦
      ENNReal.ofReal |t⁻¹| * N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Real.log t)) :=
    ((continuous_abs.measurable.comp measurable_id.inv).ennreal_ofReal).mul
      ((Measurable.indicator measurable_const hN_meas).comp Real.measurable_log)
  have hae_zero := (lintegral_eq_zero_iff hmeas_int).mp hlint0
  have hae_t : ∀ᵐ t ∂volume.restrict (Set.Ioo a 1),
      ENNReal.ofReal |t⁻¹| * N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Real.log t) = 0 ∧ t ∈ Set.Ioo a 1 :=
    Eventually.and (ae_iff.mp hae_zero) (ae_restrict_mem measurableSet_Ioo)
  have hnull_sub : {t : ℝ | ¬ Q (Real.log t)} ⊆
      {t : ℝ | ¬ (ENNReal.ofReal |t⁻¹| * N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Real.log t) = 0 ∧
        t ∈ Set.Ioo a 1)} := fun t ht ⟨hzero, ht_mem⟩ ↦ by
    have ht0 : 0 < t⁻¹ := inv_pos.mpr (lt_trans ha0 ht_mem.1)
    have hpos : ENNReal.ofReal |t⁻¹| ≠ 0 := (ENNReal.ofReal_pos.mpr (abs_pos.mpr ht0.ne')).ne'
    have hind0 : N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Real.log t) = 0 :=
      (mul_eq_zero.mp hzero).resolve_left hpos
    have hnotN : Real.log t ∉ N := fun hmem ↦ by
      rw [Set.indicator_of_mem hmem] at hind0
      exact one_ne_zero hind0
    exact ht (by_contra fun hnotQ ↦ hnotN (hN_sub hnotQ))
  exact measure_mono_null hnull_sub (ae_iff.mp hae_t)

private lemma memLp_pullbackToExp {a : ℝ} (ha0 : 0 < a)
    (f : Lp ℂ 2 (volume.restrict (Set.Ioo a 1))) :
    MemLp (fun u : ℝ ↦ ((Real.exp (u / 2) : ℝ) : ℂ) * (f : ℝ → ℂ) (Real.exp u)) 2
      (volume.restrict (Set.Ioo (Real.log a) 0)) := by
  let f₀ : ℝ → ℂ := (Lp.aestronglyMeasurable f).mk f
  have hf_ae : (f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a 1)] f₀ :=
    (Lp.aestronglyMeasurable f).ae_eq_mk
  have hf₀_sm : StronglyMeasurable f₀ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
  have hsm_pull : StronglyMeasurable
      (fun u : ℝ ↦ ((Real.exp (u / 2) : ℝ) : ℂ) * f₀ (Real.exp u)) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_id.div_const 2))).stronglyMeasurable.mul
      (hf₀_sm.comp_measurable Real.continuous_exp.measurable)
  have hae_pull : (fun u : ℝ ↦ ((Real.exp (u / 2) : ℝ) : ℂ) * (f : ℝ → ℂ) (Real.exp u)) =ᵐ[
      volume.restrict (Set.Ioo (Real.log a) 0)]
      fun u : ℝ ↦ ((Real.exp (u / 2) : ℝ) : ℂ) * f₀ (Real.exp u) := by
    filter_upwards [ae_exp_of_ae ha0 hf_ae] with u hu
    rw [hu]
  have hae_meas : AEStronglyMeasurable
      (fun u : ℝ ↦ ((Real.exp (u / 2) : ℝ) : ℂ) * (f : ℝ → ℂ) (Real.exp u))
      (volume.restrict (Set.Ioo (Real.log a) 0)) :=
    hsm_pull.aestronglyMeasurable.congr hae_pull.symm
  rw [memLp_two_iff_integrable_sq_norm hae_meas]
  let φ : ℝ → ℂ := (f : ℝ → ℂ)
  have hf_int : IntegrableOn (fun t : ℝ ↦ ‖φ t‖ ^ 2) (Set.Ioo a 1) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f)
  rw [← exp_image_Ioo_log ha0] at hf_int
  have hpull_int := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn
    (fun t : ℝ ↦ ‖φ t‖ ^ 2)).mp hf_int
  refine hpull_int.congr_fun (fun u _ ↦ ?_) measurableSet_Ioo
  dsimp only [φ]
  rw [smul_eq_mul, abs_of_pos (Real.exp_pos u), norm_mul, Complex.norm_of_nonneg
    (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
  congr 2; ring

private lemma norm_sq_pullbackToExp {a : ℝ} (ha0 : 0 < a)
    (f : Lp ℂ 2 (volume.restrict (Set.Ioo a 1))) :
    ‖(memLp_pullbackToExp ha0 f).toLp
      (fun u : ℝ ↦ ((Real.exp (u / 2) : ℝ) : ℂ) * (f : ℝ → ℂ) (Real.exp u))‖ ^ 2 = ‖f‖ ^ 2 := by
  let p := (memLp_pullbackToExp ha0 f).toLp
    (fun u : ℝ ↦ ((Real.exp (u / 2) : ℝ) : ℂ) * (f : ℝ → ℂ) (Real.exp u))
  rw [← Lp.integral_norm_sq_eq_norm_sq p, ← Lp.integral_norm_sq_eq_norm_sq f]
  have hint_eq : (∫ u in Set.Ioo (Real.log a) 0, ‖p u‖ ^ 2) =
      ∫ u in Set.Ioo (Real.log a) 0,
        |Real.exp u| • ‖(f : ℝ → ℂ) (Real.exp u)‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_pullbackToExp ha0 f).coeFn_toLp] with u hu
    rw [hu, smul_eq_mul, abs_of_pos (Real.exp_pos u), norm_mul, Complex.norm_of_nonneg
      (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
    congr 2; ring
  rw [hint_eq, ← integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn
    (fun t : ℝ ↦ ‖(f : ℝ → ℂ) t‖ ^ 2), exp_image_Ioo_log ha0]

private lemma memLp_pushforwardFromExp {a : ℝ} (ha0 : 0 < a)
    (g : Lp ℂ 2 (volume.restrict (Set.Ioo (Real.log a) 0))) :
    MemLp (fun t : ℝ ↦ ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (g : ℝ → ℂ) (Real.log t)) 2
      (volume.restrict (Set.Ioo a 1)) := by
  let g₀ : ℝ → ℂ := (Lp.aestronglyMeasurable g).mk g
  have hg_ae : (g : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (Real.log a) 0)] g₀ :=
    (Lp.aestronglyMeasurable g).ae_eq_mk
  have hg₀_sm : StronglyMeasurable g₀ := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk
  have hsm_push : StronglyMeasurable
      (fun t : ℝ ↦ ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * g₀ (Real.log t)) :=
    ((Complex.measurable_ofReal.comp
      (measurable_id.pow_const _)).stronglyMeasurable).mul
      (hg₀_sm.comp_measurable Real.measurable_log)
  have hae_push : (fun t : ℝ ↦ ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (g : ℝ → ℂ) (Real.log t)) =ᵐ[
      volume.restrict (Set.Ioo a 1)]
      fun t : ℝ ↦ ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * g₀ (Real.log t) := by
    filter_upwards [ae_log_of_ae ha0 hg_ae] with t ht
    rw [ht]
  have hae_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (g : ℝ → ℂ) (Real.log t))
      (volume.restrict (Set.Ioo a 1)) :=
    hsm_push.aestronglyMeasurable.congr hae_push.symm
  rw [memLp_two_iff_integrable_sq_norm hae_meas]
  let ψ : ℝ → ℂ := (g : ℝ → ℂ)
  have hg_int : IntegrableOn (fun u : ℝ ↦ ‖ψ u‖ ^ 2) (Set.Ioo (Real.log a) 0) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp g).aestronglyMeasurable).mp (Lp.memLp g)
  have hderiv : ∀ t ∈ Set.Ioo a 1,
      HasDerivWithinAt Real.log t⁻¹ (Set.Ioo a 1) t := fun t ht ↦
    (Real.hasDerivAt_log (lt_trans ha0 ht.1).ne').hasDerivWithinAt
  have hinj : Set.InjOn Real.log (Set.Ioo a 1) := fun t₁ ht₁ t₂ ht₂ h ↦
    Real.log_injOn_pos (lt_trans ha0 ht₁.1) (lt_trans ha0 ht₂.1) h
  rw [← log_image_Ioo ha0] at hg_int
  have hpush_int := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    hderiv hinj (fun u : ℝ ↦ ‖ψ u‖ ^ 2)).mp hg_int
  refine hpush_int.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  have ht0 : 0 < t := lt_trans ha0 ht.1
  dsimp only [ψ]
  rw [smul_eq_mul, abs_of_pos (inv_pos.mpr ht0), norm_mul, Complex.norm_of_nonneg
    (Real.rpow_nonneg ht0.le _), mul_pow]
  have hpow : t⁻¹ = (t ^ (-(1 / 2 : ℝ))) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    norm_num
    rw [Real.rpow_neg_one]
  rw [hpow]

/-- Unitary change of variables `L²((a, 1), ℂ) ≃ₗᵢ[ℂ] L²((log a, 0), ℂ)` via `t = exp u` with
Jacobian weight `exp (u / 2)`. -/
def expWeightedPullback (a : ℝ) (ha0 : 0 < a) :
    Lp ℂ 2 (volume.restrict (Set.Ioo a 1)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume.restrict (Set.Ioo (Real.log a) 0)) where
  toFun f := (memLp_pullbackToExp ha0 f).toLp
    (fun u : ℝ ↦ ((Real.exp (u / 2) : ℝ) : ℂ) * (f : ℝ → ℂ) (Real.exp u))
  invFun g := (memLp_pushforwardFromExp ha0 g).toLp
    (fun t : ℝ ↦ ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (g : ℝ → ℂ) (Real.log t))
  left_inv f := by
    apply Lp.ext
    let p := (memLp_pullbackToExp ha0 f).toLp
      (fun u : ℝ ↦ ((Real.exp (u / 2) : ℝ) : ℂ) * (f : ℝ → ℂ) (Real.exp u))
    have hp_ae := (memLp_pullbackToExp ha0 f).coeFn_toLp
    have hlog_ae := ae_log_of_ae ha0 hp_ae
    filter_upwards [(memLp_pushforwardFromExp ha0 p).coeFn_toLp, hlog_ae,
      ae_restrict_mem measurableSet_Ioo] with t ht_push ht_log ht_mem
    have ht0 : 0 < t := lt_trans ha0 ht_mem.1
    rw [ht_push, ht_log, Real.exp_log ht0, ← mul_assoc, ← Complex.ofReal_mul]
    have hpow : t ^ (-(1 / 2 : ℝ)) * Real.exp (Real.log t / 2) = 1 := by
      rw [Real.rpow_def_of_pos ht0, ← Real.exp_add]
      convert Real.exp_zero
      ring
    rw [hpow, Complex.ofReal_one, one_mul]
  right_inv g := by
    apply Lp.ext
    let q := (memLp_pushforwardFromExp ha0 g).toLp
      (fun t : ℝ ↦ ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (g : ℝ → ℂ) (Real.log t))
    have hq_ae := (memLp_pushforwardFromExp ha0 g).coeFn_toLp
    have hexp_ae := ae_exp_of_ae ha0 hq_ae
    filter_upwards [(memLp_pullbackToExp ha0 q).coeFn_toLp, hexp_ae] with u hu_pull hu_exp
    rw [hu_pull, hu_exp, Real.log_exp u, ← mul_assoc, ← Complex.ofReal_mul]
    have hpow : Real.exp (u / 2) * (Real.exp u) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp, ← Real.exp_add]
      convert Real.exp_zero
      ring
    rw [hpow, Complex.ofReal_one, one_mul]
  map_add' f₁ f₂ := by
    apply Lp.ext
    have h1 := (memLp_pullbackToExp ha0 (f₁ + f₂)).coeFn_toLp
    have h2 := (memLp_pullbackToExp ha0 f₁).coeFn_toLp
    have h3 := (memLp_pullbackToExp ha0 f₂).coeFn_toLp
    have hadd := ae_exp_of_ae ha0 (Lp.coeFn_add f₁ f₂)
    filter_upwards [h1, h2, h3, hadd,
      Lp.coeFn_add ((memLp_pullbackToExp ha0 f₁).toLp _)
        ((memLp_pullbackToExp ha0 f₂).toLp _)] with u hu1 hu2 hu3 huadd hup
    simp only [hu1, hup, hu2, hu3, huadd, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply Lp.ext
    have h1 := (memLp_pullbackToExp ha0 (c • f)).coeFn_toLp
    have h2 := (memLp_pullbackToExp ha0 f).coeFn_toLp
    have hsm := ae_exp_of_ae ha0 (Lp.coeFn_smul c f)
    filter_upwards [h1, h2, hsm,
      Lp.coeFn_smul c ((memLp_pullbackToExp ha0 f).toLp _)] with u hu1 hu2 husm hup
    simp only [hu1, RingHom.id_apply, hup, hu2, husm, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  norm_map' f := by
    change ‖(memLp_pullbackToExp ha0 f).toLp _‖ = ‖f‖
    nlinarith [norm_sq_pullbackToExp ha0 f, norm_nonneg f,
      norm_nonneg ((memLp_pullbackToExp ha0 f).toLp
        (fun u : ℝ ↦ ((Real.exp (u / 2) : ℝ) : ℂ) * (f : ℝ → ℂ) (Real.exp u)))]

/-- Almost-everywhere evaluation of `expWeightedPullback a ha0 f` on `(log a, 0)`. -/
theorem coeFn_expWeightedPullback_ae (a : ℝ) (ha0 : 0 < a)
    (f : Lp ℂ 2 (volume.restrict (Set.Ioo a 1))) :
    (expWeightedPullback a ha0 f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (Real.log a) 0)]
      fun u : ℝ ↦ ((Real.exp (u / 2) : ℝ) : ℂ) * (f : ℝ → ℂ) (Real.exp u) :=
  (memLp_pullbackToExp ha0 f).coeFn_toLp

/-- Almost-everywhere evaluation of `(expWeightedPullback a ha0).symm g` on `(a, 1)`. -/
theorem coeFn_expWeightedPullback_symm_ae (a : ℝ) (ha0 : 0 < a)
    (g : Lp ℂ 2 (volume.restrict (Set.Ioo (Real.log a) 0))) :
    ((expWeightedPullback a ha0).symm g : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a 1)]
      fun t : ℝ ↦ ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (g : ℝ → ℂ) (Real.log t) :=
  (memLp_pushforwardFromExp ha0 g).coeFn_toLp

/-- `expWeightedPullback` maps `muntzSubIntervalLp a lam` to
`expIntervalLp (log a) 0 (lam + 1/2)`. -/
theorem expWeightedPullback_muntzSubIntervalLp (a lam : ℝ) (ha0 : 0 < a) (hlam : -1 / 2 < lam) :
    expWeightedPullback a ha0 (muntzSubIntervalLp a lam ha0.le hlam) =
      MeasureTheory.expIntervalLp (Real.log a) 0 (lam + 1 / 2) := by
  apply Lp.ext
  have hm_ae := ae_exp_of_ae ha0 (coeFn_muntzSubIntervalLp_ae a lam ha0.le hlam)
  filter_upwards [coeFn_expWeightedPullback_ae a ha0 _, hm_ae,
    MeasureTheory.coeFn_expIntervalLp_ae (Real.log a) 0 (lam + 1 / 2)] with u hu_pull hu_m hu_exp
  rw [hu_pull, hu_m, hu_exp, muntzPowerFun_apply, MeasureTheory.expIntervalFun_apply,
    ← Complex.ofReal_mul]
  congr 1
  rw [← Real.exp_mul, ← Real.exp_add]
  congr 1; ring

/-- Inverse image of `expIntervalLp (log a) 0 (lam + 1 / 2)` under `expWeightedPullback`. -/
theorem expWeightedPullback_symm_expIntervalLp (a lam : ℝ) (ha0 : 0 < a) (hlam : -1 / 2 < lam) :
    (expWeightedPullback a ha0).symm
        (MeasureTheory.expIntervalLp (Real.log a) 0 (lam + 1 / 2)) =
      muntzSubIntervalLp a lam ha0.le hlam := by
  rw [← expWeightedPullback_muntzSubIntervalLp a lam ha0 hlam]
  exact (expWeightedPullback a ha0).symm_apply_apply _

end Pullback

/-! ### 2. Distance Lower Bound (1.9) and Minimality / Exactness -/

section DistanceAndMinimality

/-- Adding `1 / 2` to a Luxemburg--Korevaar sequence preserves `IsMuntzExpCondition`. -/
theorem isMuntzExpCondition_add_half {Λ : ℕ → ℝ} (hΛ : MeasureTheory.IsMuntzExpCondition Λ) :
    MeasureTheory.IsMuntzExpCondition (fun k : ℕ ↦ Λ k + 1 / 2) := by
  refine ⟨fun k ↦ by linarith [hΛ.pos k], ?_, ?_⟩
  · obtain ⟨c, hc, hsep⟩ := hΛ.exists_sep
    refine ⟨c, hc, fun k ↦ by linarith [hsep k]⟩
  · refine hΛ.summable_inv.of_nonneg_of_le (fun k ↦ inv_nonneg.mpr (by linarith [hΛ.pos k])) ?_
    intro k
    exact inv_anti₀ (hΛ.pos k) (by linarith)

/-- Restricting `f ∈ muntzSubSpanClosure Λ hΛ S` to `(a, 1)` and pulling back maps into
`expIntervalSubSpanClosure (log a) 0 (fun k ↦ Λ k + 1/2) S`. -/
theorem restrict_mem_expIntervalSubSpanClosure {a : ℝ} (ha0 : 0 < a) {Λ : ℕ → ℝ}
    (hΛ : ∀ k : ℕ, -1 / 2 < Λ k) {S : Set ℕ} {f : Lp ℂ 2 unitOpenMeasure}
    (hf : f ∈ muntzSubSpanClosure Λ hΛ S) :
    expWeightedPullback a ha0 (restrictUnitToSubInterval a ha0.le f) ∈
      MeasureTheory.expIntervalSubSpanClosure (Real.log a) 0 (fun k : ℕ ↦ Λ k + 1 / 2) S := by
  let Φ : Lp ℂ 2 unitOpenMeasure →L[ℂ] Lp ℂ 2 (volume.restrict (Set.Ioo (Real.log a) 0)) :=
    (expWeightedPullback a ha0).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (restrictUnitToSubInterval a ha0.le)
  let V := MeasureTheory.expIntervalSubSpanClosure (Real.log a) 0 (fun k : ℕ ↦ Λ k + 1 / 2) S
  have hclosed : IsClosed {g : Lp ℂ 2 unitOpenMeasure | Φ g ∈ V} :=
    (Submodule.isClosed_topologicalClosure _).preimage Φ.continuous
  have hsub : (Submodule.span ℂ ((fun k : ℕ ↦ muntzUnitLp (Λ k) (hΛ k)) '' S) :
      Set (Lp ℂ 2 unitOpenMeasure)) ⊆ {g | Φ g ∈ V} := by
    intro g hg
    change Φ g ∈ V
    induction hg using Submodule.span_induction with
    | mem u hu =>
        rcases hu with ⟨k, hkS, rfl⟩
        change expWeightedPullback a ha0 (muntzSubIntervalLp a (Λ k) ha0.le (hΛ k)) ∈ V
        rw [expWeightedPullback_muntzSubIntervalLp a (Λ k) ha0 (hΛ k)]
        exact MeasureTheory.expIntervalLp_mem_expIntervalSubSpanClosure (Real.log a) 0 _ hkS
    | zero => simp [Φ, V]
    | add x y _ _ hx hy =>
        change Φ (x + y) ∈ V
        rw [map_add]
        exact Submodule.add_mem V hx hy
    | smul c x _ hx =>
        change Φ (c • x) ∈ V
        rw [map_smul]
        exact Submodule.smul_mem V c hx
  rw [muntzSubSpanClosure_def] at hf
  exact closure_minimal hsub hclosed hf

/-- **Luxemburg--Korevaar distance lower bound (1.9)** for Muntz power systems in `L²((0, 1), ℂ)`:
for `0 < ε < 1`, there exists `m > 0` independent of `n` and `S` (`n ∉ S`) such that
`m * (1 - ε) ^ Λ n ≤ ‖muntzUnitLp (Λ n) _ - g‖` for all `g ∈ muntzSubSpanClosure Λ _ S`. -/
theorem luxemburgKorevaar_muntz_dist_sub_ge {Λ : ℕ → ℝ} (hΛ : MeasureTheory.IsMuntzExpCondition Λ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ m > 0, ∀ (n : ℕ) (S : Set ℕ), n ∉ S →
      ∀ g ∈ muntzSubSpanClosure Λ (fun k ↦ by linarith [hΛ.pos k]) S,
        m * (1 - ε) ^ Λ n ≤
          ‖muntzUnitLp (Λ n) (by linarith [hΛ.pos n]) - g‖ := by
  have h1ε_pos : 0 < 1 - ε := by linarith
  have h1ε_lt : 1 - ε < 1 := by linarith
  let δ : ℝ := -Real.log (1 - ε)
  have hδ : 0 < δ := neg_pos.mpr (Real.log_neg h1ε_pos h1ε_lt)
  have ha0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hloga : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg ha0 (by norm_num)
  have hμ := isMuntzExpCondition_add_half hΛ
  obtain ⟨m₀, hm₀, hdist⟩ := MeasureTheory.luxemburgKorevaar_dist_sub_ge hloga hμ hδ
  refine ⟨m₀ * Real.exp (-δ / 2), mul_pos hm₀ (Real.exp_pos _), fun n S hnS g hg ↦ ?_⟩
  let hΛpos : ∀ k : ℕ, -1 / 2 < Λ k := fun k ↦ by linarith [hΛ.pos k]
  let Φg := expWeightedPullback (1 / 2) ha0 (restrictUnitToSubInterval (1 / 2) ha0.le g)
  have hΦg : Φg ∈
      MeasureTheory.expIntervalSubSpanClosure (Real.log (1 / 2)) 0 (fun k ↦ Λ k + 1 / 2) S :=
    restrict_mem_expIntervalSubSpanClosure ha0 hΛpos hg
  have hlow := hdist n S hnS Φg hΦg
  have hpow : (1 - ε) ^ Λ n = Real.exp (-δ * Λ n) := by
    rw [Real.rpow_def_of_pos h1ε_pos]
    congr 1; dsimp only [δ]; ring
  have hexp_eq : m₀ * Real.exp ((0 - δ) * (Λ n + 1 / 2)) =
      (m₀ * Real.exp (-δ / 2)) * (1 - ε) ^ Λ n := by
    rw [hpow, mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hnorm_eq : ‖MeasureTheory.expIntervalLp (Real.log (1 / 2)) 0 (Λ n + 1 / 2) - Φg‖ =
      ‖restrictUnitToSubInterval (1 / 2) ha0.le (muntzUnitLp (Λ n) (hΛpos n) - g)‖ := by
    rw [← expWeightedPullback_muntzSubIntervalLp (1 / 2) (Λ n) ha0 (hΛpos n),
      muntzSubIntervalLp_def]
    dsimp only [Φg]
    rw [← (expWeightedPullback (1 / 2) ha0).map_sub, ← map_sub]
    exact (expWeightedPullback (1 / 2) ha0).norm_map _
  rw [hexp_eq] at hlow
  rw [hnorm_eq] at hlow
  exact hlow.trans (norm_restrictUnitToSubInterval_le (1 / 2) ha0.le _)

/-- Distance lower bound specialization to `S = {k | k ≠ n}` (`Lemma \ref{Bio}`). -/
theorem luxemburgKorevaar_muntz_dist_ge {Λ : ℕ → ℝ} (hΛ : MeasureTheory.IsMuntzExpCondition Λ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ m > 0, ∀ n : ℕ,
      ∀ g ∈ muntzSubSpanClosure Λ (fun k ↦ by linarith [hΛ.pos k]) {k : ℕ | k ≠ n},
        m * (1 - ε) ^ Λ n ≤
          ‖muntzUnitLp (Λ n) (by linarith [hΛ.pos n]) - g‖ := by
  obtain ⟨m, hm, hdist⟩ := luxemburgKorevaar_muntz_dist_sub_ge hΛ hε0 hε1
  exact ⟨m, hm, fun n g hg ↦ hdist n {k : ℕ | k ≠ n} (by simp) g hg⟩

/-- Under the Luxemburg--Korevaar exponent condition, `muntzSpanVec Λ` is minimal in
`muntzSpanClosure Λ`. -/
theorem isMinimalFamily_muntzSpanVec {Λ : ℕ → ℝ} (hΛ : MeasureTheory.IsMuntzExpCondition Λ) :
    InnerProductSpace.IsMinimalFamily ℂ
      (muntzSpanVec Λ (fun k ↦ by linarith [hΛ.pos k])) := by
  let hΛpos : ∀ k : ℕ, -1 / 2 < Λ k := fun k ↦ by linarith [hΛ.pos k]
  obtain ⟨m, hm, hdist⟩ :=
    luxemburgKorevaar_muntz_dist_ge hΛ (ε := 1 / 2) (by norm_num) (by norm_num)
  rw [InnerProductSpace.isMinimalFamily_iff]
  intro n hn
  let V := (Submodule.span ℂ
    (muntzSpanVec Λ hΛpos '' {k : ℕ | k ≠ n})).topologicalClosure
  let W := muntzSubSpanClosure Λ hΛpos {k : ℕ | k ≠ n}
  have hVW : ∀ v ∈ V, (v : Lp ℂ 2 unitOpenMeasure) ∈ W := by
    have hcl : IsClosed {v : ↥(muntzSpanClosure Λ hΛpos) | (v : Lp ℂ 2 unitOpenMeasure) ∈ W} :=
      (isClosed_muntzSubSpanClosure Λ hΛpos {k : ℕ | k ≠ n}).preimage continuous_subtype_val
    have hsub : (Submodule.span ℂ (muntzSpanVec Λ hΛpos '' {k : ℕ | k ≠ n}) :
        Set ↥(muntzSpanClosure Λ hΛpos)) ⊆ {v | (v : Lp ℂ 2 unitOpenMeasure) ∈ W} := by
      intro v hv
      change (v : Lp ℂ 2 unitOpenMeasure) ∈ W
      induction hv using Submodule.span_induction with
      | mem u hu =>
          rcases hu with ⟨k, hk, rfl⟩
          rw [coe_muntzSpanVec]
          exact muntzUnitLp_mem_muntzSubSpanClosure Λ hΛpos hk
      | zero => exact Submodule.zero_mem W
      | add x y _ _ hx hy => exact Submodule.add_mem W hx hy
      | smul c x _ hx => exact Submodule.smul_mem W c hx
    exact fun v hv ↦ closure_minimal hsub hcl hv
  have hmemW := hVW (muntzSpanVec Λ hΛpos n) hn
  rw [coe_muntzSpanVec] at hmemW
  have hlow := hdist n _ hmemW
  rw [sub_self, norm_zero] at hlow
  have hpos : 0 < m * ((1 : ℝ) - 1 / 2) ^ Λ n :=
    mul_pos hm (Real.rpow_pos_of_pos (by norm_num) _)
  linarith

/-- Under the Luxemburg--Korevaar exponent condition, `muntzSpanVec Λ` is exact (complete and
minimal) in `muntzSpanClosure Λ`. -/
theorem isExactFamily_muntzSpanVec {Λ : ℕ → ℝ} (hΛ : MeasureTheory.IsMuntzExpCondition Λ) :
    InnerProductSpace.IsExactFamily ℂ
      (muntzSpanVec Λ (fun k ↦ by linarith [hΛ.pos k])) := by
  rw [InnerProductSpace.isExactFamily_iff]
  exact ⟨isCompleteFamily_muntzSpanVec Λ _, isMinimalFamily_muntzSpanVec hΛ⟩

end DistanceAndMinimality

end Papers.arxiv_2505_24761

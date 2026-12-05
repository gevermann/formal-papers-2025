module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Balcerek, Adrian Pacheco-Pozo,
   Agnieszka Wyłomańska, Diego Krapf, "Evaluating Gaussianity of heterogeneous fractional
   Brownian motion", arXiv:2501.10472 (v2), https://arxiv.org/abs/2501.10472, DOI:
   https://doi.org/10.1088/1751-8121/adc9e5. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10472.Defs
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Moments and Kurtosis of Lévy and Heterogeneous Fractional Brownian Motion

Formalization of Sections 2 and 3 (Equations 1–13) of *Evaluating Gaussianity of heterogeneous
fractional Brownian motion* (`arXiv:2501.10472v2`):

- **Section 2 (`\label{sec1}`, Eqs. 1–3)**: Riemann–Liouville fractional kernel `L²` integrability
  on `(0, t]`, definition of Lévy fractional Brownian motion `B_H(t)` as a Wiener integral against
  Brownian motion (`\label{eq:levy}`), its Gaussian law `N(0, 2 D t^{2H})`, second and fourth
  moments, and Gaussian kurtosis `K(t) = 3`.
- **Section 3 (`\label{sec3}`, Eqs. 5–13)**: Heterogeneous fractional Brownian motion `X(t)` with
  a stochastic diffusivity process `D(t)` (`\label{eq:RL_sFBM}`), conditional Gaussian law given a
  diffusivity trajectory `d`, conditional mean-squared displacement (Eq. 5), conditional fourth
  moment as a double time integral (Eq. 11), unconditional second and fourth moments (Eqs. 5 and
  12), and the general kurtosis formula `K(t)` (`\label{eq:kurtosis_process}`, Eq. 13).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2501_10472

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

/-! ### Private Measure-Theoretic and Integration Helpers -/

private lemma map_coe_timeMeasure (T : ℝ≥0) :
    (timeMeasure T).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)) := by
  ext s hs
  rw [Measure.map_apply measurable_coe_nnreal_real hs,
    timeMeasure_apply T (measurable_coe_nnreal_real hs),
    Measure.restrict_apply hs]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
  constructor
  · rintro ⟨a, ⟨hxa, ha0, haT⟩, rfl⟩
    exact ⟨hxa, NNReal.coe_pos.mpr ha0, NNReal.coe_le_coe.mpr haT⟩
  · rintro ⟨hx, hx0, hxT⟩
    refine ⟨⟨x, hx0.le⟩, ⟨hx, ?_, ?_⟩, rfl⟩
    · exact NNReal.coe_pos.mp hx0
    · exact NNReal.coe_le_coe.mp hxT

private lemma integrable_timeMeasure_iff {T : ℝ≥0} {g : ℝ → ℝ} :
    Integrable (fun s : ℝ≥0 ↦ g (s : ℝ)) (timeMeasure T) ↔
      IntegrableOn g (Set.Ioc (0 : ℝ) (T : ℝ)) volume := by
  have hemb := NNReal.isClosedEmbedding_coe.measurableEmbedding
  rw [← Function.comp_def g, ← hemb.integrable_map_iff, map_coe_timeMeasure]
  rfl

private lemma integral_timeMeasure_eq_intervalIntegral (T : ℝ≥0) (g : ℝ → ℝ) :
    ∫ s : ℝ≥0, g (s : ℝ) ∂(timeMeasure T) = ∫ x in (0 : ℝ)..(T : ℝ), g x := by
  have hemb := NNReal.isClosedEmbedding_coe.measurableEmbedding
  rw [← hemb.integral_map, map_coe_timeMeasure,
    intervalIntegral.integral_of_le (NNReal.coe_nonneg T)]

private lemma integrableOn_rpow_sub_left {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (α - 1)) (Set.Ioc (0 : ℝ) t) volume := by
  have hint : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at hint
  have hmp : MeasurePreserving (fun s : ℝ ↦ t - s)
      (volume.restrict (Set.Ioo (0 : ℝ) t)) (volume.restrict (Set.Ioo (0 : ℝ) t)) := by
    have h1 : MeasurePreserving (fun s : ℝ ↦ t - s) volume volume :=
      Measure.measurePreserving_sub_left volume t
    have hpre : (fun s : ℝ ↦ t - s) ⁻¹' Set.Ioo (0 : ℝ) t = Set.Ioo (0 : ℝ) t := by
      ext s
      simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith
    simpa only [hpre] using
      h1.restrict_preimage_emb (Homeomorph.subLeft t).measurableEmbedding (Set.Ioo (0 : ℝ) t)
  rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hint ⊢
  exact hmp.integrable_comp_emb (Homeomorph.subLeft t).measurableEmbedding |>.mpr hint

private lemma integrable_sq_gaussianReal_zero (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) :=
  (memLp_two_iff_integrable_sq (by fun_prop)).mp
    (memLp_id_gaussianReal' (μ := 0) (v := v) 2 ENNReal.ofNat_ne_top)

private lemma integrable_pow_four_gaussianReal_zero (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 v) := by
  have h4 := (memLp_id_gaussianReal' (μ := 0) (v := v) 4 ENNReal.ofNat_ne_top).integrable_norm_rpow
    (by norm_num) ENNReal.ofNat_ne_top
  refine h4.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [id_eq, ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat]
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]

private lemma integral_sq_gaussianReal_zero (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
  rw [integral_sq_gaussianReal 0 v]
  ring

private lemma integral_pow_four_gaussianReal_zero (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
  simpa using integral_sub_pow_four_gaussianReal 0 v

/-! ### Section 2: Riemann–Liouville Kernel and Lévy FBM (`\label{sec1}`, Eqs. 1–3) -/

/-- Exact Riemann–Liouville power-law integral `∫_0^t (t - s)^{α - 1} ds = t^α / α` for `α > 0`
and `t ≥ 0`. -/
theorem intervalIntegral_rpow_sub_eq {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, (t - s) ^ (α - 1) = t ^ α / α := by
  have h1 : ∫ s in (0 : ℝ)..t, (t - s) ^ (α - 1) =
      ∫ s in Set.Ioc (0 : ℝ) t, (t - s) ^ (α - 1) :=
    intervalIntegral.integral_of_le ht
  rw [h1, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_comp_sub_left (f := fun u : ℝ ↦ u ^ (α - 1)) t,
    sub_zero, sub_self, integral_rpow (Or.inl (by linarith)), sub_add_cancel,
    Real.zero_rpow hα.ne', sub_zero]

private lemma rlKernel_sq_eqOn_Ioo {H D : ℝ} (hH : 0 < H) (hD : 0 ≤ D) (t : ℝ≥0) :
    Set.EqOn (fun x : ℝ ↦ rlKernel H D (t : ℝ) x ^ 2)
      (fun x : ℝ ↦ 4 * H * D * ((t : ℝ) - x) ^ (2 * H - 1)) (Set.Ioo (0 : ℝ) (t : ℝ)) := by
  intro x hx
  dsimp only
  rw [rlKernel_of_mem hx.1.le hx.2, mul_pow,
    Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) hH.le) hD),
    ← Real.rpow_two, ← Real.rpow_mul (sub_nonneg.mpr hx.2.le)]
  ring_nf

/-- The Riemann–Liouville fractional kernel `s ↦ √(4 H D) (t - s)^{H - 1/2}` belongs to
`L²(timeMeasure t)` for all `H > 0`, `D ≥ 0`, and `t ≥ 0` (`\label{eq:levy}`). -/
theorem memLp_rlKernel_timeMeasure {H D : ℝ} (hH : 0 < H) (hD : 0 ≤ D) (t : ℝ≥0) :
    MemLp (fun s : ℝ≥0 ↦ rlKernel H D (t : ℝ) (s : ℝ)) 2 (timeMeasure t) := by
  have hmeas : Measurable (fun x : ℝ ↦ rlKernel H D (t : ℝ) x) := by
    have heq : (fun x : ℝ ↦ rlKernel H D (t : ℝ) x) =
        fun x : ℝ ↦ if 0 ≤ x ∧ x < (t : ℝ) then
          Real.sqrt (4 * H * D) * ((t : ℝ) - x) ^ (H - 1 / 2) else 0 := by
      ext x
      by_cases hx : 0 ≤ x ∧ x < (t : ℝ)
      · rw [rlKernel_of_mem hx.1 hx.2, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
      · rw [rlKernel_of_not_mem hx, ite_eq_right_iff.mpr fun h ↦ absurd h hx]
    rw [heq]
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_Ici.inter measurableSet_Iio
    · fun_prop
  rw [← Function.comp_def (fun x : ℝ ↦ rlKernel H D (t : ℝ) x),
    memLp_two_iff_integrable_sq (hmeas.comp measurable_coe_nnreal_real).aestronglyMeasurable,
    Function.comp_def,
    integrable_timeMeasure_iff (g := fun x : ℝ ↦ rlKernel H D (t : ℝ) x ^ 2),
    IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hint : IntegrableOn (fun x : ℝ ↦ 4 * H * D * ((t : ℝ) - x) ^ (2 * H - 1))
      (Set.Ioo (0 : ℝ) (t : ℝ)) volume := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (integrableOn_rpow_sub_left (by linarith) (NNReal.coe_nonneg t)).const_mul _
  exact hint.congr_fun (rlKernel_sq_eqOn_Ioo hH hD t).symm measurableSet_Ioo

/-- Squared `L²(timeMeasure t)` norm of the Riemann–Liouville kernel equals `2 D t^{2H}`. -/
theorem norm_sq_rlKernel_toLp {H D : ℝ} (hH : 0 < H) (hD : 0 ≤ D) (t : ℝ≥0) :
    ‖(memLp_rlKernel_timeMeasure hH hD t).toLp _‖ ^ 2 = 2 * D * (t : ℝ) ^ (2 * H) := by
  have hmem := memLp_rlKernel_timeMeasure hH hD t
  have hnorm : ‖hmem.toLp _‖ ^ 2 =
      ∫ s : ℝ≥0, rlKernel H D (t : ℝ) (s : ℝ) ^ 2 ∂(timeMeasure t) := by
    rw [Lp.norm_toLp]
    have he := hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top
    rw [he]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat]
    simp_rw [sq_abs]
    have hnn : 0 ≤ ∫ s : ℝ≥0, rlKernel H D (t : ℝ) (s : ℝ) ^ 2 ∂(timeMeasure t) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_two,
      ← Real.rpow_mul hnn, inv_mul_cancel₀ (by norm_num), Real.rpow_one]
  rw [hnorm,
    integral_timeMeasure_eq_intervalIntegral t (fun x : ℝ ↦ rlKernel H D (t : ℝ) x ^ 2),
    intervalIntegral.integral_of_le (NNReal.coe_nonneg t),
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    setIntegral_congr_fun measurableSet_Ioo (rlKernel_sq_eqOn_Ioo hH hD t),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (NNReal.coe_nonneg t),
    intervalIntegral.integral_const_mul,
    intervalIntegral_rpow_sub_eq (by linarith) (NNReal.coe_nonneg t)]
  have hH0 : H ≠ 0 := hH.ne'
  field_simp [hH0]
  ring

/-- Lévy's non-equilibrated fractional Brownian motion `B_H(t)` represented via the Wiener
integral of the Riemann–Liouville kernel (`\label{eq:levy}`, Eq. 1). -/
noncomputable def levyFBM {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsPreBrownianReal W P) (H D : ℝ) (hH : 0 < H) (hD : 0 ≤ D) (t : ℝ≥0) : Ω → ℝ :=
  ⇑(hW.wienerIntegralL2 t ((memLp_rlKernel_timeMeasure hH hD t).toLp _))

/-- Definitional formula for `levyFBM`. -/
theorem levyFBM_def {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsPreBrownianReal W P) (H D : ℝ) (hH : 0 < H) (hD : 0 ≤ D) (t : ℝ≥0) :
    levyFBM hW H D hH hD t =
      ⇑(hW.wienerIntegralL2 t ((memLp_rlKernel_timeMeasure hH hD t).toLp _)) := by
  dsimp only [levyFBM]

/-- At each time `t ≥ 0`, Lévy FBM `B_H(t)` has centered Gaussian law `N(0, 2 D t^{2H})`. -/
theorem hasLaw_levyFBM {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsPreBrownianReal W P) {H D : ℝ} (hH : 0 < H) (hD : 0 ≤ D) (t : ℝ≥0) :
    HasLaw (levyFBM hW H D hH hD t)
      (gaussianReal 0 ((2 * D * (t : ℝ) ^ (2 * H)).toNNReal)) P := by
  rw [levyFBM_def]
  have hlaw := hW.hasLaw_wienerIntegralL2 t ((memLp_rlKernel_timeMeasure hH hD t).toLp _)
  have hv : ‖(memLp_rlKernel_timeMeasure hH hD t).toLp _‖₊ ^ 2 =
      (2 * D * (t : ℝ) ^ (2 * H)).toNNReal := by
    apply NNReal.eq
    push_cast
    rw [norm_sq_rlKernel_toLp hH hD t,
      Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (by norm_num) hD)
        (Real.rpow_nonneg (NNReal.coe_nonneg t) _))]
  rwa [hv] at hlaw

/-- Mean-squared displacement `𝔼[B_H(t)^2] = 2 D t^{2H}` of Lévy FBM. -/
theorem integral_sq_levyFBM {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsPreBrownianReal W P) {H D : ℝ} (hH : 0 < H) (hD : 0 ≤ D) (t : ℝ≥0) :
    ∫ ω, levyFBM hW H D hH hD t ω ^ 2 ∂P = 2 * D * (t : ℝ) ^ (2 * H) := by
  have hlaw := hasLaw_levyFBM hW hH hD t
  rw [← Function.comp_def (fun x : ℝ ↦ x ^ 2), hlaw.integral_comp (by fun_prop),
    integral_sq_gaussianReal_zero,
    Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (by norm_num) hD)
      (Real.rpow_nonneg (NNReal.coe_nonneg t) _))]

/-- Fourth moment `𝔼[B_H(t)^4] = 12 D^2 t^{4H}` of Lévy FBM. -/
theorem integral_pow_four_levyFBM {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsPreBrownianReal W P) {H D : ℝ} (hH : 0 < H) (hD : 0 ≤ D) (t : ℝ≥0) :
    ∫ ω, levyFBM hW H D hH hD t ω ^ 4 ∂P = 12 * D ^ 2 * (t : ℝ) ^ (4 * H) := by
  have hlaw := hasLaw_levyFBM hW hH hD t
  rw [← Function.comp_def (fun x : ℝ ↦ x ^ 4), hlaw.integral_comp (by fun_prop),
    integral_pow_four_gaussianReal_zero,
    Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (by norm_num) hD)
      (Real.rpow_nonneg (NNReal.coe_nonneg t) _))]
  have htpow : ((t : ℝ) ^ (2 * H)) ^ 2 = (t : ℝ) ^ (4 * H) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (NNReal.coe_nonneg t)]
    ring_nf
  calc
    3 * (2 * D * (t : ℝ) ^ (2 * H)) ^ 2 = 12 * D ^ 2 * ((t : ℝ) ^ (2 * H)) ^ 2 := by ring
    _ = 12 * D ^ 2 * (t : ℝ) ^ (4 * H) := by rw [htpow]

/-- Kurtosis of Lévy FBM equals `3` for all `H > 0`, `D > 0`, and `t > 0` (`\label{sec3}`). -/
theorem kurtosis_levyFBM {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsPreBrownianReal W P) {H D : ℝ} (hH : 0 < H) (hD : 0 < D) {t : ℝ≥0} (ht : 0 < t) :
    kurtosis (levyFBM hW H D hH hD.le t) P = 3 := by
  rw [kurtosis_def, integral_pow_four_levyFBM hW hH hD.le t, integral_sq_levyFBM hW hH hD.le t]
  have htpow : ((t : ℝ) ^ (2 * H)) ^ 2 = (t : ℝ) ^ (4 * H) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (NNReal.coe_nonneg t)]
    ring_nf
  have hD0 : D ≠ 0 := hD.ne'
  have ht0 : (t : ℝ) ^ (4 * H) ≠ 0 :=
    (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr ht) _).ne'
  calc
    (12 * D ^ 2 * (t : ℝ) ^ (4 * H)) / (2 * D * (t : ℝ) ^ (2 * H)) ^ 2
        = (12 * D ^ 2 * (t : ℝ) ^ (4 * H)) / (4 * D ^ 2 * ((t : ℝ) ^ (2 * H)) ^ 2) := by ring
    _ = (12 * D ^ 2 * (t : ℝ) ^ (4 * H)) / (4 * D ^ 2 * (t : ℝ) ^ (4 * H)) := by rw [htpow]
    _ = 3 := by field_simp [hD0, ht0]; ring

/-! ### Section 3: Heterogeneous FBM for Deterministic Diffusivity Paths (Eqs. 3, 5–11) -/

private lemma heterogeneousRLKernel_sq_eqOn_Ioo {H : ℝ} (hH : 0 < H) {d : ℝ≥0 → ℝ}
    (hd_nonneg : ∀ s, 0 ≤ d s) (t : ℝ≥0) :
    Set.EqOn (fun x : ℝ ↦ heterogeneousRLKernel H d t (Real.toNNReal x) ^ 2)
      (fun x : ℝ ↦ 4 * H * (d (Real.toNNReal x) * ((t : ℝ) - x) ^ (2 * H - 1)))
      (Set.Ioo (0 : ℝ) (t : ℝ)) := by
  intro x hx
  dsimp only
  have hlt : Real.toNNReal x < t := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal x hx.1.le]
    exact hx.2
  rw [heterogeneousRLKernel_of_lt hlt, Real.coe_toNNReal x hx.1.le,
    max_eq_left (hd_nonneg (Real.toNNReal x)), mul_pow,
    Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) hH.le) (hd_nonneg _)),
    ← Real.rpow_two, ← Real.rpow_mul (sub_nonneg.mpr hx.2.le)]
  ring_nf

private lemma integrableOn_diffusivity_rpow {H : ℝ} (hH : 0 < H) {d : ℝ≥0 → ℝ}
    (hd_meas : Measurable d) (hd_nonneg : ∀ s, 0 ≤ d s) {M : ℝ} {t : ℝ≥0}
    (hd_bdd : ∀ s ∈ Set.Ioc 0 t, d s ≤ M) :
    IntegrableOn (fun x : ℝ ↦ d (Real.toNNReal x) * ((t : ℝ) - x) ^ (2 * H - 1))
      (Set.Ioc (0 : ℝ) (t : ℝ)) volume := by
  have hdom : IntegrableOn (fun x : ℝ ↦ max M 0 * ((t : ℝ) - x) ^ (2 * H - 1))
      (Set.Ioc (0 : ℝ) (t : ℝ)) volume :=
    (integrableOn_rpow_sub_left (by linarith) (NNReal.coe_nonneg t)).const_mul _
  refine hdom.mono' ?_ ?_
  · exact ((hd_meas.comp measurable_real_toNNReal).mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hmem : Real.toNNReal x ∈ Set.Ioc 0 t := by
      refine ⟨?_, ?_⟩
      · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal x hx.1.le]
        exact hx.1
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal x hx.1.le]
        exact hx.2
    rw [Real.norm_of_nonneg (mul_nonneg (hd_nonneg _)
      (Real.rpow_nonneg (sub_nonneg.mpr hx.2) _))]
    exact mul_le_mul_of_nonneg_right ((hd_bdd _ hmem).trans (le_max_left M 0))
      (Real.rpow_nonneg (sub_nonneg.mpr hx.2) _)

private lemma integral_diffusivity_rpow_nonneg {H : ℝ} {d : ℝ≥0 → ℝ}
    (hd_nonneg : ∀ s, 0 ≤ d s) (t : ℝ≥0) :
    0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), d (Real.toNNReal s) * ((t : ℝ) - s) ^ (2 * H - 1) := by
  rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
  refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
  exact mul_nonneg (hd_nonneg _) (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)

/-- The heterogeneous Riemann–Liouville kernel `s ↦ √(4 H d(s)) (t - s)^{H - 1/2}` belongs to
`L²(timeMeasure t)` for any measurable nonnegative diffusivity path `d` bounded on `(0, t]`
(`\label{eq:RL_sFBM}`, Eq. 3). -/
theorem memLp_heterogeneousRLKernel_timeMeasure {H : ℝ} (hH : 0 < H) {d : ℝ≥0 → ℝ}
    (hd_meas : Measurable d) (hd_nonneg : ∀ s, 0 ≤ d s) {M : ℝ} (t : ℝ≥0)
    (hd_bdd : ∀ s ∈ Set.Ioc 0 t, d s ≤ M) :
    MemLp (heterogeneousRLKernel H d t) 2 (timeMeasure t) := by
  have hmeas : Measurable (heterogeneousRLKernel H d t) := by
    have heq : heterogeneousRLKernel H d t =
        fun s : ℝ≥0 ↦ if s < t then
          Real.sqrt (4 * H * max (d s) 0) * ((t : ℝ) - (s : ℝ)) ^ (H - 1 / 2) else 0 := by
      ext s
      by_cases hst : s < t
      · rw [heterogeneousRLKernel_of_lt hst, ite_eq_left_iff.mpr fun h ↦ absurd hst h]
      · rw [heterogeneousRLKernel_of_le (not_lt.mp hst), ite_eq_right_iff.mpr fun h ↦ absurd h hst]
    rw [heq]
    refine Measurable.ite measurableSet_Iio ?_ measurable_const
    exact ((measurable_const.mul (hd_meas.max measurable_const)).sqrt).mul (by fun_prop)
  rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
  have hcomp : (fun s : ℝ≥0 ↦ heterogeneousRLKernel H d t s ^ 2) =
      fun s : ℝ≥0 ↦ heterogeneousRLKernel H d t (Real.toNNReal (s : ℝ)) ^ 2 := by
    ext s
    rw [Real.toNNReal_coe]
  rw [hcomp,
    integrable_timeMeasure_iff
      (g := fun x : ℝ ↦ heterogeneousRLKernel H d t (Real.toNNReal x) ^ 2),
    IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hint : IntegrableOn
      (fun x : ℝ ↦ 4 * H * (d (Real.toNNReal x) * ((t : ℝ) - x) ^ (2 * H - 1)))
      (Set.Ioo (0 : ℝ) (t : ℝ)) volume := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (integrableOn_diffusivity_rpow hH hd_meas hd_nonneg hd_bdd).const_mul _
  exact hint.congr_fun (heterogeneousRLKernel_sq_eqOn_Ioo hH hd_nonneg t).symm measurableSet_Ioo

/-- Squared `L²(timeMeasure t)` norm of the heterogeneous Riemann–Liouville kernel equals
`4 H ∫_0^t d(s) (t - s)^{2H - 1} ds`. -/
theorem norm_sq_heterogeneousRLKernel_toLp {H : ℝ} (hH : 0 < H) {d : ℝ≥0 → ℝ}
    (hd_meas : Measurable d) (hd_nonneg : ∀ s, 0 ≤ d s) {M : ℝ} (t : ℝ≥0)
    (hd_bdd : ∀ s ∈ Set.Ioc 0 t, d s ≤ M) :
    ‖(memLp_heterogeneousRLKernel_timeMeasure hH hd_meas hd_nonneg t hd_bdd).toLp _‖ ^ 2 =
      4 * H * ∫ s in (0 : ℝ)..(t : ℝ), d (Real.toNNReal s) * ((t : ℝ) - s) ^ (2 * H - 1) := by
  have hmem := memLp_heterogeneousRLKernel_timeMeasure hH hd_meas hd_nonneg t hd_bdd
  have hnorm : ‖hmem.toLp _‖ ^ 2 =
      ∫ s : ℝ≥0, heterogeneousRLKernel H d t (Real.toNNReal (s : ℝ)) ^ 2 ∂(timeMeasure t) := by
    rw [Lp.norm_toLp]
    have he := hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top
    rw [he]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat, Real.toNNReal_coe]
    simp_rw [sq_abs]
    have hnn : 0 ≤ ∫ s : ℝ≥0, heterogeneousRLKernel H d t s ^ 2 ∂(timeMeasure t) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_two,
      ← Real.rpow_mul hnn, inv_mul_cancel₀ (by norm_num), Real.rpow_one]
  rw [hnorm,
    integral_timeMeasure_eq_intervalIntegral t
      (fun x : ℝ ↦ heterogeneousRLKernel H d t (Real.toNNReal x) ^ 2),
    intervalIntegral.integral_of_le (NNReal.coe_nonneg t),
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    setIntegral_congr_fun measurableSet_Ioo (heterogeneousRLKernel_sq_eqOn_Ioo hH hd_nonneg t),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (NNReal.coe_nonneg t),
    intervalIntegral.integral_const_mul]

/-- Heterogeneous fractional Brownian motion `X(t)` conditioned on a deterministic diffusivity
trajectory `d : ℝ≥0 → ℝ`, constructed as the Wiener integral of `heterogeneousRLKernel`
(`\label{eq:RL_sFBM}`, Eq. 3). -/
noncomputable def heterogeneousFBMPath {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hW : IsPreBrownianReal W P) {H : ℝ} (hH : 0 < H)
    {d : ℝ≥0 → ℝ} (hd_meas : Measurable d) (hd_nonneg : ∀ s, 0 ≤ d s)
    {M : ℝ} (t : ℝ≥0) (hd_bdd : ∀ s ∈ Set.Ioc 0 t, d s ≤ M) : Ω → ℝ :=
  ⇑(hW.wienerIntegralL2 t
    ((memLp_heterogeneousRLKernel_timeMeasure hH hd_meas hd_nonneg t hd_bdd).toLp _))

/-- Definitional formula for `heterogeneousFBMPath`. -/
theorem heterogeneousFBMPath_def {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hW : IsPreBrownianReal W P) {H : ℝ} (hH : 0 < H)
    {d : ℝ≥0 → ℝ} (hd_meas : Measurable d) (hd_nonneg : ∀ s, 0 ≤ d s)
    {M : ℝ} (t : ℝ≥0) (hd_bdd : ∀ s ∈ Set.Ioc 0 t, d s ≤ M) :
    heterogeneousFBMPath hW hH hd_meas hd_nonneg t hd_bdd =
      ⇑(hW.wienerIntegralL2 t
        ((memLp_heterogeneousRLKernel_timeMeasure hH hd_meas hd_nonneg t hd_bdd).toLp _)) := by
  dsimp only [heterogeneousFBMPath]

/-- Conditional on a diffusivity path `d`, `heterogeneousFBMPath` at time `t` is centered
Gaussian with variance `4 H ∫_0^t d(s) (t - s)^{2H - 1} ds`. -/
theorem hasLaw_heterogeneousFBMPath {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hW : IsPreBrownianReal W P) {H : ℝ} (hH : 0 < H)
    {d : ℝ≥0 → ℝ} (hd_meas : Measurable d) (hd_nonneg : ∀ s, 0 ≤ d s)
    {M : ℝ} (t : ℝ≥0) (hd_bdd : ∀ s ∈ Set.Ioc 0 t, d s ≤ M) :
    HasLaw (heterogeneousFBMPath hW hH hd_meas hd_nonneg t hd_bdd)
      (gaussianReal 0
        ((4 * H * ∫ s in (0 : ℝ)..(t : ℝ),
          d (Real.toNNReal s) * ((t : ℝ) - s) ^ (2 * H - 1)).toNNReal)) P := by
  rw [heterogeneousFBMPath_def]
  have hlaw := hW.hasLaw_wienerIntegralL2 t
    ((memLp_heterogeneousRLKernel_timeMeasure hH hd_meas hd_nonneg t hd_bdd).toLp _)
  have hv : ‖(memLp_heterogeneousRLKernel_timeMeasure hH hd_meas hd_nonneg t hd_bdd).toLp _‖₊ ^ 2 =
      (4 * H * ∫ s in (0 : ℝ)..(t : ℝ),
        d (Real.toNNReal s) * ((t : ℝ) - s) ^ (2 * H - 1)).toNNReal := by
    apply NNReal.eq
    push_cast
    rw [norm_sq_heterogeneousRLKernel_toLp hH hd_meas hd_nonneg t hd_bdd,
      Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (by norm_num) hH.le)
        (integral_diffusivity_rpow_nonneg hd_nonneg t))]
  rwa [hv] at hlaw

/-- Conditional mean-squared displacement `𝔼[X(t)^2 | d] = 4 H ∫_0^t d(s) (t - s)^{2H - 1} ds`
(conditional form of Eq. 5). -/
theorem integral_sq_heterogeneousFBMPath {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hW : IsPreBrownianReal W P) {H : ℝ} (hH : 0 < H)
    {d : ℝ≥0 → ℝ} (hd_meas : Measurable d) (hd_nonneg : ∀ s, 0 ≤ d s)
    {M : ℝ} (t : ℝ≥0) (hd_bdd : ∀ s ∈ Set.Ioc 0 t, d s ≤ M) :
    ∫ ω, heterogeneousFBMPath hW hH hd_meas hd_nonneg t hd_bdd ω ^ 2 ∂P =
      4 * H * ∫ s in (0 : ℝ)..(t : ℝ), d (Real.toNNReal s) * ((t : ℝ) - s) ^ (2 * H - 1) := by
  have hlaw := hasLaw_heterogeneousFBMPath hW hH hd_meas hd_nonneg t hd_bdd
  rw [← Function.comp_def (fun x : ℝ ↦ x ^ 2), hlaw.integral_comp (by fun_prop),
    integral_sq_gaussianReal_zero,
    Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (by norm_num) hH.le)
      (integral_diffusivity_rpow_nonneg hd_nonneg t))]

/-- Conditional fourth moment `𝔼[X(t)^4 | d]` expressed as a double time integral via the
Gaussian fourth-moment (Isserlis) identity `𝔼[Z^4] = 3 (𝔼[Z^2])^2` (`\label{eq:noise_avg}`,
Eq. 11). -/
theorem integral_pow_four_heterogeneousFBMPath {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsPreBrownianReal W P) {H : ℝ} (hH : 0 < H)
    {d : ℝ≥0 → ℝ} (hd_meas : Measurable d) (hd_nonneg : ∀ s, 0 ≤ d s)
    {M : ℝ} (t : ℝ≥0) (hd_bdd : ∀ s ∈ Set.Ioc 0 t, d s ≤ M) :
    ∫ ω, heterogeneousFBMPath hW hH hd_meas hd_nonneg t hd_bdd ω ^ 4 ∂P =
      3 * (4 * H) ^ 2 *
        ∫ s in (0 : ℝ)..(t : ℝ), ∫ u in (0 : ℝ)..(t : ℝ),
          d (Real.toNNReal s) * d (Real.toNNReal u) *
            ((t : ℝ) - s) ^ (2 * H - 1) * ((t : ℝ) - u) ^ (2 * H - 1) := by
  have hlaw := hasLaw_heterogeneousFBMPath hW hH hd_meas hd_nonneg t hd_bdd
  rw [← Function.comp_def (fun x : ℝ ↦ x ^ 4), hlaw.integral_comp (by fun_prop),
    integral_pow_four_gaussianReal_zero,
    Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (by norm_num) hH.le)
      (integral_diffusivity_rpow_nonneg hd_nonneg t))]
  set I : ℝ := ∫ s in (0 : ℝ)..(t : ℝ), d (Real.toNNReal s) * ((t : ℝ) - s) ^ (2 * H - 1)
  have hsq : I ^ 2 = ∫ s in (0 : ℝ)..(t : ℝ), ∫ u in (0 : ℝ)..(t : ℝ),
      d (Real.toNNReal s) * d (Real.toNNReal u) *
        ((t : ℝ) - s) ^ (2 * H - 1) * ((t : ℝ) - u) ^ (2 * H - 1) := by
    have hinner : ∀ s : ℝ,
        (∫ u in (0 : ℝ)..(t : ℝ),
          d (Real.toNNReal s) * d (Real.toNNReal u) *
            ((t : ℝ) - s) ^ (2 * H - 1) * ((t : ℝ) - u) ^ (2 * H - 1)) =
        (d (Real.toNNReal s) * ((t : ℝ) - s) ^ (2 * H - 1)) * I := by
      intro s
      have hrearr :
          (fun u : ℝ ↦ d (Real.toNNReal s) * d (Real.toNNReal u) *
            ((t : ℝ) - s) ^ (2 * H - 1) * ((t : ℝ) - u) ^ (2 * H - 1)) =
          fun u : ℝ ↦ (d (Real.toNNReal s) * ((t : ℝ) - s) ^ (2 * H - 1)) *
            (d (Real.toNNReal u) * ((t : ℝ) - u) ^ (2 * H - 1)) := by
        ext u
        ring
      rw [hrearr, intervalIntegral.integral_const_mul]
    simp_rw [hinner]
    rw [intervalIntegral.integral_mul_const, sq]
  calc
    3 * (4 * H * I) ^ 2 = 3 * (4 * H) ^ 2 * I ^ 2 := by ring
    _ = 3 * (4 * H) ^ 2 *
        ∫ s in (0 : ℝ)..(t : ℝ), ∫ u in (0 : ℝ)..(t : ℝ),
          d (Real.toNNReal s) * d (Real.toNNReal u) *
            ((t : ℝ) - s) ^ (2 * H - 1) * ((t : ℝ) - u) ^ (2 * H - 1) := by rw [hsq]

/-! ### Section 3: Unconditional Moments and General Kurtosis (Eqs. 5, 12, 13) -/

private lemma integral_integral_Ioc_rpow_swap {Ω_D : Type*} [MeasurableSpace Ω_D]
    {P_D : Measure Ω_D} [IsProbabilityMeasure P_D] {H : ℝ} (hH : 0 < H) (t : ℝ≥0)
    {G : Ω_D → ℝ → ℝ} (hG_meas : Measurable (Function.uncurry G))
    {C : ℝ}
    (hG_bound : ∀ ω_D, ∀ s ∈ Set.Ioc (0 : ℝ) (t : ℝ),
      ‖G ω_D s‖ ≤ C * ((t : ℝ) - s) ^ (2 * H - 1)) :
    ∫ ω_D, (∫ s in (0 : ℝ)..(t : ℝ), G ω_D s) ∂P_D =
      ∫ s in (0 : ℝ)..(t : ℝ), (∫ ω_D, G ω_D s ∂P_D) := by
  let μ_I : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))
  have hdom_I : Integrable (fun s : ℝ ↦ C * ((t : ℝ) - s) ^ (2 * H - 1)) μ_I :=
    (integrableOn_rpow_sub_left (by linarith) (NNReal.coe_nonneg t)).const_mul C
  have hdom_prod : Integrable (fun p : Ω_D × ℝ ↦ C * ((t : ℝ) - p.2) ^ (2 * H - 1))
      (P_D.prod μ_I) :=
    ((measurePreserving_snd (μ := P_D) (ν := μ_I)).integrable_comp
      hdom_I.aestronglyMeasurable).mpr hdom_I
  have hint_prod : Integrable (Function.uncurry G) (P_D.prod μ_I) := by
    refine hdom_prod.mono' hG_meas.aestronglyMeasurable ?_
    have hae_I : ∀ᵐ s ∂μ_I, s ∈ Set.Ioc (0 : ℝ) (t : ℝ) :=
      ae_restrict_mem measurableSet_Ioc
    have hae_prod : ∀ᵐ p : Ω_D × ℝ ∂(P_D.prod μ_I), p.2 ∈ Set.Ioc (0 : ℝ) (t : ℝ) := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd)]
      exact Filter.Eventually.of_forall fun _ ↦ hae_I
    filter_upwards [hae_prod] with p hp
    exact hG_bound p.1 p.2 hp
  simp_rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
  exact integral_integral_swap hint_prod

private lemma integral_diffusivity_mean_rpow {Ω_D : Type*} [MeasurableSpace Ω_D]
    {P_D : Measure Ω_D} [IsProbabilityMeasure P_D] {H : ℝ} (hH : 0 < H)
    {D : ℝ≥0 → Ω_D → ℝ} (hD_meas : Measurable (Function.uncurry D))
    (hD_nonneg : ∀ s ω_D, 0 ≤ D s ω_D) {M : ℝ} (t : ℝ≥0)
    (hD_bdd : ∀ s ∈ Set.Ioc 0 t, ∀ ω_D, D s ω_D ≤ M) :
    ∫ ω_D, (4 * H * ∫ s in (0 : ℝ)..(t : ℝ),
        D (Real.toNNReal s) ω_D * ((t : ℝ) - s) ^ (2 * H - 1)) ∂P_D =
      4 * H * ∫ s in (0 : ℝ)..(t : ℝ),
        (∫ ω_D, D (Real.toNNReal s) ω_D ∂P_D) * ((t : ℝ) - s) ^ (2 * H - 1) := by
  rw [integral_const_mul]
  congr 1
  have hG_meas : Measurable (Function.uncurry fun ω_D s ↦
      D (Real.toNNReal s) ω_D * ((t : ℝ) - s) ^ (2 * H - 1)) :=
    (hD_meas.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk
      measurable_fst)).mul (by fun_prop)
  have hswap := integral_integral_Ioc_rpow_swap (P_D := P_D) hH t
    (G := fun ω_D s ↦ D (Real.toNNReal s) ω_D * ((t : ℝ) - s) ^ (2 * H - 1))
    hG_meas
    (fun ω_D s hs ↦ by
      have hmem : Real.toNNReal s ∈ Set.Ioc 0 t := by
        refine ⟨?_, ?_⟩
        · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s hs.1.le]; exact hs.1
        · rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1.le]; exact hs.2
      rw [Real.norm_of_nonneg (mul_nonneg (hD_nonneg _ _)
        (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _))]
      exact mul_le_mul_of_nonneg_right ((hD_bdd _ hmem ω_D).trans (le_max_left M 0))
        (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _))
  rw [hswap]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [integral_mul_const]

private lemma integral_diffusivity_corr_rpow {Ω_D : Type*} [MeasurableSpace Ω_D]
    {P_D : Measure Ω_D} [IsProbabilityMeasure P_D] {H : ℝ} (hH : 0 < H)
    {D : ℝ≥0 → Ω_D → ℝ} (hD_meas : Measurable (Function.uncurry D))
    (hD_nonneg : ∀ s ω_D, 0 ≤ D s ω_D) {M : ℝ} (t : ℝ≥0)
    (hD_bdd : ∀ s ∈ Set.Ioc 0 t, ∀ ω_D, D s ω_D ≤ M) :
    ∫ ω_D, (3 * (4 * H) ^ 2 *
        ∫ s in (0 : ℝ)..(t : ℝ), ∫ u in (0 : ℝ)..(t : ℝ),
          D (Real.toNNReal s) ω_D * D (Real.toNNReal u) ω_D *
            ((t : ℝ) - s) ^ (2 * H - 1) * ((t : ℝ) - u) ^ (2 * H - 1)) ∂P_D =
      3 * (4 * H) ^ 2 *
        ∫ s in (0 : ℝ)..(t : ℝ), ∫ u in (0 : ℝ)..(t : ℝ),
          (∫ ω_D, D (Real.toNNReal s) ω_D * D (Real.toNNReal u) ω_D ∂P_D) *
            ((t : ℝ) - s) ^ (2 * H - 1) * ((t : ℝ) - u) ^ (2 * H - 1) := by
  rw [integral_const_mul]
  congr 1
  let K : Ω_D → ℝ → ℝ → ℝ := fun ω_D s u ↦
    D (Real.toNNReal s) ω_D * D (Real.toNNReal u) ω_D *
      ((t : ℝ) - s) ^ (2 * H - 1) * ((t : ℝ) - u) ^ (2 * H - 1)
  have hK_meas : Measurable (Function.uncurry fun (q : Ω_D × ℝ) (u : ℝ) ↦ K q.1 q.2 u) := by
    have hDs : Measurable (fun p : (Ω_D × ℝ) × ℝ ↦ D (Real.toNNReal p.1.2) p.1.1) :=
      hD_meas.comp ((measurable_real_toNNReal.comp (measurable_snd.comp measurable_fst)).prodMk
        (measurable_fst.comp measurable_fst))
    have hDu : Measurable (fun p : (Ω_D × ℝ) × ℝ ↦ D (Real.toNNReal p.2) p.1.1) :=
      hD_meas.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk
        (measurable_fst.comp measurable_fst))
    exact ((hDs.mul hDu).mul (by fun_prop)).mul (by fun_prop)
  have hK_bound : ∀ ω_D, ∀ s ∈ Set.Ioc (0 : ℝ) (t : ℝ), ∀ u ∈ Set.Ioc (0 : ℝ) (t : ℝ),
      ‖K ω_D s u‖ ≤
        (max M 0 ^ 2 * ((t : ℝ) - s) ^ (2 * H - 1)) * ((t : ℝ) - u) ^ (2 * H - 1) := by
    intro ω_D s hs u hu
    have hms : Real.toNNReal s ∈ Set.Ioc 0 t :=
      ⟨by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s hs.1.le]; exact hs.1,
       by rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1.le]; exact hs.2⟩
    have hmu : Real.toNNReal u ∈ Set.Ioc 0 t :=
      ⟨by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal u hu.1.le]; exact hu.1,
       by rw [← NNReal.coe_le_coe, Real.coe_toNNReal u hu.1.le]; exact hu.2⟩
    have hnn_s : 0 ≤ ((t : ℝ) - s) ^ (2 * H - 1) := Real.rpow_nonneg (sub_nonneg.mpr hs.2) _
    have hnn_u : 0 ≤ ((t : ℝ) - u) ^ (2 * H - 1) := Real.rpow_nonneg (sub_nonneg.mpr hu.2) _
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (hD_nonneg _ _) (hD_nonneg _ _)) hnn_s) hnn_u)]
    have hD_prod : D (Real.toNNReal s) ω_D * D (Real.toNNReal u) ω_D ≤ max M 0 ^ 2 := by
      rw [sq]
      exact mul_le_mul ((hD_bdd _ hms ω_D).trans (le_max_left M 0))
        ((hD_bdd _ hmu ω_D).trans (le_max_left M 0)) (hD_nonneg _ _) (le_max_right M 0)
    calc
      D (Real.toNNReal s) ω_D * D (Real.toNNReal u) ω_D *
          ((t : ℝ) - s) ^ (2 * H - 1) * ((t : ℝ) - u) ^ (2 * H - 1)
          ≤ max M 0 ^ 2 * ((t : ℝ) - s) ^ (2 * H - 1) * ((t : ℝ) - u) ^ (2 * H - 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD_prod hnn_s) hnn_u
      _ = (max M 0 ^ 2 * ((t : ℝ) - s) ^ (2 * H - 1)) * ((t : ℝ) - u) ^ (2 * H - 1) := by ring
  let μ_I : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))
  have houter_meas :
      Measurable (Function.uncurry fun ω_D s ↦ ∫ u in (0 : ℝ)..(t : ℝ), K ω_D s u) := by
    have h_eq : (Function.uncurry fun ω_D s ↦ ∫ u in (0 : ℝ)..(t : ℝ), K ω_D s u) =
        fun q : Ω_D × ℝ ↦ ∫ u, K q.1 q.2 u ∂μ_I := by
      ext q
      exact intervalIntegral.integral_of_le (NNReal.coe_nonneg t)
    rw [h_eq]
    exact (hK_meas.stronglyMeasurable.integral_prod_right.measurable)
  let I_rpow : ℝ := ∫ u in (0 : ℝ)..(t : ℝ), ((t : ℝ) - u) ^ (2 * H - 1)
  have houter_swap := integral_integral_Ioc_rpow_swap (P_D := P_D) hH t
    (G := fun ω_D s ↦ ∫ u in (0 : ℝ)..(t : ℝ), K ω_D s u) houter_meas
    (C := max M 0 ^ 2 * I_rpow)
    (fun ω_D s hs ↦ by
      rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
      calc
        ‖∫ u in Set.Ioc (0 : ℝ) (t : ℝ), K ω_D s u‖
            ≤ ∫ u in Set.Ioc (0 : ℝ) (t : ℝ), ‖K ω_D s u‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ u in Set.Ioc (0 : ℝ) (t : ℝ),
              (max M 0 ^ 2 * ((t : ℝ) - s) ^ (2 * H - 1)) * ((t : ℝ) - u) ^ (2 * H - 1) := by
            refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc (hK_bound ω_D s hs)
            · have hmeas_u : Measurable (fun u ↦ K ω_D s u) :=
                hK_meas.comp ((measurable_const.prodMk measurable_const).prodMk measurable_id)
              exact ((integrableOn_rpow_sub_left (α := 2 * H) (by linarith)
                (NNReal.coe_nonneg t)).const_mul
                (max M 0 ^ 2 * ((t : ℝ) - s) ^ (2 * H - 1))).mono'
                hmeas_u.norm.aestronglyMeasurable
                (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
                    rw [norm_norm]
                    exact hK_bound ω_D s hs u hu)
            · exact (integrableOn_rpow_sub_left (α := 2 * H) (by linarith)
                (NNReal.coe_nonneg t)).const_mul _
        _ = (max M 0 ^ 2 * I_rpow) * ((t : ℝ) - s) ^ (2 * H - 1) := by
            rw [← intervalIntegral.integral_of_le (NNReal.coe_nonneg t),
              intervalIntegral.integral_const_mul]
            dsimp only [I_rpow]
            ring)
  rw [houter_swap, intervalIntegral.integral_of_le (NNReal.coe_nonneg t),
    intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have hinner_meas : Measurable (Function.uncurry fun ω_D u ↦ K ω_D s u) :=
    hK_meas.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hinner_swap := integral_integral_Ioc_rpow_swap (P_D := P_D) hH t
    (G := fun ω_D u ↦ K ω_D s u) hinner_meas
    (C := max M 0 ^ 2 * ((t : ℝ) - s) ^ (2 * H - 1))
    (fun ω_D u hu ↦ hK_bound ω_D s hs u hu)
  rw [hinner_swap]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  dsimp only [K]
  rw [integral_mul_const, integral_mul_const]

/-- Unconditional mean-squared displacement `𝔼[X(t)^2] = 4 H ∫_0^t 𝔼[D(s)] (t - s)^{2H - 1} ds`
of heterogeneous FBM (Eq. 5). -/
theorem integral_sq_heterogeneousFBM {Ω_D Ω_W : Type*} [MeasurableSpace Ω_D]
    [MeasurableSpace Ω_W] {P_D : Measure Ω_D} [IsProbabilityMeasure P_D] {P_W : Measure Ω_W}
    {W : ℝ≥0 → Ω_W → ℝ} (hW : IsPreBrownianReal W P_W) {H : ℝ} (hH : 0 < H)
    {D : ℝ≥0 → Ω_D → ℝ} (hD_meas : Measurable (Function.uncurry D))
    (hD_nonneg : ∀ s ω_D, 0 ≤ D s ω_D) {M : ℝ} (t : ℝ≥0)
    (hD_bdd : ∀ s ∈ Set.Ioc 0 t, ∀ ω_D, D s ω_D ≤ M) :
    ∫ ω_D, (∫ ω_W,
      heterogeneousFBMPath hW hH
        (hD_meas.comp (measurable_id.prodMk measurable_const))
        (fun s ↦ hD_nonneg s ω_D) t (fun s hs ↦ hD_bdd s hs ω_D) ω_W ^ 2 ∂P_W) ∂P_D =
      4 * H * ∫ s in (0 : ℝ)..(t : ℝ),
        (∫ ω_D, D (Real.toNNReal s) ω_D ∂P_D) * ((t : ℝ) - s) ^ (2 * H - 1) := by
  have hinner : ∀ ω_D : Ω_D,
      (∫ ω_W,
        heterogeneousFBMPath hW hH
          (hD_meas.comp (measurable_id.prodMk measurable_const))
          (fun s ↦ hD_nonneg s ω_D) t (fun s hs ↦ hD_bdd s hs ω_D) ω_W ^ 2 ∂P_W) =
      4 * H * ∫ s in (0 : ℝ)..(t : ℝ),
        D (Real.toNNReal s) ω_D * ((t : ℝ) - s) ^ (2 * H - 1) :=
    fun ω_D ↦ integral_sq_heterogeneousFBMPath hW hH _ _ t _
  simp_rw [hinner]
  exact integral_diffusivity_mean_rpow hH hD_meas hD_nonneg t hD_bdd

/-- Unconditional fourth moment `𝔼[X(t)^4]` of heterogeneous FBM (Eq. 12). -/
theorem integral_pow_four_heterogeneousFBM {Ω_D Ω_W : Type*} [MeasurableSpace Ω_D]
    [MeasurableSpace Ω_W] {P_D : Measure Ω_D} [IsProbabilityMeasure P_D] {P_W : Measure Ω_W}
    {W : ℝ≥0 → Ω_W → ℝ} (hW : IsPreBrownianReal W P_W) {H : ℝ} (hH : 0 < H)
    {D : ℝ≥0 → Ω_D → ℝ} (hD_meas : Measurable (Function.uncurry D))
    (hD_nonneg : ∀ s ω_D, 0 ≤ D s ω_D) {M : ℝ} (t : ℝ≥0)
    (hD_bdd : ∀ s ∈ Set.Ioc 0 t, ∀ ω_D, D s ω_D ≤ M) :
    ∫ ω_D, (∫ ω_W,
      heterogeneousFBMPath hW hH
        (hD_meas.comp (measurable_id.prodMk measurable_const))
        (fun s ↦ hD_nonneg s ω_D) t (fun s hs ↦ hD_bdd s hs ω_D) ω_W ^ 4 ∂P_W) ∂P_D =
      3 * (4 * H) ^ 2 *
        ∫ s in (0 : ℝ)..(t : ℝ), ∫ u in (0 : ℝ)..(t : ℝ),
          (∫ ω_D, D (Real.toNNReal s) ω_D * D (Real.toNNReal u) ω_D ∂P_D) *
            ((t : ℝ) - s) ^ (2 * H - 1) * ((t : ℝ) - u) ^ (2 * H - 1) := by
  have hinner : ∀ ω_D : Ω_D,
      (∫ ω_W,
        heterogeneousFBMPath hW hH
          (hD_meas.comp (measurable_id.prodMk measurable_const))
          (fun s ↦ hD_nonneg s ω_D) t (fun s hs ↦ hD_bdd s hs ω_D) ω_W ^ 4 ∂P_W) =
      3 * (4 * H) ^ 2 *
        ∫ s in (0 : ℝ)..(t : ℝ), ∫ u in (0 : ℝ)..(t : ℝ),
          D (Real.toNNReal s) ω_D * D (Real.toNNReal u) ω_D *
            ((t : ℝ) - s) ^ (2 * H - 1) * ((t : ℝ) - u) ^ (2 * H - 1) :=
    fun ω_D ↦ integral_pow_four_heterogeneousFBMPath hW hH _ _ t _
  simp_rw [hinner]
  exact integral_diffusivity_corr_rpow hH hD_meas hD_nonneg t hD_bdd

/-- Any jointly measurable modification of `heterogeneousFBMPath` has the conditional Gaussian
law `N(0, 4 H ∫_0^t D(s, ω_D) (t - s)^{2H - 1} ds)` for every `ω_D`. -/
theorem hasLaw_of_ae_eq_heterogeneousFBMPath {Ω_D Ω_W : Type*} [MeasurableSpace Ω_D]
    [MeasurableSpace Ω_W] {P_W : Measure Ω_W} {W : ℝ≥0 → Ω_W → ℝ}
    (hW : IsPreBrownianReal W P_W) {H : ℝ} (hH : 0 < H)
    {D : ℝ≥0 → Ω_D → ℝ} (hD_meas : Measurable (Function.uncurry D))
    (hD_nonneg : ∀ s ω_D, 0 ≤ D s ω_D) {M : ℝ} (t : ℝ≥0)
    (hD_bdd : ∀ s ∈ Set.Ioc 0 t, ∀ ω_D, D s ω_D ≤ M)
    {X : Ω_D × Ω_W → ℝ}
    (hX_ae : ∀ ω_D, (fun ω_W ↦ X (ω_D, ω_W)) =ᵐ[P_W]
      heterogeneousFBMPath hW hH
        (hD_meas.comp (measurable_id.prodMk measurable_const))
        (fun s ↦ hD_nonneg s ω_D) t (fun s hs ↦ hD_bdd s hs ω_D)) (ω_D : Ω_D) :
    HasLaw (fun ω_W ↦ X (ω_D, ω_W))
      (gaussianReal 0
        ((4 * H * ∫ s in (0 : ℝ)..(t : ℝ),
          D (Real.toNNReal s) ω_D * ((t : ℝ) - s) ^ (2 * H - 1)).toNNReal)) P_W :=
  (hasLaw_heterogeneousFBMPath hW hH _ _ t _).congr (hX_ae ω_D)

/-- General kurtosis formula for heterogeneous fractional Brownian motion
(`\label{eq:kurtosis_process}`, Eq. 13):
`K(t) = 3 (∫_0^t ∫_0^t 𝔼[D(s) D(u)] (t - s)^{2H - 1} (t - u)^{2H - 1} du ds) /`
`(∫_0^t 𝔼[D(s)] (t - s)^{2H - 1} ds)^2`. -/
theorem kurtosis_heterogeneousFBM {Ω_D Ω_W : Type*} [MeasurableSpace Ω_D]
    [MeasurableSpace Ω_W] {P_D : Measure Ω_D} [IsProbabilityMeasure P_D]
    {P_W : Measure Ω_W} [IsProbabilityMeasure P_W] {H : ℝ} (hH : 0 < H)
    {D : ℝ≥0 → Ω_D → ℝ} (hD_meas : Measurable (Function.uncurry D))
    (hD_nonneg : ∀ s ω_D, 0 ≤ D s ω_D) {M : ℝ} (t : ℝ≥0)
    (hD_bdd : ∀ s ∈ Set.Ioc 0 t, ∀ ω_D, D s ω_D ≤ M)
    {X : Ω_D × Ω_W → ℝ} (hX_meas : Measurable X)
    (hX_law : ∀ ω_D, HasLaw (fun ω_W ↦ X (ω_D, ω_W))
      (gaussianReal 0
        ((4 * H * ∫ s in (0 : ℝ)..(t : ℝ),
          D (Real.toNNReal s) ω_D * ((t : ℝ) - s) ^ (2 * H - 1)).toNNReal)) P_W)
    (hpos : 0 < ∫ s in (0 : ℝ)..(t : ℝ),
      (∫ ω_D, D (Real.toNNReal s) ω_D ∂P_D) * ((t : ℝ) - s) ^ (2 * H - 1)) :
    kurtosis X (P_D.prod P_W) =
      3 * (∫ s in (0 : ℝ)..(t : ℝ), ∫ u in (0 : ℝ)..(t : ℝ),
        (∫ ω_D, D (Real.toNNReal s) ω_D * D (Real.toNNReal u) ω_D ∂P_D) *
          ((t : ℝ) - s) ^ (2 * H - 1) * ((t : ℝ) - u) ^ (2 * H - 1)) /
        (∫ s in (0 : ℝ)..(t : ℝ),
          (∫ ω_D, D (Real.toNNReal s) ω_D ∂P_D) * ((t : ℝ) - s) ^ (2 * H - 1)) ^ 2 := by
  let v : Ω_D → ℝ≥0 := fun ω_D ↦
    (4 * H * ∫ s in (0 : ℝ)..(t : ℝ),
      D (Real.toNNReal s) ω_D * ((t : ℝ) - s) ^ (2 * H - 1)).toNNReal
  have hv_coe : ∀ ω_D, (v ω_D : ℝ) =
      4 * H * ∫ s in (0 : ℝ)..(t : ℝ),
        D (Real.toNNReal s) ω_D * ((t : ℝ) - s) ^ (2 * H - 1) := by
    intro ω_D
    exact Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (by norm_num) hH.le)
      (integral_diffusivity_rpow_nonneg (fun s ↦ hD_nonneg s ω_D) t))
  have hv_meas : Measurable (fun ω_D ↦ (v ω_D : ℝ)) := by
    have heq : (fun ω_D ↦ (v ω_D : ℝ)) = fun ω_D ↦ 4 * H *
        ∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
          D (Real.toNNReal s) ω_D * ((t : ℝ) - s) ^ (2 * H - 1) := by
      ext ω_D
      rw [hv_coe, intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
    rw [heq]
    have hK_meas : Measurable (Function.uncurry fun ω_D s ↦
        D (Real.toNNReal s) ω_D * ((t : ℝ) - s) ^ (2 * H - 1)) :=
      (hD_meas.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk
        measurable_fst)).mul (by fun_prop)
    exact measurable_const.mul hK_meas.stronglyMeasurable.integral_prod_right.measurable
  let B : ℝ := 4 * H * max M 0 * ∫ s in (0 : ℝ)..(t : ℝ), ((t : ℝ) - s) ^ (2 * H - 1)
  have hB_nonneg : 0 ≤ B := by
    refine mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hH.le) (le_max_right M 0)) ?_
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
    exact setIntegral_nonneg measurableSet_Ioc fun s hs ↦
      Real.rpow_nonneg (sub_nonneg.mpr hs.2) _
  have hv_bdd : ∀ ω_D, (v ω_D : ℝ) ≤ B := by
    intro ω_D
    rw [hv_coe]
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
    calc
      4 * H * ∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
          D (Real.toNNReal s) ω_D * ((t : ℝ) - s) ^ (2 * H - 1)
          ≤ 4 * H * ∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
              max M 0 * ((t : ℝ) - s) ^ (2 * H - 1) := by
            refine mul_le_mul_of_nonneg_left (setIntegral_mono_on ?_ ?_ measurableSet_Ioc
              fun s hs ↦ ?_) (mul_nonneg (by norm_num) hH.le)
            · exact integrableOn_diffusivity_rpow hH
                (hD_meas.comp (measurable_id.prodMk measurable_const))
                (fun s ↦ hD_nonneg s ω_D) (fun s hs ↦ hD_bdd s hs ω_D)
            · exact (integrableOn_rpow_sub_left (by linarith) (NNReal.coe_nonneg t)).const_mul _
            · have hmem : Real.toNNReal s ∈ Set.Ioc 0 t :=
                ⟨by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s hs.1.le]; exact hs.1,
                 by rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1.le]; exact hs.2⟩
              exact mul_le_mul_of_nonneg_right ((hD_bdd _ hmem ω_D).trans (le_max_left M 0))
                (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
      _ = B := by
            dsimp only [B]
            rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t), integral_const_mul]
            ring
  have hm2_prod : ∫ p, X p ^ 2 ∂(P_D.prod P_W) = ∫ ω_D, (v ω_D : ℝ) ∂P_D := by
    rw [integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun p ↦ sq_nonneg _)
        (hX_meas.pow_const 2).aestronglyMeasurable,
      MeasureTheory.lintegral_prod (fun p ↦ ENNReal.ofReal (X p ^ 2))
        ((ENNReal.measurable_ofReal.comp (hX_meas.pow_const 2)).aemeasurable)]
    have h_eq : (fun ω_D ↦ ∫⁻ ω_W, ENNReal.ofReal (X (ω_D, ω_W) ^ 2) ∂P_W) =
        fun ω_D ↦ ENNReal.ofReal (v ω_D : ℝ) := by
      ext ω_D
      have hint : Integrable (fun ω_W ↦ X (ω_D, ω_W) ^ 2) P_W := by
        rw [← Function.comp_def (fun x : ℝ ↦ x ^ 2)]
        exact (hX_law ω_D).integrable_comp (integrable_sq_gaussianReal_zero (v ω_D))
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
        ← Function.comp_def (fun x : ℝ ↦ x ^ 2),
        (hX_law ω_D).integral_comp (by fun_prop), integral_sq_gaussianReal_zero]
    simp_rw [h_eq]
    have hv_int : Integrable (fun ω_D ↦ (v ω_D : ℝ)) P_D :=
      Integrable.of_bound hv_meas.aestronglyMeasurable B (Filter.Eventually.of_forall fun ω_D ↦ by
        rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
        exact hv_bdd ω_D)
    rw [← ofReal_integral_eq_lintegral_ofReal hv_int
        (Filter.Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ NNReal.coe_nonneg _)]
  have hm4_prod : ∫ p, X p ^ 4 ∂(P_D.prod P_W) = ∫ ω_D, 3 * (v ω_D : ℝ) ^ 2 ∂P_D := by
    rw [integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun p ↦ by
          have : 0 ≤ (X p ^ 2) ^ 2 := sq_nonneg _
          simpa [← pow_mul] using this)
        (hX_meas.pow_const 4).aestronglyMeasurable,
      MeasureTheory.lintegral_prod (fun p ↦ ENNReal.ofReal (X p ^ 4))
        ((ENNReal.measurable_ofReal.comp (hX_meas.pow_const 4)).aemeasurable)]
    have h_eq : (fun ω_D ↦ ∫⁻ ω_W, ENNReal.ofReal (X (ω_D, ω_W) ^ 4) ∂P_W) =
        fun ω_D ↦ ENNReal.ofReal (3 * (v ω_D : ℝ) ^ 2) := by
      ext ω_D
      have hint : Integrable (fun ω_W ↦ X (ω_D, ω_W) ^ 4) P_W := by
        rw [← Function.comp_def (fun x : ℝ ↦ x ^ 4)]
        exact (hX_law ω_D).integrable_comp (integrable_pow_four_gaussianReal_zero (v ω_D))
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun x ↦ by
          have : 0 ≤ (X (ω_D, x) ^ 2) ^ 2 := sq_nonneg _
          simpa [← pow_mul] using this),
        ← Function.comp_def (fun x : ℝ ↦ x ^ 4),
        (hX_law ω_D).integral_comp (by fun_prop), integral_pow_four_gaussianReal_zero]
    simp_rw [h_eq]
    have hv4_int : Integrable (fun ω_D ↦ 3 * (v ω_D : ℝ) ^ 2) P_D := by
      refine Integrable.of_bound (measurable_const.mul (hv_meas.pow_const 2)).aestronglyMeasurable
        (3 * B ^ 2) (Filter.Eventually.of_forall fun ω_D ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left
        (sq_le_sq.mpr (by rw [abs_of_nonneg (NNReal.coe_nonneg _), abs_of_nonneg hB_nonneg]
                          exact hv_bdd ω_D)) (by norm_num)
    rw [← ofReal_integral_eq_lintegral_ofReal hv4_int
        (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ mul_nonneg (by norm_num) (sq_nonneg _))]
  have hm2_eq : ∫ ω_D, (v ω_D : ℝ) ∂P_D =
      4 * H * ∫ s in (0 : ℝ)..(t : ℝ),
        (∫ ω_D, D (Real.toNNReal s) ω_D ∂P_D) * ((t : ℝ) - s) ^ (2 * H - 1) := by
    simp_rw [hv_coe]
    exact integral_diffusivity_mean_rpow hH hD_meas hD_nonneg t hD_bdd
  have hm4_eq : ∫ ω_D, 3 * (v ω_D : ℝ) ^ 2 ∂P_D =
      3 * (4 * H) ^ 2 *
        ∫ s in (0 : ℝ)..(t : ℝ), ∫ u in (0 : ℝ)..(t : ℝ),
          (∫ ω_D, D (Real.toNNReal s) ω_D * D (Real.toNNReal u) ω_D ∂P_D) *
            ((t : ℝ) - s) ^ (2 * H - 1) * ((t : ℝ) - u) ^ (2 * H - 1) := by
    have h_rewr : (fun ω_D ↦ 3 * (v ω_D : ℝ) ^ 2) = fun ω_D ↦
        3 * (4 * H) ^ 2 *
          ∫ s in (0 : ℝ)..(t : ℝ), ∫ u in (0 : ℝ)..(t : ℝ),
            D (Real.toNNReal s) ω_D * D (Real.toNNReal u) ω_D *
              ((t : ℝ) - s) ^ (2 * H - 1) * ((t : ℝ) - u) ^ (2 * H - 1) := by
      ext ω_D
      rw [hv_coe]
      set I : ℝ := ∫ s in (0 : ℝ)..(t : ℝ), D (Real.toNNReal s) ω_D * ((t : ℝ) - s) ^ (2 * H - 1)
      have hsq : I ^ 2 = ∫ s in (0 : ℝ)..(t : ℝ), ∫ u in (0 : ℝ)..(t : ℝ),
          D (Real.toNNReal s) ω_D * D (Real.toNNReal u) ω_D *
            ((t : ℝ) - s) ^ (2 * H - 1) * ((t : ℝ) - u) ^ (2 * H - 1) := by
        have hinner : ∀ s : ℝ,
            (∫ u in (0 : ℝ)..(t : ℝ),
              D (Real.toNNReal s) ω_D * D (Real.toNNReal u) ω_D *
                ((t : ℝ) - s) ^ (2 * H - 1) * ((t : ℝ) - u) ^ (2 * H - 1)) =
            (D (Real.toNNReal s) ω_D * ((t : ℝ) - s) ^ (2 * H - 1)) * I := by
          intro s
          have hrearr :
              (fun u : ℝ ↦ D (Real.toNNReal s) ω_D * D (Real.toNNReal u) ω_D *
                ((t : ℝ) - s) ^ (2 * H - 1) * ((t : ℝ) - u) ^ (2 * H - 1)) =
              fun u : ℝ ↦ (D (Real.toNNReal s) ω_D * ((t : ℝ) - s) ^ (2 * H - 1)) *
                (D (Real.toNNReal u) ω_D * ((t : ℝ) - u) ^ (2 * H - 1)) := by
            ext u
            ring
          rw [hrearr, intervalIntegral.integral_const_mul]
        simp_rw [hinner]
        rw [intervalIntegral.integral_mul_const, sq]
      calc
        3 * (4 * H * I) ^ 2 = 3 * (4 * H) ^ 2 * I ^ 2 := by ring
        _ = 3 * (4 * H) ^ 2 *
            ∫ s in (0 : ℝ)..(t : ℝ), ∫ u in (0 : ℝ)..(t : ℝ),
              D (Real.toNNReal s) ω_D * D (Real.toNNReal u) ω_D *
                ((t : ℝ) - s) ^ (2 * H - 1) * ((t : ℝ) - u) ^ (2 * H - 1) := by rw [hsq]
    rw [h_rewr]
    exact integral_diffusivity_corr_rpow hH hD_meas hD_nonneg t hD_bdd
  rw [kurtosis_def, hm4_prod, hm2_prod, hm4_eq, hm2_eq]
  have hH0 : H ≠ 0 := hH.ne'
  have hpos0 : (∫ s in (0 : ℝ)..(t : ℝ),
      (∫ ω_D, D (Real.toNNReal s) ω_D ∂P_D) * ((t : ℝ) - s) ^ (2 * H - 1)) ≠ 0 := hpos.ne'
  field_simp [hH0, hpos0]

end Papers.arxiv_2501_10472

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Huang, Christian Rohde, "Numerical
   approximations to statistical conservation laws for scalar hyperbolic equations",
   arXiv:2509.05039, https://arxiv.org/abs/2509.05039. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.Probability.Cdf.Density
public import TauCeti.Probability.Density

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Statistical Conservation Laws: Formal Derivation

Formalization of Section 2 (, , lines 89–91 and
117–261) of Qian Huang and Christian Rohde, *Numerical approximations to statistical conservation
laws for scalar hyperbolic equations* (`arXiv:2509.05039`,
`SPP_scalar.tex`). For the intuitive implicit-function derivation, see `IntuitiveDerivation`.

## Main declarations

* **Joint CDF/PDF (`eq:def_fK`, `eq:f_def`)**: `jointCDF`, `singleCDF`,
  `singleCDF_eq_cdf_map`, `isCdf_singleCDF`, `integrable_of_hasLaw_withDensity_pi`,
  `integral_eq_one_of_hasLaw_withDensity_pi`, `prob_pi_eq_setIntegral_of_hasLaw`,
  `jointCDF_eq_setIntegral_of_hasLaw`, `hasLaw_marginal_of_hasLaw`, `marginal_density_ae_eq`,
  `hasDerivAt_singleCDF_of_hasLaw`, `tendsto_integral_coincidence`.
* **Chain rule & replacement (`eq:chain`, `eq:replace`)**: `chain_test_fun_one`,
  `chain_density_weak_one`, `chain_density_pointwise_one`, `chain_test_fun_multi`,
  `chain_density_weak_multi`, `chain_density_pointwise_multi`, `replace_test_fun_one`,
  `replace_test_fun_multi`.
* **Drift & conservation laws**: `condLapDrift`, `condLapDriftMulti`,
  `condLapDrift_mul_density`, `condLapDriftMulti_mul_density`,
  `close_trans_eq_neg_integral_Iic` (`eq:close_trans`), `feq_mid_weak` (`eq:feq_mid`),
  `pdfConservationOp` (`eq:f_eq`), `cdfConservationOp` (`eq:F_eq`),
  `deriv_cdfConservationOp_eq_pdfConservationOp`, `multiConvFlux`,
  `multiPdfConservationOp` (`eq:fN`), `multiCdfConservationOp` (`eq:FN_eq`),
  `integral_multiPdfConservationOp_eq_multiCdfConservationOp`.

## Source correspondence

* `SPP_scalar.tex`, lines 89–91 and Section 2.1
  (, , lines 117–261); no source discrepancies in
  Section 2 scalar equations.
-/

public section
noncomputable section
namespace Papers.arxiv_2509_05039

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology ENNReal InnerProductSpace RealInnerProductSpace

/-! ### 1. Joint $K$-point CDF, PDF, marginalization, and coincidence (`eq:def_fK`, `eq:f_def`) -/

section JointDistribution

/-- The $K$-point joint CDF $F^{(K)}(v) = P(\{u_i \le v_i \text{ for all } i\})$. -/
@[expose] def jointCDF {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (P : Measure Ω)
    (U : Ω → Fin K → ℝ) (v : Fin K → ℝ) : ℝ := P.real {ω | ∀ i : Fin K, U ω i ≤ v i}
lemma jointCDF_def {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (P : Measure Ω) (U : Ω → Fin K → ℝ) :
    jointCDF P U = fun v ↦ P.real {ω | ∀ i : Fin K, U ω i ≤ v i} := rfl
@[simp, grind =] lemma jointCDF_apply {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (P : Measure Ω)
    (U : Ω → Fin K → ℝ) (v : Fin K → ℝ) :
    jointCDF P U v = P.real {ω | ∀ i : Fin K, U ω i ≤ v i} := rfl
lemma jointCDF_nonneg {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (P : Measure Ω)
    (U : Ω → Fin K → ℝ) (v : Fin K → ℝ) : 0 ≤ jointCDF P U v := measureReal_nonneg
lemma jointCDF_le_one {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (U : Ω → Fin K → ℝ) (v : Fin K → ℝ) :
    jointCDF P U v ≤ 1 := measureReal_le_one
lemma jointCDF_mono {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (P : Measure Ω)
    [IsFiniteMeasure P] (U : Ω → Fin K → ℝ) : Monotone (jointCDF P U) :=
  fun _ _ hvw ↦ measureReal_mono (fun _ hω i ↦ (hω i).trans (hvw i))
/-- The single-point CDF $F(v) = P(\{u \le v\})$ (`line 155`). -/
@[expose] def singleCDF {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u : Ω → ℝ)
    (v : ℝ) : ℝ := P.real {ω | u ω ≤ v}
lemma singleCDF_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u : Ω → ℝ) :
    singleCDF P u = fun v ↦ P.real {ω | u ω ≤ v} := rfl
@[simp, grind =] lemma singleCDF_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (u : Ω → ℝ) (v : ℝ) : singleCDF P u v = P.real {ω | u ω ≤ v} := rfl
lemma jointCDF_fin_one_eq_singleCDF {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Ω → Fin 1 → ℝ) (v : ℝ) :
    jointCDF P U (fun _ ↦ v) = singleCDF P (fun ω ↦ U ω 0) v := by
  simp only [jointCDF_apply, singleCDF_apply, Fin.forall_fin_one]
theorem singleCDF_eq_cdf_map {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {u : Ω → ℝ} (hu : AEMeasurable u P) :
    singleCDF P u = cdf (P.map u) := by
  ext v; rw [singleCDF_apply, Measure.cdf_map P u hu]; rfl
theorem isCdf_singleCDF {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {u : Ω → ℝ} (hu : AEMeasurable u P) : IsCdf (singleCDF P u) := by
  rw [singleCDF_eq_cdf_map P hu]; exact instIsCdfCdf (P.map u)

theorem integrable_of_hasLaw_withDensity_pi {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → Fin K → ℝ} {fK : (Fin K → ℝ) → ℝ}
    (hfK_meas : AEMeasurable fK volume) (hfK_nn : 0 ≤ᵐ[volume] fK)
    (hU : HasLaw U (volume.withDensity fun v ↦ ENNReal.ofReal (fK v)) P) :
    Integrable fK volume :=
  have _ : IsFiniteMeasure (volume.withDensity fun v ↦ ENNReal.ofReal (fK v)) :=
    hU.map_eq ▸ Measure.isFiniteMeasure_map P U
  TauCeti.Probability.integrable_of_eq_withDensity rfl hfK_meas hfK_nn

/-- Probability on Borel product boxes (`eq:def_fK`, lines 89–91). -/
theorem prob_pi_eq_setIntegral_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    {P : Measure Ω} {U : Ω → Fin K → ℝ} {fK : (Fin K → ℝ) → ℝ}
    (hfK_meas : AEMeasurable fK volume) (hfK_nn : 0 ≤ᵐ[volume] fK)
    (hU : HasLaw U (volume.withDensity fun v ↦ ENNReal.ofReal (fK v)) P)
    (Q : Fin K → Set ℝ) (hQ : ∀ i : Fin K, MeasurableSet (Q i)) :
    P.real {ω | ∀ i : Fin K, U ω i ∈ Q i} = ∫ v in Set.univ.pi Q, fK v := by
  have hpi := MeasurableSet.univ_pi hQ
  rw [show {ω | ∀ i : Fin K, U ω i ∈ Q i} = U ⁻¹' Set.univ.pi Q from by ext; simp [Set.mem_pi],
    measureReal_def, ← Measure.map_apply_of_aemeasurable hU.aemeasurable hpi, hU.map_eq,
    ← measureReal_def]
  exact TauCeti.Probability.measureReal_withDensity_ofReal (ae_restrict_of_ae hfK_nn) hpi
    hfK_meas.restrict

/-- Normalization of a joint probability density `fK` (`line 125`). -/
theorem integral_eq_one_of_hasLaw_withDensity_pi {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → Fin K → ℝ} {fK : (Fin K → ℝ) → ℝ}
    (hfK_meas : AEMeasurable fK volume) (hfK_nn : 0 ≤ᵐ[volume] fK)
    (hU : HasLaw U (volume.withDensity fun v ↦ ENNReal.ofReal (fK v)) P) :
    ∫ v : Fin K → ℝ, fK v = 1 := by
  have h := prob_pi_eq_setIntegral_of_hasLaw hfK_meas hfK_nn hU (fun _ ↦ Set.univ)
    fun _ ↦ MeasurableSet.univ
  have hu : (Set.univ.pi fun _ : Fin K ↦ (Set.univ : Set ℝ)) = Set.univ := by ext; simp
  simpa [hu] using h.symm

/-- Integral representation of `jointCDF` (`lines 142–143`). -/
theorem jointCDF_eq_setIntegral_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    {P : Measure Ω} {U : Ω → Fin K → ℝ} {fK : (Fin K → ℝ) → ℝ}
    (hfK_meas : AEMeasurable fK volume) (hfK_nn : 0 ≤ᵐ[volume] fK)
    (hU : HasLaw U (volume.withDensity fun v ↦ ENNReal.ofReal (fK v)) P) (v : Fin K → ℝ) :
    jointCDF P U v = ∫ w in {w : Fin K → ℝ | ∀ i : Fin K, w i ≤ v i}, fK w := by
  rw [jointCDF_apply, show {w : Fin K → ℝ | ∀ i : Fin K, w i ≤ v i} = Set.univ.pi
    (fun i : Fin K ↦ Set.Iic (v i)) from by ext; simp [Pi.le_def]]
  exact prob_pi_eq_setIntegral_of_hasLaw hfK_meas hfK_nn hU _ fun _ ↦ measurableSet_Iic

/-- Marginalization of a joint density along coordinate `i` (`line 125`). -/
theorem hasLaw_marginal_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → Fin (n + 1) → ℝ}
    {fK : (Fin (n + 1) → ℝ) → ℝ} (hfK_meas : AEMeasurable fK volume) (hfK_nn : 0 ≤ᵐ[volume] fK)
    (hU : HasLaw U (volume.withDensity fun v ↦ ENNReal.ofReal (fK v)) P) (i : Fin (n + 1)) :
    HasLaw (fun ω (j : Fin n) ↦ U ω (i.succAbove j))
      (volume.withDensity fun w ↦ ENNReal.ofReal (∫ t : ℝ, fK (i.insertNth t w))) P where
  aemeasurable := (measurable_pi_iff.mpr fun j ↦
    measurable_pi_apply (i.succAbove j)).comp_aemeasurable hU.aemeasurable
  map_eq := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
    have hint_e : Integrable (fun q : ℝ × (Fin n → ℝ) ↦ fK (e.symm q)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
        (integrable_of_hasLaw_withDensity_pi hfK_meas hfK_nn hU)
    rw [show (fun ω (j : Fin n) ↦ U ω (i.succAbove j)) = (Prod.snd ∘ e) ∘ U from rfl,
      ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hU.aemeasurable, hU.map_eq]
    ext S hS
    have hpre : (Prod.snd ∘ e) ⁻¹' S = e ⁻¹' (Set.univ ×ˢ S) := by ext v; simp [Set.mem_prod]
    let g : ℝ × (Fin n → ℝ) → ℝ≥0∞ :=
      (Set.univ ×ˢ S).indicator fun q ↦ ENNReal.ofReal (fK (e.symm q))
    have hmeas_g : AEMeasurable g volume :=
      ((hfK_meas.comp_quasiMeasurePreserving hmp.symm.quasiMeasurePreserving).ennreal_ofReal
        |>.indicator (MeasurableSet.univ.prod hS))
    have hind : (e ⁻¹' (Set.univ ×ˢ S)).indicator (fun v ↦ ENNReal.ofReal (fK v)) =
        fun v ↦ g (e v) := by
      ext v; by_cases hv : e v ∈ Set.univ ×ˢ S <;> simp [g, hv]
    have hmeas_gp : AEMeasurable g (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]; exact hmeas_g
    have hnn_p : 0 ≤ᵐ[volume.prod volume] fun q : ℝ × (Fin n → ℝ) ↦ fK (e.symm q) := by
      rw [← Measure.volume_eq_prod]; exact hmp.symm.quasiMeasurePreserving.ae hfK_nn
    rw [Measure.map_apply (by fun_prop) hS, withDensity_apply _ hS, hpre,
      withDensity_apply _ (e.measurable (MeasurableSet.univ.prod hS)),
      ← lintegral_indicator (e.measurable (MeasurableSet.univ.prod hS)), hind,
      hmp.lintegral_comp' hmeas_g, Measure.volume_eq_prod, lintegral_prod_symm _ hmeas_gp]
    have hcongr : (fun w ↦ ∫⁻ t : ℝ, g (t, w)) =ᵐ[volume]
        S.indicator (fun w ↦ ENNReal.ofReal (∫ t : ℝ, fK (i.insertNth t w))) := by
      filter_upwards [Measure.ae_ae_of_ae_prod
        (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hnn_p),
        hint_e.prod_left_ae] with w hw_nn hw_int
      by_cases hw : w ∈ S
      · simp only [g, Set.indicator_of_mem (Set.mk_mem_prod (Set.mem_univ _) hw),
          Set.indicator_of_mem hw]
        exact (ofReal_integral_eq_lintegral_ofReal hw_int hw_nn).symm
      · simp only [g, Set.indicator_of_notMem hw]
        rw [lintegral_congr_ae (Eventually.of_forall fun t ↦
          Set.indicator_of_notMem (fun h : (t, w) ∈ Set.univ ×ˢ S ↦ hw h.2) _), lintegral_zero]
    rw [lintegral_congr_ae hcongr, lintegral_indicator hS]

theorem marginal_density_ae_eq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → Fin (n + 1) → ℝ}
    {fK : (Fin (n + 1) → ℝ) → ℝ} {fMarg : (Fin n → ℝ) → ℝ} (i : Fin (n + 1))
    (hfK_meas : AEMeasurable fK volume) (hfK_nn : 0 ≤ᵐ[volume] fK)
    (hU : HasLaw U (volume.withDensity fun v ↦ ENNReal.ofReal (fK v)) P)
    (hfM_meas : AEMeasurable fMarg volume) (hfM_nn : 0 ≤ᵐ[volume] fMarg)
    (hMarg : HasLaw (fun ω (j : Fin n) ↦ U ω (i.succAbove j))
      (volume.withDensity fun w ↦ ENNReal.ofReal (fMarg w)) P) :
    fMarg =ᵐ[volume] fun w ↦ ∫ t : ℝ, fK (i.insertNth t w) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  have hint_e : Integrable (fun q : ℝ × (Fin n → ℝ) ↦ fK (e.symm q)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
      (integrable_of_hasLaw_withDensity_pi hfK_meas hfK_nn hU)
  have hm2 : AEMeasurable (fun w ↦ ∫ t : ℝ, fK (i.insertNth t w)) volume :=
    hint_e.integral_prod_right.aestronglyMeasurable.aemeasurable
  have h1 := TauCeti.Probability.pdf_eq_of_hasLaw_withDensity hfM_meas.ennreal_ofReal hMarg
  have h2 := TauCeti.Probability.pdf_eq_of_hasLaw_withDensity hm2.ennreal_ofReal
    (hasLaw_marginal_of_hasLaw hfK_meas hfK_nn hU i)
  have hnn_p : 0 ≤ᵐ[volume.prod volume] fun q : ℝ × (Fin n → ℝ) ↦ fK (e.symm q) := by
    rw [← Measure.volume_eq_prod]; exact hmp.symm.quasiMeasurePreserving.ae hfK_nn
  filter_upwards [h1, h2, hfM_nn, Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hnn_p)] with w hw1 hw2 hwM hw_nn
  exact (ENNReal.ofReal_eq_ofReal_iff hwM (integral_nonneg_of_ae hw_nn)).mp (hw1.symm.trans hw2)

theorem hasDerivAt_singleCDF_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u : Ω → ℝ} {f : ℝ → ℝ}
    (hf_meas : AEMeasurable f volume) (hf_nn : 0 ≤ᵐ[volume] f)
    (hu : HasLaw u (volume.withDensity fun v ↦ ENNReal.ofReal (f v)) P)
    {v : ℝ} (hfv : ContinuousAt f v) : HasDerivAt (singleCDF P u) (f v) v := by
  rw [singleCDF_eq_cdf_map P hu.aemeasurable]
  exact TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hu.map_eq hf_meas hf_nn hfv

/-- Distributional coincidence (`line 127`). -/
theorem tendsto_integral_coincidence {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → Fin K → ℝ} {u_seq : ℕ → Ω → ℝ}
    (α β : Fin K) (hU : AEMeasurable U P) (hu : ∀ k : ℕ, AEMeasurable (u_seq k) P)
    (hconv : TendstoInMeasure P u_seq atTop (fun ω ↦ U ω α))
    {Φ : (Fin K → ℝ) → ℝ} (hΦ_cont : Continuous Φ) {C : ℝ} (hΦ_bdd : ∀ v, |Φ v| ≤ C) :
    Tendsto (fun k : ℕ ↦ ∫ ω, Φ (Function.update (U ω) β (u_seq k ω)) ∂P)
      atTop (𝓝 (∫ ω, Φ (Function.update (U ω) β (U ω α)) ∂P)) := by
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, _, hms_ae⟩ := (hconv.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, tendsto_integral_of_dominated_convergence (fun _ ↦ C) (fun m ↦ ?_)
    (integrable_const C) (fun _ ↦ Eventually.of_forall fun ω ↦ hΦ_bdd _) ?_⟩
  · refine (hΦ_cont.measurable.comp_aemeasurable (aemeasurable_pi_iff.mpr fun j ↦ ?_))
      |>.aestronglyMeasurable
    by_cases hj : j = β
    · subst hj; simpa only [Function.update_self] using hu (ns (ms m))
    · simp only [Function.update_of_ne hj]; exact (measurable_pi_apply j).comp_aemeasurable hU
  · filter_upwards [hms_ae] with ω hω
    have hupd : Continuous (fun t : ℝ ↦ Function.update (U ω) β t) := continuous_pi fun j ↦ by
      by_cases hj : j = β
      · subst hj; simpa using continuous_id'
      · simp [Function.update_of_ne hj, continuous_const]
    exact (hΦ_cont.comp hupd).continuousAt.tendsto.comp hω

end JointDistribution

/-! ### 2. Test-function chain rule and replacement relations (`eq:chain`, `eq:replace`) -/

section ChainAndReplace

private lemma eq_neg_of_integral_contDiff_bump_mul_eq_neg {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {f g : E → ℝ} (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hint_eq : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, φ x * f x ∂μ = - ∫ x, φ x * g x ∂μ)
    (x₀ : E) : f x₀ = - g x₀ := by
  suffices hle : ∀ u : E → ℝ, Continuous u →
      (∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∫ x, φ x * u x ∂μ = 0) → u x₀ ≤ 0 by
    have h0 : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        ∫ x, φ x * (f x + g x) ∂μ = 0 := fun φ hφ hφc ↦ by
      have hi1 : Integrable (fun x ↦ φ x * f x) μ :=
        (hφ.continuous.mul hf_cont).integrable_of_hasCompactSupport (μ := μ) hφc.mul_right
      have hi2 : Integrable (fun x ↦ φ x * g x) μ :=
        (hφ.continuous.mul hg_cont).integrable_of_hasCompactSupport (μ := μ) hφc.mul_right
      simp_rw [mul_add]; rw [integral_add hi1 hi2, hint_eq φ hφ hφc]; ring
    have h1 := hle (fun x ↦ f x + g x) (hf_cont.add hg_cont) h0
    have h2 := hle (fun x ↦ -(f x + g x)) (hf_cont.add hg_cont).neg fun φ hφ hφc ↦ by
      simp_rw [mul_neg, integral_neg, h0 φ hφ hφc, neg_zero]
    linarith
  intro u hu_cont hu_zero; by_contra hgt; rw [not_le] at hgt
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hu_cont.continuousAt (u x₀ / 2) (half_pos hgt)
  let b : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hpos_on : ∀ x ∈ Metric.ball x₀ r, 0 < b x * u x := fun x hx ↦
    mul_pos (b.pos_of_mem_ball hx) (by linarith [Real.dist_eq (u x) (u x₀), abs_lt.mp (hball hx)])
  have hnn : 0 ≤ᵐ[μ] fun x ↦ b x * u x := Eventually.of_forall fun x ↦ by
    by_cases hx : x ∈ Metric.ball x₀ r
    · exact (hpos_on x hx).le
    · simp [b.zero_of_le_dist (by simpa [Metric.mem_ball, not_lt] using hx)]
  have hset : 0 < ∫ x in Metric.ball x₀ r, b x * u x ∂μ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_ae hnn)
      ((b.continuous.mul hu_cont).integrable_of_hasCompactSupport (μ := μ)
        b.hasCompactSupport.mul_right).integrableOn]
    exact lt_of_lt_of_le (Metric.measure_ball_pos μ x₀ hr)
      (measure_mono fun x hx ↦ ⟨(hpos_on x hx).ne', hx⟩)
  have heq : ∫ x in Metric.ball x₀ r, b x * u x ∂μ = ∫ x, b x * u x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [b.zero_of_le_dist (by simpa [Metric.mem_ball, not_lt] using hx)]
  linarith [hu_zero b b.contDiff b.hasCompactSupport]

private lemma hasDerivAt_integral_mul_density {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] {f : ℝ → E → ℝ} {η₀ : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 η₀) (hf_diff : ∀ v, ∀ η ∈ s, HasDerivAt (fun r ↦ f r v) (deriv (fun r ↦ f r v) η) η)
    (hf_cont : ∀ η ∈ s, Continuous (f η))
    (hf'_cont : Continuous (fun v ↦ deriv (fun r ↦ f r v) η₀))
    {boundF : E → ℝ} (hboundF_loc : LocallyIntegrable boundF μ)
    (hf'_bdd : ∀ v, ∀ η ∈ s, ‖deriv (fun r ↦ f r v) η‖ ≤ boundF v)
    {Φ : E → ℝ} (hΦ_cont : Continuous Φ) (hΦ_supp : HasCompactSupport Φ) :
    HasDerivAt (fun η ↦ ∫ v, Φ v * f η v ∂μ) (∫ v, Φ v * deriv (fun r ↦ f r v) η₀ ∂μ) η₀ := by
  obtain ⟨CΦ, hCΦ⟩ := hΦ_cont.bounded_above_of_compact_support hΦ_supp
  have h1 := (hΦ_cont.mul (hf_cont η₀ (mem_of_mem_nhds hs))).integrable_of_hasCompactSupport
    (μ := μ) hΦ_supp.mul_right
  have h2 : Integrable (fun v ↦ |Φ v| * boundF v) μ := by
    have hi := (hboundF_loc.integrableOn_isCompact hΦ_supp).integrable_indicator
      hΦ_supp.isClosed.measurableSet
    refine (hi.const_mul (max CΦ 0)).mono' ((hΦ_cont.abs.aestronglyMeasurable.aemeasurable.mul
      hboundF_loc.aestronglyMeasurable.aemeasurable).aestronglyMeasurable)
      (Eventually.of_forall fun v ↦ ?_)
    have hb_nn : 0 ≤ boundF v := (norm_nonneg _).trans (hf'_bdd v η₀ (mem_of_mem_nhds hs))
    by_cases hv : v ∈ tsupport Φ
    · rw [Set.indicator_of_mem hv, Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hb_nn]
      exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs (Φ v) ▸ hCΦ v).trans
        (le_max_left CΦ 0)) hb_nn
    · have h0 : Φ v = 0 := image_eq_zero_of_notMem_tsupport hv
      rw [Set.indicator_of_notMem hv, h0, abs_zero, zero_mul, Real.norm_eq_abs, abs_zero]; simp
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun η v ↦ Φ v * deriv (fun r ↦ f r v) η) hs
    (Filter.eventually_of_mem hs fun η hη ↦ (hΦ_cont.mul (hf_cont η hη)).aestronglyMeasurable) h1
    (hΦ_cont.mul hf'_cont).aestronglyMeasurable
    (Eventually.of_forall fun v η hη ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hf'_bdd v η hη) (abs_nonneg _))
    h2 (Eventually.of_forall fun v η hη ↦ (hf_diff v η hη).const_mul (Φ v))).2

/-- Single-point test-function chain rule (`lines 226–227`). -/
theorem chain_test_fun_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ φ' : ℝ → ℝ} (hφ : ∀ y : ℝ, HasDerivAt φ (φ' y) y) (hφ'_cont : Continuous φ')
    {C : ℝ} (hφ'_bdd : ∀ y : ℝ, ‖φ' y‖ ≤ C)
    {u u' : ℝ → Ω → ℝ} {η₀ : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 η₀)
    (hu_meas : ∀ᶠ η in 𝓝 η₀, AEMeasurable (u η) P) (hφ_int : Integrable (fun ω ↦ φ (u η₀ ω)) P)
    (hu'_meas : AEMeasurable (u' η₀) P)
    (hu_diff : ∀ᵐ ω ∂P, ∀ η ∈ s, HasDerivAt (fun r ↦ u r ω) (u' η ω) η)
    {bound : Ω → ℝ} (hbound_int : Integrable bound P)
    (hu'_bdd : ∀ᵐ ω ∂P, ∀ η ∈ s, ‖u' η ω‖ ≤ bound ω) :
    Integrable (fun ω ↦ φ' (u η₀ ω) * u' η₀ ω) P ∧
      HasDerivAt (fun η ↦ ∫ ω, φ (u η ω) ∂P) (∫ ω, φ' (u η₀ ω) * u' η₀ ω ∂P) η₀ :=
  have hφ_c : Continuous φ := continuous_iff_continuousAt.mpr fun y ↦ (hφ y).continuousAt
  hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun η ω ↦ φ' (u η ω) * u' η ω) hs
    (hu_meas.mono fun _ hη ↦ (hφ_c.measurable.comp_aemeasurable hη).aestronglyMeasurable)
    hφ_int ((hφ'_cont.measurable.comp_aemeasurable hu_meas.self_of_nhds).mul
      hu'_meas).aestronglyMeasurable
    (by filter_upwards [hu'_bdd] with ω hω η hη; rw [norm_mul]
        exact mul_le_mul ((hφ'_bdd _).trans (le_max_left C 0)) (hω η hη)
          (norm_nonneg _) (le_max_right C 0))
    (hbound_int.const_mul (max C 0))
    (by filter_upwards [hu_diff] with ω hω η hη; exact (hφ (u η ω)).comp η (hω η hη))

section ChainOne
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {u u' : ℝ → Ω → ℝ} {f B : ℝ → ℝ → ℝ} {η₀ : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 η₀)
  (hu_meas : ∀ᶠ η in 𝓝 η₀, AEMeasurable (u η) P) (hu'_meas : AEMeasurable (u' η₀) P)
  (hu_diff : ∀ᵐ ω ∂P, ∀ η ∈ s, HasDerivAt (fun r ↦ u r ω) (u' η ω) η)
  {bound : Ω → ℝ} (hbound_int : Integrable bound P)
  (hu'_bdd : ∀ᵐ ω ∂P, ∀ η ∈ s, ‖u' η ω‖ ≤ bound ω)
  (hf_law : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    ∀ η ∈ s, ∫ v, φ v * f η v = ∫ ω, φ (u η ω) ∂P)
  (hB_law : ∀ ψ : ℝ → ℝ, Continuous ψ → HasCompactSupport ψ →
    ∫ v, ψ v * B η₀ v = ∫ ω, ψ (u η₀ ω) * u' η₀ ω ∂P)
  (hf_diff : ∀ v, ∀ η ∈ s, HasDerivAt (fun r ↦ f r v) (deriv (fun r ↦ f r v) η) η)
  (hf_cont : ∀ η ∈ s, Continuous (f η))
  (hf'_cont : Continuous (fun v ↦ deriv (fun r ↦ f r v) η₀))
  {boundF : ℝ → ℝ} (hboundF_loc : LocallyIntegrable boundF volume)
  (hf'_bdd : ∀ v, ∀ η ∈ s, ‖deriv (fun r ↦ f r v) η‖ ≤ boundF v)
  (hB_diff : Differentiable ℝ (B η₀)) (hB_cont : Continuous (B η₀))
  (hdB_cont : Continuous (deriv (B η₀)))
include hs hu_meas hu'_meas hu_diff hbound_int hu'_bdd hf_law hB_law hf_diff hf_cont hf'_cont
  hboundF_loc hf'_bdd hB_diff hB_cont hdB_cont

/-- Weak single-point chain rule (`eq:chain` for $K = 1$, lines 219–232). -/
theorem chain_density_weak_one {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ 1 φ)
    (hφ_supp : HasCompactSupport φ) :
    ∫ v, φ v * deriv (fun r ↦ f r v) η₀ = - ∫ v, φ v * deriv (B η₀) v := by
  have hφ_cont := hφ_cd.continuous; have hφ'_cont := hφ_cd.continuous_deriv_one
  obtain ⟨Cφ, hCφ⟩ := hφ_cont.bounded_above_of_compact_support hφ_supp
  obtain ⟨Cφ', hCφ'⟩ := hφ'_cont.bounded_above_of_compact_support hφ_supp.deriv
  have hchain := (chain_test_fun_one (fun y ↦ (hφ_cd.differentiable one_ne_zero y).hasDerivAt)
    hφ'_cont hCφ' hs hu_meas (Integrable.of_bound
      (hφ_cont.measurable.comp_aemeasurable hu_meas.self_of_nhds).aestronglyMeasurable Cφ
      (Eventually.of_forall fun _ ↦ hCφ _)) hu'_meas hu_diff hbound_int hu'_bdd).2
  have hF_lhs := hasDerivAt_integral_mul_density volume hs hf_diff hf_cont hf'_cont hboundF_loc
    hf'_bdd hφ_cont hφ_supp
  have hev : (fun η ↦ ∫ v, φ v * f η v) =ᶠ[𝓝 η₀] fun η ↦ ∫ ω, φ (u η ω) ∂P :=
    Filter.eventually_of_mem hs fun η hη ↦ hf_law φ hφ_cd hφ_supp η hη
  have hderiv_eq := (hF_lhs.congr_of_eventuallyEq hev.symm).unique hchain
  rw [← hB_law (deriv φ) hφ'_cont hφ_supp.deriv] at hderiv_eq
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun v _ ↦ (hφ_cd.differentiable one_ne_zero v).hasDerivAt) (fun v _ ↦ (hB_diff v).hasDerivAt)
    ((hφ_cont.mul hdB_cont).integrable_of_hasCompactSupport hφ_supp.mul_right)
    ((hφ'_cont.mul hB_cont).integrable_of_hasCompactSupport hφ_supp.deriv.mul_right)
    ((hφ_cont.mul hB_cont).integrable_of_hasCompactSupport hφ_supp.mul_right)
  linarith

/-- Pointwise single-point chain rule (`eq:chain` for $K = 1$, line 232). -/
theorem chain_density_pointwise_one (v : ℝ) : deriv (fun r ↦ f r v) η₀ = - deriv (B η₀) v :=
  eq_neg_of_integral_contDiff_bump_mul_eq_neg volume hf'_cont hdB_cont
    (fun _ hφ hφc ↦ chain_density_weak_one hs hu_meas hu'_meas hu_diff hbound_int hu'_bdd hf_law
      hB_law hf_diff hf_cont hf'_cont hboundF_loc hf'_bdd hB_diff hB_cont hdB_cont hφ hφc) v
end ChainOne

/-- Multi-point $K$-point test-function chain rule (`eq:chain`, line 214). -/
theorem chain_test_fun_multi {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} {P : Measure Ω}
    {Φ : (Fin K → ℝ) → ℝ} (hΦ_cd : ContDiff ℝ 1 Φ)
    {C : ℝ} (hΦ_bdd : ∀ v : Fin K → ℝ, ∀ k : Fin K, ‖fderiv ℝ Φ v (Pi.single k 1)‖ ≤ C)
    {U U' : ℝ → Ω → Fin K → ℝ} {η₀ : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 η₀)
    (hU_meas : ∀ᶠ η in 𝓝 η₀, AEMeasurable (U η) P) (hΦ_int : Integrable (fun ω ↦ Φ (U η₀ ω)) P)
    (hU'_meas : ∀ k : Fin K, AEMeasurable (fun ω ↦ U' η₀ ω k) P)
    (hU_diff : ∀ᵐ ω ∂P, ∀ k : Fin K, ∀ η ∈ s, HasDerivAt (fun r ↦ U r ω k) (U' η ω k) η)
    {bound : Ω → ℝ} (hbound_int : Integrable bound P)
    (hU'_bdd : ∀ᵐ ω ∂P, ∀ k : Fin K, ∀ η ∈ s, ‖U' η ω k‖ ≤ bound ω) :
    (∀ k : Fin K, Integrable (fun ω ↦ fderiv ℝ Φ (U η₀ ω) (Pi.single k 1) * U' η₀ ω k) P) ∧
      HasDerivAt (fun η ↦ ∫ ω, Φ (U η ω) ∂P)
        (∑ k : Fin K, ∫ ω, fderiv ℝ Φ (U η₀ ω) (Pi.single k 1) * U' η₀ ω k ∂P) η₀ := by
  let D : ℝ → Ω → ℝ := fun η ω ↦ ∑ k : Fin K, fderiv ℝ Φ (U η ω) (Pi.single k 1) * U' η ω k
  have hD_meas_k : ∀ k : Fin K, AEStronglyMeasurable
      (fun ω ↦ fderiv ℝ Φ (U η₀ ω) (Pi.single k 1) * U' η₀ ω k) P := fun k ↦
    ((((hΦ_cd.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).measurable.comp_aemeasurable hU_meas.self_of_nhds).mul
      (hU'_meas k)).aestronglyMeasurable
  have hD_meas : AEStronglyMeasurable (D η₀) P := by
    convert Finset.aestronglyMeasurable_sum Finset.univ fun k _ ↦ hD_meas_k k using 1
    ext ω; simp [D, Finset.sum_apply]
  have h_bound : ∀ᵐ ω ∂P, ∀ η ∈ s, ‖D η ω‖ ≤ (K : ℝ) * max C 0 * bound ω := by
    filter_upwards [hU'_bdd] with ω hω η hη
    calc ‖D η ω‖ ≤ ∑ k : Fin K, ‖fderiv ℝ Φ (U η ω) (Pi.single k 1) * U' η ω k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin K, max C 0 * bound ω := Finset.sum_le_sum fun k _ ↦ by
          rw [norm_mul]; exact mul_le_mul ((hΦ_bdd _ k).trans (le_max_left C 0)) (hω k η hη)
            (norm_nonneg _) (le_max_right C 0)
      _ = (K : ℝ) * max C 0 * bound ω := by simp [mul_assoc]
  have h_diff : ∀ᵐ ω ∂P, ∀ η ∈ s, HasDerivAt (fun r ↦ Φ (U r ω)) (D η ω) η := by
    filter_upwards [hU_diff] with ω hω η hη
    refine ((hΦ_cd.differentiable one_ne_zero (U η ω)).hasFDerivAt.comp_hasDerivAt η
      (hasDerivAt_pi.mpr fun k ↦ hω k η hη)).congr_deriv ?_
    change fderiv ℝ Φ (U η ω) (fun k ↦ U' η ω k) = D η ω
    rw [show (fun k ↦ U' η ω k) = ∑ k : Fin K, U' η ω k • Pi.single k (1 : ℝ) from by
      ext j; simp [Finset.sum_apply, Pi.single_apply], map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := D) hs
    (hU_meas.mono fun _ hη ↦
      (hΦ_cd.continuous.measurable.comp_aemeasurable hη).aestronglyMeasurable)
    hΦ_int hD_meas h_bound
    (by simpa only [mul_assoc] using (hbound_int.const_mul (max C 0)).const_mul K) h_diff).2
  have hint_k : ∀ k : Fin K, Integrable
      (fun ω ↦ fderiv ℝ Φ (U η₀ ω) (Pi.single k 1) * U' η₀ ω k) P := fun k ↦ by
    refine (hbound_int.const_mul (max C 0)).mono' (hD_meas_k k) ?_
    filter_upwards [hU'_bdd] with ω hω
    rw [norm_mul]; exact mul_le_mul ((hΦ_bdd _ k).trans (le_max_left C 0))
      (hω k η₀ (mem_of_mem_nhds hs)) (norm_nonneg _) (le_max_right C 0)
  exact ⟨hint_k, by rwa [integral_finsetSum Finset.univ fun k _ ↦ hint_k k] at hder⟩

private lemma hasCompactSupport_fderiv_single {K : ℕ} {Φ : (Fin K → ℝ) → ℝ}
    (hΦ_supp : HasCompactSupport Φ) (k : Fin K) :
    HasCompactSupport (fun v ↦ fderiv ℝ Φ v (Pi.single k 1)) :=
  (hΦ_supp.fderiv ℝ).comp_left (g := fun L : (Fin K → ℝ) →L[ℝ] ℝ ↦ L (Pi.single k 1))
    (zero_apply _)

private lemma integral_coordPartial_mul_eq_neg_compact {K : ℕ} (k : Fin K)
    {Φ G : (Fin K → ℝ) → ℝ} (hΦ_cd : ContDiff ℝ 1 Φ) (hΦ_supp : HasCompactSupport Φ)
    (hG_cont : Continuous G) (hG_diff : ∀ v, Differentiable ℝ (fun t ↦ G (Function.update v k t)))
    (hdG_cont : Continuous (fun v ↦ deriv (fun t ↦ G (Function.update v k t)) (v k))) :
    ∫ v : Fin K → ℝ, fderiv ℝ Φ v (Pi.single k 1) * G v =
      - ∫ v : Fin K → ℝ, Φ v * deriv (fun t ↦ G (Function.update v k t)) (v k) := by
  cases K with
  | zero => exact Fin.elim0 k
  | succ n =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k
    let f1 : (Fin (n + 1) → ℝ) → ℝ := fun v ↦ fderiv ℝ Φ v (Pi.single k 1) * G v
    let f2 : (Fin (n + 1) → ℝ) → ℝ :=
      fun v ↦ Φ v * deriv (fun t ↦ G (Function.update v k t)) (v k)
    have h1_e : Integrable (fun q : ℝ × (Fin n → ℝ) ↦ f1 (e.symm q)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
        ((((hΦ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
          hG_cont).integrable_of_hasCompactSupport
          (hasCompactSupport_fderiv_single hΦ_supp k).mul_right)
    have h2_e : Integrable (fun q : ℝ × (Fin n → ℝ) ↦ f2 (e.symm q)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
        ((hΦ_cd.continuous.mul hdG_cont).integrable_of_hasCompactSupport hΦ_supp.mul_right)
    rw [← hmp.symm.integral_comp' f1, ← hmp.symm.integral_comp' f2, Measure.volume_eq_prod,
      integral_prod_symm _ h1_e, integral_prod_symm _ h2_e, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [h1_e.prod_left_ae, h2_e.prod_left_ae] with w hw1 hw2
    have hΦ_line : ∀ t : ℝ, HasDerivAt (fun s ↦ Φ (k.insertNth s w))
        (fderiv ℝ Φ (k.insertNth t w) (Pi.single k 1)) t := fun t ↦ by
      have hins_d : HasDerivAt (fun s : ℝ ↦ k.insertNth (α := fun _ ↦ ℝ) s w)
          (Pi.single k (1 : ℝ)) t :=
        hasDerivAt_pi.mpr fun j ↦ by
          rcases eq_or_ne j k with rfl | hne
          · simp only [Fin.insertNth_apply_same, Pi.single_eq_same]
            convert (hasDerivAt_id t : HasDerivAt (fun x : ℝ ↦ x) 1 t); rfl
          · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hne
            simpa only [Fin.insertNth_apply_succAbove,
              Pi.single_eq_of_ne (Fin.succAbove_ne k m)] using hasDerivAt_const t (w m)
      exact (hΦ_cd.differentiable one_ne_zero (k.insertNth t w)).hasFDerivAt.comp_hasDerivAt t
        hins_d
    have hG_line : ∀ t : ℝ, HasDerivAt (fun s ↦ G (k.insertNth s w))
        (deriv (fun s ↦ G (Function.update (k.insertNth t w) k s)) t) t := fun t ↦ by
      rw [show (fun s ↦ G (k.insertNth s w)) = fun s ↦ G (Function.update (k.insertNth t w) k s)
        from funext fun s ↦ by rw [Fin.update_insertNth]]
      exact (hG_diff (k.insertNth t w) t).hasDerivAt
    have hprod_int : Integrable (fun t : ℝ ↦ Φ (k.insertNth t w) * G (k.insertNth t w)) := by
      have hins : Continuous (fun t : ℝ ↦ (k.insertNth t w : Fin (n + 1) → ℝ)) :=
        continuous_pi fun j ↦ by
          rcases eq_or_ne j k with rfl | hne
          · simpa using continuous_id'
          · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hne; simpa using continuous_const
      obtain ⟨R, hR⟩ := hΦ_supp.isBounded.subset_closedBall 0
      refine ((hΦ_cd.continuous.comp hins).mul (hG_cont.comp hins)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R)
          fun t ht ↦ ?_)
      have hmem := hR (subset_tsupport Φ fun h0 ↦ by
        rw [Function.mem_support, Pi.mul_apply, Function.comp_apply, h0, zero_mul] at ht
        exact ht rfl)
      have h1 := norm_le_pi_norm (k.insertNth (α := fun _ ↦ ℝ) t w) k
      simp only [Fin.insertNth_apply_same, Real.norm_eq_abs] at h1
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using
        h1.trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hmem)
    have hw1' : Integrable (fun t : ℝ ↦ fderiv ℝ Φ (k.insertNth t w) (Pi.single k 1) *
        G (k.insertNth t w)) := by
      simpa [f1, e, MeasurableEquiv.piFinSuccAbove_symm_apply] using hw1
    have hw2' : Integrable (fun t : ℝ ↦ Φ (k.insertNth t w) *
        deriv (fun s ↦ G (Function.update (k.insertNth t w) k s)) t) := by
      simpa [f2, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_apply_same] using hw2
    have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun t _ ↦ hΦ_line t) (fun t _ ↦ hG_line t) hw2' hw1' hprod_int
    simp only [f1, f2, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
      Fin.insertNth_apply_same]
    linarith [hibp]

section ChainMulti
variable {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} {P : Measure Ω} [IsFiniteMeasure P]
  {U U' : ℝ → Ω → Fin K → ℝ} {fK : ℝ → (Fin K → ℝ) → ℝ} {B : Fin K → ℝ → (Fin K → ℝ) → ℝ}
  {η₀ : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 η₀) (hU_meas : ∀ᶠ η in 𝓝 η₀, AEMeasurable (U η) P)
  (hU'_meas : ∀ k : Fin K, AEMeasurable (fun ω ↦ U' η₀ ω k) P)
  (hU_diff : ∀ᵐ ω ∂P, ∀ k : Fin K, ∀ η ∈ s, HasDerivAt (fun r ↦ U r ω k) (U' η ω k) η)
  {bound : Ω → ℝ} (hbound_int : Integrable bound P)
  (hU'_bdd : ∀ᵐ ω ∂P, ∀ k : Fin K, ∀ η ∈ s, ‖U' η ω k‖ ≤ bound ω)
  (hf_law : ∀ Φ : (Fin K → ℝ) → ℝ, ContDiff ℝ 1 Φ → HasCompactSupport Φ →
    ∀ η ∈ s, ∫ v, Φ v * fK η v = ∫ ω, Φ (U η ω) ∂P)
  (hB_law : ∀ k : Fin K, ∀ ψ : (Fin K → ℝ) → ℝ, Continuous ψ → HasCompactSupport ψ →
    ∫ v, ψ v * B k η₀ v = ∫ ω, ψ (U η₀ ω) * U' η₀ ω k ∂P)
  (hf_diff : ∀ v, ∀ η ∈ s, HasDerivAt (fun r ↦ fK r v) (deriv (fun r ↦ fK r v) η) η)
  (hf_cont : ∀ η ∈ s, Continuous (fK η))
  (hf'_cont : Continuous (fun v ↦ deriv (fun r ↦ fK r v) η₀))
  {boundF : (Fin K → ℝ) → ℝ} (hboundF_loc : LocallyIntegrable boundF volume)
  (hf'_bdd : ∀ v, ∀ η ∈ s, ‖deriv (fun r ↦ fK r v) η‖ ≤ boundF v)
  (hB_cont : ∀ k : Fin K, Continuous (B k η₀))
  (hB_diff : ∀ k : Fin K, ∀ v, Differentiable ℝ (fun t ↦ B k η₀ (Function.update v k t)))
  (hdB_cont : ∀ k : Fin K,
    Continuous (fun v ↦ deriv (fun t ↦ B k η₀ (Function.update v k t)) (v k)))
include hs hU_meas hU'_meas hU_diff hbound_int hU'_bdd hf_law hB_law hf_diff hf_cont hf'_cont
  hboundF_loc hf'_bdd hB_cont hB_diff hdB_cont

/-- Weak multi-point chain rule (`eq:chain`, line 214). -/
theorem chain_density_weak_multi {Φ : (Fin K → ℝ) → ℝ} (hΦ_cd : ContDiff ℝ 1 Φ)
    (hΦ_supp : HasCompactSupport Φ) :
    ∫ v, Φ v * deriv (fun r ↦ fK r v) η₀ =
      - ∑ k : Fin K, ∫ v, Φ v * deriv (fun t ↦ B k η₀ (Function.update v k t)) (v k) := by
  obtain ⟨CΦ, hCΦ⟩ := hΦ_cd.continuous.bounded_above_of_compact_support hΦ_supp
  obtain ⟨Cfd, hCfd⟩ :=
    (hΦ_cd.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hΦ_supp.fderiv ℝ)
  have hΦ_der_bdd : ∀ v k, ‖fderiv ℝ Φ v (Pi.single k 1)‖ ≤ max Cfd 0 := fun v k ↦ by
    have hnorm1 : ‖(Pi.single k (1 : ℝ) : Fin K → ℝ)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro j; by_cases hj : j = k <;> simp [hj]
    simpa only [mul_one] using
      (ContinuousLinearMap.le_opNorm (fderiv ℝ Φ v) (Pi.single k (1 : ℝ))).trans
        (mul_le_mul ((hCfd v).trans (le_max_left Cfd 0)) hnorm1
          (norm_nonneg _) (le_max_right Cfd 0))
  have hchain := (chain_test_fun_multi hΦ_cd hΦ_der_bdd hs hU_meas (Integrable.of_bound
    (hΦ_cd.continuous.measurable.comp_aemeasurable hU_meas.self_of_nhds).aestronglyMeasurable
    CΦ (Eventually.of_forall fun _ ↦ hCΦ _)) hU'_meas hU_diff hbound_int hU'_bdd).2
  have hF_lhs := hasDerivAt_integral_mul_density volume hs hf_diff hf_cont hf'_cont hboundF_loc
    hf'_bdd hΦ_cd.continuous hΦ_supp
  have hev : (fun η ↦ ∫ v, Φ v * fK η v) =ᶠ[𝓝 η₀] fun η ↦ ∫ ω, Φ (U η ω) ∂P :=
    Filter.eventually_of_mem hs fun η hη ↦ hf_law Φ hΦ_cd hΦ_supp η hη
  refine ((hF_lhs.congr_of_eventuallyEq hev.symm).unique hchain).trans ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← hB_law k _ ((hΦ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    (hasCompactSupport_fderiv_single hΦ_supp k),
    integral_coordPartial_mul_eq_neg_compact k hΦ_cd hΦ_supp (hB_cont k) (hB_diff k) (hdB_cont k)]

/-- Pointwise multi-point chain rule (`eq:chain`, line 214). -/
theorem chain_density_pointwise_multi (v : Fin K → ℝ) :
    deriv (fun r ↦ fK r v) η₀ =
      - ∑ k : Fin K, deriv (fun t ↦ B k η₀ (Function.update v k t)) (v k) :=
  eq_neg_of_integral_contDiff_bump_mul_eq_neg volume hf'_cont
    (continuous_finsetSum _ fun k _ ↦ hdB_cont k) (fun Φ hΦ hΦc ↦ by
      have hi : ∀ k : Fin K, Integrable (fun w ↦ Φ w * deriv
          (fun t ↦ B k η₀ (Function.update w k t)) (w k)) volume := fun k ↦
        (hΦ.continuous.mul (hdB_cont k)).integrable_of_hasCompactSupport (μ := volume) hΦc.mul_right
      rw [chain_density_weak_multi hs hU_meas hU'_meas hU_diff hbound_int hU'_bdd hf_law hB_law
        hf_diff hf_cont hf'_cont hboundF_loc hf'_bdd hB_cont hB_diff hdB_cont hΦ hΦc,
        ← integral_finsetSum _ fun k _ ↦ hi k]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      dsimp only; rw [← Finset.mul_sum]) v
end ChainMulti

/-- Single-point replacement relation (`eq:replace` for $K = 1$, lines 234–241). -/
theorem replace_test_fun_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u : Ω → ℝ} {f : ℝ → ℝ} (hf_meas : AEMeasurable f volume) (hf_nn : 0 ≤ᵐ[volume] f)
    (hu : HasLaw u (volume.withDensity fun v ↦ ENNReal.ofReal (f v)) P)
    {φ : ℝ → ℝ} (hφ : AEMeasurable φ volume) :
    ∫ ω, φ (u ω) * u ω ∂P = ∫ v, φ v * v * f v := by
  rw [show (fun ω ↦ φ (u ω) * u ω) = (fun v ↦ φ v * v) ∘ u from rfl,
    hu.integral_comp (f := fun v ↦ φ v * v)
      ((hφ.mul measurable_id.aemeasurable).aestronglyMeasurable.mono_ac
        (withDensity_absolutelyContinuous _ _)),
    TauCeti.Probability.integral_withDensity_ofReal hf_meas hf_nn]
  exact integral_congr_ae (Eventually.of_forall fun v ↦ by ring)

/-- Multi-point replacement relation (`eq:replace`, line 215). -/
theorem replace_test_fun_multi {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} {P : Measure Ω}
    {U : Ω → Fin K → ℝ} {fK : (Fin K → ℝ) → ℝ}
    (hfK_meas : AEMeasurable fK volume) (hfK_nn : 0 ≤ᵐ[volume] fK)
    (hU : HasLaw U (volume.withDensity fun v ↦ ENNReal.ofReal (fK v)) P)
    (k : Fin K) {Φ : (Fin K → ℝ) → ℝ} (hΦ : AEMeasurable Φ volume) :
    ∫ ω, Φ (U ω) * U ω k ∂P = ∫ v, Φ v * v k * fK v := by
  rw [show (fun ω ↦ Φ (U ω) * U ω k) = (fun v ↦ Φ v * v k) ∘ U from rfl,
    hU.integral_comp (f := fun v ↦ Φ v * v k)
      ((hΦ.mul (measurable_pi_apply k).aemeasurable).aestronglyMeasurable.mono_ac
        (withDensity_absolutelyContinuous _ _)),
    TauCeti.Probability.integral_withDensity_ofReal hfK_meas hfK_nn]
  exact integral_congr_ae (Eventually.of_forall fun v ↦ by ring)

end ChainAndReplace

/-! ### 3. Unclosed conditional drift and statistical conservation laws -/

section ConservationLaws

/-- Single-point unclosed conditional viscous drift (`eq:f_eq`, line 160). -/
@[expose] def condLapDrift {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ε : ℝ)
    (u lap : Ω → ℝ) : Ω → ℝ := fun ω ↦ ε * P[lap | MeasurableSpace.comap u inferInstance] ω

lemma condLapDrift_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ε : ℝ) (u lap : Ω → ℝ) :
    condLapDrift P ε u lap = fun ω ↦ ε * P[lap | MeasurableSpace.comap u inferInstance] ω := rfl

@[simp, grind =] lemma condLapDrift_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ε : ℝ)
    (u lap : Ω → ℝ) (ω : Ω) :
    condLapDrift P ε u lap ω = ε * P[lap | MeasurableSpace.comap u inferInstance] ω := rfl

lemma condLapDrift_ae_eq_condExp_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ε : ℝ)
    (u lap : Ω → ℝ) :
    condLapDrift P ε u lap =ᵐ[P] P[fun ω ↦ ε * lap ω | MeasurableSpace.comap u inferInstance] :=
  (condExp_smul ε lap (MeasurableSpace.comap u inferInstance)).symm

/-- Multi-point unclosed conditional viscous drift (`eq:fN`, line 134). -/
@[expose] def condLapDriftMulti {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (P : Measure Ω) (ε : ℝ)
    (U : Ω → Fin K → ℝ) (lap : Ω → ℝ) : Ω → ℝ :=
  fun ω ↦ ε * P[lap | MeasurableSpace.comap U inferInstance] ω

lemma condLapDriftMulti_def {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (P : Measure Ω) (ε : ℝ)
    (U : Ω → Fin K → ℝ) (lap : Ω → ℝ) :
    condLapDriftMulti P ε U lap =
      fun ω ↦ ε * P[lap | MeasurableSpace.comap U inferInstance] ω := rfl

@[simp, grind =] lemma condLapDriftMulti_apply {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (P : Measure Ω) (ε : ℝ) (U : Ω → Fin K → ℝ) (lap : Ω → ℝ) (ω : Ω) :
    condLapDriftMulti P ε U lap ω = ε * P[lap | MeasurableSpace.comap U inferInstance] ω := rfl

private lemma condLapDrift_mul_density_gen {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure E} [SFinite μ]
    {U : Ω → E} {lap : Ω → ℝ} {𝔭 : ℝ × E → ℝ} {f m : E → ℝ} {ε : ℝ}
    (hU : Measurable U) (hlap : Integrable lap P)
    (h𝔭_meas : AEMeasurable 𝔭 (volume.prod μ)) (h𝔭_nn : 0 ≤ᵐ[volume.prod μ] 𝔭)
    (h𝔭 : HasLaw (fun ω ↦ (lap ω, U ω))
      ((volume.prod μ).withDensity fun p ↦ ENNReal.ofReal (𝔭 p)) P)
    (hf_meas : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f)
    (hf : HasLaw U (μ.withDensity fun v ↦ ENNReal.ofReal (f v)) P) (hm_meas : Measurable m)
    (hm_eq : (fun ω ↦ m (U ω)) =ᵐ[P] fun ω ↦ ε * P[lap | MeasurableSpace.comap U inferInstance] ω)
    {S : Set E} (hS : MeasurableSet S) :
    ∫ v in S, m v * f v ∂μ = ∫ v in S, (∫ a : ℝ, ε * a * 𝔭 (a, v)) ∂μ := by
  have hS_comap : MeasurableSet[MeasurableSpace.comap U inferInstance] (U ⁻¹' S) := ⟨S, hS, rfl⟩
  have hce : ∫ ω in U ⁻¹' S, m (U ω) ∂P = ε * ∫ ω in U ⁻¹' S, lap ω ∂P := by
    rw [setIntegral_congr_ae (hU hS) (hm_eq.mono fun ω hω _ ↦ hω), integral_const_mul,
      setIntegral_condExp hU.comap_le hlap hS_comap]
  have hlhs : ∫ ω in U ⁻¹' S, m (U ω) ∂P = ∫ v in S, m v * f v ∂μ := by
    have hind : (U ⁻¹' S).indicator (fun ω ↦ m (U ω)) = (S.indicator m) ∘ U :=
      funext fun ω ↦ by by_cases hω : U ω ∈ S <;> simp [hω]
    rw [← integral_indicator (hU hS), hind, hf.integral_comp
        ((hm_meas.indicator hS).aestronglyMeasurable.mono_ac
          (withDensity_absolutelyContinuous _ _)),
      TauCeti.Probability.integral_withDensity_ofReal hf_meas hf_nn, ← integral_indicator hS]
    exact integral_congr_ae
      (Eventually.of_forall fun v ↦ by by_cases hv : v ∈ S <;> simp [hv, mul_comm])
  have hfst_int : Integrable (fun p : ℝ × E ↦ 𝔭 p * p.1) (volume.prod μ) :=
    (TauCeti.Probability.integrable_withDensity_ofReal_iff h𝔭_meas h𝔭_nn).mp
      (h𝔭.map_eq ▸ (integrable_map_measure measurable_fst.aestronglyMeasurable
        h𝔭.aemeasurable).mpr hlap)
  have hrhs : ε * ∫ ω in U ⁻¹' S, lap ω ∂P = ∫ v in S, (∫ a : ℝ, ε * a * 𝔭 (a, v)) ∂μ := by
    have hpre : (U ⁻¹' S).indicator lap =
        ((Set.univ ×ˢ S).indicator (fun p : ℝ × E ↦ p.1)) ∘ (fun ω ↦ (lap ω, U ω)) := by
      ext ω; by_cases hω : U ω ∈ S <;> simp [hω]
    rw [← integral_indicator (hU hS), hpre, h𝔭.integral_comp
        (((measurable_fst.indicator (MeasurableSet.univ.prod hS)).aestronglyMeasurable).mono_ac
          (withDensity_absolutelyContinuous _ _)),
      TauCeti.Probability.integral_withDensity_ofReal h𝔭_meas h𝔭_nn, ← integral_const_mul]
    simp_rw [smul_eq_mul]
    have heq : (fun p : ℝ × E ↦ ε * (𝔭 p * (Set.univ ×ˢ S).indicator Prod.fst p)) =
        fun p ↦ (Set.univ ×ˢ S).indicator (fun q ↦ ε * (𝔭 q * q.1)) p := by
      ext p; by_cases hp : p ∈ Set.univ ×ˢ S <;> simp [hp]
    rw [heq, integral_prod_symm _ ((hfst_int.const_mul ε).indicator (MeasurableSet.univ.prod hS)),
      ← integral_indicator hS]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    by_cases hv : v ∈ S
    · simp only [Set.indicator_of_mem hv]
      refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
      have hmem : (a, v) ∈ Set.univ ×ˢ S := ⟨Set.mem_univ a, hv⟩
      simp only [Set.indicator_of_mem hmem]; ring
    · have hnot : ∀ a : ℝ, (a, v) ∉ Set.univ ×ˢ S := fun a h ↦ hv h.2
      simp only [Set.indicator_of_notMem hv]
      exact integral_eq_zero_of_ae (Eventually.of_forall fun a ↦ Set.indicator_of_notMem (hnot a) _)
  linarith

/-- Radon–Nikodym density identity (`line 260`). -/
theorem condLapDrift_mul_density {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u lap : Ω → ℝ} {𝔭 : ℝ × ℝ → ℝ} {f m : ℝ → ℝ} {ε : ℝ}
    (hu : Measurable u) (hlap : Integrable lap P)
    (h𝔭_meas : AEMeasurable 𝔭 volume) (h𝔭_nn : 0 ≤ᵐ[volume] 𝔭)
    (h𝔭 : HasLaw (fun ω ↦ (lap ω, u ω)) (volume.withDensity fun p ↦ ENNReal.ofReal (𝔭 p)) P)
    (hf_meas : AEMeasurable f volume) (hf_nn : 0 ≤ᵐ[volume] f)
    (hf : HasLaw u (volume.withDensity fun v ↦ ENNReal.ofReal (f v)) P)
    (hm_meas : Measurable m) (hm_eq : (fun ω ↦ m (u ω)) =ᵐ[P] condLapDrift P ε u lap)
    {S : Set ℝ} (hS : MeasurableSet S) :
    ∫ v in S, m v * f v = ∫ v in S, ∫ a : ℝ, ε * a * 𝔭 (a, v) := by
  rw [Measure.volume_eq_prod] at h𝔭_meas h𝔭_nn h𝔭
  exact condLapDrift_mul_density_gen hu hlap h𝔭_meas h𝔭_nn h𝔭 hf_meas hf_nn hf hm_meas hm_eq hS

/-- Multi-point Radon–Nikodym density identity (`line 260`). -/
theorem condLapDriftMulti_mul_density {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → Fin K → ℝ} {lap : Ω → ℝ}
    {𝔭 : ℝ × (Fin K → ℝ) → ℝ} {fK m : (Fin K → ℝ) → ℝ} {ε : ℝ}
    (hU : Measurable U) (hlap : Integrable lap P)
    (h𝔭_meas : AEMeasurable 𝔭 volume) (h𝔭_nn : 0 ≤ᵐ[volume] 𝔭)
    (h𝔭 : HasLaw (fun ω ↦ (lap ω, U ω)) (volume.withDensity fun p ↦ ENNReal.ofReal (𝔭 p)) P)
    (hfK_meas : AEMeasurable fK volume) (hfK_nn : 0 ≤ᵐ[volume] fK)
    (hfK : HasLaw U (volume.withDensity fun v ↦ ENNReal.ofReal (fK v)) P)
    (hm_meas : Measurable m) (hm_eq : (fun ω ↦ m (U ω)) =ᵐ[P] condLapDriftMulti P ε U lap)
    {S : Set (Fin K → ℝ)} (hS : MeasurableSet S) :
    ∫ v in S, m v * fK v = ∫ v in S, ∫ a : ℝ, ε * a * 𝔭 (a, v) := by
  rw [Measure.volume_eq_prod] at h𝔭_meas h𝔭_nn h𝔭
  exact condLapDrift_mul_density_gen hU hlap h𝔭_meas h𝔭_nn h𝔭 hfK_meas hfK_nn hfK hm_meas hm_eq hS

/-- Spatial flux closure relation (`eq:close_trans`, line 256). -/
theorem close_trans_eq_neg_integral_Iic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {B_x grad_f : ℝ → E} {v : ℝ}
    (hderiv : ∀ w ∈ Set.Iic v, HasDerivAt B_x (-grad_f w) w)
    (hint : IntegrableOn grad_f (Set.Iic v)) (hbot : Tendsto B_x atBot (𝓝 0)) :
    B_x v = - ∫ w in Set.Iic v, grad_f w := by
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto'
    (fun w hw ↦ by simpa only [Pi.neg_def, neg_neg] using (hderiv w hw).neg)
    hint (by simpa only [neg_zero] using hbot.neg)
  rw [sub_zero] at hftc; exact neg_eq_iff_eq_neg.mp hftc.symm

/-- Weak derivation of `eq:feq_mid` (`lines 244–249`) from `eq:chain` and `eq:scalar`. -/
theorem feq_mid_weak {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    {u u_t lap : Ω → ℝ} {grad_u : Ω → EuclideanSpace ℝ (Fin d)}
    {g : ℝ → EuclideanSpace ℝ (Fin d)} {B_x : ℝ → EuclideanSpace ℝ (Fin d)} {B_lap : ℝ → ℝ}
    {ε : ℝ} (hpde : ∀ᵐ ω ∂P, u_t ω + ⟪deriv g (u ω), grad_u ω⟫_ℝ = ε * lap ω)
    (hBx_law : ∀ ψ : ℝ → EuclideanSpace ℝ (Fin d), Continuous ψ → HasCompactSupport ψ →
      ∫ v, ⟪ψ v, B_x v⟫_ℝ = ∫ ω, ⟪ψ (u ω), grad_u ω⟫_ℝ ∂P)
    (hBlap_law : ∀ ψ : ℝ → ℝ, Continuous ψ → HasCompactSupport ψ →
      ∫ v, ψ v * B_lap v = ∫ ω, ψ (u ω) * lap ω ∂P)
    (hg : ContDiff ℝ 2 g) (hg''_cont : Continuous (deriv (deriv g)))
    (hBx_diff : Differentiable ℝ B_x) (hdBx_cont : Continuous (deriv B_x))
    (hBlap_diff : Differentiable ℝ B_lap) (hdBlap_cont : Continuous (deriv B_lap))
    {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ)
    (hint_g : Integrable (fun ω ↦ deriv φ (u ω) * ⟪deriv g (u ω), grad_u ω⟫_ℝ) P)
    (hint_lap : Integrable (fun ω ↦ deriv φ (u ω) * (ε * lap ω)) P) :
    ∫ ω, deriv φ (u ω) * u_t ω ∂P =
      ∫ v, φ v * (deriv (fun w ↦ ⟪deriv g w, B_x w⟫_ℝ) v - ε * deriv B_lap v) := by
  have hφ_cont := hφ_cd.continuous; have hφ'_cont := hφ_cd.continuous_deriv_one
  have h1 : ∫ ω, deriv φ (u ω) * u_t ω ∂P = (∫ ω, deriv φ (u ω) * (ε * lap ω) ∂P) -
      ∫ ω, deriv φ (u ω) * ⟪deriv g (u ω), grad_u ω⟫_ℝ ∂P := by
    have hpt : (fun ω ↦ deriv φ (u ω) * u_t ω) =ᵐ[P] fun ω ↦
        deriv φ (u ω) * (ε * lap ω) - deriv φ (u ω) * ⟪deriv g (u ω), grad_u ω⟫_ℝ :=
      hpde.mono fun ω hω ↦ by linear_combination deriv φ (u ω) * hω
    rw [integral_congr_ae hpt, integral_sub hint_lap hint_g]
  have h_lap : ∫ ω, deriv φ (u ω) * (ε * lap ω) ∂P = - ε * ∫ v, φ v * deriv B_lap v := by
    rw [show (fun ω ↦ deriv φ (u ω) * (ε * lap ω)) = fun ω ↦ ε * (deriv φ (u ω) * lap ω) from
      funext fun _ ↦ by ring, integral_const_mul, ← hBlap_law (deriv φ) hφ'_cont hφ_supp.deriv]
    have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun v _ ↦ (hφ_cd.differentiable one_ne_zero v).hasDerivAt)
      (fun v _ ↦ (hBlap_diff v).hasDerivAt)
      ((hφ_cont.mul hdBlap_cont).integrable_of_hasCompactSupport hφ_supp.mul_right)
      ((hφ'_cont.mul hBlap_diff.continuous).integrable_of_hasCompactSupport hφ_supp.deriv.mul_right)
      ((hφ_cont.mul hBlap_diff.continuous).integrable_of_hasCompactSupport hφ_supp.mul_right)
    rw [hibp]; ring
  have hg'_cd : ContDiff ℝ 1 (deriv g) :=
    (contDiff_succ_iff_deriv.mp (by simpa only [Nat.cast_one, one_add_one_eq_two] using hg)).2.2
  have hg'_diff := hg'_cd.differentiable one_ne_zero
  have hdGB_eq : deriv (fun w ↦ ⟪deriv g w, B_x w⟫_ℝ) = fun w ↦
      ⟪deriv g w, deriv B_x w⟫_ℝ + ⟪deriv (deriv g) w, B_x w⟫_ℝ := funext fun w ↦
    ((hg'_diff w).hasDerivAt.inner ℝ (hBx_diff w).hasDerivAt).deriv
  have hdGB_cont : Continuous (deriv (fun w ↦ ⟪deriv g w, B_x w⟫_ℝ)) :=
    hdGB_eq ▸ (hg'_cd.continuous.inner hdBx_cont).add (hg''_cont.inner hBx_diff.continuous)
  have h_g : ∫ ω, deriv φ (u ω) * ⟪deriv g (u ω), grad_u ω⟫_ℝ ∂P =
      - ∫ v, φ v * deriv (fun w ↦ ⟪deriv g w, B_x w⟫_ℝ) v := by
    rw [show (fun ω ↦ deriv φ (u ω) * ⟪deriv g (u ω), grad_u ω⟫_ℝ) =
      fun ω ↦ ⟪(fun v ↦ deriv φ v • deriv g v) (u ω), grad_u ω⟫_ℝ from
        funext fun _ ↦ (real_inner_smul_left _ _ _).symm,
      ← hBx_law (fun v ↦ deriv φ v • deriv g v) (hφ'_cont.smul hg'_cd.continuous)
        hφ_supp.deriv.smul_right]
    simp_rw [real_inner_smul_left]
    have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun v _ ↦ (hφ_cd.differentiable one_ne_zero v).hasDerivAt)
      (fun v _ ↦ (hg'_diff v).hasDerivAt.inner ℝ (hBx_diff v).hasDerivAt)
      ((hφ_cont.mul ((hg'_cd.continuous.inner hdBx_cont).add
        (hg''_cont.inner hBx_diff.continuous))).integrable_of_hasCompactSupport
        (μ := volume) hφ_supp.mul_right)
      ((hφ'_cont.mul (hg'_cd.continuous.inner hBx_diff.continuous)).integrable_of_hasCompactSupport
        (μ := volume) hφ_supp.deriv.mul_right)
      ((hφ_cont.mul (hg'_cd.continuous.inner hBx_diff.continuous)).integrable_of_hasCompactSupport
        (μ := volume) hφ_supp.mul_right)
    simp_rw [hdGB_eq]; linarith
  have hi1 : Integrable (fun v ↦ φ v * deriv (fun w ↦ ⟪deriv g w, B_x w⟫_ℝ) v) volume :=
    (hφ_cont.mul hdGB_cont).integrable_of_hasCompactSupport (μ := volume) hφ_supp.mul_right
  have hi2 : Integrable (fun v ↦ φ v * deriv B_lap v) volume :=
    (hφ_cont.mul hdBlap_cont).integrable_of_hasCompactSupport (μ := volume) hφ_supp.mul_right
  rw [h1, h_lap, h_g, show (fun v ↦ φ v * (deriv (fun w ↦ ⟪deriv g w, B_x w⟫_ℝ) v -
    ε * deriv B_lap v)) = fun v ↦ φ v * deriv (fun w ↦ ⟪deriv g w, B_x w⟫_ℝ) v -
      ε * (φ v * deriv B_lap v) from funext fun _ ↦ by ring,
    integral_sub hi1 (hi2.const_mul ε), integral_const_mul]; ring

/-- Scalar single-point PDF operator (`eq:f_eq`, line 159). -/
@[expose] def pdfConservationOp {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d))
    (m f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (v : ℝ) : ℝ :=
  deriv (fun s ↦ f s x v) t +
    deriv (fun w ↦ ⟪deriv g w, gradient (fun y ↦ ∫ vt in Set.Iic w, f t y vt) x⟫_ℝ) v +
    deriv (fun w ↦ m t x w * f t x w) v

lemma pdfConservationOp_def {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d))
    (m f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    pdfConservationOp g m f = fun t x v ↦ deriv (fun s ↦ f s x v) t +
      deriv (fun w ↦ ⟪deriv g w, gradient (fun y ↦ ∫ vt in Set.Iic w, f t y vt) x⟫_ℝ) v +
      deriv (fun w ↦ m t x w * f t x w) v := rfl

/-- Scalar single-point CDF operator (`eq:F_eq`, line 166). -/
@[expose] def cdfConservationOp {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d))
    (m F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (v : ℝ) : ℝ :=
  deriv (fun s ↦ F s x v) t + ⟪deriv g v, gradient (fun y ↦ F t y v) x⟫_ℝ +
    m t x v * deriv (fun w ↦ F t x w) v

lemma cdfConservationOp_def {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d))
    (m F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    cdfConservationOp g m F = fun t x v ↦ deriv (fun s ↦ F s x v) t +
      ⟪deriv g v, gradient (fun y ↦ F t y v) x⟫_ℝ + m t x v * deriv (fun w ↦ F t x w) v := rfl

private lemma hasDerivAt_integral_Iic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {h : ℝ → E} {w : ℝ} (hint : IntegrableOn h (Set.Iic (w + 1)))
    (hcont : ContinuousAt h w) : HasDerivAt (fun u ↦ ∫ vt in Set.Iic u, h vt) (h w) w := by
  have hev : (fun u ↦ ∫ vt in Set.Iic u, h vt) =ᶠ[𝓝 w]
      fun u ↦ (∫ vt in Set.Iic (w - 1), h vt) + ∫ vt in (w - 1)..u, h vt := by
    filter_upwards [Ioo_mem_nhds (sub_one_lt w) (lt_add_one w)] with u hu
    have hsplit : Set.Iic u = Set.Iic (w - 1) ∪ Set.Ioc (w - 1) u := by
      ext vt; simp only [mem_Iic, mem_union, mem_Ioc]; constructor
      · intro hvt; rcases le_or_gt vt (w - 1) with hle | hgt
        · exact Or.inl hle
        · exact Or.inr ⟨hgt, hvt⟩
      · rintro (hle | ⟨_, hle⟩) <;> linarith [hu.1]
    rw [hsplit, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        (hint.mono (Set.Iic_subset_Iic.mpr (by linarith)) le_rfl)
        (hint.mono (Ioc_subset_Iic_self.trans (Set.Iic_subset_Iic.mpr hu.2.le)) le_rfl),
      intervalIntegral.integral_of_le hu.1.le]
  have hint_ab : IntervalIntegrable h volume (w - 1) w := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_one_lt w).le]
    exact hint.mono (Ioc_subset_Iic_self.trans (Set.Iic_subset_Iic.mpr (by linarith))) le_rfl
  exact ((intervalIntegral.integral_hasDerivAt_right hint_ab ⟨Ioo (w - 1) (w + 1),
    Ioo_mem_nhds (sub_one_lt w) (lt_add_one w), (hint.mono (Set.Iic_subset_Iic.mpr le_rfl)
      le_rfl).aestronglyMeasurable.mono_measure (Measure.restrict_mono
        (Ioo_subset_Ioc_self.trans Ioc_subset_Iic_self) le_rfl)⟩ hcont).const_add
    _).congr_of_eventuallyEq hev

/-- Exact $v$-differentiation bridge between `cdfConservationOp` (`eq:F_eq`) and
`pdfConservationOp` (`eq:f_eq`). -/
theorem deriv_cdfConservationOp_eq_pdfConservationOp {d : ℕ}
    {g : ℝ → EuclideanSpace ℝ (Fin d)} {m f F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} {v : ℝ}
    (hF_eq : ∀ s y w, F s y w = ∫ vt in Set.Iic w, f s y vt)
    (hF_tv : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ F p.1 x p.2) (t, v))
    (hf_int_s : ∀ᶠ s in 𝓝 t, IntegrableOn (f s x) (Set.Iic (v + 1)))
    (hf_cont_s : ∀ᶠ s in 𝓝 t, ContinuousAt (f s x) v)
    (hf_int_v : IntegrableOn (f t x) (Set.Iic (v + 2)))
    (hf_cont_v : ∀ᶠ w in 𝓝 v, ContinuousAt (f t x) w)
    (hflux_diff : DifferentiableAt ℝ
      (fun w ↦ ⟪deriv g w, gradient (fun y ↦ ∫ vt in Set.Iic w, f t y vt) x⟫_ℝ) v)
    (hmf_diff : DifferentiableAt ℝ (fun w ↦ m t x w * f t x w) v) :
    deriv (fun w ↦ cdfConservationOp g m F t x w) v = pdfConservationOp g m f t x v := by
  have ht_swap : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ F q.2 x q.1) (v, t) :=
    hF_tv.comp (v, t) (contDiff_snd.prodMk contDiff_fst).contDiffAt
  have ht_diff : DifferentiableAt ℝ (fun w ↦ deriv (fun s ↦ F s x w) t) v :=
    ht_swap.differentiableAt_deriv_snd
  have hdt_eq : deriv (fun w ↦ deriv (fun s ↦ F s x w) t) v = deriv (fun s ↦ f s x v) t := by
    have hev_s : (fun s ↦ deriv (fun w ↦ F s x w) v) =ᶠ[𝓝 t] fun s ↦ f s x v := by
      filter_upwards [hf_int_s, hf_cont_s] with s hs_int hs_cont
      rw [show (fun w ↦ F s x w) = fun w ↦ ∫ vt in Set.Iic w, f s x vt from funext (hF_eq s x)]
      exact (hasDerivAt_integral_Iic hs_int hs_cont).deriv
    rw [← deriv_deriv_comm (g := fun p : ℝ × ℝ ↦ F p.1 x p.2) (by simpa using hF_tv),
      hev_s.deriv_eq]
  have hev_v : (fun w ↦ m t x w * deriv (fun u ↦ F t x u) w) =ᶠ[𝓝 v] fun w ↦ m t x w * f t x w := by
    filter_upwards [hf_cont_v, Ioo_mem_nhds (sub_one_lt v) (lt_add_one v)] with w hw_cont hw_Ioo
    rw [show (fun u ↦ F t x u) = fun u ↦ ∫ vt in Set.Iic u, f t x vt from funext (hF_eq t x),
      (hasDerivAt_integral_Iic (hf_int_v.mono (Set.Iic_subset_Iic.mpr (by linarith [hw_Ioo.2]))
        le_rfl) hw_cont).deriv]
  have hflux_eq : (fun w ↦ ⟪deriv g w, gradient (fun y ↦ F t y w) x⟫_ℝ) =
      fun w ↦ ⟪deriv g w, gradient (fun y ↦ ∫ vt in Set.Iic w, f t y vt) x⟫_ℝ := by
    ext w; simp_rw [hF_eq t _ w]
  have htot := ((ht_diff.hasDerivAt.add (hflux_eq ▸ hflux_diff).hasDerivAt).add
    (hmf_diff.congr_of_eventuallyEq hev_v).hasDerivAt).deriv
  have hfn : (fun w ↦ cdfConservationOp g m F t x w) =
      ((fun w ↦ deriv (fun s ↦ F s x w) t) +
        fun w ↦ ⟪deriv g w, gradient (fun y ↦ F t y w) x⟫_ℝ) +
        fun w ↦ m t x w * deriv (fun u ↦ F t x u) w := rfl
  rw [hfn, htot, hdt_eq, hev_v.deriv_eq, hflux_eq]; rfl

/-- Nonlocal convective flux in coordinate `i` (`eq:fN`, line 133). -/
@[expose] def multiConvFlux {d K : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d))
    (fK : (Fin K → EuclideanSpace ℝ (Fin d)) → (Fin K → ℝ) → ℝ)
    (i : Fin K) (x : Fin K → EuclideanSpace ℝ (Fin d)) (w : Fin K → ℝ) : ℝ :=
  ⟪deriv g (w i), gradient (fun y ↦ ∫ vt in Set.Iic (w i),
    fK (Function.update x i y) (Function.update w i vt)) (x i)⟫_ℝ

/-- Multi-point PDF statistical conservation law operator (`eq:fN`, line 133). -/
@[expose] def multiPdfConservationOp {d K : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d))
    (m : Fin K → ℝ → (Fin K → EuclideanSpace ℝ (Fin d)) → (Fin K → ℝ) → ℝ)
    (fK : ℝ → (Fin K → EuclideanSpace ℝ (Fin d)) → (Fin K → ℝ) → ℝ)
    (t : ℝ) (x : Fin K → EuclideanSpace ℝ (Fin d)) (v : Fin K → ℝ) : ℝ :=
  deriv (fun s ↦ fK s x v) t +
    ∑ i : Fin K, deriv (fun u ↦ multiConvFlux g (fK t) i x (Function.update v i u)) (v i) +
    ∑ i : Fin K,
      deriv (fun w ↦ m i t x (Function.update v i w) * fK t x (Function.update v i w)) (v i)

/-- Multi-point CDF statistical conservation law operator (`eq:FN_eq`, lines 148–153). -/
@[expose] def multiCdfConservationOp {d n : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d))
    (m : Fin (n + 1) → ℝ → (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) → (Fin (n + 1) → ℝ) → ℝ)
    (fK FK : ℝ → (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) → (Fin (n + 1) → ℝ) → ℝ)
    (t : ℝ) (x : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (v : Fin (n + 1) → ℝ) : ℝ :=
  deriv (fun s ↦ FK s x v) t +
    ∑ i : Fin (n + 1), ⟪deriv g (v i), gradient (fun y ↦ FK t (Function.update x i y) v) (x i)⟫_ℝ +
    ∑ i : Fin (n + 1), ∫ z in {z : Fin n → ℝ | ∀ j : Fin n, z j ≤ v (i.succAbove j)},
      m i t x (i.insertNth (v i) z) * fK t x (i.insertNth (v i) z)

private lemma setIntegral_box_Iic_deriv {n : ℕ} (v : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    (H : (Fin (n + 1) → ℝ) → ℝ)
    (hH_int : IntegrableOn (fun w ↦ deriv (fun u ↦ H (Function.update w i u)) (w i))
      {w | ∀ j, w j ≤ v j})
    (hH_ftc : ∀ᵐ z ∂(volume.restrict {z : Fin n → ℝ | ∀ j, z j ≤ v (i.succAbove j)}),
      (∀ s ∈ Set.Iic (v i), HasDerivAt (fun u ↦ H (i.insertNth u z))
        (deriv (fun u ↦ H (i.insertNth u z)) s) s) ∧
      IntegrableOn (fun s ↦ deriv (fun u ↦ H (i.insertNth u z)) s) (Set.Iic (v i)) ∧
      Tendsto (fun u ↦ H (i.insertNth u z)) atBot (𝓝 0)) :
    ∫ w in {w : Fin (n + 1) → ℝ | ∀ j, w j ≤ v j},
        deriv (fun u ↦ H (Function.update w i u)) (w i) =
      ∫ z in {z : Fin n → ℝ | ∀ j, z j ≤ v (i.succAbove j)}, H (i.insertNth (v i) z) := by
  let S : Set (Fin (n + 1) → ℝ) := {w | ∀ j, w j ≤ v j}
  let S' : Set (Fin n → ℝ) := {z | ∀ j, z j ≤ v (i.succAbove j)}
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  have hS : MeasurableSet S :=
    (MeasurableSet.univ_pi fun i : Fin (n + 1) ↦
      (measurableSet_Iic : MeasurableSet (Set.Iic (v i)))).congr
      (by ext x; simp [S, Pi.le_def])
  have hS' : MeasurableSet S' :=
    (MeasurableSet.univ_pi fun j : Fin n ↦
      (measurableSet_Iic : MeasurableSet (Set.Iic (v (i.succAbove j))))).congr
      (by ext x; simp [S', Pi.le_def])
  let g : (Fin (n + 1) → ℝ) → ℝ := fun w ↦ deriv (fun u ↦ H (Function.update w i u)) (w i)
  have heq : (fun p : ℝ × (Fin n → ℝ) ↦
      (Set.Iic (v i) ×ˢ S').indicator (fun q ↦ g (e.symm q)) p) =
      fun p ↦ S.indicator g (e.symm p) := by
    ext ⟨s, z⟩
    by_cases hs : (s, z) ∈ Set.Iic (v i) ×ˢ S'
    · have hs' : i.insertNth s z ∈ S := fun j ↦ by
        rcases eq_or_ne j i with rfl | hne
        · simpa using hs.1
        · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hne
          simpa using hs.2 m
      simp [hs, hs', e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    · have hs' : i.insertNth s z ∉ S := fun hm ↦ hs
        ⟨by simpa using hm i, fun m ↦ by simpa using hm (i.succAbove m)⟩
      simp [hs, hs', e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hint_e : Integrable (fun q : ℝ × (Fin n → ℝ) ↦ S.indicator g (e.symm q))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
      ((integrable_indicator_iff hS).mpr hH_int)
  have hint_e' : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
      (Set.Iic (v i) ×ˢ S').indicator (fun q ↦ g (e.symm q)) p) (volume.prod volume) := by
    rwa [heq]
  rw [← integral_indicator hS, ← hmp.symm.integral_comp' (S.indicator g), Measure.volume_eq_prod,
    ← heq, integral_prod_symm _ hint_e']
  have houter : (fun z : Fin n → ℝ ↦ ∫ s : ℝ, (Set.Iic (v i) ×ˢ S').indicator
      (fun q ↦ g (e.symm q)) (s, z)) =
      S'.indicator (fun z ↦ ∫ s in Set.Iic (v i), g (i.insertNth s z)) := by
    ext z; by_cases hz : z ∈ S'
    · rw [Set.indicator_of_mem hz, ← integral_indicator measurableSet_Iic]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      by_cases hs : s ∈ Set.Iic (v i) <;>
        simp [hs, hz, Set.mem_prod, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    · rw [Set.indicator_of_notMem hz, integral_eq_zero_of_ae (Eventually.of_forall fun s ↦ ?_)]
      simp [hz, Set.mem_prod]
  rw [houter, integral_indicator hS']
  refine setIntegral_congr_ae₀ hS'.nullMeasurableSet
    (((ae_restrict_iff' hS').mp hH_ftc).mono fun z hz hzS ↦ ?_)
  obtain ⟨hd, hi, hbot⟩ := hz hzS
  have hcongr : (fun s ↦ g (i.insertNth s z)) = fun s ↦ deriv (fun u ↦ H (i.insertNth u z)) s :=
    funext fun s ↦ by simp only [g, Fin.insertNth_apply_same, Fin.update_insertNth]
  rw [setIntegral_congr_ae measurableSet_Iic (Eventually.of_forall fun s _ ↦ congrFun hcongr s)]
  simpa [sub_zero] using integral_Iic_of_hasDerivAt_of_tendsto' hd hi hbot

/-- Multi-point integration bridge (`eq:fN` → `eq:FN_eq`, lines 145–153). -/
theorem integral_multiPdfConservationOp_eq_multiCdfConservationOp {d n : ℕ}
    {g : ℝ → EuclideanSpace ℝ (Fin d)}
    {m : Fin (n + 1) → ℝ → (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) → (Fin (n + 1) → ℝ) → ℝ}
    {fK FK : ℝ → (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) → (Fin (n + 1) → ℝ) → ℝ}
    {t : ℝ} {x : Fin (n + 1) → EuclideanSpace ℝ (Fin d)} {v : Fin (n + 1) → ℝ}
    (hdt : HasDerivAt (fun s ↦ FK s x v)
      (∫ w in {w : Fin (n + 1) → ℝ | ∀ j, w j ≤ v j}, deriv (fun s ↦ fK s x w) t) t)
    (hdt_int : IntegrableOn (fun w ↦ deriv (fun s ↦ fK s x w) t) {w | ∀ j, w j ≤ v j})
    (hconv_int : ∀ i : Fin (n + 1), IntegrableOn (fun w ↦
      deriv (fun u ↦ multiConvFlux g (fK t) i x (Function.update w i u)) (w i))
      {w | ∀ j, w j ≤ v j})
    (hconv_ftc : ∀ i : Fin (n + 1), ∀ᵐ z ∂(volume.restrict
        {z : Fin n → ℝ | ∀ j, z j ≤ v (i.succAbove j)}),
      (∀ s ∈ Set.Iic (v i), HasDerivAt (fun u ↦ multiConvFlux g (fK t) i x (i.insertNth u z))
        (deriv (fun u ↦ multiConvFlux g (fK t) i x (i.insertNth u z)) s) s) ∧
      IntegrableOn (fun s ↦ deriv (fun u ↦ multiConvFlux g (fK t) i x (i.insertNth u z)) s)
        (Set.Iic (v i)) ∧
      Tendsto (fun u ↦ multiConvFlux g (fK t) i x (i.insertNth u z)) atBot (𝓝 0))
    (hgrad_comm : ∀ i : Fin (n + 1), ∫ z in {z : Fin n → ℝ | ∀ j, z j ≤ v (i.succAbove j)},
      multiConvFlux g (fK t) i x (i.insertNth (v i) z) =
      ⟪deriv g (v i), gradient (fun y ↦ FK t (Function.update x i y) v) (x i)⟫_ℝ)
    (hdrift_int : ∀ i : Fin (n + 1), IntegrableOn (fun w ↦
      deriv (fun u ↦ m i t x (Function.update w i u) * fK t x (Function.update w i u)) (w i))
      {w | ∀ j, w j ≤ v j})
    (hdrift_ftc : ∀ i : Fin (n + 1), ∀ᵐ z ∂(volume.restrict
        {z : Fin n → ℝ | ∀ j, z j ≤ v (i.succAbove j)}),
      (∀ s ∈ Set.Iic (v i), HasDerivAt
        (fun u ↦ m i t x (i.insertNth u z) * fK t x (i.insertNth u z))
        (deriv (fun u ↦ m i t x (i.insertNth u z) * fK t x (i.insertNth u z)) s) s) ∧
      IntegrableOn
        (fun s ↦ deriv (fun u ↦ m i t x (i.insertNth u z) * fK t x (i.insertNth u z)) s)
        (Set.Iic (v i)) ∧
      Tendsto (fun u ↦ m i t x (i.insertNth u z) * fK t x (i.insertNth u z)) atBot (𝓝 0)) :
    ∫ w in {w : Fin (n + 1) → ℝ | ∀ j, w j ≤ v j}, multiPdfConservationOp g m fK t x w =
      multiCdfConservationOp g m fK FK t x v := by
  have h1 := integrable_finsetSum Finset.univ fun i _ ↦ hconv_int i
  have h2 := integrable_finsetSum Finset.univ fun i _ ↦ hdrift_int i
  have h12 : IntegrableOn (fun w ↦ deriv (fun s ↦ fK s x w) t +
      ∑ i : Fin (n + 1),
        deriv (fun u ↦ multiConvFlux g (fK t) i x (Function.update w i u)) (w i))
      {w | ∀ j, w j ≤ v j} := hdt_int.add h1
  simp_rw [multiPdfConservationOp, multiCdfConservationOp]
  rw [integral_add h12 h2, integral_add hdt_int h1, hdt.deriv,
    integral_finsetSum _ fun i _ ↦ hconv_int i, integral_finsetSum _ fun i _ ↦ hdrift_int i]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [setIntegral_box_Iic_deriv v i (fun w ↦ multiConvFlux g (fK t) i x w) _ _, hgrad_comm i]
    · refine IntegrableOn.congr_fun (hconv_int i) (fun w _ ↦ by simp)
        ((MeasurableSet.univ_pi fun j : Fin (n + 1) ↦
          (measurableSet_Iic : MeasurableSet (Set.Iic (v j)))).congr
          (by ext; simp [Pi.le_def]))
    · exact (hconv_ftc i).mono fun z hz ↦ by simpa [Fin.update_insertNth] using hz
  · exact Finset.sum_congr rfl fun i _ ↦
      setIntegral_box_Iic_deriv v i (fun w ↦ m i t x w * fK t x w) (hdrift_int i) (hdrift_ftc i)

end ConservationLaws

end Papers.arxiv_2509_05039
end

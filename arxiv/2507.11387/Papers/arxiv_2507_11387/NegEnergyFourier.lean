module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Giovanni Brigati, Paolo
   Giudici, Giuseppe Toscani, "From Kinetic Theory to AI: a Rediscovery of High-Dimensional
   Divergences and Their Properties", arXiv:2507.11387 (v1), https://arxiv.org/abs/2507.11387v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11387.Desiderata
public import Papers.arxiv_2507_11387.Divergences

import Mathlib.Analysis.LConvolution
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2507_11387.KernelSchwinger
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Integral.RieszPotential

/-!
# Negative-Power Energy Distances and Fourier Representation

Formalization of Section 7.1.1 (Negative Power Energy Distances) and the negative-index case
`-n < α < 0` of the convolution sub-additivity theorem of Auricchio, Brigati, Giudici, and
Toscani, `"From Kinetic Theory to AI: a Rediscovery of High-Dimensional Divergences and Their
Properties"` (`arXiv:2507.11387v1`), under standard Lean axioms.

## Main declarations

- Section 1 (`L^p` density domain): `negEnergyExponent`, `HasDensityInLp`,
  `HasDensityInLp.ac_volume`, `HasDensityInLp.noAtoms`, `HasDensityInLp.memLp_one`,
  `HasDensityInLp.probScale`, `HasDensityInLp.probConv`.
- Section 2 (HLS well-definedness & constant): `energyCrossLIntegral_neg_lt_top`,
  `integrable_norm_sub_rpow_neg`, `negEnergyFourierConst`, `negEnergyFourierConst_pos`.
- Section 3 (Energy–Fourier representation): `fourierSqEDist_lt_top_of_hasDensityInLp`,
  `rawEnergyQuadForm_neg_eq_fourier`, `rawEnergyQuadForm_neg_nonneg`, `energyDiv_neg_eq_fourier`.
- Section 4 (Desiderata & non-vacuity): `isDivMetricOn_energyDiv_neg`, `energyDiv_neg_probScale`,
  `fourierDiv_probConv_le`, `energyDiv_neg_probConv_le`, `isConvSubadditiveOn_energyDiv_neg`,
  `stdGaussianProb_hasDensityInLp`, `stdGaussianProb_energyDiv_neg_pos`.

## Source correspondence

- Negative-power energy form (`eq:negative_power`, `L2038–2041`) and well-definedness /
  Fourier representation (`L2066`, `eq:fourier_negative_energy` at `L2073–2074`): formalized for
  `0 < β < n` (`α = -β`) in `energyCrossLIntegral_neg_lt_top`, `integrable_norm_sub_rpow_neg`,
  `rawEnergyQuadForm_neg_eq_fourier`, and `energyDiv_neg_eq_fourier`. Following the
  Hardy–Littlewood–Sobolev proof (`L2079`), the repaired domain is
  `HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β))` with
  `negEnergyExponent n β = 2 * n / (2 * n - β)`, and `negEnergyFourierConst` includes the
  missing `(2π)^(-n)` Parseval factor (`L2091`).
- Metricity (`L2098`), scaling, and negative-index convolution sub-additivity (`L2207`):
  formalized on the `L^p(ℝⁿ)` density domain in `isDivMetricOn_energyDiv_neg`,
  `energyDiv_neg_probScale`, `energyDiv_neg_probConv_le`, and `isConvSubadditiveOn_energyDiv_neg`,
  with non-vacuity witnessed by `stdGaussianProb_hasDensityInLp` and
  `stdGaussianProb_energyDiv_neg_pos`.

## Formalization notes

Repaired statements are formalized here; genuine-carrier counterexamples to the source's
finite-moment domain (`L2069`) and unscaled Fourier identity (`eq:fourier_negative_energy`,
`L2074`) live in `Counterexamples.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology BigOperators ComplexConjugate

namespace Papers.arxiv_2507_11387

/-! ### Section 1: `L^p` Lebesgue Density Domain and Stability Properties -/

section DensityDomain

/-- Critical Hardy–Littlewood–Sobolev exponent `p = 2n / (2n - β)` for `0 < β < n`. -/
def negEnergyExponent (n : ℕ) (β : ℝ) : ℝ := 2 * (n : ℝ) / (2 * (n : ℝ) - β)

/-- Definitional equation for `negEnergyExponent`. -/
theorem negEnergyExponent_def (n : ℕ) (β : ℝ) :
    negEnergyExponent n β = 2 * (n : ℝ) / (2 * (n : ℝ) - β) := by rfl

/-- For `0 < β < n`, the critical HLS exponent `negEnergyExponent n β` exceeds `1`. -/
theorem one_lt_negEnergyExponent {n : ℕ} {β : ℝ} (hβ0 : 0 < β) (hβn : β < n) :
    1 < negEnergyExponent n β := by
  have hn : (0 : ℝ) < n := hβ0.trans hβn
  rw [negEnergyExponent_def, one_lt_div (by linarith)]
  linarith

/-- For `0 ≤ β < n`, the critical HLS exponent `negEnergyExponent n β` is less than `2`. -/
theorem negEnergyExponent_lt_two {n : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (hβn : β < n) :
    negEnergyExponent n β < 2 := by
  have hn : (0 : ℝ) < n := hβ0.trans_lt hβn
  rw [negEnergyExponent_def, div_lt_iff₀ (by linarith)]
  linarith

/-- Hölder conjugacy of `negEnergyExponent n β` and `2n / β` for `0 < β < n`. -/
theorem holderConjugate_negEnergyExponent {n : ℕ} {β : ℝ} (hβ0 : 0 < β) (hβn : β < n) :
    (negEnergyExponent n β).HolderConjugate (2 * (n : ℝ) / β) := by
  have hn : (0 : ℝ) < n := hβ0.trans hβn
  rw [Real.holderConjugate_iff]
  refine ⟨one_lt_negEnergyExponent hβ0 hβn, ?_⟩
  rw [negEnergyExponent_def]
  field_simp
  ring

/-- Predicate stating that `μ : ProbMeasure n` admits a nonnegative Lebesgue density in
`L^p(ℝⁿ)`. -/
def HasDensityInLp {n : ℕ} (p : ℝ≥0∞) (μ : ProbMeasure n) : Prop :=
  ∃ f : EuclidVec n → ℝ,
    (∀ᵐ x ∂volume, 0 ≤ f x) ∧
    (μ : Measure (EuclidVec n)) = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
    MemLp f p volume

/-- Definitional equation for `HasDensityInLp`. -/
theorem hasDensityInLp_def {n : ℕ} (p : ℝ≥0∞) (μ : ProbMeasure n) :
    HasDensityInLp p μ = (∃ f : EuclidVec n → ℝ, (∀ᵐ x ∂volume, 0 ≤ f x) ∧
      (μ : Measure (EuclidVec n)) = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
      MemLp f p volume) := by rfl

/-- Equivalence characterizing `HasDensityInLp p μ` via a nonnegative `L^p` Lebesgue density. -/
@[grind =]
theorem hasDensityInLp_iff {n : ℕ} {p : ℝ≥0∞} {μ : ProbMeasure n} :
    HasDensityInLp p μ ↔ ∃ f : EuclidVec n → ℝ, (∀ᵐ x ∂volume, 0 ≤ f x) ∧
      (μ : Measure (EuclidVec n)) = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
      MemLp f p volume := by exact Iff.rfl

/-- Any probability measure in `HasDensityInLp p` is absolutely continuous w.r.t. `volume`. -/
theorem HasDensityInLp.ac_volume {n : ℕ} {p : ℝ≥0∞} {μ : ProbMeasure n}
    (hμ : HasDensityInLp p μ) : (μ : Measure (EuclidVec n)) ≪ volume := by
  obtain ⟨f, _, hdens, _⟩ := hμ
  rw [hdens]
  exact withDensity_absolutelyContinuous _ _

/-- For `n ≥ 1`, any probability measure in `HasDensityInLp p` is atomless. -/
theorem HasDensityInLp.noAtoms {n : ℕ} [NeZero n] {p : ℝ≥0∞} {μ : ProbMeasure n}
    (hμ : HasDensityInLp p μ) : NullSingletonClass (μ : Measure (EuclidVec n)) := by
  have _ : Nontrivial (EuclidVec n) :=
    Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; exact NeZero.pos n)
  exact ⟨fun x ↦ hμ.ac_volume (measure_singleton x)⟩

/-- Every probability measure in `HasDensityInLp p` also has an `L¹` Lebesgue density. -/
theorem HasDensityInLp.memLp_one {n : ℕ} {p : ℝ≥0∞} {μ : ProbMeasure n}
    (hμ : HasDensityInLp p μ) : HasDensityInLp 1 μ := by
  obtain ⟨f, hf_nn, hdens, hf_mem⟩ := hμ
  refine ⟨f, hf_nn, hdens, memLp_one_iff_integrable.mpr ?_⟩
  have hint : ∫⁻ x, ENNReal.ofReal (f x) ∂volume ≠ ∞ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hdens, measure_univ]
    exact ENNReal.one_ne_top
  exact (lintegral_ofReal_ne_top_iff_integrable hf_mem.aestronglyMeasurable hf_nn).mp hint

/-- Nonzero scalar dilation `probScale c` preserves `HasDensityInLp p`. -/
theorem HasDensityInLp.probScale {n : ℕ} {p : ℝ≥0∞} {c : ℝ} (hc : c ≠ 0)
    {μ : ProbMeasure n} (hμ : HasDensityInLp p μ) : HasDensityInLp p (probScale c μ) := by
  obtain ⟨f, hf_nn, hdens, hf_mem⟩ := hμ
  let f₀ : EuclidVec n → ℝ := hf_mem.aestronglyMeasurable.mk f
  have hf_eq : f =ᵐ[volume] f₀ := hf_mem.aestronglyMeasurable.ae_eq_mk
  have hf₀_meas : Measurable f₀ := hf_mem.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf₀_mem : MemLp f₀ p volume := (memLp_congr_ae hf_eq).mp hf_mem
  have hf₀_nn : ∀ᵐ x ∂volume, 0 ≤ f₀ x := by
    filter_upwards [hf_nn, hf_eq] with x hx hxeq
    rwa [← hxeq]
  have hμ_eq : (μ : Measure (EuclidVec n)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (f₀ x)) := by
    rw [hdens]
    exact withDensity_congr_ae (hf_eq.mono fun x hx ↦ by dsimp only; rw [hx])
  let α : ℝ := |(c ^ n)⁻¹|
  let g : EuclidVec n → ℝ := fun y ↦ α * f₀ (c⁻¹ • y)
  have hα_nn : 0 ≤ α := abs_nonneg _
  have hmap_inv : Measure.map (c⁻¹ • ·) (volume : Measure (EuclidVec n)) =
      ENNReal.ofReal |((c⁻¹) ^ n)⁻¹| • volume := by
    simpa [finrank_euclideanSpace_fin] using
      Measure.map_addHaar_smul (volume : Measure (EuclidVec n)) (inv_ne_zero hc)
  have hr_ne : ENNReal.ofReal |((c⁻¹) ^ n)⁻¹| ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero (pow_ne_zero n (inv_ne_zero hc))))).ne'
  have hf_map_mem : MemLp f₀ p (Measure.map (c⁻¹ • ·) (volume : Measure (EuclidVec n))) := by
    rw [hmap_inv]
    exact hf₀_mem.smul_measure ENNReal.ofReal_ne_top
  have hg_mem : MemLp g p volume := by
    have hcomp : MemLp (f₀ ∘ (c⁻¹ • ·)) p volume :=
      (memLp_map_measure_iff hf_map_mem.aestronglyMeasurable
        (continuous_const_smul c⁻¹).measurable.aemeasurable).mp hf_map_mem
    exact hcomp.const_mul α
  have hg_nn : ∀ᵐ y ∂volume, 0 ≤ g y := by
    have hae_map : ∀ᵐ x ∂(Measure.map (c⁻¹ • ·) (volume : Measure (EuclidVec n))), 0 ≤ f₀ x := by
      rw [ae_iff, hmap_inv, smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hr_ne, ← ae_iff]
      exact hf₀_nn
    rw [ae_map_iff (continuous_const_smul c⁻¹).measurable.aemeasurable
      (measurableSet_le measurable_const hf₀_meas)] at hae_map
    filter_upwards [hae_map] with y hy
    exact mul_nonneg hα_nn hy
  refine ⟨g, hg_nn, ?_, hg_mem⟩
  have hf₀_ae : AEMeasurable (fun x ↦ ENNReal.ofReal (f₀ x)) volume :=
    (ENNReal.measurable_ofReal.comp hf₀_meas).aemeasurable
  have hg_ae : AEMeasurable (fun y ↦ ENNReal.ofReal (g y)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hg_mem.aestronglyMeasurable.aemeasurable
  refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
  have hφc_ae : AEMeasurable (fun x : EuclidVec n ↦ φ (c • x)) volume :=
    (hφ.comp (continuous_const_smul c).measurable).aemeasurable
  rw [probScale_toMeasure, hμ_eq, lintegral_map hφ (continuous_const_smul c).measurable,
    lintegral_withDensity_eq_lintegral_mul₀ hf₀_ae hφc_ae,
    lintegral_withDensity_eq_lintegral_mul₀ hg_ae hφ.aemeasurable]
  dsimp only [Pi.mul_apply]
  have hcomp_smul := Measure.lintegral_comp_smul (volume : Measure (EuclidVec n))
    (fun y ↦ ENNReal.ofReal (f₀ (c⁻¹ • y)) * φ y) hc
  rw [finrank_euclideanSpace_fin] at hcomp_smul
  have hL : (∫⁻ x, ENNReal.ofReal (f₀ x) * φ (c • x) ∂volume) =
      ∫⁻ x, ENNReal.ofReal (f₀ (c⁻¹ • (c • x))) * φ (c • x) ∂volume :=
    lintegral_congr fun x ↦ by simp [smul_smul, inv_mul_cancel₀ hc]
  rw [hL, hcomp_smul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y ↦ ?_
  dsimp only [g]
  rw [ENNReal.ofReal_mul hα_nn, mul_assoc]

private lemma measurePreserving_neg_add {n : ℕ} (x : EuclidVec n) :
    MeasurePreserving (fun y : EuclidVec n ↦ -y + x) volume volume := by
  have hmap_neg : Measure.map ((-1 : ℝ) • ·) (volume : Measure (EuclidVec n)) = volume := by
    rw [Measure.map_addHaar_smul volume (by norm_num : (-1 : ℝ) ≠ 0)]
    simp [abs_inv, abs_pow]
  have hmp1 : MeasurePreserving (fun y : EuclidVec n ↦ (-1 : ℝ) • y) volume volume :=
    ⟨(continuous_const_smul (-1 : ℝ)).measurable, hmap_neg⟩
  have hmp2 : MeasurePreserving (fun y : EuclidVec n ↦ x + y) volume volume :=
    ⟨(continuous_const.add continuous_id).measurable, map_add_left_eq_self volume x⟩
  simpa [add_comm, Function.comp_def] using hmp2.comp hmp1

/-- For `1 ≤ p`, convolution `probConv` preserves `HasDensityInLp p`. -/
theorem HasDensityInLp.probConv {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {μ ν : ProbMeasure n} (hμ : HasDensityInLp p μ) (hν : HasDensityInLp p ν) :
    HasDensityInLp p (probConv μ ν) := by
  obtain ⟨f, _, hμ_dens, hf_mem⟩ := hμ.memLp_one
  obtain ⟨g, _, hν_dens, hg_mem⟩ := hν
  let f₀ : EuclidVec n → ℝ := hf_mem.aestronglyMeasurable.mk f
  let g₀ : EuclidVec n → ℝ := hg_mem.aestronglyMeasurable.mk g
  have hf_eq : f =ᵐ[volume] f₀ := hf_mem.aestronglyMeasurable.ae_eq_mk
  have hg_eq : g =ᵐ[volume] g₀ := hg_mem.aestronglyMeasurable.ae_eq_mk
  have hf₀_meas : Measurable f₀ := hf_mem.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg₀_meas : Measurable g₀ := hg_mem.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg₀_mem : MemLp g₀ p volume := (memLp_congr_ae hg_eq).mp hg_mem
  let F : EuclidVec n → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f₀ x)
  let G : EuclidVec n → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (g₀ x)
  have hF_meas : Measurable F := ENNReal.measurable_ofReal.comp hf₀_meas
  have hG_meas : Measurable G := ENNReal.measurable_ofReal.comp hg₀_meas
  have hμ_eq : (μ : Measure (EuclidVec n)) = volume.withDensity F := by
    rw [hμ_dens]
    exact withDensity_congr_ae (hf_eq.mono fun x hx ↦ by dsimp only [F]; rw [hx])
  have hν_eq : (ν : Measure (EuclidVec n)) = volume.withDensity G := by
    rw [hν_dens]
    exact withDensity_congr_ae (hg_eq.mono fun x hx ↦ by dsimp only [G]; rw [hx])
  let H : EuclidVec n → ℝ≥0∞ := F ⋆ₗ[volume] G
  have hH_meas : Measurable H := measurable_lconvolution volume hF_meas hG_meas
  have hconv_dens : (μ : Measure (EuclidVec n)) ∗ (ν : Measure (EuclidVec n)) =
      volume.withDensity H := by
    rw [hμ_eq, hν_eq]
    exact conv_withDensity_eq_mlconvolution₀ hF_meas.aemeasurable hG_meas.aemeasurable
  have hF_int : ∫⁻ y, F y ∂volume = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hμ_eq, measure_univ]
  have hH_int : ∫⁻ x, H x ∂volume = 1 := by
    have hprob : ((μ : Measure (EuclidVec n)) ∗ (ν : Measure (EuclidVec n))) Set.univ = 1 :=
      measure_univ
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hconv_dens, hprob]
  have hH_lt : ∀ᵐ x ∂volume, H x < ∞ :=
    ae_lt_top hH_meas (by rw [hH_int]; exact ENNReal.one_ne_top)
  let h : EuclidVec n → ℝ := fun x ↦ (H x).toReal
  have hh_meas : Measurable h := ENNReal.measurable_toReal.comp hH_meas
  have hh_nn : ∀ᵐ x ∂volume, 0 ≤ h x := .of_forall fun _ ↦ ENNReal.toReal_nonneg
  have hh_dens : (Papers.arxiv_2507_11387.probConv μ ν : Measure (EuclidVec n)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (h x)) := by
    rw [probConv_toMeasure, hconv_dens]
    exact (withDensity_congr_ae (ofReal_toReal_ae_eq hH_lt)).symm
  refine ⟨h, hh_nn, hh_dens, ?_⟩
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · have hG_ess : ∀ᵐ z ∂volume, G z ≤ eLpNormEssSup g₀ volume := by
      filter_upwards [ae_le_eLpNormEssSup (f := g₀) (μ := volume)] with z hz
      exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans
        (by rwa [← Real.eNorm_eq_ofReal_abs])
    refine memLp_top_of_bound_eNorm hh_meas.aestronglyMeasurable
      (eLpNormEssSup g₀ volume).toNNReal (.of_forall fun x ↦ ?_)
    have hG_shift : ∀ᵐ y ∂volume, G (-y + x) ≤ eLpNormEssSup g₀ volume :=
      (measurePreserving_neg_add x).quasiMeasurePreserving.ae hG_ess
    have hH_le : H x ≤ eLpNormEssSup g₀ volume := by
      calc H x = ∫⁻ y, F y * G (-y + x) ∂volume := lconvolution_def
        _ ≤ ∫⁻ y, F y * eLpNormEssSup g₀ volume ∂volume :=
          lintegral_mono_ae (hG_shift.mono fun y hy ↦ mul_le_mul' le_rfl hy)
        _ = (∫⁻ y, F y ∂volume) * eLpNormEssSup g₀ volume := lintegral_mul_const _ hF_meas
        _ = eLpNormEssSup g₀ volume := by rw [hF_int, one_mul]
    have hg_ess_lt : eLpNormEssSup g₀ volume < ∞ := by
      rw [← eLpNorm_exponent_top hg₀_mem.aestronglyMeasurable]
      exact hg₀_mem.eLpNorm_lt_top
    have he := ENNReal.coe_toNNReal hg_ess_lt.ne
    rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg, he]
    exact ENNReal.ofReal_toReal_le.trans hH_le
  · have hp₀ : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
    have hh_fin : eLpNorm h p volume < ∞ := by
      rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (zero_lt_one.trans_le hp).ne' hp_top
        hh_meas.aestronglyMeasurable]
      have hh_le_H : ∀ x, ‖h x‖ₑ ^ p.toReal ≤ H x ^ p.toReal := fun x ↦ by
        rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp₀.le
      refine (lintegral_mono hh_le_H).trans_lt ?_
      rcases eq_or_lt_of_le hp with rfl | hp1
      · simp only [ENNReal.toReal_one, ENNReal.rpow_one, hH_int, ENNReal.one_lt_top]
      · have hp_gt1 : 1 < p.toReal := by
          simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp1
        let q₀ : ℝ := p.toReal.conjExponent
        have hconj : p.toReal.HolderConjugate q₀ := Real.HolderConjugate.conjExponent hp_gt1
        have hq₀_pos : 0 < q₀ := hconj.symm.pos
        have hH_pow (x : EuclidVec n) :
            H x ^ p.toReal ≤ ∫⁻ y, F y * G (-y + x) ^ p.toReal ∂volume := by
          let u : EuclidVec n → ℝ≥0∞ := fun y ↦ F y ^ (1 / q₀)
          let v : EuclidVec n → ℝ≥0∞ := fun y ↦ F y ^ (1 / p.toReal) * G (-y + x)
          have hu_meas : AEMeasurable u volume := (hF_meas.pow_const _).aemeasurable
          have hv_meas : AEMeasurable v volume :=
            ((hF_meas.pow_const _).mul
              (hG_meas.comp (continuous_neg.add continuous_const).measurable)).aemeasurable
          have huv (y : EuclidVec n) : F y * G (-y + x) = u y * v y := by
            dsimp only [u, v]
            rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _
                (one_div_nonneg.mpr hq₀_pos.le) (one_div_nonneg.mpr hp₀.le),
              one_div, one_div, hconj.symm.inv_add_inv_eq_one, ENNReal.rpow_one]
          have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj.symm hu_meas hv_meas
          have hu_norm : (∫⁻ y, u y ^ q₀ ∂volume) ^ (1 / q₀) = 1 := by
            have huq : (fun y ↦ u y ^ q₀) = F := funext fun y ↦ by
              dsimp only [u]
              rw [← ENNReal.rpow_mul, one_div_mul_cancel hq₀_pos.ne', ENNReal.rpow_one]
            rw [huq, hF_int, ENNReal.one_rpow]
          have hv_norm : (fun y ↦ v y ^ p.toReal) = fun y ↦ F y * G (-y + x) ^ p.toReal :=
            funext fun y ↦ by
              dsimp only [v]
              rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, ← ENNReal.rpow_mul,
                one_div_mul_cancel hp₀.ne', ENNReal.rpow_one]
          have hH_le_rpow :
              H x ≤ (∫⁻ y, F y * G (-y + x) ^ p.toReal ∂volume) ^ (1 / p.toReal) := by
            calc H x = ∫⁻ y, u y * v y ∂volume := by
                  dsimp only [H]; rw [lconvolution_def]; exact lintegral_congr huv
              _ ≤ (∫⁻ y, u y ^ q₀ ∂volume) ^ (1 / q₀) *
                    (∫⁻ y, v y ^ p.toReal ∂volume) ^ (1 / p.toReal) := hholder
              _ = (∫⁻ y, F y * G (-y + x) ^ p.toReal ∂volume) ^ (1 / p.toReal) := by
                  rw [hu_norm, one_mul, hv_norm]
          calc H x ^ p.toReal
              ≤ ((∫⁻ y, F y * G (-y + x) ^ p.toReal ∂volume) ^ (1 / p.toReal)) ^ p.toReal :=
                ENNReal.rpow_le_rpow hH_le_rpow hp₀.le
            _ = ∫⁻ y, F y * G (-y + x) ^ p.toReal ∂volume := by
                rw [← ENNReal.rpow_mul, one_div_mul_cancel hp₀.ne', ENNReal.rpow_one]
        have hswap_meas : AEMeasurable
            (Function.uncurry fun x y : EuclidVec n ↦ F y * G (-y + x) ^ p.toReal)
            (volume.prod volume) := by
          refine ((hF_meas.comp measurable_snd).mul ?_).aemeasurable
          exact ((hG_meas.comp (measurable_snd.neg.add measurable_fst)).pow_const _ )
        calc ∫⁻ x, H x ^ p.toReal ∂volume
            ≤ ∫⁻ x, ∫⁻ y, F y * G (-y + x) ^ p.toReal ∂volume ∂volume := lintegral_mono hH_pow
          _ = ∫⁻ y, ∫⁻ x, F y * G (-y + x) ^ p.toReal ∂volume ∂volume :=
              lintegral_lintegral_swap hswap_meas
          _ = ∫⁻ y, F y * ∫⁻ x, G (-y + x) ^ p.toReal ∂volume ∂volume :=
              lintegral_congr fun y ↦ lintegral_const_mul _ (by fun_prop)
          _ = ∫⁻ y, F y * ∫⁻ z, G z ^ p.toReal ∂volume ∂volume :=
              lintegral_congr fun y ↦ by
                rw [lintegral_add_left_eq_self (fun z ↦ G z ^ p.toReal) (-y)]
          _ = (∫⁻ y, F y ∂volume) * ∫⁻ z, G z ^ p.toReal ∂volume :=
              lintegral_mul_const _ hF_meas
          _ = ∫⁻ z, G z ^ p.toReal ∂volume := by rw [hF_int, one_mul]
          _ ≤ ∫⁻ z, ‖g₀ z‖ₑ ^ p.toReal ∂volume :=
              lintegral_mono fun z ↦ ENNReal.rpow_le_rpow
                ((ENNReal.ofReal_le_ofReal (le_abs_self _)).trans
                  (by simp [Real.eNorm_eq_ofReal_abs])) hp₀.le
          _ < ∞ :=
              (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (zero_lt_one.trans_le hp).ne'
                hp_top hg₀_mem.aestronglyMeasurable).mp hg₀_mem.eLpNorm_lt_top
    exact hh_fin

end DensityDomain

/-! ### Section 2: Hardy–Littlewood–Sobolev Well-Definedness and Fourier Constant -/

section WellDefinedness

/-- Fourier representation constant `Γ((n-β)/2) / (π^(n/2) * 2^β * Γ(β/2))` for the
negative-power energy divergence `ℰ_{-β}² = C * ℱ_{n-β}²`. -/
def negEnergyFourierConst (n : ℕ) (β : ℝ) : ℝ :=
  Real.Gamma (((n : ℝ) - β) / 2) /
    (Real.pi ^ ((n : ℝ) / 2) * (2 : ℝ) ^ β * Real.Gamma (β / 2))

/-- Definitional equation for `negEnergyFourierConst`. -/
theorem negEnergyFourierConst_def (n : ℕ) (β : ℝ) :
    negEnergyFourierConst n β =
      Real.Gamma (((n : ℝ) - β) / 2) /
        (Real.pi ^ ((n : ℝ) / 2) * (2 : ℝ) ^ β * Real.Gamma (β / 2)) := by rfl

/-- Positivity of `negEnergyFourierConst n β` for `0 < β < n`. -/
theorem negEnergyFourierConst_pos {n : ℕ} {β : ℝ} (hβ0 : 0 < β) (hβn : β < n) :
    0 < negEnergyFourierConst n β := by
  rw [negEnergyFourierConst_def]
  have h1 : 0 < Real.Gamma (((n : ℝ) - β) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma (β / 2) := Real.Gamma_pos_of_pos (half_pos hβ0)
  have h3 : 0 < Real.pi ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have h4 : 0 < (2 : ℝ) ^ β := Real.rpow_pos_of_pos zero_lt_two _
  positivity

/-- For `0 < β < n` and `L^p` densities with `p = 2n / (2n - β)`, cross energy is finite. -/
theorem energyCrossLIntegral_neg_lt_top {n : ℕ} [NeZero n] {β : ℝ} (hβ0 : 0 < β)
    (hβn : β < n) {μ ν : ProbMeasure n}
    (hμ : HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) μ)
    (hν : HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) ν) :
    energyCrossLIntegral (-β) μ ν < ⊤ := by
  obtain ⟨f, _, hμ_dens, hf_mem⟩ := hμ
  obtain ⟨g, _, hν_dens, hg_mem⟩ := hν
  let f₀ : EuclidVec n → ℝ := hf_mem.aestronglyMeasurable.mk f
  let g₀ : EuclidVec n → ℝ := hg_mem.aestronglyMeasurable.mk g
  have hf_eq : f =ᵐ[volume] f₀ := hf_mem.aestronglyMeasurable.ae_eq_mk
  have hg_eq : g =ᵐ[volume] g₀ := hg_mem.aestronglyMeasurable.ae_eq_mk
  have hf₀_meas : Measurable f₀ := hf_mem.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg₀_meas : Measurable g₀ := hg_mem.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf₀_mem : MemLp f₀ (ENNReal.ofReal (negEnergyExponent n β)) volume :=
    (memLp_congr_ae hf_eq).mp hf_mem
  have hg₀_mem : MemLp g₀ (ENNReal.ofReal (negEnergyExponent n β)) volume :=
    (memLp_congr_ae hg_eq).mp hg_mem
  let F : EuclidVec n → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f₀ x)
  let G : EuclidVec n → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (g₀ y)
  have hF_meas : Measurable F := ENNReal.measurable_ofReal.comp hf₀_meas
  have hG_meas : Measurable G := ENNReal.measurable_ofReal.comp hg₀_meas
  have hμ_eq : (μ : Measure (EuclidVec n)) = volume.withDensity F := by
    rw [hμ_dens]
    exact withDensity_congr_ae (hf_eq.mono fun x hx ↦ by dsimp only [F]; rw [hx])
  have hν_eq : (ν : Measure (EuclidVec n)) = volume.withDensity G := by
    rw [hν_dens]
    exact withDensity_congr_ae (hg_eq.mono fun y hy ↦ by dsimp only [G]; rw [hy])
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let p₀ : ℝ≥0 :=
    ⟨negEnergyExponent n β, (zero_lt_one.trans (one_lt_negEnergyExponent hβ0 hβn)).le⟩
  let q₀ : ℝ≥0 := ⟨2 * (n : ℝ) / β, by positivity⟩
  have hp₀_coe : (p₀ : ℝ≥0∞) = ENNReal.ofReal (negEnergyExponent n β) :=
    (ENNReal.ofReal_eq_coe_nnreal _).symm
  have hp₀_val : (p₀ : ℝ) = negEnergyExponent n β := rfl
  have hq₀_val : (q₀ : ℝ) = 2 * (n : ℝ) / β := rfl
  have hp₀_gt1 : (1 : ℝ≥0) < p₀ := by exact_mod_cast one_lt_negEnergyExponent hβ0 hβn
  have hpq_conj : (p₀ : ℝ).HolderConjugate (q₀ : ℝ) :=
    holderConjugate_negEnergyExponent hβ0 hβn
  have hpq_hls : (q₀ : ℝ)⁻¹ = (p₀ : ℝ)⁻¹ - ((n : ℝ) - β) / Module.finrank ℝ (EuclidVec n) := by
    rw [finrank_euclideanSpace_fin, hp₀_val, hq₀_val, negEnergyExponent_def]
    field_simp
    ring
  obtain ⟨C, hC⟩ := TauCeti.exists_eLpNorm_rieszPotential_le (F := ℝ)
    (volume : Measure (EuclidVec n)) (α := (n : ℝ) - β) (sub_pos.mpr hβn) hp₀_gt1 hpq_hls
  have hk_meas : Measurable (fun z : EuclidVec n × EuclidVec n ↦ ‖z.1 - z.2‖ₑ ^ (-β)) := by
    fun_prop
  have hcross_eq : energyCrossLIntegral (-β) μ ν =
      ∫⁻ x, F x * ∫⁻ y, ‖x - y‖ₑ ^ (-β) * G y ∂volume ∂volume := by
    have hFG_meas : Measurable (fun z : EuclidVec n × EuclidVec n ↦ F z.1 * G z.2) :=
      (hF_meas.comp measurable_fst).mul (hG_meas.comp measurable_snd)
    rw [energyCrossLIntegral_def, hμ_eq, hν_eq, prod_withDensity hF_meas hG_meas,
      lintegral_withDensity_eq_lintegral_mul (volume.prod volume) hFG_meas hk_meas,
      lintegral_prod _ (by fun_prop)]
    refine lintegral_congr fun x ↦ ?_
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun y ↦ ?_
    dsimp only [Pi.mul_apply]
    ring
  have hF_le : ∀ x, F x ≤ ‖f₀ x‖ₑ := fun x ↦
    (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans (by simp [Real.eNorm_eq_ofReal_abs])
  have hG_le : ∀ y, G y ≤ ‖g₀ y‖ₑ := fun y ↦
    (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans (by simp [Real.eNorm_eq_ofReal_abs])
  have hpot_eq (x : EuclidVec n) :
      ∫⁻ y, ‖x - y‖ₑ ^ (-β) * ‖g₀ y‖ₑ ∂volume =
        TauCeti.rieszPotential volume ((n : ℝ) - β) g₀ x := by
    rw [TauCeti.rieszPotential_def]
    refine lintegral_congr fun y ↦ ?_
    rw [finrank_euclideanSpace_fin]
    congr 2
    ring
  have hpot_meas : AEMeasurable (TauCeti.rieszPotential volume ((n : ℝ) - β) g₀) volume :=
    TauCeti.aemeasurable_rieszPotential hg₀_meas.aemeasurable.eNorm
  have hf_aem : AEMeasurable (fun x ↦ ‖f₀ x‖ₑ) volume := hf₀_meas.aemeasurable.eNorm
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq_conj hf_aem hpot_meas
  have hp₀_ne0 : (p₀ : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans hp₀_gt1).ne'
  have hq₀_ne0 : (q₀ : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast hpq_conj.symm.pos.ne'
  have hf_norm : (∫⁻ x, ‖f₀ x‖ₑ ^ (p₀ : ℝ) ∂volume) ^ (1 / (p₀ : ℝ)) =
      eLpNorm f₀ p₀ volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀_ne0 ENNReal.coe_ne_top
      hf₀_meas.aestronglyMeasurable, ENNReal.coe_toReal, one_div]
  have hpot_norm :
      (∫⁻ x, (TauCeti.rieszPotential volume ((n : ℝ) - β) g₀ x) ^ (q₀ : ℝ) ∂volume) ^
          (1 / (q₀ : ℝ)) =
        eLpNorm (TauCeti.rieszPotential volume ((n : ℝ) - β) g₀) q₀ volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq₀_ne0 ENNReal.coe_ne_top
      hpot_meas.aestronglyMeasurable, ENNReal.coe_toReal, one_div]
    simp_rw [eNorm_eq_self]
  have hle_prod : energyCrossLIntegral (-β) μ ν ≤
      eLpNorm f₀ p₀ volume * (C * eLpNorm g₀ p₀ volume) := by
    calc energyCrossLIntegral (-β) μ ν
        = ∫⁻ x, F x * ∫⁻ y, ‖x - y‖ₑ ^ (-β) * G y ∂volume ∂volume := hcross_eq
      _ ≤ ∫⁻ x, ‖f₀ x‖ₑ * TauCeti.rieszPotential volume ((n : ℝ) - β) g₀ x ∂volume := by
          refine lintegral_mono fun x ↦ mul_le_mul' (hF_le x) ?_
          rw [← hpot_eq x]
          exact lintegral_mono fun y ↦ mul_le_mul' le_rfl (hG_le y)
      _ ≤ eLpNorm f₀ p₀ volume *
            eLpNorm (TauCeti.rieszPotential volume ((n : ℝ) - β) g₀) q₀ volume := by
          simpa only [Pi.mul_apply, hf_norm, hpot_norm] using hholder
      _ ≤ eLpNorm f₀ p₀ volume * (C * eLpNorm g₀ p₀ volume) :=
          mul_le_mul' le_rfl (hC g₀)
  refine hle_prod.trans_lt (ENNReal.mul_lt_top ?_ (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_))
  · rw [hp₀_coe]; exact hf₀_mem.eLpNorm_lt_top
  · rw [hp₀_coe]; exact hg₀_mem.eLpNorm_lt_top

/-- Product integrability of `‖x - y‖ ^ (-β)` for `0 < β < n` and `L^p` densities. -/
theorem integrable_norm_sub_rpow_neg {n : ℕ} [NeZero n] {β : ℝ} (hβ0 : 0 < β) (hβn : β < n)
    {μ ν : ProbMeasure n}
    (hμ : HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) μ)
    (hν : HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) ν) :
    Integrable (fun z : EuclidVec n × EuclidVec n ↦ ‖z.1 - z.2‖ ^ (-β))
      ((μ : Measure (EuclidVec n)).prod (ν : Measure (EuclidVec n))) := by
  have hmeas : AEStronglyMeasurable (fun z : EuclidVec n × EuclidVec n ↦ ‖z.1 - z.2‖ ^ (-β))
      ((μ : Measure (EuclidVec n)).prod (ν : Measure (EuclidVec n))) :=
    ((continuous_norm.comp continuous_sub).measurable.pow_const (-β)).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  have hle : ∫⁻ z : EuclidVec n × EuclidVec n, ‖‖z.1 - z.2‖ ^ (-β)‖ₑ
      ∂((μ : Measure (EuclidVec n)).prod (ν : Measure (EuclidVec n))) ≤
      energyCrossLIntegral (-β) μ ν := by
    rw [energyCrossLIntegral_def]
    refine lintegral_mono fun z ↦ ?_
    rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rcases eq_or_ne (z.1 - z.2) 0 with h0 | hne
    · simp [h0, Real.zero_rpow (neg_ne_zero.mpr hβ0.ne')]
    · have hpos : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr hne
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos]
  exact hle.trans_lt (energyCrossLIntegral_neg_lt_top hβ0 hβn hμ hν)

end WellDefinedness

/-! ### Section 3: Negative-Power Energy–Fourier Representation -/

section EnergyFourierIdentity

private lemma ae_prod_ne_of_hasDensityInLp {n : ℕ} [NeZero n] {p : ℝ≥0∞}
    {μ ν : ProbMeasure n} (hν : HasDensityInLp p ν) :
    ∀ᵐ z ∂((μ : Measure (EuclidVec n)).prod (ν : Measure (EuclidVec n))), z.1 ≠ z.2 := by
  have _ : NullSingletonClass (ν : Measure (EuclidVec n)) := hν.noAtoms
  rw [ae_iff]
  have hmeas : MeasurableSet {z : EuclidVec n × EuclidVec n | ¬ z.1 ≠ z.2} := by
    simp only [ne_eq, not_not]
    exact measurableSet_eq_fun measurable_fst measurable_snd
  rw [Measure.prod_apply hmeas]
  have hfun (x : EuclidVec n) :
      (ν : Measure (EuclidVec n)) (Prod.mk x ⁻¹' {z : EuclidVec n × EuclidVec n | ¬ z.1 ≠ z.2}) =
      0 := by
    have hpre : Prod.mk x ⁻¹' {z : EuclidVec n × EuclidVec n | ¬ z.1 ≠ z.2} = {x} := by
      ext y; simp
    rw [hpre, measure_singleton]
  simp_rw [hfun]
  rw [lintegral_zero]

private lemma cos_inner_sub_eq_re_mul_conj {n : ℕ} (x y ξ : EuclidVec n) :
    Real.cos ⟪x - y, ξ⟫ =
      (Complex.exp (-((⟪x, ξ⟫ : ℂ) * Complex.I)) *
        conj (Complex.exp (-((⟪y, ξ⟫ : ℂ) * Complex.I)))).re := by
  have h1 : conj (Complex.exp (-((⟪y, ξ⟫ : ℂ) * Complex.I))) =
      Complex.exp ((⟪y, ξ⟫ : ℂ) * Complex.I) := by
    rw [← Complex.exp_conj]
    simp
  rw [h1, ← Complex.exp_add]
  have hexp : -((⟪x, ξ⟫ : ℂ) * Complex.I) + (⟪y, ξ⟫ : ℂ) * Complex.I =
      ((-⟪x - y, ξ⟫ : ℝ) : ℂ) * Complex.I := by
    rw [inner_sub_left]
    push_cast
    ring
  rw [hexp, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

private lemma integral_prod_exp_neg_mul_norm_sq {n : ℕ} {t : ℝ} (ht : 0 < t)
    (ρ η : ProbMeasure n) :
    ∫ z : EuclidVec n × EuclidVec n, Real.exp (-t * ‖z.1 - z.2‖ ^ 2)
        ∂((ρ : Measure (EuclidVec n)).prod (η : Measure (EuclidVec n))) =
      (4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
        ∫ ξ : EuclidVec n, Real.exp (-‖ξ‖ ^ 2 / (4 * t)) *
          (charFunNeg ρ ξ * conj (charFunNeg η ξ)).re := by
  let P := (ρ : Measure (EuclidVec n)).prod (η : Measure (EuclidVec n))
  have hint_cos : Integrable (fun ξ : EuclidVec n ↦ Real.exp (-‖ξ‖ ^ 2 / (4 * t))) volume := by
    simpa [div_eq_mul_inv, neg_mul, mul_comm] using
      integrable_exp_neg_mul_norm_sq_mul_cos (n := n) (t := (4 * t)⁻¹) (by positivity) 0
  have hint_prod : Integrable (Function.uncurry fun (z : EuclidVec n × EuclidVec n)
      (ξ : EuclidVec n) ↦ Real.exp (-‖ξ‖ ^ 2 / (4 * t)) * Real.cos ⟪z.1 - z.2, ξ⟫)
      (P.prod volume) := by
    refine (hint_cos.comp_snd (μ := P)).mono' (by fun_prop) (.of_forall fun ⟨z, ξ⟩ ↦ ?_)
    dsimp only [Function.uncurry_apply_pair]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hinner_cos (ξ : EuclidVec n) :
      ∫ z : EuclidVec n × EuclidVec n, Real.cos ⟪z.1 - z.2, ξ⟫ ∂P =
        (charFunNeg ρ ξ * conj (charFunNeg η ξ)).re := by
    let g₁ : EuclidVec n → ℂ := fun x ↦ Complex.exp (-((⟪x, ξ⟫ : ℂ) * Complex.I))
    let g₂ : EuclidVec n → ℂ := fun y ↦ conj (Complex.exp (-((⟪y, ξ⟫ : ℂ) * Complex.I)))
    have hg_int : Integrable (fun z : EuclidVec n × EuclidVec n ↦ g₁ z.1 * g₂ z.2) P :=
      .of_bound (by fun_prop) 1 (.of_forall fun z ↦ by
        dsimp only [g₁, g₂]
        rw [norm_mul, Complex.norm_conj,
          show -((⟪z.1, ξ⟫ : ℂ) * Complex.I) = ((-⟪z.1, ξ⟫ : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
          show -((⟪z.2, ξ⟫ : ℂ) * Complex.I) = ((-⟪z.2, ξ⟫ : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul])
    simp_rw [cos_inner_sub_eq_re_mul_conj, ← RCLike.re_to_complex]
    rw [integral_re hg_int, integral_prod_mul g₁ g₂, integral_conj]
    dsimp only [g₁, g₂]
    rw [charFunNeg_apply, charFunNeg_apply]
  calc ∫ z : EuclidVec n × EuclidVec n, Real.exp (-t * ‖z.1 - z.2‖ ^ 2) ∂P
      = ∫ z : EuclidVec n × EuclidVec n, (4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
          (∫ ξ : EuclidVec n,
            Real.exp (-‖ξ‖ ^ 2 / (4 * t)) * Real.cos ⟪z.1 - z.2, ξ⟫) ∂P := by
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        exact integral_exp_neg_mul_norm_sq_eq_fourier ht (z.1 - z.2)
    _ = (4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
          ∫ z : EuclidVec n × EuclidVec n,
            (∫ ξ : EuclidVec n,
              Real.exp (-‖ξ‖ ^ 2 / (4 * t)) * Real.cos ⟪z.1 - z.2, ξ⟫) ∂P :=
        integral_const_mul _ _
    _ = (4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
          ∫ ξ : EuclidVec n, ∫ z : EuclidVec n × EuclidVec n,
            Real.exp (-‖ξ‖ ^ 2 / (4 * t)) * Real.cos ⟪z.1 - z.2, ξ⟫ ∂P := by
        rw [integral_integral_swap hint_prod]
    _ = (4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
          ∫ ξ : EuclidVec n, Real.exp (-‖ξ‖ ^ 2 / (4 * t)) *
            (charFunNeg ρ ξ * conj (charFunNeg η ξ)).re := by
        congr 1
        refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
        dsimp only
        rw [integral_const_mul, hinner_cos ξ]

private lemma re_mul_conj_sub_sq {a b : ℂ} :
    (a * conj a).re + (b * conj b).re - 2 * (a * conj b).re = ‖a - b‖ ^ 2 := by
  have h1 : (a - b) * conj (a - b) = a * conj a + b * conj b - a * conj b - b * conj a := by
    simp only [map_sub]; ring
  have hconj : (b * conj a).re = (a * conj b).re := by
    rw [← Complex.conj_re (a * conj b), map_mul, Complex.conj_conj, mul_comm]
  have hmc : ((a - b) * conj (a - b)).re = ‖a - b‖ ^ 2 := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp only [h1, Complex.sub_re, Complex.add_re, hconj] at hmc
  linarith

private lemma energyCrossIntegral_neg_eq_integral_Ioi {n : ℕ} [NeZero n] {β : ℝ} (hβ0 : 0 < β)
    (hβn : β < n) {ρ η : ProbMeasure n}
    (hρ : HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) ρ)
    (hη : HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) η) :
    IntegrableOn (fun t : ℝ ↦ t ^ (β / 2 - 1) *
        ∫ z : EuclidVec n × EuclidVec n, Real.exp (-t * ‖z.1 - z.2‖ ^ 2)
          ∂((ρ : Measure (EuclidVec n)).prod (η : Measure (EuclidVec n)))) (Set.Ioi 0) ∧
      energyCrossIntegral (-β) ρ η = (Real.Gamma (β / 2))⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (β / 2 - 1) *
          ∫ z : EuclidVec n × EuclidVec n, Real.exp (-t * ‖z.1 - z.2‖ ^ 2)
            ∂((ρ : Measure (EuclidVec n)).prod (η : Measure (EuclidVec n))) := by
  let P : Measure (EuclidVec n × EuclidVec n) :=
    (ρ : Measure (EuclidVec n)).prod (η : Measure (EuclidVec n))
  let J : ℝ → ℝ := fun t ↦ ∫ z : EuclidVec n × EuclidVec n, Real.exp (-t * ‖z.1 - z.2‖ ^ 2) ∂P
  have hJ_meas : StronglyMeasurable J :=
    (Continuous.stronglyMeasurable (by fun_prop) :
      StronglyMeasurable (Function.uncurry fun (z : EuclidVec n × EuclidVec n) (t : ℝ) ↦
        Real.exp (-t * ‖z.1 - z.2‖ ^ 2))).integral_prod_left
  have hJ_nn (t : ℝ) : 0 ≤ J t := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  let G : (EuclidVec n × EuclidVec n) → ℝ → ℝ≥0∞ := fun z t ↦
    ENNReal.ofReal (t ^ (β / 2 - 1) * Real.exp (-t * ‖z.1 - z.2‖ ^ 2))
  have hG_meas : AEMeasurable (Function.uncurry G) (P.prod (volume.restrict (Set.Ioi 0))) :=
    (ENNReal.measurable_ofReal.comp
      (((measurable_snd.pow_const _).mul (Continuous.measurable (by fun_prop))))).aemeasurable
  have hpt : ∀ᵐ z ∂P, ENNReal.ofReal (‖z.1 - z.2‖ ^ (-β)) =
      ENNReal.ofReal ((Real.Gamma (β / 2))⁻¹) * ∫⁻ t in Set.Ioi (0 : ℝ), G z t := by
    filter_upwards [ae_prod_ne_of_hasDensityInLp hη] with z hz
    have hne : z.1 - z.2 ≠ 0 := sub_ne_zero.mpr hz
    have hnorm : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr hne
    have hint_t : IntegrableOn (fun t : ℝ ↦ t ^ (β / 2 - 1) *
        Real.exp (-t * ‖z.1 - z.2‖ ^ 2)) (Set.Ioi 0) := by
      have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < β / 2 - 1)
        zero_lt_one (sq_pos_of_pos hnorm)
      refine hi.congr (ae_of_all _ fun t ↦ ?_)
      dsimp only
      rw [Real.rpow_one]
      ring_nf
    have hlin := ofReal_integral_eq_lintegral_ofReal hint_t
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp ht).le _) (Real.exp_pos _).le)
    rw [norm_rpow_neg_eq_integral_exp hβ0 hne,
      ENNReal.ofReal_mul (inv_nonneg.mpr (Real.Gamma_pos_of_pos (half_pos hβ0)).le), hlin]
  have hinner_t (t : ℝ) (ht : t ∈ Set.Ioi (0 : ℝ)) :
      ∫⁻ z, G z t ∂P = ENNReal.ofReal (t ^ (β / 2 - 1) * J t) := by
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have htp_nn : 0 ≤ t ^ (β / 2 - 1) := Real.rpow_nonneg ht0.le _
    have hint_z : Integrable (fun z : EuclidVec n × EuclidVec n ↦
        Real.exp (-t * ‖z.1 - z.2‖ ^ 2)) P :=
      .of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht0.le) (sq_nonneg _))
    have hlin := ofReal_integral_eq_lintegral_ofReal hint_z
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    rw [ENNReal.ofReal_mul htp_nn, hlin, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun z ↦ by simp [G, ENNReal.ofReal_mul htp_nn]
  have hlhs_eq : ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ (-β)) ∂P =
      ENNReal.ofReal ((Real.Gamma (β / 2))⁻¹) *
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (β / 2 - 1) * J t) := by
    rw [lintegral_congr_ae hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_lintegral_swap hG_meas]
    congr 1
    exact setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hinner_t t ht
  have hint_cross := integrable_norm_sub_rpow_neg hβ0 hβn hρ hη
  have hcross_lt : ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ (-β)) ∂P < ⊤ := by
    have heq : (fun z : EuclidVec n × EuclidVec n ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ (-β))) =
        fun z ↦ ‖‖z.1 - z.2‖ ^ (-β)‖ₑ :=
      funext fun z ↦ (Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).symm
    rw [heq]
    exact hint_cross.hasFiniteIntegral
  have hgam_pos : 0 < (Real.Gamma (β / 2))⁻¹ :=
    inv_pos.mpr (Real.Gamma_pos_of_pos (half_pos hβ0))
  have houter_lt : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (β / 2 - 1) * J t) ≠ ⊤ := by
    intro htop
    rw [hlhs_eq, htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hgam_pos).ne'] at hcross_lt
    exact hcross_lt.false
  have houter_meas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (β / 2 - 1) * J t)
      (volume.restrict (Set.Ioi 0)) :=
    ((measurable_id'.pow_const _).aestronglyMeasurable.mul hJ_meas.aestronglyMeasurable).restrict
  have houter_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] fun t : ℝ ↦ t ^ (β / 2 - 1) * J t :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp ht).le _) (hJ_nn t)
  have houter_int : IntegrableOn (fun t : ℝ ↦ t ^ (β / 2 - 1) * J t) (Set.Ioi 0) :=
    (lintegral_ofReal_ne_top_iff_integrable houter_meas houter_nn).mp houter_lt
  refine ⟨houter_int, ?_⟩
  have he1 : ENNReal.ofReal (energyCrossIntegral (-β) ρ η) =
      ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ (-β)) ∂P := by
    rw [energyCrossIntegral_def,
      ofReal_integral_eq_lintegral_ofReal hint_cross
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  have he2 : ENNReal.ofReal ((Real.Gamma (β / 2))⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (β / 2 - 1) * J t) =
      ENNReal.ofReal ((Real.Gamma (β / 2))⁻¹) *
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (β / 2 - 1) * J t) := by
    rw [ENNReal.ofReal_mul hgam_pos.le,
      ofReal_integral_eq_lintegral_ofReal houter_int houter_nn]
  have he_eq : ENNReal.ofReal (energyCrossIntegral (-β) ρ η) =
      ENNReal.ofReal ((Real.Gamma (β / 2))⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (β / 2 - 1) * J t) := by
    rw [he1, he2, hlhs_eq]
  have hR_nn : 0 ≤ (Real.Gamma (β / 2))⁻¹ * ∫ t in Set.Ioi (0 : ℝ), t ^ (β / 2 - 1) * J t :=
    mul_nonneg hgam_pos.le (setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp ht).le _) (hJ_nn t))
  have hL_nn : 0 ≤ energyCrossIntegral (-β) ρ η := by
    rw [energyCrossIntegral_def]
    exact integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  exact (ENNReal.ofReal_eq_ofReal_iff hL_nn hR_nn).mp he_eq

private lemma ofReal_rawEnergyQuadForm_neg_eq {n : ℕ} [NeZero n] {β : ℝ} (hβ0 : 0 < β)
    (hβn : β < n) {μ ν : ProbMeasure n}
    (hμ : HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) μ)
    (hν : HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) ν) :
    0 ≤ rawEnergyQuadForm (-β) μ ν ∧
      ENNReal.ofReal (rawEnergyQuadForm (-β) μ ν) =
        ENNReal.ofReal (negEnergyFourierConst n β) * fourierSqEDist ((n : ℝ) - β) μ ν := by
  have ⟨hμμ_int, hμμ_val⟩ := energyCrossIntegral_neg_eq_integral_Ioi hβ0 hβn hμ hμ
  have ⟨hνν_int, hνν_val⟩ := energyCrossIntegral_neg_eq_integral_Ioi hβ0 hβn hν hν
  have ⟨hμν_int, hμν_val⟩ := energyCrossIntegral_neg_eq_integral_Ioi hβ0 hβn hμ hν
  have hsign : energySign (-β) = -1 := by
    rw [energySign_def]
    split_ifs with h
    · linarith
    · rfl
  let Φ (ρ η : ProbMeasure n) (t : ℝ) : ℝ :=
    t ^ (β / 2 - 1) * ∫ z : EuclidVec n × EuclidVec n, Real.exp (-t * ‖z.1 - z.2‖ ^ 2)
      ∂((ρ : Measure (EuclidVec n)).prod (η : Measure (EuclidVec n)))
  have hcomb : rawEnergyQuadForm (-β) μ ν = (Real.Gamma (β / 2))⁻¹ *
      ∫ t in Set.Ioi (0 : ℝ), (Φ μ μ t + Φ ν ν t - 2 * Φ μ ν t) := by
    have hadd : IntegrableOn (fun t : ℝ ↦ Φ μ μ t + Φ ν ν t) (Set.Ioi 0) :=
      hμμ_int.add hνν_int
    have hmul2 : IntegrableOn (fun t : ℝ ↦ 2 * Φ μ ν t) (Set.Ioi 0) :=
      hμν_int.const_mul 2
    have h_int : ∫ t in Set.Ioi (0 : ℝ), (Φ μ μ t + Φ ν ν t - 2 * Φ μ ν t) =
        (∫ t in Set.Ioi (0 : ℝ), Φ μ μ t) + (∫ t in Set.Ioi (0 : ℝ), Φ ν ν t) -
          2 * (∫ t in Set.Ioi (0 : ℝ), Φ μ ν t) := by
      rw [integral_sub hadd hmul2, integral_add hμμ_int hνν_int, integral_const_mul]
    rw [rawEnergyQuadForm_def, hsign, hμμ_val, hνν_val, hμν_val, h_int]
    ring
  let g_t : ℝ → EuclidVec n → ℝ := fun t ξ ↦
    t ^ (β / 2 - 1) * (4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
      Real.exp (-‖ξ‖ ^ 2 / (4 * t)) * ‖charFunNeg μ ξ - charFunNeg ν ξ‖ ^ 2
  have hg_t_int (t : ℝ) (ht : 0 < t) : Integrable (g_t t) volume := by
    have hcos : Integrable (fun ξ : EuclidVec n ↦ Real.exp (-‖ξ‖ ^ 2 / (4 * t))) volume := by
      simpa [div_eq_mul_inv, neg_mul, mul_comm] using
        integrable_exp_neg_mul_norm_sq_mul_cos (n := n) (t := (4 * t)⁻¹) (by positivity) 0
    have hint := hcos.const_mul (4 * (t ^ (β / 2 - 1) * (4 * Real.pi * t) ^ (-(n : ℝ) / 2)))
    refine hint.mono' (by dsimp only [g_t]; fun_prop) (.of_forall fun ξ ↦ ?_)
    dsimp only [g_t]
    have hbd2 : ‖charFunNeg μ ξ - charFunNeg ν ξ‖ ≤ 2 :=
      (norm_sub_le _ _).trans
        (by linarith [norm_charFunNeg_le_one μ ξ, norm_charFunNeg_le_one ν ξ])
    have hsq4 : ‖charFunNeg μ ξ - charFunNeg ν ξ‖ ^ 2 ≤ 4 :=
      (pow_le_pow_left₀ (norm_nonneg _) hbd2 2).trans_eq (by norm_num)
    rw [Real.norm_of_nonneg (by positivity)]
    calc t ^ (β / 2 - 1) * (4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
          Real.exp (-‖ξ‖ ^ 2 / (4 * t)) * ‖charFunNeg μ ξ - charFunNeg ν ξ‖ ^ 2
        ≤ t ^ (β / 2 - 1) * (4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
            Real.exp (-‖ξ‖ ^ 2 / (4 * t)) * 4 :=
          mul_le_mul_of_nonneg_left hsq4 (by positivity)
      _ = 4 * (t ^ (β / 2 - 1) * (4 * Real.pi * t) ^ (-(n : ℝ) / 2)) *
            Real.exp (-‖ξ‖ ^ 2 / (4 * t)) := by ring
  have hterm_int (ρ η : ProbMeasure n) (t : ℝ) (ht : 0 < t) :
      Integrable (fun ξ : EuclidVec n ↦
        Real.exp (-‖ξ‖ ^ 2 / (4 * t)) * (charFunNeg ρ ξ * conj (charFunNeg η ξ)).re) volume := by
    have hcos : Integrable (fun ξ : EuclidVec n ↦ Real.exp (-‖ξ‖ ^ 2 / (4 * t))) volume := by
      simpa [div_eq_mul_inv, neg_mul, mul_comm] using
        integrable_exp_neg_mul_norm_sq_mul_cos (n := n) (t := (4 * t)⁻¹) (by positivity) 0
    refine hcos.mono' (by fun_prop) (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hre : |(charFunNeg ρ ξ * conj (charFunNeg η ξ)).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans (by
        rw [norm_mul, Complex.norm_conj]
        exact (mul_le_mul_of_nonneg_left (norm_charFunNeg_le_one η ξ) (norm_nonneg _)).trans
          (by simpa using norm_charFunNeg_le_one ρ ξ))
    exact mul_le_of_le_one_right (Real.exp_pos _).le hre
  have hΦ_eq_on : Set.EqOn (fun t ↦ Φ μ μ t + Φ ν ν t - 2 * Φ μ ν t)
      (fun t ↦ ∫ ξ : EuclidVec n, g_t t ξ) (Set.Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    dsimp only [Φ]
    rw [integral_prod_exp_neg_mul_norm_sq ht0 μ μ, integral_prod_exp_neg_mul_norm_sq ht0 ν ν,
      integral_prod_exp_neg_mul_norm_sq ht0 μ ν]
    have hlin : ∫ ξ : EuclidVec n, g_t t ξ =
        t ^ (β / 2 - 1) * (4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
          ((∫ ξ, Real.exp (-‖ξ‖ ^ 2 / (4 * t)) * (charFunNeg μ ξ * conj (charFunNeg μ ξ)).re) +
            (∫ ξ, Real.exp (-‖ξ‖ ^ 2 / (4 * t)) * (charFunNeg ν ξ * conj (charFunNeg ν ξ)).re) -
            2 * (∫ ξ, Real.exp (-‖ξ‖ ^ 2 / (4 * t)) *
              (charFunNeg μ ξ * conj (charFunNeg ν ξ)).re)) := by
      have h_eq : g_t t = fun ξ ↦ t ^ (β / 2 - 1) * (4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
          (Real.exp (-‖ξ‖ ^ 2 / (4 * t)) * (charFunNeg μ ξ * conj (charFunNeg μ ξ)).re +
            Real.exp (-‖ξ‖ ^ 2 / (4 * t)) * (charFunNeg ν ξ * conj (charFunNeg ν ξ)).re -
            2 * (Real.exp (-‖ξ‖ ^ 2 / (4 * t)) *
              (charFunNeg μ ξ * conj (charFunNeg ν ξ)).re)) := by
        ext ξ
        dsimp only [g_t]
        rw [← re_mul_conj_sub_sq]
        ring
      rw [h_eq, integral_const_mul]
      congr 1
      have hAB : Integrable (fun ξ : EuclidVec n ↦
          Real.exp (-‖ξ‖ ^ 2 / (4 * t)) * (charFunNeg μ ξ * conj (charFunNeg μ ξ)).re +
            Real.exp (-‖ξ‖ ^ 2 / (4 * t)) * (charFunNeg ν ξ * conj (charFunNeg ν ξ)).re)
          volume :=
        (hterm_int μ μ t ht0).add (hterm_int ν ν t ht0)
      have h2C : Integrable (fun ξ : EuclidVec n ↦
          2 * (Real.exp (-‖ξ‖ ^ 2 / (4 * t)) *
            (charFunNeg μ ξ * conj (charFunNeg ν ξ)).re)) volume :=
        (hterm_int μ ν t ht0).const_mul 2
      rw [integral_sub hAB h2C, integral_add (hterm_int μ μ t ht0) (hterm_int ν ν t ht0),
        integral_const_mul]
    rw [hlin]
    ring
  have hIoi_int : IntegrableOn (fun t ↦ ∫ ξ : EuclidVec n, g_t t ξ) (Set.Ioi 0) :=
    ((hμμ_int.add hνν_int).sub (hμν_int.const_mul 2)).congr_fun hΦ_eq_on measurableSet_Ioi
  have hraw_eq : rawEnergyQuadForm (-β) μ ν = (Real.Gamma (β / 2))⁻¹ *
      ∫ t in Set.Ioi (0 : ℝ), ∫ ξ : EuclidVec n, g_t t ξ := by
    rw [hcomb, setIntegral_congr_fun measurableSet_Ioi hΦ_eq_on]
  have hgam_pos : 0 < (Real.Gamma (β / 2))⁻¹ :=
    inv_pos.mpr (Real.Gamma_pos_of_pos (half_pos hβ0))
  have hraw_nn : 0 ≤ rawEnergyQuadForm (-β) μ ν := by
    rw [hraw_eq]
    refine mul_nonneg hgam_pos.le (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_)
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    exact integral_nonneg fun ξ ↦ by dsimp only [g_t]; positivity
  refine ⟨hraw_nn, ?_⟩
  have hinner_lin (t : ℝ) (ht : t ∈ Set.Ioi (0 : ℝ)) :
      ENNReal.ofReal (∫ ξ : EuclidVec n, g_t t ξ) =
        ∫⁻ ξ : EuclidVec n, ENNReal.ofReal (g_t t ξ) :=
    ofReal_integral_eq_lintegral_ofReal (hg_t_int t (Set.mem_Ioi.mp ht))
      (ae_of_all _ fun ξ ↦ by dsimp only [g_t]; have ht0 : 0 < t := Set.mem_Ioi.mp ht; positivity)
  have houter_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] fun t ↦ ∫ ξ : EuclidVec n, g_t t ξ :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
      have ht0 : 0 < t := Set.mem_Ioi.mp ht
      exact integral_nonneg fun ξ ↦ by dsimp only [g_t]; positivity
  have hG_meas : AEMeasurable (Function.uncurry fun t ξ ↦ ENNReal.ofReal (g_t t ξ))
      ((volume.restrict (Set.Ioi 0)).prod volume) := by
    refine (ENNReal.measurable_ofReal.comp ?_).aemeasurable
    dsimp only [Function.uncurry_def, g_t]
    have hexp_meas : Measurable (fun a : ℝ × EuclidVec n ↦ Real.exp (-‖a.2‖ ^ 2 / (4 * a.1))) :=
      (((continuous_norm.measurable.comp measurable_snd).pow_const 2).neg.div
        (measurable_const.mul measurable_fst)).exp
    have hcf_meas : Measurable (fun a : ℝ × EuclidVec n ↦
        ‖charFunNeg μ a.2 - charFunNeg ν a.2‖ ^ 2) :=
      Continuous.measurable (by fun_prop)
    exact (((measurable_fst.pow_const _).mul
      ((measurable_const.mul measurable_fst).pow_const _)).mul hexp_meas).mul hcf_meas
  have htonelli :
      (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ ξ : EuclidVec n, ENNReal.ofReal (g_t t ξ)) =
        ∫⁻ ξ : EuclidVec n, ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g_t t ξ) :=
    lintegral_lintegral_swap hG_meas
  have hξ_ne0 : ∀ᵐ ξ : EuclidVec n ∂volume, ξ ≠ 0 :=
    compl_mem_ae_iff.mpr (measure_singleton (0 : EuclidVec n))
  have hinner_ξ : ∀ᵐ ξ : EuclidVec n ∂volume,
      (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g_t t ξ)) =
        ENNReal.ofReal (Real.Gamma (((n : ℝ) - β) / 2) /
          (Real.pi ^ ((n : ℝ) / 2) * (2 : ℝ) ^ β)) *
          (‖charFunNeg μ ξ - charFunNeg ν ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (-((n : ℝ) - β))) := by
    filter_upwards [hξ_ne0] with ξ hξ
    have hint_sch := integrableOn_schwinger_neg_weight hβn hξ
    have hval_sch := integral_schwinger_neg_weight hβn hξ
    have hrew (t : ℝ) (ht : t ∈ Set.Ioi (0 : ℝ)) : ENNReal.ofReal (g_t t ξ) =
        ENNReal.ofReal (‖charFunNeg μ ξ - charFunNeg ν ξ‖ ^ 2) *
          ENNReal.ofReal (t ^ (β / 2 - 1) * (4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
            Real.exp (-‖ξ‖ ^ 2 / (4 * t))) := by
      have ht0 : 0 < t := Set.mem_Ioi.mp ht
      dsimp only [g_t]
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hrew,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hsch_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] fun t : ℝ ↦
        t ^ (β / 2 - 1) * (4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
          Real.exp (-‖ξ‖ ^ 2 / (4 * t)) :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        have ht0 : 0 < t := Set.mem_Ioi.mp ht
        positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sch hsch_nn, hval_sch,
      ENNReal.ofReal_mul (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (by positivity)),
      ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    conv_rhs =>
      rw [← ofReal_norm ξ, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hξ)]
    ring
  rw [hraw_eq, ENNReal.ofReal_mul hgam_pos.le,
    ofReal_integral_eq_lintegral_ofReal hIoi_int houter_nn,
    setLIntegral_congr_fun measurableSet_Ioi hinner_lin, htonelli, lintegral_congr_ae hinner_ξ,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul hgam_pos.le, ← fourierSqEDist_def]
  congr 2
  rw [negEnergyFourierConst_def]
  ring

/-- Finiteness of `fourierSqEDist (n - β) μ ν` on the `L^p` density domain (`0 < β < n`). -/
theorem fourierSqEDist_lt_top_of_hasDensityInLp {n : ℕ} [NeZero n] {β : ℝ} (hβ0 : 0 < β)
    (hβn : β < n) {μ ν : ProbMeasure n}
    (hμ : HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) μ)
    (hν : HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) ν) :
    fourierSqEDist ((n : ℝ) - β) μ ν < ⊤ := by
  have heq := (ofReal_rawEnergyQuadForm_neg_eq hβ0 hβn hμ hν).2
  have hc_pos : ENNReal.ofReal (negEnergyFourierConst n β) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (negEnergyFourierConst_pos hβ0 hβn)).ne'
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top hc_pos] at heq
  exact ENNReal.ofReal_ne_top heq

/-- Fourier representation of `rawEnergyQuadForm (-β)` for `0 < β < n` on `L^p` densities. -/
theorem rawEnergyQuadForm_neg_eq_fourier {n : ℕ} [NeZero n] {β : ℝ} (hβ0 : 0 < β)
    (hβn : β < n) {μ ν : ProbMeasure n}
    (hμ : HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) μ)
    (hν : HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) ν) :
    rawEnergyQuadForm (-β) μ ν =
      negEnergyFourierConst n β * (fourierSqEDist ((n : ℝ) - β) μ ν).toReal := by
  obtain ⟨hnn, heq⟩ := ofReal_rawEnergyQuadForm_neg_eq hβ0 hβn hμ hν
  have hfin := fourierSqEDist_lt_top_of_hasDensityInLp hβ0 hβn hμ hν
  have hmul : ENNReal.ofReal (rawEnergyQuadForm (-β) μ ν) =
      ENNReal.ofReal (negEnergyFourierConst n β * (fourierSqEDist ((n : ℝ) - β) μ ν).toReal) := by
    rw [heq, ENNReal.ofReal_mul (negEnergyFourierConst_pos hβ0 hβn).le,
      ENNReal.ofReal_toReal hfin.ne]
  exact (ENNReal.ofReal_eq_ofReal_iff hnn
    (mul_nonneg (negEnergyFourierConst_pos hβ0 hβn).le ENNReal.toReal_nonneg)).mp hmul

/-- Nonnegativity of `rawEnergyQuadForm (-β)` for `0 < β < n` on `L^p` densities. -/
theorem rawEnergyQuadForm_neg_nonneg {n : ℕ} [NeZero n] {β : ℝ} (hβ0 : 0 < β) (hβn : β < n)
    {μ ν : ProbMeasure n}
    (hμ : HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) μ)
    (hν : HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) ν) :
    0 ≤ rawEnergyQuadForm (-β) μ ν :=
  (ofReal_rawEnergyQuadForm_neg_eq hβ0 hβn hμ hν).1

/-- Equality `energySq (-β) = rawEnergyQuadForm (-β)` for `0 < β < n` on `L^p` densities. -/
theorem energySq_neg_eq_raw {n : ℕ} [NeZero n] {β : ℝ} (hβ0 : 0 < β) (hβn : β < n)
    {μ ν : ProbMeasure n}
    (hμ : HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) μ)
    (hν : HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) ν) :
    energySq (-β) μ ν = rawEnergyQuadForm (-β) μ ν := by
  rw [energySq_def, max_eq_left (rawEnergyQuadForm_neg_nonneg hβ0 hβn hμ hν)]

/-- Identity `energyDiv (-β) μ ν = √(negEnergyFourierConst n β) * fourierDiv (n - β) μ ν`. -/
theorem energyDiv_neg_eq_fourier {n : ℕ} [NeZero n] {β : ℝ} (hβ0 : 0 < β) (hβn : β < n)
    {μ ν : ProbMeasure n}
    (hμ : HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) μ)
    (hν : HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) ν) :
    energyDiv (-β) μ ν = √(negEnergyFourierConst n β) * fourierDiv ((n : ℝ) - β) μ ν := by
  rw [energyDiv_def, energySq_neg_eq_raw hβ0 hβn hμ hν,
    rawEnergyQuadForm_neg_eq_fourier hβ0 hβn hμ hν,
    Real.sqrt_mul (negEnergyFourierConst_pos hβ0 hβn).le, fourierDiv_def, fourierDivEDist_def]
  simp only [Real.sqrt_eq_rpow, ENNReal.toReal_rpow]

end EnergyFourierIdentity

/-! ### Section 4: Metricity, Scaling, Convolution Sub-Additivity, and Non-Vacuity -/

section DesiderataAndWitnesses

/-- For `0 < β < n`, `energyDiv (-β)` is a metric on the `L^p` density domain. -/
theorem isDivMetricOn_energyDiv_neg {n : ℕ} [NeZero n] {β : ℝ} (hβ0 : 0 < β) (hβn : β < n) :
    IsDivMetricOn (energyDiv (-β))
      {μ : ProbMeasure n | HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) μ} where
  nonneg _ _ _ _ := energyDiv_nonneg (-β) _ _
  eq_zero_iff μ hμ ν hν := by
    have hfin : fourierDivEDist ((n : ℝ) - β) μ ν ≠ ⊤ := by
      rw [fourierDivEDist_def]
      exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
        (fourierSqEDist_lt_top_of_hasDensityInLp hβ0 hβn hμ hν).ne).ne
    have hsqrt : √(negEnergyFourierConst n β) ≠ 0 :=
      (Real.sqrt_pos.mpr (negEnergyFourierConst_pos hβ0 hβn)).ne'
    rw [energyDiv_neg_eq_fourier hβ0 hβn hμ hν, mul_eq_zero, or_iff_right hsqrt,
      fourierDiv_def, ENNReal.toReal_eq_zero_iff, or_iff_left hfin, fourierDivEDist_eq_zero_iff]
  symm _ _ _ _ := energyDiv_symm (-β) _ _
  triangle μ hμ ν hν ζ hζ := by
    have hfin1 : fourierDivEDist ((n : ℝ) - β) μ ζ ≠ ⊤ := by
      rw [fourierDivEDist_def]
      exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
        (fourierSqEDist_lt_top_of_hasDensityInLp hβ0 hβn hμ hζ).ne).ne
    have hfin2 : fourierDivEDist ((n : ℝ) - β) ζ ν ≠ ⊤ := by
      rw [fourierDivEDist_def]
      exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
        (fourierSqEDist_lt_top_of_hasDensityInLp hβ0 hβn hζ hν).ne).ne
    have hftri : fourierDiv ((n : ℝ) - β) μ ν ≤
        fourierDiv ((n : ℝ) - β) μ ζ + fourierDiv ((n : ℝ) - β) ζ ν := by
      rw [fourierDiv_def, fourierDiv_def, fourierDiv_def, ← ENNReal.toReal_add hfin1 hfin2]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩)
        (fourierDivEDist_triangle ((n : ℝ) - β) μ ν ζ)
    rw [energyDiv_neg_eq_fourier hβ0 hβn hμ hν, energyDiv_neg_eq_fourier hβ0 hβn hμ hζ,
      energyDiv_neg_eq_fourier hβ0 hβn hζ hν, ← mul_add]
    exact mul_le_mul_of_nonneg_left hftri (Real.sqrt_nonneg _)

/-- Scaling law for `energyDiv (-β)` under nonzero dilation `probScale c` (`0 < β < n`). -/
theorem energyDiv_neg_probScale {n : ℕ} [NeZero n] {β : ℝ} (hβ0 : 0 < β) (hβn : β < n)
    {c : ℝ} (hc : c ≠ 0) {μ ν : ProbMeasure n}
    (hμ : HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) μ)
    (hν : HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) ν) :
    energyDiv (-β) (probScale c μ) (probScale c ν) = |c| ^ (-β / 2) * energyDiv (-β) μ ν := by
  rw [energyDiv_neg_eq_fourier hβ0 hβn (hμ.probScale hc) (hν.probScale hc),
    energyDiv_neg_eq_fourier hβ0 hβn hμ hν,
    fourierDiv_probScale_ne_zero ((n : ℝ) - β) hc μ ν
      (fourierSqEDist_lt_top_of_hasDensityInLp hβ0 hβn hμ hν),
    show ((n : ℝ) - β - n) / 2 = -β / 2 by ring, mul_left_comm]

private lemma fourierDivEDist_probConv_le_aux {n : ℕ} (s : ℝ) (μ₁ μ₂ ν₁ ν₂ : ProbMeasure n) :
    fourierDivEDist s (probConv μ₁ μ₂) (probConv ν₁ ν₂) ≤
      fourierDivEDist s μ₁ ν₁ + fourierDivEDist s μ₂ ν₂ := by
  rw [fourierDivEDist_eq_eLpNorm, fourierDivEDist_eq_eLpNorm, fourierDivEDist_eq_eLpNorm]
  let f₁ : EuclidVec n → ℂ := fun ξ ↦ charFunNeg μ₁ ξ - charFunNeg ν₁ ξ
  let f₂ : EuclidVec n → ℂ := fun ξ ↦ charFunNeg μ₂ ξ - charFunNeg ν₂ ξ
  have hpt (ξ : EuclidVec n) :
      ‖charFunNeg (probConv μ₁ μ₂) ξ - charFunNeg (probConv ν₁ ν₂) ξ‖ₑ ≤
        ‖f₁ ξ‖ₑ + ‖f₂ ξ‖ₑ := by
    rw [charFunNeg_probConv, charFunNeg_probConv,
      show charFunNeg μ₁ ξ * charFunNeg μ₂ ξ - charFunNeg ν₁ ξ * charFunNeg ν₂ ξ =
        f₁ ξ * charFunNeg μ₂ ξ + charFunNeg ν₁ ξ * f₂ ξ by dsimp only [f₁, f₂]; ring]
    have hle1 : ‖charFunNeg μ₂ ξ‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (norm_charFunNeg_le_one μ₂ ξ)
    have hle2 : ‖charFunNeg ν₁ ξ‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (norm_charFunNeg_le_one ν₁ ξ)
    calc ‖f₁ ξ * charFunNeg μ₂ ξ + charFunNeg ν₁ ξ * f₂ ξ‖ₑ
        ≤ ‖f₁ ξ * charFunNeg μ₂ ξ‖ₑ + ‖charFunNeg ν₁ ξ * f₂ ξ‖ₑ := eNorm_add_le _ _
      _ = ‖f₁ ξ‖ₑ * ‖charFunNeg μ₂ ξ‖ₑ + ‖charFunNeg ν₁ ξ‖ₑ * ‖f₂ ξ‖ₑ := by
          rw [eNorm_mul, eNorm_mul]
      _ ≤ ‖f₁ ξ‖ₑ * 1 + 1 * ‖f₂ ξ‖ₑ := by gcongr
      _ = ‖f₁ ξ‖ₑ + ‖f₂ ξ‖ₑ := by rw [mul_one, one_mul]
  have hm1 : AEMeasurable (fun ξ ↦ ‖f₁ ξ‖ₑ) (fourierMeasure s) :=
    ((continuous_charFunNeg μ₁).sub (continuous_charFunNeg ν₁)).eNorm.measurable.aemeasurable
  have hm2 : AEMeasurable (fun ξ ↦ ‖f₂ ξ‖ₑ) (fourierMeasure s) :=
    ((continuous_charFunNeg μ₂).sub (continuous_charFunNeg ν₂)).eNorm.measurable.aemeasurable
  have hf_aem : AEStronglyMeasurable
      (fun ξ ↦ charFunNeg (probConv μ₁ μ₂) ξ - charFunNeg (probConv ν₁ ν₂) ξ)
      (fourierMeasure s) :=
    ((continuous_charFunNeg _).sub (continuous_charFunNeg _)).aestronglyMeasurable
  have hf1_aem : AEStronglyMeasurable f₁ (fourierMeasure s) :=
    ((continuous_charFunNeg μ₁).sub (continuous_charFunNeg ν₁)).aestronglyMeasurable
  have hf2_aem : AEStronglyMeasurable f₂ (fourierMeasure s) :=
    ((continuous_charFunNeg μ₂).sub (continuous_charFunNeg ν₂)).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero (by simp) hf_aem,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero (by simp) hf1_aem,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero (by simp) hf2_aem,
    ENNReal.toReal_ofNat]
  calc (∫⁻ ξ, ‖charFunNeg (probConv μ₁ μ₂) ξ - charFunNeg (probConv ν₁ ν₂) ξ‖ₑ ^ (2 : ℝ)
          ∂(fourierMeasure s)) ^ (1 / (2 : ℝ))
      ≤ (∫⁻ ξ, (‖f₁ ξ‖ₑ + ‖f₂ ξ‖ₑ) ^ (2 : ℝ) ∂(fourierMeasure s)) ^ (1 / (2 : ℝ)) := by
          gcongr with ξ
          exact hpt ξ
    _ ≤ (∫⁻ ξ, ‖f₁ ξ‖ₑ ^ (2 : ℝ) ∂(fourierMeasure s)) ^ (1 / (2 : ℝ)) +
          (∫⁻ ξ, ‖f₂ ξ‖ₑ ^ (2 : ℝ) ∂(fourierMeasure s)) ^ (1 / (2 : ℝ)) :=
        ENNReal.lintegral_Lp_add_le hm1 hm2 (by norm_num)

/-- Convolution sub-additivity of `fourierDiv s` for finite-divergence pairs. -/
theorem fourierDiv_probConv_le {n : ℕ} {s : ℝ} {μ₁ μ₂ ν₁ ν₂ : ProbMeasure n}
    (h₁ : fourierSqEDist s μ₁ ν₁ < ⊤) (h₂ : fourierSqEDist s μ₂ ν₂ < ⊤) :
    fourierDiv s (probConv μ₁ μ₂) (probConv ν₁ ν₂) ≤ fourierDiv s μ₁ ν₁ + fourierDiv s μ₂ ν₂ := by
  have hfin1 : fourierDivEDist s μ₁ ν₁ ≠ ⊤ := by
    rw [fourierDivEDist_def]
    exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) h₁.ne).ne
  have hfin2 : fourierDivEDist s μ₂ ν₂ ≠ ⊤ := by
    rw [fourierDivEDist_def]
    exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) h₂.ne).ne
  rw [fourierDiv_def, fourierDiv_def, fourierDiv_def, ← ENNReal.toReal_add hfin1 hfin2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩)
    (fourierDivEDist_probConv_le_aux s μ₁ μ₂ ν₁ ν₂)

/-- Convolution sub-additivity inequality for `energyDiv (-β)` on the `L^p` density domain. -/
theorem energyDiv_neg_probConv_le {n : ℕ} [NeZero n] {β : ℝ} (hβ0 : 0 < β) (hβn : β < n)
    {μ₁ μ₂ ν₁ ν₂ : ProbMeasure n}
    (hμ₁ : HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) μ₁)
    (hμ₂ : HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) μ₂)
    (hν₁ : HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) ν₁)
    (hν₂ : HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) ν₂) :
    energyDiv (-β) (probConv μ₁ μ₂) (probConv ν₁ ν₂) ≤
      energyDiv (-β) μ₁ ν₁ + energyDiv (-β) μ₂ ν₂ := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (negEnergyExponent n β) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_lt_negEnergyExponent hβ0 hβn).le
  have hconv1 := hμ₁.probConv hp1 hμ₂
  have hconv2 := hν₁.probConv hp1 hν₂
  rw [energyDiv_neg_eq_fourier hβ0 hβn hconv1 hconv2,
    energyDiv_neg_eq_fourier hβ0 hβn hμ₁ hν₁, energyDiv_neg_eq_fourier hβ0 hβn hμ₂ hν₂,
    ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (fourierDiv_probConv_le (fourierSqEDist_lt_top_of_hasDensityInLp hβ0 hβn hμ₁ hν₁)
      (fourierSqEDist_lt_top_of_hasDensityInLp hβ0 hβn hμ₂ hν₂))
    (Real.sqrt_nonneg _)

/-- For `0 < β < n`, `energyDiv (-β)` is convolution sub-additive on the `L^p` density domain. -/
theorem isConvSubadditiveOn_energyDiv_neg {n : ℕ} [NeZero n] {β : ℝ} (hβ0 : 0 < β)
    (hβn : β < n) :
    IsConvSubadditiveOn (energyDiv (-β))
      {μ : ProbMeasure n | HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) μ} :=
  fun _ hμ _ hν _ hρ _ hη ↦ energyDiv_neg_probConv_le hβ0 hβn hμ hρ hν hη

/-- The standard Gaussian `stdGaussianProb n` lies in `HasDensityInLp p` for every `1 ≤ p`. -/
theorem stdGaussianProb_hasDensityInLp (n : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    HasDensityInLp p (stdGaussianProb n) := by
  let φ : EuclidVec n → ℝ := fun x ↦ ∏ i : Fin n, gaussianPDFReal 0 1 (x i)
  have hφ_nn : ∀ x : EuclidVec n, 0 ≤ φ x := fun x ↦
    Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg 0 1 (x i)
  have hφ_meas : Measurable φ :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_gaussianPDFReal 0 1).comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable
  have hpi_eq : Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1) =
      (volume : Measure (Fin n → ℝ)).withDensity
        (fun y ↦ ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal 0 1 (y i))) := by
    refine Measure.pi_eq fun s hs ↦ ?_
    have hint_prod : Integrable
        (fun y : Fin n → ℝ ↦ ∏ i : Fin n, (s i).indicator (gaussianPDFReal 0 1) (y i))
        (volume : Measure (Fin n → ℝ)) := by
      rw [MeasureTheory.volume_pi]
      exact Integrable.fintype_prod fun i ↦ (integrable_gaussianPDFReal 0 1).indicator (hs i)
    have hnn_prod : 0 ≤ᵐ[(volume : Measure (Fin n → ℝ))]
        fun y : Fin n → ℝ ↦ ∏ i : Fin n, (s i).indicator (gaussianPDFReal 0 1) (y i) :=
      .of_forall fun y ↦ Finset.prod_nonneg fun i _ ↦
        Set.indicator_nonneg (fun _ _ ↦ gaussianPDFReal_nonneg 0 1 _) _
    have hset_pi : MeasurableSet (Set.pi Set.univ s) :=
      MeasurableSet.univ_pi fun i ↦ hs i
    have hind_eq (y : Fin n → ℝ) :
        (Set.pi Set.univ s).indicator (fun z : Fin n → ℝ ↦
            ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal 0 1 (z i))) y =
          ENNReal.ofReal (∏ i : Fin n, (s i).indicator (gaussianPDFReal 0 1) (y i)) := by
      by_cases hy : y ∈ Set.pi Set.univ s
      · rw [Set.indicator_of_mem hy]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Set.indicator_of_mem (hy i (mem_univ i))]
      · rw [Set.indicator_of_notMem hy]
        simp only [Set.mem_univ_pi, not_forall] at hy
        obtain ⟨i, hi⟩ := hy
        have hzero : ∏ j : Fin n, (s j).indicator (gaussianPDFReal 0 1) (y j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
        rw [hzero, ENNReal.ofReal_zero]
    rw [withDensity_apply _ hset_pi, ← lintegral_indicator hset_pi]
    simp_rw [hind_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_prod hnn_prod,
      integral_fintype_prod_volume_eq_prod,
      ENNReal.ofReal_prod_of_nonneg fun i _ ↦
        integral_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ gaussianPDFReal_nonneg 0 1 _) _]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [integral_indicator (hs i), gaussianReal_apply_eq_integral 0 one_ne_zero (s i)]
  have hdens : (stdGaussianProb n : Measure (EuclidVec n)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (φ x)) := by
    rw [stdGaussianProb_toMeasure, ← ProbabilityTheory.map_pi_eq_stdGaussian, hpi_eq]
    refine Measure.ext fun s hs ↦ ?_
    have hmeas_toLp : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclidVec n) :=
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable
    rw [Measure.map_apply hmeas_toLp hs, withDensity_apply _ (hs.preimage hmeas_toLp),
      withDensity_apply _ hs, ← lintegral_indicator (hs.preimage hmeas_toLp),
      ← lintegral_indicator hs]
    have hcomp := (PiLp.volume_preserving_toLp (Fin n)).lintegral_comp
      ((ENNReal.measurable_ofReal.comp hφ_meas).indicator hs)
    dsimp only [Function.comp_def] at hcomp
    rw [← hcomp]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : WithLp.toLp 2 y ∈ s <;> simp [hy, φ]
  have hpdf_le (t : ℝ) : gaussianPDFReal 0 1 t ≤ 1 := by
    rw [gaussianPDFReal_def]
    have hsqrt : (1 : ℝ) ≤ √(2 * Real.pi * (1 : ℝ≥0)) := by
      rw [Real.one_le_sqrt]; norm_num; linarith [Real.two_le_pi]
    have hinv : (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ hsqrt
    have hexp : Real.exp (-(t - 0) ^ 2 / (2 * (1 : ℝ≥0))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by norm_num))
    nlinarith [Real.exp_pos (-(t - 0) ^ 2 / (2 * (1 : ℝ≥0)))]
  have hφ_le (x : EuclidVec n) : φ x ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ ↦ gaussianPDFReal_nonneg 0 1 (x i)) fun i _ ↦ hpdf_le (x i)
  have hφ_l1 : ∫⁻ x, ‖φ x‖ₑ ∂volume = 1 := by
    have heq : (fun x ↦ ‖φ x‖ₑ) = fun x ↦ ENNReal.ofReal (φ x) :=
      funext fun x ↦ Real.eNorm_of_nonneg (hφ_nn x)
    rw [heq, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hdens, measure_univ]
  refine ⟨φ, .of_forall hφ_nn, hdens, ?_⟩
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · exact memLp_top_of_bound hφ_meas.aestronglyMeasurable 1 (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hφ_nn x)]; exact hφ_le x)
  · rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (zero_lt_one.trans_le hp).ne'
      hp_top hφ_meas.aestronglyMeasurable]
    have hp_ge1 : 1 ≤ p.toReal := by
      simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).mpr hp
    have hpt (x : EuclidVec n) : ‖φ x‖ₑ ^ p.toReal ≤ ‖φ x‖ₑ := by
      rw [Real.eNorm_of_nonneg (hφ_nn x),
        ENNReal.ofReal_rpow_of_nonneg (hφ_nn x) (zero_le_one.trans hp_ge1)]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_self_of_le_one (hφ_nn x) (hφ_le x) hp_ge1)
    exact (lintegral_mono hpt).trans_lt (by rw [hφ_l1]; exact ENNReal.one_lt_top)

/-- Non-vacuity: `energyDiv (-β)` separates `stdGaussianProb n` from its `2`-dilation. -/
theorem stdGaussianProb_energyDiv_neg_pos {n : ℕ} [NeZero n] {β : ℝ} (hβ0 : 0 < β)
    (hβn : β < n) :
    0 < energyDiv (-β) (stdGaussianProb n) (probScale 2 (stdGaussianProb n)) := by
  let p := ENNReal.ofReal (negEnergyExponent n β)
  have hp1 : 1 ≤ p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_lt_negEnergyExponent hβ0 hβn).le
  have hμ := stdGaussianProb_hasDensityInLp n hp1
  have hν := hμ.probScale (by norm_num : (2 : ℝ) ≠ 0)
  have hne : stdGaussianProb n ≠ probScale 2 (stdGaussianProb n) := fun heq ↦
    probDiagScale_nontrivial (by rw [probDiagScale_const]; exact heq.symm)
  have hnz : energyDiv (-β) (stdGaussianProb n) (probScale 2 (stdGaussianProb n)) ≠ 0 :=
    mt ((isDivMetricOn_energyDiv_neg hβ0 hβn).eq_zero_iff _ hμ _ hν).mp hne
  exact lt_of_le_of_ne (energyDiv_nonneg _ _ _) hnz.symm

end DesiderataAndWitnesses

end Papers.arxiv_2507_11387

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Engels, Ivo Adan, Onno Boxma, Jacques
   Resing, "Polling on a circle with non-uniform batch arrivals", arXiv:2503.04448v1,
   https://arxiv.org/abs/2503.04448v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic
public import Papers.arxiv_2503_04448.ModelTransforms

import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.CompletelyMonotone.Laplace.Convolution
import TauCeti.MeasureTheory.Group.Convolution.Power
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.CompoundPoisson.Moments
import TauCeti.Probability.Distributions.CompoundPoisson.Transforms
import TauCeti.Probability.Moments.ConvolutionPower

/-!
# Batch Work and Thinned Compound Poisson Arrival Work Measures

Canonical work laws supporting the globally gated analysis of `PollingCircle`
(`arXiv:2503.04448`, Section 3): spatially masked service and batch-work laws, compound Poisson
arrival work processes (`arrivalWorkMeasure`, `arrivalMaskedWorkMeasure`), their Laplace–Stieltjes
transforms, and their first and second moments.

## Main declarations

* `Papers.«arxiv-2503.04448».PollingCircle.maskedServiceLaw`, `maskedBatchWorkLaw`, `batchWorkLaw`.
* `Papers.«arxiv-2503.04448».PollingCircle.arrivalMaskedWorkMeasure`, `arrivalWorkMeasure`.
* `Papers.«arxiv-2503.04448».PollingCircle.laplaceTransform_batchWorkLaw`,
  `laplaceTransform_arrivalMaskedWorkMeasure`, `laplaceTransform_arrivalWorkMeasure`.
* `Papers.«arxiv-2503.04448».PollingCircle.integral_coe_arrivalWorkMeasure`,
  `integral_sq_coe_arrivalWorkMeasure`, `integral_coe_arrivalMaskedWorkMeasure`,
  `integral_sq_coe_arrivalMaskedWorkMeasure`.

## Source correspondence

* Section 3 (`main.tex`, lines 118–127, 222–233): compound Poisson
  work LSTs (`eq:phiCEQ1`) and thinned work PGF $\tilde{K}(1 - \Pi(x) + \Pi(x)\phi_B(\omega))$.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2503_04448

namespace PollingCircle

private def coeHom : ℝ≥0 →+ ℝ where
  toFun := (↑)
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma coeHom_apply (x : ℝ≥0) : coeHom x = (x : ℝ) := rfl

private def negCoeHom : ℝ≥0 →+ ℝ where
  toFun b := -(b : ℝ)
  map_zero' := by simp
  map_add' _ _ := by simp [add_comm]

private lemma measurable_coeHom : Measurable (coeHom : ℝ≥0 → ℝ) := measurable_subtype_coe

private lemma measurable_negCoeHom : Measurable (negCoeHom : ℝ≥0 → ℝ) :=
  measurable_subtype_coe.neg

private lemma integrable_coe_of_memLp_two {μ : Measure ℝ≥0} [IsProbabilityMeasure μ]
    (h : MemLp id 2 (μ.map coeHom)) : Integrable (fun x : ℝ≥0 ↦ (x : ℝ)) μ := by
  have : IsProbabilityMeasure (μ.map coeHom) := inferInstance
  exact (integrable_map_measure aestronglyMeasurable_id measurable_coeHom.aemeasurable).mp
    (h.integrable one_le_two)

private lemma integrable_sq_coe_of_memLp_two {μ : Measure ℝ≥0} [IsProbabilityMeasure μ]
    (h : MemLp id 2 (μ.map coeHom)) : Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ 2) μ := by
  have : IsProbabilityMeasure (μ.map coeHom) := inferInstance
  have hs : Integrable (fun y : ℝ ↦ y ^ 2) (μ.map coeHom) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp h
  exact (integrable_map_measure hs.aestronglyMeasurable measurable_coeHom.aemeasurable).mp hs

private lemma memLp_two_map_coe_of_integrable_sq {μ : Measure ℝ≥0} [IsProbabilityMeasure μ]
    (h : Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ 2) μ) : MemLp id 2 (μ.map coeHom) := by
  have : IsProbabilityMeasure (μ.map coeHom) := inferInstance
  refine (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr ?_
  exact (integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable
    measurable_coeHom.aemeasurable).mpr h

private lemma integral_coe_eq_integral_map (μ : Measure ℝ≥0) :
    ∫ w : ℝ≥0, (w : ℝ) ∂μ = ∫ x : ℝ, x ∂(μ.map coeHom) :=
  (integral_map measurable_coeHom.aemeasurable (f := id) aestronglyMeasurable_id).symm

private lemma integral_sq_coe_eq_integral_map (μ : Measure ℝ≥0) :
    ∫ w : ℝ≥0, (w : ℝ) ^ 2 ∂μ = ∫ x : ℝ, x ^ 2 ∂(μ.map coeHom) :=
  (integral_map measurable_coeHom.aemeasurable (f := fun x : ℝ ↦ x ^ 2)
    (measurable_id.pow_const 2).aestronglyMeasurable).symm

private lemma laplaceTransform_convolutionPower (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (n : ℕ) (ω : ℝ) :
    TauCeti.laplaceTransform (μ.convolutionPower n) ω = TauCeti.laplaceTransform μ ω ^ n := by
  induction n with
  | zero => simp [Measure.convolutionPower_zero]
  | succ n ih =>
      rw [Measure.convolutionPower_succ, TauCeti.laplaceTransform_conv, ih, pow_succ]

/-- Arrival rate $\lambda > 0$ coerced to `ℝ≥0`. -/
def lamNNReal (pc : PollingCircle) : ℝ≥0 := ⟨pc.lam, pc.hlam.le⟩

@[simp]
theorem coe_lamNNReal (pc : PollingCircle) : (pc.lamNNReal : ℝ) = pc.lam := by
  rw [lamNNReal]; rfl

/-! ### Masked Service Law and Batch Work Law -/

/-- Customer service work masked by an independent thinning probability `u ∈ [0, 1]`
(representing $\mathbf{1}_{X \le x} B$ when $u = \Pi(x)$). -/
def maskedServiceLaw (pc : PollingCircle) (u : ℝ) : Measure ℝ≥0 :=
  ENNReal.ofReal (1 - max 0 (min 1 u)) • Measure.dirac (0 : ℝ≥0) +
    ENNReal.ofReal (max 0 (min 1 u)) • pc.serviceLaw

/-- Definitional formula for `PollingCircle.maskedServiceLaw`. -/
theorem maskedServiceLaw_def (pc : PollingCircle) (u : ℝ) :
    pc.maskedServiceLaw u =
      ENNReal.ofReal (1 - max 0 (min 1 u)) • Measure.dirac (0 : ℝ≥0) +
        ENNReal.ofReal (max 0 (min 1 u)) • pc.serviceLaw := (rfl)

@[simp]
theorem maskedServiceLaw_zero (pc : PollingCircle) :
    pc.maskedServiceLaw 0 = Measure.dirac (0 : ℝ≥0) := by
  rw [maskedServiceLaw_def]
  have h1 : max (0 : ℝ) (min 1 0) = 0 := by norm_num
  rw [h1]; simp

@[simp]
theorem maskedServiceLaw_one (pc : PollingCircle) :
    pc.maskedServiceLaw 1 = pc.serviceLaw := by
  rw [maskedServiceLaw_def]
  have h1 : max (0 : ℝ) (min 1 1) = 1 := by norm_num
  rw [h1]; simp

/-- `pc.maskedServiceLaw u` is a probability measure for every `u : ℝ`. -/
instance instIsProbabilityMeasureMaskedServiceLaw (pc : PollingCircle) (u : ℝ) :
    IsProbabilityMeasure (pc.maskedServiceLaw u) := by
  refine ⟨?_⟩
  have h0 : 0 ≤ max 0 (min 1 u) := le_max_left 0 _
  have h1 : max 0 (min 1 u) ≤ 1 := max_le zero_le_one (min_le_left 1 u)
  rw [maskedServiceLaw_def, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr h1) h0]
  simp

/-- Spatial thinning identity: the work $\mathbf{1}_{X \le x} B$ of a customer with location
$X \sim \pi$ and independent service $B$ has law `pc.maskedServiceLaw (pc.arrivalCDF x)`. -/
theorem maskedServiceLaw_eq_arrival_prod_map (pc : PollingCircle) (x : ℝ) :
    (pc.arrivalMeasure.prod pc.serviceLaw).map
        (fun p : ℝ × ℝ≥0 ↦ if p.1 ≤ x then p.2 else 0) =
      pc.maskedServiceLaw (pc.arrivalCDF x) := by
  let f : ℝ × ℝ≥0 → ℝ≥0 := fun p ↦ if p.1 ≤ x then p.2 else 0
  have hf : Measurable f := Measurable.ite
    (measurableSet_le measurable_fst measurable_const) measurable_snd measurable_const
  ext s hs
  rw [Measure.map_apply hf hs, Measure.prod_apply (hf hs)]
  have hslice : (fun a : ℝ ↦ pc.serviceLaw (Prod.mk a ⁻¹' (f ⁻¹' s))) =
      fun a ↦ Set.indicator (Set.Iic x) (fun _ ↦ pc.serviceLaw s) a +
        Set.indicator (Set.Iic x)ᶜ (fun _ ↦ Measure.dirac (0 : ℝ≥0) s) a := by
    ext a
    by_cases ha : a ≤ x
    · have hp : Prod.mk a ⁻¹' (f ⁻¹' s) = s := by ext b; simp [f, ha]
      simp [ha, Set.mem_Iic, hp]
    · have hp : Prod.mk a ⁻¹' (f ⁻¹' s) = {b : ℝ≥0 | (0 : ℝ≥0) ∈ s} := by ext b; simp [f, ha]
      have h0s : pc.serviceLaw {b : ℝ≥0 | (0 : ℝ≥0) ∈ s} = Measure.dirac (0 : ℝ≥0) s := by
        rw [Measure.dirac_apply' _ hs]
        by_cases h0 : (0 : ℝ≥0) ∈ s <;> simp [h0]
      have ha' : a ∉ Set.Iic x := ha
      rw [hp, h0s, Set.indicator_of_notMem ha', Set.indicator_of_mem ha', zero_add]
  rw [hslice, lintegral_add_left (measurable_const.indicator measurableSet_Iic) _,
    lintegral_indicator measurableSet_Iic, lintegral_indicator measurableSet_Iic.compl,
    setLIntegral_const, setLIntegral_const]
  have hμ_le : pc.arrivalMeasure (Set.Iic x) = ENNReal.ofReal (pc.arrivalCDF x) := by
    rw [arrivalCDF_def, ProbabilityTheory.cdf_eq_real, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hμ_gt : pc.arrivalMeasure (Set.Iic x)ᶜ = ENNReal.ofReal (1 - pc.arrivalCDF x) := by
    rw [measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ, hμ_le,
      ENNReal.ofReal_sub _ (pc.arrivalCDF_nonneg x)]; simp
  have h01' : max 0 (min 1 (pc.arrivalCDF x)) = pc.arrivalCDF x := by
    rw [min_eq_right (pc.arrivalCDF_le_one x), max_eq_right (pc.arrivalCDF_nonneg x)]
  rw [maskedServiceLaw_def, h01', hμ_le, hμ_gt, add_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul, add_comm]
  ring_nf

/-- Laplace–Stieltjes transform of `pc.maskedServiceLaw u` for `u ∈ [0, 1]` and `0 ≤ ω`. -/
theorem laplaceTransform_maskedServiceLaw (pc : PollingCircle) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    {ω : ℝ} (hω : 0 ≤ ω) :
    TauCeti.laplaceTransform (pc.maskedServiceLaw u) ω = 1 - u + u * pc.lstB ω := by
  have h01 : max 0 (min 1 u) = u := by rw [min_eq_right hu.2, max_eq_right hu.1]
  rw [maskedServiceLaw_def, h01, TauCeti.laplaceTransform_add_measure _ _
      ((TauCeti.integrable_exp_neg_mul _ hω).smul_measure ENNReal.ofReal_ne_top)
      ((TauCeti.integrable_exp_neg_mul _ hω).smul_measure ENNReal.ofReal_ne_top),
    TauCeti.laplaceTransform_smul_measure, TauCeti.laplaceTransform_smul_measure,
    TauCeti.laplaceTransform_dirac, ENNReal.toReal_ofReal (sub_nonneg.mpr hu.2),
    ENNReal.toReal_ofReal hu.1, lstB_def]
  simp

/-- Integrability of `(b : ℝ)` under `pc.maskedServiceLaw u`. -/
lemma integrable_coe_maskedServiceLaw (pc : PollingCircle) (u : ℝ) :
    Integrable (fun b : ℝ≥0 ↦ (b : ℝ)) (pc.maskedServiceLaw u) := by
  rw [maskedServiceLaw_def]
  exact ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top).add_measure
    (pc.integrable_coe_serviceLaw.smul_measure ENNReal.ofReal_ne_top)

/-- Integrability of `(b : ℝ) ^ 2` under `pc.maskedServiceLaw u`. -/
lemma integrable_sq_coe_maskedServiceLaw (pc : PollingCircle) (u : ℝ) :
    Integrable (fun b : ℝ≥0 ↦ (b : ℝ) ^ 2) (pc.maskedServiceLaw u) := by
  rw [maskedServiceLaw_def]
  exact ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top).add_measure
    (pc.hservice_sq.smul_measure ENNReal.ofReal_ne_top)

/-- Mean of `pc.maskedServiceLaw u` for `u ∈ [0, 1]`. -/
theorem integral_coe_maskedServiceLaw (pc : PollingCircle) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ∫ b : ℝ≥0, (b : ℝ) ∂pc.maskedServiceLaw u = u * pc.meanService := by
  have h01 : max 0 (min 1 u) = u := by rw [min_eq_right hu.2, max_eq_right hu.1]
  rw [maskedServiceLaw_def, h01, integral_add_measure
      ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
      (pc.integrable_coe_serviceLaw.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal hu.1, smul_eq_mul, ← meanService_def]
  simp

/-- Second moment of `pc.maskedServiceLaw u` for `u ∈ [0, 1]`. -/
theorem integral_sq_coe_maskedServiceLaw (pc : PollingCircle) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ∫ b : ℝ≥0, (b : ℝ) ^ 2 ∂pc.maskedServiceLaw u = u * pc.secondService := by
  have h01 : max 0 (min 1 u) = u := by rw [min_eq_right hu.2, max_eq_right hu.1]
  rw [maskedServiceLaw_def, h01, integral_add_measure
      ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
      (pc.hservice_sq.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal hu.1, smul_eq_mul, ← secondService_def]
  simp

/-- Law of the total work contributed by a batch after thinning each customer
with probability `u`. -/
def maskedBatchWorkLaw (pc : PollingCircle) (u : ℝ) : Measure ℝ≥0 :=
  pc.batchLaw.bind (pc.maskedServiceLaw u).convolutionPower

/-- Definitional formula for `PollingCircle.maskedBatchWorkLaw`. -/
theorem maskedBatchWorkLaw_def (pc : PollingCircle) (u : ℝ) :
    pc.maskedBatchWorkLaw u = pc.batchLaw.bind (pc.maskedServiceLaw u).convolutionPower := (rfl)

/-- Law of the total service work $W_{\mathrm{batch}} = \sum_{j=1}^K B_j$ of an arriving batch. -/
def batchWorkLaw (pc : PollingCircle) : Measure ℝ≥0 :=
  pc.batchLaw.bind pc.serviceLaw.convolutionPower

/-- Definitional formula for `PollingCircle.batchWorkLaw`. -/
theorem batchWorkLaw_def (pc : PollingCircle) :
    pc.batchWorkLaw = pc.batchLaw.bind pc.serviceLaw.convolutionPower := (rfl)

/-- `pc.batchWorkLaw` equals `pc.maskedBatchWorkLaw 1`. -/
theorem batchWorkLaw_eq_maskedBatchWorkLaw_one (pc : PollingCircle) :
    pc.batchWorkLaw = pc.maskedBatchWorkLaw 1 := by
  rw [batchWorkLaw_def, maskedBatchWorkLaw_def, maskedServiceLaw_one]

/-- `pc.maskedBatchWorkLaw u` is a probability measure. -/
instance instIsProbabilityMeasureMaskedBatchWorkLaw (pc : PollingCircle) (u : ℝ) :
    IsProbabilityMeasure (pc.maskedBatchWorkLaw u) :=
  MeasureTheory.isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
    (ae_of_all _ fun _ ↦ inferInstance)

/-- `pc.batchWorkLaw` is a probability measure. -/
instance instIsProbabilityMeasureBatchWorkLaw (pc : PollingCircle) :
    IsProbabilityMeasure pc.batchWorkLaw := by
  rw [batchWorkLaw_eq_maskedBatchWorkLaw_one]; infer_instance

/-- Laplace–Stieltjes transform of `pc.maskedBatchWorkLaw u` equals
$\tilde{K}(1 - u + u \phi_B(\omega))$ for `u ∈ [0, 1]` and `0 ≤ ω`. -/
theorem laplaceTransform_maskedBatchWorkLaw (pc : PollingCircle) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) {ω : ℝ} (hω : 0 ≤ ω) :
    TauCeti.laplaceTransform (pc.maskedBatchWorkLaw u) ω = pc.pgfK (1 - u + u * pc.lstB ω) := by
  have := pc.instIsProbabilityMeasureMaskedBatchWorkLaw u
  rw [maskedBatchWorkLaw_def] at this ⊢
  rw [TauCeti.laplaceTransform_apply, Measure.integral_bind Measurable.of_discrete.aemeasurable
      (TauCeti.integrable_exp_neg_mul _ hω)]
  simp_rw [← TauCeti.laplaceTransform_apply, laplaceTransform_convolutionPower,
    pc.laplaceTransform_maskedServiceLaw hu hω]
  rw [pgfK_def, TauCeti.Probability.pgf_def]; rfl

/-- Laplace–Stieltjes transform of a batch's total work equals $\tilde{K}(\phi_B(\omega))$
for `0 ≤ ω`. -/
theorem laplaceTransform_batchWorkLaw (pc : PollingCircle) {ω : ℝ} (hω : 0 ≤ ω) :
    TauCeti.laplaceTransform pc.batchWorkLaw ω = pc.pgfK (pc.lstB ω) := by
  simpa [batchWorkLaw_eq_maskedBatchWorkLaw_one] using
    pc.laplaceTransform_maskedBatchWorkLaw (u := 1) ⟨zero_le_one, le_rfl⟩ hω

private lemma map_coe_maskedBatchWorkLaw (pc : PollingCircle) (u : ℝ) :
    (pc.maskedBatchWorkLaw u).map coeHom =
      pc.batchLaw.bind ((pc.maskedServiceLaw u).map coeHom).convolutionPower := by
  rw [maskedBatchWorkLaw_def,
    Measure.map_bind Measurable.of_discrete.aemeasurable measurable_coeHom.aemeasurable]
  congr 1; funext k
  exact Measure.map_convolutionPower (pc.maskedServiceLaw u) coeHom measurable_coeHom k

private lemma memLp_two_map_coe_maskedBatchWorkLaw (pc : PollingCircle) (u : ℝ) :
    MemLp id 2 ((pc.maskedBatchWorkLaw u).map coeHom) := by
  let μ : Measure ℝ := (pc.maskedServiceLaw u).map coeHom
  have hμ_l2 : MemLp id 2 μ :=
    memLp_two_map_coe_of_integrable_sq (pc.integrable_sq_coe_maskedServiceLaw u)
  have hmap : (pc.maskedBatchWorkLaw u).map coeHom = pc.batchLaw.bind μ.convolutionPower :=
    pc.map_coe_maskedBatchWorkLaw u
  rw [hmap, Measure.memLp_two_bind_iff Measurable.of_discrete aestronglyMeasurable_id]
  refine ⟨ae_of_all _ fun k ↦ μ.memLp_id_convolutionPower hμ_l2 k, ?_⟩
  have hpow_int : ∀ k : ℕ, ∫ x : ℝ, ‖x‖ ^ 2 ∂(μ.convolutionPower k) =
      (k : ℝ) * variance id μ + ((k : ℝ) * ∫ x : ℝ, x ∂μ) ^ 2 := fun k ↦ by
    have hk_l2 := μ.memLp_id_convolutionPower hμ_l2 k
    have hvar : variance id (μ.convolutionPower k) = (k : ℝ) * variance id μ := by
      rw [← covariance_self hk_l2.aestronglyMeasurable.aemeasurable,
        ← covariance_self hμ_l2.aestronglyMeasurable.aemeasurable]
      exact μ.covariance_convolutionPower (ContinuousLinearMap.id ℝ ℝ)
        (ContinuousLinearMap.id ℝ ℝ) hμ_l2 hμ_l2 k
    have hsub := variance_eq_sub hk_l2
    dsimp only [Pi.pow_apply, id_eq] at hsub
    have hmean : ∫ x : ℝ, x ∂(μ.convolutionPower k) = (k : ℝ) * ∫ x : ℝ, x ∂μ := by
      rw [μ.integral_id_convolutionPower (hμ_l2.integrable one_le_two), nsmul_eq_mul]
    rw [hmean] at hsub
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [hsub, hvar]
  dsimp only [id_eq]
  simp_rw [hpow_int]
  refine (pc.integrable_natCast_batchLaw.mul_const (variance id μ)).add ?_
  have heq : (fun k : ℕ ↦ ((k : ℝ) * ∫ x : ℝ, x ∂μ) ^ 2) =
      fun k : ℕ ↦ (k : ℝ) ^ 2 * (∫ x : ℝ, x ∂μ) ^ 2 := by ext k; ring
  rw [heq]; exact pc.hbatch_sq.mul_const _

/-- Integrability of `(w : ℝ)` under `pc.maskedBatchWorkLaw u`. -/
lemma integrable_coe_maskedBatchWorkLaw (pc : PollingCircle) (u : ℝ) :
    Integrable (fun w : ℝ≥0 ↦ (w : ℝ)) (pc.maskedBatchWorkLaw u) :=
  integrable_coe_of_memLp_two (pc.memLp_two_map_coe_maskedBatchWorkLaw u)

/-- Integrability of `(w : ℝ) ^ 2` under `pc.maskedBatchWorkLaw u`. -/
lemma integrable_sq_coe_maskedBatchWorkLaw (pc : PollingCircle) (u : ℝ) :
    Integrable (fun w : ℝ≥0 ↦ (w : ℝ) ^ 2) (pc.maskedBatchWorkLaw u) :=
  integrable_sq_coe_of_memLp_two (pc.memLp_two_map_coe_maskedBatchWorkLaw u)

/-- Mean of `pc.maskedBatchWorkLaw u` for `u ∈ [0, 1]`. -/
theorem integral_coe_maskedBatchWorkLaw (pc : PollingCircle) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ∫ w : ℝ≥0, (w : ℝ) ∂pc.maskedBatchWorkLaw u = u * pc.meanBatch * pc.meanService := by
  let μ : Measure ℝ := (pc.maskedServiceLaw u).map coeHom
  have hμ_l2 : MemLp id 2 μ :=
    memLp_two_map_coe_of_integrable_sq (pc.integrable_sq_coe_maskedServiceLaw u)
  have hmap : (pc.maskedBatchWorkLaw u).map coeHom = pc.batchLaw.bind μ.convolutionPower :=
    pc.map_coe_maskedBatchWorkLaw u
  rw [integral_coe_eq_integral_map, hmap,
    Measure.integral_bind Measurable.of_discrete.aemeasurable
      (hmap ▸ (pc.memLp_two_map_coe_maskedBatchWorkLaw u).integrable one_le_two)]
  simp_rw [μ.integral_id_convolutionPower (hμ_l2.integrable one_le_two), nsmul_eq_mul]
  rw [integral_mul_const, ← meanBatch_def]
  have hμ_mean : ∫ x : ℝ, x ∂μ = u * pc.meanService := by
    rw [← integral_coe_eq_integral_map]; exact pc.integral_coe_maskedServiceLaw hu
  rw [hμ_mean]; ring

/-- Second moment of `pc.maskedBatchWorkLaw u` for `u ∈ [0, 1]`. -/
theorem integral_sq_coe_maskedBatchWorkLaw (pc : PollingCircle) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ∫ w : ℝ≥0, (w : ℝ) ^ 2 ∂pc.maskedBatchWorkLaw u =
      pc.meanBatch * (u * pc.secondService) + pc.secondFactBatch * (u * pc.meanService) ^ 2 := by
  let μ : Measure ℝ := (pc.maskedServiceLaw u).map coeHom
  have hμ_l2 : MemLp id 2 μ :=
    memLp_two_map_coe_of_integrable_sq (pc.integrable_sq_coe_maskedServiceLaw u)
  have hsq_l2 : Integrable (fun x : ℝ ↦ x ^ 2) ((pc.maskedBatchWorkLaw u).map coeHom) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp
      (pc.memLp_two_map_coe_maskedBatchWorkLaw u)
  have hmap : (pc.maskedBatchWorkLaw u).map coeHom = pc.batchLaw.bind μ.convolutionPower :=
    pc.map_coe_maskedBatchWorkLaw u
  rw [integral_sq_coe_eq_integral_map, hmap,
    Measure.integral_bind Measurable.of_discrete.aemeasurable (hmap ▸ hsq_l2)]
  have hμ_m : ∫ x : ℝ, x ∂μ = u * pc.meanService := by
    rw [← integral_coe_eq_integral_map]; exact pc.integral_coe_maskedServiceLaw hu
  have hμ_s : ∫ x : ℝ, x ^ 2 ∂μ = u * pc.secondService := by
    rw [← integral_sq_coe_eq_integral_map]; exact pc.integral_sq_coe_maskedServiceLaw hu
  have hvar_μ : variance id μ = u * pc.secondService - (u * pc.meanService) ^ 2 := by
    rw [variance_eq_sub hμ_l2]; dsimp only [Pi.pow_apply, id_eq]; rw [hμ_s, hμ_m]
  have hpow_int : ∀ k : ℕ, ∫ x : ℝ, x ^ 2 ∂(μ.convolutionPower k) =
      (k : ℝ) * (u * pc.secondService) +
        (k : ℝ) * ((k : ℝ) - 1) * (u * pc.meanService) ^ 2 := fun k ↦ by
    have hk_l2 := μ.memLp_id_convolutionPower hμ_l2 k
    have hvar : variance id (μ.convolutionPower k) = (k : ℝ) * variance id μ := by
      rw [← covariance_self hk_l2.aestronglyMeasurable.aemeasurable,
        ← covariance_self hμ_l2.aestronglyMeasurable.aemeasurable]
      exact μ.covariance_convolutionPower (ContinuousLinearMap.id ℝ ℝ)
        (ContinuousLinearMap.id ℝ ℝ) hμ_l2 hμ_l2 k
    have hsub := variance_eq_sub hk_l2
    dsimp only [Pi.pow_apply, id_eq] at hsub
    have hmean : ∫ x : ℝ, x ∂(μ.convolutionPower k) = (k : ℝ) * (u * pc.meanService) := by
      rw [μ.integral_id_convolutionPower (hμ_l2.integrable one_le_two), nsmul_eq_mul, hμ_m]
    rw [hmean] at hsub
    rw [hvar, hvar_μ] at hsub
    linarith
  simp_rw [hpow_int]
  rw [integral_add (pc.integrable_natCast_batchLaw.mul_const _)
      (pc.integrable_secondFact_batchLaw.mul_const _),
    integral_mul_const, integral_mul_const, ← meanBatch_def, ← secondFactBatch_def]

/-- Integrability of `(w : ℝ)` under `pc.batchWorkLaw`. -/
lemma integrable_coe_batchWorkLaw (pc : PollingCircle) :
    Integrable (fun w : ℝ≥0 ↦ (w : ℝ)) pc.batchWorkLaw := by
  rw [batchWorkLaw_eq_maskedBatchWorkLaw_one]; exact pc.integrable_coe_maskedBatchWorkLaw 1

/-- Integrability of `(w : ℝ) ^ 2` under `pc.batchWorkLaw`. -/
lemma integrable_sq_coe_batchWorkLaw (pc : PollingCircle) :
    Integrable (fun w : ℝ≥0 ↦ (w : ℝ) ^ 2) pc.batchWorkLaw := by
  rw [batchWorkLaw_eq_maskedBatchWorkLaw_one]; exact pc.integrable_sq_coe_maskedBatchWorkLaw 1

/-- Mean total work $\mathbb{E}[K]\mathbb{E}[B]$ of an arriving batch. -/
theorem integral_coe_batchWorkLaw (pc : PollingCircle) :
    ∫ w : ℝ≥0, (w : ℝ) ∂pc.batchWorkLaw = pc.meanBatch * pc.meanService := by
  simpa [batchWorkLaw_eq_maskedBatchWorkLaw_one] using
    pc.integral_coe_maskedBatchWorkLaw (u := 1) ⟨zero_le_one, le_rfl⟩

/-- Second moment $\mathbb{E}[K]\mathbb{E}[B^2] + \mathbb{E}[K(K-1)]\mathbb{E}[B]^2$ of a batch's
total service work. -/
theorem integral_sq_coe_batchWorkLaw (pc : PollingCircle) :
    ∫ w : ℝ≥0, (w : ℝ) ^ 2 ∂pc.batchWorkLaw =
      pc.meanBatch * pc.secondService + pc.secondFactBatch * pc.meanService ^ 2 := by
  simpa [batchWorkLaw_eq_maskedBatchWorkLaw_one] using
    pc.integral_sq_coe_maskedBatchWorkLaw (u := 1) ⟨zero_le_one, le_rfl⟩

/-! ### Compound Poisson Arrival Work Processes -/

/-- Compound Poisson work arriving in time `t` after spatially thinning customers with probability
`u ∈ [0, 1]`. -/
def arrivalMaskedWorkMeasure (pc : PollingCircle) (u : ℝ) (t : ℝ≥0) : Measure ℝ≥0 :=
  TauCeti.Probability.compoundPoissonMeasure (t * pc.lamNNReal) (pc.maskedBatchWorkLaw u)

/-- Definitional formula for `PollingCircle.arrivalMaskedWorkMeasure`. -/
theorem arrivalMaskedWorkMeasure_def (pc : PollingCircle) (u : ℝ) (t : ℝ≥0) :
    pc.arrivalMaskedWorkMeasure u t =
      TauCeti.Probability.compoundPoissonMeasure (t * pc.lamNNReal) (pc.maskedBatchWorkLaw u) :=
  (rfl)

/-- Compound Poisson total work arriving during an interval of length `t`. -/
def arrivalWorkMeasure (pc : PollingCircle) (t : ℝ≥0) : Measure ℝ≥0 :=
  TauCeti.Probability.compoundPoissonMeasure (t * pc.lamNNReal) pc.batchWorkLaw

/-- Definitional formula for `PollingCircle.arrivalWorkMeasure`. -/
theorem arrivalWorkMeasure_def (pc : PollingCircle) (t : ℝ≥0) :
    pc.arrivalWorkMeasure t =
      TauCeti.Probability.compoundPoissonMeasure (t * pc.lamNNReal) pc.batchWorkLaw := (rfl)

/-- `pc.arrivalWorkMeasure t` equals `pc.arrivalMaskedWorkMeasure 1 t`. -/
theorem arrivalWorkMeasure_eq_arrivalMaskedWorkMeasure_one (pc : PollingCircle) (t : ℝ≥0) :
    pc.arrivalWorkMeasure t = pc.arrivalMaskedWorkMeasure 1 t := by
  rw [arrivalWorkMeasure_def, arrivalMaskedWorkMeasure_def,
    batchWorkLaw_eq_maskedBatchWorkLaw_one]

/-- `pc.arrivalMaskedWorkMeasure u t` is a probability measure. -/
instance instIsProbabilityMeasureArrivalMaskedWorkMeasure (pc : PollingCircle) (u : ℝ)
    (t : ℝ≥0) : IsProbabilityMeasure (pc.arrivalMaskedWorkMeasure u t) := by
  rw [arrivalMaskedWorkMeasure_def]; infer_instance

/-- `pc.arrivalWorkMeasure t` is a probability measure. -/
instance instIsProbabilityMeasureArrivalWorkMeasure (pc : PollingCircle) (t : ℝ≥0) :
    IsProbabilityMeasure (pc.arrivalWorkMeasure t) := by
  rw [arrivalWorkMeasure_def]; infer_instance

/-- Measurability of `t ↦ pc.arrivalMaskedWorkMeasure u t`. -/
@[fun_prop]
lemma measurable_arrivalMaskedWorkMeasure (pc : PollingCircle) (u : ℝ) :
    Measurable (pc.arrivalMaskedWorkMeasure u) :=
  (TauCeti.Probability.measurable_compoundPoissonMeasure _).comp
    (measurable_id.mul measurable_const)

/-- Measurability of `t ↦ pc.arrivalWorkMeasure t`. -/
@[fun_prop]
lemma measurable_arrivalWorkMeasure (pc : PollingCircle) : Measurable pc.arrivalWorkMeasure :=
  (TauCeti.Probability.measurable_compoundPoissonMeasure _).comp
    (measurable_id.mul measurable_const)

/-- Laplace–Stieltjes transform of thinned compound Poisson work arriving in time `t`. -/
theorem laplaceTransform_arrivalMaskedWorkMeasure (pc : PollingCircle) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (t : ℝ≥0) {ω : ℝ} (hω : 0 ≤ ω) :
    TauCeti.laplaceTransform (pc.arrivalMaskedWorkMeasure u t) ω =
      Real.exp (-((t : ℝ) * pc.lam * (1 - pc.pgfK (1 - u + u * pc.lstB ω)))) := by
  rw [arrivalMaskedWorkMeasure_def, TauCeti.laplaceTransform_eq_mgf]
  have hmem : ω ∈ integrableExpSet negCoeHom
      (TauCeti.Probability.compoundPoissonMeasure (t * pc.lamNNReal)
        (pc.maskedBatchWorkLaw u)) :=
    TauCeti.Probability.integrable_exp_mul_compoundPoissonMeasure _ measurable_negCoeHom
      (by simpa [negCoeHom, mul_neg] using TauCeti.integrable_exp_neg_mul _ hω)
  have hmgf := TauCeti.Probability.mgf_compoundPoissonMeasure (t * pc.lamNNReal)
    measurable_negCoeHom hmem
  have heq_m : mgf (fun p : ℝ≥0 ↦ -(p : ℝ))
      (TauCeti.Probability.compoundPoissonMeasure (t * pc.lamNNReal)
        (pc.maskedBatchWorkLaw u)) ω =
      mgf negCoeHom (TauCeti.Probability.compoundPoissonMeasure (t * pc.lamNNReal)
        (pc.maskedBatchWorkLaw u)) ω := rfl
  have hμ_m : mgf negCoeHom (pc.maskedBatchWorkLaw u) ω =
      TauCeti.laplaceTransform (pc.maskedBatchWorkLaw u) ω := by
    rw [TauCeti.laplaceTransform_eq_mgf]; rfl
  rw [heq_m, hmgf, hμ_m, pc.laplaceTransform_maskedBatchWorkLaw hu hω, NNReal.coe_mul,
    coe_lamNNReal]
  congr 1; ring

/-- Laplace–Stieltjes transform of total compound Poisson work arriving in time `t`. -/
theorem laplaceTransform_arrivalWorkMeasure (pc : PollingCircle) (t : ℝ≥0) {ω : ℝ} (hω : 0 ≤ ω) :
    TauCeti.laplaceTransform (pc.arrivalWorkMeasure t) ω =
      Real.exp (-((t : ℝ) * pc.lam * (1 - pc.pgfK (pc.lstB ω)))) := by
  simpa [arrivalWorkMeasure_eq_arrivalMaskedWorkMeasure_one] using
    pc.laplaceTransform_arrivalMaskedWorkMeasure (u := 1) ⟨zero_le_one, le_rfl⟩ t hω

private lemma memLp_two_map_coe_arrivalMaskedWorkMeasure (pc : PollingCircle) (u : ℝ)
    (t : ℝ≥0) : MemLp id 2 ((pc.arrivalMaskedWorkMeasure u t).map coeHom) := by
  rw [arrivalMaskedWorkMeasure_def,
    TauCeti.Probability.map_compoundPoissonMeasure _ _ coeHom measurable_coeHom]
  exact TauCeti.Probability.memLp_two_id_compoundPoissonMeasure
    (pc.memLp_two_map_coe_maskedBatchWorkLaw u) _

/-- Integrability of `(w : ℝ)` under `pc.arrivalMaskedWorkMeasure u t`. -/
lemma integrable_coe_arrivalMaskedWorkMeasure (pc : PollingCircle) (u : ℝ) (t : ℝ≥0) :
    Integrable (fun w : ℝ≥0 ↦ (w : ℝ)) (pc.arrivalMaskedWorkMeasure u t) :=
  integrable_coe_of_memLp_two (pc.memLp_two_map_coe_arrivalMaskedWorkMeasure u t)

/-- Integrability of `(w : ℝ) ^ 2` under `pc.arrivalMaskedWorkMeasure u t`. -/
lemma integrable_sq_coe_arrivalMaskedWorkMeasure (pc : PollingCircle) (u : ℝ) (t : ℝ≥0) :
    Integrable (fun w : ℝ≥0 ↦ (w : ℝ) ^ 2) (pc.arrivalMaskedWorkMeasure u t) :=
  integrable_sq_coe_of_memLp_two (pc.memLp_two_map_coe_arrivalMaskedWorkMeasure u t)

/-- Integrability of `(w : ℝ)` under `pc.arrivalWorkMeasure t`. -/
lemma integrable_coe_arrivalWorkMeasure (pc : PollingCircle) (t : ℝ≥0) :
    Integrable (fun w : ℝ≥0 ↦ (w : ℝ)) (pc.arrivalWorkMeasure t) := by
  rw [arrivalWorkMeasure_eq_arrivalMaskedWorkMeasure_one]
  exact pc.integrable_coe_arrivalMaskedWorkMeasure 1 t

/-- Integrability of `(w : ℝ) ^ 2` under `pc.arrivalWorkMeasure t`. -/
lemma integrable_sq_coe_arrivalWorkMeasure (pc : PollingCircle) (t : ℝ≥0) :
    Integrable (fun w : ℝ≥0 ↦ (w : ℝ) ^ 2) (pc.arrivalWorkMeasure t) := by
  rw [arrivalWorkMeasure_eq_arrivalMaskedWorkMeasure_one]
  exact pc.integrable_sq_coe_arrivalMaskedWorkMeasure 1 t

/-- Mean thinned work arriving during time `t`: $\rho u t$. -/
theorem integral_coe_arrivalMaskedWorkMeasure (pc : PollingCircle) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (t : ℝ≥0) :
    ∫ w : ℝ≥0, (w : ℝ) ∂pc.arrivalMaskedWorkMeasure u t = (t : ℝ) * pc.rho * u := by
  let μ : Measure ℝ := (pc.maskedBatchWorkLaw u).map coeHom
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hμ_l1 : Integrable id μ := (pc.memLp_two_map_coe_maskedBatchWorkLaw u).integrable one_le_two
  have hmap : (pc.arrivalMaskedWorkMeasure u t).map coeHom =
      TauCeti.Probability.compoundPoissonMeasure (t * pc.lamNNReal) μ := by
    rw [arrivalMaskedWorkMeasure_def,
      TauCeti.Probability.map_compoundPoissonMeasure _ _ coeHom measurable_coeHom]
  have hμ_mean : ∫ x : ℝ, x ∂μ = u * pc.meanBatch * pc.meanService := by
    rw [← integral_coe_eq_integral_map]; exact pc.integral_coe_maskedBatchWorkLaw hu
  calc ∫ w : ℝ≥0, (w : ℝ) ∂pc.arrivalMaskedWorkMeasure u t
        = ∫ x : ℝ, x ∂((pc.arrivalMaskedWorkMeasure u t).map coeHom) :=
          integral_coe_eq_integral_map _
    _ = ((t * pc.lamNNReal : ℝ≥0) : ℝ) * ∫ x : ℝ, x ∂μ := by
          rw [hmap, TauCeti.Probability.integral_id_compoundPoissonMeasure (t * pc.lamNNReal),
            smul_eq_mul]
    _ = (t : ℝ) * pc.lam * (u * pc.meanBatch * pc.meanService) := by
          rw [hμ_mean, NNReal.coe_mul, coe_lamNNReal]
    _ = (t : ℝ) * pc.rho * u := by rw [rho_def]; ring

/-- Second moment of thinned compound Poisson work arriving during time `t`. -/
theorem integral_sq_coe_arrivalMaskedWorkMeasure (pc : PollingCircle) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (t : ℝ≥0) :
    ∫ w : ℝ≥0, (w : ℝ) ^ 2 ∂pc.arrivalMaskedWorkMeasure u t =
      (t : ℝ) * pc.lam *
        (pc.meanBatch * (u * pc.secondService) + pc.secondFactBatch * (u * pc.meanService) ^ 2) +
        ((t : ℝ) * pc.rho * u) ^ 2 := by
  let μ : Measure ℝ := (pc.maskedBatchWorkLaw u).map coeHom
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hμ_l2 : MemLp id 2 μ := pc.memLp_two_map_coe_maskedBatchWorkLaw u
  have hmap : (pc.arrivalMaskedWorkMeasure u t).map coeHom =
      TauCeti.Probability.compoundPoissonMeasure (t * pc.lamNNReal) μ := by
    rw [arrivalMaskedWorkMeasure_def,
      TauCeti.Probability.map_compoundPoissonMeasure _ _ coeHom measurable_coeHom]
  have hcp_l2 : MemLp id 2 (TauCeti.Probability.compoundPoissonMeasure (t * pc.lamNNReal) μ) :=
    TauCeti.Probability.memLp_two_id_compoundPoissonMeasure hμ_l2 _
  have hvar : variance id (TauCeti.Probability.compoundPoissonMeasure (t * pc.lamNNReal) μ) =
      ((t * pc.lamNNReal : ℝ≥0) : ℝ) * ∫ x : ℝ, x ^ 2 ∂μ := by
    rw [TauCeti.Probability.variance_id_compoundPoissonMeasure (t * pc.lamNNReal)]
  have hsub := variance_eq_sub hcp_l2
  dsimp only [Pi.pow_apply, id_eq] at hsub
  have hcp_mean : ∫ x : ℝ, x ∂(TauCeti.Probability.compoundPoissonMeasure (t * pc.lamNNReal) μ) =
      (t : ℝ) * pc.rho * u := by
    rw [← hmap, ← integral_coe_eq_integral_map]
    exact pc.integral_coe_arrivalMaskedWorkMeasure hu t
  have hμ_sq : ∫ x : ℝ, x ^ 2 ∂μ =
      pc.meanBatch * (u * pc.secondService) + pc.secondFactBatch * (u * pc.meanService) ^ 2 := by
    rw [← integral_sq_coe_eq_integral_map]; exact pc.integral_sq_coe_maskedBatchWorkLaw hu
  have hcp_sq : ∫ w : ℝ≥0, (w : ℝ) ^ 2 ∂pc.arrivalMaskedWorkMeasure u t =
      ∫ x : ℝ, x ^ 2 ∂(TauCeti.Probability.compoundPoissonMeasure (t * pc.lamNNReal) μ) := by
    rw [← hmap, ← integral_sq_coe_eq_integral_map]
  have hcoe_r : ((t * pc.lamNNReal : ℝ≥0) : ℝ) = (t : ℝ) * pc.lam := by
    rw [NNReal.coe_mul, coe_lamNNReal]
  rw [hcp_sq]
  rw [hcp_mean] at hsub
  rw [hvar, hcoe_r, hμ_sq] at hsub
  linarith

/-- Mean total work $\rho t$ arriving during an interval of length `t`. -/
theorem integral_coe_arrivalWorkMeasure (pc : PollingCircle) (t : ℝ≥0) :
    ∫ w : ℝ≥0, (w : ℝ) ∂pc.arrivalWorkMeasure t = (t : ℝ) * pc.rho := by
  simpa [arrivalWorkMeasure_eq_arrivalMaskedWorkMeasure_one] using
    pc.integral_coe_arrivalMaskedWorkMeasure (u := 1) ⟨zero_le_one, le_rfl⟩ t

/-- Second moment of total compound Poisson work arriving during an interval of length `t`. -/
theorem integral_sq_coe_arrivalWorkMeasure (pc : PollingCircle) (t : ℝ≥0) :
    ∫ w : ℝ≥0, (w : ℝ) ^ 2 ∂pc.arrivalWorkMeasure t =
      (t : ℝ) * pc.lam *
        (pc.meanBatch * pc.secondService + pc.secondFactBatch * pc.meanService ^ 2) +
        ((t : ℝ) * pc.rho) ^ 2 := by
  simpa [arrivalWorkMeasure_eq_arrivalMaskedWorkMeasure_one] using
    pc.integral_sq_coe_arrivalMaskedWorkMeasure (u := 1) ⟨zero_le_one, le_rfl⟩ t

end PollingCircle

end Papers.arxiv_2503_04448

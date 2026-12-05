module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Zheng, Andrew Lamperski,
   "Non-Asymptotic Analysis of Classical Spectrum Estimators for $L$-mixing Time-series Data
   with Estimated Means", arXiv:2504.00217 (v2), https://arxiv.org/abs/2504.00217. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00217.WeightedSumBound

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Supporting Lemmas: $L$-Mixing Inheritance (Lemma 1) and Mean Estimation Error (Lemma 2)

Formalizes Section 2.3 and Section 3.1 (proofs in Section 4) of Zheng and Lamperski
(`arXiv:2504.00217v2`):
- `Papers.arxiv_2504_00217.segmentPast`, `Papers.arxiv_2504_00217.segmentFuture`, and
  `Papers.arxiv_2504_00217.isDiscretePastFuturePair_segment`: the induced segment filtrations
  $(\mathcal{G}_i, \mathcal{G}_i^+) = (\mathcal{F}_{iK+M-1}, \mathcal{F}^+_{iK+M-1})$.
- `Papers.arxiv_2504_00217.lemma_L_mixing_constant_collection`: Lemma 1
  (`lem:L-mixing_constant_collection`), establishing $L$-mixing inheritance and moment/mixing
  bounds for $\tilde{\mathbf{y}}_i(s)$ and $\tilde{\mathbf{y}}_i(s)\tilde{\mathbf{y}}_i(s)^\star$.
- `Papers.arxiv_2504_00217.lemma_mean_estimate_error`: Lemma 2 (`lem:mean_estimate_error`),
  establishing $\|\hat{\boldsymbol{\mu}}_k - \mu\|_{L_{2q}} \le c_q / \sqrt{Mk}$.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_00217

section SegmentFiltration

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Past $\sigma$-algebra $\mathcal{G}_i = \mathcal{F}_{iK+M-1}$ for segment $i$. -/
@[instance_reducible]
def segmentPast (ℱ : ℕ → MeasurableSpace Ω) (M K i : ℕ) : MeasurableSpace Ω :=
  ℱ (i * K + M - 1)

/-- Future $\sigma$-algebra $\mathcal{G}_i^+ = \mathcal{F}^+_{iK+M-1}$ for segment $i$. -/
@[instance_reducible]
def segmentFuture (𝒢 : ℕ → MeasurableSpace Ω) (M K i : ℕ) : MeasurableSpace Ω :=
  𝒢 (i * K + M - 1)

omit mΩ in
lemma segmentPast_def (ℱ : ℕ → MeasurableSpace Ω) (M K i : ℕ) :
    segmentPast ℱ M K i = ℱ (i * K + M - 1) := by rfl

omit mΩ in
lemma segmentFuture_def (𝒢 : ℕ → MeasurableSpace Ω) (M K i : ℕ) :
    segmentFuture 𝒢 M K i = 𝒢 (i * K + M - 1) := by rfl

lemma isDiscretePastFuturePair_segment {μ : Measure Ω}
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} (hpf : IsDiscretePastFuturePair μ ℱ 𝒢) (M K : ℕ) :
    IsDiscretePastFuturePair μ (segmentPast ℱ M K) (segmentFuture 𝒢 M K) := by
  rw [isDiscretePastFuturePair_def]
  refine ⟨fun i ↦ hpf.past_le _, fun i ↦ hpf.future_le _,
    fun i j hij ↦ hpf.mono_past
      (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_right K hij) M) 1),
    fun i j hij ↦ hpf.anti_future
      (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_right K hij) M) 1),
    fun i ↦ hpf.indep _⟩

end SegmentFiltration

section NormHelpers

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E]

/-- Contraction bound $\|f - \mathbb{E}[f \mid \mathcal{G}]\|_{L^q} \le 2 \|f\|_{L^q}$. -/
lemma eLpNorm_sub_condExp_le_two_mul {μ : Measure Ω}
    {m : MeasurableSpace Ω} {f : Ω → E} {q : ℝ≥0} (hq : 1 ≤ q) :
    eLpNorm (fun ω ↦ f ω - (μ[f | m]) ω) q μ ≤ 2 * eLpNorm f q μ := by
  have hq' : (1 : ℝ≥0∞) ≤ (q : ℝ≥0∞) := by exact_mod_cast hq
  calc eLpNorm (fun ω ↦ f ω - (μ[f | m]) ω) q μ
      ≤ eLpNorm f q μ + eLpNorm (μ[f | m]) q μ := eLpNorm_sub_le hq'
    _ ≤ eLpNorm f q μ + eLpNorm f q μ :=
          add_le_add_right (eLpNorm_condExp_le_eLpNorm f hq') _
    _ = 2 * eLpNorm f q μ := (two_mul _).symm

/-- Approximation bound $\|f - \mathbb{E}[f \mid \mathcal{G}]\|_{L^q} \le 2 \|f - g\|_{L^q}$
whenever $g$ is $\mathcal{G}$-measurable. -/
lemma eLpNorm_sub_condExp_le_two_mul_sub {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {f g : Ω → E} {q : ℝ≥0} (hq : 1 ≤ q)
    (hf : MemLp f q μ) (hg : MemLp g q μ) (hgm : StronglyMeasurable[m] g) :
    eLpNorm (fun ω ↦ f ω - (μ[f | m]) ω) q μ ≤ 2 * eLpNorm (fun ω ↦ f ω - g ω) q μ := by
  have hq1 : (1 : ℝ≥0∞) ≤ (q : ℝ≥0∞) := by exact_mod_cast hq
  have hint_f : Integrable f μ := memLp_one_iff_integrable.mp (hf.mono_exponent hq1)
  have hint_g : Integrable g μ := memLp_one_iff_integrable.mp (hg.mono_exponent hq1)
  have hcg : (μ[g | m]) = g :=
    condExp_of_stronglyMeasurable (m := m) (m₀ := mΩ) hm hgm hint_g
  have hsub : (μ[fun ω ↦ f ω - g ω | m]) =ᵐ[μ] (μ[f | m]) - (μ[g | m]) :=
    condExp_sub hint_f hint_g m
  have hae : (fun ω ↦ f ω - (μ[f | m]) ω) =ᵐ[μ]
      fun ω ↦ (f ω - g ω) - (μ[fun ω' ↦ f ω' - g ω' | m]) ω := by
    filter_upwards [hsub] with ω hω
    rw [hω, Pi.sub_apply, hcg]
    abel
  rw [eLpNorm_congr_ae hae]
  exact @eLpNorm_sub_condExp_le_two_mul Ω E mΩ _ _ _ μ m (fun ω ↦ f ω - g ω) q hq

private lemma eLpNorm_mul_le_holder_ennreal {μ : Measure Ω} {a b : Ω → ℝ} {q : ℝ≥0} (hq : 1 ≤ q)
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ) :
    eLpNorm (fun ω ↦ a ω * b ω) ((2 * q : ℝ≥0) : ℝ≥0∞) μ ≤
      eLpNorm a ((4 * q : ℝ≥0) : ℝ≥0∞) μ * eLpNorm b ((4 * q : ℝ≥0) : ℝ≥0∞) μ := by
  have hq0 : q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hq)
  have h2q0 : ((2 * q : ℝ≥0) : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (mul_ne_zero two_ne_zero hq0)
  have h2q_top : ((2 * q : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have h4q0 : ((4 * q : ℝ≥0) : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (mul_ne_zero (by norm_num) hq0)
  have h4q_top : ((4 * q : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have h2q_real : (((2 * q : ℝ≥0) : ℝ≥0∞)).toReal = 2 * (q : ℝ) := by
    rw [ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_ofNat]
  have h4q_real : (((4 * q : ℝ≥0) : ℝ≥0∞)).toReal = 4 * (q : ℝ) := by
    rw [ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_ofNat]
  let F : Ω → ℝ≥0∞ := fun ω ↦ ‖a ω‖ₑ ^ (2 * (q : ℝ))
  let G : Ω → ℝ≥0∞ := fun ω ↦ ‖b ω‖ₑ ^ (2 * (q : ℝ))
  have hF : AEMeasurable F μ := ha.eNorm.pow_const _
  have hG : AEMeasurable G μ := hb.eNorm.pow_const _
  have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hF hG
  have hprod : (∫⁻ ω, ‖a ω * b ω‖ₑ ^ (2 * (q : ℝ)) ∂μ) = ∫⁻ ω, (F * G) ω ∂μ := by
    refine lintegral_congr fun ω ↦ ?_
    simp only [F, G, Pi.mul_apply, eNorm_mul,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 * (q : ℝ))]
  have hF2 : (∫⁻ ω, F ω ^ (2 : ℝ) ∂μ) = ∫⁻ ω, ‖a ω‖ₑ ^ (4 * (q : ℝ)) ∂μ := by
    refine lintegral_congr fun ω ↦ ?_
    dsimp only [F]; rw [← ENNReal.rpow_mul]; congr 1; ring
  have hG2 : (∫⁻ ω, G ω ^ (2 : ℝ) ∂μ) = ∫⁻ ω, ‖b ω‖ₑ ^ (4 * (q : ℝ)) ∂μ := by
    refine lintegral_congr fun ω ↦ ?_
    dsimp only [G]; rw [← ENNReal.rpow_mul]; congr 1; ring
  have hab_meas : AEStronglyMeasurable (fun ω ↦ a ω * b ω) μ := ha.mul hb
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2q0 h2q_top hab_meas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal h4q0 h4q_top ha,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal h4q0 h4q_top hb, h2q_real, h4q_real]
  calc (∫⁻ ω, ‖a ω * b ω‖ₑ ^ (2 * (q : ℝ)) ∂μ) ^ (1 / (2 * (q : ℝ)))
      = (∫⁻ ω, (F * G) ω ∂μ) ^ (1 / (2 * (q : ℝ))) := by rw [hprod]
    _ ≤ ((∫⁻ ω, F ω ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
          (∫⁻ ω, G ω ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ (1 / (2 * (q : ℝ))) :=
        ENNReal.rpow_le_rpow hhol (by positivity)
    _ = ((∫⁻ ω, ‖a ω‖ₑ ^ (4 * (q : ℝ)) ∂μ) ^ (1 / (2 : ℝ))) ^ (1 / (2 * (q : ℝ))) *
          ((∫⁻ ω, ‖b ω‖ₑ ^ (4 * (q : ℝ)) ∂μ) ^ (1 / (2 : ℝ))) ^ (1 / (2 * (q : ℝ))) := by
        rw [hF2, hG2, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    _ = (∫⁻ ω, ‖a ω‖ₑ ^ (4 * (q : ℝ)) ∂μ) ^ (1 / (4 * (q : ℝ))) *
          (∫⁻ ω, ‖b ω‖ₑ ^ (4 * (q : ℝ)) ∂μ) ^ (1 / (4 * (q : ℝ))) := by
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        congr 2 <;> · rw [one_div_mul_one_div]; congr 1; ring

/-- Products of $L^{4q}$-integrable real functions lie in $L^{2q}$ for $q \ge 1$. -/
lemma memLp_mul_of_memLp_four {μ : Measure Ω} {a b : Ω → ℝ} {q : ℝ≥0} (hq : 1 ≤ q)
    (ha : MemLp a ((4 * q : ℝ≥0) : ℝ≥0∞) μ) (hb : MemLp b ((4 * q : ℝ≥0) : ℝ≥0∞) μ) :
    MemLp (fun ω ↦ a ω * b ω) ((2 * q : ℝ≥0) : ℝ≥0∞) μ :=
  (eLpNorm_mul_le_holder_ennreal hq ha.aestronglyMeasurable
    hb.aestronglyMeasurable).trans_lt (ENNReal.mul_lt_top ha.eLpNorm_lt_top hb.eLpNorm_lt_top)

/-- Cauchy–Schwarz / Hölder inequality $\|a \cdot b\|_{L^{2q}} \le \|a\|_{L^{4q}} \|b\|_{L^{4q}}$
for $L^{4q}$-integrable real functions. -/
lemma eLpNorm_mul_le_holder {μ : Measure Ω} {a b : Ω → ℝ} {q : ℝ≥0} (hq : 1 ≤ q)
    (ha : MemLp a ((4 * q : ℝ≥0) : ℝ≥0∞) μ) (hb : MemLp b ((4 * q : ℝ≥0) : ℝ≥0∞) μ) :
    (eLpNorm (fun ω ↦ a ω * b ω) ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
      (eLpNorm a ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal *
        (eLpNorm b ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal := by
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ha.eLpNorm_ne_top hb.eLpNorm_ne_top)
    (eLpNorm_mul_le_holder_ennreal hq ha.aestronglyMeasurable hb.aestronglyMeasurable)

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Quadratic $L^{2q}$-to-$L^{4q}$ bound: $\| \|u\|^2 \|_{L^{2q}} \le \|u\|_{L^{4q}}^2$. -/
lemma eLpNorm_norm_sq_le {μ : Measure Ω} {u : Ω → E} {q : ℝ≥0} (hq : 1 ≤ q)
    (hu : MemLp u ((4 * q : ℝ≥0) : ℝ≥0∞) μ) :
    (eLpNorm (fun ω ↦ ‖u ω‖ ^ 2) ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
      ((eLpNorm u ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal) ^ 2 := by
  have h1 := eLpNorm_mul_le_holder hq hu.norm hu.norm
  have hsq : (fun ω ↦ ‖u ω‖ ^ 2) = fun ω ↦ ‖u ω‖ * ‖u ω‖ := funext fun ω ↦ sq _
  have h2 : eLpNorm (fun ω ↦ ‖u ω‖) ((4 * q : ℝ≥0) : ℝ≥0∞) μ =
      eLpNorm u ((4 * q : ℝ≥0) : ℝ≥0∞) μ :=
    eLpNorm_norm u hu.aestronglyMeasurable
  rw [← hsq, h2, ← sq] at h1
  exact h1

end NormHelpers

section ComplexEmbedding

variable {n : ℕ}

/-- Continuous $\mathbb{R}$-linear isometric embedding `toComplexVec` from
`EuclideanSpace ℝ (Fin n)` into `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def toComplexVecL : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := toComplexVec
      map_add' := fun x y ↦ by
        ext j; simp only [toComplexVec_def, PiLp.add_apply, Complex.ofReal_add]
      map_smul' := fun c x ↦ by
        ext j; simp only [toComplexVec_def, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul,
          Complex.real_smul, Complex.ofReal_mul] }
    1 (fun x ↦ by change ‖toComplexVec x‖ ≤ 1 * ‖x‖; rw [one_mul, norm_toComplexVec])

lemma toComplexVecL_apply (x : EuclideanSpace ℝ (Fin n)) :
    toComplexVecL x = toComplexVec x := by
  unfold toComplexVecL; rfl

lemma toComplexVec_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (f : ι → EuclideanSpace ℝ (Fin n)) :
    toComplexVec (∑ i ∈ s, c i • f i) = ∑ i ∈ s, (c i : ℂ) • toComplexVec (f i) := by
  rw [← toComplexVecL_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toComplexVecL.map_smul, toComplexVecL_apply]
  ext j; simp [toComplexVec_def, Complex.real_smul]

lemma eLpNorm_toComplexVec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Ω → EuclideanSpace ℝ (Fin n)) (hf : AEStronglyMeasurable f μ) (q : ℝ≥0∞) :
    eLpNorm (fun ω ↦ toComplexVec (f ω)) q μ = eLpNorm f q μ :=
  eLpNorm_congr_norm_ae
    (toComplexVecL.continuous.comp_aestronglyMeasurable hf) hf
    (Eventually.of_forall fun _ ↦ norm_toComplexVec _)

lemma isDiscreteLMixing_toComplexVec {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω}
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Z : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hZ : IsDiscreteLMixing μ ℱ 𝒢 Z) :
    IsDiscreteLMixing μ ℱ 𝒢 (fun k ω ↦ toComplexVec (Z k ω)) := by
  rw [isDiscreteLMixing_def]
  refine ⟨hZ.pastFuture, fun k ↦ (toComplexVecL.continuous.comp_stronglyMeasurable
      (hZ.stronglyMeasurable k)), fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · have heq : ∀ k : ℕ, eLpNorm (fun ω ↦ toComplexVec (Z k ω)) q μ = eLpNorm (Z k) q μ := fun k ↦
      eLpNorm_toComplexVec (Z k) (hZ.memLp hq k).aestronglyMeasurable q
    simp_rw [heq]; exact hZ.moment_lt_top hq
  · have hcongr : ∀ τ : ℕ,
        (⨆ k : ℕ, ⨆ (_ : τ ≤ k),
          eLpNorm (fun ω ↦ toComplexVec (Z k ω) -
            (μ[fun ω' ↦ toComplexVec (Z k ω') | 𝒢 (k - τ)]) ω) q μ) =
        (⨆ k : ℕ, ⨆ (_ : τ ≤ k),
          eLpNorm (fun ω ↦ Z k ω - (μ[Z k | 𝒢 (k - τ)]) ω) q μ) := fun τ ↦ by
      refine iSup_congr fun k ↦ iSup_congr fun _ ↦ ?_
      have hcomm : (toComplexVecL ∘ μ[Z k | 𝒢 (k - τ)]) =ᵐ[μ]
          μ[toComplexVecL ∘ Z k | 𝒢 (k - τ)] :=
        toComplexVecL.comp_condExp_comm (hZ.integrable k)
      have hae : (fun ω ↦ toComplexVec (Z k ω) -
          (μ[fun ω' ↦ toComplexVec (Z k ω') | 𝒢 (k - τ)]) ω) =ᵐ[μ]
          fun ω ↦ toComplexVec (Z k ω - (μ[Z k | 𝒢 (k - τ)]) ω) := by
        filter_upwards [hcomm] with ω hω
        change toComplexVecL (Z k ω) - (μ[toComplexVecL ∘ Z k | 𝒢 (k - τ)]) ω =
          toComplexVecL (Z k ω - (μ[Z k | 𝒢 (k - τ)]) ω)
        rw [← hω, Function.comp_apply, map_sub]
      rw [eLpNorm_congr_ae hae]
      have hsub_mem : MemLp (fun ω ↦ Z k ω - (μ[Z k | 𝒢 (k - τ)]) ω) q μ :=
        (hZ.memLp hq k).sub ((hZ.memLp hq k).condExp (by exact_mod_cast hq))
      exact eLpNorm_toComplexVec _ hsub_mem.aestronglyMeasurable q
    simp_rw [hcongr]; exact hZ.mixingSum_lt_top hq

lemma momentBound_toComplexVec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Z : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hZ : IsDiscreteLMixing μ ℱ 𝒢 Z) {q : ℝ≥0} (hq : 1 ≤ q) :
    momentBound μ (fun k ω ↦ toComplexVec (Z k ω)) q = momentBound μ Z q := by
  rw [momentBound_def, momentBound_def]
  congr 1; refine iSup_congr fun k ↦ ?_
  exact eLpNorm_toComplexVec (Z k) (hZ.memLp hq k).aestronglyMeasurable q

lemma mixingCoeff_toComplexVec {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω}
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Z : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hZ : IsDiscreteLMixing μ ℱ 𝒢 Z) {q : ℝ≥0} (hq : 1 ≤ q) (τ : ℕ) :
    mixingCoeff μ 𝒢 (fun k ω ↦ toComplexVec (Z k ω)) q τ = mixingCoeff μ 𝒢 Z q τ := by
  rw [mixingCoeff_def, mixingCoeff_def]
  congr 1; refine iSup_congr fun k ↦ iSup_congr fun _ ↦ ?_
  have hcomm : (toComplexVecL ∘ μ[Z k | 𝒢 (k - τ)]) =ᵐ[μ]
      μ[toComplexVecL ∘ Z k | 𝒢 (k - τ)] :=
    toComplexVecL.comp_condExp_comm (hZ.integrable k)
  have hae : (fun ω ↦ toComplexVec (Z k ω) -
      (μ[fun ω' ↦ toComplexVec (Z k ω') | 𝒢 (k - τ)]) ω) =ᵐ[μ]
      fun ω ↦ toComplexVec (Z k ω - (μ[Z k | 𝒢 (k - τ)]) ω) := by
    filter_upwards [hcomm] with ω hω
    change toComplexVecL (Z k ω) - (μ[toComplexVecL ∘ Z k | 𝒢 (k - τ)]) ω =
      toComplexVecL (Z k ω - (μ[Z k | 𝒢 (k - τ)]) ω)
    rw [← hω, Function.comp_apply, map_sub]
  rw [eLpNorm_congr_ae hae]
  have hsub_mem : MemLp (fun ω ↦ Z k ω - (μ[Z k | 𝒢 (k - τ)]) ω) q μ :=
    (hZ.memLp hq k).sub ((hZ.memLp hq k).condExp (by exact_mod_cast hq))
  exact eLpNorm_toComplexVec _ hsub_mem.aestronglyMeasurable q

lemma mixingSum_toComplexVec {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω}
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Z : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hZ : IsDiscreteLMixing μ ℱ 𝒢 Z) {q : ℝ≥0} (hq : 1 ≤ q) :
    mixingSum μ 𝒢 (fun k ω ↦ toComplexVec (Z k ω)) q = mixingSum μ 𝒢 Z q := by
  simp only [mixingSum_def, mixingCoeff_toComplexVec hZ hq]

end ComplexEmbedding

section Lemma1AndLemma2

variable {n : ℕ}

/-- Centered segment Fourier transform $\tilde{\mathbf{y}}_i(s) =
\sum_{k=0}^{M-1} w_k(s) (\mathbf{y}[iK+k] - \mu)$. -/
lemma centeredSegmentFourier_eq_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (M K : ℕ) (w : ℕ → ℝ → ℂ)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (i : ℕ) (s : ℝ) (ω : Ω) :
    centeredSegmentFourier μ M K w Y i s ω =
      ∑ k ∈ Finset.range M, w k s • toComplexVec (Y (i * K + k) ω - processMean μ Y) := by
  rw [centeredSegmentFourier_def, segmentFourier_def, windowSum_def, Finset.sum_smul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← smul_sub, ← toComplexVecL_apply, ← toComplexVecL_apply, ← map_sub, toComplexVecL_apply]

/-- Moment bound $M_{2q}(\tilde{\mathbf{y}}(s)) \le c_{1,q}$ from Lemma 1
(`lem:L-mixing_constant_collection`) using Theorem 1 (`theorem_L_mixing_sum`). -/
theorem momentBound_centeredSegmentFourier_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    {M K : ℕ} {q : ℝ≥0} {w : ℕ → ℝ → ℂ} (hw : IsValidWindow M K w) (hq : 1 ≤ q) (s : ℝ) :
    momentBound μ (fun i ω ↦ centeredSegmentFourier μ M K w Y i s ω) (2 * q) ≤
      constC1 μ 𝒢 Y q := by
  have hw' := (isValidWindow_def M K w).mp hw
  have h2q : (1 : ℝ≥0) ≤ 2 * q := hq.trans (by rw [two_mul]; exact le_self_add)
  let Yc : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun k ω ↦ Y k ω - processMean μ Y
  have hYc_mix : IsDiscreteLMixing μ ℱ 𝒢 Yc := hY.sub_const (processMean μ Y)
  let Z : ℕ → Ω → EuclideanSpace ℂ (Fin n) := fun k ω ↦ toComplexVec (Yc k ω)
  have hZ_mix : IsDiscreteLMixing μ ℱ 𝒢 Z := isDiscreteLMixing_toComplexVec hYc_mix
  have hZ_zero : ∀ k : ℕ, ∫ ω, Z k ω ∂μ = 0 := fun k ↦ by
    have h1 : ∫ ω, toComplexVecL (Yc k ω) ∂μ = toComplexVecL (∫ ω, Yc k ω ∂μ) :=
      toComplexVecL.integral_comp_comm (hYc_mix.integrable k)
    change ∫ ω, toComplexVecL (Yc k ω) ∂μ = 0
    rw [h1, integral_sub (hY.integrable k) (integrable_const _), integral_const,
      probReal_univ, one_smul, ((isSecondOrderStationary_def μ Y).mp hstat).1 k,
      sub_self, map_zero]
  have hMZ : momentBound μ Z (2 * q) ≤ 2 * momentBound μ Y (2 * q) := by
    rw [momentBound_toComplexVec hYc_mix h2q]
    have hsub := momentBound_sub_mean_le hY h2q
    have heq : (fun k ω ↦ Y k ω - ∫ ω', Y 0 ω' ∂μ) = Yc := by
      ext k ω; simp only [Yc, processMean_def]
    rwa [heq] at hsub
  have hGZ : mixingSum μ 𝒢 Z (2 * q) = mixingSum μ 𝒢 Y (2 * q) := by
    rw [mixingSum_toComplexVec hYc_mix h2q]
    exact mixingSum_sub_const hY (processMean μ Y) (2 * q)
  have hC1_nn : 0 ≤ constC1 μ 𝒢 Y q := by
    rw [constC1_def]; positivity
  refine momentBound_le_of_bound hC1_nn (fun i ↦ ?_) (fun i ↦ ?_)
  · let Zi : ℕ → Ω → EuclideanSpace ℂ (Fin n) := fun k ω ↦ Z (i * K + k) ω
    let Fi : ℕ → MeasurableSpace Ω := fun k ↦ ℱ (i * K + k)
    let Gi : ℕ → MeasurableSpace Ω := fun k ↦ 𝒢 (i * K + k)
    have hZi_mix : IsDiscreteLMixing μ Fi Gi Zi := by
      rw [isDiscreteLMixing_def]
      refine ⟨?_, fun k ↦ hZ_mix.stronglyMeasurable _,
        fun r hr ↦ (iSup_le fun k ↦ le_iSup (fun j ↦ eLpNorm (Z j) r μ) (i * K + k)).trans_lt
          (hZ_mix.moment_lt_top hr),
        fun r hr ↦ ?_⟩
      · rw [isDiscretePastFuturePair_def]
        exact ⟨fun k ↦ hZ_mix.pastFuture.past_le _, fun k ↦ hZ_mix.pastFuture.future_le _,
          fun a b hab ↦ hZ_mix.pastFuture.mono_past (by omega),
          fun a b hab ↦ hZ_mix.pastFuture.anti_future (by omega),
          fun k ↦ hZ_mix.pastFuture.indep _⟩
      · have hsub : ∀ τ : ℕ, (⨆ k : ℕ, ⨆ (_ : τ ≤ k),
            eLpNorm (fun ω ↦ Zi k ω - (μ[Zi k | Gi (k - τ)]) ω) r μ) ≤
            ⨆ j : ℕ, ⨆ (_ : τ ≤ j),
            eLpNorm (fun ω ↦ Z j ω - (μ[Z j | 𝒢 (j - τ)]) ω) r μ := fun τ ↦
          iSup₂_le fun k hk ↦ by
            have hidx : i * K + (k - τ) = i * K + k - τ := by omega
            dsimp only [Zi, Gi]; rw [hidx]
            exact le_iSup₂ (f := fun j (_ : τ ≤ j) ↦
              eLpNorm (fun ω ↦ Z j ω - (μ[Z j | 𝒢 (j - τ)]) ω) r μ) (i * K + k) (by omega)
        exact (tsum_le_tsum hsub).trans_lt (hZ_mix.mixingSum_lt_top hr)
    have hMZi : momentBound μ Zi (2 * q) ≤ momentBound μ Z (2 * q) :=
      momentBound_le_of_bound (momentBound_nonneg μ Z (2 * q))
        (fun k ↦ hZ_mix.eLpNorm_le_momentBound h2q (i * K + k))
        (fun k ↦ hZ_mix.eLpNorm_ne_top h2q (i * K + k))
    have hGZi : mixingSum μ Gi Zi (2 * q) ≤ mixingSum μ 𝒢 Z (2 * q) := by
      rw [mixingSum_def, mixingSum_def]
      refine (hZi_mix.summable_mixingCoeff h2q).tsum_le_tsum (fun τ ↦ ?_)
        (hZ_mix.summable_mixingCoeff h2q)
      refine mixingCoeff_le_of_bound (mixingCoeff_nonneg μ 𝒢 Z (2 * q) τ) (fun k hk ↦ ?_)
        (fun k hk ↦ hZi_mix.eLpNorm_sub_condExp_ne_top h2q τ k)
      have hidx : i * K + (k - τ) = i * K + k - τ := by omega
      dsimp only [Zi, Gi]; rw [hidx]
      exact hZ_mix.eLpNorm_sub_condExp_le_mixingCoeff h2q (by omega)
    have hsum_eq : (fun ω ↦ centeredSegmentFourier μ M K w Y i s ω) =
        fun ω ↦ ∑ k ∈ Finset.range M, w k s • Zi k ω :=
      funext fun ω ↦ centeredSegmentFourier_eq_sum μ M K w Y i s ω
    rw [hsum_eq]
    have hbound :=
      theorem_L_mixing_sum hZi_mix (fun k ↦ hZ_zero (i * K + k)) (fun k ↦ w k s) M q hq
    have hunit : ∑ k ∈ Finset.range M, ‖w k s‖ ^ 2 = 1 := hw'.2.2 s
    rw [hunit, mul_one] at hbound
    have h2q1 : (0 : ℝ) ≤ (2 * (q : ℝ) - 1) := by
      have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    have hrad : 2 * (2 * (q : ℝ) - 1) * momentBound μ Zi (2 * q) *
        mixingSum μ Gi Zi (2 * q) ≤
        2 * (2 * (q : ℝ) - 1) * (2 * momentBound μ Y (2 * q)) *
        mixingSum μ 𝒢 Y (2 * q) := by
      have hm1 : momentBound μ Zi (2 * q) ≤ 2 * momentBound μ Y (2 * q) :=
        hMZi.trans hMZ
      have hm2 : mixingSum μ Gi Zi (2 * q) ≤ mixingSum μ 𝒢 Y (2 * q) :=
        hGZi.trans_eq hGZ
      have h1 := mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ 2 * (2 * (q : ℝ) - 1))
      have h0 : 0 ≤ 2 * (2 * (q : ℝ) - 1) * (2 * momentBound μ Y (2 * q)) :=
        mul_nonneg (by positivity) (mul_nonneg (by norm_num) (momentBound_nonneg μ Y _))
      exact mul_le_mul h1 hm2 (mixingSum_nonneg μ Gi Zi (2 * q)) h0
    calc (eLpNorm (fun ω ↦ ∑ k ∈ Finset.range M, w k s • Zi k ω) ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal
        ≤ 2 * Real.sqrt (2 * (2 * (q : ℝ) - 1) * momentBound μ Zi (2 * q) *
            mixingSum μ Gi Zi (2 * q)) := hbound
      _ ≤ 2 * Real.sqrt (2 * (2 * (q : ℝ) - 1) * (2 * momentBound μ Y (2 * q)) *
            mixingSum μ 𝒢 Y (2 * q)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) (by norm_num)
      _ = constC1 μ 𝒢 Y q := by
          have hsqrt4 : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [constC1_def,
            show 2 * (2 * (q : ℝ) - 1) * (2 * momentBound μ Y (2 * q)) *
              mixingSum μ 𝒢 Y (2 * q) =
              4 * ((2 * (q : ℝ) - 1) * momentBound μ Y (2 * q) *
              mixingSum μ 𝒢 Y (2 * q)) by ring,
            Real.sqrt_mul (by norm_num), hsqrt4]
          ring
  · have hsum_eq : (fun ω ↦ centeredSegmentFourier μ M K w Y i s ω) =
        fun ω ↦ ∑ k ∈ Finset.range M, w k s • Z (i * K + k) ω :=
      funext fun ω ↦ centeredSegmentFourier_eq_sum μ M K w Y i s ω
    rw [hsum_eq]
    have hmem : MemLp (fun ω ↦ ∑ k ∈ Finset.range M, w k s • Z (i * K + k) ω)
        ((2 * q : ℝ≥0) : ℝ≥0∞) μ :=
      memLp_finsetSum (Finset.range M) fun k _ ↦
        (hZ_mix.memLp h2q (i * K + k)).const_smul (w k s)
    exact hmem.eLpNorm_ne_top

end Lemma1AndLemma2

end Papers.arxiv_2504_00217

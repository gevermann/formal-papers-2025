module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dian Jin, Yuqian Zhang, Qiaosheng Zhang,
   "Community Detection for Contextual-LSBM: Theoretical Limitations of Misclassification Rate
   and Efficient Algorithms", arXiv:2501.11139 (v3), https://arxiv.org/abs/2501.11139. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11139.Defs
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-! # Exact Attribute and Edge Divergence Formulas for Contextual-LSBM
Proves `lem:gaussian_KL`, `attrDivOpt`, `edgeDivOpt` Chernoff duality, and `lem:D`
(`arXiv:2501.11139v3`, Sections 3.2, Appendix B, Appendix C). -/

public section

namespace Papers.arxiv_2501_11139

open MeasureTheory ProbabilityTheory InformationTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

private lemma alpha_pos {K : ℕ} {α : Fin K → ℝ} (hα : IsValidAlpha α) (k : Fin K) : 0 < α k :=
  ((isValidAlpha_iff α).mp hα).1 k
private lemma edgeProb_nonneg {K L : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (i j : Fin K) (l : Fin (L + 1)) : 0 ≤ P i j l :=
  ((isValidEdgeProb_iff P).mp hP).1 i j l
private lemma edgeProb_sum {K L : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (i j : Fin K) : ∑ l, P i j l = 1 :=
  ((isValidEdgeProb_iff P).mp hP).2.1 i j
private lemma max_ne_top_iff {a b : ℝ≥0∞} : max a b ≠ ⊤ ↔ a ≠ ⊤ ∧ b ≠ ⊤ := by
  simp [← lt_top_iff_ne_top]
private lemma pmf_sum_toReal_eq_one {X : Type*} [Fintype X] (p : PMF X) :
    ∑ x : X, (p x).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun x _ ↦ p.apply_ne_top x,
    show ∑ x : X, p x = 1 by simpa [tsum_fintype] using p.tsum_coe, ENNReal.toReal_one]
private lemma exists_edgeProb_pos {K L : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (k₁ k₂ : Fin K) : ∃ l : Fin (L + 1), 0 < P k₁ k₂ l := by
  by_contra hno; push Not at hno
  linarith [edgeProb_sum hP k₁ k₂, show ∑ l, P k₁ k₂ l = 0 from
    Finset.sum_eq_zero fun l _ ↦ le_antisymm (hno l) (edgeProb_nonneg hP k₁ k₂ l)]

/-! ### 1. Isotropic Multivariate Gaussian KL Divergence (`lem:gaussian_KL`) -/
private lemma inner_inv_one_eq_norm_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin v⟫ = ‖v‖ ^ 2 := by
  rw [inv_one, show (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v = v from
    congrArg (· v) (Matrix.toLpLin_one 2), real_inner_self_eq_norm_sq]
/-- Real-valued KL divergence between unit-covariance Gaussians (`lem:gaussian_KL`). -/
theorem toReal_klDiv_multivariateGaussian_one {d : ℕ} (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) :
    (klDiv (multivariateGaussian μ₁ 1) (multivariateGaussian μ₂ 1)).toReal =
      ‖μ₁ - μ₂‖ ^ 2 / 2 := by
  rw [toReal_klDiv_multivariateGaussian_same_cov μ₁ μ₂ .one, inner_inv_one_eq_norm_sq,
    norm_sub_rev]; ring
/-- Extended-nonnegative KL divergence between unit-covariance Gaussians (`lem:gaussian_KL`). -/
theorem klDiv_multivariateGaussian_one {d : ℕ} (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) :
    klDiv (multivariateGaussian μ₁ 1) (multivariateGaussian μ₂ 1) =
      ENNReal.ofReal (‖μ₁ - μ₂‖ ^ 2 / 2) := by
  rw [← ENNReal.ofReal_toReal (klDiv_multivariateGaussian_ne_top .one .one),
    toReal_klDiv_multivariateGaussian_one]

/-! ### 2. Exact Attribute Divergence `attrDivOpt` and PDF Bridge -/
/-- Optimal attribute midpoint Gaussian `N((μ₁ + μ₂) / 2, I_d)` minimizing `attrDivENN`. -/
noncomputable def midpointGaussian {d : ℕ} (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian ((2⁻¹ : ℝ) • (μ₁ + μ₂)) 1
theorem midpointGaussian_def {d : ℕ} (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) :
    midpointGaussian μ₁ μ₂ = multivariateGaussian ((2⁻¹ : ℝ) • (μ₁ + μ₂)) 1 := by rfl
instance instIsProbabilityMeasureMidpointGaussian {d : ℕ} (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (midpointGaussian μ₁ μ₂) := by rw [midpointGaussian_def]; infer_instance
theorem klDiv_midpointGaussian_left {d : ℕ} (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) :
    klDiv (midpointGaussian μ₁ μ₂) (multivariateGaussian μ₁ 1) =
      ENNReal.ofReal (‖μ₁ - μ₂‖ ^ 2 / 8) := by
  rw [midpointGaussian_def, klDiv_multivariateGaussian_one, show (2⁻¹ : ℝ) • (μ₁ + μ₂) - μ₁ =
    (-2⁻¹ : ℝ) • (μ₁ - μ₂) by module, norm_smul, show ‖(-2⁻¹ : ℝ)‖ = 2⁻¹ by norm_num, mul_pow]
  congr 1; ring
theorem klDiv_midpointGaussian_right {d : ℕ} (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) :
    klDiv (midpointGaussian μ₁ μ₂) (multivariateGaussian μ₂ 1) =
      ENNReal.ofReal (‖μ₁ - μ₂‖ ^ 2 / 8) := by
  rw [midpointGaussian_def, add_comm μ₁ μ₂, ← midpointGaussian_def,
    klDiv_midpointGaussian_left, norm_sub_rev]
/-- Value of `attrDivENN` at `midpointGaussian (μ k₁) (μ k₂)`. -/
theorem attrDivENN_midpoint_eq {K d : ℕ} (μ : Fin K → EuclideanSpace ℝ (Fin d)) (k₁ k₂ : Fin K) :
    attrDivENN μ k₁ k₂ (midpointGaussian (μ k₁) (μ k₂)) =
      ENNReal.ofReal (‖μ k₁ - μ k₂‖ ^ 2 / 8) := by
  rw [attrDivENN_def, klDiv_midpointGaussian_left, klDiv_midpointGaussian_right, max_self]
private lemma midpoint_llr_sum_ae_volume {d : ℕ} (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) :
    (fun x ↦ llr (midpointGaussian μ₁ μ₂) (multivariateGaussian μ₁ 1) x +
      llr (midpointGaussian μ₁ μ₂) (multivariateGaussian μ₂ 1) x) =ᵐ[volume]
      fun _ ↦ ‖μ₁ - μ₂‖ ^ 2 / 4 := by
  filter_upwards [llr_multivariateGaussian_ae_volume _ μ₁ .one .one,
    llr_multivariateGaussian_ae_volume _ μ₂ .one .one] with x h1 h2
  rw [midpointGaussian_def, h1, h2, Matrix.det_one, div_one, Real.log_one, zero_sub]
  simp_rw [inner_inv_one_eq_norm_sq]; have hp := parallelogram_law_with_norm ℝ (x - μ₁) (x - μ₂)
  rw [show x - μ₁ + (x - μ₂) = (2 : ℝ) • (x - (2⁻¹ : ℝ) • (μ₁ + μ₂)) by module, show x - μ₁ -
    (x - μ₂) = μ₂ - μ₁ by module, norm_smul, Real.norm_ofNat, mul_pow, norm_sub_rev μ₂ μ₁] at hp
  linarith
/-- Midpoint Pythagorean identity for `attrDivENN`. -/
theorem attrDiv_midpoint_pythagorean {K d : ℕ} (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (k₁ k₂ : Fin K) {Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Q]
    (hfin : attrDivENN μ k₁ k₂ Q ≠ ⊤) : 2⁻¹ * ((klDiv Q (multivariateGaussian (μ k₁) 1)).toReal +
      (klDiv Q (multivariateGaussian (μ k₂) 1)).toReal) =
      (klDiv Q (midpointGaussian (μ k₁) (μ k₂))).toReal + ‖μ k₁ - μ k₂‖ ^ 2 / 8 := by
  rw [attrDivENN_def, max_ne_top_iff, klDiv_ne_top_iff, klDiv_ne_top_iff] at hfin
  obtain ⟨⟨hQp₁, hI1⟩, ⟨hQp₂, hI2⟩⟩ := hfin
  have hQvol := hQp₁.trans (multivariateGaussian_absolutelyContinuous_volume _ .one)
  have hQQstar : Q ≪ midpointGaussian (μ k₁) (μ k₂) :=
    hQvol.trans (volume_absolutelyContinuous_multivariateGaussian _ .one)
  have hchain : (fun x ↦ 2⁻¹ * (llr Q (multivariateGaussian (μ k₁) 1) x +
      llr Q (multivariateGaussian (μ k₂) 1) x)) =ᵐ[Q]
      fun x ↦ llr Q (midpointGaussian (μ k₁) (μ k₂)) x + ‖μ k₁ - μ k₂‖ ^ 2 / 8 := by
    filter_upwards [TauCeti.llr_add_llr hQQstar hQp₁, TauCeti.llr_add_llr hQQstar hQp₂,
      hQvol.ae_le (midpoint_llr_sum_ae_volume (μ k₁) (μ k₂))] with x hx1 hx2 ha
    simp only [Pi.add_apply] at hx1 hx2; linarith
  have hIQ : Integrable (llr Q (midpointGaussian (μ k₁) (μ k₂))) Q :=
    (((hI1.add hI2).const_mul 2⁻¹).sub (integrable_const (‖μ k₁ - μ k₂‖ ^ 2 / 8))).congr
      (hchain.mono fun x hx ↦ by simp only [Pi.sub_apply, Pi.add_apply] at *; linarith)
  rw [toReal_klDiv_of_measure_eq hQp₁ (by simp), toReal_klDiv_of_measure_eq hQp₂ (by simp),
    toReal_klDiv_of_measure_eq hQQstar (by simp), ← integral_add hI1 hI2, ← integral_const_mul,
    integral_congr_ae hchain, integral_add hIQ (integrable_const _), integral_const,
    probReal_univ, smul_eq_mul, one_mul]
/-- Universal lower bound `‖μ k₁ - μ k₂‖ ^ 2 / 8 ≤ attrDivENN μ k₁ k₂ Q`. -/
theorem le_attrDivENN {K d : ℕ} (μ : Fin K → EuclideanSpace ℝ (Fin d)) (k₁ k₂ : Fin K)
    (Q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure Q] :
    ENNReal.ofReal (‖μ k₁ - μ k₂‖ ^ 2 / 8) ≤ attrDivENN μ k₁ k₂ Q := by
  by_cases hfin : attrDivENN μ k₁ k₂ Q = ⊤; · simp [hfin]
  have hfin' := max_ne_top_iff.mp (attrDivENN_def μ k₁ k₂ Q ▸ hfin)
  set a := (klDiv Q (multivariateGaussian (μ k₁) 1)).toReal
  set b := (klDiv Q (multivariateGaussian (μ k₂) 1)).toReal
  rw [← ENNReal.ofReal_toReal hfin, attrDivENN_def, ENNReal.toReal_max hfin'.1 hfin'.2]
  exact ENNReal.ofReal_le_ofReal (by
    linarith [attrDiv_midpoint_pythagorean μ k₁ k₂ hfin,
      ENNReal.toReal_nonneg (a := klDiv Q (midpointGaussian (μ k₁) (μ k₂))),
      le_max_left a b, le_max_right a b])
/-- Exact closed form `attrDivOpt μ k₁ k₂ = ‖μ k₁ - μ k₂‖ ^ 2 / 8`. -/
theorem attrDivOpt_eq {K d : ℕ} (μ : Fin K → EuclideanSpace ℝ (Fin d)) (k₁ k₂ : Fin K) :
    attrDivOpt μ k₁ k₂ = ‖μ k₁ - μ k₂‖ ^ 2 / 8 := by
  have hle : (⨅ (Q : Measure (EuclideanSpace ℝ (Fin d))) (_ : IsProbabilityMeasure Q),
      attrDivENN μ k₁ k₂ Q) ≤ ENNReal.ofReal (‖μ k₁ - μ k₂‖ ^ 2 / 8) :=
    (iInf_le _ (midpointGaussian (μ k₁) (μ k₂))).trans ((iInf_le _
      (instIsProbabilityMeasureMidpointGaussian ..)).trans_eq (attrDivENN_midpoint_eq μ k₁ k₂))
  rw [attrDivOpt_def, le_antisymm hle (le_iInf fun _ ↦ le_iInf fun _ ↦ le_attrDivENN μ k₁ k₂ _),
    ENNReal.toReal_ofReal (by positivity)]
theorem attrDivOpt_nonneg {K d : ℕ} (μ : Fin K → EuclideanSpace ℝ (Fin d)) (k₁ k₂ : Fin K) :
    0 ≤ attrDivOpt μ k₁ k₂ := by rw [attrDivOpt_eq]; positivity
/-- Real-valued probability density predicate `f ∈ ℱ` on `EuclideanSpace ℝ (Fin d)`. -/
def IsProbabilityDensity {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Measurable f ∧ (∀ x, 0 ≤ f x) ∧ ∫ x, f x = 1
theorem isProbabilityDensity_iff {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsProbabilityDensity f ↔ Measurable f ∧ (∀ x, 0 ≤ f x) ∧ ∫ x, f x = 1 := by rfl
/-- Any probability measure with finite `attrDivENN` admits a density `f ∈ ℱ`. -/
theorem exists_pdf_of_attrDivENN_lt_top {K d : ℕ} (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (k₁ k₂ : Fin K) {Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Q]
    (hlt : attrDivENN μ k₁ k₂ Q < ⊤) : ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
    IsProbabilityDensity f ∧ Q = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
  have hQvol : Q ≪ volume := (klDiv_ne_top_iff.mp (max_ne_top_iff.mp
    (attrDivENN_def μ k₁ k₂ Q ▸ hlt.ne)).1).1.trans
    (multivariateGaussian_absolutelyContinuous_volume _ .one)
  exact ⟨fun x ↦ (Q.rnDeriv volume x).toReal,
    ⟨(Measure.measurable_rnDeriv Q volume).ennreal_toReal, fun _ ↦ ENNReal.toReal_nonneg,
      by rw [Measure.integral_toReal_rnDeriv hQvol, probReal_univ]⟩,
    (Measure.withDensity_rnDeriv_eq Q volume hQvol).symm.trans (withDensity_congr_ae <|
      (Measure.rnDeriv_lt_top Q volume).mono fun _ hx ↦ (ENNReal.ofReal_toReal hx.ne).symm)⟩
/-- Density representation of `midpointGaussian` in `ℱ`. -/
theorem midpointGaussian_eq_withDensity_pdf {d : ℕ} (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityDensity (multivariateGaussianPDFReal ((2⁻¹ : ℝ) • (μ₁ + μ₂)) 1) ∧
      midpointGaussian μ₁ μ₂ = volume.withDensity (fun x ↦
        ENNReal.ofReal (multivariateGaussianPDFReal ((2⁻¹ : ℝ) • (μ₁ + μ₂)) 1 x)) := by
  set m := (2⁻¹ : ℝ) • (μ₁ + μ₂)
  have htoReal : (fun x ↦ ((midpointGaussian μ₁ μ₂).rnDeriv volume x).toReal) =ᵐ[volume]
      multivariateGaussianPDFReal m 1 :=
    (midpointGaussian_def μ₁ μ₂ ▸ rnDeriv_multivariateGaussian .one m).mono fun x hx ↦ by
      dsimp only; rw [hx, multivariateGaussianPDF_def,
        ENNReal.toReal_ofReal (multivariateGaussianPDFReal_nonneg m 1 x)]
  refine ⟨⟨measurable_multivariateGaussianPDFReal m 1, multivariateGaussianPDFReal_nonneg m 1,
      by rw [← integral_congr_ae htoReal, Measure.integral_toReal_rnDeriv
          (midpointGaussian_def μ₁ μ₂ ▸ multivariateGaussian_absolutelyContinuous_volume m .one),
        probReal_univ]⟩,
    by rw [midpointGaussian_def, multivariateGaussian_eq_withDensity .one m];
       simp_rw [multivariateGaussianPDF_def]⟩
/-- Equivalence of `attrDivOpt` with the infimum over density functions `f ∈ ℱ`. -/
theorem attrDivOpt_eq_sInf_pdf {K d : ℕ} (μ : Fin K → EuclideanSpace ℝ (Fin d)) (k₁ k₂ : Fin K) :
    attrDivOpt μ k₁ k₂ = (⨅ (f : EuclideanSpace ℝ (Fin d) → ℝ) (_ : IsProbabilityDensity f),
      attrDivENN μ k₁ k₂ (volume.withDensity fun x ↦ ENNReal.ofReal (f x))).toReal := by
  obtain ⟨hf_pdf, hdens⟩ := midpointGaussian_eq_withDensity_pdf (μ k₁) (μ k₂)
  rw [attrDivOpt_eq, ← ENNReal.toReal_ofReal (r := ‖μ k₁ - μ k₂‖ ^ 2 / 8) (by positivity)]
  congr 1; refine le_antisymm (le_iInf fun f ↦ le_iInf fun ⟨_, hf_nn, hf_int⟩ ↦ ?_)
    (by rw [← attrDivENN_midpoint_eq μ k₁ k₂, hdens]
        exact (iInf_le _ _).trans (iInf_le _ hf_pdf))
  have hint : Integrable f volume := by
    by_contra hnot; rw [integral_undef hnot] at hf_int; norm_num at hf_int
  have : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) := ⟨by
    rw [withDensity_apply _ .univ, setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal
      hint (.of_forall hf_nn), hf_int, ENNReal.ofReal_one]⟩
  exact le_attrDivENN μ k₁ k₂ _

/-! ### 3. Discrete PMF KL Formula and Edge Chernoff Duality -/
private lemma pmf_toMeasure_ac_iff {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (p q : PMF X) : p.toMeasure ≪ q.toMeasure ↔ p.support ⊆ q.support := by
  refine ⟨fun hac x hx hqx ↦ hx ?_, fun hsub ↦ Measure.AbsolutelyContinuous.mk fun s hs hqs ↦ ?_⟩
  · simpa [p.toMeasure_apply_singleton x (measurableSet_singleton x)] using
      hac (s := {x}) (by rw [q.toMeasure_apply_singleton x (measurableSet_singleton x), hqx])
  · rw [q.toMeasure_apply hs, tsum_eq_zero_iff] at hqs
    rw [p.toMeasure_apply hs, tsum_eq_zero_iff]; intro x; by_cases hxs : x ∈ s
    · simp [hxs, not_not.mp fun h ↦
        hsub ((p.mem_support_iff x).2 h) (by simpa [hxs] using hqs x)]
    · simp [hxs]
/-- Real-valued discrete KL formula for `PMF`s on a finite type. -/
theorem toReal_klDiv_pmf_eq_discreteKLDiv {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p q : PMF X} (hsub : p.support ⊆ q.support) :
    (klDiv p.toMeasure q.toMeasure).toReal =
      discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal) := by
  have hcross := congrArg ENNReal.toReal (pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv p q)
  rw [pmfCrossEntropy_fintype hsub, pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal,
    ENNReal.toReal_add ENNReal.ofReal_ne_top (klDiv_ne_top ((pmf_toMeasure_ac_iff p q).2 hsub)
      .of_finite), ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ ↦
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 ENNReal.toReal_nonneg) (Real.log_nonpos
        ENNReal.toReal_nonneg (ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one x)))),
    ENNReal.toReal_ofReal (pmfShannonEntropyReal_nonneg p)] at hcross
  rw [show (klDiv p.toMeasure q.toMeasure).toReal = (∑ x : X, -(p x).toReal * Real.log
      (q x).toReal) - pmfShannonEntropyReal p by linarith, pmfShannonEntropyReal_def,
    discreteKLDiv_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hpx : (p x).toReal = 0; · simp [hpx, Real.negMulLog]
  rw [Real.negMulLog, Real.log_div hpx (ENNReal.toReal_pos (hsub ((p.mem_support_iff x).2
    fun h ↦ hpx (by simp [h]))) (q.apply_ne_top x)).ne']; ring
/-- Extended-nonnegative discrete KL formula for `PMF`s on a finite type. -/
theorem klDiv_pmf_eq_discreteKLDiv {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p q : PMF X} (hsub : p.support ⊆ q.support) :
    klDiv p.toMeasure q.toMeasure =
      ENNReal.ofReal (discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal)) := by
  rw [← ENNReal.ofReal_toReal (klDiv_ne_top ((pmf_toMeasure_ac_iff p q).2 hsub) .of_finite),
    toReal_klDiv_pmf_eq_discreteKLDiv hsub]
/-- KL upper bound `klDiv p q ≤ log η₁` from pointwise density ratio bound `p ≤ η₁ · q`. -/
theorem klDiv_pmf_le_of_mul_le {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p q : PMF X} {η₁ : ℝ} (hη₁ : 0 < η₁)
    (hle : ∀ x, (p x).toReal ≤ η₁ * (q x).toReal) :
    klDiv p.toMeasure q.toMeasure ≤ ENNReal.ofReal (Real.log η₁) := by
  have : Fintype X := Fintype.ofFinite X
  have hsub : p.support ⊆ q.support := fun x hx hqx ↦
    (ENNReal.toReal_pos hx (p.apply_ne_top x)).not_ge (by simpa [hqx] using hle x)
  rw [klDiv_pmf_eq_discreteKLDiv hsub, discreteKLDiv_eq_sum]
  refine ENNReal.ofReal_le_ofReal ((Finset.sum_le_sum (g := fun x ↦ (p x).toReal * Real.log η₁)
    fun x _ ↦ ?_).trans_eq (by rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]))
  by_cases hpx : (p x).toReal = 0; · simp [hpx]
  have hp_pos := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpx)
  have hq_pos := ENNReal.toReal_pos (hsub ((p.mem_support_iff x).2 fun h ↦ hpx (by simp [h])))
    (q.apply_ne_top x)
  exact mul_le_mul_of_nonneg_left ((Real.log_le_log_iff (div_pos hp_pos hq_pos) hη₁).2
    ((div_le_iff₀ hq_pos).2 (hle x))) hp_pos.le
/-- Characterization of finite `edgeDivENN` in terms of `PMF` support inclusions. -/
theorem edgeDivENN_ne_top_iff {K L : ℕ} {α : Fin K → ℝ} (hα : IsValidAlpha α)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P) {k₁ k₂ : Fin K}
    {q : Fin K → PMF (Fin (L + 1))} : edgeDivENN α hP k₁ k₂ q ≠ ⊤ ↔
      (∀ k, (q k).support ⊆ (edgePMF hP k k₁).support) ∧
      (∀ k, (q k).support ⊆ (edgePMF hP k k₂).support) := by
  have hterm r : (∑ k : Fin K, ENNReal.ofReal (α k) *
      klDiv (q k).toMeasure (edgePMF hP k r).toMeasure ≠ ⊤) ↔
      ∀ k, (q k).support ⊆ (edgePMF hP k r).support := by
    simp only [ne_eq, ENNReal.sum_eq_top, Finset.mem_univ, true_and, not_exists,
      ENNReal.mul_eq_top, not_or, not_and]
    exact forall_congr' fun k ↦ ⟨fun h ↦ (pmf_toMeasure_ac_iff _ _).1 (klDiv_ne_top_iff.1
      (h.1 (by simp [not_le.2 (alpha_pos hα k)]))).1, fun hs ↦ ⟨fun _ ↦ klDiv_ne_top
      ((pmf_toMeasure_ac_iff _ _).2 hs) .of_finite, fun ht ↦ absurd ht ENNReal.ofReal_ne_top⟩⟩
  rw [edgeDivENN_def, max_ne_top_iff, hterm k₁, hterm k₂]
/-- Real-valued formula for finite `edgeDivENN`. -/
theorem toReal_edgeDivENN_of_ne_top {K L : ℕ} {α : Fin K → ℝ} (hα : IsValidAlpha α)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P) {k₁ k₂ : Fin K}
    {q : Fin K → PMF (Fin (L + 1))} (hne : edgeDivENN α hP k₁ k₂ q ≠ ⊤) :
    (edgeDivENN α hP k₁ k₂ q).toReal =
      max (∑ k, α k * (klDiv (q k).toMeasure (edgePMF hP k k₁).toMeasure).toReal)
          (∑ k, α k * (klDiv (q k).toMeasure (edgePMF hP k k₂).toMeasure).toReal) := by
  have hsub := (edgeDivENN_ne_top_iff hα hP).1 hne
  have hsum r (hr : ∀ k, (q k).support ⊆ (edgePMF hP k r).support) :
      (∑ k, ENNReal.ofReal (α k) * klDiv (q k).toMeasure (edgePMF hP k r).toMeasure).toReal =
      ∑ k, α k * (klDiv (q k).toMeasure (edgePMF hP k r).toMeasure).toReal := by
    rw [ENNReal.toReal_sum fun k _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (klDiv_ne_top ((pmf_toMeasure_ac_iff _ _).2 (hr k)) .of_finite)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (alpha_pos hα k).le]
  rw [edgeDivENN_def] at hne ⊢; obtain ⟨h1, h2⟩ := max_ne_top_iff.mp hne
  rw [ENNReal.toReal_max h1 h2, hsum k₁ hsub.1, hsum k₂ hsub.2]
theorem edgeDivOpt_nonneg {K L : ℕ} (α : Fin K → ℝ) {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (k₁ k₂ : Fin K) : 0 ≤ edgeDivOpt α hP k₁ k₂ :=
  edgeDivOpt_def α hP k₁ k₂ ▸ ENNReal.toReal_nonneg
/-- Chernoff tilt weight `P(k, k₁, l) ^ (1 - t) * P(k, k₂, l) ^ t`. -/
noncomputable def chernoffTiltWeight {K L : ℕ} (P : Fin K → Fin K → Fin (L + 1) → ℝ)
    (k₁ k₂ : Fin K) (t : ℝ) (k : Fin K) (l : Fin (L + 1)) : ℝ :=
  (P k k₁ l) ^ (1 - t) * (P k k₂ l) ^ t
theorem chernoffTiltWeight_def {K L : ℕ} (P : Fin K → Fin K → Fin (L + 1) → ℝ)
    (k₁ k₂ : Fin K) (t : ℝ) (k : Fin K) (l : Fin (L + 1)) :
    chernoffTiltWeight P k₁ k₂ t k l = (P k k₁ l) ^ (1 - t) * (P k k₂ l) ^ t := by rfl
/-- Chernoff partition function `∑ l, P(k, k₁, l) ^ (1 - t) * P(k, k₂, l) ^ t`. -/
noncomputable def chernoffNormalizer {K L : ℕ} (P : Fin K → Fin K → Fin (L + 1) → ℝ)
    (k₁ k₂ : Fin K) (t : ℝ) (k : Fin K) : ℝ :=
  ∑ l : Fin (L + 1), chernoffTiltWeight P k₁ k₂ t k l
theorem chernoffNormalizer_def {K L : ℕ} (P : Fin K → Fin K → Fin (L + 1) → ℝ)
    (k₁ k₂ : Fin K) (t : ℝ) (k : Fin K) :
    chernoffNormalizer P k₁ k₂ t k = ∑ l : Fin (L + 1), chernoffTiltWeight P k₁ k₂ t k l := by rfl
/-- Exact edge Chernoff dual objective `- ∑ k, α k * log (chernoffNormalizer P k₁ k₂ t k)`. -/
noncomputable def edgeChernoffObjective {K L : ℕ} (α : Fin K → ℝ)
    (P : Fin K → Fin K → Fin (L + 1) → ℝ) (k₁ k₂ : Fin K) (t : ℝ) : ℝ :=
  - ∑ k : Fin K, α k * Real.log (chernoffNormalizer P k₁ k₂ t k)
theorem edgeChernoffObjective_def {K L : ℕ} (α : Fin K → ℝ)
    (P : Fin K → Fin K → Fin (L + 1) → ℝ) (k₁ k₂ : Fin K) (t : ℝ) : edgeChernoffObjective α P
      k₁ k₂ t = - ∑ k : Fin K, α k * Real.log (chernoffNormalizer P k₁ k₂ t k) := by rfl
theorem edgeSupport_iff_of_mul_le {K L : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) {η₁ : ℝ} (hbound : ∀ l i j k, P i j l ≤ η₁ * P i k l)
    (k₁ k₂ k : Fin K) (l : Fin (L + 1)) : P k k₁ l = 0 ↔ P k k₂ l = 0 :=
  ⟨fun h0 ↦ le_antisymm (by simpa [h0] using hbound l k k₂ k₁) (edgeProb_nonneg hP k k₂ l),
   fun h0 ↦ le_antisymm (by simpa [h0] using hbound l k k₁ k₂) (edgeProb_nonneg hP k k₁ l)⟩
private lemma edgeProb_pos {K L : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) {k r : Fin K} {l : Fin (L + 1)} (hne : P k r l ≠ 0) :
    0 < P k r l := lt_of_le_of_ne (edgeProb_nonneg hP k r l) hne.symm
private lemma chernoffTiltWeight_nonneg {K L : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (k₁ k₂ : Fin K) (t : ℝ) (k : Fin K) (l : Fin (L + 1)) :
    0 ≤ chernoffTiltWeight P k₁ k₂ t k l := mul_nonneg (Real.rpow_nonneg
  (edgeProb_nonneg hP k k₁ l) _) (Real.rpow_nonneg (edgeProb_nonneg hP k k₂ l) _)
private lemma chernoffTiltWeight_eq_zero_iff {K L : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) {k₁ k₂ : Fin K} (hsupp : ∀ k l, P k k₁ l = 0 ↔ P k k₂ l = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (k : Fin K) (l : Fin (L + 1)) :
    chernoffTiltWeight P k₁ k₂ t k l = 0 ↔ P k k₁ l = 0 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0; · simp [chernoffTiltWeight_def]
  rcases eq_or_lt_of_le ht.2 with rfl | ht1; · simp [chernoffTiltWeight_def, hsupp k l]
  rw [chernoffTiltWeight_def, mul_eq_zero, Real.rpow_eq_zero (edgeProb_nonneg hP k k₁ l)
    (sub_pos.mpr ht1).ne', Real.rpow_eq_zero (edgeProb_nonneg hP k k₂ l) ht0.ne',
    hsupp k l, or_self]
theorem chernoffNormalizer_pos {K L : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) {k₁ k₂ : Fin K} (hsupp : ∀ k l, P k k₁ l = 0 ↔ P k k₂ l = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (k : Fin K) : 0 < chernoffNormalizer P k₁ k₂ t k := by
  obtain ⟨l₀, hl₀⟩ := exists_edgeProb_pos hP k k₁
  exact lt_of_lt_of_le (lt_of_le_of_ne (chernoffTiltWeight_nonneg hP k₁ k₂ t k l₀)
    (Ne.symm (mt (chernoffTiltWeight_eq_zero_iff hP hsupp ht k l₀).1 hl₀.ne')))
    (Finset.single_le_sum (fun l _ ↦ chernoffTiltWeight_nonneg hP k₁ k₂ t k l)
      (Finset.mem_univ l₀))
theorem chernoffNormalizer_le_one {K L : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (k₁ k₂ : Fin K) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (k : Fin K) :
    chernoffNormalizer P k₁ k₂ t k ≤ 1 := by
  refine (Finset.sum_le_sum fun l _ ↦ Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 ht.2)
    ht.1 (edgeProb_nonneg hP k k₁ l) (edgeProb_nonneg hP k k₂ l) (by ring)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, edgeProb_sum hP k k₁,
    edgeProb_sum hP k k₂]; ring
/-- Exponentially tilted Chernoff `PMF` family on `Fin (L + 1)`. -/
noncomputable def chernoffEdgePMF {K L : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) {k₁ k₂ : Fin K} (hsupp : ∀ k l, P k k₁ l = 0 ↔ P k k₂ l = 0)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (k : Fin K) : PMF (Fin (L + 1)) :=
  PMF.ofFintype (fun l ↦ ENNReal.ofReal (chernoffTiltWeight P k₁ k₂ t k l /
    chernoffNormalizer P k₁ k₂ t k)) (by
      have hp := chernoffNormalizer_pos hP hsupp ht k
      have hP' := ((isValidEdgeProb_iff P).mp hP).1
      have hw l : 0 ≤ chernoffTiltWeight P k₁ k₂ t k l := by
        rw [chernoffTiltWeight_def]
        exact mul_nonneg (Real.rpow_nonneg (hP' k k₁ l) _) (Real.rpow_nonneg (hP' k k₂ l) _)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ div_nonneg (hw _) hp.le),
        ← Finset.sum_div, ← chernoffNormalizer_def, div_self hp.ne', ENNReal.ofReal_one])
theorem chernoffEdgePMF_def {K L : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) {k₁ k₂ : Fin K} (hsupp : ∀ k l, P k k₁ l = 0 ↔ P k k₂ l = 0)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (k : Fin K) :
    chernoffEdgePMF hP hsupp t ht k = PMF.ofFintype (fun l ↦ ENNReal.ofReal
      (chernoffTiltWeight P k₁ k₂ t k l / chernoffNormalizer P k₁ k₂ t k)) (by
        have hp := chernoffNormalizer_pos hP hsupp ht k
        have hP' := ((isValidEdgeProb_iff P).mp hP).1
        have hw l : 0 ≤ chernoffTiltWeight P k₁ k₂ t k l := by
          rw [chernoffTiltWeight_def]
          exact mul_nonneg (Real.rpow_nonneg (hP' k k₁ l) _) (Real.rpow_nonneg (hP' k k₂ l) _)
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ div_nonneg (hw _) hp.le),
          ← Finset.sum_div, ← chernoffNormalizer_def, div_self hp.ne', ENNReal.ofReal_one]) := by
  rfl
@[simp]
theorem chernoffEdgePMF_apply {K L : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) {k₁ k₂ : Fin K} (hsupp : ∀ k l, P k k₁ l = 0 ↔ P k k₂ l = 0)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (k : Fin K) (l : Fin (L + 1)) :
    chernoffEdgePMF hP hsupp t ht k l = ENNReal.ofReal
      (chernoffTiltWeight P k₁ k₂ t k l / chernoffNormalizer P k₁ k₂ t k) := by
  rw [chernoffEdgePMF_def]; rfl
theorem chernoffEdgePMF_toReal {K L : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) {k₁ k₂ : Fin K} (hsupp : ∀ k l, P k k₁ l = 0 ↔ P k k₂ l = 0)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (k : Fin K) (l : Fin (L + 1)) :
    (chernoffEdgePMF hP hsupp t ht k l).toReal =
      chernoffTiltWeight P k₁ k₂ t k l / chernoffNormalizer P k₁ k₂ t k := by
  rw [chernoffEdgePMF_apply, ENNReal.toReal_ofReal (div_nonneg
    (chernoffTiltWeight_nonneg hP k₁ k₂ t k l) (chernoffNormalizer_pos hP hsupp ht k).le)]
theorem support_chernoffEdgePMF {K L : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) {k₁ k₂ : Fin K} (hsupp : ∀ k l, P k k₁ l = 0 ↔ P k k₂ l = 0)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (k : Fin K) :
    (chernoffEdgePMF hP hsupp t ht k).support = (edgePMF hP k k₁).support := by
  ext l; simp only [PMF.mem_support_iff, chernoffEdgePMF_apply, edgePMF_apply, ne_eq,
    ENNReal.ofReal_eq_zero, not_le, div_pos_iff_of_pos_right
      (chernoffNormalizer_pos hP hsupp ht k)]
  exact ⟨fun hw ↦ edgeProb_pos hP (mt (chernoffTiltWeight_eq_zero_iff hP hsupp ht k l).2 hw.ne'),
    fun hp ↦ lt_of_le_of_ne (chernoffTiltWeight_nonneg hP k₁ k₂ t k l)
      (Ne.symm (mt (chernoffTiltWeight_eq_zero_iff hP hsupp ht k l).1 hp.ne'))⟩
theorem chernoffEdgePMF_zero {K L : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) {k₁ k₂ : Fin K} (hsupp : ∀ k l, P k k₁ l = 0 ↔ P k k₂ l = 0)
    (k : Fin K) : chernoffEdgePMF hP hsupp 0 (by simp) k = edgePMF hP k k₁ := by
  ext l; simp [chernoffNormalizer_def, chernoffTiltWeight_def, edgeProb_sum hP k k₁]
theorem chernoffEdgePMF_one {K L : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) {k₁ k₂ : Fin K} (hsupp : ∀ k l, P k k₁ l = 0 ↔ P k k₂ l = 0)
    (k : Fin K) : chernoffEdgePMF hP hsupp 1 (by simp) k = edgePMF hP k k₂ := by
  ext l; simp [chernoffNormalizer_def, chernoffTiltWeight_def, edgeProb_sum hP k k₂]
private lemma support_subset_edgePMF_right {K L : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) {k₁ k₂ : Fin K} (hsupp : ∀ k l, P k k₁ l = 0 ↔ P k k₂ l = 0)
    {q : Fin K → PMF (Fin (L + 1))} (hq : ∀ k, (q k).support ⊆ (edgePMF hP k k₁).support)
    (k : Fin K) : (q k).support ⊆ (edgePMF hP k k₂).support := fun l hl ↦ by
  have h1 : 0 < P k k₁ l := by simpa [PMF.mem_support_iff, edgePMF_apply] using hq k hl
  simpa [PMF.mem_support_iff, edgePMF_apply] using edgeProb_pos hP (mt (hsupp k l).2 h1.ne')

/-- Exact variational Pythagorean identity for edge KL divergence. -/
theorem edgeChernoff_pythagorean {K L : ℕ} (α : Fin K → ℝ)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P) {k₁ k₂ : Fin K}
    (hsupp : ∀ k l, P k k₁ l = 0 ↔ P k k₂ l = 0) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {q : Fin K → PMF (Fin (L + 1))} (hq : ∀ k, (q k).support ⊆ (edgePMF hP k k₁).support) :
    (1 - t) * ∑ k, α k * (klDiv (q k).toMeasure (edgePMF hP k k₁).toMeasure).toReal +
        t * ∑ k, α k * (klDiv (q k).toMeasure (edgePMF hP k k₂).toMeasure).toReal =
      ∑ k, α k * (klDiv (q k).toMeasure (chernoffEdgePMF hP hsupp t ht k).toMeasure).toReal +
        edgeChernoffObjective α P k₁ k₂ t := by
  have hk k : (1 - t) * (klDiv (q k).toMeasure (edgePMF hP k k₁).toMeasure).toReal +
      t * (klDiv (q k).toMeasure (edgePMF hP k k₂).toMeasure).toReal = (klDiv (q k).toMeasure
        (chernoffEdgePMF hP hsupp t ht k).toMeasure).toReal -
        Real.log (chernoffNormalizer P k₁ k₂ t k) := by
    have hZ := chernoffNormalizer_pos hP hsupp ht k
    rw [toReal_klDiv_pmf_eq_discreteKLDiv (hq k),
      toReal_klDiv_pmf_eq_discreteKLDiv (support_subset_edgePMF_right hP hsupp hq k),
      toReal_klDiv_pmf_eq_discreteKLDiv (by rw [support_chernoffEdgePMF]; exact hq k)]
    simp_rw [discreteKLDiv_eq_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, show Real.log (chernoffNormalizer P k₁ k₂ t k) = ∑ l,
      (q k l).toReal * Real.log (chernoffNormalizer P k₁ k₂ t k) by
        rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul], ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hql : q k l = 0; · simp [hql]
    have hq_pos := ENNReal.toReal_pos hql ((q k).apply_ne_top l)
    have hp₁ : 0 < P k k₁ l := by
      simpa [PMF.mem_support_iff, edgePMF_apply] using hq k (((q k).mem_support_iff l).2 hql)
    have hp₂ := edgeProb_pos hP (mt (hsupp k l).2 hp₁.ne')
    have hw : 0 < chernoffTiltWeight P k₁ k₂ t k l :=
      mul_pos (Real.rpow_pos_of_pos hp₁ _) (Real.rpow_pos_of_pos hp₂ _)
    rw [edgePMF_toReal, edgePMF_toReal, chernoffEdgePMF_toReal, Real.log_div hq_pos.ne' hp₁.ne',
      Real.log_div hq_pos.ne' hp₂.ne', Real.log_div hq_pos.ne' (div_pos hw hZ).ne',
      Real.log_div hw.ne' hZ.ne', chernoffTiltWeight_def, Real.log_mul
      (Real.rpow_pos_of_pos hp₁ _).ne' (Real.rpow_pos_of_pos hp₂ _).ne',
      Real.log_rpow hp₁, Real.log_rpow hp₂]; ring
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp_rw [mul_left_comm (1 - t), mul_left_comm t, ← mul_add, hk, mul_sub]
  rw [Finset.sum_sub_distrib, edgeChernoffObjective_def, sub_eq_add_neg]
private lemma continuous_chernoffTiltWeight {K L : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) {k₁ k₂ : Fin K} (hsupp : ∀ k l, P k k₁ l = 0 ↔ P k k₂ l = 0)
    (k : Fin K) (l : Fin (L + 1)) :
    Continuous (fun t : ℝ ↦ chernoffTiltWeight P k₁ k₂ t k l) := by
  by_cases h0 : P k k₁ l = 0
  · exact continuous_const.congr (f := fun _ : ℝ ↦ (0 : ℝ)) fun t ↦ by
      rw [chernoffTiltWeight_def, h0, (hsupp k l).1 h0]; by_cases ht : t = 0 <;> simp [ht]
  · exact (continuous_const.rpow (continuous_const.sub continuous_id) fun _ ↦ Or.inl
      (edgeProb_pos hP h0).ne').mul (continuous_const.rpow continuous_id fun _ ↦ Or.inl
      (edgeProb_pos hP (mt (hsupp k l).2 h0)).ne')
private lemma continuousOn_chernoffWeightedKL {K L : ℕ} (α : Fin K → ℝ)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P) {k₁ k₂ : Fin K}
    (hsupp : ∀ k l, P k k₁ l = 0 ↔ P k k₂ l = 0) (r : Fin K) (hr : r = k₁ ∨ r = k₂) :
    ContinuousOn (fun t : ℝ ↦ ∑ k, α k * discreteKLDiv (fun l ↦
      chernoffTiltWeight P k₁ k₂ t k l / chernoffNormalizer P k₁ k₂ t k) (P k r))
      (Set.Icc 0 1) := by
  simp_rw [discreteKLDiv_eq_sum]
  refine continuousOn_finsetSum Finset.univ fun k _ ↦ .mul continuousOn_const <|
    continuousOn_finsetSum Finset.univ fun l _ ↦ ?_
  by_cases h0 : P k k₁ l = 0
  · exact continuousOn_const.congr (f := fun _ : ℝ ↦ (0 : ℝ)) fun t ht ↦ by
      simp [(chernoffTiltWeight_eq_zero_iff hP hsupp ht k l).2 h0]
  · have hpr : 0 < P k r l :=
      hr.elim (fun h ↦ h ▸ edgeProb_pos hP h0) fun h ↦ h ▸ edgeProb_pos hP (mt (hsupp k l).2 h0)
    have hq := (continuous_chernoffTiltWeight hP hsupp k l).continuousOn.div
      (continuousOn_finsetSum Finset.univ fun m _ ↦
        (continuous_chernoffTiltWeight hP hsupp k m).continuousOn)
      fun t ht ↦ (chernoffNormalizer_pos hP hsupp ht k).ne'
    refine hq.mul ((hq.div continuousOn_const fun _ _ ↦ hpr.ne').log fun t ht ↦ (div_pos
      (div_pos (lt_of_le_of_ne (chernoffTiltWeight_nonneg hP k₁ k₂ t k l)
        (Ne.symm (mt (chernoffTiltWeight_eq_zero_iff hP hsupp ht k l).1 h0)))
        (chernoffNormalizer_pos hP hsupp ht k)) hpr).ne')
private lemma edgeChernoffObjective_le_edgeDivENN {K L : ℕ} {α : Fin K → ℝ} (hα : IsValidAlpha α)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P) {k₁ k₂ : Fin K}
    (hsupp : ∀ k l, P k k₁ l = 0 ↔ P k k₂ l = 0) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (q : Fin K → PMF (Fin (L + 1))) :
    ENNReal.ofReal (edgeChernoffObjective α P k₁ k₂ t) ≤ edgeDivENN α hP k₁ k₂ q := by
  by_cases hq_top : edgeDivENN α hP k₁ k₂ q = ⊤; · simp [hq_top]
  have hpy := edgeChernoff_pythagorean α hP hsupp ht ((edgeDivENN_ne_top_iff hα hP).1 hq_top).1
  have hnn : 0 ≤ ∑ k, α k * (klDiv (q k).toMeasure
      (chernoffEdgePMF hP hsupp t ht k).toMeasure).toReal :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (alpha_pos hα k).le ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal hq_top, toReal_edgeDivENN_of_ne_top hα hP hq_top]
  set S₁ := ∑ k, α k * (klDiv (q k).toMeasure (edgePMF hP k k₁).toMeasure).toReal
  set S₂ := ∑ k, α k * (klDiv (q k).toMeasure (edgePMF hP k k₂).toMeasure).toReal
  exact ENNReal.ofReal_le_ofReal (by
    nlinarith [ht.1, ht.2, le_max_left S₁ S₂, le_max_right S₁ S₂])
/-- Existence of a Chernoff-tilted PMF `q⋆` equalizing both edge KL sums and attaining
`edgeDivOpt`. -/
theorem exists_chernoffEdgePMF_eq_edgeDivOpt {K L : ℕ} {α : Fin K → ℝ} (hα : IsValidAlpha α)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P) {k₁ k₂ : Fin K}
    (hsupp : ∀ k l, P k k₁ l = 0 ↔ P k k₂ l = 0) :
    ∃ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      (∑ k, α k * (klDiv (chernoffEdgePMF hP hsupp t ht k).toMeasure
        (edgePMF hP k k₁).toMeasure).toReal = edgeDivOpt α hP k₁ k₂) ∧
      (∑ k, α k * (klDiv (chernoffEdgePMF hP hsupp t ht k).toMeasure
        (edgePMF hP k k₂).toMeasure).toReal = edgeDivOpt α hP k₁ k₂) ∧
      edgeDivENN α hP k₁ k₂ (chernoffEdgePMF hP hsupp t ht) =
        ENNReal.ofReal (edgeDivOpt α hP k₁ k₂) ∧
      edgeChernoffObjective α P k₁ k₂ t = edgeDivOpt α hP k₁ k₂ := by
  let S r (q : Fin K → PMF (Fin (L + 1))) :=
    ∑ k, α k * (klDiv (q k).toMeasure (edgePMF hP k r).toMeasure).toReal
  let f r (t : ℝ) := ∑ k, α k * discreteKLDiv
    (fun l ↦ chernoffTiltWeight P k₁ k₂ t k l / chernoffNormalizer P k₁ k₂ t k) (P k r)
  have hf_eq r {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
      (hsub : ∀ k, (chernoffEdgePMF hP hsupp t ht k).support ⊆ (edgePMF hP k r).support) :
      f r t = S r (chernoffEdgePMF hP hsupp t ht) := Finset.sum_congr rfl fun k _ ↦ by
    rw [toReal_klDiv_pmf_eq_discreteKLDiv (hsub k)]
    simp_rw [chernoffEdgePMF_toReal, edgePMF_toReal]
  have hsub₁ t (ht : t ∈ Set.Icc (0 : ℝ) 1) k := (support_chernoffEdgePMF hP hsupp t ht k).subset
  have hsub₂ t (ht : t ∈ Set.Icc (0 : ℝ) 1) := support_subset_edgePMF_right hP hsupp (hsub₁ t ht)
  have hnn q r : 0 ≤ S r q :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (alpha_pos hα k).le ENNReal.toReal_nonneg
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    ((continuousOn_chernoffWeightedKL α hP hsupp k₁ (Or.inl rfl)).sub
      (continuousOn_chernoffWeightedKL α hP hsupp k₂ (Or.inr rfl)))
    ⟨by change f k₁ 0 - f k₂ 0 ≤ 0
        rw [hf_eq k₁ (by simp) (hsub₁ 0 (by simp)), hf_eq k₂ (by simp) (hsub₂ 0 (by simp))]
        linarith [hnn (chernoffEdgePMF hP hsupp 0 (by simp)) k₂, show S k₁ (chernoffEdgePMF
          hP hsupp 0 (by simp)) = 0 by simp [S, chernoffEdgePMF_zero, klDiv_self]],
     by change 0 ≤ f k₁ 1 - f k₂ 1
        rw [hf_eq k₁ (by simp) (hsub₁ 1 (by simp)), hf_eq k₂ (by simp) (hsub₂ 1 (by simp))]
        linarith [hnn (chernoffEdgePMF hP hsupp 1 (by simp)) k₁, show S k₂ (chernoffEdgePMF
          hP hsupp 1 (by simp)) = 0 by simp [S, chernoffEdgePMF_one, klDiv_self]]⟩
  have heq : S k₁ (chernoffEdgePMF hP hsupp t ht) = S k₂ (chernoffEdgePMF hP hsupp t ht) := by
    rw [← hf_eq k₁ ht (hsub₁ t ht), ← hf_eq k₂ ht (hsub₂ t ht)]; exact sub_eq_zero.mp hgt
  have hsum_obj : S k₁ (chernoffEdgePMF hP hsupp t ht) = edgeChernoffObjective α P k₁ k₂ t := by
    have hpy := edgeChernoff_pythagorean α hP hsupp ht (hsub₁ t ht)
    simp only [klDiv_self, ENNReal.toReal_zero, mul_zero, Finset.sum_const_zero, zero_add] at hpy
    dsimp only [S] at heq ⊢; rw [← hpy, ← heq]; ring
  have henn : edgeDivENN α hP k₁ k₂ (chernoffEdgePMF hP hsupp t ht) =
      ENNReal.ofReal (edgeChernoffObjective α P k₁ k₂ t) := by
    have hne := (edgeDivENN_ne_top_iff hα hP).2 ⟨hsub₁ t ht, hsub₂ t ht⟩
    rw [← ENNReal.ofReal_toReal hne, toReal_edgeDivENN_of_ne_top hα hP hne]
    change ENNReal.ofReal (max (S k₁ _) (S k₂ _)) = _; rw [← heq, max_self, hsum_obj]
  have hopt : edgeDivOpt α hP k₁ k₂ = edgeChernoffObjective α P k₁ k₂ t := by
    rw [edgeDivOpt_def, le_antisymm (henn ▸ iInf_le _ _)
      (le_iInf fun q ↦ edgeChernoffObjective_le_edgeDivENN hα hP hsupp ht q),
      ENNReal.toReal_ofReal (hsum_obj ▸ hnn _ k₁)]
  exact ⟨t, ht, hsum_obj.trans hopt.symm, heq.symm.trans (hsum_obj.trans hopt.symm),
    henn.trans (congrArg ENNReal.ofReal hopt.symm), hopt.symm⟩
/-- Exact Chernoff duality `edgeDivOpt = sSup (edgeChernoffObjective '' [0, 1])`. -/
theorem edgeDivOpt_eq_sSup_chernoff_of_support {K L : ℕ} {α : Fin K → ℝ} (hα : IsValidAlpha α)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P) {k₁ k₂ : Fin K}
    (hsupp : ∀ k l, P k k₁ l = 0 ↔ P k k₂ l = 0) :
    edgeDivOpt α hP k₁ k₂ = sSup (edgeChernoffObjective α P k₁ k₂ '' Set.Icc (0 : ℝ) 1) := by
  obtain ⟨t, ht, _, _, hq_enn, hopt⟩ := exists_chernoffEdgePMF_eq_edgeDivOpt hα hP hsupp
  have hub s (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      edgeChernoffObjective α P k₁ k₂ s ≤ edgeDivOpt α hP k₁ k₂ :=
    (ENNReal.ofReal_le_ofReal_iff (edgeDivOpt_nonneg α hP k₁ k₂)).1
      ((le_iInf fun q ↦ edgeChernoffObjective_le_edgeDivENN hα hP hsupp hs q).trans
        ((iInf_le _ _).trans_eq hq_enn))
  exact le_antisymm (hopt ▸ le_csSup ⟨_, fun _ ⟨s, hs, hsy⟩ ↦ hsy ▸ hub s hs⟩ ⟨t, ht, rfl⟩)
    (csSup_le ⟨_, ⟨0, by simp, rfl⟩⟩ fun _ ⟨s, hs, hsy⟩ ↦ hsy ▸ hub s hs)
/-- Exact Chernoff duality under bounded edge-probability ratios (`Assumption1`). -/
theorem edgeDivOpt_eq_sSup_chernoff {K L : ℕ} {α : Fin K → ℝ} (hα : IsValidAlpha α)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P) {η₁ : ℝ} (_hη₁ : 0 < η₁)
    (hbound : ∀ l i j k, P i j l ≤ η₁ * P i k l) (k₁ k₂ : Fin K) :
    edgeDivOpt α hP k₁ k₂ = sSup (edgeChernoffObjective α P k₁ k₂ '' Set.Icc (0 : ℝ) 1) :=
  edgeDivOpt_eq_sSup_chernoff_of_support hα hP (edgeSupport_iff_of_mul_le hP hbound k₁ k₂)
private lemma rpow_tilt_bounds {p₁ p₂ η₁ t : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hη₁ : 0 < η₁)
    (hη_ge1 : 1 ≤ η₁) (ht : t ∈ Set.Icc (0 : ℝ) 1) (h12 : p₁ ≤ η₁ * p₂) (h21 : p₂ ≤ η₁ * p₁) :
    η₁⁻¹ * p₁ ≤ p₁ ^ (1 - t) * p₂ ^ t ∧ p₁ ^ (1 - t) * p₂ ^ t ≤ η₁ * p₁ := by
  have aux {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ η₁ * b) : a ^ t ≤ η₁ * b ^ t :=
    (Real.rpow_le_rpow ha.le h ht.1).trans <| (Real.mul_rpow hη₁.le hb.le).trans_le <|
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hη_ge1 ht.2)
        (Real.rpow_nonneg hb.le _)).trans_eq (by rw [Real.rpow_one])
  have hpow : p₁ ^ (1 - t) * p₁ ^ t = p₁ := by
    rw [← Real.rpow_add hp₁, sub_add_cancel, Real.rpow_one]
  have hp_nn : 0 ≤ p₁ ^ (1 - t) := Real.rpow_nonneg hp₁.le _
  exact ⟨(show η₁⁻¹ * p₁ = p₁ ^ (1 - t) * (η₁⁻¹ * p₁ ^ t) by rw [mul_left_comm, hpow]).trans_le
      (mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ hη₁).2 (aux hp₁ hp₂ h12)) hp_nn),
    (mul_le_mul_of_nonneg_left (aux hp₂ hp₁ h21) hp_nn).trans_eq (by rw [mul_left_comm, hpow])⟩
/-- Pointwise likelihood-ratio bounds `η₁⁻² · P(k, k₁, l) ≤ q_t(k, l) ≤ η₁² · P(k, k₁, l)`. -/
theorem chernoffEdgePMF_toReal_bounds {K L : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) {η₁ : ℝ} (hη₁ : 0 < η₁) (hbound : ∀ l i j k, P i j l ≤ η₁ * P i k l)
    {k₁ k₂ : Fin K} {hsupp : ∀ k l, P k k₁ l = 0 ↔ P k k₂ l = 0}
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (k : Fin K) (l : Fin (L + 1)) :
    η₁ ^ (-2 : ℝ) * P k k₁ l ≤ (chernoffEdgePMF hP hsupp t ht k l).toReal ∧
      (chernoffEdgePMF hP hsupp t ht k l).toReal ≤ η₁ ^ (2 : ℝ) * P k k₁ l := by
  obtain ⟨l₀, hl₀⟩ := exists_edgeProb_pos hP k k₁
  have hη_ge1 : 1 ≤ η₁ := le_of_mul_le_mul_right (by simpa using hbound l₀ k k₁ k₁) hl₀
  have hw m : η₁⁻¹ * P k k₁ m ≤ chernoffTiltWeight P k₁ k₂ t k m ∧
      chernoffTiltWeight P k₁ k₂ t k m ≤ η₁ * P k k₁ m := by
    by_cases hm : P k k₁ m = 0
    · simp [hm, (chernoffTiltWeight_eq_zero_iff hP hsupp ht k m).2 hm]
    · exact rpow_tilt_bounds (edgeProb_pos hP hm) (edgeProb_pos hP (mt (hsupp k m).2 hm))
        hη₁ hη_ge1 ht (hbound m k k₁ k₂) (hbound m k k₂ k₁)
  have hZ_lo : η₁⁻¹ ≤ chernoffNormalizer P k₁ k₂ t k := by
    simpa [← chernoffNormalizer_def, ← Finset.mul_sum, edgeProb_sum hP k k₁] using
      Finset.sum_le_sum (s := Finset.univ) fun m _ ↦ (hw m).1
  have hZ_hi : chernoffNormalizer P k₁ k₂ t k ≤ η₁ := by
    simpa [← chernoffNormalizer_def, ← Finset.mul_sum, edgeProb_sum hP k k₁] using
      Finset.sum_le_sum (s := Finset.univ) fun m _ ↦ (hw m).2
  have hsq : η₁ ^ (2 : ℝ) = η₁ * η₁ := by
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq]
  rw [chernoffEdgePMF_toReal, Real.rpow_neg hη₁.le, hsq]
  exact ⟨(div_le_div₀ (chernoffTiltWeight_nonneg hP k₁ k₂ t k l) (hw l).1
      (chernoffNormalizer_pos hP hsupp ht k) hZ_hi).trans_eq'
      (by rw [div_eq_mul_inv, mul_inv]; ring),
    (div_le_div₀ (mul_nonneg hη₁.le (edgeProb_nonneg hP k k₁ l)) (hw l).2
      (inv_pos.2 hη₁) hZ_lo).trans_eq (by rw [div_inv_eq_mul]; ring)⟩
/-- Symmetric likelihood-ratio bounds for `chernoffEdgePMF` relative to `P(k, k₂, l)`. -/
theorem chernoffEdgePMF_toReal_bounds_right {K L : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) {η₁ : ℝ} (hη₁ : 0 < η₁) (hbound : ∀ l i j k, P i j l ≤ η₁ * P i k l)
    {k₁ k₂ : Fin K} {hsupp : ∀ k l, P k k₁ l = 0 ↔ P k k₂ l = 0}
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (k : Fin K) (l : Fin (L + 1)) :
    η₁ ^ (-2 : ℝ) * P k k₂ l ≤ (chernoffEdgePMF hP hsupp t ht k l).toReal ∧
      (chernoffEdgePMF hP hsupp t ht k l).toReal ≤ η₁ ^ (2 : ℝ) * P k k₂ l := by
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  have heq : chernoffEdgePMF hP hsupp t ht k l =
      chernoffEdgePMF hP (fun k l ↦ (hsupp k l).symm) (1 - t) ht' k l := by
    congr 1; ext m; simp only [chernoffEdgePMF_apply, chernoffNormalizer_def]
    simp_rw [show ∀ r, chernoffTiltWeight P k₁ k₂ t k r = chernoffTiltWeight P k₂ k₁ (1 - t) k r
      from fun r ↦ by simp only [chernoffTiltWeight_def, sub_sub_cancel, mul_comm]]
  rw [heq]; exact chernoffEdgePMF_toReal_bounds hP hη₁ hbound ht' k l
/-- Upper bound `edgeDivOpt α hP k₁ k₂ ≤ Real.log η₁` under bounded edge-probability ratios. -/
theorem edgeDivOpt_le_log {K L : ℕ} {α : Fin K → ℝ} (hα : IsValidAlpha α)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P) {η₁ : ℝ} (hη₁ : 0 < η₁)
    (hbound : ∀ l i j k, P i j l ≤ η₁ * P i k l) (k₁ k₂ : Fin K) :
    edgeDivOpt α hP k₁ k₂ ≤ Real.log η₁ := by
  have h2 : ∑ k : Fin K, ENNReal.ofReal (α k) *
      klDiv (edgePMF hP k k₁).toMeasure (edgePMF hP k k₂).toMeasure ≤
      ENNReal.ofReal (Real.log η₁) := by
    refine (Finset.sum_le_sum fun k _ ↦ mul_le_mul_right (klDiv_pmf_le_of_mul_le hη₁ fun l ↦ by
      simpa only [edgePMF_toReal] using hbound l k k₁ k₂) _).trans_eq ?_
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ (alpha_pos hα k).le),
      ((isValidAlpha_iff α).mp hα).2, ENNReal.ofReal_one, one_mul]
  obtain ⟨l, hl⟩ := exists_edgeProb_pos hP k₁ k₁
  rw [edgeDivOpt_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((iInf_le _ fun k ↦ edgePMF hP k k₁).trans
    (by rw [edgeDivENN_def]; simpa using h2))).trans_eq (ENNReal.toReal_ofReal (Real.log_nonneg
      (le_of_mul_le_mul_right (by simpa using hbound l k₁ k₁ k₁) hl)))

/-! ### 4. Equal-Divergence Characterization of CLSBM Minimizers (`lem:D`) -/
/-- Predicate asserting that `(k₁, k₂, qA, Q_X)` minimizes `clsbmDivergence` (`lem:D`). -/
def IsClsbmDivergenceMinimizer {K L d : ℕ} (hK : 2 ≤ K) (α : Fin K → ℝ)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (n : ℕ) (k₁ k₂ : Fin K)
    (qA : Fin K → PMF (Fin (L + 1))) (Q_X : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  k₁ ≠ k₂ ∧ IsProbabilityMeasure Q_X ∧
    edgeDivENN α hP k₁ k₂ qA = ENNReal.ofReal (edgeDivOpt α hP k₁ k₂) ∧
    attrDivENN μ k₁ k₂ Q_X = ENNReal.ofReal (attrDivOpt μ k₁ k₂) ∧
    pairDivergence α hP μ n k₁ k₂ = clsbmDivergence hK α hP μ n
theorem isClsbmDivergenceMinimizer_iff {K L d : ℕ} (hK : 2 ≤ K) (α : Fin K → ℝ)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (n : ℕ) (k₁ k₂ : Fin K)
    (qA : Fin K → PMF (Fin (L + 1))) (Q_X : Measure (EuclideanSpace ℝ (Fin d))) :
    IsClsbmDivergenceMinimizer hK α hP μ n k₁ k₂ qA Q_X ↔ k₁ ≠ k₂ ∧ IsProbabilityMeasure Q_X ∧
      edgeDivENN α hP k₁ k₂ qA = ENNReal.ofReal (edgeDivOpt α hP k₁ k₂) ∧
      attrDivENN μ k₁ k₂ Q_X = ENNReal.ofReal (attrDivOpt μ k₁ k₂) ∧
      pairDivergence α hP μ n k₁ k₂ = clsbmDivergence hK α hP μ n := by rfl
/-- Existence of a CLSBM divergence minimizer with Chernoff bounds and `midpointGaussian`. -/
theorem exists_clsbmDivergence_minimizer {K L d : ℕ} (hK : 2 ≤ K) {α : Fin K → ℝ}
    (hα : IsValidAlpha α) {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    {μ : Fin K → EuclideanSpace ℝ (Fin d)} {η₁ η₂ : ℝ} (hAssump : Assumption1 P μ η₁ η₂)
    (n : ℕ) : ∃ (k₁ k₂ : Fin K) (qA : Fin K → PMF (Fin (L + 1)))
      (Q_X : Measure (EuclideanSpace ℝ (Fin d))),
      IsClsbmDivergenceMinimizer hK α hP μ n k₁ k₂ qA Q_X ∧ Q_X = midpointGaussian (μ k₁) (μ k₂) ∧
      (∀ k l, η₁ ^ (-2 : ℝ) * P k k₁ l ≤ (qA k l).toReal ∧
        (qA k l).toReal ≤ η₁ ^ (2 : ℝ) * P k k₁ l) ∧
      (∀ k l, η₁ ^ (-2 : ℝ) * P k k₂ l ≤ (qA k l).toReal ∧
        (qA k l).toReal ≤ η₁ ^ (2 : ℝ) * P k k₂ l) := by
  obtain ⟨hη₁, _, hbound, _⟩ := (assumption1_iff P μ η₁ η₂).mp hAssump
  obtain ⟨⟨k₁, k₂⟩, hmem, hmin⟩ := (Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 ≠ p.2)
    |>.exists_min_image (fun p ↦ pairDivergence α hP μ n p.1 p.2)
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩
  obtain ⟨t, ht, _, _, hqA, _⟩ :=
    exists_chernoffEdgePMF_eq_edgeDivOpt hα hP (edgeSupport_iff_of_mul_le hP hbound k₁ k₂)
  have hdiv : pairDivergence α hP μ n k₁ k₂ = clsbmDivergence hK α hP μ n := by
    rw [clsbmDivergence_def]; exact le_antisymm (Finset.le_inf' _ _ hmin) (Finset.inf'_le _ hmem)
  exact ⟨k₁, k₂, chernoffEdgePMF hP _ t ht, midpointGaussian (μ k₁) (μ k₂), ⟨(Finset.mem_filter.mp
    hmem).2, inferInstance, hqA, by rw [attrDivENN_midpoint_eq, attrDivOpt_eq], hdiv⟩, rfl,
    fun k l ↦ chernoffEdgePMF_toReal_bounds hP hη₁ hbound ht k l,
    fun k l ↦ chernoffEdgePMF_toReal_bounds_right hP hη₁ hbound ht k l⟩
private lemma edgeDivENN_mix_step_lt {K L : ℕ} {α : Fin K → ℝ} (hα : IsValidAlpha α)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P) {r₁ r₂ : Fin K}
    (hr_supp : ∀ k l, P k r₁ l = 0 ↔ P k r₂ l = 0) {qA : Fin K → PMF (Fin (L + 1))}
    (hqA : edgeDivENN α hP r₁ r₂ qA = ENNReal.ofReal (edgeDivOpt α hP r₁ r₂)) :
    ∑ k, α k * (klDiv (qA k).toMeasure (edgePMF hP k r₁).toMeasure).toReal ≤
      ∑ k, α k * (klDiv (qA k).toMeasure (edgePMF hP k r₂).toMeasure).toReal := by
  let S r (q : Fin K → PMF (Fin (L + 1))) :=
    ∑ k, α k * (klDiv (q k).toMeasure (edgePMF hP k r).toMeasure).toReal
  have hne : edgeDivENN α hP r₁ r₂ qA ≠ ⊤ := hqA ▸ ENNReal.ofReal_ne_top
  obtain ⟨hq₁, hq₂⟩ := (edgeDivENN_ne_top_iff hα hP).1 hne
  have hopt : max (S r₁ qA) (S r₂ qA) = edgeDivOpt α hP r₁ r₂ := by
    rw [← toReal_edgeDivENN_of_ne_top hα hP hne, hqA,
      ENNReal.toReal_ofReal (edgeDivOpt_nonneg ..)]
  by_contra hnot; push Not at hnot
  obtain ⟨k', _, hk'⟩ := Finset.exists_lt_of_sum_lt hnot
  have hαk := alpha_pos hα k'; let p₁ := edgePMF hP k' r₁; let p₂ := edgePMF hP k' r₂
  have hk₁_pos := lt_of_le_of_lt ENNReal.toReal_nonneg (lt_of_mul_lt_mul_left hk' hαk.le)
  set M := (klDiv p₁.toMeasure p₂.toMeasure).toReal; set δ := S r₁ qA - S r₂ qA
  have hM1 : 0 < M + 1 := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  set ε : ℝ := min (2⁻¹ : ℝ) (δ / (2 * (α k' * (M + 1))))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr hnot) (by positivity))
  let a : ℝ≥0 := ⟨1 - ε, by linarith [show ε ≤ 2⁻¹ from min_le_left _ _]⟩
  let b : ℝ≥0 := ⟨ε, hε_pos.le⟩; have hab : a + b = 1 := Subtype.ext (sub_add_cancel 1 ε)
  let q' : Fin K → PMF (Fin (L + 1)) := fun k ↦ if k = k' then (qA k').mix hab p₁ else qA k
  have hmix (r : PMF (Fin (L + 1))) (hqr : (qA k').support ⊆ r.support)
      (hpr : p₁.support ⊆ r.support) : klDiv (q' k').toMeasure r.toMeasure ≠ ⊤ ∧
      (klDiv (q' k').toMeasure r.toMeasure).toReal ≤ (1 - ε) * (klDiv (qA k').toMeasure
        r.toMeasure).toReal + ε * (klDiv p₁.toMeasure r.toMeasure).toReal := by
    have h1 := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := a))
      (klDiv_ne_top ((pmf_toMeasure_ac_iff _ _).2 hqr) .of_finite)
    have h2 := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := b))
      (klDiv_ne_top ((pmf_toMeasure_ac_iff _ _).2 hpr) .of_finite)
    have hle : klDiv (q' k').toMeasure r.toMeasure ≤ (a : ℝ≥0∞) *
        klDiv (qA k').toMeasure r.toMeasure + (b : ℝ≥0∞) * klDiv p₁.toMeasure r.toMeasure := by
      simpa [q', PMF.toMeasure_mix, ← add_smul, hab] using klDiv_smul_add_smul_le_add
        (μ₁ := (qA k').toMeasure) (μ₂ := p₁.toMeasure) (ν₁ := r.toMeasure)
        (ν₂ := r.toMeasure) hab
    have htop := ENNReal.add_ne_top.2 ⟨h1, h2⟩; have hm := ENNReal.toReal_mono htop hle
    simp only [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.coe_toReal] at hm
    exact ⟨ne_top_of_le_ne_top htop hle, hm⟩
  have hm1 := hmix p₁ (hq₁ k') (Subset.refl _)
  rw [klDiv_self, ENNReal.toReal_zero, mul_zero, add_zero] at hm1
  have hm2 := hmix p₂ (hq₂ k')
    (support_subset_edgePMF_right hP hr_supp (q := fun k ↦ edgePMF hP k r₁) (fun _ _ h ↦ h) k')
  have hsup {r} (hm : klDiv (q' k').toMeasure (edgePMF hP k' r).toMeasure ≠ ⊤)
      (hq : ∀ k, (qA k).support ⊆ (edgePMF hP k r).support) k :
      (q' k).support ⊆ (edgePMF hP k r).support := by
    rcases eq_or_ne k k' with rfl | hk
    · exact (pmf_toMeasure_ac_iff _ _).1 (klDiv_ne_top_iff.1 hm).1
    · simpa [q', hk] using hq k
  have hq'_ne := (edgeDivENN_ne_top_iff hα hP).2 ⟨hsup hm1.1 hq₁, hsup hm2.1 hq₂⟩
  have hdiff r : S r q' - S r qA = α k' * ((klDiv (q' k').toMeasure
      (edgePMF hP k' r).toMeasure).toReal -
      (klDiv (qA k').toMeasure (edgePMF hP k' r).toMeasure).toReal) := by
    dsimp [S]; rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k'
      (fun _ _ hk ↦ by simp [q', hk]) (by simp)]; ring
  have hS1' : S r₁ q' < S r₁ qA := by nlinarith [hdiff r₁, hm1.2, mul_pos hε_pos hk₁_pos, hαk]
  have hS2' : S r₂ q' < S r₁ qA := by
    have hle := (le_div_iff₀ (mul_pos two_pos (mul_pos hαk hM1))).mp
      (show ε ≤ δ / (2 * (α k' * (M + 1))) from min_le_right _ _)
    nlinarith [hdiff r₂, hm2.2, mul_pos hαk hε_pos, mul_nonneg hε_pos.le
      (ENNReal.toReal_nonneg (a := klDiv (qA k').toMeasure p₂.toMeasure))]
  have hopt_le := (edgeDivOpt_def α hP r₁ r₂).symm ▸ ENNReal.toReal_mono hq'_ne (iInf_le _ q')
  rw [toReal_edgeDivENN_of_ne_top hα hP hq'_ne] at hopt_le
  linarith [max_lt hS1' hS2', show S r₁ qA ≤ max (S r₁ q') (S r₂ q') by
    simpa [S, ← hopt, max_eq_left hnot.le] using hopt_le]
/-- Equal edge-KL sums for every minimizer of `edgeDivOpt` (`lem:D`). -/
theorem eq_of_edgeDivENN_eq_edgeDivOpt {K L : ℕ} {α : Fin K → ℝ} (hα : IsValidAlpha α)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P) {k₁ k₂ : Fin K}
    (hsupp : ∀ k l, P k k₁ l = 0 ↔ P k k₂ l = 0) {qA : Fin K → PMF (Fin (L + 1))}
    (hqA : edgeDivENN α hP k₁ k₂ qA = ENNReal.ofReal (edgeDivOpt α hP k₁ k₂)) :
    ∑ k, α k * (klDiv (qA k).toMeasure (edgePMF hP k k₁).toMeasure).toReal =
      ∑ k, α k * (klDiv (qA k).toMeasure (edgePMF hP k k₂).toMeasure).toReal :=
  le_antisymm (edgeDivENN_mix_step_lt hα hP hsupp hqA) (edgeDivENN_mix_step_lt hα hP
    (fun k l ↦ (hsupp k l).symm)
    (by simpa only [edgeDivENN_def, edgeDivOpt_def, max_comm] using hqA))
/-- Equal attribute KL divergences for every minimizer of `attrDivOpt` (`lem:D`). -/
theorem eq_of_attrDivENN_eq_attrDivOpt {K d : ℕ} (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (k₁ k₂ : Fin K) {Q_X : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Q_X]
    (hQ : attrDivENN μ k₁ k₂ Q_X = ENNReal.ofReal (attrDivOpt μ k₁ k₂)) :
    (klDiv Q_X (multivariateGaussian (μ k₁) 1)).toReal =
      (klDiv Q_X (multivariateGaussian (μ k₂) 1)).toReal := by
  have hne : attrDivENN μ k₁ k₂ Q_X ≠ ⊤ := hQ ▸ ENNReal.ofReal_ne_top
  have hne' := max_ne_top_iff.mp (attrDivENN_def μ k₁ k₂ Q_X ▸ hne)
  have hmax := congrArg ENNReal.toReal hQ
  set a := (klDiv Q_X (multivariateGaussian (μ k₁) 1)).toReal
  set b := (klDiv Q_X (multivariateGaussian (μ k₂) 1)).toReal
  rw [ENNReal.toReal_ofReal (attrDivOpt_nonneg μ k₁ k₂), attrDivENN_def,
    ENNReal.toReal_max hne'.1 hne'.2, attrDivOpt_eq] at hmax
  linarith [attrDiv_midpoint_pythagorean μ k₁ k₂ hne,
    ENNReal.toReal_nonneg (a := klDiv Q_X (midpointGaussian (μ k₁) (μ k₂))),
    le_max_left a b, le_max_right a b]
/-- Equal edge-KL sums and equal attribute KL divergences for every `clsbmDivergence` minimizer
(`lem:D`). -/
theorem eq_of_isClsbmDivergenceMinimizer {K L d : ℕ} (hK : 2 ≤ K) {α : Fin K → ℝ}
    (hα : IsValidAlpha α) {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    {μ : Fin K → EuclideanSpace ℝ (Fin d)} {η₁ η₂ : ℝ} (hAssump : Assumption1 P μ η₁ η₂)
    {n : ℕ} {k₁ k₂ : Fin K} {qA : Fin K → PMF (Fin (L + 1))}
    {Q_X : Measure (EuclideanSpace ℝ (Fin d))}
    (hmin : IsClsbmDivergenceMinimizer hK α hP μ n k₁ k₂ qA Q_X) :
    (∑ k, α k * (klDiv (qA k).toMeasure (edgePMF hP k k₁).toMeasure).toReal =
        ∑ k, α k * (klDiv (qA k).toMeasure (edgePMF hP k k₂).toMeasure).toReal) ∧
      ((klDiv Q_X (multivariateGaussian (μ k₁) 1)).toReal =
        (klDiv Q_X (multivariateGaussian (μ k₂) 1)).toReal) := by
  have : IsProbabilityMeasure Q_X := hmin.2.1
  exact ⟨eq_of_edgeDivENN_eq_edgeDivOpt hα hP (edgeSupport_iff_of_mul_le hP
      ((assumption1_iff P μ η₁ η₂).mp hAssump).2.2.1 k₁ k₂) hmin.2.2.1,
    eq_of_attrDivENN_eq_attrDivOpt μ k₁ k₂ hmin.2.2.2.1⟩

end Papers.arxiv_2501_11139

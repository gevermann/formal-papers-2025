module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derik T. Boonstra, Rakheon Kim, Dean M.
   Young, "Subspace Ordering for Maximum Response Preservation in Sufficient Dimension
   Reduction", arXiv:2510.27593 (v2), https://arxiv.org/abs/2510.27593. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Papers.arxiv_2510_27593.Defs
import Mathlib.MeasureTheory.Group.Prod
import Papers.arxiv_2510_27593.MulticlassAndF
import TauCeti.Probability.Cdf

/-!
# Continuous-Predictor Non-Vacuity Witness for Theorem 4 (`thm:F_CDS_CS`)

Constructs concrete continuous-predictor non-vacuity witnesses for **Theorem 4 (`thm:F_CDS_CS`),
Part 1** of Boonstra, Kim, and Young (`arXiv:2510.27593v2`), Section 4, on the product probability
space $\Omega = \mathrm{Fin}\,2 \times \mathbb{R} \times \mathbb{R}$:

- Equal class priors $\pi_0 = \pi_1 = 1/2$, uniform overlapping-boundary / disjoint-interior
  slices $X_0 \mid (Y = 0) \sim \mathrm{Unif}[-1, 0]$ and
  $X_0 \mid (Y = 1) \sim \mathrm{Unif}[0, 1]$, and independent $X_1 \sim \mathrm{Unif}[-1, 1]$.
- Proves that the central subspace is $\mathcal{S}_{Y \mid \mathbf{X}} = \mathrm{span}\{e_0\}$,
  that both `IsCondIndepDRS` and `IsLinearCondExp` hold on $\mathcal{S}_{Y \mid \mathbf{X}}$,
  that every slice covariance is positive-definite, that $\Psi(e_0) \ne 0$, and that both the
  total-covariance and within-slice-covariance conclusions of Theorem 4 hold.
- Also proves `exists_intended_domain_continuous_response_sdr_witness` with an atomless real-valued
  response $Y = X_0$ and non-trivial slicing map `y ↦ if y < 0 then 0 else 1`.

## Main declarations

- `Papers.arxiv_2510_27593.exists_intended_domain_continuous_sdr_witness`,
- `Papers.arxiv_2510_27593.exists_intended_domain_continuous_response_sdr_witness`.

## Source correspondence

Corresponds to the continuous-response SIR setting of `main.tex`
(`arXiv:2510.27593v2`), Section 4 (`\label{thm:F_CDS_CS}`, Part 1).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_27593

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

section ContinuousWitnessHelpers

private def cwE0 : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.basisFun (Fin 2) ℝ 0

private def cwE1 : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.basisFun (Fin 2) ℝ 1

private def cwS0 : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℝ {cwE0}

private def cwP0 : Measure (Fin 2) :=
  (1 / 2 : ℝ≥0∞) • Measure.count

private def cwP1 : Measure ℝ :=
  volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2))

private def cwP2 : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • volume.restrict (Icc (-1 : ℝ) 1)

private def cwP : Measure (Fin 2 × ℝ × ℝ) :=
  cwP0.prod (cwP1.prod cwP2)

private def cwY : Fin 2 × ℝ × ℝ → Fin 2 :=
  fun ω ↦ ω.1

private def cwX : Fin 2 × ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun ω ↦ ((if ω.1 = 0 then (-1 / 2 : ℝ) else 1 / 2) + ω.2.1) • cwE0 + ω.2.2 • cwE1

private lemma cwE0_ofLp_zero : cwE0.ofLp 0 = 1 := by
  simp [cwE0, EuclideanSpace.basisFun_apply]

private lemma cwE0_ofLp_one : cwE0.ofLp 1 = 0 := by
  simp [cwE0, EuclideanSpace.basisFun_apply]

private lemma cwE1_ofLp_zero : cwE1.ofLp 0 = 0 := by
  simp [cwE1, EuclideanSpace.basisFun_apply]

private lemma cwE1_ofLp_one : cwE1.ofLp 1 = 1 := by
  simp [cwE1, EuclideanSpace.basisFun_apply]

private lemma cwX_ofLp_zero (ω : Fin 2 × ℝ × ℝ) :
    (cwX ω).ofLp 0 = (if ω.1 = 0 then (-1 / 2 : ℝ) else 1 / 2) + ω.2.1 := by
  simp [cwX, cwE0_ofLp_zero, cwE1_ofLp_zero]

private lemma cwX_ofLp_one (ω : Fin 2 × ℝ × ℝ) :
    (cwX ω).ofLp 1 = ω.2.2 := by
  simp [cwX, cwE0_ofLp_one, cwE1_ofLp_one]

private lemma inner_cwE0_self : ⟪cwE0, cwE0⟫ = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [cwE0_ofLp_zero, cwE0_ofLp_one]

private lemma inner_cwE0_cwE1 : ⟪cwE0, cwE1⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [cwE0_ofLp_zero, cwE0_ofLp_one, cwE1_ofLp_zero, cwE1_ofLp_one]

private lemma inner_cwE1_self : ⟪cwE1, cwE1⟫ = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [cwE1_ofLp_zero, cwE1_ofLp_one]

private lemma inner_cwE0_left (x : EuclideanSpace ℝ (Fin 2)) : ⟪cwE0, x⟫ = x.ofLp 0 := by
  simp [PiLp.inner_apply, cwE0_ofLp_zero, cwE0_ofLp_one]

private lemma cwS0_starProjection (x : EuclideanSpace ℝ (Fin 2)) :
    cwS0.starProjection x = (x.ofLp 0) • cwE0 := by
  have hx : x = (x.ofLp 0) • cwE0 + (x.ofLp 1) • cwE1 := by
    ext i
    fin_cases i <;> simp [cwE0_ofLp_zero, cwE0_ofLp_one, cwE1_ofLp_zero, cwE1_ofLp_one]
  have he0 : cwE0 ∈ cwS0 := Submodule.subset_span (Set.mem_singleton cwE0)
  have he1 : cwE1 ∈ cwS0ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    rw [inner_smul_left, inner_cwE0_cwE1, mul_zero]
  have hp1 : cwS0.starProjection cwE1 = 0 := by
    have h0 : ⟪cwS0.starProjection cwE1, cwS0.starProjection cwE1⟫ = 0 := by
      rw [← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (cwS0.starProjection_apply_mem cwE1)]
      exact he1 _ (cwS0.starProjection_apply_mem cwE1)
    exact inner_self_eq_zero.mp h0
  conv_lhs => rw [hx]
  rw [map_add, map_smul, map_smul, Submodule.starProjection_eq_self_iff.mpr he0, hp1, smul_zero,
    add_zero]

private instance cwP0_isProb : IsProbabilityMeasure cwP0 :=
  ⟨by
    have hcnt : Measure.count (Set.univ : Set (Fin 2)) = 2 := by simp
    rw [cwP0, smul_apply, smul_eq_mul, hcnt, show (1 / 2 : ℝ≥0∞) = 2⁻¹ by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

private instance cwP1_isProb : IsProbabilityMeasure cwP1 :=
  ⟨by
    simp only [cwP1, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num⟩

private instance cwP2_isProb : IsProbabilityMeasure cwP2 :=
  ⟨by
    simp only [cwP2, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
    rw [show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num, ENNReal.ofReal_ofNat,
      show (1 / 2 : ℝ≥0∞) = 2⁻¹ by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

private instance cwP_isProb : IsProbabilityMeasure cwP := by
  rw [cwP]
  exact inferInstance

private lemma cwX_meas : Measurable cwX := by
  have h0 : Measurable fun y : Fin 2 ↦ if y = 0 then (-1 / 2 : ℝ) else 1 / 2 :=
    measurable_of_finite _
  have h1 : Measurable fun ω : Fin 2 × ℝ × ℝ ↦
      ((if ω.1 = 0 then (-1 / 2 : ℝ) else 1 / 2) + ω.2.1) :=
    (h0.comp measurable_fst).add (measurable_fst.comp measurable_snd)
  have h2 : Measurable fun ω : Fin 2 × ℝ × ℝ ↦ ω.2.2 :=
    measurable_snd.comp measurable_snd
  exact (h1.smul measurable_const).add (h2.smul measurable_const)

private lemma cwY_meas : Measurable cwY := measurable_fst

private lemma cwP1_ae_Ioo : ∀ᵐ z₁ ∂cwP1, z₁ ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
  have hIcc : ∀ᵐ z₁ ∂cwP1, z₁ ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ae_restrict_mem measurableSet_Icc
  have hne1 : ∀ᵐ z₁ ∂cwP1, z₁ ≠ (-1 / 2 : ℝ) := by
    rw [ae_iff]
    simp [cwP1]
  have hne2 : ∀ᵐ z₁ ∂cwP1, z₁ ≠ (1 / 2 : ℝ) := by
    rw [ae_iff]
    simp [cwP1]
  filter_upwards [hIcc, hne1, hne2] with z₁ hmem h1 h2
  exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm h1), lt_of_le_of_ne hmem.2 h2⟩

private lemma cwP2_ae_Icc : ∀ᵐ z₂ ∂cwP2, z₂ ∈ Icc (-1 : ℝ) 1 := by
  rw [ae_iff, cwP2, smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Icc]
  have h : {a : ℝ | ¬ a ∈ Icc (-1 : ℝ) 1} ∩ Icc (-1 : ℝ) 1 = ∅ := by
    ext x; simp
  rw [h, measure_empty, mul_zero]

private lemma cwP_ae_bounds :
    ∀ᵐ ω ∂cwP, ω.2.1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2) ∧ ω.2.2 ∈ Icc (-1 : ℝ) 1 := by
  have hz1 : ∀ᵐ p ∂(cwP1.prod cwP2), p.1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2) :=
    Measure.quasiMeasurePreserving_fst.ae cwP1_ae_Ioo
  have hz2 : ∀ᵐ p ∂(cwP1.prod cwP2), p.2 ∈ Icc (-1 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae cwP2_ae_Icc
  have hp : ∀ᵐ p ∂(cwP1.prod cwP2), p.1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2) ∧ p.2 ∈ Icc (-1 : ℝ) 1 :=
    hz1.and hz2
  exact Measure.quasiMeasurePreserving_snd.ae hp

private lemma cwX_memLp : MemLp cwX 2 cwP := by
  refine MemLp.of_bound cwX_meas.aestronglyMeasurable 2 ?_
  filter_upwards [cwP_ae_bounds] with ω ⟨hz1, hz2⟩
  have hn0 : ‖cwE0‖ = 1 :=
    (sq_eq_one_iff.mp (by rw [← real_inner_self_eq_norm_sq, inner_cwE0_self])).resolve_right
      (by linarith [norm_nonneg cwE0])
  have hn1 : ‖cwE1‖ = 1 :=
    (sq_eq_one_iff.mp (by rw [← real_inner_self_eq_norm_sq, inner_cwE1_self])).resolve_right
      (by linarith [norm_nonneg cwE1])
  have hc0 : |(if ω.1 = 0 then (-1 / 2 : ℝ) else 1 / 2) + ω.2.1| ≤ 1 := by
    rw [abs_le]
    split_ifs <;> constructor <;> linarith [hz1.1, hz1.2]
  have hc1 : |ω.2.2| ≤ 1 := abs_le.mpr hz2
  calc ‖cwX ω‖
      ≤ ‖((if ω.1 = 0 then (-1 / 2 : ℝ) else 1 / 2) + ω.2.1) • cwE0‖ +
          ‖ω.2.2 • cwE1‖ := norm_add_le _ _
    _ = |(if ω.1 = 0 then (-1 / 2 : ℝ) else 1 / 2) + ω.2.1| * ‖cwE0‖ + |ω.2.2| * ‖cwE1‖ := by
        simp [norm_smul]
    _ ≤ 1 * 1 + 1 * 1 := by rw [hn0, hn1]; gcongr
    _ = 2 := by norm_num

private lemma cwP1_integrable_id : Integrable (fun z₁ : ℝ ↦ z₁) cwP1 :=
  continuous_id.integrableOn_Icc

private lemma cwP1_integrable_sq : Integrable (fun z₁ : ℝ ↦ z₁ ^ 2) cwP1 :=
  (continuous_pow 2).integrableOn_Icc

private lemma cwP2_integrable_id : Integrable (fun z₂ : ℝ ↦ z₂) cwP2 :=
  continuous_id.integrableOn_Icc.smul_measure (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ⊤)

private lemma cwP2_integrable_sq : Integrable (fun z₂ : ℝ ↦ z₂ ^ 2) cwP2 :=
  (continuous_pow 2).integrableOn_Icc.smul_measure (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ⊤)

private lemma cwP1_integral_id : ∫ z₁ : ℝ, z₁ ∂cwP1 = 0 := by
  rw [cwP1, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2), integral_id]
  norm_num

private lemma cwP1_integral_sq : ∫ z₁ : ℝ, z₁ ^ 2 ∂cwP1 = 1 / 12 := by
  rw [cwP1, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2), integral_pow]
  norm_num

private lemma cwP2_integral_id : ∫ z₂ : ℝ, z₂ ∂cwP2 = 0 := by
  rw [cwP2, integral_smul_measure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_id]
  norm_num

private lemma cwP2_integral_sq : ∫ z₂ : ℝ, z₂ ^ 2 ∂cwP2 = 1 / 3 := by
  rw [cwP2, integral_smul_measure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_pow]
  norm_num

private lemma cwP_slice_measure (h : Fin 2) : cwP {ω | cwY ω = h} = 1 / 2 := by
  have hset : {ω : Fin 2 × ℝ × ℝ | cwY ω = h} = {h} ×ˢ Set.univ := by ext ω; simp [cwY]
  rw [hset, cwP, Measure.prod_prod, measure_univ, mul_one]
  simp [cwP0, Measure.count_singleton']

private lemma cwP_slice_real (h : Fin 2) : cwP.real {ω | cwY ω = h} = 1 / 2 := by
  simp [Measure.real, cwP_slice_measure h]

private lemma cwP_cond_slice (h : Fin 2) :
    cwP[|{ω | cwY ω = h}] = (Measure.dirac h).prod (cwP1.prod cwP2) := by
  have hset : {ω : Fin 2 × ℝ × ℝ | cwY ω = h} = {h} ×ˢ Set.univ := by ext ω; simp [cwY]
  have hsmul : (1 / 2 : ℝ≥0∞)⁻¹ • cwP0.restrict {h} = Measure.dirac h := by
    ext s hs
    simp only [cwP0, smul_apply, smul_eq_mul, Measure.restrict_apply hs,
      Measure.dirac_apply' _ hs]
    by_cases hh : h ∈ s
    · have hinter : s ∩ {h} = {h} := by simp [hh]
      rw [hinter, Measure.count_singleton h]
      simp only [Set.indicator_of_mem hh, Pi.one_apply, mul_one]
      rw [show (1 / 2 : ℝ≥0∞) = 2⁻¹ by norm_num, inv_inv,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    · have hinter : s ∩ {h} = ∅ := by simp [hh]
      rw [hinter, measure_empty]
      simp [hh]
  rw [ProbabilityTheory.cond, cwP_slice_measure h, hset, cwP, ← Measure.restrict_prod_eq_prod_univ,
    ← Measure.prod_smul_left, hsmul]

private lemma cw_condSliceMean (h : Fin 2) :
    condSliceMean cwP cwX cwY h = (if h = 0 then (-1 / 2 : ℝ) else 1 / 2) • cwE0 := by
  have hcond := cwP_cond_slice h
  have hmem_h : MemLp cwX 2 (cwP[|{ω | cwY ω = h}]) := by
    have hne : cwP {ω | cwY ω = h} ≠ 0 := by rw [cwP_slice_measure h]; norm_num
    change MemLp cwX 2 ((cwP {ω | cwY ω = h})⁻¹ • cwP.restrict {ω | cwY ω = h})
    exact (cwX_memLp.restrict _).smul_measure (ENNReal.inv_ne_top.mpr hne)
  have hint_h : Integrable cwX (cwP[|{ω | cwY ω = h}]) := hmem_h.integrable one_le_two
  have hprob_h : IsProbabilityMeasure (cwP[|{ω | cwY ω = h}]) := by rw [hcond]; infer_instance
  ext i
  have hi_eval : (condSliceMean cwP cwX cwY h).ofLp i =
      ∫ ω, (cwX ω).ofLp i ∂(cwP[|{ω | cwY ω = h}]) := by
    rw [condSliceMean_def]
    simpa only [EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint_h).symm
  rw [hi_eval, hcond]
  fin_cases i
  · change ∫ ω, (cwX ω).ofLp 0 ∂((Measure.dirac h).prod (cwP1.prod cwP2)) =
      ((if h = 0 then (-1 / 2 : ℝ) else 1 / 2) • cwE0).ofLp 0
    have hint0 : Integrable (fun ω : Fin 2 × ℝ × ℝ ↦ if ω.1 = 0 then (-1 / 2 : ℝ) else 1 / 2)
        ((Measure.dirac h).prod (cwP1.prod cwP2)) := by
      have hm : Measurable fun ω : Fin 2 × ℝ × ℝ ↦
          if ω.1 = 0 then (-1 / 2 : ℝ) else 1 / 2 :=
        (measurable_of_finite fun y : Fin 2 ↦
          if y = 0 then (-1 / 2 : ℝ) else 1 / 2).comp measurable_fst
      exact Integrable.of_bound hm.aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by split_ifs <;> norm_num)
    have hint1 : Integrable (fun ω : Fin 2 × ℝ × ℝ ↦ ω.2.1)
        ((Measure.dirac h).prod (cwP1.prod cwP2)) :=
      (cwP1_integrable_id.comp_fst cwP2).comp_snd (Measure.dirac h)
    simp_rw [cwX_ofLp_zero]
    rw [integral_add hint0 hint1,
      integral_fun_fst (f := fun y : Fin 2 ↦ if y = 0 then (-1 / 2 : ℝ) else 1 / 2),
      integral_fun_snd (f := fun p : ℝ × ℝ ↦ p.1)]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, integral_dirac]
    rw [integral_fun_fst (f := fun z₁ : ℝ ↦ z₁)]
    simp [cwP1_integral_id]
    by_cases hh : h = 0 <;> simp [hh, cwE0_ofLp_zero]
  · change ∫ ω, (cwX ω).ofLp 1 ∂((Measure.dirac h).prod (cwP1.prod cwP2)) =
      ((if h = 0 then (-1 / 2 : ℝ) else 1 / 2) • cwE0).ofLp 1
    have hfun : (fun ω : Fin 2 × ℝ × ℝ ↦ (cwX ω).ofLp 1) = fun ω ↦ ω.2.2 := by
      ext ω; exact cwX_ofLp_one ω
    rw [hfun, integral_fun_snd (f := fun p : ℝ × ℝ ↦ p.2)]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rw [integral_fun_snd (f := fun z₂ : ℝ ↦ z₂)]
    simp [cwP2_integral_id]
    by_cases hh : h = 0 <;> simp [hh, cwE0_ofLp_one]

private lemma cw_condSliceCov (h : Fin 2) :
    condSliceCov cwP cwX cwY h = Matrix.diagonal ![1 / 12, 1 / 3] := by
  let μh : Measure (Fin 2 × ℝ × ℝ) := (Measure.dirac h).prod (cwP1.prod cwP2)
  have hμh : IsProbabilityMeasure μh := inferInstance
  have hcond : cwP[|{ω | cwY ω = h}] = μh := cwP_cond_slice h
  have hae_fst : ∀ᵐ ω ∂μh, ω.1 = h := by
    have h0 : ∀ᵐ y ∂(Measure.dirac h), y = h := by simp [ae_dirac_eq]
    exact Measure.quasiMeasurePreserving_fst.ae h0
  have hz1_int : Integrable (fun ω : Fin 2 × ℝ × ℝ ↦ ω.2.1) μh :=
    (cwP1_integrable_id.comp_fst cwP2).comp_snd (Measure.dirac h)
  have hz2_int : Integrable (fun ω : Fin 2 × ℝ × ℝ ↦ ω.2.2) μh :=
    (cwP2_integrable_id.comp_snd cwP1).comp_snd (Measure.dirac h)
  have hz1_mean : ∫ ω : Fin 2 × ℝ × ℝ, ω.2.1 ∂μh = 0 := by
    rw [integral_fun_snd (f := fun p : ℝ × ℝ ↦ p.1)]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rw [integral_fun_fst (f := fun z₁ : ℝ ↦ z₁)]
    simp [cwP1_integral_id]
  have hz2_mean : ∫ ω : Fin 2 × ℝ × ℝ, ω.2.2 ∂μh = 0 := by
    rw [integral_fun_snd (f := fun p : ℝ × ℝ ↦ p.2)]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rw [integral_fun_snd (f := fun z₂ : ℝ ↦ z₂)]
    simp [cwP2_integral_id]
  ext i j
  rw [condSliceCov_apply, hcond, TauCeti.covMatrix_apply,
    covariance_map (by fun_prop) (by fun_prop) cwX_meas.aemeasurable]
  let c : ℝ := if h = 0 then (-1 / 2 : ℝ) else 1 / 2
  have hx0_ae : (fun ω ↦ (cwX ω).ofLp 0) =ᵐ[μh] fun ω ↦ c + ω.2.1 := by
    filter_upwards [hae_fst] with ω hω
    rw [cwX_ofLp_zero, hω]
  have hx1_eq : (fun ω ↦ (cwX ω).ofLp 1) = fun ω ↦ ω.2.2 := by
    ext ω; exact cwX_ofLp_one ω
  fin_cases i <;> fin_cases j
  · change cov[fun ω ↦ (cwX ω).ofLp 0, fun ω ↦ (cwX ω).ofLp 0; μh] = 1 / 12
    rw [TauCeti.covariance_congr_ae hx0_ae hx0_ae, covariance_const_add_left hz1_int c,
      covariance_const_add_right hz1_int c]
    simp only [covariance, hz1_mean, sub_zero]
    rw [integral_fun_snd (f := fun p : ℝ × ℝ ↦ p.1 * p.1)]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rw [integral_fun_fst (f := fun z₁ : ℝ ↦ z₁ * z₁)]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, ← sq]
    exact cwP1_integral_sq
  · change cov[fun ω ↦ (cwX ω).ofLp 0, fun ω ↦ (cwX ω).ofLp 1; μh] = 0
    rw [hx1_eq, TauCeti.covariance_congr_ae hx0_ae Filter.EventuallyEq.rfl,
      covariance_const_add_left hz1_int c]
    simp only [covariance, hz1_mean, hz2_mean, sub_zero]
    rw [integral_fun_snd (f := fun p : ℝ × ℝ ↦ p.1 * p.2)]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rw [integral_prod_mul (f := fun z₁ : ℝ ↦ z₁) (g := fun z₂ : ℝ ↦ z₂),
      cwP1_integral_id, cwP2_integral_id, mul_zero]
  · change cov[fun ω ↦ (cwX ω).ofLp 1, fun ω ↦ (cwX ω).ofLp 0; μh] = 0
    rw [hx1_eq, TauCeti.covariance_congr_ae Filter.EventuallyEq.rfl hx0_ae,
      covariance_const_add_right hz1_int c]
    simp only [covariance, hz1_mean, hz2_mean, sub_zero]
    rw [integral_fun_snd (f := fun p : ℝ × ℝ ↦ p.2 * p.1)]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    simp_rw [mul_comm (_ : ℝ) (_ : ℝ)]
    rw [integral_prod_mul (f := fun z₁ : ℝ ↦ z₁) (g := fun z₂ : ℝ ↦ z₂),
      cwP1_integral_id, cwP2_integral_id, mul_zero]
  · change cov[fun ω ↦ (cwX ω).ofLp 1, fun ω ↦ (cwX ω).ofLp 1; μh] = 1 / 3
    rw [hx1_eq]
    simp only [covariance, hz2_mean, sub_zero]
    rw [integral_fun_snd (f := fun p : ℝ × ℝ ↦ p.2 * p.2)]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rw [integral_fun_snd (f := fun z₂ : ℝ ↦ z₂ * z₂)]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, ← sq]
    exact cwP2_integral_sq

private lemma cw_isLinearDRS : IsLinearDRS cwP cwX cwX_meas cwY cwS0 := by
  rw [isLinearDRS_def, condIndepFun_iff_condExp_inter_preimage_eq_mul cwY_meas cwX_meas]
  intro s t hs ht
  let mS0 : MeasurableSpace (Fin 2 × ℝ × ℝ) :=
    MeasurableSpace.comap (fun ω ↦ cwS0.starProjection (cwX ω)) inferInstance
  let ψ : EuclideanSpace ℝ (Fin 2) → Fin 2 := fun z ↦ if ⟪cwE0, z⟫ < 0 then 0 else 1
  have hψ : Measurable ψ :=
    measurable_const.ite
      (measurableSet_lt ((innerSL ℝ cwE0).continuous.measurable) measurable_const)
      measurable_const
  let Y' : Fin 2 × ℝ × ℝ → Fin 2 := fun ω ↦ ψ (cwS0.starProjection (cwX ω))
  have hY_ae : cwY =ᵐ[cwP] Y' := by
    filter_upwards [cwP_ae_bounds] with ω ⟨hz1, _⟩
    rcases ω with ⟨y, z₁, z₂⟩
    dsimp [Y', ψ] at hz1 ⊢
    rw [cwS0_starProjection, inner_smul_right, inner_cwE0_self, mul_one, cwX_ofLp_zero]
    by_cases hy : y = 0
    · subst hy
      simp only [cwY, ↓reduceIte]
      exact (ite_eq_left_iff.mpr fun hnot ↦ absurd (by linarith [hz1.2]) hnot).symm
    · have hy1 : y = 1 := Fin.eq_one_of_ne_zero y hy
      subst hy1
      simp only [cwY, one_ne_zero, ↓reduceIte]
      exact (ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (by linarith [hz1.1])).symm
  let s' : Set (Fin 2 × ℝ × ℝ) := Y' ⁻¹' s
  have hs'_meas : MeasurableSet[mS0] s' := ⟨ψ ⁻¹' s, hψ hs, rfl⟩
  have hind_s : (cwY ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[cwP]
      s'.indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hY_ae] with ω hω
    by_cases hmem : cwY ω ∈ s <;> simp [s', ← hω, hmem]
  have hind_inter : (cwY ⁻¹' s ∩ cwX ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[cwP]
      s'.indicator (fun _ ↦ (1 : ℝ)) * (cwX ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hY_ae] with ω hω
    by_cases h1 : cwY ω ∈ s <;> by_cases h2 : cwX ω ∈ t <;> simp [s', ← hω, h1, h2]
  have hmS0 : mS0 ≤ Prod.instMeasurableSpace :=
    Measurable.comap_le (cwS0.starProjection.continuous.measurable.comp cwX_meas)
  have hsm_s' : StronglyMeasurable[mS0] (s'.indicator (fun _ ↦ (1 : ℝ))) :=
    stronglyMeasurable_const.indicator hs'_meas
  have hint_s' : Integrable (s'.indicator (fun _ ↦ (1 : ℝ))) cwP :=
    (integrable_const (1 : ℝ)).indicator (hmS0 _ hs'_meas)
  have hint_t : Integrable ((cwX ⁻¹' t).indicator (fun _ ↦ (1 : ℝ))) cwP :=
    (integrable_const (1 : ℝ)).indicator (cwX_meas ht)
  have hce_s : cwP⟦cwY ⁻¹' s | mS0⟧ =ᵐ[cwP] s'.indicator (fun _ ↦ (1 : ℝ)) := by
    refine (condExp_congr_ae hind_s).trans ?_
    rw [condExp_of_stronglyMeasurable hmS0 hsm_s' hint_s']
  have hce_inter : cwP⟦cwY ⁻¹' s ∩ cwX ⁻¹' t | mS0⟧ =ᵐ[cwP]
      s'.indicator (fun _ ↦ (1 : ℝ)) * cwP⟦cwX ⁻¹' t | mS0⟧ := by
    refine (condExp_congr_ae hind_inter).trans ?_
    exact condExp_mul_of_stronglyMeasurable_left hsm_s'
      (hint_t.bdd_mul (c := 1) (hsm_s'.mono hmS0).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ s' <;> simp [hω]))
      hint_t
  filter_upwards [hce_inter, hce_s] with ω h1 h2
  simp only [Pi.mul_apply] at h1
  rw [h1, h2]

private lemma cw_isLinearCondExp : IsLinearCondExp cwP cwX cwS0 := by
  let φ : Fin 2 × ℝ × ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ⟪cwE0, cwX ω⟫)
  have hφ_meas : Measurable φ :=
    (WithLp.measurable_toLp 2 (Fin 1 → ℝ)).comp
      (Measurable.of_eval fun _ ↦ (innerSL ℝ cwE0).continuous.measurable.comp cwX_meas)
  let m0 : MeasurableSpace (Fin 2 × ℝ × ℝ) := MeasurableSpace.comap φ inferInstance
  have hm0 : m0 ≤ Prod.instMeasurableSpace := Measurable.comap_le hφ_meas
  let L : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun z ↦ (z 0) • cwE0
      map_add' := fun x y ↦ by simp [add_smul]
      map_smul' := fun c x ↦ by simp [smul_smul] }
  refine ⟨1, fun _ ↦ cwE0, 0, L, by simp [cwS0], ?_⟩
  let f : Fin 2 × ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun ω ↦ 0 + L (φ ω)
  have hf_sm : StronglyMeasurable[m0] f :=
    ((L.continuous_of_finiteDimensional.measurable.const_add 0).comp
      (comap_measurable φ)).stronglyMeasurable
  have hf_eq : ∀ ω, f ω = (cwX ω).ofLp 0 • cwE0 := fun ω ↦ by
    change 0 + (φ ω).ofLp 0 • cwE0 = (cwX ω).ofLp 0 • cwE0
    simp [φ, inner_cwE0_left]
  have hdiff : ∀ ω, cwX ω - f ω = ω.2.2 • cwE1 := fun ω ↦ by
    have hsplit : cwX ω = (cwX ω).ofLp 0 • cwE0 + (cwX ω).ofLp 1 • cwE1 := by
      ext i
      fin_cases i <;> simp [cwE0_ofLp_zero, cwE0_ofLp_one, cwE1_ofLp_zero, cwE1_ofLp_one]
    rw [hf_eq]
    conv_lhs => arg 1; rw [hsplit]
    rw [add_sub_cancel_left, cwX_ofLp_one]
  have hf_int : Integrable f cwP := by
    refine Integrable.of_bound (hf_sm.mono hm0).aestronglyMeasurable 1 ?_
    filter_upwards [cwP_ae_bounds] with ω ⟨hz1, _⟩
    have hn0 : ‖cwE0‖ = 1 :=
      (sq_eq_one_iff.mp (by rw [← real_inner_self_eq_norm_sq, inner_cwE0_self])).resolve_right
        (by linarith [norm_nonneg cwE0])
    have hc0 : |(cwX ω).ofLp 0| ≤ 1 := by
      rw [cwX_ofLp_zero, abs_le]
      split_ifs <;> constructor <;> linarith [hz1.1, hz1.2]
    rw [hf_eq, norm_smul, Real.norm_eq_abs, hn0, mul_one]
    exact hc0
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm0 (cwX_memLp.integrable one_le_two)
    (fun _ _ _ ↦ hf_int.integrableOn) ?_ hf_sm.aestronglyMeasurable).symm
  intro s hs _
  rcases hs with ⟨U, hU, rfl⟩
  let φ0 : Fin 2 × ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun p ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (if p.1 = 0 then (-1 / 2 : ℝ) else 1 / 2) + p.2)
  have hφ0_meas : Measurable φ0 := by
    have h0 : Measurable fun y : Fin 2 ↦ if y = 0 then (-1 / 2 : ℝ) else 1 / 2 :=
      measurable_of_finite _
    exact (WithLp.measurable_toLp 2 (Fin 1 → ℝ)).comp
      (Measurable.of_eval fun _ ↦ (h0.comp measurable_fst).add measurable_snd)
  let s1 : Set (Fin 2 × ℝ) := φ0 ⁻¹' U
  have hs1 : MeasurableSet s1 := hφ0_meas hU
  have hmem_iff : ∀ ω : Fin 2 × ℝ × ℝ, ω ∈ φ ⁻¹' U ↔ (ω.1, ω.2.1) ∈ s1 := fun ω ↦ by
    simp only [Set.mem_preimage, s1, φ, φ0, inner_cwE0_left, cwX_ofLp_zero]
  have hsub_int : ∫ ω in φ ⁻¹' U, (cwX ω - f ω) ∂cwP = 0 := by
    have hint_diff : Integrable (fun ω ↦ cwX ω - f ω) cwP :=
      (cwX_memLp.integrable one_le_two).sub hf_int
    rw [← integral_indicator (hm0 _ ⟨U, hU, rfl⟩)]
    have hind_int : Integrable ((φ ⁻¹' U).indicator (fun ω ↦ cwX ω - f ω)) cwP :=
      hint_diff.indicator (hm0 _ ⟨U, hU, rfl⟩)
    rw [cwP, integral_prod _ hind_int]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
    have hy_int : Integrable (fun p : ℝ × ℝ ↦
        (φ ⁻¹' U).indicator (fun ω ↦ cwX ω - f ω) (y, p)) (cwP1.prod cwP2) := by
      have hbase : Integrable (fun p : ℝ × ℝ ↦ p.2 • cwE1) (cwP1.prod cwP2) :=
        (cwP2_integrable_id.comp_snd cwP1).smul_const cwE1
      have heq : (fun p : ℝ × ℝ ↦ (φ ⁻¹' U).indicator (fun ω ↦ cwX ω - f ω) (y, p)) =
          ((Prod.mk y ⁻¹' s1) ×ˢ Set.univ).indicator (fun p : ℝ × ℝ ↦ p.2 • cwE1) := by
        ext p
        by_cases hp : p.1 ∈ Prod.mk y ⁻¹' s1
        · have hmem : (y, p) ∈ φ ⁻¹' U := (hmem_iff (y, p)).mpr hp
          simp [Set.indicator_of_mem, hmem, hp, hdiff]
        · have hmem : (y, p) ∉ φ ⁻¹' U := fun h ↦ hp ((hmem_iff (y, p)).mp h)
          simp [Set.indicator_of_notMem, hmem, hp]
      rw [heq]
      exact hbase.indicator ((measurable_prodMk_left hs1).prod MeasurableSet.univ)
    dsimp only [Pi.zero_apply]
    rw [integral_prod _ hy_int]
    refine integral_eq_zero_of_ae (ae_of_all _ fun z₁ ↦ ?_)
    dsimp only [Pi.zero_apply]
    by_cases hz₁ : (y, z₁) ∈ s1
    · have heq : (fun z₂ : ℝ ↦ (φ ⁻¹' U).indicator (fun ω ↦ cwX ω - f ω) (y, z₁, z₂)) =
          fun z₂ : ℝ ↦ z₂ • cwE1 := by
        ext z₂
        rw [Set.indicator_of_mem ((hmem_iff (y, z₁, z₂)).mpr hz₁), hdiff]
      rw [heq, integral_smul_const, cwP2_integral_id, zero_smul]
    · have heq : (fun z₂ : ℝ ↦ (φ ⁻¹' U).indicator (fun ω ↦ cwX ω - f ω) (y, z₁, z₂)) =
          fun _ ↦ 0 := by
        ext z₂
        rw [Set.indicator_of_notMem (fun h ↦ hz₁ ((hmem_iff (y, z₁, z₂)).mp h))]
      rw [heq, integral_zero]
  have hXon : IntegrableOn cwX (φ ⁻¹' U) cwP :=
    (cwX_memLp.integrable one_le_two).integrableOn
  have hfon : IntegrableOn f (φ ⁻¹' U) cwP := hf_int.integrableOn
  rw [integral_sub hXon hfon] at hsub_int
  exact (sub_eq_zero.mp hsub_int).symm

private lemma cw_le_of_isLinearDRS (S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
    (hS : IsLinearDRS cwP cwX cwX_meas cwY S) : cwS0 ≤ S := by
  rw [cwS0, Submodule.span_singleton_le_iff_mem]
  by_contra he0_not
  let w0 : EuclideanSpace ℝ (Fin 2) := cwE0 - S.starProjection cwE0
  have hw0_ne : w0 ≠ 0 := by
    intro h0
    apply he0_not
    rw [← Submodule.starProjection_eq_self_iff]
    exact (sub_eq_zero.mp h0).symm
  have hw0_orth : w0 ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal cwE0
  let a0 : ℝ := w0.ofLp 0
  let a1 : ℝ := w0.ofLp 1
  have ha0_pos : 0 < a0 := by
    have hproj0 : ⟪w0, S.starProjection cwE0⟫ = 0 := by
      rw [real_inner_comm]
      exact hw0_orth _ (S.starProjection_apply_mem cwE0)
    have he0_eq : cwE0 = w0 + S.starProjection cwE0 := (sub_add_cancel cwE0 _).symm
    have hinner : a0 = ‖w0‖ ^ 2 := by
      calc a0 = ⟪cwE0, w0⟫ := (inner_cwE0_left w0).symm
        _ = ⟪w0, cwE0⟫ := real_inner_comm _ _
        _ = ⟪w0, w0 + S.starProjection cwE0⟫ := by rw [← he0_eq]
        _ = ⟪w0, w0⟫ + ⟪w0, S.starProjection cwE0⟫ := inner_add_right _ _ _
        _ = ‖w0‖ ^ 2 := by rw [hproj0, add_zero, real_inner_self_eq_norm_sq]
    rw [hinner]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw0_ne)
  let ε : ℝ := 1 / (4 * (|a0| + |a1| + 1))
  have hden_pos : 0 < 4 * (|a0| + |a1| + 1) := by positivity
  have hε_pos : 0 < ε := div_pos zero_lt_one hden_pos
  let v0 : EuclideanSpace ℝ (Fin 2) := ε • w0
  let Δ0 : ℝ := v0.ofLp 0
  let Δ1 : ℝ := v0.ofLp 1
  have hΔ0_pos : 0 < Δ0 := mul_pos hε_pos ha0_pos
  have hΔ0_le : Δ0 ≤ 1 / 4 := by
    change ε * a0 ≤ 1 / 4
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 4)]
    have hle : a0 ≤ |a0| + |a1| + 1 := by linarith [le_abs_self a0, abs_nonneg a1]
    nlinarith
  have hΔ1_le : |Δ1| ≤ 1 / 4 := by
    change |ε * a1| ≤ 1 / 4
    rw [abs_mul, abs_of_pos hε_pos, div_mul_eq_mul_div, one_mul,
      div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 4)]
    have hle : |a1| ≤ |a0| + |a1| + 1 := by linarith [abs_nonneg a0]
    nlinarith
  have hv0_orth : v0 ∈ Sᗮ := Submodule.smul_mem _ _ hw0_orth
  have hv0_proj : ∀ x : EuclideanSpace ℝ (Fin 2), S.starProjection (x + v0) =
    S.starProjection x := by
    intro x
    have h0 : S.starProjection v0 = 0 := by
      have hi : ⟪S.starProjection v0, S.starProjection v0⟫ = 0 := by
        rw [← Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem v0)]
        exact hv0_orth _ (S.starProjection_apply_mem v0)
      exact inner_self_eq_zero.mp hi
    rw [map_add, h0, add_zero]
  let mS : MeasurableSpace (Fin 2 × ℝ × ℝ) :=
    MeasurableSpace.comap (fun ω ↦ S.starProjection (cwX ω)) inferInstance
  have hmS : mS ≤ Prod.instMeasurableSpace :=
    Measurable.comap_le (S.starProjection.continuous.measurable.comp cwX_meas)
  let H0 : Set (EuclideanSpace ℝ (Fin 2)) := {x | x.ofLp 0 < 0}
  have hH0_meas : MeasurableSet H0 :=
    measurableSet_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
      measurable_const
  let A : Set (Fin 2 × ℝ × ℝ) := cwY ⁻¹' {0}
  let B : Set (Fin 2 × ℝ × ℝ) := cwX ⁻¹' H0
  let q : Fin 2 × ℝ × ℝ → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
  let p : Fin 2 × ℝ × ℝ → ℝ := cwP[q | mS]
  have hAB_ae : ∀ᵐ ω ∂cwP, (ω ∈ A ↔ ω ∈ B) := by
    filter_upwards [cwP_ae_bounds] with ω ⟨hz1, _⟩
    rcases ω with ⟨y, z₁, z₂⟩
    simp only [A, B, H0, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, cwY,
      cwX_ofLp_zero] at hz1 ⊢
    by_cases hy : y = 0
    · subst hy
      simp only [↓reduceIte, true_iff]
      linarith [hz1.2]
    · have hy1 : y = 1 := Fin.eq_one_of_ne_zero y hy
      subst hy1
      simp only [one_ne_zero, ↓reduceIte, false_iff, not_lt]
      linarith [hz1.1]
  have hAq_ae : A.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[cwP] q := by
    filter_upwards [hAB_ae] with ω hω
    by_cases hA : ω ∈ A
    · have hB : ω ∈ B := hω.mp hA
      simp [q, hA, hB]
    · have hB : ω ∉ B := fun h ↦ hA (hω.mpr h)
      simp [q, hA, hB]
  have hABq_ae : (A ∩ B).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[cwP] q := by
    filter_upwards [hAB_ae] with ω hω
    by_cases hB : ω ∈ B
    · have hA : ω ∈ A := hω.mpr hB
      simp [q, hA, hB]
    · simp [q, hB]
  have hcond_eq := (condIndepFun_iff_condExp_inter_preimage_eq_mul cwY_meas cwX_meas).mp hS
    {0} H0 (measurableSet_singleton 0) hH0_meas
  have hp_sq : p =ᵐ[cwP] p * p := by
    have h1 : p =ᵐ[cwP] cwP⟦A ∩ B | mS⟧ := (condExp_congr_ae hABq_ae).symm
    have h2 : cwP⟦A | mS⟧ =ᵐ[cwP] p := condExp_congr_ae hAq_ae
    filter_upwards [h1, hcond_eq, h2] with ω ha hb hc
    change p ω = p ω * p ω
    conv_lhs => rw [ha, hb, hc]
  have hq_eq_p : q =ᵐ[cwP] p := by
    have hq_mem : MemLp q 2 cwP :=
      MemLp.of_bound ((measurable_const.indicator (cwX_meas hH0_meas)).aestronglyMeasurable) 1
        (ae_of_all _ fun ω ↦ by by_cases hω : ω ∈ B <;> simp [q, hω])
    have hp_mem : MemLp p 2 cwP := hq_mem.condExp one_le_two
    have hp_sm : StronglyMeasurable[mS] p := stronglyMeasurable_condExp
    have hpq_int : ∫ ω, p ω * q ω ∂cwP = ∫ ω, p ω * p ω ∂cwP := by
      have hmul := condExp_mul_of_stronglyMeasurable_left hp_sm (hp_mem.integrable_mul hq_mem)
        (hq_mem.integrable one_le_two)
      calc ∫ ω, p ω * q ω ∂cwP
          = ∫ ω, cwP[fun ω' ↦ p ω' * q ω' | mS] ω ∂cwP := (integral_condExp hmS).symm
        _ = ∫ ω, p ω * p ω ∂cwP := integral_congr_ae hmul
    have hqq_int : ∫ ω, q ω * q ω ∂cwP = ∫ ω, p ω * p ω ∂cwP := by
      have hqq : ∀ ω, q ω * q ω = q ω := fun ω ↦ by
        by_cases hω : ω ∈ B <;> simp [q, hω]
      calc ∫ ω, q ω * q ω ∂cwP
          = ∫ ω, q ω ∂cwP := by simp_rw [hqq]
        _ = ∫ ω, p ω ∂cwP := (integral_condExp hmS).symm
        _ = ∫ ω, p ω * p ω ∂cwP := integral_congr_ae hp_sq
    have hsq_zero : ∫ ω, (q ω - p ω) ^ 2 ∂cwP = 0 := by
      have hexp : ∀ ω, (q ω - p ω) ^ 2 = q ω * q ω - 2 * (p ω * q ω) + p ω * p ω :=
        fun ω ↦ by ring
      simp_rw [hexp]
      have h1 : Integrable (fun ω ↦ q ω * q ω) cwP := hq_mem.integrable_mul hq_mem
      have h2 : Integrable (fun ω ↦ 2 * (p ω * q ω)) cwP :=
        (hp_mem.integrable_mul hq_mem).const_mul 2
      have h3 : Integrable (fun ω ↦ p ω * p ω) cwP := hp_mem.integrable_mul hp_mem
      rw [integral_add (f := fun ω ↦ q ω * q ω - 2 * (p ω * q ω)) (g := fun ω ↦ p ω * p ω)
        (h1.sub h2) h3, integral_sub h1 h2, integral_const_mul, hqq_int, hpq_int]
      ring
    have hdiff_mem : MemLp (q - p) 2 cwP := hq_mem.sub hp_mem
    have hsq_ae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      hdiff_mem.integrable_sq).mp hsq_zero
    filter_upwards [hsq_ae] with ω hω
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)
  let E1 : Set (Fin 2 × ℝ × ℝ) := p ⁻¹' {1}
  have hE1_meas : MeasurableSet[mS] E1 :=
    stronglyMeasurable_condExp.measurable (measurableSet_singleton 1)
  rcases hE1_meas with ⟨U, hU, hU_eq⟩
  let U' : Set (EuclideanSpace ℝ (Fin 2)) := S.starProjection ⁻¹' U
  have hU'_meas : MeasurableSet U' := S.starProjection.continuous.measurable hU
  let N : Set (EuclideanSpace ℝ (Fin 2)) := symmDiff U' H0
  have hN_meas : MeasurableSet N := hU'_meas.symmDiff hH0_meas
  have hXN_null : cwP (cwX ⁻¹' N) = 0 := by
    have hae : ∀ᵐ ω ∂cwP, cwX ω ∉ N := by
      filter_upwards [hq_eq_p] with ω hω
      have hE1_iff : ω ∈ E1 ↔ cwX ω ∈ U' := by
        change ω ∈ E1 ↔ ω ∈ (fun ω' ↦ S.starProjection (cwX ω')) ⁻¹' U
        rw [hU_eq]
      have hB_iff : ω ∈ B ↔ cwX ω ∈ H0 := Iff.rfl
      intro hN
      rcases hN with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hp1 : p ω = 1 := hE1_iff.mpr h1
        have hq0 : q ω = 0 := Set.indicator_of_notMem (mt hB_iff.mp h2) _
        linarith
      · have hq1 : q ω = 1 := Set.indicator_of_mem (hB_iff.mpr h1) _
        have hp0 : p ω ≠ 1 := mt hE1_iff.mp h2
        exact hp0 (hq1 ▸ hω.symm)
    rw [ae_iff] at hae
    simp only [not_not] at hae
    exact hae
  have hslice_null : ∀ y : Fin 2, (cwP1.prod cwP2) (Prod.mk y ⁻¹' (cwX ⁻¹' N)) = 0 := by
    have htot : (0 : ℝ≥0∞) =
        ∫⁻ y : Fin 2, (cwP1.prod cwP2) (Prod.mk y ⁻¹' (cwX ⁻¹' N)) ∂cwP0 := by
      rw [← Measure.prod_apply (cwX_meas hN_meas)]
      exact hXN_null.symm
    rw [cwP0, lintegral_smul_measure, lintegral_count, tsum_fintype, Fin.sum_univ_two,
      smul_eq_mul] at htot
    have hsum0 : (cwP1.prod cwP2) (Prod.mk (0 : Fin 2) ⁻¹' (cwX ⁻¹' N)) +
        (cwP1.prod cwP2) (Prod.mk (1 : Fin 2) ⁻¹' (cwX ⁻¹' N)) = 0 := by
      by_contra hne
      have hpos : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) *
          ((cwP1.prod cwP2) (Prod.mk (0 : Fin 2) ⁻¹' (cwX ⁻¹' N)) +
          (cwP1.prod cwP2) (Prod.mk (1 : Fin 2) ⁻¹' (cwX ⁻¹' N))) :=
        ENNReal.mul_pos (by norm_num) hne
      rw [← htot] at hpos
      exact lt_irrefl _ hpos
    intro y
    fin_cases y
    · exact add_eq_zero.mp hsum0 |>.1
    · exact add_eq_zero.mp hsum0 |>.2
  let φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun z ↦ z.1 • cwE0 + z.2 • cwE1
  have hφ_meas : Measurable φ :=
    (measurable_fst.smul measurable_const).add (measurable_snd.smul measurable_const)
  have hφ_shift : ∀ z : ℝ × ℝ, φ (z.1 + Δ0, z.2 + Δ1) = φ z + v0 := by
    intro z
    ext i
    fin_cases i <;>
      simp [φ, Δ0, Δ1, cwE0_ofLp_zero, cwE0_ofLp_one, cwE1_ofLp_zero, cwE1_ofLp_one]
  have hφ_zero : ∀ z : ℝ × ℝ, (φ z).ofLp 0 = z.1 := by
    intro z; simp [φ, cwE0_ofLp_zero, cwE1_ofLp_zero]
  have hprod_eq : cwP1.prod cwP2 =
      (1 / 2 : ℝ≥0∞) •
        (volume : Measure (ℝ × ℝ)).restrict (Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (-1 : ℝ) 1) := by
    rw [cwP1, cwP2, Measure.prod_smul_right, Measure.prod_restrict, Measure.volume_eq_prod ℝ ℝ]
  let M1 : Set (ℝ × ℝ) := Ioo (-Δ0) 0 ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)
  let K1 : Set (ℝ × ℝ) := M1 ∩ φ ⁻¹' N
  let K2 : Set (ℝ × ℝ) := M1 ∩ (fun z : ℝ × ℝ ↦ (Δ0, Δ1) + z) ⁻¹' (φ ⁻¹' N)
  have hK1_null : (volume : Measure (ℝ × ℝ)) K1 = 0 := by
    let S1 : Set (ℝ × ℝ) := (fun z : ℝ × ℝ ↦ (-1 / 2, 0) + z) ⁻¹' K1
    have hS1_sub_box : S1 ⊆ Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (-1 : ℝ) 1 := by
      intro z hz
      rcases hz with ⟨⟨hz1, hz2⟩, _⟩
      change (-1 / 2 + z.1) ∈ Ioo (-Δ0) 0 at hz1
      change (0 + z.2) ∈ Ioo (-1 / 2 : ℝ) (1 / 2) at hz2
      constructor <;> constructor <;> linarith [hz1.1, hz1.2, hz2.1, hz2.2]
    have hS1_sub_N : S1 ⊆ Prod.mk (0 : Fin 2) ⁻¹' (cwX ⁻¹' N) := by
      intro z hz
      rcases hz with ⟨_, hN⟩
      change cwX (0, z.1, z.2) ∈ N
      have hX0 : cwX (0, z.1, z.2) = φ (-1 / 2 + z.1, 0 + z.2) := by
        simp [cwX, φ]
      rw [hX0]
      exact hN
    have hS1_null : (volume : Measure (ℝ × ℝ)) S1 = 0 := by
      have h0 : (cwP1.prod cwP2) S1 = 0 :=
        measure_mono_null hS1_sub_N (hslice_null 0)
      rw [hprod_eq, smul_apply, smul_eq_mul,
        Measure.restrict_apply' (measurableSet_Icc.prod measurableSet_Icc),
        Set.inter_eq_left.mpr hS1_sub_box] at h0
      exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
    have : (volume : Measure (ℝ × ℝ)).IsAddLeftInvariant := by
      rw [Measure.volume_eq_prod ℝ ℝ]
      infer_instance
    rwa [← measure_preimage_add (volume : Measure (ℝ × ℝ)) (-1 / 2, 0) K1]
  have hK2_null : (volume : Measure (ℝ × ℝ)) K2 = 0 := by
    let S2 : Set (ℝ × ℝ) := (fun z : ℝ × ℝ ↦ (1 / 2 - Δ0, -Δ1) + z) ⁻¹' K2
    have hS2_sub_box : S2 ⊆ Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (-1 : ℝ) 1 := by
      intro z hz
      rcases hz with ⟨⟨hz1, hz2⟩, _⟩
      change (1 / 2 - Δ0 + z.1) ∈ Ioo (-Δ0) 0 at hz1
      change (-Δ1 + z.2) ∈ Ioo (-1 / 2 : ℝ) (1 / 2) at hz2
      have h1_abs := abs_le.mp hΔ1_le
      constructor <;> constructor <;> linarith [hz1.1, hz1.2, hz2.1, hz2.2, h1_abs.1, h1_abs.2]
    have hS2_sub_N : S2 ⊆ Prod.mk (1 : Fin 2) ⁻¹' (cwX ⁻¹' N) := by
      intro z hz
      rcases hz with ⟨_, hN⟩
      change cwX (1, z.1, z.2) ∈ N
      have hX1 : cwX (1, z.1, z.2) = φ (Δ0 + (1 / 2 - Δ0 + z.1), Δ1 + (-Δ1 + z.2)) := by
        ext i
        fin_cases i <;>
          simp [cwX, φ, cwE0_ofLp_zero, cwE0_ofLp_one, cwE1_ofLp_zero, cwE1_ofLp_one]; ring
      rw [hX1]
      exact hN
    have hS2_null : (volume : Measure (ℝ × ℝ)) S2 = 0 := by
      have h0 : (cwP1.prod cwP2) S2 = 0 :=
        measure_mono_null hS2_sub_N (hslice_null 1)
      rw [hprod_eq, smul_apply, smul_eq_mul,
        Measure.restrict_apply' (measurableSet_Icc.prod measurableSet_Icc),
        Set.inter_eq_left.mpr hS2_sub_box] at h0
      exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
    have : (volume : Measure (ℝ × ℝ)).IsAddLeftInvariant := by
      rw [Measure.volume_eq_prod ℝ ℝ]
      infer_instance
    rwa [← measure_preimage_add (volume : Measure (ℝ × ℝ)) (1 / 2 - Δ0, -Δ1) K2]
  have hM1_pos : 0 < (volume : Measure (ℝ × ℝ)) M1 := by
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    simp only [sub_neg_eq_add, zero_add]
    have h1 : (0 : ℝ≥0∞) < ENNReal.ofReal Δ0 := ENNReal.ofReal_pos.mpr hΔ0_pos
    have h2 : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2 - -1 / 2 : ℝ) :=
      ENNReal.ofReal_pos.mpr (by norm_num)
    exact ENNReal.mul_pos h1.ne' h2.ne'
  have hdiff_ne : (M1 \ (K1 ∪ K2)).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    have hle := measure_mono (μ := (volume : Measure (ℝ × ℝ))) hempty
    have hzero : (volume : Measure (ℝ × ℝ)) (K1 ∪ K2) = 0 :=
      measure_union_null hK1_null hK2_null
    rw [hzero, nonpos_iff_eq_zero] at hle
    exact hM1_pos.ne' hle
  rcases hdiff_ne with ⟨z, hzM1, hznot⟩
  have hz1 : φ z ∉ N := fun h ↦ hznot (Or.inl ⟨hzM1, h⟩)
  have hz2 : φ (z.1 + Δ0, z.2 + Δ1) ∉ N := by
    intro h
    apply hznot
    refine Or.inr ⟨hzM1, ?_⟩
    have hpair : (Δ0, Δ1) + z = (z.1 + Δ0, z.2 + Δ1) := by ext <;> simp [add_comm]
    change φ ((Δ0, Δ1) + z) ∈ N
    rwa [hpair]
  have hz_lt : φ z ∈ H0 := by
    change (φ z).ofLp 0 < 0
    rw [hφ_zero]
    exact hzM1.1.2
  have hz_U' : φ z ∈ U' := by
    by_contra hnot
    exact hz1 (Or.inr ⟨hz_lt, hnot⟩)
  have hzv0_not_lt : φ (z.1 + Δ0, z.2 + Δ1) ∉ H0 := by
    change ¬ (φ (z.1 + Δ0, z.2 + Δ1)).ofLp 0 < 0
    rw [hφ_zero]
    linarith [hzM1.1.1]
  have hzv0_not_U' : φ (z.1 + Δ0, z.2 + Δ1) ∉ U' := by
    intro hU'
    exact hz2 (Or.inl ⟨hU', hzv0_not_lt⟩)
  have hU'_same : φ (z.1 + Δ0, z.2 + Δ1) ∈ U' := by
    rw [hφ_shift]
    change S.starProjection (φ z + v0) ∈ U
    rw [hv0_proj]
    exact hz_U'
  exact hzv0_not_U' hU'_same

private def cwYReal : Fin 2 × ℝ × ℝ → ℝ :=
  fun ω ↦ (cwX ω).ofLp 0

private def cwSlice : ℝ → Fin 2 :=
  fun y ↦ if y < 0 then 0 else 1

private lemma cwYReal_meas : Measurable cwYReal := by
  have h : cwYReal = (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ∘ cwX :=
    funext fun ω ↦ by simp [cwYReal, EuclideanSpace.coe_proj]
  rw [h]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable.comp cwX_meas

private lemma cwSlice_meas : Measurable cwSlice :=
  measurable_const.ite (measurableSet_lt measurable_id measurable_const) measurable_const

private lemma cwSlice_comp_cwYReal_ae : cwSlice ∘ cwYReal =ᵐ[cwP] cwY := by
  filter_upwards [cwP_ae_bounds] with ω ⟨hz1, _⟩
  rcases ω with ⟨y, z₁, z₂⟩
  dsimp [cwSlice, cwYReal] at hz1 ⊢
  rw [cwX_ofLp_zero]
  by_cases hy : y = 0
  · subst hy
    simp only [cwY, ↓reduceIte]
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd (by linarith [hz1.2]) hnot
  · have hy1 : y = 1 := Fin.eq_one_of_ne_zero y hy
    subst hy1
    simp only [cwY, one_ne_zero, ↓reduceIte]
    exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (by linarith [hz1.1])

private lemma cwP_cwYReal_eq_null (c : ℝ) : cwP {ω | cwYReal ω = c} = 0 := by
  have hmeas : MeasurableSet {ω : Fin 2 × ℝ × ℝ | cwYReal ω = c} :=
    cwYReal_meas (measurableSet_singleton c)
  rw [cwP, Measure.prod_apply hmeas, cwP0, lintegral_smul_measure, lintegral_count,
    tsum_fintype, Fin.sum_univ_two]
  have hslice : ∀ y : Fin 2, (cwP1.prod cwP2) (Prod.mk y ⁻¹' {ω | cwYReal ω = c}) = 0 := by
    intro y
    let c' : ℝ := c - (if y = 0 then (-1 / 2 : ℝ) else 1 / 2)
    have hpre : Prod.mk y ⁻¹' {ω : Fin 2 × ℝ × ℝ | cwYReal ω = c} = {c'} ×ˢ Set.univ := by
      ext ⟨z₁, z₂⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, cwYReal, cwX_ofLp_zero, Set.mem_prod,
        Set.mem_singleton_iff, Set.mem_univ, and_true, c']
      constructor <;> intro h <;> linarith
    rw [hpre, Measure.prod_prod]
    have hc' : cwP1 {c'} = 0 := by
      rw [cwP1, Measure.restrict_apply (measurableSet_singleton c')]
      exact measure_mono_null Set.inter_subset_left (measure_singleton c')
    rw [hc', zero_mul]
  rw [hslice 0, hslice 1, add_zero, smul_zero]

private lemma cwP_map_cwYReal_noAtoms : NoAtoms (cwP.map cwYReal) := by
  let ν : Measure ℝ := cwP.map cwYReal
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff cwYReal_meas.aemeasurable).mpr cwP_isProb
  have : NullSingletonClass ν :=
    ⟨fun c ↦ by
      rw [Measure.map_apply cwYReal_meas (measurableSet_singleton c)]
      exact cwP_cwYReal_eq_null c⟩
  refine NoAtoms.mk' fun s _ hpos ↦ ?_
  have hne0 : ν s ≠ 0 := hpos.ne'
  have hnetop : ν s ≠ ⊤ := measure_ne_top ν s
  let νs : Measure ℝ := (ν s)⁻¹ • ν.restrict s
  have : IsProbabilityMeasure νs :=
    ⟨by
      simp only [νs, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      exact ENNReal.inv_mul_cancel hne0 hnetop⟩
  have : NullSingletonClass νs := by
    have : NullSingletonClass (ν.restrict s) := inferInstance
    refine ⟨fun c ↦ ?_⟩
    simp only [νs, smul_apply, smul_eq_mul]
    rw [measure_singleton c, mul_zero]
  have hcont : Continuous (cdf νs) := Measure.continuous_cdf_of_noAtoms νs
  have ha_ev : ∀ᶠ x in Filter.atBot, cdf νs x < 1 / 2 :=
    (tendsto_cdf_atBot νs).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hb_ev : ∀ᶠ x in Filter.atTop, 1 / 2 < cdf νs x :=
    (tendsto_cdf_atTop νs).eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  rw [Filter.eventually_atBot] at ha_ev
  rw [Filter.eventually_atTop] at hb_ev
  obtain ⟨a, ha⟩ := ha_ev
  obtain ⟨b₀, hb₀⟩ := hb_ev
  let b : ℝ := max a b₀
  have ha_lt : cdf νs a < 1 / 2 := ha a le_rfl
  have hb_gt : 1 / 2 < cdf νs b := hb₀ b (le_max_right a b₀)
  have hab : a ≤ b := le_max_left a b₀
  have hmem : (1 / 2 : ℝ) ∈ Icc (cdf νs a) (cdf νs b) := ⟨ha_lt.le, hb_gt.le⟩
  obtain ⟨x₀, _, hx₀⟩ := intermediate_value_Icc hab hcont.continuousOn hmem
  have hcdf : νs (Iic x₀) = (1 / 2 : ℝ≥0∞) := by
    rw [← ofReal_cdf νs x₀, hx₀, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hmul : (ν s)⁻¹ * ν (s ∩ Iic x₀) = 1 / 2 := by
    simpa only [νs, smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Iic, Set.inter_comm (Iic x₀) s] using hcdf
  have hhalf : ν (s ∩ Iic x₀) = ν s * (1 / 2 : ℝ≥0∞) := by
    calc ν (s ∩ Iic x₀) = ν s * ((ν s)⁻¹ * ν (s ∩ Iic x₀)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hne0 hnetop, one_mul]
      _ = ν s * (1 / 2 : ℝ≥0∞) := by rw [hmul]
  refine ⟨s ∩ Iic x₀, Set.inter_subset_left, ?_, ?_⟩
  · rw [hhalf]
    exact ENNReal.mul_pos hne0 (by norm_num)
  · rw [hhalf]
    simpa only [mul_one] using
      ENNReal.mul_lt_mul_right hne0 hnetop (by norm_num : (1 / 2 : ℝ≥0∞) < 1)

private lemma cw_cwYReal_isLinearDRS : IsLinearDRS cwP cwX cwX_meas cwYReal cwS0 := by
  rw [isLinearDRS_def]
  have hcwYReal_eq : cwYReal = (fun z ↦ ⟪cwE0, z⟫) ∘ (fun ω ↦ cwS0.starProjection (cwX ω)) := by
    ext ω
    dsimp [cwYReal]
    rw [cwS0_starProjection, inner_smul_right, inner_cwE0_self, mul_one]
  have hmS0 :
      Measurable[MeasurableSpace.comap (fun ω ↦ cwS0.starProjection (cwX ω)) inferInstance]
        cwYReal := by
    rw [hcwYReal_eq]
    exact ((innerSL ℝ cwE0).continuous.measurable).comp (comap_measurable _)
  exact condIndepFun_of_measurable_left hmS0 cwX_meas

private lemma cw_cwYReal_centralSubspace :
    condCentralSubspace cwP cwX cwX_meas cwYReal = cwS0 := by
  apply le_antisymm
  · exact centralSubspace_le_of_isLinearDRS cw_cwYReal_isLinearDRS
  · refine le_sInf fun S hS ↦ ?_
    refine cw_le_of_isLinearDRS S ?_
    rw [isLinearDRS_def, condIndepFun_iff_condExp_inter_preimage_eq_mul cwY_meas cwX_meas]
    intro s t hs ht
    let mS : MeasurableSpace (Fin 2 × ℝ × ℝ) :=
      MeasurableSpace.comap (fun ω ↦ S.starProjection (cwX ω)) inferInstance
    have hcomp : CondIndepFun mS
        (Measurable.comap_le (S.starProjection.continuous.measurable.comp cwX_meas))
        (cwSlice ∘ cwYReal) cwX cwP :=
      hS.comp cwSlice_meas measurable_id
    have hEq := (condIndepFun_iff_condExp_inter_preimage_eq_mul (cwSlice_meas.comp cwYReal_meas)
      cwX_meas).mp hcomp s t hs ht
    have hind_s : ((cwSlice ∘ cwYReal) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[cwP]
        (cwY ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [cwSlice_comp_cwYReal_ae] with ω hω
      dsimp only [Function.comp_apply] at hω
      by_cases hmem : cwY ω ∈ s <;> simp [hω, hmem]
    have hind_inter : ((cwSlice ∘ cwYReal) ⁻¹' s ∩ cwX ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[cwP]
        (cwY ⁻¹' s ∩ cwX ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [cwSlice_comp_cwYReal_ae] with ω hω
      dsimp only [Function.comp_apply] at hω
      by_cases h1 : cwY ω ∈ s <;> by_cases h2 : cwX ω ∈ t <;> simp [hω, h1, h2]
    have hce_s : cwP⟦(cwSlice ∘ cwYReal) ⁻¹' s | mS⟧ =ᵐ[cwP] cwP⟦cwY ⁻¹' s | mS⟧ :=
      condExp_congr_ae hind_s
    have hce_inter : cwP⟦(cwSlice ∘ cwYReal) ⁻¹' s ∩ cwX ⁻¹' t | mS⟧ =ᵐ[cwP]
        cwP⟦cwY ⁻¹' s ∩ cwX ⁻¹' t | mS⟧ :=
      condExp_congr_ae hind_inter
    filter_upwards [hce_inter, hEq, hce_s] with ω h1 h2 h3
    rw [← h1, h2, h3]

private lemma cw_inner_cov_cwE0 (h : Fin 2) :
    ⟪cwE0, (condSliceCov cwP cwX cwY h).toEuclideanLin cwE0⟫ = 1 / 12 := by
  rw [cw_condSliceCov h, PiLp.inner_apply, Fin.sum_univ_two]
  change (Matrix.diagonal ![1 / 12, 1 / 3] *ᵥ cwE0.ofLp) 0 * cwE0.ofLp 0 +
      (Matrix.diagonal ![1 / 12, 1 / 3] *ᵥ cwE0.ofLp) 1 * cwE0.ofLp 1 = 1 / 12
  rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, cwE0_ofLp_zero, cwE0_ofLp_one]
  norm_num

end ContinuousWitnessHelpers

/-- Concrete continuous-predictor non-vacuity witness for **Theorem 4 (`thm:F_CDS_CS`), Part 1**
on $\Omega = \mathrm{Fin}\,2 \times \mathbb{R} \times \mathbb{R}$ with equal class priors
$\pi_0 = \pi_1 = 1/2$, uniform overlapping-boundary / disjoint-interior slices
$X_0 \mid (Y = 0) \sim \mathrm{Unif}[-1, 0]$, $X_0 \mid (Y = 1) \sim \mathrm{Unif}[0, 1]$,
and independent $X_1 \sim \mathrm{Unif}[-1, 1]$: the central subspace is
$\mathcal{S}_{Y \mid \mathbf{X}} = \mathrm{span}\{e_0\}$, both `IsCondIndepDRS` and
`IsLinearCondExp` hold on $\mathcal{S}_{Y \mid \mathbf{X}}$, every slice covariance is
positive-definite, $\Psi(e_0) = 3 \ne 0$, and both total-covariance and within-slice-covariance
conclusions of Theorem 4 hold. -/
theorem exists_intended_domain_continuous_sdr_witness :
    ∃ (P : Measure (Fin 2 × ℝ × ℝ)) (_ : IsProbabilityMeasure P)
      (X : Fin 2 × ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (hX : Measurable X)
      (Y : Fin 2 × ℝ × ℝ → Fin 2) (_ : Measurable Y),
      MemLp X 2 P ∧
      condCentralSubspace P X hX Y =
        Submodule.span ℝ {EuclideanSpace.basisFun (Fin 2) ℝ 0} ∧
      IsCondIndepDRS P X hX Y (condCentralSubspace P X hX Y) ∧
      IsLinearCondExp P X (condCentralSubspace P X hX Y) ∧
      (∀ h : Fin 2, 0 < P.real {ω | Y ω = h}) ∧
      (∀ h : Fin 2, (condSliceCov P X Y h).PosDef) ∧
      projectedF (fun h ↦ P.real {ω | Y ω = h}) (fun h ↦ condSliceMean P X Y h)
        (fun h ↦ condSliceCov P X Y h) (EuclideanSpace.basisFun (Fin 2) ℝ 0) ≠ 0 ∧
      ¬ (∀ u ∈ condCentralSubspace P X hX Y,
          ⟪(TauCeti.covMatrix (P.map X)).toEuclideanLin
            (EuclideanSpace.basisFun (Fin 2) ℝ 0), u⟫ = 0) ∧
      ¬ (∀ u ∈ condCentralSubspace P X hX Y,
          ⟪(pooledSliceCov P X Y).toEuclideanLin
            (EuclideanSpace.basisFun (Fin 2) ℝ 0), u⟫ = 0) := by
  have hCS_eq : condCentralSubspace cwP cwX cwX_meas cwY = cwS0 := by
    apply le_antisymm
    · exact centralSubspace_le_of_isLinearDRS cw_isLinearDRS
    · exact le_sInf fun S hS ↦ cw_le_of_isLinearDRS S hS
  have hpos : ∀ h : Fin 2, 0 < cwP.real {ω | cwY ω = h} := fun h ↦ by
    rw [cwP_slice_real h]; norm_num
  have hSigma : ∀ h : Fin 2, (condSliceCov cwP cwX cwY h).PosDef := fun h ↦ by
    rw [cw_condSliceCov h, Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hDRS_cs : IsCondIndepDRS cwP cwX cwX_meas cwY (condCentralSubspace cwP cwX cwX_meas cwY)
    := by
    rw [hCS_eq]; exact cw_isLinearDRS
  have hLin_cs : IsLinearCondExp cwP cwX (condCentralSubspace cwP cwX cwX_meas cwY) := by
    rw [hCS_eq]; exact cw_isLinearCondExp
  have hPsi : projectedF (fun h ↦ cwP.real {ω | cwY ω = h})
      (fun h ↦ condSliceMean cwP cwX cwY h)
      (fun h ↦ condSliceCov cwP cwX cwY h) cwE0 ≠ 0 := by
    have hnum : (∑ h : Fin 2, cwP.real {ω | cwY ω = h} *
        (⟪cwE0, condSliceMean cwP cwX cwY h⟫ -
          ∑ i : Fin 2, cwP.real {ω | cwY ω = i} * ⟪cwE0, condSliceMean cwP cwX cwY i⟫) ^ 2) =
        1 / 4 := by
      simp only [Fin.sum_univ_two, cwP_slice_real, cw_condSliceMean, inner_smul_right,
        inner_cwE0_self, mul_one]
      norm_num
    have hden : (∑ h : Fin 2, cwP.real {ω | cwY ω = h} *
        ⟪cwE0, (condSliceCov cwP cwX cwY h).toEuclideanLin cwE0⟫) = 1 / 12 := by
      simp only [Fin.sum_univ_two, cwP_slice_real, cw_inner_cov_cwE0]
      norm_num
    rw [projectedF_def, hnum, hden]
    norm_num
  have htot := projectedF_ne_zero_not_ortho_cs_totalCov cwX_meas cwX_memLp cwY_meas hDRS_cs hLin_cs
    measurable_id hpos (v := cwE0) hPsi
  have hwithin := projectedF_ne_zero_not_ortho_cs_withinCov cwX_meas cwX_memLp cwY_meas hDRS_cs
    hLin_cs measurable_id hpos hSigma (v := cwE0) hPsi
  exact ⟨cwP, cwP_isProb, cwX, cwX_meas, cwY, cwY_meas, cwX_memLp, hCS_eq, hDRS_cs, hLin_cs,
    hpos, hSigma, hPsi, htot, hwithin⟩

/-- Concrete continuous-response non-vacuity witness for **Theorem 4 (`thm:F_CDS_CS`), Part 1**
on $\Omega = \mathrm{Fin}\,2 \times \mathbb{R} \times \mathbb{R}$ with atomless real-valued
response $Y = X_0$ (uniformly distributed on $[-1, 1]$) and slicing map
`slice y = if y < 0 then 0 else 1`: the central subspace is
$\mathcal{S}_{Y \mid \mathbf{X}} = \mathrm{span}\{e_0\}$, both `IsCondIndepDRS` and
`IsLinearCondExp` hold on $\mathcal{S}_{Y \mid \mathbf{X}}$, every slice covariance is
positive-definite, $\Psi(e_0) = 3 \ne 0$, and both total-covariance and within-slice-covariance
conclusions of Theorem 4 hold. -/
theorem exists_intended_domain_continuous_response_sdr_witness :
    ∃ (P : Measure (Fin 2 × ℝ × ℝ)) (_ : IsProbabilityMeasure P)
      (X : Fin 2 × ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (hX : Measurable X)
      (Y : Fin 2 × ℝ × ℝ → ℝ) (_ : Measurable Y)
      (slice : ℝ → Fin 2) (_ : Measurable slice),
      MemLp X 2 P ∧
      NoAtoms (P.map Y) ∧
      condCentralSubspace P X hX Y =
        Submodule.span ℝ {EuclideanSpace.basisFun (Fin 2) ℝ 0} ∧
      IsCondIndepDRS P X hX Y (condCentralSubspace P X hX Y) ∧
      IsLinearCondExp P X (condCentralSubspace P X hX Y) ∧
      (∀ h : Fin 2, 0 < P.real {ω | slice (Y ω) = h}) ∧
      (∀ h : Fin 2, (condSliceCov P X (slice ∘ Y) h).PosDef) ∧
      projectedF (fun h ↦ P.real {ω | slice (Y ω) = h})
        (fun h ↦ condSliceMean P X (slice ∘ Y) h)
        (fun h ↦ condSliceCov P X (slice ∘ Y) h)
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) ≠ 0 ∧
      ¬ (∀ u ∈ condCentralSubspace P X hX Y,
          ⟪(TauCeti.covMatrix (P.map X)).toEuclideanLin
            (EuclideanSpace.basisFun (Fin 2) ℝ 0), u⟫ = 0) ∧
      ¬ (∀ u ∈ condCentralSubspace P X hX Y,
          ⟪(pooledSliceCov P X (slice ∘ Y)).toEuclideanLin
            (EuclideanSpace.basisFun (Fin 2) ℝ 0), u⟫ = 0) := by
  have hCS_eq : condCentralSubspace cwP cwX cwX_meas cwYReal = cwS0 :=
    cw_cwYReal_centralSubspace
  have hDRS_cs :
      IsCondIndepDRS cwP cwX cwX_meas cwYReal (condCentralSubspace cwP cwX cwX_meas cwYReal) := by
    rw [hCS_eq]
    exact cw_cwYReal_isLinearDRS
  have hLin_cs :
      IsLinearCondExp cwP cwX (condCentralSubspace cwP cwX cwX_meas cwYReal) := by
    rw [hCS_eq]
    exact cw_isLinearCondExp
  have hset_ae : ∀ h : Fin 2, {ω | cwSlice (cwYReal ω) = h} =ᵐ[cwP] {ω | cwY ω = h} := fun h ↦
    Filter.eventuallyEqSet_iff.2 <| by
      filter_upwards [cwSlice_comp_cwYReal_ae] with ω hω
      rw [← Function.comp_apply (f := cwSlice) (g := cwYReal) (x := ω), hω]
  have hprob_eq : ∀ h : Fin 2,
      cwP.real {ω | cwSlice (cwYReal ω) = h} = cwP.real {ω | cwY ω = h} := fun h ↦ by
    simp only [Measure.real, measure_congr (hset_ae h)]
  have hcond_eq : ∀ h : Fin 2,
      cwP[|{ω | (cwSlice ∘ cwYReal) ω = h}] = cwP[|{ω | cwY ω = h}] := fun h ↦ by
    dsimp only [Function.comp_apply]
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond,
      measure_congr (hset_ae h), Measure.restrict_congr_set (hset_ae h)]
  have hmean_eq : ∀ h : Fin 2,
      condSliceMean cwP cwX (cwSlice ∘ cwYReal) h = condSliceMean cwP cwX cwY h := fun h ↦ by
    rw [condSliceMean_def, condSliceMean_def, hcond_eq h]
  have hcov_eq : ∀ h : Fin 2,
      condSliceCov cwP cwX (cwSlice ∘ cwYReal) h = condSliceCov cwP cwX cwY h := fun h ↦ by
    rw [condSliceCov_def, condSliceCov_def, hcond_eq h]
  have hpos : ∀ h : Fin 2, 0 < cwP.real {ω | cwSlice (cwYReal ω) = h} := fun h ↦ by
    rw [hprob_eq h, cwP_slice_real h]
    norm_num
  have hSigma : ∀ h : Fin 2, (condSliceCov cwP cwX (cwSlice ∘ cwYReal) h).PosDef := fun h ↦ by
    rw [hcov_eq h, cw_condSliceCov h, Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hPsi : projectedF (fun h ↦ cwP.real {ω | cwSlice (cwYReal ω) = h})
      (fun h ↦ condSliceMean cwP cwX (cwSlice ∘ cwYReal) h)
      (fun h ↦ condSliceCov cwP cwX (cwSlice ∘ cwYReal) h) cwE0 ≠ 0 := by
    simp_rw [hprob_eq, hmean_eq, hcov_eq]
    have hnum : (∑ h : Fin 2, cwP.real {ω | cwY ω = h} *
        (⟪cwE0, condSliceMean cwP cwX cwY h⟫ -
          ∑ i : Fin 2, cwP.real {ω | cwY ω = i} * ⟪cwE0, condSliceMean cwP cwX cwY i⟫) ^ 2) =
        1 / 4 := by
      simp only [Fin.sum_univ_two, cwP_slice_real, cw_condSliceMean, inner_smul_right,
        inner_cwE0_self, mul_one]
      norm_num
    have hden : (∑ h : Fin 2, cwP.real {ω | cwY ω = h} *
        ⟪cwE0, (condSliceCov cwP cwX cwY h).toEuclideanLin cwE0⟫) = 1 / 12 := by
      simp only [Fin.sum_univ_two, cwP_slice_real, cw_inner_cov_cwE0]
      norm_num
    rw [projectedF_def, hnum, hden]
    norm_num
  have htot := projectedF_ne_zero_not_ortho_cs_totalCov cwX_meas cwX_memLp cwYReal_meas hDRS_cs
    hLin_cs cwSlice_meas hpos (v := cwE0) hPsi
  have hwithin := projectedF_ne_zero_not_ortho_cs_withinCov cwX_meas cwX_memLp cwYReal_meas hDRS_cs
    hLin_cs cwSlice_meas hpos hSigma (v := cwE0) hPsi
  exact ⟨cwP, cwP_isProb, cwX, cwX_meas, cwYReal, cwYReal_meas, cwSlice, cwSlice_meas, cwX_memLp,
    cwP_map_cwYReal_noAtoms, hCS_eq, hDRS_cs, hLin_cs, hpos, hSigma, hPsi, htot, hwithin⟩

end Papers.arxiv_2510_27593

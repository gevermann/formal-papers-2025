module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialing Han, Yu-Ning Li, "Approximate
   Factor Model with S-vine Copula Structure", arXiv:2508.11619 (v1),
   https://arxiv.org/abs/2508.11619v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11619.NonVacuityK2
public import Papers.arxiv_2508_11619.Prop1Repaired
public import Papers.arxiv_2508_11619.UniformConsistency

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Density

/-!
# Uniform Log-Density Equicontinuity, PCA Existence, and Non-Vacuity (`arxiv-2508.11619`)

Establishes lower density bounds (`gProj₂_dot_ge_of_abs_lt_one`), log-integrability on `nuBump`,
simultaneous $L^1$ equicontinuity on `model2`, joint `K = 2, p = 1` non-vacuity witnesses for
uniform Lemma B.6(i), `exists_isPCAFactors_of_le`, and `thm4_1_eq4_6_repaired_k2_nonvacuous`.
All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open scoped BigOperators Topology Matrix Interval ENNReal
open Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2508_11619

/-! ### 1. Lower Bound for `gProj₂` on `(-1, 1)^2` and Log-Integrability on `nuBump` -/

private lemma integrable_conv_integrand₂ (a b x : ℝ) :
    Integrable (fun y : ℝ ↦ rhoBump ((x - b * y) / a) * rhoBump y) volume :=
  ((continuous_rhoBump.comp (by fun_prop)).mul continuous_rhoBump).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      fun _ hy ↦ support_rhoBump_subset fun h0 ↦ hy (by dsimp; rw [h0, mul_zero]))

private lemma gProj₂_conv_lower {a b x₀ x₁ : ℝ} (ha1 : |a| ≤ 1) (hba : |b| ≤ |a|)
    (hane : a ≠ 0) (hx₀ : |x₀| < 1) (hx₁ : |x₁| < 1) :
    (min (1 - |x₀|) (1 - |x₁|)) ^ 7 / 64 ≤
      |a|⁻¹ * ∫ y : ℝ, rhoBump (((a * x₀ + b * x₁) - b * y) / a) * rhoBump y := by
  let r : ℝ := min (1 - |x₀|) (1 - |x₁|)
  have hr_pos : 0 < r := lt_min (sub_pos.mpr hx₀) (sub_pos.mpr hx₁)
  have hr0 : r ≤ 1 - |x₀| := min_le_left _ _; have hr1 : r ≤ 1 - |x₁| := min_le_right _ _
  have hrho_ge (u : ℝ) (hu : |u| ≤ 1 - r / 2) : (35 / 32 : ℝ) * (r / 2) ^ 3 ≤ rhoBump u := by
    have hu1 : |u| ≤ 1 := hu.trans (by linarith)
    have h1u : r / 2 ≤ 1 - u ^ 2 := by
      rw [show 1 - u ^ 2 = (1 - |u|) * (1 + |u|) from by rw [← sq_abs u]; ring]
      nlinarith [abs_nonneg u]
    rw [rhoBump_apply, ite_eq_left_iff.mpr fun hn ↦ (hn hu1).elim]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1u 3) (by norm_num)
  have hset : ∀ y ∈ Set.Icc (x₁ - r / 2) (x₁ + r / 2),
      r ^ 6 / 64 ≤ rhoBump (((a * x₀ + b * x₁) - b * y) / a) * rhoBump y := fun y hy ↦ by
    have hyx : |y - x₁| ≤ r / 2 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hy_abs : |y| ≤ 1 - r / 2 := by
      have := abs_add_le x₁ (y - x₁); rw [add_sub_cancel] at this; linarith
    have hz_eq : ((a * x₀ + b * x₁) - b * y) / a = x₀ + (b / a) * (x₁ - y) := by
      field_simp [hane]; ring
    have hz_abs : |((a * x₀ + b * x₁) - b * y) / a| ≤ 1 - r / 2 := by
      have hba_le : |b / a| ≤ 1 := by rw [abs_div]; exact div_le_one_of_le₀ hba (abs_nonneg a)
      have htri := abs_add_le x₀ ((b / a) * (x₁ - y))
      rw [abs_mul, abs_sub_comm x₁ y] at htri; rw [hz_eq]; nlinarith [abs_nonneg (y - x₁)]
    have hlow : ((35 / 32 : ℝ) * (r / 2) ^ 3) ^ 2 ≤
        rhoBump (((a * x₀ + b * x₁) - b * y) / a) * rhoBump y := by
      rw [sq]; exact mul_le_mul (hrho_ge _ hz_abs) (hrho_ge y hy_abs) (by positivity)
        (rhoBump_nonneg _)
    rw [show ((35 / 32 : ℝ) * (r / 2) ^ 3) ^ 2 = (1225 / 1024 : ℝ) * (r ^ 6 / 64) by ring] at hlow
    nlinarith [pow_nonneg hr_pos.le 6]
  have hint_set : r ^ 7 / 64 ≤ ∫ y in Set.Icc (x₁ - r / 2) (x₁ + r / 2),
      rhoBump (((a * x₀ + b * x₁) - b * y) / a) * rhoBump y := by
    have hconst : ∫ _ in Set.Icc (x₁ - r / 2) (x₁ + r / 2), r ^ 6 / 64 = r ^ 7 / 64 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        show x₁ + r / 2 - (x₁ - r / 2) = r by ring, ENNReal.toReal_ofReal hr_pos.le]; ring
    exact hconst.symm.trans_le (setIntegral_mono_on
      (integrableOn_const (hs := by simp [Real.volume_Icc]))
      (integrable_conv_integrand₂ a b _).integrableOn measurableSet_Icc hset)
  have hint_full := setIntegral_le_integral (s := Set.Icc (x₁ - r / 2) (x₁ + r / 2))
    (f := fun y : ℝ ↦ rhoBump (((a * x₀ + b * x₁) - b * y) / a) * rhoBump y)
    (integrable_conv_integrand₂ a b (a * x₀ + b * x₁))
    (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (rhoBump_nonneg _) (rhoBump_nonneg _))
  exact (one_mul _).symm.trans_le (mul_le_mul ((one_le_inv₀ (abs_pos.mpr hane)).mpr ha1)
    (hint_set.trans hint_full) (by positivity) (inv_nonneg.mpr (abs_nonneg a)))

private lemma gProj₂_dot_ge_of_abs_lt_one {h : Fin 2 → ℝ} (hh : vecNorm h = 1)
    {x₀ x₁ : ℝ} (hx₀ : |x₀| < 1) (hx₁ : |x₁| < 1) :
    (min (1 - |x₀|) (1 - |x₁|)) ^ 7 / 64 ≤ gProj₂ h (h 0 * x₀ + h 1 * x₁) := by
  obtain ⟨_, _, _, ha1, _, hane, _, _⟩ := gProjParam_spec hh; rw [gProj₂_def]
  by_cases hle : |h 1| ≤ |h 0|
  · simp only [gProjParam_def, hle, ↓reduceIte] at ha1 hane ⊢
    exact gProj₂_conv_lower ha1 hle hane hx₀ hx₁
  · have hlt : |h 0| ≤ |h 1| := (not_le.mp hle).le
    simp only [gProjParam_def, hle, ↓reduceIte] at ha1 hane ⊢
    rw [add_comm (h 0 * x₀) (h 1 * x₁), min_comm]; exact gProj₂_conv_lower ha1 hlt hane hx₁ hx₀

private lemma integrable_abs_log_one_sub_abs_nuBump :
    Integrable (fun x : ℝ ↦ |Real.log (1 - |x|)|) nuBump := by
  rw [nuBump_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
    continuous_rhoBump.measurable.aemeasurable (ae_of_all volume rhoBump_nonneg)]
  simp_rw [smul_eq_mul]
  have hm : Measurable (fun x : ℝ ↦ rhoBump x * |Real.log (1 - |x|)|) :=
    continuous_rhoBump.measurable.mul (continuous_abs.measurable.comp
      (Real.measurable_log.comp (continuous_const.sub continuous_abs).measurable))
  refine ((integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) :
      Integrable ((Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (9 : ℝ))) volume).mono'
    hm.aestronglyMeasurable (ae_of_all volume fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rhoBump_nonneg x) (abs_nonneg _))]
  by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
  · rw [Set.indicator_of_mem hx]; have hx_le : |x| ≤ 1 := abs_le.mpr hx
    rcases eq_or_lt_of_le hx_le with hx1 | hxlt
    · have hx2 : x ^ 2 = 1 := by rw [← sq_abs, hx1, one_pow]
      simp [rhoBump_apply, hx_le, hx2]
    · have hu_pos : 0 < 1 - |x| := sub_pos.mpr hxlt
      have hrho_le : rhoBump x ≤ 9 * (1 - |x|) := by
        have h1x_nn : 0 ≤ 1 - x ^ 2 := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one x).mpr hx_le)
        have hpow : (1 - x ^ 2) ^ 3 ≤ 1 - x ^ 2 := by
          nlinarith [pow_le_one₀ (n := 2) h1x_nn (sub_le_self 1 (sq_nonneg x))]
        have h2u : 1 - x ^ 2 ≤ 2 * (1 - |x|) := by
          rw [show 1 - x ^ 2 = (1 - |x|) * (1 + |x|) from by rw [← sq_abs x]; ring]
          nlinarith [hxlt]
        rw [rhoBump_apply, ite_eq_left_iff.mpr fun hn ↦ (hn hx_le).elim]; nlinarith [hpow, h2u]
      have hlog_le : (1 - |x|) * |Real.log (1 - |x|)| ≤ 1 := by
        rw [abs_of_nonpos (Real.log_nonpos hu_pos.le (by linarith [abs_nonneg x])), ← Real.log_inv]
        have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos))
          hu_pos.le
        rw [mul_sub, mul_inv_cancel₀ hu_pos.ne', mul_one] at h1; linarith
      nlinarith [abs_nonneg (Real.log (1 - |x|))]
  · rw [Set.indicator_of_notMem hx]; rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rw [rhoBump_eq_zero_of_one_lt_abs (lt_abs.mpr (hx.elim (fun h ↦ Or.inr (by linarith)) Or.inl)),
      zero_mul]

/-! ### 2. Continuity, Log Envelope, and Simultaneous Equicontinuity on `model2` -/

private def ThetaH₂ : Set (Fin 2 → Fin (2 - 1) → ℝ) := Metric.closedBall 0 4
private def Hcol₂ (θ : Fin 2 → Fin (2 - 1) → ℝ) (k : Fin 2) : ℝ := sphericalRotMatrix 2 θ k 0

private lemma Hcol₂_eq (θ : Fin 2 → Fin (2 - 1) → ℝ) :
    Hcol₂ θ = ![Real.sin (θ 0 0), Real.cos (θ 0 0)] := by
  ext k; fin_cases k <;> simp [Hcol₂, sphericalRotMatrix_apply, sphericalUnitVec_def]

private lemma vecNorm_Hcol₂ (θ : Fin 2 → Fin (2 - 1) → ℝ) : vecNorm (Hcol₂ θ) = 1 := by
  rw [Hcol₂_eq, vecNorm_apply, vecSqNorm_apply, Fin.sum_univ_two]; simp [Real.sin_sq_add_cos_sq]

private lemma continuous_Hcol₂ : Continuous Hcol₂ := by
  rw [continuous_pi_iff]; intro k; fin_cases k <;> simp_rw [Hcol₂_eq] <;> fun_prop

private lemma integral_mul_rhoBump_eq_Icc₂ (f : ℝ → ℝ) :
    ∫ y : ℝ, f y * rhoBump y = ∫ y in (-1 : ℝ)..1, f y * rhoBump y := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy; rcases hy with hy | hy
  · rcases eq_or_lt_of_le hy with rfl | _
    · norm_num [rhoBump_apply]
    · rw [rhoBump_eq_zero_of_one_lt_abs (lt_abs.mpr (Or.inr (by linarith))), mul_zero]
  · rw [rhoBump_eq_zero_of_one_lt_abs (lt_abs.mpr (Or.inl hy)), mul_zero]

private lemma conv₂_symm_of_abs_eq {a b x : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : |a| = |b|) :
    |a|⁻¹ * ∫ y : ℝ, rhoBump ((x - b * y) / a) * rhoBump y =
      |b|⁻¹ * ∫ y : ℝ, rhoBump ((x - a * y) / b) * rhoBump y := by
  let c : ℝ := -(b / a); let d : ℝ := x / a
  have hc : c ≠ 0 := by simp [c, ha, hb]
  have hc_abs : |c⁻¹| = 1 := by
    dsimp [c]; rw [abs_inv, abs_neg, abs_div, hab, div_self (abs_ne_zero.mpr hb), inv_one]
  have hmap : volume.map (fun y ↦ c * y + d) = volume := by
    rw [TauCeti.map_volume_mul_add hc d, hc_abs, ENNReal.ofReal_one, one_smul]
  rw [hab]; congr 1; conv_rhs => rw [← hmap]
  rw [integral_map (φ := fun y ↦ c * y + d)
    (f := fun u : ℝ ↦ rhoBump ((x - a * u) / b) * rhoBump u) (by fun_prop)
    ((continuous_rhoBump.comp (by fun_prop)).mul continuous_rhoBump).aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  have h1 : (x - a * (c * y + d)) / b = y := by dsimp [c, d]; field_simp [ha, hb]; ring
  have h2 : c * y + d = (x - b * y) / a := by dsimp [c, d]; field_simp [ha]; ring
  dsimp only; rw [h1, h2, mul_comm]

private lemma continuousOn_conv₂_branch (i j : Fin 2) (hij : i ≠ j) :
    ContinuousOn (fun p : (Fin 2 → ℝ) × ℝ ↦
        |p.1 i|⁻¹ * ∫ y in (-1 : ℝ)..1, rhoBump ((p.2 - p.1 j * y) / p.1 i) * rhoBump y)
      {p : (Fin 2 → ℝ) × ℝ | vecNorm p.1 = 1 ∧ |p.1 j| ≤ |p.1 i|} := by
  rw [continuousOn_iff_continuous_domRestrict]
  let S := {p : (Fin 2 → ℝ) × ℝ | vecNorm p.1 = 1 ∧ |p.1 j| ≤ |p.1 i|}
  have hne : ∀ p : S, p.1.1 i ≠ 0 := fun p hi0 ↦ by
    have hv := p.2.1; rw [vecNorm_apply, vecSqNorm_apply, Fin.sum_univ_two] at hv
    have hsq := congrArg (· ^ 2) hv; rw [Real.sq_sqrt (by positivity), one_pow] at hsq
    have hj0 : p.1.1 j = 0 := abs_eq_zero.mp (le_antisymm (p.2.2.trans (by simp [hi0]))
      (abs_nonneg _))
    fin_cases i <;> fin_cases j <;> simp_all [add_comm]
  have hinv : Continuous (fun p : S ↦ |p.1.1 i|⁻¹) := ((continuous_abs.comp
    ((continuous_apply i).comp (continuous_fst.comp continuous_subtype_val))).inv₀
      fun p ↦ abs_ne_zero.mpr (hne p))
  have hunc : Continuous (fun z : S × ℝ ↦
      rhoBump ((z.1.1.2 - z.1.1.1 j * z.2) / z.1.1.1 i) * rhoBump z.2) :=
    (continuous_rhoBump.comp (Continuous.div
      ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).sub
        (((continuous_apply j).comp (continuous_fst.comp
          (continuous_subtype_val.comp continuous_fst))).mul continuous_snd))
      ((continuous_apply i).comp (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)))
      fun z ↦ hne z.1)).mul (continuous_rhoBump.comp continuous_snd)
  exact hinv.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hunc (-1) 1)

private lemma continuousOn_gProj₂_pair :
    ContinuousOn (fun p : (Fin 2 → ℝ) × ℝ ↦ gProj₂ p.1 p.2)
      ({h : Fin 2 → ℝ | vecNorm h = 1} ×ˢ Set.univ) := by
  let S₀ : Set ((Fin 2 → ℝ) × ℝ) := {p | vecNorm p.1 = 1}
  let S₁ : Set ((Fin 2 → ℝ) × ℝ) := S₀ ∩ {p | |p.1 1| ≤ |p.1 0|}
  let S₂ : Set ((Fin 2 → ℝ) × ℝ) := S₀ ∩ {p | |p.1 0| ≤ |p.1 1|}
  have hvn : Continuous (fun p : (Fin 2 → ℝ) × ℝ ↦ vecNorm p.1) := by
    simp_rw [vecNorm_apply, vecSqNorm_apply, Fin.sum_univ_two]; fun_prop
  have hc0 : Continuous (fun p : (Fin 2 → ℝ) × ℝ ↦ |p.1 0|) :=
    continuous_abs.comp ((continuous_apply 0).comp continuous_fst)
  have hc1 : Continuous (fun p : (Fin 2 → ℝ) × ℝ ↦ |p.1 1|) :=
    continuous_abs.comp ((continuous_apply 1).comp continuous_fst)
  have hU_eq : ({h : Fin 2 → ℝ | vecNorm h = 1} ×ˢ Set.univ : Set ((Fin 2 → ℝ) × ℝ)) = S₁ ∪ S₂ := by
    ext p; simp only [Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true, Set.mem_union,
      Set.mem_inter_iff, S₀, S₁, S₂]
    exact ⟨fun h ↦ (le_total |p.1 1| |p.1 0|).elim (fun h1 ↦ Or.inl ⟨h, h1⟩)
      (fun h2 ↦ Or.inr ⟨h, h2⟩), fun h ↦ h.elim And.left And.left⟩
  have hS₁ : ContinuousOn (fun p : (Fin 2 → ℝ) × ℝ ↦ gProj₂ p.1 p.2) S₁ :=
    (continuousOn_conv₂_branch 0 1 (by decide)).congr fun p hp ↦ by
      rw [gProj₂_def]; simp only [gProjParam_def, hp.2, ↓reduceIte]
      rw [integral_mul_rhoBump_eq_Icc₂ (fun y ↦ rhoBump ((p.2 - p.1 1 * y) / p.1 0))]
  have hS₂ : ContinuousOn (fun p : (Fin 2 → ℝ) × ℝ ↦ gProj₂ p.1 p.2) S₂ :=
    (continuousOn_conv₂_branch 1 0 (by decide)).congr fun p hp ↦ by
      rw [gProj₂_def]; by_cases hlt : |p.1 0| < |p.1 1|
      · simp only [gProjParam_def, not_le.mpr hlt, ↓reduceIte]
        rw [integral_mul_rhoBump_eq_Icc₂ (fun y ↦ rhoBump ((p.2 - p.1 0 * y) / p.1 1))]
      · have heq : |p.1 0| = |p.1 1| := le_antisymm hp.2 (not_lt.mp hlt)
        have hsq : (p.1 0) ^ 2 + (p.1 1) ^ 2 = 1 := by
          have hv := hp.1; rw [vecNorm_apply, vecSqNorm_apply, Fin.sum_univ_two] at hv
          have := congrArg (· ^ 2) hv; rwa [Real.sq_sqrt (by positivity), one_pow] at this
        have hne1 : p.1 1 ≠ 0 := fun h1 ↦ by
          have h0 : |p.1 0| = 0 := by rw [heq, h1, abs_zero]
          rw [h1, abs_eq_zero.mp h0] at hsq; norm_num at hsq
        have hne0 : p.1 0 ≠ 0 :=
          fun h0 ↦ by rw [h0, abs_zero] at heq; exact hne1 (abs_eq_zero.mp heq.symm)
        simp only [gProjParam_def, heq.symm.le, ↓reduceIte]
        rw [conv₂_symm_of_abs_eq hne0 hne1 heq,
          integral_mul_rhoBump_eq_Icc₂ (fun y ↦ rhoBump ((p.2 - p.1 0 * y) / p.1 1))]
  rw [hU_eq]; exact (continuousOn_union_iff_of_isClosed ((isClosed_eq hvn continuous_const).inter
    (isClosed_le hc1 hc0)) ((isClosed_eq hvn continuous_const).inter (isClosed_le hc0 hc1))).mpr
    ⟨hS₁, hS₂⟩

private lemma abs_log_gProj₂_le {h : Fin 2 → ℝ} (hh : vecNorm h = 1)
    {v : Fin 2 → ℝ} (hv0 : |v 0| < 1) (hv1 : |v 1| < 1) :
    |Real.log (gProj₂ h (∑ k : Fin 2, h k * v k))| ≤
      5 + 7 * (|Real.log (1 - |v 0|)| + |Real.log (1 - |v 1|)|) := by
  let r : ℝ := min (1 - |v 0|) (1 - |v 1|)
  have hr_pos : 0 < r := lt_min (sub_pos.mpr hv0) (sub_pos.mpr hv1)
  have hr_le : r ≤ 1 := (min_le_left _ _).trans (by linarith [abs_nonneg (v 0)])
  let y : ℝ := gProj₂ h (∑ k : Fin 2, h k * v k)
  have hy_ge : r ^ 7 / 64 ≤ y := by
    dsimp [y]; rw [Fin.sum_univ_two]; exact gProj₂_dot_ge_of_abs_lt_one hh hv0 hv1
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_ge
  have hy_le : y ≤ 2 := gProj₂_le_two hh _
  have hr_log : |Real.log r| ≤ |Real.log (1 - |v 0|)| + |Real.log (1 - |v 1|)| := by
    rcases min_cases (1 - |v 0|) (1 - |v 1|) with ⟨hr, _⟩ | ⟨hr, _⟩ <;>
      · dsimp [r]; rw [hr]; linarith [abs_nonneg (Real.log (1 - |v 0|)),
          abs_nonneg (Real.log (1 - |v 1|))]
  rcases le_or_gt 1 y with hy1 | hy1
  · have hlog_le : Real.log y ≤ 1 := (Real.log_le_sub_one_of_pos hy_pos).trans (by linarith)
    rw [abs_of_nonneg (Real.log_nonneg hy1)]
    linarith [show 0 ≤ |Real.log (1 - |v 0|)| + |Real.log (1 - |v 1|)| from by positivity]
  · have h64 : Real.log 64 ≤ 5 := by
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5) 6
      simp [Finset.sum_range_succ, Nat.factorial] at hs; norm_num at hs
      exact (Real.log_le_log (by norm_num) (by linarith)).trans_eq (Real.log_exp 5)
    have hlow := Real.log_le_log (by positivity) hy_ge
    rw [Real.log_div (pow_ne_zero 7 hr_pos.ne') (by norm_num), Real.log_pow] at hlow
    push_cast at hlow; rw [abs_of_neg (Real.log_neg hy_pos hy1)]
    rw [abs_of_nonpos (Real.log_nonpos hr_pos.le hr_le)] at hr_log; linarith

private lemma model2_F1_map_coord (k : Fin 2) : mu2.map (fun ω ↦ model2.F 1 ω k) = nuBump := by
  have := isProbabilityMeasure_nuBump; have hm := (model2_F_meas 1 0).prodMk (model2_F_meas 1 1)
  fin_cases k
  · change mu2.map (Prod.fst ∘ fun ω ↦ (model2.F 1 ω 0, model2.F 1 ω 1)) = nuBump
    rw [← Measure.map_map measurable_fst hm, model2_map_F_pair 1, Measure.map_fst_prod]; simp
  · change mu2.map (Prod.snd ∘ fun ω ↦ (model2.F 1 ω 0, model2.F 1 ω 1)) = nuBump
    rw [← Measure.map_map measurable_snd hm, model2_map_F_pair 1, Measure.map_snd_prod]; simp

private lemma model2_F1_ae_abs_lt_one :
    ∀ᵐ ω ∂mu2, |model2.F 1 ω 0| < 1 ∧ |model2.F 1 ω 1| < 1 := by
  have := isProbabilityMeasure_nuBump; have := nullSingletonClass_nuBump
  have hae_nu : ∀ᵐ x ∂nuBump, |x| < 1 := by
    filter_upwards [nuBump_ae_abs_le_one, (ae_iff.mpr (by simp) : ∀ᵐ x ∂nuBump, x ≠ 1),
      (ae_iff.mpr (by simp) : ∀ᵐ x ∂nuBump, x ≠ -1)] with x hx h1 hm1
    exact lt_of_le_of_ne hx fun ha ↦ by
      rcases (abs_eq zero_le_one).mp ha with rfl | rfl <;> contradiction
  exact ae_of_ae_map ((model2_F_meas 1 0).prodMk (model2_F_meas 1 1)).aemeasurable (by
    rw [model2_map_F_pair 1]; exact (Measure.quasiMeasurePreserving_fst.ae hae_nu).and
      (Measure.quasiMeasurePreserving_snd.ae hae_nu))

private lemma model2_hEqui_both :
    let R0₂ := rotMatrix0 SigmaL₂ v0₂ 1
    (∀ ε > 0, ∃ δ > 0, ∀ θ₁ ∈ ThetaH₂, ∃ env : (Fin 2 → ℝ) → ℝ,
      Measurable env ∧ Integrable (fun ω ↦ env (model2.F 1 ω)) mu2 ∧
      (∫ ω, env (model2.F 1 ω) ∂mu2) < ε ∧
      ∀ᵐ ω ∂mu2, ∀ θ₂ ∈ ThetaH₂, dist θ₂ θ₁ < δ →
        |Real.log (gProj₂ (Hcol₂ θ₂) (∑ k : Fin 2, Hcol₂ θ₂ k * model2.F 1 ω k)) -
          Real.log (gProj₂ (Hcol₂ θ₁) (∑ k : Fin 2, Hcol₂ θ₁ k * model2.F 1 ω k))| ≤
          env (model2.F 1 ω)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ θ₁ ∈ ThetaH₂, ∃ env : (Fin 2 → ℝ) → ℝ,
      Measurable env ∧ Integrable (fun ω ↦ env (model2.F 1 ω)) mu2 ∧
      (∫ ω, env (model2.F 1 ω) ∂mu2) < ε ∧
      ∀ᵐ ω ∂mu2, ∀ θ₂ ∈ ThetaH₂, dist θ₂ θ₁ < δ →
        |Real.log (rotProjDensity gProj₂ R0₂ (Hcol₂ θ₂)
          (∑ k : Fin 2, Hcol₂ θ₂ k * ∑ j : Fin 2, R0₂ k j * model2.F 1 ω j)) -
         Real.log (rotProjDensity gProj₂ R0₂ (Hcol₂ θ₁)
          (∑ k : Fin 2, Hcol₂ θ₁ k * ∑ j : Fin 2, R0₂ k j * model2.F 1 ω j))| ≤
          env (model2.F 1 ω)) := by
  have := isProbabilityMeasure_mu2; obtain ⟨_, _, _, _, _, hjoint⟩ := model2_joint_props
  have hR0_eq : rotMatrix0 SigmaL₂ v0₂ 1 = (3 : ℝ) • 1 := hjoint.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨D₂, hD₂_sub, hD₂_count, hThetaH₂_clos⟩ :=
    IsCompact.exists_countable_dense_subset (isCompact_closedBall (0 : Fin 2 → Fin 1 → ℝ) 4)
  have hD₂_ne : D₂.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ by
    rw [h, closure_empty] at hThetaH₂_clos
    exact Set.notMem_empty 0 (hThetaH₂_clos (Metric.mem_closedBall_self (by norm_num)))
  obtain ⟨d₀, hd₀⟩ := hD₂_ne; have : Countable D₂ := hD₂_count.to_subtype
  let I : ℕ → Type := fun n ↦ {p : D₂ × D₂ // dist p.1.1 p.2.1 < ((n : ℝ) + 1)⁻¹}
  have hI_ne : ∀ n : ℕ, Nonempty (I n) := fun n ↦
    ⟨⟨(⟨d₀, hd₀⟩, ⟨d₀, hd₀⟩), by rw [dist_self]; positivity⟩⟩
  let F₀ : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun h v ↦ Real.log (gProj₂ h (∑ k : Fin 2, h k * v k))
  let osc : ℕ → (Fin 2 → ℝ) → ℝ := fun n v ↦
    if |v 0| < 1 ∧ |v 1| < 1 then ⨆ p : I n, |F₀ (Hcol₂ p.1.1.1) v - F₀ (Hcol₂ p.1.2.1) v| else 0
  let env₀ : (Fin 2 → ℝ) → ℝ := fun v ↦ 10 + 14 * (|Real.log (1 - |v 0|)| + |Real.log (1 - |v 1|)|)
  have hF₀_cont : ∀ v : Fin 2 → ℝ, |v 0| < 1 → |v 1| < 1 →
      Continuous (fun θ ↦ F₀ (Hcol₂ θ) v) := fun v hv0 hv1 ↦ by
    have hdot : Continuous (fun θ ↦ ∑ k : Fin 2, Hcol₂ θ k * v k) := by
      simp_rw [Fin.sum_univ_two]
      exact (((continuous_apply 0).comp continuous_Hcol₂).mul continuous_const).add
        (((continuous_apply 1).comp continuous_Hcol₂).mul continuous_const)
    refine Continuous.log (continuousOn_gProj₂_pair.comp_continuous
      (continuous_Hcol₂.prodMk hdot) fun θ ↦ ⟨vecNorm_Hcol₂ θ, trivial⟩) fun θ ↦ ne_of_gt ?_
    have : 0 < min (1 - |v 0|) (1 - |v 1|) := lt_min (sub_pos.mpr hv0) (sub_pos.mpr hv1)
    have hge : (min (1 - |v 0|) (1 - |v 1|)) ^ 7 / 64 ≤
        gProj₂ (Hcol₂ θ) (∑ k : Fin 2, Hcol₂ θ k * v k) := by
      rw [Fin.sum_univ_two]; exact gProj₂_dot_ge_of_abs_lt_one (vecNorm_Hcol₂ θ) hv0 hv1
    exact lt_of_lt_of_le (by positivity) hge
  have hF₀_meas : ∀ h : Fin 2 → ℝ, vecNorm h = 1 → Measurable (fun v : Fin 2 → ℝ ↦ F₀ h v) :=
    fun h hh ↦ by
      have hdot : Continuous (fun v : Fin 2 → ℝ ↦ ∑ k : Fin 2, h k * v k) := by
        simp_rw [Fin.sum_univ_two]
        exact (continuous_const.mul (continuous_apply 0)).add
          (continuous_const.mul (continuous_apply 1))
      exact Real.measurable_log.comp ((continuousOn_gProj₂_pair.comp_continuous
        (continuous_const.prodMk hdot) fun _ ↦ ⟨hh, trivial⟩).measurable)
  have hosc_meas : ∀ n : ℕ, Measurable (osc n) := fun n ↦
    Measurable.ite ((measurableSet_lt (continuous_abs.measurable.comp (measurable_pi_apply 0))
      measurable_const).inter (measurableSet_lt (continuous_abs.measurable.comp
        (measurable_pi_apply 1)) measurable_const))
      (Measurable.iSup fun _ ↦ continuous_abs.measurable.comp
        ((hF₀_meas _ (vecNorm_Hcol₂ _)).sub (hF₀_meas _ (vecNorm_Hcol₂ _)))) measurable_const
  have hdiff_le : ∀ (θ₁ θ₂ : Fin 2 → Fin 1 → ℝ) (v : Fin 2 → ℝ), |v 0| < 1 → |v 1| < 1 →
      |F₀ (Hcol₂ θ₁) v - F₀ (Hcol₂ θ₂) v| ≤ env₀ v := fun θ₁ θ₂ v hv0 hv1 ↦ by
    have h1 := abs_log_gProj₂_le (vecNorm_Hcol₂ θ₁) hv0 hv1
    have h2 := abs_log_gProj₂_le (vecNorm_Hcol₂ θ₂) hv0 hv1
    exact (abs_sub _ _).trans (by dsimp [env₀, F₀]; linarith)
  have hosc_bdd : ∀ (n : ℕ) (v : Fin 2 → ℝ), |v 0| < 1 → |v 1| < 1 →
      BddAbove (Set.range fun p : I n ↦ |F₀ (Hcol₂ p.1.1.1) v - F₀ (Hcol₂ p.1.2.1) v|) :=
    fun _ v hv0 hv1 ↦ ⟨env₀ v, by rintro _ ⟨p, rfl⟩; exact hdiff_le _ _ v hv0 hv1⟩
  have hosc_bound : ∀ (n : ℕ) (v : Fin 2 → ℝ), 0 ≤ osc n v ∧ osc n v ≤ env₀ v := fun n v ↦ by
    dsimp [osc]; split_ifs with hv
    · obtain ⟨p₀⟩ := hI_ne n
      exact ⟨(abs_nonneg _).trans (le_ciSup (hosc_bdd n v hv.1 hv.2) p₀),
        ciSup_le fun _ ↦ hdiff_le _ _ v hv.1 hv.2⟩
    · exact ⟨le_rfl, by dsimp [env₀]; positivity⟩
  have henv_int : Integrable (fun ω ↦ env₀ (model2.F 1 ω)) mu2 := by
    have hk (k : Fin 2) : Integrable (fun ω ↦ |Real.log (1 - |model2.F 1 ω k|)|) mu2 := by
      have hm_k : Measurable (fun x : ℝ ↦ |Real.log (1 - |x|)|) := continuous_abs.measurable.comp
        (Real.measurable_log.comp (continuous_const.sub continuous_abs).measurable)
      change Integrable ((fun x : ℝ ↦ |Real.log (1 - |x|)|) ∘ fun ω ↦ model2.F 1 ω k) mu2
      rw [← integrable_map_measure hm_k.aestronglyMeasurable (model2_F_meas 1 k).aemeasurable,
        model2_F1_map_coord k]; exact integrable_abs_log_one_sub_abs_nuBump
    exact (integrable_const 10).add (((hk 0).add (hk 1)).const_mul 14)
  have hosc_pt : ∀ v : Fin 2 → ℝ, |v 0| < 1 → |v 1| < 1 →
      Tendsto (fun n ↦ osc n v) atTop (𝓝 0) := fun v hv0 hv1 ↦ by
    rw [Metric.tendsto_nhds]; intro η hη
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_closedBall (0 : Fin 2 → Fin 1 → ℝ) 4).uniformContinuousOn_of_continuous
        (hF₀_cont v hv0 hv1).continuousOn) (η / 2) (half_pos hη)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos; rw [one_div] at hN
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hn_lt : ((n : ℝ) + 1)⁻¹ < δ :=
      (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN
    have hle_half : osc n v ≤ η / 2 := by
      dsimp only [osc]; rw [ite_eq_left_iff.mpr fun hn' ↦ (hn' ⟨hv0, hv1⟩).elim]
      exact ciSup_le fun p ↦ (hδ _ (hD₂_sub p.1.1.2) _ (hD₂_sub p.1.2.2) (p.2.trans hn_lt)).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hosc_bound n v).1]; linarith
  have hosc_lim : Tendsto (fun n ↦ ∫ ω, osc n (model2.F 1 ω) ∂mu2) atTop (𝓝 0) := by
    rw [← integral_zero Omega2 ℝ]
    exact tendsto_integral_of_dominated_convergence (fun ω ↦ env₀ (model2.F 1 ω))
      (fun n ↦ ((hosc_meas n).comp (measurable_pi_iff.mpr (model2_F_meas 1))).aestronglyMeasurable)
      henv_int (fun n ↦ ae_of_all mu2 fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hosc_bound n _).1]; exact (hosc_bound n _).2)
      (model2_F1_ae_abs_lt_one.mono fun ω hω ↦ hosc_pt (model2.F 1 ω) hω.1 hω.2)
  have hmain : ∀ ε > 0, ∃ δ > 0, ∃ env : (Fin 2 → ℝ) → ℝ,
      Measurable env ∧ Integrable (fun ω ↦ env (model2.F 1 ω)) mu2 ∧
      (∫ ω, env (model2.F 1 ω) ∂mu2) < ε ∧
      ∀ᵐ ω ∂mu2, ∀ θ₁ ∈ ThetaH₂, ∀ θ₂ ∈ ThetaH₂, dist θ₂ θ₁ < δ →
        |F₀ (Hcol₂ θ₂) (model2.F 1 ω) - F₀ (Hcol₂ θ₁) (model2.F 1 ω)| ≤ env (model2.F 1 ω) := by
    intro ε hε; obtain ⟨n, hn_lt⟩ := (hosc_lim.eventually (gt_mem_nhds hε)).exists
    let rₙ : ℝ := ((n : ℝ) + 1)⁻¹
    refine ⟨rₙ / 2, by positivity, osc n, hosc_meas n, henv_int.mono'
      ((hosc_meas n).comp (measurable_pi_iff.mpr (model2_F_meas 1))).aestronglyMeasurable
      (ae_of_all mu2 fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hosc_bound n _).1]; exact (hosc_bound n _).2),
      hn_lt, ?_⟩
    filter_upwards [model2_F1_ae_abs_lt_one] with ω ⟨hv0, hv1⟩ θ₁ hθ₁ θ₂ hθ₂ hdist
    obtain ⟨d₁, hd₁_mem, hd₁_lim⟩ := mem_closure_iff_seq_limit.mp (hThetaH₂_clos hθ₁)
    obtain ⟨d₂, hd₂_mem, hd₂_lim⟩ := mem_closure_iff_seq_limit.mp (hThetaH₂_clos hθ₂)
    have hle_ev : ∀ᶠ k in atTop,
        |F₀ (Hcol₂ (d₂ k)) (model2.F 1 ω) - F₀ (Hcol₂ (d₁ k)) (model2.F 1 ω)| ≤
          osc n (model2.F 1 ω) := by
      filter_upwards [(tendsto_iff_dist_tendsto_zero.mp hd₁_lim).eventually
        (gt_mem_nhds (by positivity : 0 < rₙ / 4)),
        (tendsto_iff_dist_tendsto_zero.mp hd₂_lim).eventually
        (gt_mem_nhds (by positivity : 0 < rₙ / 4))] with k hk₁ hk₂
      dsimp only [osc]; rw [ite_eq_left_iff.mpr fun hn' ↦ (hn' ⟨hv0, hv1⟩).elim]
      exact le_ciSup (hosc_bdd n (model2.F 1 ω) hv0 hv1)
        ⟨(⟨d₂ k, hd₂_mem k⟩, ⟨d₁ k, hd₁_mem k⟩), by
          linarith [dist_triangle (d₂ k) θ₂ (d₁ k), dist_triangle θ₂ θ₁ (d₁ k),
            dist_comm θ₁ (d₁ k)]⟩
    exact le_of_tendsto ((((hF₀_cont _ hv0 hv1).continuousAt.tendsto.comp hd₂_lim).sub
      ((hF₀_cont _ hv0 hv1).continuousAt.tendsto.comp hd₁_lim)).abs) hle_ev
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, env, hm, hint, hlt, hae⟩ := hmain ε hε
    exact ⟨δ, hδ, fun θ₁ _ ↦ ⟨env, hm, hint, hlt, hae.mono fun ω hω θ₂ _ hd ↦ hω θ₁ ‹_› θ₂ ‹_› hd⟩⟩
  · obtain ⟨δ, hδ, env, hm, hint, hlt, hae⟩ := hmain ε hε
    refine ⟨δ, hδ, fun θ₁ hθ₁ ↦ ⟨env, hm, hint, hlt, ?_⟩⟩
    filter_upwards [hae, model2_F1_ae_abs_lt_one] with ω hω ⟨hv0, hv1⟩ θ₂ hθ₂ hdist
    let R3 : Matrix (Fin 2) (Fin 2) ℝ := (3 : ℝ) • 1
    have hrot_log (θ : Fin 2 → Fin 1 → ℝ) : Real.log (rotProjDensity gProj₂ R3 (Hcol₂ θ)
        (∑ k : Fin 2, Hcol₂ θ k * ∑ j : Fin 2, R3 k j * model2.F 1 ω j)) =
        Real.log (3⁻¹) + F₀ (Hcol₂ θ) (model2.F 1 ω) := by
      let h := Hcol₂ θ; have hh : vecNorm h = 1 := vecNorm_Hcol₂ θ
      have hRT : R3ᵀ *ᵥ h = fun k ↦ 3 * h k := by
        ext k; simp [R3, Matrix.mulVec, dotProduct, Matrix.one_apply]
      have hr : vecNorm (R3ᵀ *ᵥ h) = 3 := by
        rw [hRT, vecNorm_smul_eq, hh, abs_of_pos (by norm_num : (0 : ℝ) < 3), mul_one]
      have hu : (fun k ↦ (3 : ℝ)⁻¹ * (R3ᵀ *ᵥ h) k) = h := by ext k; rw [hRT]; simp
      have hrow (k : Fin 2) : (∑ j : Fin 2, R3 k j * model2.F 1 ω j) = 3 * model2.F 1 ω k := by
        simp [R3, Matrix.one_apply]
      have hsum : (∑ k : Fin 2, h k * ∑ j : Fin 2, R3 k j * model2.F 1 ω j) =
          3 * ∑ k : Fin 2, h k * model2.F 1 ω k := by
        simp_rw [hrow, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [rotProjDensity_def]; dsimp only
      rw [hr, hu, hsum, show (3 : ℝ)⁻¹ * (3 * ∑ k : Fin 2, h k * model2.F 1 ω k) =
        ∑ k : Fin 2, h k * model2.F 1 ω k by ring]
      have : 0 < min (1 - |model2.F 1 ω 0|) (1 - |model2.F 1 ω 1|) :=
        lt_min (sub_pos.mpr hv0) (sub_pos.mpr hv1)
      have hge : (min (1 - |model2.F 1 ω 0|) (1 - |model2.F 1 ω 1|)) ^ 7 / 64 ≤
          gProj₂ h (∑ k : Fin 2, h k * model2.F 1 ω k) := by
        rw [Fin.sum_univ_two]; exact gProj₂_dot_ge_of_abs_lt_one hh hv0 hv1
      exact Real.log_mul (by norm_num) (lt_of_lt_of_le (by positivity) hge).ne'
    rw [hR0_eq, hrot_log θ₂, hrot_log θ₁, add_sub_add_left_eq_sub]
    exact hω θ₁ hθ₁ θ₂ hθ₂ hdist

/-! ### 3. Joint Non-Vacuity Witnesses for Uniform `Lemma B.6(i)` First Display -/

private lemma tendsto_TSeq_nat : Tendsto TSeq atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by
    rw [TSeq_def]; exact hm.trans (le_trans (by omega : m ≤ m + 2) (Nat.le_self_pow (by omega) _))⟩

private lemma tendsto_NSeq_nat : Tendsto NSeq atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by
    rw [NSeq_def]; exact hm.trans (le_trans (by omega : m ≤ m + 2) (Nat.le_self_pow (by omega) _))⟩

private lemma model2_thetaH₂_nontrivial {thetaStarH : Fin 2 → Fin 1 → ℝ}
    (hstar_rot : sphericalRotMatrix 2 thetaStarH = 1) (hstar_mem : thetaStarH ∈ ThetaH₂) :
    ¬ Subsingleton (Fin 2 → Fin (2 - 1) → ℝ) ∧ ∃ θ₁ ∈ ThetaH₂, ∃ θ₂ ∈ ThetaH₂, θ₁ ≠ θ₂ := by
  have hθ₁ : (0 : Fin 2 → Fin 1 → ℝ) ∈ ThetaH₂ := Metric.mem_closedBall_self (by norm_num)
  have hne : (0 : Fin 2 → Fin 1 → ℝ) ≠ thetaStarH := fun h0 ↦ by
    have h00 : sphericalRotMatrix 2 (0 : Fin 2 → Fin 1 → ℝ) 0 0 = 1 := by rw [h0, hstar_rot]; simp
    simp [sphericalRotMatrix_apply, sphericalUnitVec_def] at h00
  exact ⟨fun _ ↦ hne (Subsingleton.elim _ _), 0, hθ₁, thetaStarH, hstar_mem, hne⟩

/-- Joint nontrivial `K = 2, p = 1` non-vacuity witness for `lemmaB6_part_i_eq1_uniform` on
`model2`, verifying `¬ Subsingleton PH`, distinct `ThetaH` points, `ContinuousOn Hcol ThetaH`,
`IsMarkovianSVineModel`, `Assumption1`–`3`, rates, compactness, `hEqui`, and `TendstoInProb`. -/
theorem lemmaB6_part_i_eq1_uniform_nonvacuous :
    ∃ (Ω PC : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (_ : NormedAddCommGroup PC) (_ : NormedSpace ℝ PC)
      (M : ApproxFactorProcess Ω 2) (SigmaL SigmaF : Matrix (Fin 2) (Fin 2) ℝ)
      (gProj : (Fin 2 → ℝ) → ℝ → ℝ) (deltaEps : ℝ) (S : SVine 2 1)
      (C : VineCopulaFamily (ℤ × Fin 2) S.vine) (T N : ℕ → ℕ) (W : ℝ → ℝ) (b : ℕ → ℝ)
      (v0 : Fin 2 → ℝ) (U0 : Matrix (Fin 2) (Fin 2) ℝ) (ThetaH : Set (Fin 2 → Fin (2 - 1) → ℝ))
      (ThetaC : Set PC) (thetaStar : (Fin 2 → Fin (2 - 1) → ℝ) × PC)
      (G : (Fin 2 → Fin (2 - 1) → ℝ) → Fin 2 → ℝ → ℝ)
      (phi : (Fin 2 → Fin (2 - 1) → ℝ) × PC → ((Fin 2 → Fin (2 - 1) → ℝ) → Fin 2 → ℝ → ℝ) →
        (Fin 2 → Fin 2 → ℝ) → Fin 3 → ℝ)
      (psi : (Fin 2 → Fin (2 - 1) → ℝ) → Fin 3 → ℝ)
      (Hcol : (Fin 2 → Fin (2 - 1) → ℝ) → Fin 2 → ℝ),
      Nontrivial Ω ∧ IsProbabilityMeasure μ ∧ ¬ Subsingleton (Fin 2 → Fin (2 - 1) → ℝ) ∧
      (∃ θ₁ ∈ ThetaH, ∃ θ₂ ∈ ThetaH, θ₁ ≠ θ₂) ∧ IsCompact ThetaH ∧ ContinuousOn Hcol ThetaH ∧
      (∀ θ ∈ ThetaH, vecNorm (Hcol θ) = 1) ∧ (∀ θ k, Hcol θ k = sphericalRotMatrix 2 θ k 0) ∧
      IsMarkovianSVineModel μ 2 1 M.F S C ∧ Assumption1 μ M SigmaL SigmaF gProj deltaEps ∧
      Assumption2 atTop T W b ∧ U0ᵀ * popGramMat SigmaL SigmaF * U0 = limitEigMat v0 ∧
      U0 * U0ᵀ = 1 ∧ U0ᵀ * U0 = 1 ∧ StrictAnti v0 ∧ (∀ i : Fin 2, 0 < v0 i) ∧
      sphericalRotMatrix 2 thetaStar.1 = 1 ∧
      Assumption3 μ M.F (rotMatrix0 SigmaL v0 U0) ThetaH ThetaC thetaStar G phi psi ∧
      IsMuchLess atTop (fun m ↦ (T m : ℝ) ^ (4 / deltaEps + 1)) (fun m ↦ (N m : ℝ)) ∧
      IsMuchLess atTop (fun m ↦ (N m : ℝ)) (fun m ↦ Real.exp ((T m : ℝ) ^ (1 / 5 : ℝ))) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ θ₁ ∈ ThetaH, ∃ env : (Fin 2 → ℝ) → ℝ,
        Measurable env ∧ Integrable (fun ω ↦ env (M.F 1 ω)) μ ∧ (∫ ω, env (M.F 1 ω) ∂μ) < ε ∧
        ∀ᵐ ω ∂μ, ∀ θ₂ ∈ ThetaH, dist θ₂ θ₁ < δ →
          |Real.log (gProj (Hcol θ₂) (∑ k : Fin 2, Hcol θ₂ k * M.F 1 ω k)) -
            Real.log (gProj (Hcol θ₁) (∑ k : Fin 2, Hcol θ₁ k * M.F 1 ω k))| ≤ env (M.F 1 ω)) ∧
      TendstoInProb μ (fun m ω ↦ sSup {d : ℝ | ∃ θ ∈ ThetaH,
        d = |(T m : ℝ)⁻¹ * ∑ t : Fin (T m),
          Real.log (gProj (Hcol θ) (∑ k : Fin 2, Hcol θ k * M.F ((t.1 : ℤ) + 1) ω k)) -
          ∫ ω', Real.log (gProj (Hcol θ) (∑ k : Fin 2, Hcol θ k * M.F 1 ω' k)) ∂μ|})
        atTop (fun _ ↦ 0) := by
  have := isProbabilityMeasure_mu2
  obtain ⟨C, thetaStar, G, phi, psi, hnt, hmv, ha1, ha2, hgr, hu1, hu2, hva, hvp, hsr, ha3,
    hr1, hr2, _⟩ := model2_joint_props
  obtain ⟨hnot_sub, hdist_pt⟩ :=
    model2_thetaH₂_nontrivial hsr (interior_subset ha3.thetaStar_interior).1
  have hequi := model2_hEqui_both.1
  have hlim := lemmaB6_part_i_eq1_uniform mu2 atTop TSeq tendsto_TSeq_nat model2 SigmaL₂ SigmaF₂
    gProj₂ 4 ha1 ThetaH₂ (isCompact_closedBall 0 4) Hcol₂ (fun θ _ ↦ vecNorm_Hcol₂ θ) hequi
  exact ⟨Omega2, ℝ, inferInstance, mu2, isProbabilityMeasure_mu2, inferInstance, inferInstance,
    model2, SigmaL₂, SigmaF₂, gProj₂, 4, svine21, C, TSeq, NSeq, rhoBump, bSeq, v0₂, 1,
    ThetaH₂, Set.Icc (-1) 1, thetaStar, G, phi, psi, Hcol₂, hnt, isProbabilityMeasure_mu2,
    hnot_sub, hdist_pt, isCompact_closedBall 0 4, continuous_Hcol₂.continuousOn,
    fun θ _ ↦ vecNorm_Hcol₂ θ, fun _ _ ↦ rfl, hmv, ha1, ha2, hgr, hu1, hu2, hva, hvp, hsr,
    ha3, hr1, hr2, hequi, hlim⟩

/-- Joint nontrivial `K = 2, p = 1` non-vacuity witness for `lemmaB6_part_i_eq1_uniform_rot` on
`model2` (`R_0 = 3 • 1`), verifying `¬ Subsingleton PH`, distinct `ThetaH` points,
`IsMarkovianSVineModel`, `Assumption1`–`3`, rates, compactness, `hEqui`, and `TendstoInProb`. -/
theorem lemmaB6_part_i_eq1_uniform_rot_nonvacuous :
    ∃ (Ω PC : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (_ : NormedAddCommGroup PC) (_ : NormedSpace ℝ PC)
      (M : ApproxFactorProcess Ω 2) (SigmaL SigmaF : Matrix (Fin 2) (Fin 2) ℝ)
      (gProj : (Fin 2 → ℝ) → ℝ → ℝ) (deltaEps : ℝ) (S : SVine 2 1)
      (C : VineCopulaFamily (ℤ × Fin 2) S.vine) (T N : ℕ → ℕ) (W : ℝ → ℝ) (b : ℕ → ℝ)
      (v0 : Fin 2 → ℝ) (U0 : Matrix (Fin 2) (Fin 2) ℝ) (ThetaH : Set (Fin 2 → Fin (2 - 1) → ℝ))
      (ThetaC : Set PC) (thetaStar : (Fin 2 → Fin (2 - 1) → ℝ) × PC)
      (G : (Fin 2 → Fin (2 - 1) → ℝ) → Fin 2 → ℝ → ℝ)
      (phi : (Fin 2 → Fin (2 - 1) → ℝ) × PC → ((Fin 2 → Fin (2 - 1) → ℝ) → Fin 2 → ℝ → ℝ) →
        (Fin 2 → Fin 2 → ℝ) → Fin 3 → ℝ)
      (psi : (Fin 2 → Fin (2 - 1) → ℝ) → Fin 3 → ℝ)
      (Hcol : (Fin 2 → Fin (2 - 1) → ℝ) → Fin 2 → ℝ),
      Nontrivial Ω ∧ IsProbabilityMeasure μ ∧ ¬ Subsingleton (Fin 2 → Fin (2 - 1) → ℝ) ∧
      (∃ θ₁ ∈ ThetaH, ∃ θ₂ ∈ ThetaH, θ₁ ≠ θ₂) ∧ IsCompact ThetaH ∧ ContinuousOn Hcol ThetaH ∧
      (∀ θ ∈ ThetaH, vecNorm (Hcol θ) = 1) ∧ (∀ θ k, Hcol θ k = sphericalRotMatrix 2 θ k 0) ∧
      IsMarkovianSVineModel μ 2 1 M.F S C ∧ Assumption1 μ M SigmaL SigmaF gProj deltaEps ∧
      Assumption2 atTop T W b ∧ U0ᵀ * popGramMat SigmaL SigmaF * U0 = limitEigMat v0 ∧
      U0 * U0ᵀ = 1 ∧ U0ᵀ * U0 = 1 ∧ IsUnit (rotMatrix0 SigmaL v0 U0).det ∧
      StrictAnti v0 ∧ (∀ i : Fin 2, 0 < v0 i) ∧ sphericalRotMatrix 2 thetaStar.1 = 1 ∧
      Assumption3 μ M.F (rotMatrix0 SigmaL v0 U0) ThetaH ThetaC thetaStar G phi psi ∧
      IsMuchLess atTop (fun m ↦ (T m : ℝ) ^ (4 / deltaEps + 1)) (fun m ↦ (N m : ℝ)) ∧
      IsMuchLess atTop (fun m ↦ (N m : ℝ)) (fun m ↦ Real.exp ((T m : ℝ) ^ (1 / 5 : ℝ))) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ θ₁ ∈ ThetaH, ∃ env : (Fin 2 → ℝ) → ℝ,
        Measurable env ∧ Integrable (fun ω ↦ env (M.F 1 ω)) μ ∧ (∫ ω, env (M.F 1 ω) ∂μ) < ε ∧
        ∀ᵐ ω ∂μ, ∀ θ₂ ∈ ThetaH, dist θ₂ θ₁ < δ →
          |Real.log (rotProjDensity gProj (rotMatrix0 SigmaL v0 U0) (Hcol θ₂)
            (∑ k : Fin 2, Hcol θ₂ k * ∑ j : Fin 2, rotMatrix0 SigmaL v0 U0 k j * M.F 1 ω j)) -
           Real.log (rotProjDensity gProj (rotMatrix0 SigmaL v0 U0) (Hcol θ₁)
            (∑ k : Fin 2, Hcol θ₁ k * ∑ j : Fin 2, rotMatrix0 SigmaL v0 U0 k j * M.F 1 ω j))| ≤
            env (M.F 1 ω)) ∧
      TendstoInProb μ (fun m ω ↦ sSup {d : ℝ | ∃ θ ∈ ThetaH,
        d = |(T m : ℝ)⁻¹ * ∑ t : Fin (T m),
          Real.log (rotProjDensity gProj (rotMatrix0 SigmaL v0 U0) (Hcol θ)
            (∑ k : Fin 2, Hcol θ k * ∑ j : Fin 2,
              rotMatrix0 SigmaL v0 U0 k j * M.F ((t.1 : ℤ) + 1) ω j)) -
          ∫ ω', Real.log (rotProjDensity gProj (rotMatrix0 SigmaL v0 U0) (Hcol θ)
            (∑ k : Fin 2, Hcol θ k * ∑ j : Fin 2,
              rotMatrix0 SigmaL v0 U0 k j * M.F 1 ω' j)) ∂μ|})
        atTop (fun _ ↦ 0) := by
  have := isProbabilityMeasure_mu2
  obtain ⟨C, thetaStar, G, phi, psi, hnt, hmv, ha1, ha2, hgr, hu1, hu2, hva, hvp, hsr, ha3,
    hr1, hr2, hr0⟩ := model2_joint_props
  obtain ⟨hnot_sub, hdist_pt⟩ :=
    model2_thetaH₂_nontrivial hsr (interior_subset ha3.thetaStar_interior).1
  have hR0_unit : IsUnit (rotMatrix0 SigmaL₂ v0₂ 1).det := by
    rw [hr0, isUnit_iff_ne_zero, Matrix.det_smul, Matrix.det_one, Fintype.card_fin]; norm_num
  have hequi := model2_hEqui_both.2
  have hlim := lemmaB6_part_i_eq1_uniform_rot mu2 atTop TSeq tendsto_TSeq_nat model2 SigmaL₂
    SigmaF₂ gProj₂ 4 ha1 (rotMatrix0 SigmaL₂ v0₂ 1) hR0_unit ThetaH₂
    (isCompact_closedBall 0 4) Hcol₂ (fun θ _ ↦ vecNorm_Hcol₂ θ) hequi
  exact ⟨Omega2, ℝ, inferInstance, mu2, isProbabilityMeasure_mu2, inferInstance, inferInstance,
    model2, SigmaL₂, SigmaF₂, gProj₂, 4, svine21, C, TSeq, NSeq, rhoBump, bSeq, v0₂, 1,
    ThetaH₂, Set.Icc (-1) 1, thetaStar, G, phi, psi, Hcol₂, hnt, isProbabilityMeasure_mu2,
    hnot_sub, hdist_pt, isCompact_closedBall 0 4, continuous_Hcol₂.continuousOn,
    fun θ _ ↦ vecNorm_Hcol₂ θ, fun _ _ ↦ rfl, hmv, ha1, ha2, hgr, hu1, hu2, hR0_unit, hva,
    hvp, hsr, ha3, hr1, hr2, hequi, hlim⟩

/-! ### 4. General PCA Factor Existence and `K = 2` Repaired Theorem 4.1 Non-Vacuity -/

/-- Existence of sign-normalized PCA factor matrices `IsPCAFactors X hKT Fhat` for any `K ≤ T`. -/
theorem exists_isPCAFactors_of_le {T N K : ℕ} (hKT : K ≤ T) (X : Matrix (Fin T) (Fin N) ℝ) :
    ∃ Fhat : Matrix (Fin T) (Fin K) ℝ, IsPCAFactors X hKT Fhat := by
  by_cases hK : K = 0
  · subst hK; refine ⟨Matrix.of fun _ k ↦ k.elim0, ?_⟩
    rw [isPCAFactors_def, isRawPCAFactors_def]
    exact ⟨⟨by ext _ k; exact k.elim0, by ext i; exact i.elim0⟩, fun k ↦ k.elim0⟩
  have hT_pos : 0 < T := lt_of_lt_of_le (Nat.pos_of_ne_zero hK) hKT
  let Ahat : Matrix (Fin T) (Fin T) ℝ := pcaSampleGram X
  have hAhat : Ahat.IsHermitian := isHermitian_pcaSampleGram X
  let jIdx : Fin K → Fin T := fun k ↦ Fintype.equivOfCardEq
    (Fintype.card_fin (Fintype.card (Fin T)))
    (finCongr (Fintype.card_fin T).symm (Fin.castLE hKT k))
  have hj_inj : Function.Injective jIdx := (Fintype.equivOfCardEq _).injective.comp
    ((finCongr _).injective.comp fun _ _ h ↦ Fin.ext (Fin.mk.inj h))
  let v : Fin K → EuclideanSpace ℝ (Fin T) := fun k ↦ hAhat.eigenvectorBasis (jIdx k)
  let nz : Fin K → Finset (Fin T) := fun k ↦ Finset.univ.filter fun t : Fin T ↦ v k t ≠ 0
  have hnz : ∀ k : Fin K, (nz k).Nonempty := fun k ↦ by
    by_contra hne; have hn : ‖v k‖ = 1 := hAhat.eigenvectorBasis.orthonormal.1 (jIdx k)
    rw [show v k = 0 from PiLp.ext fun t ↦ by
      by_contra ht; exact hne ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩, norm_zero]
      at hn; norm_num at hn
  let t0 : Fin K → Fin T := fun k ↦ (nz k).min' (hnz k)
  have ht0_ne : ∀ k : Fin K, v k (t0 k) ≠ 0 := fun k ↦
    (Finset.mem_filter.mp ((nz k).min'_mem (hnz k))).2
  let s : Fin K → ℝ := fun k ↦ if 0 < v k (t0 k) then 1 else -1
  have hs_sq : ∀ k : Fin K, s k ^ 2 = 1 := fun k ↦ by dsimp [s]; split_ifs <;> norm_num
  have hs_pos : ∀ k : Fin K, 0 < s k * v k (t0 k) := fun k ↦ by
    dsimp [s]; split_ifs with h
    · simpa using h
    · linarith [lt_of_le_of_ne (not_lt.mp h) (ht0_ne k)]
  let Fhat : Matrix (Fin T) (Fin K) ℝ := Matrix.of fun t k ↦ Real.sqrt T * (s k * v k t)
  refine ⟨Fhat, ?_⟩; rw [isPCAFactors_def, isRawPCAFactors_def]; refine ⟨⟨?_, ?_⟩, fun k ↦ ?_⟩
  · ext t k
    have heig : hAhat.eigenvalues (jIdx k) = sampleGramEig X (Fin.castLE hKT k) := by
      dsimp [jIdx]; rw [sampleGramEig_def, hAhat.eigenvalues_apply_equivOfCardEq]
    have hmul := congrFun (hAhat.mulVec_eigenvectorBasis (jIdx k)) t
    simp only [Pi.smul_apply, smul_eq_mul, heig] at hmul; rw [Matrix.mul_apply, Matrix.mul_apply]
    have hlhs : (∑ x : Fin T, Ahat t x * Fhat x k) =
        (Real.sqrt T * s k) * (Ahat *ᵥ (v k).ofLp) t := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [Fhat]; ring
    have hrhs : (∑ l : Fin K, Fhat t l * pcaEigMat X K hKT l k) =
        Fhat t k * sampleGramEig X (Fin.castLE hKT k) := by
      rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [pcaEigMat_def, hlk])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]; simp [pcaEigMat_def]
    change (∑ x : Fin T, Ahat t x * Fhat x k) = ∑ l : Fin K, Fhat t l * pcaEigMat X K hKT l k
    rw [hlhs, hmul, hrhs]; dsimp [Fhat]; ring
  · ext i j; rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hv_dot : (∑ t : Fin T, v i t * v j t) = if i = j then 1 else 0 := by
      have hinner := (orthonormal_iff_ite.mp hAhat.eigenvectorBasis.orthonormal) (jIdx i) (jIdx j)
      change inner ℝ (v i) (v j) = _ at hinner
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hinner
      rw [show (∑ t : Fin T, v i t * v j t) = ∑ t : Fin T, (v j).ofLp t * star (v i).ofLp t from
        Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm], hinner]; simp [hj_inj.eq_iff]
    have hsum : ∑ t : Fin T, Fhatᵀ i t * Fhat t j =
        (Real.sqrt T) ^ 2 * (s i * s j) * ∑ t : Fin T, v i t * v j t := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by
        simp only [Matrix.transpose_apply, Fhat, Matrix.of_apply]; ring
    rw [hsum, hv_dot, Real.sq_sqrt (Nat.cast_nonneg T)]; split_ifs with hij
    · subst hij; rw [← sq, hs_sq i, mul_one]
    · simp
  · rw [isFirstNonzeroPos_def]; intro t ht_zero ht_ne
    have hle : t0 k ≤ t := (nz k).min'_le t (Finset.mem_filter.mpr ⟨Finset.mem_univ t,
      fun hz ↦ ht_ne (by dsimp [Fhat]; rw [hz, mul_zero, mul_zero])⟩)
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT_pos)) (hs_pos k)
    · linarith [mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT_pos)) (hs_pos k),
        show Real.sqrt T * (s k * v k (t0 k)) = 0 from ht_zero (t0 k) hlt]

/-- Joint `K = 2, p = 1` non-vacuity witness for `prop1_eq4_3_repaired`, `prop1_eq4_4_repaired`,
and `thm4_1_eq4_6_repaired` on `model2` under standard Lean axioms. -/
theorem thm4_1_eq4_6_repaired_k2_nonvacuous :
    ∃ (Ω PC : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (_ : NormedAddCommGroup PC) (_ : NormedSpace ℝ PC)
      (M : ApproxFactorProcess Ω 2) (SigmaL SigmaF : Matrix (Fin 2) (Fin 2) ℝ)
      (gProj : (Fin 2 → ℝ) → ℝ → ℝ) (deltaEps : ℝ) (S : SVine 2 1)
      (C : VineCopulaFamily (ℤ × Fin 2) S.vine) (T N : ℕ → ℕ) (W : ℝ → ℝ) (b : ℕ → ℝ)
      (v0 : Fin 2 → ℝ) (U0 : Matrix (Fin 2) (Fin 2) ℝ) (ThetaH : Set (Fin 2 → Fin (2 - 1) → ℝ))
      (ThetaC : Set PC) (thetaStar : (Fin 2 → Fin (2 - 1) → ℝ) × PC)
      (G : (Fin 2 → Fin (2 - 1) → ℝ) → Fin 2 → ℝ → ℝ)
      (phi : (Fin 2 → Fin (2 - 1) → ℝ) × PC → ((Fin 2 → Fin (2 - 1) → ℝ) → Fin 2 → ℝ → ℝ) →
        (Fin 2 → Fin 2 → ℝ) → Fin 3 → ℝ)
      (psi : (Fin 2 → Fin (2 - 1) → ℝ) → Fin 3 → ℝ)
      (Fhat : ∀ m, Ω → Matrix (Fin (T m)) (Fin 2) ℝ),
      Nontrivial Ω ∧ IsProbabilityMeasure μ ∧ IsMarkovianSVineModel μ 2 1 M.F S C ∧
      Assumption1 μ M SigmaL SigmaF gProj deltaEps ∧ Assumption2 atTop T W b ∧
      U0ᵀ * popGramMat SigmaL SigmaF * U0 = limitEigMat v0 ∧ U0 * U0ᵀ = 1 ∧ U0ᵀ * U0 = 1 ∧
      StrictAnti v0 ∧ (∀ i : Fin 2, 0 < v0 i) ∧ sphericalRotMatrix 2 thetaStar.1 = 1 ∧
      Assumption3 μ M.F (rotMatrix0 SigmaL v0 U0) ThetaH ThetaC thetaStar G phi psi ∧
      (∀ t : ℤ, ∀ k : Fin 2, ∫ ω, M.F t ω k ∂μ = 0) ∧ Tendsto T atTop atTop ∧
        Tendsto N atTop atTop ∧
      IsMuchLess atTop (fun m ↦ (T m : ℝ) ^ (4 / deltaEps + 1)) (fun m ↦ (N m : ℝ)) ∧
      IsMuchLess atTop (fun m ↦ (N m : ℝ)) (fun m ↦ Real.exp ((T m : ℝ) ^ (1 / 5 : ℝ))) ∧
      (∀ᶠ m in atTop, ∃ hKT : 2 ≤ T m, ∀ ω, IsPCAFactors (M.obs (N m) (T m) ω) hKT (Fhat m ω)) ∧
      (∃ SNT : ℕ → Ω → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ m ω, ∃ s : Fin 2 → ℝ, (∀ k, s k = 1 ∨ s k = -1) ∧ SNT m ω = Matrix.diagonal s) ∧
        IsBigOProb μ atTop
          (fun m ω ↦ if hKT : 2 ≤ T m then
            Matrix.spectralNorm (rotMatrixNT (M.obs (N m) (T m) ω) hKT (Fhat m ω)
              (M.factorMat (T m) ω) M.loadings - SNT m ω * rotMatrix0 SigmaL v0 U0) else 0)
          (fun m ↦ (T m : ℝ) ^ (-(1 / 2 : ℝ)) +
            (T m : ℝ) ^ (2 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ)))) ∧
      (∃ SNT : ℕ → Ω → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ m ω, ∃ s : Fin 2 → ℝ, (∀ k, s k = 1 ∨ s k = -1) ∧ SNT m ω = Matrix.diagonal s) ∧
        IsBigOProb μ atTop
          (fun m ω ↦ if _hKT : 2 ≤ T m then
            (Finset.univ : Finset (Fin (T m))).fold max 0 fun t ↦ vecNorm (fun k ↦ Fhat m ω t k -
              ∑ j : Fin 2, (SNT m ω * rotMatrix0 SigmaL v0 U0) k j * M.F ((t.1 : ℤ) + 1) ω j)
            else 0)
          (fun m ↦ Real.sqrt (Real.log (T m : ℝ)) * ((T m : ℝ) ^ (-(1 / 2 : ℝ)) +
            (T m : ℝ) ^ (2 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ))))) ∧
      (∃ SNT : ℕ → Ω → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ m ω, ∃ s : Fin 2 → ℝ, (∀ k, s k = 1 ∨ s k = -1) ∧ SNT m ω = Matrix.diagonal s) ∧
        TendstoInProb μ (fun m ω ↦ sSup {d : ℝ | ∃ (h : Fin 2 → ℝ) (x : ℝ), vecNorm h = 1 ∧
          d = |hatG h (Fhat m ω) x -
            projCdf μ M (rotMatrix0 SigmaL v0 U0) ((SNT m ω)ᵀ *ᵥ h) x|})
          atTop (fun _ ↦ 0)) := by
  have := isProbabilityMeasure_mu2
  obtain ⟨C, thetaStar, G, phi, psi, hnt, hmv, ha1, ha2, hgr, hu1, hu2, hva, hvp, hsr, ha3,
    hr1, hr2, _⟩ := model2_joint_props
  have hT2 : ∀ m : ℕ, 2 ≤ TSeq m := fun m ↦ by
    rw [TSeq_def]; exact le_trans (by norm_num : 2 ≤ 2 ^ 5) (Nat.pow_le_pow_left (by omega) 5)
  let Fhat : ∀ m, Omega2 → Matrix (Fin (TSeq m)) (Fin 2) ℝ := fun m ω ↦
    Classical.choose (exists_isPCAFactors_of_le (hT2 m) (model2.obs (NSeq m) (TSeq m) ω))
  have hFhat : ∀ᶠ m in atTop,
      ∃ hKT : 2 ≤ TSeq m, ∀ ω, IsPCAFactors (model2.obs (NSeq m) (TSeq m) ω) hKT (Fhat m ω) :=
    Eventually.of_forall fun m ↦ ⟨hT2 m, fun ω ↦
      Classical.choose_spec (exists_isPCAFactors_of_le (hT2 m) (model2.obs (NSeq m) (TSeq m) ω))⟩
  have hRate1 : IsMuchLess atTop (fun m ↦ (TSeq m : ℝ) ^ (4 / (4 : ℝ))) (fun m ↦ (NSeq m : ℝ)) := by
    rw [isMuchLess_iff] at hr1 ⊢; have hev := (tendsto_TSeq_nat.eventually_ge_atTop 1).and hr1.1
    exact ⟨hev.mono fun _ ⟨hmT, _, hN⟩ ↦ ⟨Real.rpow_pos_of_pos (by exact_mod_cast hmT) _, hN⟩,
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr1.2
        (hev.mono fun _ ⟨_, _, hN⟩ ↦ div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hN.le)
        (hev.mono fun _ ⟨hmT, _, hN⟩ ↦ div_le_div_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hmT) (by linarith)) hN.le)⟩
  have hp43 := prop1_eq4_3_repaired mu2 atTop TSeq NSeq tendsto_TSeq_nat tendsto_NSeq_nat model2
    SigmaL₂ SigmaF₂ gProj₂ 4 ha1 model2_F_mean hRate1 v0₂ 1 hu2 hva.antitone hgr Fhat hFhat
  have hp44 := prop1_eq4_4_repaired mu2 atTop TSeq NSeq tendsto_TSeq_nat tendsto_NSeq_nat model2
    SigmaL₂ SigmaF₂ gProj₂ 4 ha1 model2_F_mean hRate1 v0₂ 1 hu2 hva.antitone hgr Fhat hFhat
  have ht46 := thm4_1_eq4_6_repaired mu2 atTop TSeq NSeq tendsto_TSeq_nat tendsto_NSeq_nat model2
    SigmaL₂ SigmaF₂ gProj₂ 4 ha1 model2_F_mean hr1 v0₂ 1 hu2 hva.antitone hgr Fhat hFhat
  exact ⟨Omega2, ℝ, inferInstance, mu2, isProbabilityMeasure_mu2, inferInstance, inferInstance,
    model2, SigmaL₂, SigmaF₂, gProj₂, 4, svine21, C, TSeq, NSeq, rhoBump, bSeq, v0₂, 1,
    ThetaH₂, Set.Icc (-1) 1, thetaStar, G, phi, psi, Fhat, hnt, isProbabilityMeasure_mu2, hmv,
    ha1, ha2, hgr, hu1, hu2, hva, hvp, hsr, ha3, model2_F_mean, tendsto_TSeq_nat,
    tendsto_NSeq_nat, hr1, hr2, hFhat, hp43, hp44, ht46⟩

end Papers.arxiv_2508_11619

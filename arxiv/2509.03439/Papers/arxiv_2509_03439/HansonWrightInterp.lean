module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunfan Zhao, "Concentration Inequalities
   for Sub-Weibull Random Tensors", arXiv:2509.03439 (v2), https://arxiv.org/abs/2509.03439.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_03439.Basic

import Papers.arxiv_2509_03439.HansonWrightBase
import Papers.arxiv_2509_03439.HansonWrightInterpPrep
import Papers.arxiv_2509_03439.HansonWrightInterpTrunc
import Papers.arxiv_2509_03439.HansonWrightInterpMoments
import PaperLib.Probability.Moments.SubGaussianMoments
import PaperLib.Probability.Moments.SubWeibullMomentsExt
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Moments.Basic

/-!
# Sub-Weibull Hanson–Wright Inequality for the Interpolation Regime (`1 < α < 2`)

This module formalizes the `1 < α < 2` interpolation regime of Theorem 3.1 (`thm:3.1`,
`main.tex:178-183`) of *Concentration Inequalities for Sub-Weibull Random Tensors*
(`arXiv:2509.03439v2`): truncation-based `2^k`-moment induction for symmetric bilinear forms,
symmetrization for centered unit-scale $\psi_\alpha$ random variables, and the off-diagonal and
full Hanson–Wright tail bounds.

## Main definitions

* `interpOffDiagMomentConst`: explicit constant in the decoupled `2^k`-moment bound (`1 < α < 2`).

## Main results

* `hanson_wright_offDiag_moments_interp`: uniform `2^k`-moment bound for decoupled bilinear
  sub-Weibull forms (`1 < α < 2`).
* `hanson_wright_offDiag_tail_interp`: off-diagonal Hanson–Wright tail for `1 < α < 2`.
* `hanson_wright_interp`: full Hanson–Wright inequality for `1 < α < 2` (`thm:3.1`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Matrix.Norms.L2Operator Matrix Topology

namespace Papers.arxiv_2509_03439

/-! ### 3. Symmetrization and Main Hanson–Wright Bounds (`1 < α < 2`) -/

section SymmetrizationAndMain

private lemma psiOrlicz_mid_le {α : ℝ} (hα1 : 1 ≤ α) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    psiOrlicz α ((a + b) / 2) ≤ (psiOrlicz α a + psiOrlicz α b) / 2 := by
  have h1 : ((a + b) / 2) ^ α ≤ (a ^ α + b ^ α) / 2 := by
    have hc := (convexOn_rpow hα1).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, one_div] at hc
    simpa only [← div_eq_inv_mul, add_div] using hc
  have h2 : Real.exp ((a ^ α + b ^ α) / 2) ≤ (Real.exp (a ^ α) + Real.exp (b ^ α)) / 2 := by
    have hmul : Real.exp ((a ^ α + b ^ α) / 2) =
        Real.exp (a ^ α / 2) * Real.exp (b ^ α / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsq1 : Real.exp (a ^ α / 2) ^ 2 = Real.exp (a ^ α) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hsq2 : Real.exp (b ^ α / 2) ^ 2 = Real.exp (b ^ α) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    nlinarith [sq_nonneg (Real.exp (a ^ α / 2) - Real.exp (b ^ α / 2))]
  simp only [psiOrlicz_def]
  linarith [(Real.exp_le_exp.mpr h1).trans h2]

private lemma symm_pair_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℝ} (hind : iIndepFun X μ)
    (hXm : ∀ i, AEStronglyMeasurable (X i) μ) :
    iIndepFun (fun i (p : Ω × Ω) ↦ (1 / 2 : ℝ) * (X i p.1 - X i p.2)) (μ.prod μ) := by
  let X' : Fin n → Ω → ℝ := fun i ↦ (hXm i).mk (X i)
  have hX'm (i : Fin n) : Measurable (X' i) := (hXm i).stronglyMeasurable_mk.measurable
  have hXeq (i : Fin n) : X i =ᵐ[μ] X' i := (hXm i).ae_eq_mk
  have hind' : iIndepFun X' μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have hae : (⋂ i ∈ S, X' i ⁻¹' sets i : Set Ω) =ᵐ[μ] (⋂ i ∈ S, X i ⁻¹' sets i : Set Ω) := by
      have hall : ∀ᵐ ω ∂μ, ∀ i ∈ S, X i ω = X' i ω :=
        (ae_ball_iff S.countable_toSet).mpr fun i _ ↦ hXeq i
      exact hall.mono fun ω hω ↦ by simp only [Set.mem_iInter, Set.mem_preimage]; grind
    rw [measure_congr hae, hind.measure_inter_preimage_eq_mul S hsets]
    refine Finset.prod_congr rfl fun i _ ↦ measure_congr ((hXeq i).symm.mono fun ω hω ↦ by
      simp only [Set.mem_preimage, hω])
  let W : Fin n → Ω × Ω → ℝ := fun i p ↦ (1 / 2 : ℝ) * (X' i p.1 - X' i p.2)
  have hWm (i : Fin n) : Measurable (W i) :=
    measurable_const.mul ((hX'm i).comp measurable_fst |>.sub ((hX'm i).comp measurable_snd))
  have hindW : iIndepFun W (μ.prod μ) := by
    classical
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    let g (i : Fin n) (x : ℝ) : ℝ≥0∞ :=
      if i ∈ S then ∫⁻ ω₂, (sets i).indicator 1 ((1 / 2 : ℝ) * (x - X' i ω₂)) ∂μ else 1
    have hg_m (i : Fin n) : Measurable (g i) := by
      by_cases hi : i ∈ S
      · simp only [g, hi, ↓reduceIte]
        have hm_pair : Measurable (fun q : ℝ × Ω ↦
            (sets i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((1 / 2 : ℝ) * (q.1 - X' i q.2))) :=
          (measurable_one.indicator (hsets i hi)).comp
            (measurable_const.mul (measurable_fst.sub ((hX'm i).comp measurable_snd)))
        exact hm_pair.lintegral_prod_right'
      · simp [g, hi]
    have hg_le1 (i : Fin n) (x : ℝ) : g i x ≤ 1 := by
      by_cases hi : i ∈ S
      · simp only [g, hi, ↓reduceIte]
        calc ∫⁻ ω₂, (sets i).indicator 1 ((1 / 2 : ℝ) * (x - X' i ω₂)) ∂μ
            ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂μ := lintegral_mono fun ω₂ ↦ by
              rw [Set.indicator_apply]; split_ifs <;> norm_num
          _ = 1 := by simp
      · simp [g, hi]
    have hg_eval {i : Fin n} (hi : i ∈ S) (x : ℝ) :
        g i x = μ (X' i ⁻¹' ((fun y ↦ (1 / 2 : ℝ) * (x - y)) ⁻¹' sets i)) := by
      simp only [g, hi, ↓reduceIte]
      have hm_set : MeasurableSet (X' i ⁻¹' ((fun y ↦ (1 / 2 : ℝ) * (x - y)) ⁻¹' sets i)) :=
        ((hsets i hi).preimage (measurable_const.mul (measurable_const.sub measurable_id))).preimage
          (hX'm i)
      rw [← lintegral_indicator_one hm_set]
      refine lintegral_congr fun ω₂ ↦ ?_
      simp only [Set.indicator_apply, Set.mem_preimage, one_div, Pi.one_apply]
    have hsec (ω₁ : Ω) :
        μ (Prod.mk ω₁ ⁻¹' ⋂ i ∈ S, W i ⁻¹' sets i) = ∏ i ∈ S, g i (X' i ω₁) := by
      have hset_eq : Prod.mk ω₁ ⁻¹' ⋂ i ∈ S, W i ⁻¹' sets i =
          ⋂ i ∈ S, X' i ⁻¹' ((fun y ↦ (1 / 2 : ℝ) * (X' i ω₁ - y)) ⁻¹' sets i) := by
        ext ω₂; simp [W]
      rw [hset_eq]
      have hmul := hind'.measure_inter_preimage_eq_mul S
        (sets := fun i ↦ (fun y ↦ (1 / 2 : ℝ) * (X' i ω₁ - y)) ⁻¹' sets i)
        fun i hi ↦ (hsets i hi).preimage (measurable_const.mul (measurable_const.sub measurable_id))
      exact hmul.trans (Finset.prod_congr rfl fun i hi ↦ (hg_eval hi (X' i ω₁)).symm)
    have hprod_aux (T : Finset (Fin n)) :
        ∫⁻ ω₁, ∏ i ∈ T, g i (X' i ω₁) ∂μ = ∏ i ∈ T, ∫⁻ ω₁, g i (X' i ω₁) ∂μ := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        have hind_as : IndepFun (fun ω₁ ↦ (g a (X' a ω₁)).toReal)
            (fun ω₁ ↦ (∏ i ∈ s, g i (X' i ω₁)).toReal) μ := by
          have hind_f := hind'.indepFun_finset₀ ({a} : Finset (Fin n)) s
            (by simp [ha]) (fun i ↦ (hX'm i).aemeasurable)
          let φ₁ (v : ({a} : Finset (Fin n)) → ℝ) : ℝ :=
            (g a (v ⟨a, Finset.mem_singleton_self a⟩)).toReal
          let φ₂ (v : s → ℝ) : ℝ := (∏ i : s, g i.1 (v i)).toReal
          have hφ₁ : Measurable φ₁ :=
            ((hg_m a).comp (measurable_pi_apply _)).ennreal_toReal
          have hφ₂ : Measurable φ₂ :=
            (Finset.measurable_prod Finset.univ fun i _ ↦
              (hg_m i.1).comp (measurable_pi_apply i)).ennreal_toReal
          have hcomp := hind_f.comp hφ₁ hφ₂
          have h_eq : (fun ω₁ ↦ φ₂ (fun i : s ↦ X' i.1 ω₁)) =
              fun ω₁ ↦ (∏ i ∈ s, g i (X' i ω₁)).toReal := by
            ext ω₁; dsimp [φ₂]
            exact congrArg ENNReal.toReal (Finset.prod_coe_sort s fun i ↦ g i (X' i ω₁))
          rw [Function.comp_def, Function.comp_def] at hcomp
          rw [h_eq] at hcomp
          exact hcomp
        have hI1 : Integrable (fun ω₁ ↦ (g a (X' a ω₁)).toReal) μ :=
          Integrable.of_mem_Icc 0 1 (((hg_m a).comp (hX'm a)).ennreal_toReal.aemeasurable)
            (.of_forall fun ω₁ ↦ ⟨ENNReal.toReal_nonneg,
              ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hg_le1 a (X' a ω₁))⟩)
        have hI2 : Integrable (fun ω₁ ↦ (∏ i ∈ s, g i (X' i ω₁)).toReal) μ :=
          Integrable.of_mem_Icc 0 1
            ((Finset.measurable_prod s fun i _ ↦
              (hg_m i).comp (hX'm i)).ennreal_toReal.aemeasurable)
            (.of_forall fun ω₁ ↦ ⟨ENNReal.toReal_nonneg,
              ENNReal.toReal_le_of_le_ofReal zero_le_one (by
                have hp : ∏ i ∈ s, g i (X' i ω₁) ≤ 1 :=
                  Finset.prod_le_one fun i _ ↦ hg_le1 i (X' i ω₁)
                simpa using hp)⟩)
        have hI12 : Integrable (fun ω₁ ↦
            (g a (X' a ω₁)).toReal * (∏ i ∈ s, g i (X' i ω₁)).toReal) μ :=
          Integrable.of_mem_Icc 0 1
            ((((hg_m a).comp (hX'm a)).ennreal_toReal.mul
              (Finset.measurable_prod s fun i _ ↦
                (hg_m i).comp (hX'm i)).ennreal_toReal).aemeasurable)
            (.of_forall fun ω₁ ↦ by
              have h1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
                (by simpa using hg_le1 a (X' a ω₁))
              have hp : ∏ i ∈ s, g i (X' i ω₁) ≤ 1 :=
                Finset.prod_le_one fun i _ ↦ hg_le1 i (X' i ω₁)
              have h2 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hp)
              exact ⟨mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
                (mul_le_mul h1 h2 ENNReal.toReal_nonneg zero_le_one).trans_eq (one_mul 1)⟩)
        have hmul_eq := hind_as.integral_fun_mul_eq_mul_integral hI1.aestronglyMeasurable
          hI2.aestronglyMeasurable
        have hL_eq : ENNReal.ofReal (∫ ω₁, (g a (X' a ω₁)).toReal *
            (∏ i ∈ s, g i (X' i ω₁)).toReal ∂μ) =
            ∫⁻ ω₁, g a (X' a ω₁) * ∏ i ∈ s, g i (X' i ω₁) ∂μ := by
          rw [ofReal_integral_eq_lintegral_ofReal hI12
            (.of_forall fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
          refine lintegral_congr fun ω₁ ↦ ?_
          rw [← ENNReal.toReal_mul, ENNReal.ofReal_toReal]
          exact ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (hg_le1 a _))
            (ne_top_of_le_ne_top ENNReal.one_ne_top (Finset.prod_le_one fun i _ ↦ hg_le1 i _))
        have hR1 : ENNReal.ofReal (∫ ω₁, (g a (X' a ω₁)).toReal ∂μ) = ∫⁻ ω₁, g a (X' a ω₁) ∂μ := by
          rw [ofReal_integral_eq_lintegral_ofReal hI1 (.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
          exact lintegral_congr fun ω₁ ↦
            ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hg_le1 a _))
        have hR2 : ENNReal.ofReal (∫ ω₁, (∏ i ∈ s, g i (X' i ω₁)).toReal ∂μ) =
            ∫⁻ ω₁, ∏ i ∈ s, g i (X' i ω₁) ∂μ := by
          rw [ofReal_integral_eq_lintegral_ofReal hI2 (.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
          exact lintegral_congr fun ω₁ ↦ ENNReal.ofReal_toReal
            (ne_top_of_le_ne_top ENNReal.one_ne_top (Finset.prod_le_one fun i _ ↦ hg_le1 i _))
        rw [← hL_eq, hmul_eq, ENNReal.ofReal_mul (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg),
          hR1, hR2, ih]
    have hs_meas : MeasurableSet (⋂ i ∈ S, W i ⁻¹' sets i) :=
      MeasurableSet.biInter S.countable_toSet fun i hi ↦ (hsets i hi).preimage (hWm i)
    rw [Measure.prod_apply hs_meas]
    simp_rw [hsec]
    rw [hprod_aux S]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Measure.prod_apply ((hsets i hi).preimage (hWm i))]
    refine lintegral_congr fun ω₁ ↦ ?_
    have hset_i : Prod.mk ω₁ ⁻¹' (W i ⁻¹' sets i) =
        X' i ⁻¹' ((fun y ↦ (1 / 2 : ℝ) * (X' i ω₁ - y)) ⁻¹' sets i) := by
      ext ω₂; simp [W]
    rw [hset_i, hg_eval hi]
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hWeq (i : Fin n) : (fun p : Ω × Ω ↦ (1 / 2 : ℝ) * (X i p.1 - X i p.2)) =ᵐ[μ.prod μ] W i := by
    have h1 := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ) |>.ae (hXeq i)
    have h2 := Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ) |>.ae (hXeq i)
    exact (h1.and h2).mono fun p ⟨hp1, hp2⟩ ↦ by simp [W, hp1, hp2]
  have hae : (⋂ i ∈ S, (fun p : Ω × Ω ↦ (1 / 2 : ℝ) * (X i p.1 - X i p.2)) ⁻¹' sets i) =ᵐ[μ.prod μ]
      (⋂ i ∈ S, W i ⁻¹' sets i) := by
    have hall : ∀ᵐ p ∂(μ.prod μ), ∀ i ∈ S, (1 / 2 : ℝ) * (X i p.1 - X i p.2) = W i p :=
      (ae_ball_iff S.countable_toSet).mpr fun i _ ↦ hWeq i
    exact hall.mono fun p hp ↦ by simp only [Set.mem_iInter, Set.mem_preimage]; grind
  rw [measure_congr hae, hindW.measure_inter_preimage_eq_mul S hsets]
  refine Finset.prod_congr rfl fun i _ ↦ measure_congr ((hWeq i).symm.mono fun p hp ↦ by
    simp only [Set.mem_preimage, hp])

private lemma symm_pair_properties {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℝ} (hind : iIndepFun X μ)
    (hXm : ∀ i, AEStronglyMeasurable (X i) μ) {α : ℝ} (hα1 : 1 ≤ α)
    (hmem : ∀ i, MemOrliczPsi α (X i) μ) (hnorm : ∀ i, psiOrliczNorm α (X i) μ ≤ 1) :
    iIndepFun (fun i (p : Ω × Ω) ↦ (1 / 2 : ℝ) * (X i p.1 - X i p.2)) (μ.prod μ) ∧
      (∀ i, AEStronglyMeasurable (fun p : Ω × Ω ↦ (1 / 2 : ℝ) * (X i p.1 - X i p.2)) (μ.prod μ)) ∧
      (∀ i, IdentDistrib (-(fun p : Ω × Ω ↦ (1 / 2 : ℝ) * (X i p.1 - X i p.2)))
        (fun p : Ω × Ω ↦ (1 / 2 : ℝ) * (X i p.1 - X i p.2)) (μ.prod μ) (μ.prod μ)) ∧
      (∀ i, MemOrliczPsi α (fun p : Ω × Ω ↦ (1 / 2 : ℝ) * (X i p.1 - X i p.2)) (μ.prod μ)) ∧
      (∀ i, psiOrliczNorm α (fun p : Ω × Ω ↦ (1 / 2 : ℝ) * (X i p.1 - X i p.2)) (μ.prod μ) ≤
        1) := by
  let Xs : Fin n → Ω × Ω → ℝ := fun i p ↦ (1 / 2 : ℝ) * (X i p.1 - X i p.2)
  have hα0 : 0 < α := zero_lt_one.trans_le hα1
  have hXsm (i : Fin n) : AEStronglyMeasurable (Xs i) (μ.prod μ) :=
    (((hXm i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
      ((hXm i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).const_mul _
  have h_orlicz (i : Fin n) : eOrliczPsiNorm α (Xs i) (μ.prod μ) ≤ ((1 : ℝ≥0) : ℝ≥0∞) := by
    rw [eOrliczPsiNorm_le_coe_iff hα0 (hXsm i) zero_lt_one]
    have hXi_le1 : ∫⁻ ω, ENNReal.ofReal (psiOrlicz α |X i ω|) ∂μ ≤ 1 := by
      have he : eOrliczPsiNorm α (X i) μ ≤ ((1 : ℝ≥0) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_toReal (hmem i), ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (hnorm i)
      simpa using (eOrliczPsiNorm_le_coe_iff hα0 (hXm i) zero_lt_one).mp he
    have hpt (p : Ω × Ω) : ENNReal.ofReal (psiOrlicz α (|Xs i p| / ((1 : ℝ≥0) : ℝ))) ≤
        (ENNReal.ofReal (psiOrlicz α |X i p.1|) + ENNReal.ofReal (psiOrlicz α |X i p.2|)) / 2 := by
      rw [NNReal.coe_one, div_one]
      have htri : |Xs i p| ≤ (|X i p.1| + |X i p.2|) / 2 := by
        dsimp [Xs]; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        linarith [abs_sub (X i p.1) (X i p.2)]
      have hm1 : psiOrlicz α |Xs i p| ≤
          (psiOrlicz α |X i p.1| + psiOrlicz α |X i p.2|) / 2 :=
        (psiOrlicz_mono hα0 (abs_nonneg _) htri).trans
          (psiOrlicz_mid_le hα1 (abs_nonneg _) (abs_nonneg _))
      have hnn1 := psiOrlicz_nonneg α (abs_nonneg (X i p.1))
      have hnn2 := psiOrlicz_nonneg α (abs_nonneg (X i p.2))
      refine (ENNReal.ofReal_le_ofReal hm1).trans_eq ?_
      rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_add hnn1 hnn2, ENNReal.ofReal_ofNat]
    have hpsi_m : Measurable fun y : ℝ ↦ ENNReal.ofReal (psiOrlicz α |y|) := by
      simp_rw [psiOrlicz_def]
      exact ((((continuous_abs.measurable.pow_const α).exp).sub measurable_const)).ennreal_ofReal
    have hm1 : AEMeasurable (fun p : Ω × Ω ↦ ENNReal.ofReal (psiOrlicz α |X i p.1|))
        (μ.prod μ) :=
      hpsi_m.comp_aemeasurable
        ((hXm i).aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
    have hm2 : AEMeasurable (fun p : Ω × Ω ↦ ENNReal.ofReal (psiOrlicz α |X i p.2|))
        (μ.prod μ) :=
      hpsi_m.comp_aemeasurable
        ((hXm i).aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have hint1 : ∫⁻ p : Ω × Ω, ENNReal.ofReal (psiOrlicz α |X i p.1|) ∂(μ.prod μ) =
        ∫⁻ ω, ENNReal.ofReal (psiOrlicz α |X i ω|) ∂μ := by
      rw [lintegral_prod _ hm1]
      simp only [lintegral_const, measure_univ, mul_one]
    have hint2 : ∫⁻ p : Ω × Ω, ENNReal.ofReal (psiOrlicz α |X i p.2|) ∂(μ.prod μ) =
        ∫⁻ ω, ENNReal.ofReal (psiOrlicz α |X i ω|) ∂μ := by
      rw [lintegral_prod_symm _ hm2]
      simp only [lintegral_const, measure_univ, mul_one]
    have hsplit : (fun p : Ω × Ω ↦ (ENNReal.ofReal (psiOrlicz α |X i p.1|) +
        ENNReal.ofReal (psiOrlicz α |X i p.2|)) / 2) =
        fun p ↦ (2 : ℝ≥0∞)⁻¹ *
          ((fun q : Ω × Ω ↦ ENNReal.ofReal (psiOrlicz α |X i q.1|)) +
            (fun q : Ω × Ω ↦ ENNReal.ofReal (psiOrlicz α |X i q.2|))) p := by
      ext p; simp [div_eq_mul_inv, mul_comm]
    calc ∫⁻ p : Ω × Ω, ENNReal.ofReal (psiOrlicz α (|Xs i p| / ((1 : ℝ≥0) : ℝ))) ∂(μ.prod μ)
        ≤ ∫⁻ p : Ω × Ω,
            (ENNReal.ofReal (psiOrlicz α |X i p.1|) +
              ENNReal.ofReal (psiOrlicz α |X i p.2|)) / 2 ∂(μ.prod μ) :=
          lintegral_mono hpt
      _ = (2 : ℝ≥0∞)⁻¹ *
            (∫⁻ p : Ω × Ω, ENNReal.ofReal (psiOrlicz α |X i p.1|) ∂(μ.prod μ) +
              ∫⁻ p : Ω × Ω, ENNReal.ofReal (psiOrlicz α |X i p.2|) ∂(μ.prod μ)) := by
          rw [hsplit, lintegral_const_mul'' _ (hm1.add hm2)]
          exact congrArg ((2 : ℝ≥0∞)⁻¹ * ·) (lintegral_add_left' hm1 _)
      _ ≤ (2 : ℝ≥0∞)⁻¹ * (1 + 1) := by rw [hint1, hint2]; gcongr
      _ = 1 := by
          rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num,
            ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  refine ⟨symm_pair_iIndepFun hind hXm, hXsm, fun i ↦ ?_,
    fun i ↦ memOrliczPsi_iff.mpr (ne_top_of_le_ne_top ENNReal.coe_ne_top (h_orlicz i)),
    fun i ↦ ENNReal.toReal_le_of_le_ofReal zero_le_one
      ((h_orlicz i).trans_eq ENNReal.ofReal_coe_nnreal.symm)⟩
  let Xs' : Ω × Ω → ℝ := (hXsm i).mk (Xs i)
  have hXs'm : Measurable Xs' := (hXsm i).stronglyMeasurable_mk.measurable
  have hXseq : Xs i =ᵐ[μ.prod μ] Xs' := (hXsm i).ae_eq_mk
  have hswap_ae : (-(Xs i)) =ᵐ[μ.prod μ] Xs' ∘ Prod.swap := by
    have h1 : (fun p : Ω × Ω ↦ Xs i (Prod.swap p)) =ᵐ[μ.prod μ] (fun p ↦ Xs' (Prod.swap p)) :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hXseq
    exact h1.mono fun p hp ↦ by
      have hneg : (-Xs i) p = Xs i (Prod.swap p) := by dsimp [Xs]; ring
      rw [hneg]; exact hp
  refine ⟨(hXsm i).neg.aemeasurable, (hXsm i).aemeasurable, ?_⟩
  rw [Measure.map_congr hswap_ae, Measure.map_congr hXseq,
    ← Measure.map_map hXs'm measurable_swap, Measure.measurePreserving_swap.map_eq]

private lemma decoupled_sub_abs_pow_int {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {α : ℝ} (hα0 : 0 < α) {n q : ℕ} (hq1 : 1 ≤ q)
    {U : Fin n → Ω₁ → ℝ} {V : Fin n → Ω₂ → ℝ}
    (hUm : ∀ i, AEStronglyMeasurable (U i) μ₁) (hVm : ∀ j, AEStronglyMeasurable (V j) μ₂)
    (hmem₁ : ∀ i, MemOrliczPsi α (U i) μ₁) (hmem₂ : ∀ j, MemOrliczPsi α (V j) μ₂)
    (M : Matrix (Fin n) (Fin n) ℝ) (u₁ : Ω₁) (v₁ : Ω₂) :
    Integrable (fun q₂ : Ω₁ × Ω₂ ↦
      |∑ i : Fin n, ∑ j : Fin n, M i j * (U i u₁ - U i q₂.1) * (V j v₁ - V j q₂.2)| ^ q)
      (μ₁.prod μ₂) := by
  let U' : Fin n → Ω₁ → ℝ := fun i u₂ ↦ U i u₁ - U i u₂
  let V' : Fin n → Ω₂ → ℝ := fun j v₂ ↦ V j v₁ - V j v₂
  have hU'm (i : Fin n) : AEStronglyMeasurable (U' i) μ₁ :=
    aestronglyMeasurable_const.sub (hUm i)
  have hV'm (j : Fin n) : AEStronglyMeasurable (V' j) μ₂ :=
    aestronglyMeasurable_const.sub (hVm j)
  have hU'p (i : Fin n) : Integrable (fun u₂ ↦ |U' i u₂| ^ q) μ₁ :=
    integrable_abs_pow_of_memLp (by omega)
      ((memLp_const (U i u₁)).sub (memLp_nat_of_memOrliczPsi hα0 (hUm i) (hmem₁ i) q))
  have hV'p (j : Fin n) : Integrable (fun v₂ ↦ |V' j v₂| ^ q) μ₂ :=
    integrable_abs_pow_of_memLp (by omega)
      ((memLp_const (V j v₁)).sub (memLp_nat_of_memOrliczPsi hα0 (hVm j) (hmem₂ j) q))
  exact integrable_decoupled_abs_pow (U := U') (V := V') hq1 M hU'm hV'm hU'p hV'p

private lemma measurePreserving_prod_rearrange {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    MeasurePreserving (fun r : (Ω₁ × Ω₂) × (Ω₁ × Ω₂) ↦ ((r.1.1, r.2.1), (r.1.2, r.2.2)))
      ((μ₁.prod μ₂).prod (μ₁.prod μ₂)) ((μ₁.prod μ₁).prod (μ₂.prod μ₂)) := by
  classical
  let φ : (Ω₁ × Ω₂) × (Ω₁ × Ω₂) → (Ω₁ × Ω₁) × (Ω₂ × Ω₂) :=
    fun r ↦ ((r.1.1, r.2.1), (r.1.2, r.2.2))
  have hφ_m : Measurable φ := by fun_prop
  refine ⟨hφ_m, ?_⟩
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hφ_m (hs.prod ht)]
  have hind_eq : ∀ r : (Ω₁ × Ω₂) × (Ω₁ × Ω₂),
      (φ ⁻¹' (s ×ˢ t)).indicator 1 r =
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.1.1, r.2.1) *
          t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.1.2, r.2.2) := by
    intro r
    simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_prod, φ, Pi.one_apply]
    by_cases h1 : (r.1.1, r.2.1) ∈ s <;> by_cases h2 : (r.1.2, r.2.2) ∈ t <;> simp [h1, h2]
  rw [← lintegral_indicator_one (hs.prod ht |>.preimage hφ_m)]
  simp_rw [hind_eq]
  have hm_top : Measurable (fun r : (Ω₁ × Ω₂) × (Ω₁ × Ω₂) ↦
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.1.1, r.2.1) *
        t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.1.2, r.2.2)) :=
    ((measurable_one.indicator hs).comp (by fun_prop)).mul
      ((measurable_one.indicator ht).comp (by fun_prop))
  rw [lintegral_prod _ hm_top.aemeasurable]
  have hinner (r₁ : Ω₁ × Ω₂) :
      ∫⁻ r₂ : Ω₁ × Ω₂, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r₁.1, r₂.1) *
          t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r₁.2, r₂.2) ∂(μ₁.prod μ₂) =
        (∫⁻ u₂, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r₁.1, u₂) ∂μ₁) *
          (∫⁻ v₂, t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r₁.2, v₂) ∂μ₂) := by
    have hm_r₂ : Measurable (fun r₂ : Ω₁ × Ω₂ ↦
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r₁.1, r₂.1) *
          t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r₁.2, r₂.2)) :=
      ((measurable_one.indicator hs).comp (by fun_prop)).mul
        ((measurable_one.indicator ht).comp (by fun_prop))
    rw [lintegral_prod _ hm_r₂.aemeasurable]
    have h_v₂ (u₂ : Ω₁) :
        ∫⁻ v₂ : Ω₂, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r₁.1, u₂) *
            t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r₁.2, v₂) ∂μ₂ =
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r₁.1, u₂) *
            ∫⁻ v₂ : Ω₂, t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r₁.2, v₂) ∂μ₂ :=
      lintegral_const_mul _ ((measurable_one.indicator ht).comp (by fun_prop))
    simp_rw [h_v₂]
    exact lintegral_mul_const _ ((measurable_one.indicator hs).comp (by fun_prop))
  simp_rw [hinner]
  have hm_outer : Measurable (fun r₁ : Ω₁ × Ω₂ ↦
      (∫⁻ u₂, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r₁.1, u₂) ∂μ₁) *
        (∫⁻ v₂, t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r₁.2, v₂) ∂μ₂)) := by
    have hm_s : Measurable fun u₁ : Ω₁ ↦ ∫⁻ u₂, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u₁, u₂) ∂μ₁ :=
      ((measurable_one.indicator hs).lintegral_prod_right')
    have hm_t : Measurable fun v₁ : Ω₂ ↦ ∫⁻ v₂, t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (v₁, v₂) ∂μ₂ :=
      ((measurable_one.indicator ht).lintegral_prod_right')
    exact (hm_s.comp measurable_fst).mul (hm_t.comp measurable_snd)
  rw [lintegral_prod _ hm_outer.aemeasurable]
  have h_v₁ (u₁ : Ω₁) :
      ∫⁻ v₁ : Ω₂, (∫⁻ u₂, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u₁, u₂) ∂μ₁) *
          (∫⁻ v₂, t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (v₁, v₂) ∂μ₂) ∂μ₂ =
        (∫⁻ u₂, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u₁, u₂) ∂μ₁) *
          ∫⁻ v₁ : Ω₂, ∫⁻ v₂, t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (v₁, v₂) ∂μ₂ ∂μ₂ :=
    lintegral_const_mul _ ((measurable_one.indicator ht).lintegral_prod_right')
  simp_rw [h_v₁]
  rw [show (fun _ : Ω₁ × Ω₁ ↦ (1 : ℝ≥0∞)) = 1 from rfl,
    show (fun _ : Ω₂ × Ω₂ ↦ (1 : ℝ≥0∞)) = 1 from rfl]
  rw [lintegral_mul_const _ ((measurable_one.indicator hs).lintegral_prod_right'),
    ← lintegral_prod _ (measurable_one.indicator hs).aemeasurable,
    ← lintegral_prod _ (measurable_one.indicator ht).aemeasurable,
    lintegral_indicator_one hs, lintegral_indicator_one ht]

/-- Explicit constant in the interpolation-regime (`1 < α < 2`) off-diagonal `2^k`-moment bound. -/
noncomputable def interpOffDiagMomentConst (α : ℝ) : ℝ := 4 * cInterpSymm α

/-- Positivity of `interpOffDiagMomentConst α` for `0 < α`. -/
theorem interpOffDiagMomentConst_pos {α : ℝ} (hα0 : 0 < α) : 0 < interpOffDiagMomentConst α :=
  mul_pos (by norm_num) (cInterpSymm_pos hα0)

/-- **Uniform `2^k`-moment bound for decoupled bilinear sub-Weibull forms (`1 < α < 2`)**:
for independent centered unit-scale $\psi_\alpha$ coordinate families `U`, `V`, every `k ≥ 1`,
and every matrix `M`, the `2^k`-norm of `∑ i, ∑ j, M i j * U i p'.1 * V j p'.2` is bounded by
`interpOffDiagMomentConst α * (Real.sqrt (2 ^ k) * ‖M‖_F + (2 ^ k) ^ (2 / α) * ‖M‖)`. -/
theorem hanson_wright_offDiag_moments_interp {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {n : ℕ}
    {U : Fin n → Ω₁ → ℝ} {V : Fin n → Ω₂ → ℝ}
    (hind₁ : iIndepFun U μ₁) (hind₂ : iIndepFun V μ₂)
    (hUm : ∀ i, AEStronglyMeasurable (U i) μ₁) (hVm : ∀ j, AEStronglyMeasurable (V j) μ₂)
    (hm₁ : ∀ i, ∫ ω₁, U i ω₁ ∂μ₁ = 0) (hm₂ : ∀ j, ∫ ω₂, V j ω₂ ∂μ₂ = 0)
    (hmem₁ : ∀ i, MemOrliczPsi α (U i) μ₁) (hmem₂ : ∀ j, MemOrliczPsi α (V j) μ₂)
    (hn₁ : ∀ i, psiOrliczNorm α (U i) μ₁ ≤ 1) (hn₂ : ∀ j, psiOrliczNorm α (V j) μ₂ ≤ 1)
    (M : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (∫ p' : Ω₁ × Ω₂,
        |∑ i : Fin n, ∑ j : Fin n, M i j * U i p'.1 * V j p'.2| ^ (2 ^ k) ∂(μ₁.prod μ₂)) ^
        (1 / ((2 ^ k : ℕ) : ℝ)) ≤
      interpOffDiagMomentConst α * (Real.sqrt ((2 ^ k : ℕ) : ℝ) * QuadraticConc.frobeniusNorm M +
        ((2 ^ k : ℕ) : ℝ) ^ (2 / α) * ‖M‖) := by
  have : IsProbabilityMeasure μ₁ := hind₁.isProbabilityMeasure
  have : IsProbabilityMeasure μ₂ := hind₂.isProbabilityMeasure
  have hα0 : 0 < α := zero_lt_one.trans hα1
  set q : ℕ := 2 ^ k
  have hq1 : 1 ≤ q := Nat.one_le_pow k 2 zero_lt_two
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  let Us : Fin n → Ω₁ × Ω₁ → ℝ := fun i p ↦ (1 / 2 : ℝ) * (U i p.1 - U i p.2)
  let Vs : Fin n → Ω₂ × Ω₂ → ℝ := fun j p ↦ (1 / 2 : ℝ) * (V j p.1 - V j p.2)
  obtain ⟨hindUs, hUsm, hsymUs, hmemUs, hnUs⟩ :=
    symm_pair_properties hind₁ hUm hα1.le hmem₁ hn₁
  obtain ⟨hindVs, hVsm, hsymVs, hmemVs, hnVs⟩ :=
    symm_pair_properties hind₂ hVm hα1.le hmem₂ hn₂
  have hsymm := hanson_wright_offDiag_moments_interp_symm hα1 hα2 hindUs hindVs hUsm hVsm hsymUs
    hsymVs hmemUs hmemVs hnUs hnVs M hk
  let Z (u : Ω₁) (v : Ω₂) : ℝ := ∑ i : Fin n, ∑ j : Fin n, M i j * U i u * V j v
  let Zs (u₁ u₂ : Ω₁) (v₁ v₂ : Ω₂) : ℝ :=
    ∑ i : Fin n, ∑ j : Fin n, M i j * (U i u₁ - U i u₂) * (V j v₁ - V j v₂)
  have hZs_eq (u₁ u₂ : Ω₁) (v₁ v₂ : Ω₂) :
      Zs u₁ u₂ v₁ v₂ = 4 * ∑ i : Fin n, ∑ j : Fin n, M i j * Us i (u₁, u₂) * Vs j (v₁, v₂) := by
    dsimp [Zs, Us, Vs]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hU_int (i : Fin n) : Integrable (U i) μ₁ := (hmem₁ i).integrable hα0 (hUm i)
  have hV_int (j : Fin n) : Integrable (V j) μ₂ := (hmem₂ j).integrable hα0 (hVm j)
  have hUp (i : Fin n) : Integrable (fun u ↦ |U i u| ^ q) μ₁ :=
    integrable_abs_pow_of_memOrliczPsi hα0 (hUm i) (hmem₁ i) q
  have hVp (j : Fin n) : Integrable (fun v ↦ |V j v| ^ q) μ₂ :=
    integrable_abs_pow_of_memOrliczPsi hα0 (hVm j) (hmem₂ j) q
  have hZ_pow_int : Integrable (fun p' : Ω₁ × Ω₂ ↦ |Z p'.1 p'.2| ^ q) (μ₁.prod μ₂) :=
    integrable_decoupled_abs_pow hq1 M hUm hVm hUp hVp
  have hZs_inner_pow_int (u₁ : Ω₁) (v₁ : Ω₂) :
      Integrable (fun q₂ : Ω₁ × Ω₂ ↦ |Zs u₁ q₂.1 v₁ q₂.2| ^ q) (μ₁.prod μ₂) :=
    decoupled_sub_abs_pow_int hα0 hq1 hUm hVm hmem₁ hmem₂ M u₁ v₁
  have hZ_eq_int (u₁ : Ω₁) (v₁ : Ω₂) :
      Z u₁ v₁ = ∫ q₂ : Ω₁ × Ω₂, Zs u₁ q₂.1 v₁ q₂.2 ∂(μ₁.prod μ₂) := by
    dsimp [Z, Zs]
    have hint_ij (i j : Fin n) : Integrable
        (fun q₂ : Ω₁ × Ω₂ ↦ M i j * (U i u₁ - U i q₂.1) * (V j v₁ - V j q₂.2)) (μ₁.prod μ₂) :=
      ((((integrable_const (U i u₁)).sub (hU_int i)).const_mul (M i j)).mul_prod
        ((integrable_const (V j v₁)).sub (hV_int j))).congr
          (.of_forall fun q₂ ↦ by simp only [Pi.sub_apply, mul_assoc])
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [mul_assoc]
    rw [integral_const_mul, integral_prod_mul (f := fun u₂ ↦ U i u₁ - U i u₂)
      (g := fun v₂ ↦ V j v₁ - V j v₂),
      integral_sub (integrable_const _) (hU_int i), integral_sub (integrable_const _) (hV_int j),
      integral_const, integral_const, probReal_univ, probReal_univ, one_smul, one_smul,
      hm₁ i, hm₂ j, sub_zero, sub_zero]
  have hpt_jensen (q₁ : Ω₁ × Ω₂) :
      |Z q₁.1 q₁.2| ^ q ≤ ∫ q₂ : Ω₁ × Ω₂, |Zs q₁.1 q₂.1 q₁.2 q₂.2| ^ q ∂(μ₁.prod μ₂) := by
    have haes : AEStronglyMeasurable (fun q₂ : Ω₁ × Ω₂ ↦ Zs q₁.1 q₂.1 q₁.2 q₂.2)
        (μ₁.prod μ₂) :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
          ((aestronglyMeasurable_const.sub
            ((hUm i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).const_mul
              _).mul (aestronglyMeasurable_const.sub
            ((hVm j).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
    have hmem_in : MemLp (fun q₂ : Ω₁ × Ω₂ ↦ Zs q₁.1 q₂.1 q₁.2 q₂.2)
        (ENNReal.ofReal (q : ℝ)) (μ₁.prod μ₂) := by
      rw [ENNReal.ofReal_natCast]
      exact memLp_of_integrable_abs_pow (by omega) haes (hZs_inner_pow_int q₁.1 q₁.2)
    have h_l1_lq :=
      rpow_integral_abs_rpow_le_of_le zero_lt_one (by exact_mod_cast hq1 : (1 : ℝ) ≤ q)
      hmem_in
    simp only [Real.rpow_one, one_div_one, Real.rpow_natCast] at h_l1_lq
    have h_abs_le : |Z q₁.1 q₁.2| ≤ ∫ q₂ : Ω₁ × Ω₂, |Zs q₁.1 q₂.1 q₁.2 q₂.2| ∂(μ₁.prod μ₂) := by
      rw [hZ_eq_int q₁.1 q₁.2]
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun q₂ : Ω₁ × Ω₂ ↦ Zs q₁.1 q₂.1 q₁.2 q₂.2)
    calc |Z q₁.1 q₁.2| ^ q
        ≤ ((∫ q₂ : Ω₁ × Ω₂, |Zs q₁.1 q₂.1 q₁.2 q₂.2| ^ q ∂(μ₁.prod μ₂)) ^ (1 / (q : ℝ))) ^ q :=
          pow_le_pow_left₀ (abs_nonneg _) (h_abs_le.trans h_l1_lq) q
      _ = ∫ q₂ : Ω₁ × Ω₂, |Zs q₁.1 q₂.1 q₁.2 q₂.2| ^ q ∂(μ₁.prod μ₂) := by
          rw [← Real.rpow_natCast _ q, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
            one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  let φ : (Ω₁ × Ω₂) × (Ω₁ × Ω₂) → (Ω₁ × Ω₁) × (Ω₂ × Ω₂) :=
    fun r ↦ ((r.1.1, r.2.1), (r.1.2, r.2.2))
  have hφ_mp : MeasurePreserving φ ((μ₁.prod μ₂).prod (μ₁.prod μ₂))
      ((μ₁.prod μ₁).prod (μ₂.prod μ₂)) :=
    measurePreserving_prod_rearrange μ₁ μ₂
  let f_sym (p' : (Ω₁ × Ω₁) × (Ω₂ × Ω₂)) : ℝ :=
    |∑ i : Fin n, ∑ j : Fin n, M i j * Us i p'.1 * Vs j p'.2| ^ q
  have h_sym_int : Integrable f_sym ((μ₁.prod μ₁).prod (μ₂.prod μ₂)) :=
    integrable_decoupled_abs_pow hq1 M hUsm hVsm
      (fun i ↦ integrable_abs_pow_of_memOrliczPsi hα0 (hUsm i) (hmemUs i) q)
      (fun j ↦ integrable_abs_pow_of_memOrliczPsi hα0 (hVsm j) (hmemVs j) q)
  have hZs_eq_4 : (fun r : (Ω₁ × Ω₂) × (Ω₁ × Ω₂) ↦ |Zs r.1.1 r.2.1 r.1.2 r.2.2| ^ q) =
      fun r ↦ (4 : ℝ) ^ q * f_sym (φ r) := by
    ext r; dsimp only [f_sym, φ]; rw [hZs_eq, abs_mul, abs_of_nonneg (by norm_num), mul_pow]
  have hZs_pow_int : Integrable (fun r : (Ω₁ × Ω₂) × (Ω₁ × Ω₂) ↦
      |Zs r.1.1 r.2.1 r.1.2 r.2.2| ^ q) ((μ₁.prod μ₂).prod (μ₁.prod μ₂)) := by
    rw [hZs_eq_4]
    exact (hφ_mp.integrable_comp_of_integrable h_sym_int).const_mul _
  have hI_le : ∫ p' : Ω₁ × Ω₂, |Z p'.1 p'.2| ^ q ∂(μ₁.prod μ₂) ≤
      (4 : ℝ) ^ q * ∫ p' : (Ω₁ × Ω₁) × (Ω₂ × Ω₂), f_sym p' ∂((μ₁.prod μ₁).prod (μ₂.prod μ₂)) := by
    calc ∫ q₁ : Ω₁ × Ω₂, |Z q₁.1 q₁.2| ^ q ∂(μ₁.prod μ₂)
        ≤ ∫ q₁ : Ω₁ × Ω₂, ∫ q₂ : Ω₁ × Ω₂, |Zs q₁.1 q₂.1 q₁.2 q₂.2| ^ q ∂(μ₁.prod μ₂)
            ∂(μ₁.prod μ₂) :=
          integral_mono hZ_pow_int hZs_pow_int.integral_prod_left hpt_jensen
      _ = ∫ r : (Ω₁ × Ω₂) × (Ω₁ × Ω₂), |Zs r.1.1 r.2.1 r.1.2 r.2.2| ^ q
            ∂((μ₁.prod μ₂).prod (μ₁.prod μ₂)) := (integral_prod _ hZs_pow_int).symm
      _ = (4 : ℝ) ^ q * ∫ r : (Ω₁ × Ω₂) × (Ω₁ × Ω₂), f_sym (φ r)
            ∂((μ₁.prod μ₂).prod (μ₁.prod μ₂)) := by
          rw [hZs_eq_4, integral_const_mul]
      _ = (4 : ℝ) ^ q * ∫ p' : (Ω₁ × Ω₁) × (Ω₂ × Ω₂), f_sym p'
            ∂((μ₁.prod μ₁).prod (μ₂.prod μ₂)) := by
          rw [← hφ_mp.map_eq, integral_map (by fun_prop : AEMeasurable φ _)
            (hφ_mp.map_eq ▸ h_sym_int.aestronglyMeasurable)]
  refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hI_le
    (one_div_nonneg.mpr hq_pos.le)).trans ?_
  rw [mul_pow_rpow_one_div (by norm_num) (integral_nonneg fun _ ↦ by positivity) hq1]
  refine (mul_le_mul_of_nonneg_left hsymm (by norm_num)).trans_eq ?_
  dsimp [interpOffDiagMomentConst]; ring

/-- **Off-diagonal Hanson–Wright tail inequality for `1 < α < 2`**: for mutually independent
centered coordinates `X i` with `psiOrliczNorm α (X i) μ ≤ K` (`K > 0`), the off-diagonal
quadratic form concentrates with two-regime rate `2 * exp (-c * min (t^2 / (K^4 * ‖A‖_F^2))
((t / (K^2 * ‖A‖))^(α/2)))` for a universal constant `c > 0` depending only on `α`. -/
theorem hanson_wright_offDiag_tail_interp {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ},
        iIndepFun X μ → (∀ i, AEStronglyMeasurable (X i) μ) → (∀ i, ∫ ω, X i ω ∂μ = 0) →
        ∀ {K : ℝ}, 0 < K → (∀ i, MemOrliczPsi α (X i) μ) → (∀ i, psiOrliczNorm α (X i) μ ≤ K) →
          ∀ (A : Matrix (Fin n) (Fin n) ℝ) {t : ℝ}, 0 ≤ t →
            μ.real {ω | t ≤ |quadForm A.offDiagPart X ω|} ≤
              2 * Real.exp (-c * min (t ^ 2 / (K ^ 4 * QuadraticConc.frobeniusNorm A ^ 2))
                ((t / (K ^ 2 * ‖A‖)) ^ (α / 2))) :=
  hanson_wright_offDiag_tail_of_moments (zero_lt_one.trans hα1) hα2.le
    (interpOffDiagMomentConst_pos (zero_lt_one.trans hα1))
    fun {_} _ {_} {_} {_} {_} hind₁ hind₂ hUm hVm hm₁ hm₂ hmem₁ hmem₂ hn₁ hn₂ M {_} hk ↦
      hanson_wright_offDiag_moments_interp hα1 hα2 hind₁ hind₂ hUm hVm hm₁ hm₂
        hmem₁ hmem₂ hn₁ hn₂ M hk

/-- **Full sub-Weibull Hanson–Wright inequality (`thm:3.1`, `1 < α < 2`)**: for mutually
independent centered coordinates `X i` with `psiOrliczNorm α (X i) μ ≤ K` (`K > 0`), any
matrix `A : Matrix (Fin n) (Fin n) ℝ`, and every `t ≥ 0`,
`μ.real {ω | t ≤ |quadForm A X ω - ∫ quadForm A X|} ≤ 2 * exp (-c * min (t^2 / (K^4 *
varianceProxy A)) ((t / (K^2 * operatorScale A))^(α/2)))` for a universal constant `c > 0`
depending only on `α`. -/
theorem hanson_wright_interp {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ},
        iIndepFun X μ → (∀ i, AEStronglyMeasurable (X i) μ) → (∀ i, ∫ ω, X i ω ∂μ = 0) →
        ∀ {K : ℝ}, 0 < K → (∀ i, MemOrliczPsi α (X i) μ) → (∀ i, psiOrliczNorm α (X i) μ ≤ K) →
          ∀ (A : Matrix (Fin n) (Fin n) ℝ) {t : ℝ}, 0 ≤ t →
            μ.real {ω | t ≤ |quadForm A X ω - ∫ ω', quadForm A X ω' ∂μ|} ≤
              2 * Real.exp (-c * min (t ^ 2 / (K ^ 4 * varianceProxy A))
                ((t / (K ^ 2 * operatorScale A)) ^ (α / 2))) :=
  hanson_wright_of_diag_and_offDiag (zero_lt_one.trans hα1) hα2.le
    (hanson_wright_offDiag_tail_interp hα1 hα2)

end SymmetrizationAndMain

end Papers.arxiv_2509_03439

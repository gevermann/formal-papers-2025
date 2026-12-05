module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leif Döring, Benedikt Wille, Maximilian
   Birr, Mihail Bîrsan, Martin Slowik, "ADDQ: Adaptive Distributional Double Q-Learning",
   arXiv:2506.19478 (v1), https://arxiv.org/abs/2506.19478. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.AsynchronousContraction
public import Papers.arxiv_2506_19478.DistributionalUpdates

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.ConditionalExpectation

/-!
# Categorical Policy Evaluation, Bellman Contraction, and Robbins–Monro Thinning

This module formalizes the contraction and unique fixed-point theory of the categorical
Cramér-projected distributional Bellman operator `Π_C T^π`, the split-tail Cramér norm
characterization, the asynchronous stochastic approximation lemma, and fair-Bernoulli and adapted
conditional Robbins–Monro thinning (`arXiv:2506.19478v1`, Appendix F; see
`Papers/arxiv_2506_19478/CategoricalDoubleEval.lean` for Lemma F.4), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2506_19478.isProbabilityMeasure_distBellmanOp`,
  `Papers.arxiv_2506_19478.hasFiniteCramerNorm_distBellmanOp`,
  `Papers.arxiv_2506_19478.supCramerDist_distBellmanOp_le`,
  `Papers.arxiv_2506_19478.supCramerDist_projDistBellmanOp_le`,
  `Papers.arxiv_2506_19478.projDistBellmanOp_unique_fixedPoint`:
  Remark F.1 probability preservation, finite Cramér norm, `√γ`-contraction in `l̄₂`, and unique
  Banach fixed point `η_C ∈ F_{C,m+1}^{S × A}`.
* `Papers.arxiv_2506_19478.hasFiniteCramerNorm_iff_split_integrable`:
  Remark F.6 left/right tail square-integrability characterization of `HasFiniteCramerNorm`.
* `Papers.arxiv_2506_19478.stochastic_approximation_contraction`:
  Lemma F.3 asynchronous contraction convergence.
* `Papers.arxiv_2506_19478.robbinsMonro_mul_bernoulli_half`,
  `Papers.arxiv_2506_19478.adaptedRobbinsMonro_mul_coin`:
  Lemma F.5 independent and adapted fair-coin Robbins–Monro thinning.

## Source correspondence

* Appendix F Remark (`main.tex`, lines 1616–1626):
  `isProbabilityMeasure_distBellmanOp`, `hasFiniteCramerNorm_distBellmanOp`,
  `supCramerDist_distBellmanOp_le`, `supCramerDist_projDistBellmanOp_le`,
  `projDistBellmanOp_unique_fixedPoint`.
* Appendix F Remark (`main.tex`, lines 1715–1726): `hasFiniteCramerNorm_iff_split_integrable`.
* Appendix F Lemma (`\label{lem:stochastic approximation lemma}`, `main.tex`, lines 1645–1666):
  `stochastic_approximation_contraction`.
* Appendix F Lemma (`\label{lem:RM}`, `main.tex`, lines 1682–1714):
  `robbinsMonro_mul_bernoulli_half`, `adaptedRobbinsMonro_mul_coin`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for statement-level notes on
Appendix A).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_19478

open Convexity MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### 1. Remark F.6: Split-Tail Integrability Characterization of `HasFiniteCramerNorm` -/

/-- Remark F.6 (`main.tex:1715-1726`): `ν` has finite Cramér norm iff `cdf ν ^ 2` is integrable
on `(-∞, 0)` and `(1 - cdf ν) ^ 2` is integrable on `[0, ∞)`. -/
theorem hasFiniteCramerNorm_iff_split_integrable (ν : Measure ℝ) :
    HasFiniteCramerNorm ν ↔
      IntegrableOn (fun x ↦ cdf ν x ^ 2) (Set.Iio 0) volume ∧
        IntegrableOn (fun x ↦ (1 - cdf ν x) ^ 2) (Set.Ici 0) volume := by
  rw [hasFiniteCramerNorm_iff_integrable_sq, ← integrableOn_univ,
    ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union]
  refine and_congr ?_ ?_
  · refine integrableOn_congr_fun (fun x hx ↦ ?_) measurableSet_Iio
    simp [centeredCdf_apply, not_le.mpr (Set.mem_Iio.mp hx)]
  · refine integrableOn_congr_fun (fun x hx ↦ ?_) measurableSet_Ici
    simp only [centeredCdf_apply, Set.mem_Ici.mp hx, ↓reduceIte]; ring

/-! ### 2. Remark F.1: Distributional Bellman Contraction and Unique Fixed Point -/

section DistributionalContraction

private lemma rewardSubmeasure_univ {S A : Type*} [MeasurableSpace S]
    (κ : S → A → Measure (ℝ × S)) (s : S) (a : A) [IsFiniteMeasure (κ s a)] (s' : S) :
    rewardSubmeasure κ s a s' Set.univ = ENNReal.ofReal (stateTransProb κ s a s') := by
  rw [rewardSubmeasure_def, Measure.map_apply measurable_fst MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ, stateTransProb_def, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top (κ s a) _)]

private lemma sum_rewardSubmeasure_univ {S A : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (κ : S → A → Measure (ℝ × S))
    [∀ s a, IsProbabilityMeasure (κ s a)] (s : S) (a : A) :
    ∑ s' : S, rewardSubmeasure κ s a s' Set.univ = 1 := by
  simp_rw [rewardSubmeasure_univ]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun s' _ ↦ stateTransProb_nonneg κ s a s'),
    sum_stateTransProb, ENNReal.ofReal_one]

private lemma sum_pmf_coe {A : Type*} [Fintype A] (p : PMF A) : ∑ a : A, p a = 1 :=
  (tsum_fintype fun a ↦ p a).symm.trans p.tsum_coe

private lemma sum_pmf_toReal {A : Type*} [Fintype A] (p : PMF A) :
    ∑ a : A, (p a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top p a), sum_pmf_coe, ENNReal.toReal_one]

/-- `distBellmanOp κ π γ η sa` is a probability measure whenever `κ` and `η` are probability
measures. -/
theorem isProbabilityMeasure_distBellmanOp {S A : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [Fintype A] (κ : S → A → Measure (ℝ × S))
    [∀ s a, IsProbabilityMeasure (κ s a)] (π : S → PMF A) (γ : ℝ)
    (η : S × A → Measure ℝ) [∀ sa, IsProbabilityMeasure (η sa)] (sa : S × A) :
    IsProbabilityMeasure (distBellmanOp κ π γ η sa) := by
  refine ⟨?_⟩
  rw [distBellmanOp_def, _root_.sum_apply]
  simp_rw [_root_.sum_apply, smul_apply, smul_eq_mul,
    Measure.map_apply (by fun_prop : Measurable (fun rz : ℝ × ℝ ↦ rz.1 + γ * rz.2))
      MeasurableSet.univ,
    Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ, mul_one,
    ← Finset.sum_mul, sum_pmf_coe, one_mul, sum_rewardSubmeasure_univ]

private lemma distBellmanOp_apply {S A : Type*} [Fintype S] [MeasurableSpace S] [Fintype A]
    (κ : S → A → Measure (ℝ × S)) (π : S → PMF A) (γ : ℝ)
    (η : S × A → Measure ℝ) (sa : S × A) (E : Set ℝ) :
    (distBellmanOp κ π γ η sa) E =
      ∑ s' : S, ∑ a' : A, (π s' a') *
        (((rewardSubmeasure κ sa.1 sa.2 s').prod (η (s', a'))).map
          (fun rz : ℝ × ℝ ↦ rz.1 + γ * rz.2)) E := by
  rw [distBellmanOp_def, _root_.sum_apply]
  simp_rw [_root_.sum_apply, smul_apply, smul_eq_mul]

private lemma cdf_distBellmanOp_of_pos {S A : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [Fintype A] (κ : S → A → Measure (ℝ × S))
    [∀ s a, IsProbabilityMeasure (κ s a)] (π : S → PMF A) {γ : ℝ} (hγ : 0 < γ)
    (η : S × A → Measure ℝ) [∀ sa, IsProbabilityMeasure (η sa)] (sa : S × A) (z : ℝ) :
    cdf (distBellmanOp κ π γ η sa) z =
      ∑ s' : S, ∑ a' : A, (π s' a').toReal *
        ∫ r, cdf (η (s', a')) ((z - r) / γ) ∂(rewardSubmeasure κ sa.1 sa.2 s') := by
  let _ := isProbabilityMeasure_distBellmanOp κ π γ η sa
  rw [cdf_eq_real, measureReal_def, distBellmanOp_apply, ENNReal.toReal_sum
    (fun s' _ ↦ ne_of_lt (ENNReal.sum_lt_top.mpr fun a' _ ↦
      ENNReal.mul_lt_top (PMF.apply_lt_top (π s') a') (measure_lt_top _ _)))]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [ENNReal.toReal_sum (fun a' _ ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top (π s') a') (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [ENNReal.toReal_mul]; congr 1
  have hmeas : Measurable (fun rz : ℝ × ℝ ↦ rz.1 + γ * rz.2) := by fun_prop
  have hmap : (((rewardSubmeasure κ sa.1 sa.2 s').prod (η (s', a'))).map
      (fun rz : ℝ × ℝ ↦ rz.1 + γ * rz.2)) (Set.Iic z) =
      ∫⁻ r, ENNReal.ofReal (cdf (η (s', a')) ((z - r) / γ))
        ∂(rewardSubmeasure κ sa.1 sa.2 s') := by
    rw [Measure.map_apply hmeas measurableSet_Iic, Measure.prod_apply (hmeas measurableSet_Iic)]
    refine lintegral_congr fun r ↦ ?_
    have hpre : Prod.mk r ⁻¹' ((fun rz : ℝ × ℝ ↦ rz.1 + γ * rz.2) ⁻¹' Set.Iic z) =
        Set.Iic ((z - r) / γ) := by
      ext w; simp only [Set.mem_preimage, Set.mem_Iic, le_div_iff₀ hγ]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hpre, cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hmap, ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ cdf_nonneg _ _)
    ((monotone_cdf _).measurable.comp (by fun_prop)).aestronglyMeasurable]

private lemma sq_integral_le_measureReal_mul_integral_sq {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ℝ → ℝ} (hf_int : Integrable f μ) (hf_sq : Integrable (fun x ↦ f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ x, f x ^ 2 ∂μ := by
  by_cases hm : μ.real Set.univ = 0
  · have hμ0 : μ = 0 := by
      rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top μ _),
        Measure.measure_univ_eq_zero] at hm
    simp [hμ0]
  · have hm_pos : 0 < μ.real Set.univ := lt_of_le_of_ne measureReal_nonneg (Ne.symm hm)
    set c : ℝ := ∫ x, f x ∂μ
    set m : ℝ := μ.real Set.univ
    have hnn : 0 ≤ ∫ x, (m ^ 2 * f x ^ 2 - 2 * m * c * f x + c ^ 2) ∂μ :=
      integral_nonneg fun x ↦ by
        have hsq : m ^ 2 * f x ^ 2 - 2 * m * c * f x + c ^ 2 = (m * f x - c) ^ 2 := by ring
        rw [hsq]; exact sq_nonneg _
    have hsplit : ∫ x, (m ^ 2 * f x ^ 2 - 2 * m * c * f x + c ^ 2) ∂μ =
        m ^ 2 * (∫ x, f x ^ 2 ∂μ) - 2 * m * c ^ 2 + m * c ^ 2 := by
      calc ∫ x, (m ^ 2 * f x ^ 2 - 2 * m * c * f x + c ^ 2) ∂μ
          = ∫ x, (m ^ 2 * f x ^ 2 - 2 * m * c * f x) ∂μ + ∫ _x : ℝ, c ^ 2 ∂μ :=
            integral_add (f := fun x ↦ m ^ 2 * f x ^ 2 - 2 * m * c * f x) (g := fun _ ↦ c ^ 2)
              ((hf_sq.const_mul _).sub (hf_int.const_mul _)) (integrable_const _)
        _ = (∫ x, m ^ 2 * f x ^ 2 ∂μ - ∫ x, 2 * m * c * f x ∂μ) + m * c ^ 2 := by
            rw [integral_sub (f := fun x ↦ m ^ 2 * f x ^ 2) (g := fun x ↦ 2 * m * c * f x)
                (hf_sq.const_mul _) (hf_int.const_mul _),
              integral_const, smul_eq_mul]
        _ = m ^ 2 * (∫ x, f x ^ 2 ∂μ) - 2 * m * c ^ 2 + m * c ^ 2 := by
            rw [integral_const_mul, integral_const_mul]; dsimp only [c]; ring
    nlinarith [hnn, hsplit]

private lemma rewardSubmeasure_compl_Icc_eq_zero {S A : Type*} [MeasurableSpace S] {Rmin Rmax : ℝ}
    (κ : S → A → Measure (ℝ × S)) [∀ s a, IsProbabilityMeasure (κ s a)]
    (hκ : ∀ s a, κ s a (Set.Icc Rmin Rmax ×ˢ Set.univ) = 1) (s : S) (a : A) (s' : S) :
    rewardSubmeasure κ s a s' (Set.Icc Rmin Rmax)ᶜ = 0 := by
  have hcompl : κ s a (Set.Icc Rmin Rmax ×ˢ Set.univ)ᶜ = 0 :=
    (prob_compl_eq_zero_iff (measurableSet_Icc.prod MeasurableSet.univ)).mpr (hκ s a)
  rw [rewardSubmeasure_def, Measure.map_apply measurable_fst measurableSet_Icc.compl,
    Measure.restrict_apply (measurable_fst measurableSet_Icc.compl)]
  exact measure_mono_null (fun rs hrs ↦ by simpa using hrs.1) hcompl

private lemma sum_sa_weight_eq_one {S A : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [Fintype A] (κ : S → A → Measure (ℝ × S))
    [∀ s a, IsProbabilityMeasure (κ s a)] (π : S → PMF A) (sa : S × A) :
    ∑ p : S × A, (π p.1 p.2).toReal * stateTransProb κ sa.1 sa.2 p.1 = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.sum_mul, sum_pmf_toReal, one_mul, sum_stateTransProb]

private lemma integrable_cdf_affine {μ : Measure ℝ} {γ z : ℝ} (ρ : Measure ℝ)
    [IsFiniteMeasure ρ] : Integrable (fun r ↦ cdf μ ((z - r) / γ)) ρ :=
  Integrable.of_bound ((monotone_cdf _).measurable.comp (by fun_prop)).aestronglyMeasurable 1
    (Eventually.of_forall fun r ↦ by
      rw [Real.norm_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _)

private lemma memLp_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, MemLp (f i) 2 volume) : MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Bounded rewards ensure `distBellmanOp κ π γ η sa` has finite Cramér norm for all `γ ≥ 0`. -/
theorem hasFiniteCramerNorm_distBellmanOp {S A : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [Fintype A] {Rmin Rmax : ℝ}
    (κ : S → A → Measure (ℝ × S)) [∀ s a, IsProbabilityMeasure (κ s a)]
    (hκ_supp : ∀ s a, κ s a (Set.Icc Rmin Rmax ×ˢ Set.univ) = 1)
    (π : S → PMF A) {γ : ℝ} (hγ : 0 ≤ γ) (η : S × A → Measure ℝ)
    [∀ sa, IsProbabilityMeasure (η sa)] (hη : ∀ sa, HasFiniteCramerNorm (η sa)) (sa : S × A) :
    HasFiniteCramerNorm (distBellmanOp κ π γ η sa) := by
  let _ := isProbabilityMeasure_distBellmanOp κ π γ η sa
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · refine hasFiniteCramerNorm_of_measure_compl_Icc_eq_zero (a := Rmin) (b := Rmax) ?_
    rw [distBellmanOp_apply]
    refine Finset.sum_eq_zero fun s' _ ↦ Finset.sum_eq_zero fun a' _ ↦ ?_
    have hfst : ((rewardSubmeasure κ sa.1 sa.2 s').prod (η (s', a'))).map
        (fun rz : ℝ × ℝ ↦ rz.1 + 0 * rz.2) = rewardSubmeasure κ sa.1 sa.2 s' := by
      simp_rw [zero_mul, add_zero]; rw [Measure.map_fst_prod, measure_univ, one_smul]
    rw [hfst, rewardSubmeasure_compl_Icc_eq_zero κ hκ_supp, mul_zero]
  · rw [hasFiniteCramerNorm_iff]
    let a := min Rmin 0; let b := max Rmax 0
    have hmem_shift : ∀ (R : ℝ) (p : S × A),
        MemLp (fun x ↦ |centeredCdf (η p) ((x - R) / γ)|) 2 volume := fun R p ↦ by
      have hm : Measurable (fun x ↦ |centeredCdf (η p) ((x - R) / γ)|) :=
        continuous_abs.measurable.comp ((measurable_centeredCdf _).comp (by fun_prop))
      refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_
      simpa only [sq_abs] using (((hasFiniteCramerNorm_iff_integrable_sq _).mp (hη p)).comp_div
        hγ_pos.ne').comp_sub_right R
    have hmem_mid : MemLp ((Set.Ico a b).indicator (fun _ ↦ (1 : ℝ))) 2 volume :=
      memLp_indicator_const 2 measurableSet_Ico.nullMeasurableSet 1
        (.inr (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne))
    have hg : MemLp (fun x ↦ (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) x +
        (∑ p : S × A, |centeredCdf (η p) ((x - Rmin) / γ)|) +
          ∑ p : S × A, |centeredCdf (η p) ((x - Rmax) / γ)|) 2 volume :=
      (hmem_mid.add (memLp_finset_sum_real Finset.univ _ fun p _ ↦ hmem_shift Rmin p)).add
        (memLp_finset_sum_real Finset.univ _ fun p _ ↦ hmem_shift Rmax p)
    refine hg.mono' (measurable_centeredCdf _).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    have hw_le : ∀ p : S × A, (π p.1 p.2).toReal * stateTransProb κ sa.1 sa.2 p.1 ≤ 1 := fun p ↦ by
      have hπ : (π p.1 p.2).toReal ≤ 1 :=
        (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans_eq ENNReal.toReal_one
      have hst : stateTransProb κ sa.1 sa.2 p.1 ≤ 1 := by
        simpa using Finset.single_le_sum (fun s' _ ↦ stateTransProb_nonneg κ sa.1 sa.2 s')
          (Finset.mem_univ p.1)
      nlinarith [ENNReal.toReal_nonneg (a := π p.1 p.2), stateTransProb_nonneg κ sa.1 sa.2 p.1]
    have hsum_nn1 : 0 ≤ ∑ p : S × A, |centeredCdf (η p) ((x - Rmin) / γ)| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hsum_nn2 : 0 ≤ ∑ p : S × A, |centeredCdf (η p) ((x - Rmax) / γ)| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hind_nn : 0 ≤ (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) x :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
    by_cases hxa : x < a
    · have hx0 : ¬ 0 ≤ x := not_le.mpr (hxa.trans_le (min_le_right Rmin 0))
      have hxr : ¬ 0 ≤ (x - Rmin) / γ :=
        not_le.mpr (div_neg_of_neg_of_pos (sub_neg.mpr (hxa.trans_le (min_le_left _ _))) hγ_pos)
      have hbd : cdf (distBellmanOp κ π γ η sa) x ≤
          ∑ p : S × A, |centeredCdf (η p) ((x - Rmin) / γ)| := by
        rw [cdf_distBellmanOp_of_pos κ π hγ_pos η sa x, Fintype.sum_prod_type]
        refine Finset.sum_le_sum fun s' _ ↦ Finset.sum_le_sum fun a' _ ↦ ?_
        have hae : ∀ᵐ r ∂rewardSubmeasure κ sa.1 sa.2 s',
            cdf (η (s', a')) ((x - r) / γ) ≤ cdf (η (s', a')) ((x - Rmin) / γ) := by
          filter_upwards [ae_iff.mpr (rewardSubmeasure_compl_Icc_eq_zero κ hκ_supp sa.1 sa.2 s')]
            with r hr
          exact monotone_cdf _ (div_le_div_of_nonneg_right (sub_le_sub_left hr.1 x) hγ_pos.le)
        have hint_le : ∫ r, cdf (η (s', a')) ((x - r) / γ) ∂(rewardSubmeasure κ sa.1 sa.2 s') ≤
            stateTransProb κ sa.1 sa.2 s' * cdf (η (s', a')) ((x - Rmin) / γ) := by
          refine (integral_mono_ae (integrable_cdf_affine _) (integrable_const _) hae).trans_eq ?_
          rw [integral_const, smul_eq_mul, rewardSubmeasure_real_univ]
        have hcc : cdf (η (s', a')) ((x - Rmin) / γ) ≤
            |centeredCdf (η (s', a')) ((x - Rmin) / γ)| := by
          rw [centeredCdf_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hxr, sub_zero]
          exact le_abs_self _
        nlinarith [ENNReal.toReal_nonneg (a := π s' a'), cdf_nonneg (η (s', a')) ((x - Rmin) / γ),
          hw_le (s', a')]
      rw [Real.norm_eq_abs, centeredCdf_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hx0,
        sub_zero, abs_of_nonneg (cdf_nonneg _ _)]
      linarith
    · push Not at hxa
      by_cases hxb : x < b
      · have h1 : ‖centeredCdf (distBellmanOp κ π γ η sa) x‖ ≤ 1 := abs_centeredCdf_le_one _ _
        rw [Set.indicator_of_mem (Set.mem_Ico.mpr ⟨hxa, hxb⟩)] at hind_nn ⊢; linarith
      · push Not at hxb
        have hx0 : 0 ≤ x := (le_max_right Rmax 0).trans hxb
        have hxr : 0 ≤ (x - Rmax) / γ :=
          div_nonneg (sub_nonneg.mpr ((le_max_left Rmax 0).trans hxb)) hγ_pos.le
        have hbd : 1 - cdf (distBellmanOp κ π γ η sa) x ≤
            ∑ p : S × A, |centeredCdf (η p) ((x - Rmax) / γ)| := by
          have h1 : ∑ s' : S, ∑ a' : A, (π s' a').toReal * stateTransProb κ sa.1 sa.2 s' = 1 :=
            (Fintype.sum_prod_type _).symm.trans (sum_sa_weight_eq_one κ π sa)
          rw [← h1, cdf_distBellmanOp_of_pos κ π hγ_pos η sa x, ← Finset.sum_sub_distrib,
            Fintype.sum_prod_type]
          refine Finset.sum_le_sum fun s' _ ↦ by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_le_sum fun a' _ ↦ ?_
            have hsub_eq : (π s' a').toReal * stateTransProb κ sa.1 sa.2 s' - (π s' a').toReal *
                ∫ r, cdf (η (s', a')) ((x - r) / γ) ∂(rewardSubmeasure κ sa.1 sa.2 s') =
                (π s' a').toReal * ∫ r, (1 - cdf (η (s', a')) ((x - r) / γ))
                  ∂(rewardSubmeasure κ sa.1 sa.2 s') := by
              rw [integral_sub (integrable_const _) (integrable_cdf_affine _), integral_const,
                smul_eq_mul, mul_one, rewardSubmeasure_real_univ, mul_sub]
            rw [hsub_eq]
            have hae : ∀ᵐ r ∂rewardSubmeasure κ sa.1 sa.2 s',
                1 - cdf (η (s', a')) ((x - r) / γ) ≤
                  1 - cdf (η (s', a')) ((x - Rmax) / γ) := by
              filter_upwards [ae_iff.mpr
                (rewardSubmeasure_compl_Icc_eq_zero κ hκ_supp sa.1 sa.2 s')] with r hr
              linarith [monotone_cdf (η (s', a'))
                (div_le_div_of_nonneg_right (sub_le_sub_left hr.2 x) hγ_pos.le)]
            have hint_le : ∫ r, (1 - cdf (η (s', a')) ((x - r) / γ))
                  ∂(rewardSubmeasure κ sa.1 sa.2 s') ≤
                stateTransProb κ sa.1 sa.2 s' * (1 - cdf (η (s', a')) ((x - Rmax) / γ)) := by
              refine (integral_mono_ae ((integrable_const _).sub (integrable_cdf_affine _))
                (integrable_const _) hae).trans_eq ?_
              rw [integral_const, smul_eq_mul, rewardSubmeasure_real_univ]
            have hcc : 1 - cdf (η (s', a')) ((x - Rmax) / γ) ≤
                |centeredCdf (η (s', a')) ((x - Rmax) / γ)| := by
              rw [centeredCdf_apply, ite_eq_left_iff.mpr fun h ↦ absurd hxr h, ← abs_neg,
                neg_sub]
              exact le_abs_self _
            nlinarith [ENNReal.toReal_nonneg (a := π s' a'),
              sub_nonneg.mpr (cdf_le_one (η (s', a')) ((x - Rmax) / γ)), hw_le (s', a')]
        have hnorm : ‖centeredCdf (distBellmanOp κ π γ η sa) x‖ =
            1 - cdf (distBellmanOp κ π γ η sa) x := by
          rw [Real.norm_eq_abs, centeredCdf_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx0 h,
            ← abs_neg, neg_sub, abs_of_nonneg (sub_nonneg.mpr (cdf_le_one _ _))]
        linarith

private lemma integrable_cdf_sub_affine (μ ν : Measure ℝ) (γ z : ℝ) (ρ : Measure ℝ)
    [IsFiniteMeasure ρ] :
    Integrable (fun r ↦ cdf μ ((z - r) / γ) - cdf ν ((z - r) / γ)) ρ ∧
      Integrable (fun r ↦ (cdf μ ((z - r) / γ) - cdf ν ((z - r) / γ)) ^ 2) ρ := by
  have hm : Measurable (fun r ↦ cdf μ ((z - r) / γ) - cdf ν ((z - r) / γ)) :=
    ((monotone_cdf _).measurable.comp (by fun_prop)).sub
      ((monotone_cdf _).measurable.comp (by fun_prop))
  refine ⟨Integrable.of_bound hm.aestronglyMeasurable 2 (Eventually.of_forall fun r ↦ abs_le.mpr
      ⟨by linarith [cdf_nonneg μ ((z - r) / γ), cdf_le_one ν ((z - r) / γ)],
        by linarith [cdf_le_one μ ((z - r) / γ), cdf_nonneg ν ((z - r) / γ)]⟩),
    Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable 4 (Eventually.of_forall fun r ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [cdf_nonneg μ ((z - r) / γ), cdf_le_one μ ((z - r) / γ),
        cdf_nonneg ν ((z - r) / γ), cdf_le_one ν ((z - r) / γ)])⟩

private lemma integrable_and_cramerDistSq_distBellmanOp_le {S A : Type*} [Fintype S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [Fintype A]
    (κ : S → A → Measure (ℝ × S)) [∀ s a, IsProbabilityMeasure (κ s a)]
    (π : S → PMF A) {γ : ℝ} (hγ : 0 ≤ γ) (η η' : S × A → Measure ℝ)
    [∀ sa, IsProbabilityMeasure (η sa)] [∀ sa, IsProbabilityMeasure (η' sa)]
    (hη : ∀ sa, HasFiniteCramerNorm (η sa)) (hη' : ∀ sa, HasFiniteCramerNorm (η' sa))
    (sa : S × A) :
    Integrable (fun z ↦ (cdf (distBellmanOp κ π γ η sa) z -
        cdf (distBellmanOp κ π γ η' sa) z) ^ 2) volume ∧
      cramerDistSq (distBellmanOp κ π γ η sa) (distBellmanOp κ π γ η' sa) ≤
        γ * supCramerDistSq η η' := by
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · have heq : distBellmanOp κ π 0 η sa = distBellmanOp κ π 0 η' sa := by
      simp only [distBellmanOp_def, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [Measure.map_fst_prod, Measure.map_fst_prod, measure_univ, measure_univ]
    rw [heq]
    exact ⟨by simp only [sub_self, zero_pow two_ne_zero]; exact integrable_zero _ _ _,
      by rw [cramerDistSq_self, zero_mul]⟩
  · have hpoint : ∀ z : ℝ, (cdf (distBellmanOp κ π γ η sa) z -
        cdf (distBellmanOp κ π γ η' sa) z) ^ 2 ≤
        ∑ p : S × A, (π p.1 p.2).toReal *
          ∫ r, (cdf (η p) ((z - r) / γ) - cdf (η' p) ((z - r) / γ)) ^ 2
            ∂(rewardSubmeasure κ sa.1 sa.2 p.1) := fun z ↦ by
      let g : S × A → ℝ → ℝ := fun p r ↦ cdf (η p) ((z - r) / γ) - cdf (η' p) ((z - r) / γ)
      let u : S × A → ℝ := fun p ↦ Real.sqrt ((π p.1 p.2).toReal * stateTransProb κ sa.1 sa.2 p.1)
      let v : S × A → ℝ := fun p ↦ if stateTransProb κ sa.1 sa.2 p.1 = 0 then 0
        else Real.sqrt ((π p.1 p.2).toReal / stateTransProb κ sa.1 sa.2 p.1) *
          ∫ r, g p r ∂(rewardSubmeasure κ sa.1 sa.2 p.1)
      have hμ0 : ∀ s', stateTransProb κ sa.1 sa.2 s' = 0 →
          rewardSubmeasure κ sa.1 sa.2 s' = 0 := fun s' hm ↦ by
        have hu := rewardSubmeasure_univ κ sa.1 sa.2 s'
        rwa [hm, ENNReal.ofReal_zero, Measure.measure_univ_eq_zero] at hu
      have huv : cdf (distBellmanOp κ π γ η sa) z - cdf (distBellmanOp κ π γ η' sa) z =
          ∑ p : S × A, u p * v p := by
        rw [cdf_distBellmanOp_of_pos κ π hγ_pos η sa z,
          cdf_distBellmanOp_of_pos κ π hγ_pos η' sa z, Fintype.sum_prod_type,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a' _ ↦ ?_
        rw [← mul_sub, ← integral_sub (integrable_cdf_affine _) (integrable_cdf_affine _)]
        by_cases hm : stateTransProb κ sa.1 sa.2 s' = 0
        · simp [u, v, hm, hμ0 s' hm]
        · have hm_pos : 0 < stateTransProb κ sa.1 sa.2 s' :=
            lt_of_le_of_ne (stateTransProb_nonneg _ _ _ _) (Ne.symm hm)
          dsimp only [u, v, g]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
          rw [← mul_assoc, ← Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg hm_pos.le)]
          have hrat : (π s' a').toReal * stateTransProb κ sa.1 sa.2 s' *
              ((π s' a').toReal / stateTransProb κ sa.1 sa.2 s') = (π s' a').toReal ^ 2 := by
            field_simp [hm]
          rw [hrat, Real.sqrt_sq ENNReal.toReal_nonneg]
      have hu_sq : ∑ p : S × A, u p ^ 2 = 1 := by
        calc ∑ p : S × A, u p ^ 2
            = ∑ p : S × A, (π p.1 p.2).toReal * stateTransProb κ sa.1 sa.2 p.1 :=
              Finset.sum_congr rfl fun p _ ↦ Real.sq_sqrt
                (mul_nonneg ENNReal.toReal_nonneg (stateTransProb_nonneg _ _ _ _))
          _ = 1 := sum_sa_weight_eq_one κ π sa
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
      rw [← huv, hu_sq, one_mul] at hcs
      refine hcs.trans (Finset.sum_le_sum fun p _ ↦ ?_)
      by_cases hm : stateTransProb κ sa.1 sa.2 p.1 = 0
      · simp [v, hm, hμ0 p.1 hm]
      · have hm_pos : 0 < stateTransProb κ sa.1 sa.2 p.1 :=
          lt_of_le_of_ne (stateTransProb_nonneg _ _ _ _) (Ne.symm hm)
        have hsq := sq_integral_le_measureReal_mul_integral_sq
          (integrable_cdf_sub_affine (η p) (η' p) γ z (rewardSubmeasure κ sa.1 sa.2 p.1)).1
          (integrable_cdf_sub_affine (η p) (η' p) γ z (rewardSubmeasure κ sa.1 sa.2 p.1)).2
        rw [rewardSubmeasure_real_univ] at hsq
        dsimp only [v, g]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm, mul_pow,
          Real.sq_sqrt (div_nonneg ENNReal.toReal_nonneg hm_pos.le)]
        calc ((π p.1 p.2).toReal / stateTransProb κ sa.1 sa.2 p.1) *
              (∫ r, (cdf (η p) ((z - r) / γ) - cdf (η' p) ((z - r) / γ))
                ∂(rewardSubmeasure κ sa.1 sa.2 p.1)) ^ 2
            ≤ ((π p.1 p.2).toReal / stateTransProb κ sa.1 sa.2 p.1) *
                (stateTransProb κ sa.1 sa.2 p.1 * ∫ r, (cdf (η p) ((z - r) / γ) -
                  cdf (η' p) ((z - r) / γ)) ^ 2 ∂(rewardSubmeasure κ sa.1 sa.2 p.1)) :=
              mul_le_mul_of_nonneg_left hsq (div_nonneg ENNReal.toReal_nonneg hm_pos.le)
          _ = (π p.1 p.2).toReal * ∫ r, (cdf (η p) ((z - r) / γ) -
                cdf (η' p) ((z - r) / γ)) ^ 2 ∂(rewardSubmeasure κ sa.1 sa.2 p.1) := by
              field_simp [hm]
    let hfun : (S × A) → ℝ → ℝ → ℝ≥0∞ := fun p z r ↦
      ENNReal.ofReal ((cdf (η p) ((z - r) / γ) - cdf (η' p) ((z - r) / γ)) ^ 2)
    have hh : ∀ p, Measurable (Function.uncurry (hfun p)) := fun p ↦ ENNReal.measurable_ofReal.comp
      ((((monotone_cdf _).measurable.comp (by fun_prop)).sub
        ((monotone_cdf _).measurable.comp (by fun_prop))).pow_const 2)
    have hsec : ∀ p z, ENNReal.ofReal (∫ r, (cdf (η p) ((z - r) / γ) -
          cdf (η' p) ((z - r) / γ)) ^ 2 ∂(rewardSubmeasure κ sa.1 sa.2 p.1)) =
        ∫⁻ r, hfun p z r ∂(rewardSubmeasure κ sa.1 sa.2 p.1) := fun p z ↦
      ofReal_integral_eq_lintegral_ofReal
        (integrable_cdf_sub_affine (η p) (η' p) γ z _).2 (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have htonelli : ∀ p : S × A,
        ∫⁻ z, ENNReal.ofReal (∫ r, (cdf (η p) ((z - r) / γ) - cdf (η' p) ((z - r) / γ)) ^ 2
          ∂(rewardSubmeasure κ sa.1 sa.2 p.1)) ∂volume =
          rewardSubmeasure κ sa.1 sa.2 p.1 Set.univ *
            ENNReal.ofReal (γ * cramerDistSq (η p) (η' p)) := fun p ↦ by
      simp_rw [hsec]; rw [lintegral_lintegral_swap (hh p).aemeasurable]
      have hinner : ∀ r : ℝ, ∫⁻ z, hfun p z r ∂volume =
          ENNReal.ofReal (γ * cramerDistSq (η p) (η' p)) := fun r ↦ by
        have hint_z := (((hη p).integrable_cdf_sub_sq (hη' p)).comp_div hγ_pos.ne').comp_sub_right r
        have heq_z : ∫ z, (cdf (η p) ((z - r) / γ) - cdf (η' p) ((z - r) / γ)) ^ 2 =
            γ * cramerDistSq (η p) (η' p) := by
          let g0 : ℝ → ℝ := fun u ↦ (cdf (η p) u - cdf (η' p) u) ^ 2
          rw [cramerDistSq_apply]
          change (∫ z : ℝ, g0 ((z - r) / γ)) = γ * ∫ u : ℝ, g0 u
          have hsub : (∫ z : ℝ, g0 ((z - r) / γ)) = ∫ z : ℝ, g0 (z / γ) := by
            simpa only [sub_div] using integral_sub_right_eq_self (fun z ↦ g0 (z / γ)) r
          rw [hsub, Measure.integral_comp_div g0 γ, abs_of_pos hγ_pos, smul_eq_mul]
        rw [← heq_z, ofReal_integral_eq_lintegral_ofReal hint_z
          (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      simp_rw [hinner, lintegral_const, mul_comm]
    have hmeas_int : ∀ p : S × A, Measurable (fun z ↦ ENNReal.ofReal (∫ r,
        (cdf (η p) ((z - r) / γ) - cdf (η' p) ((z - r) / γ)) ^ 2
          ∂(rewardSubmeasure κ sa.1 sa.2 p.1))) := fun p ↦ by
      simp_rw [hsec]; exact (hh p).lintegral_prod_right'
    have hl_le : ∫⁻ z, ENNReal.ofReal ((cdf (distBellmanOp κ π γ η sa) z -
          cdf (distBellmanOp κ π γ η' sa) z) ^ 2) ∂volume ≤
        ENNReal.ofReal (γ * supCramerDistSq η η') := by
      calc ∫⁻ z, ENNReal.ofReal ((cdf (distBellmanOp κ π γ η sa) z -
            cdf (distBellmanOp κ π γ η' sa) z) ^ 2) ∂volume
          ≤ ∫⁻ z, ∑ p : S × A, ENNReal.ofReal ((π p.1 p.2).toReal) *
              ENNReal.ofReal (∫ r, (cdf (η p) ((z - r) / γ) - cdf (η' p) ((z - r) / γ)) ^ 2
                ∂(rewardSubmeasure κ sa.1 sa.2 p.1)) ∂volume := by
            refine lintegral_mono fun z ↦ (ENNReal.ofReal_le_ofReal (hpoint z)).trans_eq ?_
            rw [ENNReal.ofReal_sum_of_nonneg fun p _ ↦ mul_nonneg ENNReal.toReal_nonneg
              (integral_nonneg fun _ ↦ sq_nonneg _)]
            exact Finset.sum_congr rfl fun p _ ↦ ENNReal.ofReal_mul ENNReal.toReal_nonneg
        _ = ∑ p : S × A, ENNReal.ofReal ((π p.1 p.2).toReal) *
              (rewardSubmeasure κ sa.1 sa.2 p.1 Set.univ *
                ENNReal.ofReal (γ * cramerDistSq (η p) (η' p))) := by
            refine (lintegral_finsetSum (μ := volume) Finset.univ (f := fun p z ↦
              ENNReal.ofReal ((π p.1 p.2).toReal) * ENNReal.ofReal (∫ r,
                (cdf (η p) ((z - r) / γ) - cdf (η' p) ((z - r) / γ)) ^ 2
                  ∂(rewardSubmeasure κ sa.1 sa.2 p.1)))
              fun p _ ↦ measurable_const.mul (hmeas_int p)).trans
                (Finset.sum_congr rfl fun p _ ↦ ?_)
            rw [lintegral_const_mul _ (hmeas_int p), htonelli p]
        _ ≤ ∑ p : S × A, ENNReal.ofReal ((π p.1 p.2).toReal * stateTransProb κ sa.1 sa.2 p.1) *
              ENNReal.ofReal (γ * supCramerDistSq η η') := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            rw [rewardSubmeasure_univ, ← mul_assoc, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_left (cramerDistSq_le_supCramerDistSq η η' p) hγ_pos.le))
              bot_le
        _ = ENNReal.ofReal (γ * supCramerDistSq η η') := by
            rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun p _ ↦
              mul_nonneg ENNReal.toReal_nonneg (stateTransProb_nonneg _ _ _ _),
              sum_sa_weight_eq_one, ENNReal.ofReal_one, one_mul]
    have hmeas_lhs : Measurable
        (fun z ↦ (cdf (distBellmanOp κ π γ η sa) z - cdf (distBellmanOp κ π γ η' sa) z) ^ 2) :=
      ((monotone_cdf _).measurable.sub (monotone_cdf _).measurable).pow_const 2
    have hl_enorm : (∫⁻ z, ‖(cdf (distBellmanOp κ π γ η sa) z -
        cdf (distBellmanOp κ π γ η' sa) z) ^ 2‖ₑ ∂volume) ≤
        ENNReal.ofReal (γ * supCramerDistSq η η') :=
      (lintegral_mono fun z ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]).trans
        hl_le
    have hint_lhs : Integrable (fun z ↦ (cdf (distBellmanOp κ π γ η sa) z -
        cdf (distBellmanOp κ π γ η' sa) z) ^ 2) volume :=
      ⟨hmeas_lhs.aestronglyMeasurable, lt_of_le_of_lt hl_enorm ENNReal.ofReal_lt_top⟩
    refine ⟨hint_lhs, ?_⟩
    rw [cramerDistSq_apply]
    refine (ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)).symm.trans_le
      (ENNReal.toReal_le_of_le_ofReal (mul_nonneg hγ_pos.le (supCramerDistSq_nonneg η η')) ?_)
    rwa [ofReal_integral_eq_lintegral_ofReal hint_lhs (Eventually.of_forall fun _ ↦ sq_nonneg _)]

private lemma supCramerDistSq_eq_sq_supCramerDist {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] (η η' : S × A → Measure ℝ) :
    supCramerDistSq η η' = supCramerDist η η' ^ 2 := by
  rw [supCramerDistSq_of_nonempty, supCramerDist_of_nonempty]
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun sa _ ↦ ?_) ?_
  · rw [← sq_cramerDist]
    exact pow_le_pow_left₀ (cramerDist_nonneg _ _)
      (Finset.le_sup' (fun p ↦ cramerDist (η p) (η' p)) (Finset.mem_univ sa)) 2
  · obtain ⟨sa, _, hsa⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun sa ↦ cramerDist (η sa) (η' sa))
    rw [hsa, sq_cramerDist]
    exact Finset.le_sup' (fun p ↦ cramerDistSq (η p) (η' p)) (Finset.mem_univ sa)

/-- Remark F.1 (`main.tex:1622-1624`): `distBellmanOp` is a `√γ`-contraction in `supCramerDist`. -/
theorem supCramerDist_distBellmanOp_le {S A : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [Fintype A] [Nonempty S] [Nonempty A]
    (κ : S → A → Measure (ℝ × S)) [∀ s a, IsProbabilityMeasure (κ s a)] (π : S → PMF A)
    {γ : ℝ} (hγ : 0 ≤ γ) (η η' : S × A → Measure ℝ) [∀ sa, IsProbabilityMeasure (η sa)]
    [∀ sa, IsProbabilityMeasure (η' sa)] (hη : ∀ sa, HasFiniteCramerNorm (η sa))
    (hη' : ∀ sa, HasFiniteCramerNorm (η' sa)) :
    supCramerDist (distBellmanOp κ π γ η) (distBellmanOp κ π γ η') ≤
      Real.sqrt γ * supCramerDist η η' := by
  rw [supCramerDist_of_nonempty]
  refine Finset.sup'_le Finset.univ_nonempty _ fun sa _ ↦ ?_
  rw [cramerDist_apply]
  refine (Real.sqrt_le_sqrt
    (integrable_and_cramerDistSq_distBellmanOp_le κ π hγ η η' hη hη' sa).2).trans_eq ?_
  rw [supCramerDistSq_eq_sq_supCramerDist, Real.sqrt_mul hγ,
    Real.sqrt_sq (supCramerDist_nonneg η η')]

/-- Remark F.1 (`main.tex:1622-1624`): `projDistBellmanOp` is a `√γ`-contraction in
`supCramerDist`. -/
theorem supCramerDist_projDistBellmanOp_le {S A : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [Fintype A] [Nonempty S] [Nonempty A] {m : ℕ}
    (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ) (κ : S → A → Measure (ℝ × S))
    [∀ s a, IsProbabilityMeasure (κ s a)] (π : S → PMF A) {γ : ℝ} (hγ : 0 ≤ γ)
    (η η' : S × A → Measure ℝ) [∀ sa, IsProbabilityMeasure (η sa)]
    [∀ sa, IsProbabilityMeasure (η' sa)] (hη : ∀ sa, HasFiniteCramerNorm (η sa))
    (hη' : ∀ sa, HasFiniteCramerNorm (η' sa)) :
    supCramerDist (projDistBellmanOp θ hθ κ π γ η) (projDistBellmanOp θ hθ κ π γ η') ≤
      Real.sqrt γ * supCramerDist η η' := by
  rw [supCramerDist_of_nonempty]
  refine Finset.sup'_le Finset.univ_nonempty _ fun sa _ ↦ ?_
  rw [cramerDist_apply, projDistBellmanOp_def, projDistBellmanOp_def]
  have hbound := integrable_and_cramerDistSq_distBellmanOp_le κ π hγ η η' hη hη' sa
  have hproj := cramerDistSq_categoricalCramerProj_le_intervalIntegral θ hθ
    (distBellmanOp κ π γ η sa) (distBellmanOp κ π γ η' sa)
  have hint_le : ∫ z in θ 0..θ (Fin.last m),
      (cdf (distBellmanOp κ π γ η sa) z - cdf (distBellmanOp κ π γ η' sa) z) ^ 2 ≤
      cramerDistSq (distBellmanOp κ π γ η sa) (distBellmanOp κ π γ η' sa) := by
    rw [intervalIntegral.integral_of_le (hθ.monotone (Fin.zero_le _)), cramerDistSq_apply]
    exact setIntegral_le_integral hbound.1 (Eventually.of_forall fun _ ↦ sq_nonneg _)
  refine (Real.sqrt_le_sqrt (hproj.trans (hint_le.trans hbound.2))).trans_eq ?_
  rw [supCramerDistSq_eq_sq_supCramerDist, Real.sqrt_mul hγ,
    Real.sqrt_sq (supCramerDist_nonneg η η')]

private lemma cramerDist_iterate_le_sum {n j : ℕ} (η : ℕ → Measure ℝ)
    (hnorm : ∀ k, HasFiniteCramerNorm (η k)) (hjk : j ≤ n) :
    cramerDist (η j) (η n) ≤ ∑ t ∈ Finset.Ico j n, cramerDist (η t) (η (t + 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk; clear hjk
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right j d)]
    exact (cramerDist_triangle (hnorm j) (hnorm (j + d)) (hnorm (j + d + 1))).trans
      (add_le_add ih le_rfl)

private lemma hasFiniteCramerNorm_projDistBellmanOp {S A : Type*} [Fintype S] [MeasurableSpace S]
    [Fintype A] {m : ℕ} (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ)
    (κ : S → A → Measure (ℝ × S)) (π : S → PMF A) (γ : ℝ) (η : S × A → Measure ℝ) (sa : S × A) :
    HasFiniteCramerNorm (projDistBellmanOp θ hθ κ π γ η sa) := by
  rw [projDistBellmanOp_def]; exact hasFiniteCramerNorm_categoricalCramerProj θ hθ _

/-- Remark F.1 (`main.tex:1621-1625`): existence and uniqueness of the fixed point
`η_C ∈ F_{C,m+1}^{S × A}` of `projDistBellmanOp` via completeness under `cramerDist`. -/
theorem projDistBellmanOp_unique_fixedPoint {S A : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [Fintype A] {m : ℕ} (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ)
    (κ : S → A → Measure (ℝ × S)) [∀ s a, IsProbabilityMeasure (κ s a)] (π : S → PMF A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ ηC : S × A → Measure ℝ,
      (∀ sa, ηC sa ∈ categoricalFamily θ) ∧
      projDistBellmanOp θ hθ κ π γ ηC = ηC ∧
      ∀ η' : S × A → Measure ℝ, (∀ sa, IsProbabilityMeasure (η' sa)) →
        (∀ sa, HasFiniteCramerNorm (η' sa)) →
        projDistBellmanOp θ hθ κ π γ η' = η' → η' = ηC := by
  by_cases hS : Nonempty S
  · have hA : Nonempty A := by
      by_contra hA; have _ : IsEmpty A := not_nonempty_iff.mp hA
      simpa using sum_pmf_coe (π (Classical.choice hS))
    let p : ℕ → S × A → StdSimplex ℝ≥0 (Fin (m + 1)) := Nat.rec
      (fun _ ↦ StdSimplex.single 0)
      fun _ pn sa ↦ categoricalCramerWeights θ hθ
        (distBellmanOp κ π γ (fun sa' ↦ categoricalSupportMeasure θ (pn sa')) sa)
    let η : ℕ → S × A → Measure ℝ := fun n sa ↦ categoricalSupportMeasure θ (p n sa)
    have hη_prob : ∀ n sa, IsProbabilityMeasure (η n sa) := fun n sa ↦
      instIsProbabilityMeasureCategoricalSupportMeasure θ (p n sa)
    have hη_norm : ∀ n sa, HasFiniteCramerNorm (η n sa) := fun n sa ↦
      hasFiniteCramerNorm_categoricalSupportMeasure θ (p n sa)
    have hη_step : ∀ n, η (n + 1) = projDistBellmanOp θ hθ κ π γ (η n) := fun n ↦ by
      ext1 sa; rw [projDistBellmanOp_def, categoricalCramerProj_def]
    let q : ℝ := Real.sqrt γ
    have hq₀ : 0 ≤ q := Real.sqrt_nonneg γ
    have hq₁ : q < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hγ₁)
    have hstep_le : ∀ n, supCramerDist (η n) (η (n + 1)) ≤ q ^ n * supCramerDist (η 0) (η 1) :=
      fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [hη_step n, hη_step (n + 1)]
          refine (supCramerDist_projDistBellmanOp_le θ hθ κ π hγ₀ (η n) (η (n + 1))
            (hη_norm n) (hη_norm (n + 1))).trans ?_
          rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left ih hq₀
    have hcauchy : ∀ sa : S × A, ∀ ε > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
        cramerDist (η j sa) (η k sa) < ε := fun sa ε hε ↦ by
      let C : ℝ := supCramerDist (η 0) (η 1)
      have hC₀ : 0 ≤ C := supCramerDist_nonneg _ _
      have hbound_le : ∀ j k, j ≤ k →
          cramerDist (η j sa) (η k sa) ≤ q ^ j * (C / (1 - q)) := fun j k hjk ↦ by
        refine (cramerDist_iterate_le_sum (fun n ↦ η n sa) (fun n ↦ hη_norm n sa) hjk).trans ?_
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
        calc ∑ t ∈ Finset.Ico j (j + d), cramerDist (η t sa) (η (t + 1) sa)
            ≤ ∑ t ∈ Finset.Ico j (j + d), q ^ t * C := Finset.sum_le_sum fun t _ ↦
              (cramerDist_le_supCramerDist (η t) (η (t + 1)) sa).trans (hstep_le t)
          _ = q ^ j * (∑ s ∈ Finset.range d, q ^ s) * C := by
              rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
              simp_rw [pow_add, Finset.mul_sum, Finset.sum_mul]
          _ ≤ q ^ j * (1 - q)⁻¹ * C := by
              have hgeom : ∑ s ∈ Finset.range d, q ^ s ≤ (1 - q)⁻¹ := by
                rw [geom_sum_eq hq₁.ne, ← neg_div_neg_eq, neg_sub, neg_sub,
                  div_le_iff₀ (sub_pos.mpr hq₁), inv_mul_cancel₀ (sub_pos.mpr hq₁).ne']
                linarith [pow_nonneg hq₀ d]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hgeom (pow_nonneg hq₀ j)) hC₀
          _ = q ^ j * (C / (1 - q)) := by rw [div_eq_mul_inv]; ring
      obtain ⟨N, hN⟩ := (((by simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁).mul_const (C / (1 - q)) :
        Tendsto (fun j : ℕ ↦ q ^ j * (C / (1 - q))) atTop (𝓝 0)).eventually
          (gt_mem_nhds hε))).exists_forall_of_atTop
      refine ⟨N, fun j hj k hk ↦ ?_⟩
      rcases le_total j k with hjk | hkj
      · exact (hbound_le j k hjk).trans_lt (hN j hj)
      · rw [cramerDist_comm]; exact (hbound_le k j hkj).trans_lt (hN k hk)
    choose p_lim hp_lim using fun sa : S × A ↦
      exists_tendsto_of_cauchy_cramerDist hθ (hcauchy sa)
    let ηC : S × A → Measure ℝ := fun sa ↦ categoricalSupportMeasure θ (p_lim sa)
    have hηC_prob : ∀ sa, IsProbabilityMeasure (ηC sa) := fun sa ↦
      instIsProbabilityMeasureCategoricalSupportMeasure θ (p_lim sa)
    have hηC_norm : ∀ sa, HasFiniteCramerNorm (ηC sa) := fun sa ↦
      hasFiniteCramerNorm_categoricalSupportMeasure θ (p_lim sa)
    have hsup_lim : Tendsto (fun n ↦ supCramerDist (η n) ηC) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using tendsto_finsetSum Finset.univ fun sa _ ↦ (hp_lim sa).2)
        (fun n ↦ supCramerDist_nonneg _ _) (fun n ↦ ?_)
      rw [supCramerDist_of_nonempty]
      exact Finset.sup'_le Finset.univ_nonempty _ fun sa _ ↦
        Finset.single_le_sum (fun x _ ↦ cramerDist_nonneg (η n x) (ηC x)) (Finset.mem_univ sa)
    have hfix : projDistBellmanOp θ hθ κ π γ ηC = ηC := by
      ext1 sa
      have hle_n : ∀ n, cramerDist (projDistBellmanOp θ hθ κ π γ ηC sa) (ηC sa) ≤
          q * supCramerDist ηC (η n) + cramerDist (η (n + 1) sa) (ηC sa) := fun n ↦ by
        refine (cramerDist_triangle (hasFiniteCramerNorm_projDistBellmanOp θ hθ κ π γ ηC sa)
          (hη_norm (n + 1) sa) (hηC_norm sa)).trans (add_le_add ?_ le_rfl)
        rw [hη_step n]
        exact (cramerDist_le_supCramerDist _ _ sa).trans
          (supCramerDist_projDistBellmanOp_le θ hθ κ π hγ₀ ηC (η n) hηC_norm (hη_norm n))
      have hsup_symm : Tendsto (fun n ↦ supCramerDist ηC (η n)) atTop (𝓝 0) := by
        refine hsup_lim.congr fun n ↦ ?_
        rw [supCramerDist_of_nonempty, supCramerDist_of_nonempty]
        congr 1; ext sa; exact cramerDist_comm _ _
      have hrhs : Tendsto (fun n ↦ q * supCramerDist ηC (η n) +
          cramerDist (η (n + 1) sa) (ηC sa)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul hsup_symm).add
          ((hp_lim sa).2.comp (tendsto_add_atTop_nat 1))
      have h0 : cramerDist (projDistBellmanOp θ hθ κ π γ ηC sa) (ηC sa) = 0 :=
        le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hrhs (Eventually.of_forall hle_n))
          (cramerDist_nonneg _ _)
      have _ : IsProbabilityMeasure (projDistBellmanOp θ hθ κ π γ ηC sa) := by
        rw [projDistBellmanOp_def]; infer_instance
      exact (cramerDist_eq_zero_iff (hasFiniteCramerNorm_projDistBellmanOp θ hθ κ π γ ηC sa)
        (hηC_norm sa)).mp h0
    refine ⟨ηC, fun sa ↦ mem_categoricalFamily_iff.mpr ⟨p_lim sa, rfl⟩, hfix,
      fun η' hη'_prob hη'_norm hη'_fix ↦ ?_⟩
    have hcontr : supCramerDist η' ηC ≤ q * supCramerDist η' ηC := by
      conv_lhs => rw [← hη'_fix, ← hfix]
      exact supCramerDist_projDistBellmanOp_le θ hθ κ π hγ₀ η' ηC hη'_norm hηC_norm
    have hsup0 : supCramerDist η' ηC = 0 :=
      le_antisymm (by nlinarith [hq₁, supCramerDist_nonneg η' ηC]) (supCramerDist_nonneg _ _)
    ext1 sa
    exact (cramerDist_eq_zero_iff (hη'_norm sa) (hηC_norm sa)).mp
      (le_antisymm ((cramerDist_le_supCramerDist η' ηC sa).trans_eq hsup0) (cramerDist_nonneg _ _))
  · refine ⟨fun sa ↦ False.elim (hS ⟨sa.1⟩), fun sa ↦ False.elim (hS ⟨sa.1⟩), ?_, ?_⟩
    · ext1 sa; exact False.elim (hS ⟨sa.1⟩)
    · intro η' _ _ _; ext1 sa; exact False.elim (hS ⟨sa.1⟩)

end DistributionalContraction

/-! ### 3. Lemmas F.3 & F.5: Asynchronous Contraction and Fair-Coin Robbins–Monro Thinning -/

section StochasticApproximationAndThinning

/-- Lemma F.3 (`\label{lem:stochastic approximation lemma}`, `main.tex:1645-1666`):
asynchronous sup-norm contractive stochastic approximation converges almost surely to `0`. -/
theorem stochastic_approximation_contraction {Ω I : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype I] {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X F α : ℕ → Ω → I → ℝ} {c : ℕ → Ω → ℝ} {κ K : ℝ}
    (hX0 : ∀ i, StronglyMeasurable[ℱ 0] (fun ω ↦ X 0 ω i))
    (hrec : ∀ n ω i, X (n + 1) ω i = (1 - α n ω i) * X n ω i + α n ω i * F n ω i)
    (hα_adp : ∀ i, StronglyAdapted ℱ (fun n ω ↦ α n ω i))
    (hα_bdd : ∀ n ω i, 0 ≤ α n ω i ∧ α n ω i ≤ 1)
    (hα_ns : ∀ i, ∀ᵐ ω ∂P, ¬ Summable (fun n ↦ α n ω i))
    (hα_sq : ∀ i, ∀ᵐ ω ∂P, Summable (fun n ↦ α n ω i ^ 2))
    (hF_meas : ∀ n i, StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ F n ω i))
    (hF_L2 : ∀ n i, MemLp (fun ω ↦ F n ω i) 2 P)
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hK : 0 ≤ K)
    (hc_zero : ∀ᵐ ω ∂P, Tendsto (fun n ↦ c n ω) atTop (𝓝 0))
    (hmean : ∀ n i, (fun ω ↦ |P[fun ω' ↦ F n ω' i | ℱ n] ω|) ≤ᵐ[P] fun ω ↦ κ * ‖X n ω‖ + c n ω)
    (hvar : ∀ n i, Var[fun ω' ↦ F n ω' i; P | ℱ n] ≤ᵐ[P] fun ω ↦ K * (1 + κ * ‖X n ω‖) ^ 2) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 0) :=
  tendsto_zero_asynchronous_contraction hX0 hrec
    (fun i ↦ isAdaptedRobbinsMonro_iff.mpr ⟨hα_adp i, fun n ω ↦ hα_bdd n ω i, hα_ns i, hα_sq i⟩)
    hF_meas hF_L2 hκ0 hκ1 hK hc_zero hmean hvar

/-- Lemma F.5 (`\label{lem:RM}`, `main.tex:1682-1714`, independent fair-Bernoulli form):
multiplying an independent Robbins–Monro sequence `(α_t)` by i.i.d. Bernoulli(1/2) indicators
`(Y_t)` preserves the almost-sure Robbins–Monro step-size conditions. -/
theorem robbinsMonro_mul_bernoulli_half {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {α Y : ℕ → Ω → ℝ}
    (hα_meas : ∀ n, Measurable (α n)) (hα_nn : ∀ᵐ ω ∂P, ∀ n, 0 ≤ α n ω)
    (hα_ns : ∀ᵐ ω ∂P, ¬ Summable (fun n ↦ α n ω))
    (hα_sq : ∀ᵐ ω ∂P, Summable (fun n ↦ α n ω ^ 2))
    (hY_meas : ∀ n, Measurable (Y n)) (hY_indep : iIndepFun Y P)
    (hαY_indep : IndepFun (fun ω n ↦ α n ω) (fun ω n ↦ Y n ω) P)
    (hY_bern : ∀ n, P {ω | Y n ω = 1} = 1 / 2 ∧ P {ω | Y n ω = 0} = 1 / 2) :
    (∀ᵐ ω ∂P, ∀ n, 0 ≤ α n ω * Y n ω) ∧
      (∀ᵐ ω ∂P, ¬ Summable (fun n ↦ α n ω * Y n ω)) ∧
      (∀ᵐ ω ∂P, Summable (fun n ↦ (α n ω * Y n ω) ^ 2)) := by
  have hY01 : ∀ n, ∀ᵐ ω ∂P, Y n ω = 0 ∨ Y n ω = 1 := fun n ↦ by
    have hdisj : Disjoint {ω | Y n ω = 0} {ω | Y n ω = 1} := Set.disjoint_left.mpr fun ω h0 h1 ↦ by
      change Y n ω = 0 at h0; change Y n ω = 1 at h1; linarith
    have hunion : P ({ω | Y n ω = 0} ∪ {ω | Y n ω = 1}) = 1 := by
      rw [measure_union hdisj ((hY_meas n) (measurableSet_singleton 1)),
        (hY_bern n).2, (hY_bern n).1, one_div]
      exact ENNReal.inv_two_add_inv_two
    have hcompl : {ω | ¬ (Y n ω = 0 ∨ Y n ω = 1)} = ({ω | Y n ω = 0} ∪ {ω | Y n ω = 1})ᶜ := by
      ext ω; simp
    have hm0 : MeasurableSet {ω | Y n ω = 0} := hY_meas n (measurableSet_singleton 0)
    have hm1 : MeasurableSet {ω | Y n ω = 1} := hY_meas n (measurableSet_singleton 1)
    exact ae_iff.mpr (by
      rw [hcompl, measure_compl (hm0.union hm1) (measure_ne_top P _), measure_univ, hunion,
        tsub_self])
  have hnn : ∀ᵐ ω ∂P, ∀ n, 0 ≤ α n ω * Y n ω := by
    filter_upwards [hα_nn, ae_all_iff.mpr hY01] with ω hαω hYω n
    rcases hYω n with h0 | h1 <;> [rw [h0, mul_zero]; exact mul_nonneg (hαω n) (by linarith)]
  exact ⟨hnn, ae_not_summable_and_summable_sq_mul_bernoulli_half hα_meas hα_nn hα_ns hα_sq
    hY_meas hY_indep hαY_indep hY_bern⟩

/-- Lemma F.5 (`\label{lem:RM}`, `main.tex:1682-1714`, adapted conditional form):
multiplying an `ℱ`-adapted Robbins–Monro schedule `α` by a `[0, 1]`-valued `ℱ (n + 1)`-measurable
coin `Y` with conditional mean `1 / 2` yields an adapted Robbins–Monro schedule with respect to
`natShiftFiltration ℱ 1`. -/
theorem adaptedRobbinsMonro_mul_coin {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {α Y : ℕ → Ω → ℝ}
    (hα : IsAdaptedRobbinsMonro α ℱ P)
    (hY_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Y n))
    (hY_bdd : ∀ n ω, 0 ≤ Y n ω ∧ Y n ω ≤ 1)
    (hY_cond : ∀ n, P[Y n | ℱ n] =ᵐ[P] fun _ ↦ (1 / 2 : ℝ)) :
    IsAdaptedRobbinsMonro (fun n ω ↦ α n ω * Y n ω) (natShiftFiltration ℱ 1) P :=
  hα.mul_condExp_ge hY_meas hY_bdd ⟨1 / 2, by norm_num, fun n ↦ (hY_cond n).symm.le⟩

end StochasticApproximationAndThinning

end Papers.arxiv_2506_19478

end

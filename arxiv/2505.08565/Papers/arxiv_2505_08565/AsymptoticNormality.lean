module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganesh Vishnu Avhad, Ananya Lahiri,
   Sudheesh K. Kattumannil, "On testing the class of symmetry using entropy characterization and
   empirical likelihood approach", arXiv:2505.08565, https://arxiv.org/abs/2505.08565. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2505.08565/README.md.
-/

public import Papers.arxiv_2505_08565.Defs
public import Papers.arxiv_2505_08565.DepartureIdentities
public import Papers.arxiv_2505_08565.EntropyCharacterization
public import Papers.arxiv_2505_08565.UStatAndOrderStat
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Asymptotic Normality and Non-Degenerate Variance

Formalization of Section 3 asymptotic theory (lines 364–425) of Avhad, Lahiri, and Kattumannil
(`arXiv:2505.08565`), "On testing the class of symmetry using entropy characterization and
empirical likelihood approach", proved under standard Lean axioms.

## Main declarations

- `three_mul_uStatProj1_eq_influenceKernel_add`, `asympVariance_eq_nine_mul_variance_uStatProj1`:
  identification of $3 g_1(x)$ with `influenceKernel μ x` up to an additive constant and
  $\sigma^2 = 9\,\mathrm{Var}_\mu(g_1)$ (`\label{thm2}`, lines 364–410).
- `variance_uStatProj1_symmetryKernel_pos`, `asympVariance_pos`: non-degeneracy
  $0 < \mathrm{Var}_\mu(g_1)$ and $0 < \sigma^2$ for every atomless probability measure with
  finite second moment.
- `tendstoInDistribution_symmetryUStat`, `tendstoInDistribution_symmetryUStat_null`,
  `tendstoInDistribution_studentized_symmetryUStat_null`: asymptotic normality of
  $\sqrt{n}(\widehat{\Delta}_n - \Delta)$, null CLT of $\sqrt{n}\widehat{\Delta}_n$, and
  studentized null convergence
  $\sqrt{n}\widehat{\Delta}_n / \widehat{\sigma}_0 \xrightarrow{d} \mathcal{N}(0, 1)$
  (`\label{thm2}`, `\label{cor1}`, lines 419–422).
- `influenceKernel_uniformMeasure_neg_one_one`, `asympVariance_uniformMeasure_neg_one_one`,
  `paperInfluenceKernel`, `counterexample_theorem2_paperInfluenceKernel`: exact evaluation
  $\sigma^2 = 1 / 210$ for $\mathrm{Uniform}(-1, 1)$ and refutation of the unadjusted formula in
  Theorem 2 (`11 / 126 ≠ 1 / 210`).

## Source correspondence

- `three_mul_uStatProj1_eq_influenceKernel_add`, `asympVariance_eq_nine_mul_variance_uStatProj1`,
  `tendstoInDistribution_symmetryUStat`: Theorem 2 (`\label{thm2}`, lines 364–410).
- `tendstoInDistribution_symmetryUStat_null`: Corollary 1 (`\label{cor1}`, lines 413–418).
- `tendstoInDistribution_studentized_symmetryUStat_null`: studentized normal-approximation test
  statistic (lines 419–422).

## Formalization notes

- In Theorem 2 (`\label{thm2}`, line 370), `paperInfluenceKernel` gives variance $11 / 126$ on
  $\mathrm{Uniform}(-1, 1)$, whereas the true asymptotic variance `asympVariance` is $1 / 210$
  (`counterexample_theorem2_paperInfluenceKernel`). See `Papers/arxiv-2505.08565/README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_08565

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Hájek Projection and Influence Function (`\label{thm2}`) -/

section HajekProjection

private lemma symmetryKernel_cons (x : ℝ) (u : Fin 2 → ℝ) :
    symmetryKernel (Fin.cons x u) =
      (1 / 2 : ℝ) * (max x (max (u 0) (u 1)) + min x (min (u 0) (u 1))) -
        (1 / 3 : ℝ) * (x + u 0 + u 1) := by
  rw [symmetryKernel_apply, max_assoc, min_assoc]; rfl

private lemma symmetryKernel_cons_vec (x z₁ z₂ : ℝ) :
    symmetryKernel (Fin.cons x ![z₁, z₂]) =
      (1 / 2 : ℝ) * (max x (max z₁ z₂) + min x (min z₁ z₂)) -
        (1 / 3 : ℝ) * (x + z₁ + z₂) := by
  rw [symmetryKernel_cons]; rfl

private lemma measurable_cdf_local (μ : Measure ℝ) : Measurable (cdf μ) := by
  have heq : (cdf μ : ℝ → ℝ) = fun x ↦ 1 - survivalFun μ x := by
    ext x; rw [survivalFun_def]; ring
  rw [heq]; exact measurable_const.sub (measurable_survivalFun μ)

private lemma measure_Ici_eq_Ioi_local (μ : Measure ℝ) [NullSingletonClass μ] (x : ℝ) :
    μ (Ici x) = μ (Ioi x) := by
  rw [← Ioi_union_left, measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl x))
    (measurableSet_singleton x), measure_singleton, add_zero]

private lemma measure_Iio_eq_Iic_local (μ : Measure ℝ) [NullSingletonClass μ] (x : ℝ) :
    μ (Iio x) = μ (Iic x) := by
  rw [← Iio_union_right, measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl x))
    (measurableSet_singleton x), measure_singleton, add_zero]

private lemma measure_prod_diag_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
  simp [measure_singleton]

private lemma integrable_mul_cdf {μ : Measure ℝ} (hint : Integrable id μ) :
    Integrable (fun y : ℝ ↦ y * cdf μ y) μ := by
  refine hint.norm.mono' (measurable_id.mul (measurable_cdf_local μ)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (cdf_nonneg μ y)]
  exact mul_le_of_le_one_right (abs_nonneg y) (cdf_le_one μ y)

private lemma integral_prod_max_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hint : Integrable id μ) (x : ℝ) :
    ∫ p : ℝ × ℝ, max x (max p.1 p.2) ∂(μ.prod μ) =
      x * (cdf μ x) ^ 2 + 2 * ∫ y in Ioi x, y * cdf μ y ∂μ := by
  let A : Set (ℝ × ℝ) := Iic x ×ˢ Iic x
  let B₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | x < p.1 ∧ p.2 < p.1}
  let B₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | x < p.2 ∧ p.1 < p.2}
  have hA_m : MeasurableSet A := measurableSet_Iic.prod measurableSet_Iic
  have hB₁_m : MeasurableSet B₁ :=
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_snd continuous_fst)).measurableSet
  have hB₂_m : MeasurableSet B₂ :=
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_fst continuous_snd)).measurableSet
  have huniv : (A ∪ B₁) ∪ B₂ =ᵐ[μ.prod μ] univ := by
    filter_upwards [compl_mem_ae_iff.mpr measure_prod_diag_zero] with p hp
    simp only [mem_compl_iff, mem_ofPred_eq] at hp
    refine ⟨fun _ ↦ mem_univ p, fun _ ↦ ?_⟩
    by_cases h1 : p.1 ≤ x ∧ p.2 ≤ x
    · exact Or.inl (Or.inl h1)
    · rcases lt_or_gt_of_ne hp with hlt | hgt
      · exact Or.inr ⟨by by_contra! hle; exact h1 ⟨hlt.le.trans hle, hle⟩, hlt⟩
      · exact Or.inl (Or.inr ⟨by by_contra! hle; exact h1 ⟨hle, hgt.le.trans hle⟩, hgt⟩)
  have hint_max : Integrable (fun p : ℝ × ℝ ↦ max x (max p.1 p.2)) (μ.prod μ) :=
    (integrable_const x).sup ((hint.comp_fst (ν := μ)).sup (hint.comp_snd (μ := μ)))
  have hA_val : ∫ p in A, max x (max p.1 p.2) ∂(μ.prod μ) = x * (cdf μ x) ^ 2 := by
    rw [setIntegral_congr_fun hA_m fun _ hp ↦ max_eq_left (max_le hp.1 hp.2), setIntegral_const,
      Measure.real, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← cdf_eq_real, smul_eq_mul]
    ring
  have hB₁_eq : ∫ p in B₁, max x (max p.1 p.2) ∂(μ.prod μ) = ∫ p in B₁, p.1 ∂(μ.prod μ) :=
    setIntegral_congr_fun hB₁_m fun _ hp ↦ by rw [max_eq_left hp.2.le, max_eq_right hp.1.le]
  have hB₂_eq : ∫ p in B₂, max x (max p.1 p.2) ∂(μ.prod μ) = ∫ p in B₁, p.1 ∂(μ.prod μ) := by
    rw [setIntegral_congr_fun hB₂_m fun _ hp ↦ by
      rw [max_eq_right hp.2.le, max_eq_right hp.1.le]]
    have hmp := Measure.measurePreserving_swap (μ := μ) (ν := μ)
    have hswap : Prod.swap ⁻¹' B₁ = B₂ := by ext ⟨a, b⟩; simp [B₁, B₂]
    have hres := hmp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding
      (fun p : ℝ × ℝ ↦ p.1) B₁
    rw [hswap] at hres
    exact hres
  have hB₁_val : ∫ p in B₁, p.1 ∂(μ.prod μ) = ∫ y in Ioi x, y * cdf μ y ∂μ := by
    rw [← integral_indicator hB₁_m,
      integral_prod (B₁.indicator fun p : ℝ × ℝ ↦ p.1) ((hint.comp_fst (ν := μ)).indicator hB₁_m)]
    have hinner : ∀ y : ℝ, (∫ z, B₁.indicator (fun p : ℝ × ℝ ↦ p.1) (y, z) ∂μ) =
        (Ioi x).indicator (fun w ↦ w * cdf μ w) y := fun y ↦ by
      by_cases hy : x < y
      · have hid : (fun z ↦ B₁.indicator (fun p : ℝ × ℝ ↦ p.1) (y, z)) =
            (Iio y).indicator (fun _ ↦ y) := by ext z; by_cases hzy : z < y <;> simp [B₁, hy, hzy]
        rw [hid, integral_indicator measurableSet_Iio, integral_const, Measure.real,
          Measure.restrict_apply_univ, measure_Iio_eq_Iic_local, ← measureReal_def, ← cdf_eq_real,
          smul_eq_mul, mul_comm, indicator_of_mem (mem_Ioi.mpr hy)]
      · have hid : (fun z ↦ B₁.indicator (fun p : ℝ × ℝ ↦ p.1) (y, z)) = fun _ ↦ (0 : ℝ) := by
          ext z; simp [B₁, hy]
        rw [hid, integral_zero, indicator_of_notMem (mem_Ioi.mpr.mt hy)]
    rw [integral_congr_ae (Filter.Eventually.of_forall hinner),
      integral_indicator measurableSet_Ioi]
  have hAB₁ : Disjoint A B₁ := Set.disjoint_left.mpr fun _ hA hB ↦ not_le_of_gt hB.1 hA.1
  have hAB₂ : Disjoint A B₂ := Set.disjoint_left.mpr fun _ hA hB ↦ not_le_of_gt hB.1 hA.2
  have hB₁₂ : Disjoint B₁ B₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2 h2.2
  rw [← setIntegral_univ, ← setIntegral_congr_set huniv,
    setIntegral_union (hAB₂.union_left hB₁₂) hB₂_m hint_max.integrableOn hint_max.integrableOn,
    setIntegral_union hAB₁ hB₁_m hint_max.integrableOn hint_max.integrableOn,
    hA_val, hB₁_eq, hB₂_eq, hB₁_val]
  ring

private lemma integral_prod_min_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hint : Integrable id μ) (x : ℝ) :
    ∫ p : ℝ × ℝ, min x (min p.1 p.2) ∂(μ.prod μ) =
      x * (1 - cdf μ x) ^ 2 + 2 * ∫ y in Iic x, y * (1 - cdf μ y) ∂μ := by
  let A : Set (ℝ × ℝ) := Ici x ×ˢ Ici x
  let C₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < x ∧ p.1 < p.2}
  let C₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < x ∧ p.2 < p.1}
  have hA_m : MeasurableSet A := measurableSet_Ici.prod measurableSet_Ici
  have hC₁_m : MeasurableSet C₁ :=
    ((isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt continuous_fst continuous_snd)).measurableSet
  have hC₂_m : MeasurableSet C₂ :=
    ((isOpen_lt continuous_snd continuous_const).inter
      (isOpen_lt continuous_snd continuous_fst)).measurableSet
  have huniv : (A ∪ C₁) ∪ C₂ =ᵐ[μ.prod μ] univ := by
    filter_upwards [compl_mem_ae_iff.mpr measure_prod_diag_zero] with p hp
    simp only [mem_compl_iff, mem_ofPred_eq] at hp
    refine ⟨fun _ ↦ mem_univ p, fun _ ↦ ?_⟩
    by_cases h1 : x ≤ p.1 ∧ x ≤ p.2
    · exact Or.inl (Or.inl h1)
    · rcases lt_or_gt_of_ne hp with hlt | hgt
      · exact Or.inl (Or.inr ⟨by by_contra! hle; exact h1 ⟨hle, hle.trans hlt.le⟩, hlt⟩)
      · exact Or.inr ⟨by by_contra! hle; exact h1 ⟨hle.trans hgt.le, hle⟩, hgt⟩
  have hint_min : Integrable (fun p : ℝ × ℝ ↦ min x (min p.1 p.2)) (μ.prod μ) :=
    (integrable_const x).inf ((hint.comp_fst (ν := μ)).inf (hint.comp_snd (μ := μ)))
  have hA_val : ∫ p in A, min x (min p.1 p.2) ∂(μ.prod μ) = x * (1 - cdf μ x) ^ 2 := by
    rw [setIntegral_congr_fun hA_m fun _ hp ↦ min_eq_left (le_min hp.1 hp.2), setIntegral_const,
      Measure.real, Measure.prod_prod, ENNReal.toReal_mul, measure_Ici_eq_Ioi_local,
      ← measureReal_def, Measure.measureReal_Ioi_eq_one_sub_cdf, smul_eq_mul]
    ring
  have hC₁_eq : ∫ p in C₁, min x (min p.1 p.2) ∂(μ.prod μ) = ∫ p in C₁, p.1 ∂(μ.prod μ) :=
    setIntegral_congr_fun hC₁_m fun _ hp ↦ by rw [min_eq_left hp.2.le, min_eq_right hp.1.le]
  have hC₂_eq : ∫ p in C₂, min x (min p.1 p.2) ∂(μ.prod μ) = ∫ p in C₁, p.1 ∂(μ.prod μ) := by
    rw [setIntegral_congr_fun hC₂_m fun _ hp ↦ by
      rw [min_eq_right hp.2.le, min_eq_right hp.1.le]]
    have hmp := Measure.measurePreserving_swap (μ := μ) (ν := μ)
    have hswap : Prod.swap ⁻¹' C₁ = C₂ := by ext ⟨a, b⟩; simp [C₁, C₂]
    have hres := hmp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding
      (fun p : ℝ × ℝ ↦ p.1) C₁
    rw [hswap] at hres
    exact hres
  have hC₁_val : ∫ p in C₁, p.1 ∂(μ.prod μ) = ∫ y in Iic x, y * (1 - cdf μ y) ∂μ := by
    rw [← integral_indicator hC₁_m,
      integral_prod (C₁.indicator fun p : ℝ × ℝ ↦ p.1) ((hint.comp_fst (ν := μ)).indicator hC₁_m)]
    have hinner : ∀ y : ℝ, (∫ z, C₁.indicator (fun p : ℝ × ℝ ↦ p.1) (y, z) ∂μ) =
        (Iio x).indicator (fun w ↦ w * (1 - cdf μ w)) y := fun y ↦ by
      by_cases hy : y < x
      · have hid : (fun z ↦ C₁.indicator (fun p : ℝ × ℝ ↦ p.1) (y, z)) =
            (Ioi y).indicator (fun _ ↦ y) := by ext z; by_cases hyz : y < z <;> simp [C₁, hy, hyz]
        rw [hid, integral_indicator measurableSet_Ioi, integral_const, Measure.real,
          Measure.restrict_apply_univ, ← measureReal_def, Measure.measureReal_Ioi_eq_one_sub_cdf,
          smul_eq_mul, mul_comm, indicator_of_mem (mem_Iio.mpr hy)]
      · have hid : (fun z ↦ C₁.indicator (fun p : ℝ × ℝ ↦ p.1) (y, z)) = fun _ ↦ (0 : ℝ) := by
          ext z; simp [C₁, hy]
        rw [hid, integral_zero, indicator_of_notMem (mem_Iio.mpr.mt hy)]
    rw [integral_congr_ae (Filter.Eventually.of_forall hinner),
      integral_indicator measurableSet_Iio, setIntegral_congr_set Iio_ae_eq_Iic]
  have hAC₁ : Disjoint A C₁ := Set.disjoint_left.mpr fun _ hA hC ↦ not_le_of_gt hC.1 hA.1
  have hAC₂ : Disjoint A C₂ := Set.disjoint_left.mpr fun _ hA hC ↦ not_le_of_gt hC.1 hA.2
  have hC₁₂ : Disjoint C₁ C₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2 h2.2
  rw [← setIntegral_univ, ← setIntegral_congr_set huniv,
    setIntegral_union (hAC₂.union_left hC₁₂) hC₂_m hint_min.integrableOn hint_min.integrableOn,
    setIntegral_union hAC₁ hC₁_m hint_min.integrableOn hint_min.integrableOn,
    hA_val, hC₁_eq, hC₂_eq, hC₁_val]
  ring

/-- Identification of $3 g_1(x)$ with the influence function `influenceKernel μ x` up to an
additive constant (Theorem 2, `\label{thm2}`, lines 364–410). -/
theorem three_mul_uStatProj1_eq_influenceKernel_add {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hμ2 : MemLp id 2 μ) (x : ℝ) :
    3 * uStatProj1 μ symmetryKernel x =
      influenceKernel μ x +
        (3 * ∫ y, y * cdf μ y ∂μ - 2 * ∫ y, y ∂μ - 3 * departureDelta μ) := by
  have hint : Integrable id μ := hμ2.integrable one_le_two
  have hint_mcdf : Integrable (fun y : ℝ ↦ y * cdf μ y) μ := integrable_mul_cdf hint
  let μ₂ : Measure (ℝ × ℝ) := μ.prod μ
  have hp1 : Integrable (fun p : ℝ × ℝ ↦ p.1) μ₂ := hint.comp_fst (ν := μ)
  have hp2 : Integrable (fun p : ℝ × ℝ ↦ p.2) μ₂ := hint.comp_snd (μ := μ)
  have hmax : Integrable (fun p : ℝ × ℝ ↦ max x (max p.1 p.2)) μ₂ :=
    (integrable_const x).sup (hp1.sup hp2)
  have hmin : Integrable (fun p : ℝ × ℝ ↦ min x (min p.1 p.2)) μ₂ :=
    (integrable_const x).inf (hp1.inf hp2)
  have hsum : Integrable (fun p : ℝ × ℝ ↦ x + p.1 + p.2) μ₂ :=
    ((integrable_const x).add hp1).add hp2
  have hmp := measurePreserving_finTwoArrow μ
  rw [uStatProj1_eq_integral_finCons μ symmetryKernel x, ← departureDelta_eq_uStatMean hint]
  simp_rw [symmetryKernel_cons]
  rw [show (fun u : Fin 2 → ℝ ↦
        (1 / 2 : ℝ) * (max x (max (u 0) (u 1)) + min x (min (u 0) (u 1))) -
          (1 / 3 : ℝ) * (x + u 0 + u 1)) =
      fun u ↦ ((fun p : ℝ × ℝ ↦
        (1 / 2 : ℝ) * (max x (max p.1 p.2) + min x (min p.1 p.2)) -
          (1 / 3 : ℝ) * (x + p.1 + p.2)) (MeasurableEquiv.finTwoArrow u)) from rfl,
    hmp.integral_comp' (g := fun p : ℝ × ℝ ↦
      (1 / 2 : ℝ) * (max x (max p.1 p.2) + min x (min p.1 p.2)) -
        (1 / 3 : ℝ) * (x + p.1 + p.2)),
    integral_sub
      (f := fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * (max x (max p.1 p.2) + min x (min p.1 p.2)))
      (g := fun p : ℝ × ℝ ↦ (1 / 3 : ℝ) * (x + p.1 + p.2))
      ((hmax.add hmin).const_mul (1 / 2 : ℝ)) (hsum.const_mul (1 / 3 : ℝ)),
    integral_const_mul, integral_const_mul,
    integral_add (f := fun p : ℝ × ℝ ↦ max x (max p.1 p.2))
      (g := fun p : ℝ × ℝ ↦ min x (min p.1 p.2)) hmax hmin,
    integral_add (f := fun p : ℝ × ℝ ↦ x + p.1) (g := fun p : ℝ × ℝ ↦ p.2)
      ((integrable_const x).add hp1) hp2,
    integral_add (f := fun _ : ℝ × ℝ ↦ x) (g := fun p : ℝ × ℝ ↦ p.1) (integrable_const x) hp1,
    integral_const, probReal_univ, one_smul, integral_prod_max_eq hint x,
    integral_prod_min_eq hint x]
  have hp1_val : ∫ p : ℝ × ℝ, p.1 ∂μ₂ = ∫ y, y ∂μ := by
    rw [integral_prod _ hp1]; simp [integral_const, probReal_univ]
  have hp2_val : ∫ p : ℝ × ℝ, p.2 ∂μ₂ = ∫ y, y ∂μ := by
    rw [integral_prod_symm _ hp2]; simp [integral_const, probReal_univ]
  have hsplit_ioi :
      ∫ y in Ioi x, y * cdf μ y ∂μ =
        (∫ y, y * cdf μ y ∂μ) - ∫ y in Iic x, y * cdf μ y ∂μ := by
    have hadd : (∫ y in Iic x, y * cdf μ y ∂μ) + (∫ y in Ioi x, y * cdf μ y ∂μ) =
        ∫ y, y * cdf μ y ∂μ := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi (a := x) (b := x) le_rfl)
        measurableSet_Ioi hint_mcdf.integrableOn hint_mcdf.integrableOn,
        Iic_union_Ioi, setIntegral_univ]
    linarith
  have hint_id : Integrable (fun y : ℝ ↦ y) μ := hint
  have hsplit_one_sub :
      ∫ y in Iic x, y * (1 - cdf μ y) ∂μ =
        (∫ y in Iic x, y ∂μ) - ∫ y in Iic x, y * cdf μ y ∂μ := by
    have hfun : (fun y : ℝ ↦ y * (1 - cdf μ y)) = fun y ↦ y - y * cdf μ y := by ext y; ring
    rw [hfun, integral_sub hint_id.integrableOn hint_mcdf.integrableOn]
  have hsplit_inf :
      ∫ y in Iic x, y * (1 - 2 * cdf μ y) ∂μ =
        (∫ y in Iic x, y ∂μ) - 2 * ∫ y in Iic x, y * cdf μ y ∂μ := by
    have hfun : (fun y : ℝ ↦ y * (1 - 2 * cdf μ y)) = fun y ↦ y - 2 * (y * cdf μ y) := by
      ext y; ring
    rw [hfun, integral_sub hint_id.integrableOn (hint_mcdf.const_mul 2).integrableOn,
      integral_const_mul]
  rw [hp1_val, hp2_val, hsplit_ioi, hsplit_one_sub, influenceKernel_def, hsplit_inf]
  ring

/-- Equality $\sigma^2 = 9\,\mathrm{Var}_\mu(g_1)$ (`\label{thm2}`, lines 364–410). -/
theorem asympVariance_eq_nine_mul_variance_uStatProj1 {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hμ2 : MemLp id 2 μ) :
    asympVariance μ = (3 : ℝ) ^ 2 * Var[uStatProj1 μ symmetryKernel; μ] := by
  let C : ℝ := 3 * ∫ y, y * cdf μ y ∂μ - 2 * ∫ y, y ∂μ - 3 * departureDelta μ
  have hfun : influenceKernel μ = fun x ↦ 3 * uStatProj1 μ symmetryKernel x - C := by
    ext x
    have h := three_mul_uStatProj1_eq_influenceKernel_add hμ2 x
    dsimp only [C]
    linarith
  have hmeas : AEStronglyMeasurable (fun x ↦ 3 * uStatProj1 μ symmetryKernel x) μ :=
    ((integrable_uStatProj1 μ ((memLp_two_symmetryKernel hμ2).integrable one_le_two)).const_mul
      3).aestronglyMeasurable
  rw [asympVariance_def, hfun, variance_sub_const hmeas C, variance_const_mul]

/-- Nonnegativity of `asympVariance μ` for any real measure `μ`. -/
theorem asympVariance_nonneg (μ : Measure ℝ) : 0 ≤ asympVariance μ := by
  rw [asympVariance_def]
  exact variance_nonneg _ _

end HajekProjection

/-! ### 2. Non-Degeneracy of Asymptotic Variance -/

section VariancePositivity

private lemma kernel_cons_sub_le {x y z₁ z₂ : ℝ} (hxy : x ≤ y) :
    symmetryKernel (Fin.cons y ![z₁, z₂]) - symmetryKernel (Fin.cons x ![z₁, z₂]) ≤
      (1 / 6 : ℝ) * (y - x) := by
  rw [symmetryKernel_cons_vec, symmetryKernel_cons_vec]
  set zmax := max z₁ z₂
  set zmin := min z₁ z₂
  have hz : zmin ≤ zmax := min_le_max
  have hbound : (max y zmax - max x zmax) + (min y zmin - min x zmin) ≤ y - x := by
    rcases le_total zmax x with h1 | h1
    · rw [max_eq_left (h1.trans hxy), max_eq_left h1,
        min_eq_right (hz.trans (h1.trans hxy)), min_eq_right (hz.trans h1)]
      linarith
    · rcases le_total y zmax with h2 | h2
      · rw [max_eq_right h2, max_eq_right h1, sub_self, zero_add]
        rcases le_total zmin x with h3 | h3
        · rw [min_eq_right (h3.trans hxy), min_eq_right h3]; linarith
        · rcases le_total y zmin with h4 | h4
          · rw [min_eq_left h4, min_eq_left h3]
          · rw [min_eq_right h4, min_eq_left h3]; linarith
      · rw [max_eq_left h2, max_eq_right h1]
        rcases le_total zmin x with h3 | h3
        · rw [min_eq_right (h3.trans hxy), min_eq_right h3]; linarith
        · rw [min_eq_right (hz.trans h2), min_eq_left h3]; linarith
  linarith

private lemma kernel_cons_sub_eq_neg_third {x y z₁ z₂ : ℝ} (hxy : x ≤ y)
    (hmem : (z₁, z₂) ∈ (Iic x ×ˢ Ici y) ∪ (Ici y ×ˢ Iic x)) :
    symmetryKernel (Fin.cons y ![z₁, z₂]) - symmetryKernel (Fin.cons x ![z₁, z₂]) =
      -(1 / 3 : ℝ) * (y - x) := by
  rw [symmetryKernel_cons_vec, symmetryKernel_cons_vec]
  rcases hmem with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
  · rw [max_eq_right (hz1.trans (hxy.trans hz2)), min_eq_left (hz1.trans (hxy.trans hz2)),
      max_eq_right hz2, max_eq_right (hxy.trans hz2), min_eq_right (hz1.trans hxy),
      min_eq_right hz1]
    ring
  · rw [max_eq_left (hz2.trans (hxy.trans hz1)), min_eq_right (hz2.trans (hxy.trans hz1)),
      max_eq_right hz1, max_eq_right (hxy.trans hz1), min_eq_right (hz2.trans hxy),
      min_eq_right hz2]
    ring

private lemma uStatProj1_sub_le_of_cdf_bounds {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hμ2 : MemLp id 2 μ) {x y : ℝ} (hxy : x < y)
    (hx : (9 / 20 : ℝ) ≤ cdf μ x) (hy : cdf μ y ≤ (11 / 20 : ℝ)) :
    uStatProj1 μ symmetryKernel y - uStatProj1 μ symmetryKernel x ≤
      -(43 / 1200 : ℝ) * (y - x) := by
  have hint : Integrable id μ := hμ2.integrable one_le_two
  let μ₂ : Measure (ℝ × ℝ) := μ.prod μ
  have hmp := measurePreserving_finTwoArrow μ
  have hint_ker : ∀ z : ℝ,
      Integrable (fun u : Fin 2 → ℝ ↦ symmetryKernel (Fin.cons z u)) (Measure.pi fun _ ↦ μ) := by
    intro z
    simp_rw [symmetryKernel_cons]
    have h0 : Integrable (fun u : Fin 2 → ℝ ↦ u 0) (Measure.pi fun _ ↦ μ) :=
      (measurePreserving_eval (fun _ : Fin 2 ↦ μ) 0).integrable_comp_of_integrable hint
    have h1 : Integrable (fun u : Fin 2 → ℝ ↦ u 1) (Measure.pi fun _ ↦ μ) :=
      (measurePreserving_eval (fun _ : Fin 2 ↦ μ) 1).integrable_comp_of_integrable hint
    exact ((((integrable_const z).sup (h0.sup h1)).add
      ((integrable_const z).inf (h0.inf h1))).const_mul (1 / 2 : ℝ)).sub
      ((((integrable_const z).add h0).add h1).const_mul (1 / 3 : ℝ))
  rw [uStatProj1_eq_integral_finCons μ symmetryKernel y,
    uStatProj1_eq_integral_finCons μ symmetryKernel x]
  have hsub_eq : (∫ u, symmetryKernel (Fin.cons y u) ∂Measure.pi fun _ ↦ μ) - uStatMean μ
        symmetryKernel -
      ((∫ u, symmetryKernel (Fin.cons x u) ∂Measure.pi fun _ ↦ μ) - uStatMean μ symmetryKernel) =
      ∫ p : ℝ × ℝ,
        (symmetryKernel (Fin.cons y ![p.1, p.2]) - symmetryKernel (Fin.cons x ![p.1, p.2]))
        ∂μ₂ := by
    rw [sub_sub_sub_cancel_right, ← integral_sub (hint_ker y) (hint_ker x)]
    have harg : ∀ u : Fin 2 → ℝ,
        symmetryKernel (Fin.cons y u) - symmetryKernel (Fin.cons x u) =
          (fun p : ℝ × ℝ ↦ symmetryKernel (Fin.cons y ![p.1, p.2]) -
            symmetryKernel (Fin.cons x ![p.1, p.2])) (MeasurableEquiv.finTwoArrow u) := by
      intro u
      change symmetryKernel (Fin.cons y u) - symmetryKernel (Fin.cons x u) =
        symmetryKernel (Fin.cons y ![u 0, u 1]) - symmetryKernel (Fin.cons x ![u 0, u 1])
      rw [show ![u 0, u 1] = u from by ext i; fin_cases i <;> rfl]
    rw [integral_congr_ae (Filter.Eventually.of_forall harg)]
    exact hmp.integral_comp' (g := fun p : ℝ × ℝ ↦
      symmetryKernel (Fin.cons y ![p.1, p.2]) - symmetryKernel (Fin.cons x ![p.1, p.2]))
  rw [hsub_eq]
  let S : Set (ℝ × ℝ) := (Iic x ×ˢ Ici y) ∪ (Ici y ×ˢ Iic x)
  have hS_m : MeasurableSet S :=
    (measurableSet_Iic.prod measurableSet_Ici).union (measurableSet_Ici.prod measurableSet_Iic)
  let B : ℝ × ℝ → ℝ := fun p ↦ if p ∈ S then -(1 / 3 : ℝ) * (y - x) else (1 / 6 : ℝ) * (y - x)
  have hB_m : Measurable B := measurable_const.ite hS_m measurable_const
  have hB_int : Integrable B μ₂ :=
    (memLp_of_bounded (a := -(1 / 3 : ℝ) * (y - x)) (b := (1 / 6 : ℝ) * (y - x))
      (Filter.Eventually.of_forall fun p ↦ by
        dsimp only [B]; split_ifs <;> constructor <;> linarith)
      hB_m.aestronglyMeasurable 1).integrable le_rfl
  have hD_int : Integrable (fun p : ℝ × ℝ ↦
      symmetryKernel (Fin.cons y ![p.1, p.2]) - symmetryKernel (Fin.cons x ![p.1, p.2])) μ₂ := by
    have hcomp := hmp.symm.integrable_comp_of_integrable ((hint_ker y).sub (hint_ker x))
    refine hcomp.congr (Filter.Eventually.of_forall fun p ↦ ?_)
    have hvec : (MeasurableEquiv.finTwoArrow.symm p : Fin 2 → ℝ) = ![p.1, p.2] := by
      ext i; fin_cases i <;> rfl
    dsimp only [Function.comp_apply]
    rw [hvec]
    rfl
  have hmono : ∫ p : ℝ × ℝ,
      (symmetryKernel (Fin.cons y ![p.1, p.2]) - symmetryKernel (Fin.cons x ![p.1, p.2])) ∂μ₂ ≤
      ∫ p : ℝ × ℝ, B p ∂μ₂ := by
    refine integral_mono hD_int hB_int fun p ↦ ?_
    dsimp only [B]
    split_ifs with hp
    · exact (kernel_cons_sub_eq_neg_third hxy.le hp).le
    · exact kernel_cons_sub_le hxy.le
  have hS_disj : Disjoint (Iic x ×ˢ Ici y) (Ici y ×ˢ Iic x) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt hxy (h2.1.trans h1.1)
  have hS_real : μ₂.real S = 2 * cdf μ x * survivalFun μ y := by
    rw [Measure.real, measure_union hS_disj (measurableSet_Ici.prod measurableSet_Iic),
      ENNReal.toReal_add (measure_ne_top μ₂ _) (measure_ne_top μ₂ _),
      Measure.prod_prod, Measure.prod_prod, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def, ← cdf_eq_real, Measure.real, measure_Ici_eq_Ioi_local,
      ← measureReal_def, Measure.measureReal_Ioi_eq_one_sub_cdf, ← survivalFun_def]
    ring
  have hB_val : ∫ p : ℝ × ℝ, B p ∂μ₂ =
      ((1 / 6 : ℝ) - cdf μ x * survivalFun μ y) * (y - x) := by
    have hB_eq : B = fun p ↦ S.indicator (fun _ ↦ -(1 / 3 : ℝ) * (y - x)) p +
        Sᶜ.indicator (fun _ ↦ (1 / 6 : ℝ) * (y - x)) p := by
      ext p; by_cases hp : p ∈ S <;> simp [B, hp]
    rw [hB_eq, integral_add (f := S.indicator fun _ ↦ -(1 / 3 : ℝ) * (y - x))
        (g := Sᶜ.indicator fun _ ↦ (1 / 6 : ℝ) * (y - x))
        ((integrable_const _).indicator hS_m) ((integrable_const _).indicator hS_m.compl),
      integral_indicator hS_m, integral_indicator hS_m.compl, setIntegral_const,
      setIntegral_const, smul_eq_mul, smul_eq_mul, probReal_compl_eq_one_sub hS_m, hS_real]
    ring
  have hsurv : (9 / 20 : ℝ) ≤ survivalFun μ y := by rw [survivalFun_def]; linarith
  have hprod : (81 / 400 : ℝ) ≤ cdf μ x * survivalFun μ y := by nlinarith
  have hsub : (1 / 6 : ℝ) - cdf μ x * survivalFun μ y ≤ -(43 / 1200 : ℝ) := by linarith
  exact hmono.trans (hB_val.symm ▸ mul_le_mul_of_nonneg_right hsub (sub_nonneg.mpr hxy.le))

/-- Strict positivity of the Hájek projection variance $\mathrm{Var}_\mu(g_1) > 0$ for every
atomless probability measure with finite second moment. -/
theorem variance_uStatProj1_symmetryKernel_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hμ2 : MemLp id 2 μ) :
    0 < Var[uStatProj1 μ symmetryKernel; μ] := by
  have hcont : Continuous (cdf μ) := Measure.continuous_cdf_of_noAtoms μ
  obtain ⟨L, hL⟩ := eventually_atBot.mp
    ((tendsto_cdf_atBot μ).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 9 / 20)))
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds (by norm_num : (11 / 20 : ℝ) < 1)))
  have hLR : L ≤ R := by
    by_contra! hgt
    have := monotone_cdf μ hgt.le
    linarith [hL L le_rfl, hR R le_rfl]
  have hivt := intermediate_value_Icc hLR hcont.continuousOn
  obtain ⟨a₀, _, ha₀⟩ := hivt (⟨(hL L le_rfl).le, by linarith [hR R le_rfl]⟩ :
    (9 / 20 : ℝ) ∈ Icc (cdf μ L) (cdf μ R))
  obtain ⟨a₁, _, ha₁⟩ := hivt (⟨by linarith [hL L le_rfl], by linarith [hR R le_rfl]⟩ :
    (47 / 100 : ℝ) ∈ Icc (cdf μ L) (cdf μ R))
  obtain ⟨b₀, _, hb₀⟩ := hivt (⟨by linarith [hL L le_rfl], by linarith [hR R le_rfl]⟩ :
    (53 / 100 : ℝ) ∈ Icc (cdf μ L) (cdf μ R))
  obtain ⟨b₁, _, hb₁⟩ := hivt (⟨by linarith [hL L le_rfl], (hR R le_rfl).le⟩ :
    (11 / 20 : ℝ) ∈ Icc (cdf μ L) (cdf μ R))
  have ha₀₁ : a₀ < a₁ := by by_contra! hle; have := monotone_cdf μ hle; linarith
  have ha₁b₀ : a₁ < b₀ := by by_contra! hle; have := monotone_cdf μ hle; linarith
  have hb₀₁ : b₀ < b₁ := by by_contra! hle; have := monotone_cdf μ hle; linarith
  have hμA : 0 < μ (Ioc a₀ a₁) := by
    have hr : 0 < μ.real (Ioc a₀ a₁) := by
      rw [Measure.measureReal_Ioc_eq_cdf_sub μ ha₀₁.le, ha₀, ha₁]; norm_num
    exact pos_iff_ne_zero.mpr fun h ↦ by simp [Measure.real, h] at hr
  have hμB : 0 < μ (Ioc b₀ b₁) := by
    have hr : 0 < μ.real (Ioc b₀ b₁) := by
      rw [Measure.measureReal_Ioc_eq_cdf_sub μ hb₀₁.le, hb₀, hb₁]; norm_num
    exact pos_iff_ne_zero.mpr fun h ↦ by simp [Measure.real, h] at hr
  refine lt_of_le_of_ne (variance_nonneg _ _) fun hzero ↦ ?_
  have hg2 : MemLp (uStatProj1 μ symmetryKernel) 2 μ :=
    memLp_two_uStatProj1 μ (memLp_two_symmetryKernel hμ2)
  have hae : ∀ᵐ x ∂μ, uStatProj1 μ symmetryKernel x = 0 := by
    filter_upwards [ae_eq_integral_of_variance_eq_zero hg2 hzero.symm] with x hx
    rwa [integral_uStatProj1 μ ((memLp_two_symmetryKernel hμ2).integrable one_le_two)] at hx
  have hnull : μ {x : ℝ | uStatProj1 μ symmetryKernel x ≠ 0} = 0 := ae_iff.mp hae
  have hex_x : ∃ x ∈ Ioc a₀ a₁, uStatProj1 μ symmetryKernel x = 0 := by
    by_contra! hne
    exact hμA.not_ge ((measure_mono fun x hx ↦ hne x hx).trans hnull.le)
  have hex_y : ∃ y ∈ Ioc b₀ b₁, uStatProj1 μ symmetryKernel y = 0 := by
    by_contra! hne
    exact hμB.not_ge ((measure_mono fun y hy ↦ hne y hy).trans hnull.le)
  obtain ⟨x, hxA, hgx⟩ := hex_x
  obtain ⟨y, hyB, hgy⟩ := hex_y
  have hxy : x < y := hxA.2.trans_lt (ha₁b₀.trans hyB.1)
  have hdrop := uStatProj1_sub_le_of_cdf_bounds hμ2 hxy (ha₀ ▸ monotone_cdf μ hxA.1.le)
    (hb₁ ▸ monotone_cdf μ hyB.2)
  have hneg : -(43 / 1200 : ℝ) * (y - x) < 0 :=
    mul_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr hxy)
  linarith

/-- Non-degeneracy of the asymptotic variance $\sigma^2 > 0$ (`\label{thm2}`). -/
theorem asympVariance_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ2 : MemLp id 2 μ) : 0 < asympVariance μ := by
  rw [asympVariance_eq_nine_mul_variance_uStatProj1 hμ2]
  exact mul_pos (by norm_num) (variance_uStatProj1_symmetryKernel_pos hμ2)

end VariancePositivity

/-! ### 3. Asymptotic Normality (`\label{thm2}`, `\label{cor1}`, lines 419–422) -/

section AsymptoticNormalityTheorems

/-- **Theorem 2 (`\label{thm2}`, lines 364–410)**: for any atomless probability distribution $\mu$
with finite second moment, $\sqrt{n}(\widehat{\Delta}_n - \Delta)$ converges in distribution to
$\mathcal{N}(0, \sigma^2)$ with $\sigma^2 = \mathrm{Var}(K(X))$. -/
theorem tendstoInDistribution_symmetryUStat {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hμ2 : MemLp id 2 μ) :
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → ℝ) ↦ √(n : ℝ) * (symmetryUStat x - departureDelta μ))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (gaussianReal 0 (NNReal.mk (asympVariance μ) (asympVariance_nonneg μ))) := by
  have hclt := tendstoInDistribution_orderedUStatistic μ isSymmetricKernel_symmetryKernel
    (memLp_two_symmetryKernel hμ2)
  have hmean : uStatMean μ symmetryKernel = departureDelta μ :=
    (departureDelta_eq_uStatMean (hμ2.integrable one_le_two)).symm
  have hvar :
      NNReal.mk ((((2 : ℕ) : ℝ) + 1) ^ 2 * Var[uStatProj1 μ symmetryKernel; μ])
          (mul_nonneg (sq_nonneg _) (variance_nonneg _ _)) =
        NNReal.mk (asympVariance μ) (asympVariance_nonneg μ) := by
    apply NNReal.coe_injective
    rw [NNReal.coe_mk, NNReal.coe_mk, asympVariance_eq_nine_mul_variance_uStatProj1 hμ2]
    norm_num
  simpa only [symmetryUStat_def, hmean, hvar] using hclt

/-- **Corollary 1 (`\label{cor1}`, lines 413–418)**: under the symmetry null hypothesis
$\mu \in \mathcal{F}_S$, $\sqrt{n}\widehat{\Delta}_n$ converges in distribution to
$\mathcal{N}(0, \sigma^2)$. -/
theorem tendstoInDistribution_symmetryUStat_null {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hμ2 : MemLp id 2 μ) (hsym : IsSymmetricMeasure μ) :
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → ℝ) ↦ √(n : ℝ) * symmetryUStat x)
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (gaussianReal 0 (NNReal.mk (asympVariance μ) (asympVariance_nonneg μ))) := by
  have h0 : departureDelta μ = 0 :=
    (departureDelta_eq_zero_of_isSymmetricMeasure hsym (hμ2.integrable one_le_two)).2
  simpa only [h0, sub_zero] using tendstoInDistribution_symmetryUStat hμ2

/-- **Studentized null CLT (lines 419–422)**: under the symmetry null hypothesis
$\mu \in \mathcal{F}_S$ with finite second moment, if $\widehat{\sigma}_0$ is any measurable
consistent estimator of the null standard deviation $\sigma_0 = \sqrt{\mathrm{asympVariance}\,\mu}$,
then $\sqrt{n}\widehat{\Delta}_n / \widehat{\sigma}_0$ converges in distribution to the standard
normal distribution $\mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_studentized_symmetryUStat_null {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hμ2 : MemLp id 2 μ)
    (hsym : IsSymmetricMeasure μ) (σhat : (n : ℕ) → (Fin n → ℝ) → ℝ)
    (hσhat_meas : ∀ n : ℕ, AEMeasurable (σhat n) (Measure.pi fun _ : Fin n ↦ μ))
    (hσhat_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → ℝ | ε ≤ |σhat n x - √(asympVariance μ)|}) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → ℝ) ↦ √(n : ℝ) * symmetryUStat x / σhat n x)
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ) (gaussianReal 0 1) := by
  have hσ_pos : 0 < √(asympVariance μ) := Real.sqrt_pos.mpr (asympVariance_pos hμ2)
  have hclt := tendstoInDistribution_symmetryUStat_null hμ2 hsym
  let ν : Measure ℝ := gaussianReal 0 (NNReal.mk (asympVariance μ) (asympVariance_nonneg μ))
  have hsq : (⟨(√(asympVariance μ)) ^ 2, sq_nonneg _⟩ : ℝ≥0) =
      NNReal.mk (asympVariance μ) (asympVariance_nonneg μ) := by
    apply NNReal.coe_injective
    exact Real.sq_sqrt (asympVariance_nonneg μ)
  have hZ : HasLaw (id : ℝ → ℝ) (gaussianReal 0 ⟨(√(asympVariance μ)) ^ 2, sq_nonneg _⟩) ν := by
    rw [hsq]
    exact HasLaw.id
  exact tendstoInDistribution_div_gaussianReal_std hσ_pos hclt hZ HasLaw.id hσhat_meas hσhat_cons

end AsymptoticNormalityTheorems

/-! ### 4. $\mathrm{Uniform}(-1, 1)$ Variance and Theorem 2 $K(x)$ Counterexample -/

section UniformCounterexample

/-- Unadjusted influence function formula stated in Theorem 2 (`\label{thm2}`, line 370):
$K_{\mathrm{paper}}(x) = x F(x)(F(x) - 1) - \frac{x}{2} -
\int_{(-\infty, x]} y (1 - 2 F(y))\, d\mu(y)$. -/
noncomputable def paperInfluenceKernel (μ : Measure ℝ) (x : ℝ) : ℝ :=
  x * cdf μ x * (cdf μ x - 1) - x / 2 - ∫ y in Set.Iic x, y * (1 - 2 * cdf μ y) ∂μ

/-- Defining formula for `paperInfluenceKernel`. -/
theorem paperInfluenceKernel_def (μ : Measure ℝ) (x : ℝ) :
    paperInfluenceKernel μ x =
      x * cdf μ x * (cdf μ x - 1) - x / 2 - ∫ y in Set.Iic x, y * (1 - 2 * cdf μ y) ∂μ := by
  rw [paperInfluenceKernel]

private lemma uniformMeasure_neg_one_one_absolutelyContinuous :
    TauCeti.Probability.uniformMeasure (-1) 1 ≪ volume := by
  rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

private lemma nullSingletonClass_uniformMeasure_neg_one_one :
    NullSingletonClass (TauCeti.Probability.uniformMeasure (-1) 1) := by
  refine ⟨fun x ↦ ?_⟩
  rw [TauCeti.Probability.uniformMeasure_apply]
  exact mul_eq_zero_of_right _ (measure_mono_null inter_subset_left Real.volume_singleton)

private lemma memLp_two_id_uniformMeasure_neg_one_one :
    MemLp (id : ℝ → ℝ) 2 (TauCeti.Probability.uniformMeasure (-1) 1) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  exact memLp_of_bounded (a := (-1 : ℝ)) (b := 1)
    (TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ h ↦ Ioc_subset_Icc_self h)
    aestronglyMeasurable_id 2

private lemma cdf_uniform_neg_one_one {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    cdf (TauCeti.Probability.uniformMeasure (-1) 1) x = (x + 1) / 2 := by
  have h11 : (-1 : ℝ) < 1 := by norm_num
  rw [TauCeti.Probability.cdf_uniformMeasure h11 x]
  rcases hx.1.eq_or_lt with rfl | hx1
  · simp
  · rcases hx.2.eq_or_lt with rfl | hx2
    · norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx1),
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx2)]
      ring

private lemma setIntegral_Iic_uniform_neg_one_one {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ∫ y in Iic x, y * (1 - 2 * cdf (TauCeti.Probability.uniformMeasure (-1) 1) y)
        ∂(TauCeti.Probability.uniformMeasure (-1) 1) =
      -x ^ 3 / 6 - 1 / 6 := by
  have h11 : (-1 : ℝ) < 1 := by norm_num
  set μ := TauCeti.Probability.uniformMeasure (-1) 1
  have hset : Ioc (-1 : ℝ) 1 ∩ Iic x = Ioc (-1) x := by
    ext y; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
    exact ⟨fun ⟨⟨h1, _⟩, hyx⟩ ↦ ⟨h1, hyx⟩, fun ⟨h1, hyx⟩ ↦ ⟨⟨h1, hyx.trans hx.2⟩, hyx⟩⟩
  have hcongr : Set.EqOn (fun y : ℝ ↦ y * (1 - 2 * cdf μ y)) (fun y : ℝ ↦ -y ^ 2)
      (Ioo (-1 : ℝ) x) := fun y hy ↦ by
    dsimp only [μ]
    rw [cdf_uniform_neg_one_one ⟨hy.1.le, hy.2.le.trans hx.2⟩]; ring
  rw [← integral_indicator measurableSet_Iic, TauCeti.Probability.integral_uniformMeasure h11.le,
    smul_eq_mul, intervalIntegral.integral_of_le h11.le, setIntegral_indicator measurableSet_Iic,
    hset, ← setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_fun measurableSet_Ioo hcongr,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hx.1,
    intervalIntegral.integral_neg, integral_pow]
  norm_num; ring

/-- Exact closed form of `influenceKernel` on $[-1, 1]$ for $\mathrm{Uniform}(-1, 1)$:
$K(x) = \frac{1}{4} x^3 - \frac{1}{4} x - \frac{1}{2}$. -/
theorem influenceKernel_uniformMeasure_neg_one_one {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    influenceKernel (TauCeti.Probability.uniformMeasure (-1) 1) x =
      (1 / 4 : ℝ) * x ^ 3 - (1 / 4 : ℝ) * x - 1 / 2 := by
  rw [influenceKernel_def, cdf_uniform_neg_one_one hx, setIntegral_Iic_uniform_neg_one_one hx]
  ring

private lemma variance_odd_cubic_uniform_neg_one_one (a b : ℝ) :
    Var[fun x : ℝ ↦ a * x ^ 3 - b * x; TauCeti.Probability.uniformMeasure (-1) 1] =
      a ^ 2 / 7 - 2 * a * b / 5 + b ^ 2 / 3 := by
  have h11 : (-1 : ℝ) < 1 := by norm_num
  set μ := TauCeti.Probability.uniformMeasure (-1) 1
  have hmeas : Measurable (fun x : ℝ ↦ a * x ^ 3 - b * x) := by fun_prop
  have hmean : ∫ x : ℝ, (a * x ^ 3 - b * x) ∂μ = 0 := by
    rw [TauCeti.Probability.integral_uniformMeasure h11.le, smul_eq_mul,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) (-1) 1)
        (Continuous.intervalIntegrable (by fun_prop) (-1) 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_id]
    norm_num
  rw [variance_eq_integral hmeas.aemeasurable, hmean]
  simp_rw [sub_zero]
  have hsq : (fun x : ℝ ↦ (a * x ^ 3 - b * x) ^ 2) =
      fun x : ℝ ↦ a ^ 2 * x ^ 6 - 2 * a * b * x ^ 4 + b ^ 2 * x ^ 2 := by ext x; ring
  rw [hsq, TauCeti.Probability.integral_uniformMeasure h11.le, smul_eq_mul,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) (-1) 1)
      (Continuous.intervalIntegrable (by fun_prop) (-1) 1),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) (-1) 1)
      (Continuous.intervalIntegrable (by fun_prop) (-1) 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  norm_num; ring

/-- Exact asymptotic variance $\sigma^2 = 1 / 210$ for $\mathrm{Uniform}(-1, 1)$. -/
theorem asympVariance_uniformMeasure_neg_one_one :
    asympVariance (TauCeti.Probability.uniformMeasure (-1) 1) = 1 / 210 := by
  have hprob :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)
  set μ := TauCeti.Probability.uniformMeasure (-1) 1
  have hae : influenceKernel μ =ᵐ[μ] fun x : ℝ ↦ (1 / 4 : ℝ) * x ^ 3 - (1 / 4 : ℝ) * x - 1 / 2 :=
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ hx ↦
      influenceKernel_uniformMeasure_neg_one_one (Ioc_subset_Icc_self hx)
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (1 / 4 : ℝ) * x ^ 3 - (1 / 4 : ℝ) * x) μ := by
    fun_prop
  rw [asympVariance_def, variance_congr hae, variance_sub_const hmeas (1 / 2 : ℝ),
    variance_odd_cubic_uniform_neg_one_one]
  norm_num

/-- **Theorem 2 influence-kernel counterexample**: on $\mathrm{Uniform}(-1, 1)$ (which satisfies
all hypotheses of Definition 1 and Theorem 2, including absolute continuity), the unadjusted
formula `paperInfluenceKernel` gives variance $11 / 126$, whereas the true asymptotic variance
`asympVariance` is $1 / 210$. -/
theorem counterexample_theorem2_paperInfluenceKernel :
    TauCeti.Probability.uniformMeasure (-1) 1 ≪ volume ∧
      IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) ∧
      NullSingletonClass (TauCeti.Probability.uniformMeasure (-1) 1) ∧
      MemLp (id : ℝ → ℝ) 2 (TauCeti.Probability.uniformMeasure (-1) 1) ∧
      Var[paperInfluenceKernel (TauCeti.Probability.uniformMeasure (-1) 1);
        TauCeti.Probability.uniformMeasure (-1) 1] = 11 / 126 ∧
      asympVariance (TauCeti.Probability.uniformMeasure (-1) 1) = 1 / 210 ∧
      Var[paperInfluenceKernel (TauCeti.Probability.uniformMeasure (-1) 1);
        TauCeti.Probability.uniformMeasure (-1) 1] ≠
        asympVariance (TauCeti.Probability.uniformMeasure (-1) 1) := by
  have hprob :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)
  set μ := TauCeti.Probability.uniformMeasure (-1) 1
  have hae : paperInfluenceKernel μ =ᵐ[μ]
      fun x : ℝ ↦ (5 / 12 : ℝ) * x ^ 3 - (3 / 4 : ℝ) * x + 1 / 6 := by
    refine TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun x hx ↦ ?_
    have hx' : x ∈ Icc (-1 : ℝ) 1 := Ioc_subset_Icc_self hx
    rw [paperInfluenceKernel_def, cdf_uniform_neg_one_one hx',
      setIntegral_Iic_uniform_neg_one_one hx']
    ring
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (5 / 12 : ℝ) * x ^ 3 - (3 / 4 : ℝ) * x) μ := by
    fun_prop
  have hvar_paper : Var[paperInfluenceKernel μ; μ] = 11 / 126 := by
    rw [variance_congr hae, variance_add_const hmeas (1 / 6 : ℝ),
      variance_odd_cubic_uniform_neg_one_one]
    norm_num
  have hvar_true := asympVariance_uniformMeasure_neg_one_one
  exact ⟨uniformMeasure_neg_one_one_absolutelyContinuous, hprob,
    nullSingletonClass_uniformMeasure_neg_one_one, memLp_two_id_uniformMeasure_neg_one_one,
    hvar_paper, hvar_true, by rw [hvar_paper, hvar_true]; norm_num⟩

end UniformCounterexample

end Papers.arxiv_2505_08565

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

import PaperLib.Probability.Concentration.SubWeibullSum

/-!
# Geometry of High-Dimensional Sub-Weibull Tensors

This module formalizes Section 4 (`lem:4.1` and `prop:4.2`) of
*Concentration Inequalities for Sub-Weibull Random Tensors* (`arXiv:2509.03439v2`).

## Main declarations

* `lemma_4_1_norm_concentration`:
  Lemma 4.1 (`\label{lem:4.1}`), two-regime norm concentration
  $\mathbb{P}(|\|x\|_2 - \sqrt{n}| \ge t) \le 2 \exp(-c \min(t^2, t^\alpha))$ for a vector with
  independent, centered, unit-variance $\mathcal{S}_\alpha$ coordinates ($\alpha \in [1, 2]$).
* `measureReal_abs_norm_sub_sqrt_ge_rpow_le`, `measureReal_norm_sub_sqrt_gt_le`,
  `memOrliczPsi_norm_sub_sqrt`, `integral_norm_sub_sqrt_le_zero`:
  $\psi_\alpha$-type tail bounds, uniform $\psi_\alpha$-norm bound, and non-positive mean of
  $\|x\|_2 - \sqrt{n}$.
* `prop_4_2_generalized_maximal_inequality`:
  Proposition 4.2 (`\label{prop:4.2}`), generalized maximal inequality for simple random tensors
  of class $\mathcal{S}_\alpha$ ($\alpha \in [1, 2]$) up to degree $d_0 \ge \max(2,
  n^{1-\alpha/2})$.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2509_03439

section Helpers

private lemma integrable_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero _ _ μ
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, integral_zero]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma measurable_euclideanSpace_of_coords {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {x : Ω → EuclideanSpace ℝ (Fin n)} (hmeas : ∀ i : Fin n, Measurable (fun ω ↦ x ω i)) :
    Measurable x := by
  have heq : x = fun ω ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ x ω i) := by
    ext ω i; rfl
  rw [heq]
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable.comp
    (measurable_pi_iff.mpr hmeas)

private lemma memOrliczPsi_sq_half {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α K : ℝ} (hα : 0 < α) (hK : 0 < K) {X : Ω → ℝ}
    (hXm : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi α X μ)
    (hnorm : psiOrliczNorm α X μ ≤ K) :
    MemOrliczPsi (α / 2) (fun ω ↦ (X ω) ^ 2) μ ∧
      psiOrliczNorm (α / 2) (fun ω ↦ (X ω) ^ 2) μ ≤ K ^ 2 := by
  set Knn : ℝ≥0 := ⟨K, hK.le⟩
  have hKnn : 0 < Knn := NNReal.coe_pos.mp hK
  have he_le : eOrliczPsiNorm α X μ ≤ (Knn : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hmem, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hnorm
  have hint1 : ∫⁻ ω, ENNReal.ofReal (psiOrlicz α (|X ω| / K)) ∂μ ≤ 1 :=
    (eOrliczPsiNorm_le_coe_iff hα hXm hKnn).mp he_le
  set K2nn : ℝ≥0 := ⟨K ^ 2, sq_nonneg K⟩
  have hK2nn : 0 < K2nn := NNReal.coe_pos.mp (sq_pos_of_pos hK)
  have hint2 :
      ∫⁻ ω, ENNReal.ofReal (psiOrlicz (α / 2) (|(X ω) ^ 2| / (K2nn : ℝ))) ∂μ ≤ 1 := by
    refine hint1.trans_eq' (lintegral_congr fun ω ↦ ?_)
    congr 1
    simp only [psiOrlicz_def]
    congr 1
    have hdiv : |(X ω) ^ 2| / (K2nn : ℝ) = (|X ω| / K) ^ (2 : ℝ) := by
      change |(X ω) ^ 2| / K ^ 2 = (|X ω| / K) ^ (2 : ℝ)
      rw [abs_of_nonneg (sq_nonneg (X ω)), ← sq_abs (X ω), ← div_pow, Real.rpow_two]
    rw [hdiv, ← Real.rpow_mul (div_nonneg (abs_nonneg _) hK.le), mul_div_cancel₀ α two_ne_zero]
  have he2 : eOrliczPsiNorm (α / 2) (fun ω ↦ (X ω) ^ 2) μ ≤ (K2nn : ℝ≥0∞) :=
    (eOrliczPsiNorm_le_coe_iff (half_pos hα) (hXm.pow 2) hK2nn).mpr hint2
  refine ⟨ne_top_of_le_ne_top ENNReal.coe_ne_top he2, ?_⟩
  exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg K)
    (he2.trans_eq ENNReal.ofReal_coe_nnreal.symm)

private noncomputable def sqSubOneScale (α K : ℝ) : ℝ :=
  2 ^ (2 / α - 1) * (K ^ 2 + 1 / (Real.log 2) ^ (2 / α))

private lemma sqSubOneScale_pos {α K : ℝ} (hK : 0 < K) :
    0 < sqSubOneScale α K := by
  dsimp [sqSubOneScale]
  exact mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
    (add_pos (sq_pos_of_pos hK)
      (one_div_pos.mpr (Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _)))

private lemma memOrliczPsi_sq_sub_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {α K : ℝ} (hα1 : 1 ≤ α) (hα2 : α ≤ 2) (hK : 0 < K)
    {X : Ω → ℝ} (hXm : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi α X μ)
    (hnorm : psiOrliczNorm α X μ ≤ K) :
    MemOrliczPsi (α / 2) (fun ω ↦ (X ω) ^ 2 - 1) μ ∧
      psiOrliczNorm (α / 2) (fun ω ↦ (X ω) ^ 2 - 1) μ ≤ sqSubOneScale α K := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα1
  have hβ0 : 0 < α / 2 := half_pos hα0
  have hβ1 : α / 2 ≤ 1 := div_le_one_of_le₀ hα2 zero_le_two
  obtain ⟨hmem_sq, hnorm_sq⟩ := memOrliczPsi_sq_half hα0 hK hXm hmem hnorm
  have hmem_one : MemOrliczPsi (α / 2) (fun _ : Ω ↦ (-1 : ℝ)) μ := by
    rw [memOrliczPsi_iff, eOrliczPsiNorm_const hβ0 (-1) μ]
    exact ENNReal.ofReal_ne_top
  have hnorm_one : psiOrliczNorm (α / 2) (fun _ : Ω ↦ (-1 : ℝ)) μ =
      1 / (Real.log 2) ^ (2 / α) := by
    rw [psiOrliczNorm_const hβ0 (-1) μ, abs_neg, abs_one,
      show (1 : ℝ) / (α / 2) = 2 / α by ring]
  have hsub_eq : (fun ω ↦ (X ω) ^ 2 - 1) = (fun ω ↦ (X ω) ^ 2) + (fun _ : Ω ↦ (-1 : ℝ)) := by
    ext ω; simp only [Pi.add_apply, sub_eq_add_neg]
  have hsum_e := eOrliczPsiNorm_add_le hβ0 hβ1 (X := fun ω ↦ (X ω) ^ 2)
    (Y := fun _ : Ω ↦ (-1 : ℝ)) (hXm.pow 2) (aestronglyMeasurable_const (μ := μ))
  rw [← hsub_eq] at hsum_e
  have hmem_sub : MemOrliczPsi (α / 2) (fun ω ↦ (X ω) ^ 2 - 1) μ := by
    rw [memOrliczPsi_iff]
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hmem_sq, hmem_one⟩))
      hsum_e
  refine ⟨hmem_sub, ?_⟩
  have hsum_r := psiOrliczNorm_add_le hβ0 hβ1 (X := fun ω ↦ (X ω) ^ 2)
    (Y := fun _ : Ω ↦ (-1 : ℝ)) (hXm.pow 2) (aestronglyMeasurable_const (μ := μ))
    hmem_sq hmem_one
  rw [← hsub_eq, hnorm_one, show (1 : ℝ) / (α / 2) = 2 / α by ring] at hsum_r
  refine hsum_r.trans ?_
  dsimp [sqSubOneScale]
  exact mul_le_mul_of_nonneg_left (add_le_add hnorm_sq le_rfl) (Real.rpow_nonneg zero_le_two _)

private lemma sq_sub_one_sum_tail_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {α K : ℝ} (hα1 : 1 ≤ α) (hα2 : α ≤ 2) (hK : 0 < K)
    {ℓ : ℕ} {y : Fin ℓ → Ω → ℝ} (hy_meas : ∀ i, Measurable (y i))
    (hy_indep : iIndepFun y μ) (hy_sq : ∀ i, ∫ ω, (y i ω) ^ 2 ∂μ = 1)
    (hy_mem : ∀ i, MemOrliczPsi α (y i) μ) (hy_norm : ∀ i, psiOrliczNorm α (y i) μ ≤ K)
    {s : ℝ} (hs : 0 ≤ s) :
    μ.real {ω | subWeibullSumConst1 (α / 2) * sqSubOneScale α K * Real.sqrt ℓ * Real.sqrt s +
        subWeibullSumConst2 (α / 2) * sqSubOneScale α K * s ^ (2 / α) ≤
        |∑ i : Fin ℓ, ((y i ω) ^ 2 - 1)|} ≤
      2 * Real.exp (-s) := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα1
  have hβ0 : 0 < α / 2 := half_pos hα0
  have hβ1 : α / 2 ≤ 1 := div_le_one_of_le₀ hα2 zero_le_two
  let Z : Fin ℓ → Ω → ℝ := fun i ω ↦ (y i ω) ^ 2 - 1
  have hZ_indep : iIndepFun Z μ :=
    hy_indep.comp (fun _ u ↦ u ^ 2 - 1) fun _ ↦ (measurable_id.pow_const 2).sub measurable_const
  have hZ_meas : ∀ i, AEStronglyMeasurable (Z i) μ := fun i ↦
    (((hy_meas i).pow_const 2).sub measurable_const).aestronglyMeasurable
  have hZ_mean : ∀ i, ∫ ω, Z i ω ∂μ = 0 := fun i ↦ by
    have hsq_int : Integrable (fun ω ↦ (y i ω) ^ 2) μ :=
      (integrable_abs_rpow_of_memOrliczPsi hα0 zero_le_two
        (hy_meas i).aestronglyMeasurable (hy_mem i)).congr
        (ae_of_all _ fun ω ↦ by simp only [Real.rpow_two, sq_abs])
    dsimp [Z]
    rw [integral_sub hsq_int (integrable_const 1), hy_sq i, integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self]
  have hZ_orlicz : ∀ i, MemOrliczPsi (α / 2) (Z i) μ ∧
      psiOrliczNorm (α / 2) (Z i) μ ≤ sqSubOneScale α K := fun i ↦
    memOrliczPsi_sq_sub_one hα1 hα2 hK (hy_meas i).aestronglyMeasurable (hy_mem i) (hy_norm i)
  have hbound := measureReal_abs_sum_mul_subWeibull_ge_le hZ_indep hZ_meas hZ_mean hβ0 hβ1
    (sqSubOneScale_pos hK) (fun i ↦ (hZ_orlicz i).1) (fun i ↦ (hZ_orlicz i).2)
    (fun _ ↦ (1 : ℝ)) zero_lt_one (fun _ ↦ by rw [abs_one]) hs
  refine hbound.trans_eq' ?_
  congr 2
  ext ω
  have hsum_one : ∑ _ : Fin ℓ, (1 : ℝ) ^ 2 = (ℓ : ℝ) := by
    simp only [one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  have hsum_Z : ∑ i : Fin ℓ, (1 : ℝ) * Z i ω = ∑ i : Fin ℓ, ((y i ω) ^ 2 - 1) := by
    simp only [one_mul, Z]
  rw [hsum_one, hsum_Z, show (1 : ℝ) / (α / 2) = 2 / α by ring, mul_one]

private lemma norm_sub_sqrt_threshold_le {α C₁ C₂ K₂ c : ℝ} (hα0 : 0 < α) (hC₁ : 0 < C₁)
    (hC₂ : 0 < C₂) (hK₂ : 0 < K₂) (hc : 0 < c)
    (hc1 : C₁ * K₂ * Real.sqrt c ≤ 1 / 2) (hc2 : C₂ * K₂ * c ^ (2 / α) ≤ 1 / 2)
    {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 ≤ t)
    (hv : t ≤ |‖v‖ - Real.sqrt n|) :
    let s := c * min (t ^ 2) (t ^ α)
    C₁ * K₂ * Real.sqrt n * Real.sqrt s + C₂ * K₂ * s ^ (2 / α) ≤ |‖v‖ ^ 2 - (n : ℝ)| := by
  intro s
  have h2α : 0 ≤ 2 / α := div_nonneg zero_le_two hα0.le
  have hC1K2 : 0 ≤ C₁ * K₂ := mul_nonneg hC₁.le hK₂.le
  have hC2K2 : 0 ≤ C₂ * K₂ := mul_nonneg hC₂.le hK₂.le
  have hs0 : 0 ≤ s := mul_nonneg hc.le (le_min (sq_nonneg t) (Real.rpow_nonneg ht α))
  have hsqrt_s : Real.sqrt s ≤ Real.sqrt c * t := by
    calc Real.sqrt s ≤ Real.sqrt (c * t ^ 2) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (min_le_left _ _) hc.le)
      _ = Real.sqrt c * Real.sqrt (t ^ 2) := Real.sqrt_mul hc.le _
      _ = Real.sqrt c * t := by rw [Real.sqrt_sq ht]
  have hrpow_s : s ^ (2 / α) ≤ c ^ (2 / α) * t ^ 2 := by
    calc s ^ (2 / α) ≤ (c * t ^ α) ^ (2 / α) :=
          Real.rpow_le_rpow hs0 (mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le) h2α
      _ = c ^ (2 / α) * (t ^ α) ^ (2 / α) := Real.mul_rpow hc.le (Real.rpow_nonneg ht α)
      _ = c ^ (2 / α) * t ^ 2 := by
          rw [← Real.rpow_mul ht, mul_div_cancel₀ _ hα0.ne', Real.rpow_two]
  have hsq_diff : |‖v‖ ^ 2 - (n : ℝ)| = |‖v‖ - Real.sqrt n| * (‖v‖ + Real.sqrt n) := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hmul : ‖v‖ ^ 2 - (n : ℝ) = (‖v‖ - Real.sqrt n) * (‖v‖ + Real.sqrt n) := by
      calc ‖v‖ ^ 2 - (n : ℝ) = ‖v‖ ^ 2 - Real.sqrt n ^ 2 := by rw [Real.sq_sqrt hn0]
        _ = (‖v‖ - Real.sqrt n) * (‖v‖ + Real.sqrt n) := by ring
    rw [hmul, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
  by_cases hregime : t ≤ Real.sqrt n
  · have hA_n : t * Real.sqrt n ≤ |‖v‖ ^ 2 - (n : ℝ)| := by
      rw [hsq_diff]
      exact mul_le_mul hv (le_add_of_nonneg_left (norm_nonneg _))
        (Real.sqrt_nonneg _) (abs_nonneg _)
    have hA_sq : t ^ 2 ≤ |‖v‖ ^ 2 - (n : ℝ)| := by
      calc t ^ 2 = t * t := sq t
        _ ≤ t * Real.sqrt n := mul_le_mul_of_nonneg_left hregime ht
        _ ≤ |‖v‖ ^ 2 - (n : ℝ)| := hA_n
    have hterm1 : C₁ * K₂ * Real.sqrt n * Real.sqrt s ≤ 1 / 2 * |‖v‖ ^ 2 - (n : ℝ)| := by
      calc C₁ * K₂ * Real.sqrt n * Real.sqrt s
          ≤ C₁ * K₂ * Real.sqrt n * (Real.sqrt c * t) :=
            mul_le_mul_of_nonneg_left hsqrt_s (mul_nonneg hC1K2 (Real.sqrt_nonneg _))
        _ = (C₁ * K₂ * Real.sqrt c) * (t * Real.sqrt n) := by ring
        _ ≤ (1 / 2) * |‖v‖ ^ 2 - (n : ℝ)| :=
            mul_le_mul hc1 hA_n (mul_nonneg ht (Real.sqrt_nonneg _)) (by norm_num)
    have hterm2 : C₂ * K₂ * s ^ (2 / α) ≤ 1 / 2 * |‖v‖ ^ 2 - (n : ℝ)| := by
      calc C₂ * K₂ * s ^ (2 / α)
          ≤ C₂ * K₂ * (c ^ (2 / α) * t ^ 2) := mul_le_mul_of_nonneg_left hrpow_s hC2K2
        _ = (C₂ * K₂ * c ^ (2 / α)) * t ^ 2 := by ring
        _ ≤ (1 / 2) * |‖v‖ ^ 2 - (n : ℝ)| :=
            mul_le_mul hc2 hA_sq (sq_nonneg t) (by norm_num)
    linarith
  · push Not at hregime
    have hnorm_ge : t ≤ ‖v‖ := by
      by_cases hlt : ‖v‖ < Real.sqrt n
      · have h1 : |‖v‖ - Real.sqrt n| = -(‖v‖ - Real.sqrt n) :=
          abs_of_neg (sub_neg.mpr hlt)
        linarith [norm_nonneg v]
      · push Not at hlt
        have h1 : |‖v‖ - Real.sqrt n| = ‖v‖ - Real.sqrt n := abs_of_nonneg (sub_nonneg.mpr hlt)
        linarith [Real.sqrt_nonneg (n : ℝ)]
    have hA_sq : t ^ 2 ≤ |‖v‖ ^ 2 - (n : ℝ)| := by
      rw [hsq_diff, sq]
      exact mul_le_mul hv (hnorm_ge.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
        ht (abs_nonneg _)
    have hterm1 : C₁ * K₂ * Real.sqrt n * Real.sqrt s ≤ 1 / 2 * |‖v‖ ^ 2 - (n : ℝ)| := by
      calc C₁ * K₂ * Real.sqrt n * Real.sqrt s
          ≤ C₁ * K₂ * Real.sqrt n * (Real.sqrt c * t) :=
            mul_le_mul_of_nonneg_left hsqrt_s (mul_nonneg hC1K2 (Real.sqrt_nonneg _))
        _ = (C₁ * K₂ * Real.sqrt c) * (Real.sqrt n * t) := by ring
        _ ≤ (1 / 2) * (t * t) := mul_le_mul hc1
            (mul_le_mul_of_nonneg_right hregime.le ht)
            (mul_nonneg (Real.sqrt_nonneg _) ht) (by norm_num)
        _ = 1 / 2 * t ^ 2 := by ring
        _ ≤ 1 / 2 * |‖v‖ ^ 2 - (n : ℝ)| := mul_le_mul_of_nonneg_left hA_sq (by norm_num)
    have hterm2 : C₂ * K₂ * s ^ (2 / α) ≤ 1 / 2 * |‖v‖ ^ 2 - (n : ℝ)| := by
      calc C₂ * K₂ * s ^ (2 / α)
          ≤ C₂ * K₂ * (c ^ (2 / α) * t ^ 2) := mul_le_mul_of_nonneg_left hrpow_s hC2K2
        _ = (C₂ * K₂ * c ^ (2 / α)) * t ^ 2 := by ring
        _ ≤ (1 / 2) * |‖v‖ ^ 2 - (n : ℝ)| :=
            mul_le_mul hc2 hA_sq (sq_nonneg t) (by norm_num)
    linarith

private lemma iIndepFun_double_of_vec_coord {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d n : ℕ} {x : Fin d → Ω → EuclideanSpace ℝ (Fin n)}
    (hx_vec : iIndepFun x μ) (hx_coord : ∀ k : Fin d, iIndepFun (fun i ω ↦ x k ω i) μ) :
    iIndepFun (fun p : Fin d × Fin n ↦ fun ω ↦ x p.1 ω p.2) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  classical
  let Sj : Fin d → Finset (Fin n) := fun j ↦ Finset.univ.filter fun i : Fin n ↦ (j, i) ∈ S
  let B : Fin d → Set (EuclideanSpace ℝ (Fin n)) := fun j ↦
    ⋂ i ∈ Sj j, (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) ⁻¹' sets (j, i)
  have hB_meas : ∀ j ∈ (Finset.univ : Finset (Fin d)), MeasurableSet (B j) := fun j _ ↦ by
    refine MeasurableSet.biInter (Finset.countable_toSet (Sj j)) fun i hi ↦ ?_
    have hij : (j, i) ∈ S := (Finset.mem_filter.mp hi).2
    exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable (hsets (j, i) hij)
  have hinter : (⋂ p ∈ S, (fun ω ↦ x p.1 ω p.2) ⁻¹' sets p) =
      ⋂ j ∈ (Finset.univ : Finset (Fin d)), x j ⁻¹' B j := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, B]
    exact ⟨fun h j _ i hi ↦ h (j, i) (Finset.mem_filter.mp hi).2,
      fun h p hp ↦ h p.1 (Finset.mem_univ _) p.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)⟩
  rw [hinter, hx_vec.measure_inter_preimage_eq_mul Finset.univ hB_meas]
  have hprod_j : ∀ j : Fin d, μ (x j ⁻¹' B j) =
      ∏ i ∈ Sj j, μ ((fun ω ↦ x j ω i) ⁻¹' sets (j, i)) := fun j ↦ by
    have hpre : x j ⁻¹' B j = ⋂ i ∈ Sj j, (fun ω ↦ x j ω i) ⁻¹' sets (j, i) := by
      ext ω; simp only [Set.mem_preimage, Set.mem_iInter, B]
    rw [hpre]
    exact (hx_coord j).measure_inter_preimage_eq_mul (Sj j) fun i hi ↦
      hsets (j, i) (Finset.mem_filter.mp hi).2
  simp_rw [hprod_j]
  have hfilter : ∀ j : Fin d,
      ∏ i ∈ Sj j, μ ((fun ω ↦ x j ω i) ⁻¹' sets (j, i)) =
        ∏ i : Fin n, if (j, i) ∈ S then μ ((fun ω ↦ x j ω i) ⁻¹' sets (j, i)) else 1 := by
    intro j
    rw [← Finset.prod_filter (p := fun i : Fin n ↦ (j, i) ∈ S) (s := Finset.univ)]
  simp_rw [hfilter]
  rw [← Fintype.prod_prod_type' (fun j i ↦
    if (j, i) ∈ S then μ ((fun ω ↦ x j ω i) ⁻¹' sets (j, i)) else 1)]
  rw [← Finset.prod_filter (p := fun p : Fin d × Fin n ↦ p ∈ S) (s := Finset.univ)]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma goodEvent_eq_univ_of_degenerate {Ω : Type*} {n d : ℕ} {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (x : Fin d → Ω → EuclideanSpace ℝ (Fin n)) (hdeg : n = 0 ∨ d ≤ 1) :
    goodEvent C₀ x = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro ω
  rw [mem_goodEvent_iff]
  intro k
  rcases Nat.lt_trichotomy d 1 with hd0 | rfl | hd2
  · have hd_eq : d = 0 := Nat.lt_one_iff.mp hd0
    subst hd_eq
    exact Fin.elim0 k
  · have heq_empty : Finset.univ.erase k = ∅ := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false,
        not_ne_iff]
      exact Subsingleton.elim j k
    rw [heq_empty, Finset.prod_empty]
    simp only [Nat.cast_one, sub_self, zero_div, Real.rpow_zero, mul_one]
    exact hC₀
  · have hn0 : n = 0 := hdeg.resolve_right (Nat.not_le.mpr hd2)
    subst hn0
    have hne : (Finset.univ.erase k).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
      exact Nat.sub_pos_of_lt hd2
    obtain ⟨j₀, hj₀⟩ := hne
    have hnorm0 : ‖x j₀ ω‖ = 0 := by
      have h0 : ‖x j₀ ω‖ ^ 2 = 0 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.sum_eq_zero fun i _ ↦ Fin.elim0 i
      exact sq_eq_zero_iff.mp h0
    rw [Finset.prod_eq_zero hj₀ hnorm0]
    exact mul_nonneg (zero_le_one.trans hC₀) (Real.rpow_nonneg (Nat.cast_nonneg 0) _)

private lemma badMode_sq_sum_gt {Ω : Type*} {n m : ℕ} (hn : 1 ≤ n) {C₀ : ℝ} (hC₀ : 1 < C₀)
    (x : Fin (m + 1) → Ω → EuclideanSpace ℝ (Fin n)) (k : Fin (m + 1)) {ω : Ω}
    (hω : C₀ * (n : ℝ) ^ ((((m + 1 : ℕ) : ℝ) - 1) / 2) <
      ∏ j ∈ Finset.univ.erase k, ‖x j ω‖) :
    2 * Real.log C₀ * (n : ℝ) <
      ∑ j : Fin m, (‖x (k.succAbove j) ω‖ ^ 2 - (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_n_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have herase : Finset.univ.erase k = Finset.univ.map k.succAboveEmb := by
    rw [Fin.univ_succAbove m k, Finset.erase_cons]
  have hprod_eq : ∏ j ∈ Finset.univ.erase k, ‖x j ω‖ = ∏ j : Fin m, ‖x (k.succAbove j) ω‖ := by
    rw [herase, Finset.prod_map]; rfl
  have hpow_eq : (n : ℝ) ^ ((((m + 1 : ℕ) : ℝ) - 1) / 2) = (Real.sqrt n) ^ m := by
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, div_eq_mul_one_div,
      mul_comm (m : ℝ) (1 / 2), Real.rpow_mul hn_pos.le, ← Real.sqrt_eq_rpow, Real.rpow_natCast]
  rw [hprod_eq, hpow_eq] at hω
  let Y : Fin m → ℝ := fun j ↦ ‖x (k.succAbove j) ω‖ / Real.sqrt n
  have hY0 : ∀ j : Fin m, 0 ≤ Y j := fun j ↦ div_nonneg (norm_nonneg _) hsqrt_n_pos.le
  have hprodY : C₀ < ∏ j : Fin m, Y j := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
    exact (lt_div_iff₀ (pow_pos hsqrt_n_pos m)).mpr hω
  have hprod_exp : C₀ < Real.exp (∑ j : Fin m, (Y j - 1)) := by
    calc C₀ < ∏ j : Fin m, Y j := hprodY
      _ ≤ ∏ j : Fin m, Real.exp (Y j - 1) :=
          Finset.prod_le_prod₀ (fun j _ ↦ hY0 j)
            fun j _ ↦ by linarith [Real.add_one_le_exp (Y j - 1)]
      _ = Real.exp (∑ j : Fin m, (Y j - 1)) := (Real.exp_sum Finset.univ _).symm
  have hlog_lt : Real.log C₀ < ∑ j : Fin m, (Y j - 1) := by
    rw [← Real.exp_lt_exp, Real.exp_log (zero_lt_one.trans hC₀)]
    exact hprod_exp
  have hsum_norm : Real.log C₀ * Real.sqrt n <
      ∑ j : Fin m, (‖x (k.succAbove j) ω‖ - Real.sqrt n) := by
    have h1 := mul_lt_mul_of_pos_right hlog_lt hsqrt_n_pos
    rw [Finset.sum_mul] at h1
    refine h1.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    dsimp [Y]
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hsqrt_n_pos.ne']
  have hpt_sq : ∀ j : Fin m,
      ‖x (k.succAbove j) ω‖ - Real.sqrt n ≤
        (‖x (k.succAbove j) ω‖ ^ 2 - (n : ℝ)) / (2 * Real.sqrt n) := fun j ↦ by
    rw [le_div_iff₀ (mul_pos zero_lt_two hsqrt_n_pos)]
    have h0 : 0 ≤ (‖x (k.succAbove j) ω‖ - Real.sqrt n) ^ 2 := sq_nonneg _
    have hid : (‖x (k.succAbove j) ω‖ - Real.sqrt n) ^ 2 =
        ‖x (k.succAbove j) ω‖ ^ 2 - 2 * Real.sqrt n * (‖x (k.succAbove j) ω‖ - Real.sqrt n) -
          Real.sqrt n ^ 2 := by ring
    rw [hid, Real.sq_sqrt hn_pos.le] at h0
    linarith
  have hdiv_lt : Real.log C₀ * Real.sqrt n <
      (∑ j : Fin m, (‖x (k.succAbove j) ω‖ ^ 2 - (n : ℝ))) / (2 * Real.sqrt n) := by
    refine hsum_norm.trans_le ?_
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun j _ ↦ hpt_sq j
  have hmul_lt := (lt_div_iff₀ (mul_pos zero_lt_two hsqrt_n_pos)).mp hdiv_lt
  calc 2 * Real.log C₀ * (n : ℝ)
      = 2 * Real.log C₀ * (Real.sqrt n) ^ 2 := by rw [Real.sq_sqrt hn_pos.le]
    _ = Real.log C₀ * Real.sqrt n * (2 * Real.sqrt n) := by ring
    _ < ∑ j : Fin m, (‖x (k.succAbove j) ω‖ ^ 2 - (n : ℝ)) := hmul_lt

private lemma prop_4_2_threshold_le {α C₀ C₁ C₂ K₂ c : ℝ} (hα0 : 0 < α) (hC₁ : 0 < C₁)
    (hK₂ : 0 < K₂) (hc : 0 < c)
    (hc1 : C₁ * K₂ * Real.sqrt c ≤ Real.log C₀) (hc2 : C₂ * K₂ * c ^ (2 / α) ≤ Real.log C₀)
    {m n : ℕ} (hn : 1 ≤ n) (hm_le_rpow : (m : ℝ) ≤ (n : ℝ) ^ (1 - α / 2)) :
    let s := c * (n : ℝ) ^ (α / 2)
    C₁ * K₂ * Real.sqrt ((m * n : ℕ) : ℝ) * Real.sqrt s + C₂ * K₂ * s ^ (2 / α) ≤
      2 * Real.log C₀ * (n : ℝ) := by
  intro s
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hprod_le : (m : ℝ) * (n : ℝ) * (n : ℝ) ^ (α / 2) ≤ (n : ℝ) ^ 2 := by
    calc (m : ℝ) * (n : ℝ) * (n : ℝ) ^ (α / 2)
        ≤ (n : ℝ) ^ (1 - α / 2) * (n : ℝ) * (n : ℝ) ^ (α / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm_le_rpow hn_pos.le)
            (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (1 - α / 2) * (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (α / 2) := by
          rw [Real.rpow_one]
      _ = (n : ℝ) ^ (1 - α / 2 + 1 + α / 2) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      _ = (n : ℝ) ^ (2 : ℝ) := by rw [show 1 - α / 2 + 1 + α / 2 = (2 : ℝ) by ring]
      _ = (n : ℝ) ^ 2 := Real.rpow_two (n : ℝ)
  have hsqrt_mn_s : Real.sqrt ((m * n : ℕ) : ℝ) * Real.sqrt s ≤ Real.sqrt c * (n : ℝ) := by
    calc Real.sqrt ((m * n : ℕ) : ℝ) * Real.sqrt s
        = Real.sqrt ((m : ℝ) * (n : ℝ)) * (Real.sqrt c * Real.sqrt ((n : ℝ) ^ (α / 2))) := by
          rw [Nat.cast_mul, Real.sqrt_mul hc.le]
      _ = Real.sqrt c * (Real.sqrt ((m : ℝ) * (n : ℝ)) * Real.sqrt ((n : ℝ) ^ (α / 2))) := by ring
      _ = Real.sqrt c * Real.sqrt ((m : ℝ) * (n : ℝ) * (n : ℝ) ^ (α / 2)) := by
          rw [← Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg m) hn_pos.le)]
      _ ≤ Real.sqrt c * Real.sqrt ((n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod_le) (Real.sqrt_nonneg _)
      _ = Real.sqrt c * (n : ℝ) := by rw [Real.sqrt_sq hn_pos.le]
  have hterm1 : C₁ * K₂ * Real.sqrt ((m * n : ℕ) : ℝ) * Real.sqrt s ≤ Real.log C₀ * (n : ℝ) := by
    calc C₁ * K₂ * Real.sqrt ((m * n : ℕ) : ℝ) * Real.sqrt s
        = C₁ * K₂ * (Real.sqrt ((m * n : ℕ) : ℝ) * Real.sqrt s) := by ring
      _ ≤ C₁ * K₂ * (Real.sqrt c * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_mn_s (mul_nonneg hC₁.le hK₂.le)
      _ = (C₁ * K₂ * Real.sqrt c) * (n : ℝ) := by ring
      _ ≤ Real.log C₀ * (n : ℝ) := mul_le_mul_of_nonneg_right hc1 hn_pos.le
  have hterm2 : C₂ * K₂ * s ^ (2 / α) ≤ Real.log C₀ * (n : ℝ) := by
    calc C₂ * K₂ * s ^ (2 / α)
        = C₂ * K₂ * (c ^ (2 / α) * ((n : ℝ) ^ (α / 2)) ^ (2 / α)) := by
          rw [Real.mul_rpow hc.le (Real.rpow_nonneg hn_pos.le _)]
      _ = (C₂ * K₂ * c ^ (2 / α)) * (n : ℝ) := by
          rw [← Real.rpow_mul hn_pos.le,
            show (α / 2) * (2 / α) = 1 by
              rw [div_mul_div_comm, mul_comm α 2, div_self (mul_ne_zero two_ne_zero hα0.ne')],
            Real.rpow_one]
          ring
      _ ≤ Real.log C₀ * (n : ℝ) := mul_le_mul_of_nonneg_right hc2 hn_pos.le
  linarith

private lemma prop_4_2_badMode_measure_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {α K C₀ c : ℝ} (hα1 : 1 ≤ α) (hα2 : α ≤ 2) (hK : 0 < K)
    (hC₀ : 1 < C₀) (hc : 0 < c) {n m : ℕ} (hn : 1 ≤ n)
    (x : Fin (m + 1) → Ω → EuclideanSpace ℝ (Fin n)) (hx : IsSimpleRandomTensor μ n (m + 1) α K x)
    (hdouble : iIndepFun (fun p : Fin (m + 1) × Fin n ↦ fun ω ↦ x p.1 ω p.2) μ)
    (hT_le : subWeibullSumConst1 (α / 2) * sqSubOneScale α K *
        Real.sqrt ((m * n : ℕ) : ℝ) * Real.sqrt (c * (n : ℝ) ^ (α / 2)) +
      subWeibullSumConst2 (α / 2) * sqSubOneScale α K * (c * (n : ℝ) ^ (α / 2)) ^ (2 / α) ≤
      2 * Real.log C₀ * (n : ℝ))
    (k : Fin (m + 1)) :
    μ.real {ω | C₀ * (n : ℝ) ^ ((((m + 1 : ℕ) : ℝ) - 1) / 2) <
        ∏ j ∈ Finset.univ.erase k, ‖x j ω‖} ≤
      2 * Real.exp (-c * (n : ℝ) ^ (α / 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let eProd : Fin (m * n) ≃ Fin m × Fin n := finProdFinEquiv.symm
  let y : Fin (m * n) → Ω → ℝ := fun idx ω ↦ x (k.succAbove (eProd idx).1) ω (eProd idx).2
  have hy_meas : ∀ idx, Measurable (y idx) := fun idx ↦
    hx.measurable_coord (k.succAbove (eProd idx).1) (eProd idx).2
  have hy_indep : iIndepFun y μ := by
    refine hdouble.precomp (g := fun idx ↦ (k.succAbove (eProd idx).1, (eProd idx).2)) ?_
    intro a b hab
    have h1 : (eProd a).1 = (eProd b).1 :=
      Fin.succAbove_right_injective (Prod.ext_iff.mp hab).1
    have h2 : (eProd a).2 = (eProd b).2 := (Prod.ext_iff.mp hab).2
    exact eProd.injective (Prod.ext h1 h2)
  have hy_sq : ∀ idx, ∫ ω, (y idx ω) ^ 2 ∂μ = 1 := fun idx ↦
    hx.integral_sq_eq_one (k.succAbove (eProd idx).1) (eProd idx).2
  have hy_mem : ∀ idx, MemOrliczPsi α (y idx) μ := fun idx ↦
    hx.memOrliczPsi (k.succAbove (eProd idx).1) (eProd idx).2
  have hy_norm : ∀ idx, psiOrliczNorm α (y idx) μ ≤ K := fun idx ↦
    hx.psiOrliczNorm_le (k.succAbove (eProd idx).1) (eProd idx).2
  set s : ℝ := c * (n : ℝ) ^ (α / 2)
  have hs0 : 0 ≤ s := mul_nonneg hc.le (Real.rpow_nonneg hn_pos.le _)
  have htail := sq_sub_one_sum_tail_bound hα1 hα2 hK hy_meas hy_indep hy_sq hy_mem hy_norm hs0
  have hsub :
      {ω | C₀ * (n : ℝ) ^ ((((m + 1 : ℕ) : ℝ) - 1) / 2) < ∏ j ∈ Finset.univ.erase k, ‖x j ω‖} ⊆
        {ω | subWeibullSumConst1 (α / 2) * sqSubOneScale α K *
            Real.sqrt ((m * n : ℕ) : ℝ) * Real.sqrt s +
            subWeibullSumConst2 (α / 2) * sqSubOneScale α K * s ^ (2 / α) ≤
          |∑ idx : Fin (m * n), ((y idx ω) ^ 2 - 1)|} := by
    intro ω hω
    dsimp only [Set.mem_ofPred_eq] at hω ⊢
    have hsum_y_eq : ∑ idx : Fin (m * n), ((y idx ω) ^ 2 - 1) =
        ∑ j : Fin m, (‖x (k.succAbove j) ω‖ ^ 2 - (n : ℝ)) := by
      have h1 : ∑ idx : Fin (m * n), ((y idx ω) ^ 2 - 1) =
          ∑ p : Fin m × Fin n, ((x (k.succAbove p.1) ω p.2) ^ 2 - 1) :=
        Fintype.sum_equiv eProd (fun idx ↦ (y idx ω) ^ 2 - 1)
          (fun p : Fin m × Fin n ↦ (x (k.succAbove p.1) ω p.2) ^ 2 - 1) (fun _ ↦ rfl)
      rw [h1, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_one]
      dsimp only
      rw [← EuclideanSpace.real_norm_sq_eq]
    rw [hsum_y_eq]
    exact hT_le.trans ((badMode_sq_sum_gt hn hC₀ x k hω).le.trans (le_abs_self _))
  simpa only [s, neg_mul] using (measureReal_mono hsub (measure_ne_top μ _)).trans htail

end Helpers

/-! ### Lemma 4.1: Norm Concentration of Sub-Weibull Vectors -/

/-- **Lemma 4.1 (`lem:4.1`, `main.tex:223-226`)**: for $\alpha \in [1, 2]$ and $K > 0$, there
exists $c > 0$ depending only on $\alpha$ and $K$ such that every random vector $x$ in
$\mathbb{R}^n$ with independent, centered, unit-variance measurable coordinates satisfying
$\|x_i\|_{\psi_\alpha} \le K$ concentrates around $\sqrt{n}$ with rate
$2 \exp(-c \min(t^2, t^\alpha))$ for all $t \ge 0$. -/
theorem lemma_4_1_norm_concentration {α K : ℝ} (hα1 : 1 ≤ α) (hα2 : α ≤ 2) (hK : 0 < K) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n : ℕ} (x : Ω → EuclideanSpace ℝ (Fin n)),
      (∀ i : Fin n, Measurable (fun ω ↦ x ω i)) →
      iIndepFun (fun i ω ↦ x ω i) μ →
      (∀ i : Fin n, ∫ ω, x ω i ∂μ = 0) →
      (∀ i : Fin n, ∫ ω, (x ω i) ^ 2 ∂μ = 1) →
      (∀ i : Fin n, MemOrliczPsi α (fun ω ↦ x ω i) μ) →
      (∀ i : Fin n, psiOrliczNorm α (fun ω ↦ x ω i) μ ≤ K) →
      ∀ t : ℝ, 0 ≤ t →
        μ.real {ω | t ≤ |‖x ω‖ - Real.sqrt n|} ≤ 2 * Real.exp (-c * min (t ^ 2) (t ^ α)) := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα1
  have hβ0 : 0 < α / 2 := half_pos hα0
  set C₁ : ℝ := subWeibullSumConst1 (α / 2)
  set C₂ : ℝ := subWeibullSumConst2 (α / 2)
  set K₂ : ℝ := sqSubOneScale α K
  have hC₁ : 0 < C₁ := subWeibullSumConst1_pos hβ0
  have hC₂ : 0 < C₂ := subWeibullSumConst2_pos hβ0
  have hK₂ : 0 < K₂ := sqSubOneScale_pos hK
  have hC1K2_pos : 0 < 2 * C₁ * K₂ := mul_pos (mul_pos zero_lt_two hC₁) hK₂
  have hC2K2_pos : 0 < 2 * C₂ * K₂ := mul_pos (mul_pos zero_lt_two hC₂) hK₂
  set c : ℝ := min ((1 / (2 * C₁ * K₂)) ^ 2) ((1 / (2 * C₂ * K₂)) ^ (α / 2))
  have hc : 0 < c := lt_min (sq_pos_of_pos (one_div_pos.mpr hC1K2_pos))
    (Real.rpow_pos_of_pos (one_div_pos.mpr hC2K2_pos) _)
  refine ⟨c, hc, ?_⟩
  intro Ω _ μ _ n x hmeas hindep _hmean hsq hmem hnorm t ht
  rcases Nat.eq_zero_or_pos n with rfl | _hn
  · have hnorm0 : ∀ ω, ‖x ω‖ = 0 := fun ω ↦ by
      have h0 : ‖x ω‖ ^ 2 = 0 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.sum_eq_zero fun i _ ↦ Fin.elim0 i
      exact sq_eq_zero_iff.mp h0
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have hprob : μ.real {ω | (0 : ℝ) ≤ |‖x ω‖ - Real.sqrt ((0 : ℕ) : ℝ)|} ≤ 1 := by
        simpa only [probReal_univ] using
          measureReal_mono (subset_univ _) (measure_ne_top μ Set.univ)
      have hexp : 2 * Real.exp (-c * min ((0 : ℝ) ^ 2) ((0 : ℝ) ^ α)) = 2 := by
        simp [hα0.ne']
      linarith
    · have hempty : {ω | t ≤ |‖x ω‖ - Real.sqrt ((0 : ℕ) : ℝ)|} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun ω (hω : t ≤ _) ↦ by
          rw [hnorm0 ω, Nat.cast_zero, Real.sqrt_zero, sub_zero, abs_zero] at hω
          linarith
      rw [hempty, measureReal_empty]
      exact mul_nonneg zero_le_two (Real.exp_nonneg _)
  · set s : ℝ := c * min (t ^ 2) (t ^ α)
    have hs0 : 0 ≤ s := mul_nonneg hc.le (le_min (sq_nonneg t) (Real.rpow_nonneg ht α))
    have htail := sq_sub_one_sum_tail_bound hα1 hα2 hK hmeas hindep hsq hmem hnorm hs0
    have hc1 : C₁ * K₂ * Real.sqrt c ≤ 1 / 2 := by
      have h1 : Real.sqrt c ≤ 1 / (2 * C₁ * K₂) :=
        (Real.sqrt_le_sqrt (min_le_left _ _)).trans_eq
          (Real.sqrt_sq (one_div_nonneg.mpr hC1K2_pos.le))
      calc C₁ * K₂ * Real.sqrt c ≤ C₁ * K₂ * (1 / (2 * C₁ * K₂)) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hC₁.le hK₂.le)
        _ = 1 / 2 := by
            rw [mul_assoc 2 C₁ K₂, mul_one_div, div_mul_eq_div_div_swap,
              div_self (mul_ne_zero hC₁.ne' hK₂.ne'), one_div]
    have hc2 : C₂ * K₂ * c ^ (2 / α) ≤ 1 / 2 := by
      have h1 : c ^ (2 / α) ≤ 1 / (2 * C₂ * K₂) := by
        calc c ^ (2 / α) ≤ ((1 / (2 * C₂ * K₂)) ^ (α / 2)) ^ (2 / α) :=
              Real.rpow_le_rpow hc.le (min_le_right _ _) (div_nonneg zero_le_two hα0.le)
          _ = 1 / (2 * C₂ * K₂) := by
              rw [← Real.rpow_mul (one_div_nonneg.mpr hC2K2_pos.le),
                show (α / 2) * (2 / α) = 1 by
                  rw [div_mul_div_comm, mul_comm α 2, div_self (mul_ne_zero two_ne_zero hα0.ne')],
                Real.rpow_one]
      calc C₂ * K₂ * c ^ (2 / α) ≤ C₂ * K₂ * (1 / (2 * C₂ * K₂)) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hC₂.le hK₂.le)
        _ = 1 / 2 := by
            rw [mul_assoc 2 C₂ K₂, mul_one_div, div_mul_eq_div_div_swap,
              div_self (mul_ne_zero hC₂.ne' hK₂.ne'), one_div]
    have hsub : {ω | t ≤ |‖x ω‖ - Real.sqrt n|} ⊆
        {ω | subWeibullSumConst1 (α / 2) * sqSubOneScale α K * Real.sqrt n * Real.sqrt s +
            subWeibullSumConst2 (α / 2) * sqSubOneScale α K * s ^ (2 / α) ≤
          |∑ i : Fin n, ((x ω i) ^ 2 - 1)|} := by
      intro ω hω
      dsimp only [Set.mem_ofPred_eq] at hω ⊢
      rw [show ∑ i : Fin n, ((x ω i) ^ 2 - 1) = ‖x ω‖ ^ 2 - (n : ℝ) by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
          ← EuclideanSpace.real_norm_sq_eq]]
      exact norm_sub_sqrt_threshold_le hα0 hC₁ hC₂ hK₂ hc hc1 hc2 ht hω
    simpa only [s, neg_mul] using (measureReal_mono hsub (measure_ne_top μ _)).trans htail

/-- Two-sided $\psi_\alpha$-type tail bound for `|‖x ω‖ - √n|` valid for all `t ≥ 0`
(obtained from `lemma_4_1_norm_concentration` by capping `c` at `Real.log 2`). -/
theorem measureReal_abs_norm_sub_sqrt_ge_rpow_le {α K : ℝ} (hα1 : 1 ≤ α) (hα2 : α ≤ 2)
    (hK : 0 < K) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n : ℕ} (x : Ω → EuclideanSpace ℝ (Fin n)),
      (∀ i : Fin n, Measurable (fun ω ↦ x ω i)) →
      iIndepFun (fun i ω ↦ x ω i) μ →
      (∀ i : Fin n, ∫ ω, x ω i ∂μ = 0) →
      (∀ i : Fin n, ∫ ω, (x ω i) ^ 2 ∂μ = 1) →
      (∀ i : Fin n, MemOrliczPsi α (fun ω ↦ x ω i) μ) →
      (∀ i : Fin n, psiOrliczNorm α (fun ω ↦ x ω i) μ ≤ K) →
      ∀ t : ℝ, 0 ≤ t →
        μ.real {ω | t ≤ |‖x ω‖ - Real.sqrt n|} ≤ 2 * Real.exp (-c * t ^ α) := by
  obtain ⟨c₁, hc₁, hlem⟩ := lemma_4_1_norm_concentration hα1 hα2 hK
  refine ⟨min c₁ (Real.log 2), lt_min hc₁ (Real.log_pos one_lt_two), ?_⟩
  intro Ω _ μ _ n x hmeas hindep hmean hsq hmem hnorm t ht
  by_cases ht1 : t ≤ 1
  · have hrpow_le : t ^ α ≤ 1 := Real.rpow_le_one ht ht1 (zero_le_one.trans hα1)
    have hexp_ge : 1 / 2 ≤ Real.exp (-min c₁ (Real.log 2) * t ^ α) := by
      have harg : -Real.log 2 ≤ -min c₁ (Real.log 2) * t ^ α := by
        have hmul : min c₁ (Real.log 2) * t ^ α ≤ Real.log 2 * 1 :=
          mul_le_mul (min_le_right _ _) hrpow_le (Real.rpow_nonneg ht α)
            (Real.log_pos one_lt_two).le
        linarith
      calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
            rw [Real.exp_neg, Real.exp_log two_pos, one_div]
        _ ≤ Real.exp (-min c₁ (Real.log 2) * t ^ α) := Real.exp_le_exp.mpr harg
    have hprob : μ.real {ω | t ≤ |‖x ω‖ - Real.sqrt n|} ≤ 1 := by
      simpa only [probReal_univ] using measureReal_mono (subset_univ _) (measure_ne_top μ Set.univ)
    linarith
  · push Not at ht1
    have hmin_eq : min (t ^ 2) (t ^ α) = t ^ α := by
      refine min_eq_right ?_
      rw [← Real.rpow_two t]
      exact Real.rpow_le_rpow_of_exponent_le ht1.le hα2
    have hbound := hlem x hmeas hindep hmean hsq hmem hnorm t ht
    rw [hmin_eq] at hbound
    refine hbound.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
    have hmul : min c₁ (Real.log 2) * t ^ α ≤ c₁ * t ^ α :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg ht α)
    linarith

/-- One-sided upper-tail corollary of Lemma 4.1 (`main.tex:302`):
$\mathbb{P}(\|x\|_2 - \sqrt{n} > t) \le 2 \exp(-c t^\alpha)$ for all $t \ge 0$. -/
theorem measureReal_norm_sub_sqrt_gt_le {α K : ℝ} (hα1 : 1 ≤ α) (hα2 : α ≤ 2) (hK : 0 < K) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n : ℕ} (x : Ω → EuclideanSpace ℝ (Fin n)),
      (∀ i : Fin n, Measurable (fun ω ↦ x ω i)) →
      iIndepFun (fun i ω ↦ x ω i) μ →
      (∀ i : Fin n, ∫ ω, x ω i ∂μ = 0) →
      (∀ i : Fin n, ∫ ω, (x ω i) ^ 2 ∂μ = 1) →
      (∀ i : Fin n, MemOrliczPsi α (fun ω ↦ x ω i) μ) →
      (∀ i : Fin n, psiOrliczNorm α (fun ω ↦ x ω i) μ ≤ K) →
      ∀ t : ℝ, 0 ≤ t →
        μ.real {ω | t < ‖x ω‖ - Real.sqrt n} ≤ 2 * Real.exp (-c * t ^ α) := by
  obtain ⟨c, hc, hbound⟩ := measureReal_abs_norm_sub_sqrt_ge_rpow_le hα1 hα2 hK
  refine ⟨c, hc, ?_⟩
  intro Ω _ μ _ n x hmeas hindep hmean hsq hmem hnorm t ht
  have hsub : {ω | t < ‖x ω‖ - Real.sqrt n} ⊆ {ω | t ≤ |‖x ω‖ - Real.sqrt n|} := fun ω hω ↦ by
    dsimp only [Set.mem_ofPred_eq] at hω ⊢
    exact (le_of_lt hω).trans (le_abs_self _)
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans
    (hbound x hmeas hindep hmean hsq hmem hnorm t ht)

/-- Uniform $\psi_\alpha$-Orlicz norm bound for `‖x ω‖ - √n` independent of dimension `n`. -/
theorem memOrliczPsi_norm_sub_sqrt {α K : ℝ} (hα1 : 1 ≤ α) (hα2 : α ≤ 2) (hK : 0 < K) :
    ∃ M : ℝ, 0 < M ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n : ℕ} (x : Ω → EuclideanSpace ℝ (Fin n)),
      (∀ i : Fin n, Measurable (fun ω ↦ x ω i)) →
      iIndepFun (fun i ω ↦ x ω i) μ →
      (∀ i : Fin n, ∫ ω, x ω i ∂μ = 0) →
      (∀ i : Fin n, ∫ ω, (x ω i) ^ 2 ∂μ = 1) →
      (∀ i : Fin n, MemOrliczPsi α (fun ω ↦ x ω i) μ) →
      (∀ i : Fin n, psiOrliczNorm α (fun ω ↦ x ω i) μ ≤ K) →
      MemOrliczPsi α (fun ω ↦ ‖x ω‖ - Real.sqrt n) μ ∧
        psiOrliczNorm α (fun ω ↦ ‖x ω‖ - Real.sqrt n) μ ≤ M := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα1
  obtain ⟨c, hc, htail⟩ := measureReal_abs_norm_sub_sqrt_ge_rpow_le hα1 hα2 hK
  obtain ⟨K_tail, hK_tail, hconverse⟩ :=
    exists_psiOrliczNorm_le_of_subWeibull_tail hα0 zero_le_two
  set B : ℝ := c ^ (-(1 / α))
  have hB : 0 < B := Real.rpow_pos_of_pos hc _
  have hBα : B ^ α = c⁻¹ := by
    rw [← Real.rpow_mul hc.le, neg_mul, one_div_mul_cancel hα0.ne', Real.rpow_neg_one]
  refine ⟨K_tail * (0 + B), mul_pos hK_tail (by linarith), ?_⟩
  intro Ω _ μ _ n x hmeas hindep hmean hsq hmem hnorm
  have hx_meas : AEStronglyMeasurable (fun ω ↦ ‖x ω‖ - Real.sqrt n) μ :=
    (((measurable_euclideanSpace_of_coords hmeas).norm).sub measurable_const).aestronglyMeasurable
  refine hconverse le_rfl hB hx_meas fun t ht ↦ ?_
  have htail' := htail x hmeas hindep hmean hsq hmem hnorm t ht
  simpa only [zero_add] using htail'.trans_eq (by
    congr 2
    rw [Real.div_rpow ht hB.le, hBα, div_inv_eq_mul]
    ring)

/-- Non-positivity of $\mathbb{E}[\|x\|_2 - \sqrt{n}]$ by Jensen's inequality
$(\mathbb{E}[\|x\|_2])^2 \le \mathbb{E}[\|x\|_2^2] = n$. -/
theorem integral_norm_sub_sqrt_le_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (x : Ω → EuclideanSpace ℝ (Fin n))
    (hmeas : ∀ i : Fin n, Measurable (fun ω ↦ x ω i))
    (hint_sq : ∀ i : Fin n, Integrable (fun ω ↦ (x ω i) ^ 2) μ)
    (hsq : ∀ i : Fin n, ∫ ω, (x ω i) ^ 2 ∂μ = 1) :
    ∫ ω, (‖x ω‖ - Real.sqrt n) ∂μ ≤ 0 := by
  have hx_meas : Measurable x := measurable_euclideanSpace_of_coords hmeas
  have hnorm_sq_int : Integrable (fun ω ↦ ‖x ω‖ ^ 2) μ := by
    have heq : (fun ω ↦ ‖x ω‖ ^ 2) = fun ω ↦ ∑ i : Fin n, (x ω i) ^ 2 := by
      ext ω; exact EuclideanSpace.real_norm_sq_eq (x ω)
    rw [heq]
    exact integrable_sum_finset Finset.univ fun i _ ↦ hint_sq i
  have hnorm_int : Integrable (fun ω ↦ ‖x ω‖) μ := by
    refine ((integrable_const (1 : ℝ)).add hnorm_sq_int).mono'
      hx_meas.norm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), Pi.add_apply]
    by_cases h1 : ‖x ω‖ ≤ 1
    · linarith [sq_nonneg ‖x ω‖]
    · push Not at h1
      calc ‖x ω‖ = ‖x ω‖ * 1 := (mul_one _).symm
        _ ≤ ‖x ω‖ * ‖x ω‖ := mul_le_mul_of_nonneg_left h1.le (norm_nonneg _)
        _ = ‖x ω‖ ^ 2 := (sq _).symm
        _ ≤ 1 + ‖x ω‖ ^ 2 := le_add_of_nonneg_left zero_le_one
  have hsq_eq : ∫ ω, ‖x ω‖ ^ 2 ∂μ = (n : ℝ) := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    rw [integral_sum_finset Finset.univ fun i _ ↦ hint_sq i]
    simp only [hsq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  set m : ℝ := ∫ ω, ‖x ω‖ ∂μ
  have hvar_nonneg : 0 ≤ ∫ ω, (‖x ω‖ - m) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
  have hvar_eq : ∫ ω, (‖x ω‖ - m) ^ 2 ∂μ = (n : ℝ) - m ^ 2 := by
    have h2m_int : Integrable (fun ω ↦ 2 * m * ‖x ω‖) μ := hnorm_int.const_mul (2 * m)
    have hsub_int : Integrable (fun ω ↦ ‖x ω‖ ^ 2 - 2 * m * ‖x ω‖) μ :=
      hnorm_sq_int.sub h2m_int
    have heq : (fun ω ↦ (‖x ω‖ - m) ^ 2) =
        fun ω ↦ (‖x ω‖ ^ 2 - 2 * m * ‖x ω‖) + m ^ 2 := by
      ext ω; ring
    rw [heq, integral_add (f := fun ω ↦ ‖x ω‖ ^ 2 - 2 * m * ‖x ω‖) (g := fun _ ↦ m ^ 2)
        hsub_int (integrable_const (m ^ 2)),
      integral_sub (f := fun ω ↦ ‖x ω‖ ^ 2) (g := fun ω ↦ 2 * m * ‖x ω‖) hnorm_sq_int h2m_int,
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul, hsq_eq]
    change (n : ℝ) - (2 * m) * m + m ^ 2 = (n : ℝ) - m ^ 2
    ring
  have hjensen : m ^ 2 ≤ (n : ℝ) := by linarith
  have hle_sqrt : m ≤ Real.sqrt n := Real.le_sqrt_of_sq_le hjensen
  rw [integral_sub hnorm_int (integrable_const (Real.sqrt n)), integral_const, probReal_univ,
    smul_eq_mul, one_mul]
  exact sub_nonpos.mpr hle_sqrt

/-! ### Proposition 4.2: Generalized Maximal Inequality -/

/-- **Proposition 4.2 (`prop:4.2`, `main.tex:246-255`, Generalized Maximal Inequality)**:
for $\alpha \in [1, 2]$, $K > 0$, and $C_0 > 1$, there exists $c > 0$ depending only on
$\alpha, K, C_0$ such that for every $n \in \mathbb{N}$ there exists $d_0 \ge \max(2, n^{1 -
\alpha/2})$
with $\mathbb{P}(\mathcal{E}^c) \le 2 d \exp(-c n^{\alpha/2})$ for all $d \le d_0$ and all
simple random tensors $x = x_1 \otimes \cdots \otimes x_d$ of class $\mathcal{S}_\alpha$. -/
theorem prop_4_2_generalized_maximal_inequality {α K C₀ : ℝ}
    (hα1 : 1 ≤ α) (hα2 : α ≤ 2) (hK : 0 < K) (hC₀ : 1 < C₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∃ d₀ : ℕ,
      2 ≤ d₀ ∧ (n : ℝ) ^ (1 - α / 2) ≤ (d₀ : ℝ) ∧
      ∀ d : ℕ, d ≤ d₀ →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
          {x : Fin d → Ω → EuclideanSpace ℝ (Fin n)},
          IsSimpleRandomTensor μ n d α K x →
          μ.real (goodEvent C₀ x)ᶜ ≤ 2 * (d : ℝ) * Real.exp (-c * (n : ℝ) ^ (α / 2)) := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα1
  have hβ0 : 0 < α / 2 := half_pos hα0
  have hlogC : 0 < Real.log C₀ := Real.log_pos hC₀
  set C₁ : ℝ := subWeibullSumConst1 (α / 2)
  set C₂ : ℝ := subWeibullSumConst2 (α / 2)
  set K₂ : ℝ := sqSubOneScale α K
  have hC₁ : 0 < C₁ := subWeibullSumConst1_pos hβ0
  have hC₂ : 0 < C₂ := subWeibullSumConst2_pos hβ0
  have hK₂ : 0 < K₂ := sqSubOneScale_pos hK
  set c : ℝ := min ((Real.log C₀ / (C₁ * K₂)) ^ 2) ((Real.log C₀ / (C₂ * K₂)) ^ (α / 2))
  have hc : 0 < c := lt_min (sq_pos_of_pos (div_pos hlogC (mul_pos hC₁ hK₂)))
    (Real.rpow_pos_of_pos (div_pos hlogC (mul_pos hC₂ hK₂)) _)
  refine ⟨c, hc, fun n ↦ ?_⟩
  set d₀ : ℕ := max 2 (1 + Nat.floor ((n : ℝ) ^ (1 - α / 2)))
  refine ⟨d₀, le_max_left _ _, ?_, ?_⟩
  · have hlt : (n : ℝ) ^ (1 - α / 2) < ((1 + Nat.floor ((n : ℝ) ^ (1 - α / 2)) : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith [Nat.lt_floor_add_one ((n : ℝ) ^ (1 - α / 2))]
    exact hlt.le.trans (Nat.cast_le.mpr (le_max_right _ _))
  · intro d hd Ω _ μ _ x hx
    by_cases hdeg : n = 0 ∨ d ≤ 1
    · rw [goodEvent_eq_univ_of_degenerate hC₀.le x hdeg, Set.compl_univ, measureReal_empty]
      exact mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg d)) (Real.exp_nonneg _)
    · rw [not_or, not_le] at hdeg
      rcases hdeg with ⟨hn_zero, hd2⟩
      have hn : 1 ≤ n := Nat.pos_of_ne_zero hn_zero
      cases d with
      | zero => exact absurd hd2 (Nat.not_lt_zero _)
      | succ m =>
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hfloor_ge : 1 ≤ Nat.floor ((n : ℝ) ^ (1 - α / 2)) := by
          rw [Nat.one_le_floor_iff]
          exact Real.one_le_rpow (by exact_mod_cast hn) (by linarith)
        have hd₀_eq : d₀ = 1 + Nat.floor ((n : ℝ) ^ (1 - α / 2)) :=
          max_eq_right (by omega)
        have hm_le_rpow : (m : ℝ) ≤ (n : ℝ) ^ (1 - α / 2) := by
          have hm_floor : m ≤ Nat.floor ((n : ℝ) ^ (1 - α / 2)) :=
            Nat.succ_le_succ_iff.mp (hd.trans_eq (hd₀_eq.trans (Nat.add_comm 1 _)))
          exact (Nat.cast_le.mpr hm_floor).trans (Nat.floor_le (Real.rpow_nonneg hn_pos.le _))
        have hdouble := iIndepFun_double_of_vec_coord hx.indep_vec hx.indep_coord
        let A : Fin (m + 1) → Set Ω := fun k ↦
          {ω | C₀ * (n : ℝ) ^ ((((m + 1 : ℕ) : ℝ) - 1) / 2) <
            ∏ j ∈ Finset.univ.erase k, ‖x j ω‖}
        have hcompl : (goodEvent C₀ x)ᶜ = ⋃ k : Fin (m + 1), A k := by
          ext ω
          simp only [Set.mem_compl_iff, mem_goodEvent_iff, Set.mem_iUnion, A, not_forall, not_le]
          rfl
        rw [hcompl]
        have hunion := measureReal_iUnion_fintype_le (μ := μ) A
        have hc1 : C₁ * K₂ * Real.sqrt c ≤ Real.log C₀ := by
          have h1 : Real.sqrt c ≤ Real.log C₀ / (C₁ * K₂) :=
            (Real.sqrt_le_sqrt (min_le_left _ _)).trans_eq
              (Real.sqrt_sq (div_pos hlogC (mul_pos hC₁ hK₂)).le)
          calc C₁ * K₂ * Real.sqrt c ≤ C₁ * K₂ * (Real.log C₀ / (C₁ * K₂)) :=
                mul_le_mul_of_nonneg_left h1 (mul_pos hC₁ hK₂).le
            _ = Real.log C₀ := mul_div_cancel₀ _ (mul_ne_zero hC₁.ne' hK₂.ne')
        have hc2 : C₂ * K₂ * c ^ (2 / α) ≤ Real.log C₀ := by
          have h1 : c ^ (2 / α) ≤ Real.log C₀ / (C₂ * K₂) := by
            calc c ^ (2 / α) ≤ ((Real.log C₀ / (C₂ * K₂)) ^ (α / 2)) ^ (2 / α) :=
                  Real.rpow_le_rpow hc.le (min_le_right _ _) (div_pos zero_lt_two hα0).le
              _ = Real.log C₀ / (C₂ * K₂) := by
                  rw [← Real.rpow_mul (div_pos hlogC (mul_pos hC₂ hK₂)).le,
                    show (α / 2) * (2 / α) = 1 by
                      rw [div_mul_div_comm, mul_comm α 2,
                        div_self (mul_ne_zero two_ne_zero hα0.ne')],
                    Real.rpow_one]
          calc C₂ * K₂ * c ^ (2 / α) ≤ C₂ * K₂ * (Real.log C₀ / (C₂ * K₂)) :=
                mul_le_mul_of_nonneg_left h1 (mul_pos hC₂ hK₂).le
            _ = Real.log C₀ := mul_div_cancel₀ _ (mul_ne_zero hC₂.ne' hK₂.ne')
        have hT_le := prop_4_2_threshold_le hα0 hC₁ hK₂ hc hc1 hc2 hn hm_le_rpow
        dsimp only [C₁, C₂, K₂] at hT_le
        have hAk_bound : ∀ k : Fin (m + 1),
            μ.real (A k) ≤ 2 * Real.exp (-c * (n : ℝ) ^ (α / 2)) :=
          prop_4_2_badMode_measure_le hα1 hα2 hK hC₀ hc hn x hx hdouble hT_le
        calc μ.real (⋃ k : Fin (m + 1), A k)
            ≤ ∑ k : Fin (m + 1), μ.real (A k) := hunion
          _ ≤ ∑ _ : Fin (m + 1), 2 * Real.exp (-c * (n : ℝ) ^ (α / 2)) :=
              Finset.sum_le_sum fun k _ ↦ hAk_bound k
          _ = 2 * ((m + 1 : ℕ) : ℝ) * Real.exp (-c * (n : ℝ) ^ (α / 2)) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

end Papers.arxiv_2509_03439

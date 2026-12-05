module
/- Source paper attribution (adapted work):
Title: On the supremum and its location of the standardized uniform empirical process
Authors: Dietmar Ferger
Source: arXiv:2512.17674 (v1), https://arxiv.org/abs/2512.17674
Copyright: Copyright (c) 2025 Dietmar Ferger
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2512_17674.MaximizerLocation

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration

/-!
# Finite-Grid Martingale-Square Maximal Inequality for the Empirical Process

This module develops the discrete finite-grid martingale-square optional-stopping inequality and
telescoping logarithmic step bound used to prove Lemma 1 of Dietmar Ferger, *On the supremum and
its location of the standardized uniform
empirical process* (`arXiv:2512.17674v1`).

## Main declarations

* `Papers.arxiv_2512_17674.unifPi`: canonical product probability measure
  `Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1` on `Fin n → ℝ`.
* `Papers.arxiv_2512_17674.probReal_max_grid_gt_le`: finite-grid weighted optional-stopping
  maximal inequality for $(F_n(s_r) - s_r)/\sqrt{s_r(1 - s_r)}$ along any strictly increasing grid
  $0 < s_0 < s_1 < \dots < s_N < 1$.
* `Papers.arxiv_2512_17674.sum_grid_step_le_log`: telescoping integral bound
  $\sum_{k=0}^{N-1} \frac{s_{k+1} - s_k}{s_{k+1}(1 - s_k)} \le
  \log\frac{s_N}{1 - s_N} - \log\frac{s_0}{1 - s_0}$.

## Source correspondence

From `MaximizerStandardizedEmpiricalProcess.tex`
(`arXiv:2512.17674v1`, Section 2, display `\label{left}`):

* `\label{left}` (discrete grid foundation):
  `Papers.arxiv_2512_17674.probReal_max_grid_gt_le`,
  `Papers.arxiv_2512_17674.sum_grid_step_le_log`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2512_17674

open Filter MeasureTheory Set TauCeti TauCeti.Probability ProbabilityTheory
open scoped ENNReal Finset Topology

/-! ### Discrete cylinder martingale identity and finite-grid maximal inequality -/

section DiscreteGridMaximal

/-- Canonical `n`-fold product of `uniformMeasure 0 1` on `Fin n → ℝ`. -/
abbrev unifPi (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ uniformMeasure (0 : ℝ) 1

private def gridMartingale (n : ℕ) (x : Fin n → ℝ) (s : ℝ) : ℝ :=
  (((n : ℝ)⁻¹ * ∑ i : Fin n, (Set.Iic s).indicator (1 : ℝ → ℝ) (x i)) - s) / (1 - s)

private def gridWeight (s : ℝ) : ℝ := (1 - s) / s

private lemma gridWeight_mul_sq_eq {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    gridWeight s * (gridMartingale n x s) ^ 2 =
      (((@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x s - s) / √(s * (1 - s))) ^ 2) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [gridWeight, gridMartingale, empiricalCdfOfFintype_apply, Fintype.card_fin]
  have hs1_pos : 0 < 1 - s := sub_pos.mpr hs1
  rw [div_pow, div_pow, Real.sq_sqrt (mul_pos hs0 hs1_pos).le]
  field_simp [hs0.ne', hs1_pos.ne']

private lemma integral_eval_unifPi {n : ℕ} (i : Fin n) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ x : Fin n → ℝ, g (x i) ∂(unifPi n) = ∫ u : ℝ, g u ∂(uniformMeasure 0 1) := by
  have hmp := measurePreserving_eval (fun _ : Fin n ↦ uniformMeasure 0 1) i
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable]

private lemma integrable_indicator_one_of_finite {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {s : Set α} (hs : MeasurableSet s) :
    Integrable (s.indicator (1 : α → ℝ)) μ :=
  (integrable_indicator_iff hs).mpr (integrable_const 1)

private lemma measurable_gridMartingale (n : ℕ) (s : ℝ) :
    Measurable fun x : Fin n → ℝ ↦ gridMartingale n x s := by
  unfold gridMartingale
  refine ((measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)).sub
    measurable_const).div_const _
  exact (measurable_const.indicator measurableSet_Iic).comp (measurable_pi_apply i)

private lemma abs_gridMartingale_le {n : ℕ} (x : Fin n → ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    |gridMartingale n x s| ≤ 1 / (1 - s) := by
  have hs1_pos : 0 < 1 - s := sub_pos.mpr hs1
  rw [gridMartingale, abs_div, abs_of_pos hs1_pos]
  refine div_le_div_of_nonneg_right ?_ hs1_pos.le
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [abs_of_nonneg hs0]; linarith
  · have hnn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (Set.Iic s).indicator (1 : ℝ → ℝ) (x i) := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
      by_cases hx : x i ≤ s <;> simp [hx]
    have hle1 : (n : ℝ)⁻¹ * ∑ i : Fin n, (Set.Iic s).indicator (1 : ℝ → ℝ) (x i) ≤ 1 := by
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, (Set.Iic s).indicator (1 : ℝ → ℝ) (x i)
          ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
            by_cases hx : x i ≤ s <;> simp [hx]
        _ = 1 := by
            simp [inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr hn.ne')]
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩

private lemma integrable_gridMartingale_sq (n : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Integrable (fun x : Fin n → ℝ ↦ (gridMartingale n x s) ^ 2) (unifPi n) := by
  refine Integrable.of_bound ((measurable_gridMartingale n s).pow_const 2).aestronglyMeasurable
    ((1 / (1 - s)) ^ 2) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_sq]
  have hb := abs_le.mp (abs_gridMartingale_le x hs0 hs1)
  exact sq_le_sq' hb.1 hb.2

private lemma integral_gridMartingale_sq {n : ℕ} (hn : 0 < n) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∫ x : Fin n → ℝ, (gridMartingale n x s) ^ 2 ∂(unifPi n) = (n : ℝ)⁻¹ * (s / (1 - s)) := by
  have hs1_pos : 0 < 1 - s := sub_pos.mpr hs1
  let Z : Fin n → (Fin n → ℝ) → ℝ := fun i x ↦ (Set.Iic s).indicator (1 : ℝ → ℝ) (x i) - s
  have hZ_meas : ∀ i : Fin n, Measurable (Z i) := fun i ↦
    ((measurable_const.indicator measurableSet_Iic).comp (measurable_pi_apply i)).sub
      measurable_const
  have hZ_bound : ∀ i : Fin n, ∀ x : Fin n → ℝ, |Z i x| ≤ 1 := fun i x ↦ by
    dsimp [Z]; by_cases h : x i ≤ s <;> simp [h, abs_le] <;> constructor <;> linarith
  have hZ_int : ∀ i : Fin n, Integrable (Z i) (unifPi n) := fun i ↦
    Integrable.of_bound (hZ_meas i).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hZ_bound i x)
  have hZ_prod_int : ∀ i j : Fin n, Integrable (fun x ↦ Z i x * Z j x) (unifPi n) := fun i j ↦
    Integrable.of_bound ((hZ_meas i).mul (hZ_meas j)).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        simpa using mul_le_mul (hZ_bound i x) (hZ_bound j x) (abs_nonneg _) zero_le_one)
  have hZ_mean : ∀ i : Fin n, ∫ x, Z i x ∂(unifPi n) = 0 := fun i ↦ by
    have h1 : ∫ x, (Set.Iic s).indicator (1 : ℝ → ℝ) (x i) ∂(unifPi n) =
        ∫ u, (Set.Iic s).indicator (1 : ℝ → ℝ) u ∂(uniformMeasure 0 1) :=
      integral_eval_unifPi i (measurable_const.indicator measurableSet_Iic)
    have h2 : ∫ u, (Set.Iic s).indicator (1 : ℝ → ℝ) u ∂(uniformMeasure 0 1) = s := by
      rw [integral_indicator measurableSet_Iic]
      simp only [Pi.one_apply, integral_const, smul_eq_mul, mul_one, measureReal_def,
        Measure.restrict_apply_univ]
      have hcdf := cdf_uniformMeasure zero_lt_one s
      rw [cdf_eq_real, measureReal_def] at hcdf
      rcases eq_or_lt_of_le hs0 with rfl | hs0_pos
      · simpa using hcdf
      · simpa [hs0_pos.not_ge, hs1.not_ge] using hcdf
    rw [integral_sub ((hZ_int i).add (integrable_const s) |>.congr (Eventually.of_forall fun x ↦ by
      simp [Z])) (integrable_const s), h1, h2, integral_const, probReal_univ, one_smul, sub_self]
  have hZ_sq : ∀ i : Fin n, ∫ x, Z i x * Z i x ∂(unifPi n) = s * (1 - s) := fun i ↦ by
    have h1 : ∫ x, Z i x * Z i x ∂(unifPi n) =
        ∫ u, ((Set.Iic s).indicator (1 : ℝ → ℝ) u - s) ^ 2 ∂(uniformMeasure 0 1) := by
      have hsq_eq : (fun x : Fin n → ℝ ↦ Z i x * Z i x) =
          fun x ↦ ((Set.Iic s).indicator (1 : ℝ → ℝ) (x i) - s) ^ 2 := by
        ext x; simp [Z, sq]
      rw [hsq_eq]
      exact integral_eval_unifPi i
        (((measurable_const.indicator measurableSet_Iic).sub measurable_const).pow_const 2)
    have hind_int : Integrable (fun u : ℝ ↦ (Set.Iic s).indicator (1 : ℝ → ℝ) u)
        (uniformMeasure 0 1) :=
      integrable_indicator_one_of_finite _ measurableSet_Iic
    have hind_val : ∫ u, (Set.Iic s).indicator (1 : ℝ → ℝ) u ∂(uniformMeasure 0 1) = s := by
      rw [integral_indicator measurableSet_Iic]
      simp only [Pi.one_apply, integral_const, smul_eq_mul, mul_one, measureReal_def,
        Measure.restrict_apply_univ]
      have hcdf := cdf_uniformMeasure zero_lt_one s
      rw [cdf_eq_real, measureReal_def] at hcdf
      rcases eq_or_lt_of_le hs0 with rfl | hs0_pos
      · simpa using hcdf
      · simpa [hs0_pos.not_ge, hs1.not_ge] using hcdf
    have hsq_id : (fun u : ℝ ↦ ((Set.Iic s).indicator (1 : ℝ → ℝ) u - s) ^ 2) =
        fun u ↦ (1 - 2 * s) * (Set.Iic s).indicator (1 : ℝ → ℝ) u + s ^ 2 := by
      ext u; by_cases hu : u ≤ s <;> simp [hu]; ring
    rw [h1, hsq_id, integral_add (hind_int.const_mul _) (integrable_const _),
      integral_const_mul, hind_val, integral_const, probReal_univ, one_smul]
    ring
  have hindep : iIndepFun Z (unifPi n) :=
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp
      (fun _ u ↦ (Set.Iic s).indicator (1 : ℝ → ℝ) u - s)
      (fun _ ↦ (measurable_const.indicator measurableSet_Iic).sub measurable_const)
  have hM_eq : (fun x : Fin n → ℝ ↦ (gridMartingale n x s) ^ 2) =
      fun x ↦ ((n : ℝ) * (1 - s))⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, Z i x * Z j x := by
    ext x
    have hsum_z : ∑ i : Fin n, Z i x =
        (∑ i : Fin n, (Set.Iic s).indicator (1 : ℝ → ℝ) (x i)) - (n : ℝ) * s := by
      simp [Z, Finset.sum_sub_distrib]
    have hM1 : gridMartingale n x s = ((n : ℝ) * (1 - s))⁻¹ * ∑ i : Fin n, Z i x := by
      rw [hsum_z, gridMartingale]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp [hn_ne, hs1_pos.ne']
    rw [hM1, mul_pow, sq (∑ i : Fin n, Z i x), Finset.sum_mul_sum]
  rw [hM_eq, integral_const_mul,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hZ_prod_int i j]
  have hinner : ∀ i ∈ Finset.univ, ∫ x, ∑ j : Fin n, Z i x * Z j x ∂(unifPi n) = s * (1 - s) := by
    intro i _
    rw [integral_finsetSum _ fun j _ ↦ hZ_prod_int i j, Finset.sum_eq_single i]
    · exact hZ_sq i
    · intro j _ hji
      rw [(hindep.indepFun hji.symm).integral_fun_mul_eq_mul_integral
        (hZ_int i).aestronglyMeasurable (hZ_int j).aestronglyMeasurable,
        hZ_mean i, hZ_mean j, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn_ne, hs1_pos.ne']

private def prefixMatch {n N : ℕ} (s : Fin (N + 1) → ℝ) (k : ℕ) (hk : k ≤ N)
    (b : Fin n → Fin (k + 1) → Bool) (x : Fin n → ℝ) : Prop :=
  ∀ (i : Fin n) (r : Fin (k + 1)),
    decide (x i ≤ s ⟨r.1, by omega⟩) = b i r

private instance decidablePrefixMatch {n N : ℕ} (s : Fin (N + 1) → ℝ) (k : ℕ) (hk : k ≤ N)
    (b : Fin n → Fin (k + 1) → Bool) (x : Fin n → ℝ) : Decidable (prefixMatch s k hk b x) :=
  Fintype.decidableForallFintype

private def patternVal {n : ℕ} (s : ℝ) {k : ℕ} (b : Fin n → Fin (k + 1) → Bool) : ℝ :=
  (((n : ℝ)⁻¹ * ∑ i : Fin n, if b i ⟨k, Nat.lt_succ_self k⟩ then (1 : ℝ) else 0) - s) / (1 - s)

private lemma gridMartingale_eq_patternVal {n N : ℕ} {s : Fin (N + 1) → ℝ} {k : ℕ} (hk : k ≤ N)
    {b : Fin n → Fin (k + 1) → Bool} {x : Fin n → ℝ} (hx : prefixMatch s k hk b x) :
    gridMartingale n x (s ⟨k, Nat.lt_succ_of_le hk⟩) =
      patternVal (s ⟨k, Nat.lt_succ_of_le hk⟩) b := by
  unfold gridMartingale patternVal
  congr 3
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := hx i ⟨k, Nat.lt_succ_self k⟩
  by_cases hle : x i ≤ s ⟨k, Nat.lt_succ_of_le hk⟩
  · have hb : b i ⟨k, Nat.lt_succ_self k⟩ = true := by
      rw [← h, decide_eq_true_eq]; exact hle
    simp [hle, hb]
  · have hb : b i ⟨k, Nat.lt_succ_self k⟩ = false := by
      rw [← h, decide_eq_false_iff_not]; exact hle
    simp [hle, hb]

private def coordCell {N : ℕ} (s : Fin (N + 1) → ℝ) (k : ℕ) (hk : k ≤ N)
    (bi : Fin (k + 1) → Bool) : Set ℝ :=
  ⋂ r : Fin (k + 1), if bi r then Set.Iic (s ⟨r.1, by omega⟩) else Set.Ioi (s ⟨r.1, by omega⟩)

private lemma measurableSet_coordCell {N : ℕ} (s : Fin (N + 1) → ℝ) (k : ℕ) (hk : k ≤ N)
    (bi : Fin (k + 1) → Bool) : MeasurableSet (coordCell s k hk bi) := by
  refine MeasurableSet.iInter fun r ↦ ?_
  cases bi r <;> simp [measurableSet_Ioi, measurableSet_Iic]

private lemma mem_coordCell_iff {N : ℕ} (s : Fin (N + 1) → ℝ) (k : ℕ) (hk : k ≤ N)
    (bi : Fin (k + 1) → Bool) (u : ℝ) :
    u ∈ coordCell s k hk bi ↔ ∀ r : Fin (k + 1), decide (u ≤ s ⟨r.1, by omega⟩) = bi r := by
  simp only [coordCell, Set.mem_iInter]
  refine forall_congr' fun r ↦ ?_
  cases bi r <;> simp [not_le]

private lemma prefixMatch_iff_pi {n N : ℕ} (s : Fin (N + 1) → ℝ) (k : ℕ) (hk : k ≤ N)
    (b : Fin n → Fin (k + 1) → Bool) (x : Fin n → ℝ) :
    prefixMatch s k hk b x ↔ ∀ i : Fin n, x i ∈ coordCell s k hk (b i) := by
  simp only [prefixMatch, mem_coordCell_iff]

private lemma measurableSet_prefixMatch {n N : ℕ} (s : Fin (N + 1) → ℝ) (k : ℕ) (hk : k ≤ N)
    (b : Fin n → Fin (k + 1) → Bool) :
    MeasurableSet {x : Fin n → ℝ | prefixMatch s k hk b x} := by
  have heq : {x : Fin n → ℝ | prefixMatch s k hk b x} =
      ⋂ i : Fin n, (fun x : Fin n → ℝ ↦ x i) ⁻¹' coordCell s k hk (b i) := by
    ext x; simp [prefixMatch_iff_pi]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) (measurableSet_coordCell s k hk (b i))

private lemma uniform_coordCell_step {N : ℕ} {s : Fin (N + 1) → ℝ} (hs_mono : StrictMono s)
    (hs_pos : ∀ r : Fin (N + 1), 0 < s r) (hs_lt1 : ∀ r : Fin (N + 1), s r < 1)
    {k j : ℕ} (hkj : k ≤ j) (hj : j ≤ N) (bi : Fin (k + 1) → Bool) :
    (uniformMeasure (0 : ℝ) 1).real
        (coordCell s k (hkj.trans hj) bi ∩ Set.Iic (s ⟨j, Nat.lt_succ_of_le hj⟩)) -
        s ⟨j, Nat.lt_succ_of_le hj⟩ *
          (uniformMeasure (0 : ℝ) 1).real (coordCell s k (hkj.trans hj) bi) =
      ((1 - s ⟨j, Nat.lt_succ_of_le hj⟩) / (1 - s ⟨k, Nat.lt_succ_of_le (hkj.trans hj)⟩)) *
        ((if bi ⟨k, Nat.lt_succ_self k⟩ then (1 : ℝ) else 0) -
          s ⟨k, Nat.lt_succ_of_le (hkj.trans hj)⟩) *
        (uniformMeasure (0 : ℝ) 1).real (coordCell s k (hkj.trans hj) bi) := by
  have hkN : k ≤ N := hkj.trans hj
  set ik : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hkN⟩
  set ij : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  set sk := s ik
  set sj := s ij
  have hsk_pos : 0 < sk := hs_pos ik
  have hsk_lt1 : sk < 1 := hs_lt1 ik
  have hsj_lt1 : sj < 1 := hs_lt1 ij
  have hsk_le_sj : sk ≤ sj := hs_mono.monotone (Fin.mk_le_mk.mpr hkj)
  by_cases hbk : bi ⟨k, Nat.lt_succ_self k⟩ = true
  · have hsub : coordCell s k hkN bi ⊆ Set.Iic sj := by
      intro u hu
      have hk_mem := (mem_coordCell_iff s k hkN bi u).mp hu ⟨k, Nat.lt_succ_self k⟩
      rw [hbk, decide_eq_true_eq] at hk_mem
      exact hk_mem.trans hsk_le_sj
    rw [Set.inter_eq_left.mpr hsub, hbk]
    simp only [↓reduceIte]
    field_simp [sub_ne_zero.mpr hsk_lt1.ne']
  · have hbk_f : bi ⟨k, Nat.lt_succ_self k⟩ = false := Bool.eq_false_iff.mpr hbk
    rw [hbk_f]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hemp : (coordCell s k hkN bi).Nonempty
    · obtain ⟨u₀, hu₀⟩ := hemp
      have hu₀_all := (mem_coordCell_iff s k hkN bi u₀).mp hu₀
      have hcell_eq : coordCell s k hkN bi = Set.Ioi sk := by
        ext u
        rw [mem_coordCell_iff]
        constructor
        · intro hu
          have h := hu ⟨k, Nat.lt_succ_self k⟩
          rw [hbk_f, decide_eq_false_iff_not, not_le] at h
          exact h
        · intro hu r
          have hr₀ := hu₀_all r
          cases hbr : bi r
          · rw [hbr] at hr₀
            rw [decide_eq_false_iff_not, not_le] at hr₀ ⊢
            have hr_le : s ⟨r.1, by omega⟩ ≤ sk :=
              hs_mono.monotone (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp r.2))
            exact hr_le.trans_lt hu
          · rw [hbr, decide_eq_true_eq] at hr₀
            have hk_lt : sk < s ⟨r.1, by omega⟩ := by
              have hk₀ := hu₀_all ⟨k, Nat.lt_succ_self k⟩
              rw [hbk_f, decide_eq_false_iff_not, not_le] at hk₀
              exact hk₀.trans_le hr₀
            have hr_gt : k < r.1 := by
              by_contra! hle
              exact hk_lt.not_ge (hs_mono.monotone (Fin.mk_le_mk.mpr hle))
            omega
      have h0_a : (uniformMeasure (0 : ℝ) 1).real (Set.Ioi sk) = 1 - sk := by
        have heq_set : Set.Ioi sk ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc sk 1 := by
          ext u; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
          exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hsk_pos.trans h1, h2⟩⟩
        simp only [measureReal_def, uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one,
          inv_one, one_smul]
        rw [Measure.restrict_apply measurableSet_Ioi, heq_set, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hsk_lt1.le)]
      have h0_b : (uniformMeasure (0 : ℝ) 1).real (Set.Ioi sk ∩ Set.Iic sj) = sj - sk := by
        have heq_set : Set.Ioi sk ∩ Set.Iic sj ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc sk sj := by
          ext u; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iic, Set.mem_Ioc]
          exact ⟨fun ⟨⟨h1, h2⟩, _, _⟩ ↦ ⟨h1, h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, hsk_pos.trans h1, h2.trans hsj_lt1.le⟩⟩
        simp only [measureReal_def, uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one,
          inv_one, one_smul]
        rw [Measure.restrict_apply (measurableSet_Ioi.inter measurableSet_Iic), heq_set,
          Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hsk_le_sj)]
      rw [hcell_eq, h0_a, h0_b]
      field_simp [sub_ne_zero.mpr hsk_lt1.ne']
      ring
    · rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Set.empty_inter, measureReal_empty]
      simp

private lemma integral_indicator_prefixMatch_mul_martingale {n N : ℕ} (hn : 0 < n)
    {s : Fin (N + 1) → ℝ} (hs_mono : StrictMono s)
    (hs_pos : ∀ r : Fin (N + 1), 0 < s r) (hs_lt1 : ∀ r : Fin (N + 1), s r < 1)
    {k j : ℕ} (hkj : k ≤ j) (hj : j ≤ N) (b : Fin n → Fin (k + 1) → Bool) :
    ∫ x : Fin n → ℝ,
        {x | prefixMatch s k (hkj.trans hj) b x}.indicator (fun _ ↦ (1 : ℝ)) x *
          gridMartingale n x (s ⟨j, Nat.lt_succ_of_le hj⟩) ∂(unifPi n) =
      (unifPi n).real {x | prefixMatch s k (hkj.trans hj) b x} *
        patternVal (s ⟨k, Nat.lt_succ_of_le (hkj.trans hj)⟩) b := by
  have hkN : k ≤ N := hkj.trans hj
  set ik : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hkN⟩
  set ij : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  set sk := s ik
  set sj := s ij
  have hsk_lt1 : sk < 1 := hs_lt1 ik
  have hsj_lt1 : sj < 1 := hs_lt1 ij
  let E : Set (Fin n → ℝ) := {x | prefixMatch s k hkN b x}
  let indCell : Fin n → ℝ → ℝ := fun i u ↦ (coordCell s k hkN (b i)).indicator (1 : ℝ → ℝ) u
  have hindCell_meas : ∀ i : Fin n, Measurable (indCell i) := fun i ↦
    measurable_const.indicator (measurableSet_coordCell s k hkN (b i))
  have hindCell_int : ∀ i : Fin n, Integrable (indCell i) (uniformMeasure 0 1) := fun i ↦
    integrable_indicator_one_of_finite _ (measurableSet_coordCell s k hkN (b i))
  have hindE_prod : ∀ x : Fin n → ℝ,
      E.indicator (fun _ ↦ (1 : ℝ)) x = ∏ i : Fin n, indCell i (x i) := fun x ↦ by
    by_cases hx : x ∈ E
    · have hall : ∀ i : Fin n, x i ∈ coordCell s k hkN (b i) :=
        (prefixMatch_iff_pi s k hkN b x).mp hx
      rw [Set.indicator_of_mem hx]
      symm
      exact Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (hall i) _
    · have hex : ∃ i : Fin n, x i ∉ coordCell s k hkN (b i) := by
        by_contra! hall
        exact hx ((prefixMatch_iff_pi s k hkN b x).mpr hall)
      obtain ⟨i₀, hi₀⟩ := hex
      rw [Set.indicator_of_notMem hx]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
  have hE_meas : MeasurableSet E := measurableSet_prefixMatch s k hkN b
  have hE_prob : (unifPi n).real E =
      ∏ i : Fin n, (uniformMeasure (0 : ℝ) 1).real (coordCell s k hkN (b i)) := by
    have h1 : (unifPi n).real E = ∫ x : Fin n → ℝ, E.indicator (fun _ ↦ (1 : ℝ)) x ∂(unifPi n) := by
      rw [integral_indicator hE_meas]; simp [measureReal_def]
    rw [h1]
    simp_rw [hindE_prod]
    have hpi := (iIndepFun_pi (μ := fun _ : Fin n ↦ uniformMeasure 0 1)
      fun _ ↦ measurable_id.aemeasurable)
    have hprod_int := (hpi.comp indCell hindCell_meas).integral_fun_prod_eq_prod_integral
      (fun i ↦ ((hindCell_meas i).comp (measurable_pi_apply i)).aestronglyMeasurable)
    simp only [Function.comp_apply, id_eq] at hprod_int
    rw [unifPi, hprod_int]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← unifPi, integral_eval_unifPi i (hindCell_meas i)]
    dsimp [indCell]
    rw [integral_indicator (measurableSet_coordCell s k hkN (b i))]
    simp [measureReal_def]
  have hcoord_term : ∀ m : Fin n,
      ∫ x : Fin n → ℝ,
          E.indicator (fun _ ↦ (1 : ℝ)) x *
            ((Set.Iic sj).indicator (1 : ℝ → ℝ) (x m) - sj) ∂(unifPi n) =
        ((1 - sj) / (1 - sk)) *
          ((if b m ⟨k, Nat.lt_succ_self k⟩ then (1 : ℝ) else 0) - sk) *
          (unifPi n).real E := by
    intro m
    let g : Fin n → ℝ → ℝ := fun i u ↦
      if i = m then indCell i u * ((Set.Iic sj).indicator (1 : ℝ → ℝ) u - sj) else indCell i u
    have hg_meas : ∀ i : Fin n, Measurable (g i) := fun i ↦ by
      dsimp [g]; split_ifs
      · exact (hindCell_meas i).mul
          ((measurable_const.indicator measurableSet_Iic).sub measurable_const)
      · exact hindCell_meas i
    have hprod_eq : (fun x : Fin n → ℝ ↦
          E.indicator (fun _ ↦ (1 : ℝ)) x * ((Set.Iic sj).indicator (1 : ℝ → ℝ) (x m) - sj)) =
        fun x ↦ ∏ i : Fin n, g i (x i) := by
      ext x
      rw [hindE_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
      dsimp [g]
      simp only [↓reduceIte]
      rw [mul_right_comm]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
    have hpi := (iIndepFun_pi (μ := fun _ : Fin n ↦ uniformMeasure 0 1)
      fun _ ↦ measurable_id.aemeasurable)
    have hprod_int := (hpi.comp g hg_meas).integral_fun_prod_eq_prod_integral
      (fun i ↦ ((hg_meas i).comp (measurable_pi_apply i)).aestronglyMeasurable)
    simp only [Function.comp_apply, id_eq] at hprod_int
    rw [hprod_eq, unifPi, hprod_int,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
    have hm_int : ∫ x : Fin n → ℝ, g m (x m) ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) =
        ((1 - sj) / (1 - sk)) *
          ((if b m ⟨k, Nat.lt_succ_self k⟩ then (1 : ℝ) else 0) - sk) *
          (uniformMeasure (0 : ℝ) 1).real (coordCell s k hkN (b m)) := by
      rw [← unifPi, integral_eval_unifPi m (hg_meas m)]
      dsimp [g, indCell]
      simp only [↓reduceIte]
      have hsplit : (fun u : ℝ ↦
            (coordCell s k hkN (b m)).indicator (1 : ℝ → ℝ) u *
              ((Set.Iic sj).indicator (1 : ℝ → ℝ) u - sj)) =
          fun u ↦ (coordCell s k hkN (b m) ∩ Set.Iic sj).indicator (1 : ℝ → ℝ) u -
            sj * (coordCell s k hkN (b m)).indicator (1 : ℝ → ℝ) u := by
        ext u
        by_cases h1 : u ∈ coordCell s k hkN (b m) <;> by_cases h2 : u ≤ sj <;> simp [h1, h2]
      rw [hsplit, integral_sub
        (integrable_indicator_one_of_finite _
          ((measurableSet_coordCell s k hkN (b m)).inter measurableSet_Iic))
        ((hindCell_int m).const_mul sj),
        integral_const_mul,
        integral_indicator ((measurableSet_coordCell s k hkN (b m)).inter measurableSet_Iic),
        integral_indicator (measurableSet_coordCell s k hkN (b m))]
      simp only [Pi.one_apply, integral_const, smul_eq_mul, mul_one, measureReal_def,
        Measure.restrict_apply_univ]
      simpa only [measureReal_def] using uniform_coordCell_step hs_mono hs_pos hs_lt1 hkj hj (b m)
    have hrest_int : ∏ i ∈ Finset.univ.erase m,
        ∫ x : Fin n → ℝ, g i (x i) ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) =
        ∏ i ∈ Finset.univ.erase m,
          (uniformMeasure (0 : ℝ) 1).real (coordCell s k hkN (b i)) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [← unifPi, integral_eval_unifPi i (hg_meas i)]
      dsimp [g, indCell]
      simp_rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
      rw [integral_indicator (measurableSet_coordCell s k hkN (b i))]
      simp [measureReal_def]
    rw [hm_int, hrest_int, hE_prob,
      ← Finset.mul_prod_erase Finset.univ
        (fun i ↦ (uniformMeasure (0 : ℝ) 1).real (coordCell s k hkN (b i))) (Finset.mem_univ m)]
    ring
  have hMart_expand : (fun x : Fin n → ℝ ↦
        E.indicator (fun _ ↦ (1 : ℝ)) x * gridMartingale n x sj) =
      fun x ↦ ((n : ℝ) * (1 - sj))⁻¹ * ∑ m : Fin n,
        E.indicator (fun _ ↦ (1 : ℝ)) x * ((Set.Iic sj).indicator (1 : ℝ → ℝ) (x m) - sj) := by
    ext x
    have hsum_z : ∑ m : Fin n, ((Set.Iic sj).indicator (1 : ℝ → ℝ) (x m) - sj) =
        (∑ m : Fin n, (Set.Iic sj).indicator (1 : ℝ → ℝ) (x m)) - (n : ℝ) * sj := by
      simp [Finset.sum_sub_distrib]
    have hM1 : gridMartingale n x sj =
        ((n : ℝ) * (1 - sj))⁻¹ *
          ∑ m : Fin n, ((Set.Iic sj).indicator (1 : ℝ → ℝ) (x m) - sj) := by
      rw [hsum_z, gridMartingale]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp [hn_ne, sub_ne_zero.mpr hsj_lt1.ne']
    rw [hM1, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hterm_int : ∀ m : Fin n,
      Integrable (fun x : Fin n → ℝ ↦
        E.indicator (fun _ ↦ (1 : ℝ)) x * ((Set.Iic sj).indicator (1 : ℝ → ℝ) (x m) - sj))
        (unifPi n) := fun m ↦ by
    refine Integrable.of_bound
      ((measurable_const.indicator hE_meas).mul
        (((measurable_const.indicator measurableSet_Iic).comp (measurable_pi_apply m)).sub
          measurable_const)).aestronglyMeasurable
      2 (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |E.indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
      by_cases h : x ∈ E <;> simp [h]
    have h2 : |(Set.Iic sj).indicator (1 : ℝ → ℝ) (x m) - sj| ≤ 2 := by
      rw [abs_le]; by_cases h : x m ≤ sj <;> simp [h] <;> constructor <;> linarith [hs_pos ij]
    simpa using mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
  rw [hMart_expand, integral_const_mul, integral_finsetSum _ fun m _ ↦ hterm_int m]
  simp_rw [hcoord_term]
  rw [← Finset.sum_mul, ← Finset.mul_sum, patternVal]
  have hsum_b : (∑ m : Fin n, ((if b m ⟨k, Nat.lt_succ_self k⟩ then (1 : ℝ) else 0) - sk)) =
      (∑ m : Fin n, if b m ⟨k, Nat.lt_succ_self k⟩ then (1 : ℝ) else 0) - (n : ℝ) * sk := by
    simp [Finset.sum_sub_distrib]
  rw [hsum_b]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn_ne, sub_ne_zero.mpr hsk_lt1.ne', sub_ne_zero.mpr hsj_lt1.ne']
  ring

private lemma integral_indicator_prefixMatch_sq_le {n N : ℕ} (hn : 0 < n)
    {s : Fin (N + 1) → ℝ} (hs_mono : StrictMono s)
    (hs_pos : ∀ r : Fin (N + 1), 0 < s r) (hs_lt1 : ∀ r : Fin (N + 1), s r < 1)
    {k j : ℕ} (hkj : k ≤ j) (hj : j ≤ N) (b : Fin n → Fin (k + 1) → Bool) :
    ∫ x : Fin n → ℝ,
        {x | prefixMatch s k (hkj.trans hj) b x}.indicator (fun _ ↦ (1 : ℝ)) x *
          (gridMartingale n x (s ⟨k, Nat.lt_succ_of_le (hkj.trans hj)⟩)) ^ 2 ∂(unifPi n) ≤
      ∫ x : Fin n → ℝ,
        {x | prefixMatch s k (hkj.trans hj) b x}.indicator (fun _ ↦ (1 : ℝ)) x *
          (gridMartingale n x (s ⟨j, Nat.lt_succ_of_le hj⟩)) ^ 2 ∂(unifPi n) := by
  have hkN : k ≤ N := hkj.trans hj
  set sk := s ⟨k, Nat.lt_succ_of_le hkN⟩
  set sj := s ⟨j, Nat.lt_succ_of_le hj⟩
  set c := patternVal sk b
  let E : Set (Fin n → ℝ) := {x | prefixMatch s k hkN b x}
  have hE_meas : MeasurableSet E := measurableSet_prefixMatch s k hkN b
  have hlhs_eq : (fun x : Fin n → ℝ ↦
        E.indicator (fun _ ↦ (1 : ℝ)) x * (gridMartingale n x sk) ^ 2) =
      fun x ↦ c ^ 2 * E.indicator (fun _ ↦ (1 : ℝ)) x := by
    ext x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, gridMartingale_eq_patternVal hkN hx]; ring
    · rw [Set.indicator_of_notMem hx]; ring
  have hint_E : Integrable (E.indicator (fun _ ↦ (1 : ℝ))) (unifPi n) :=
    integrable_indicator_one_of_finite _ hE_meas
  have hint_Ej : Integrable (fun x : Fin n → ℝ ↦
      E.indicator (fun _ ↦ (1 : ℝ)) x * gridMartingale n x sj) (unifPi n) := by
    refine Integrable.of_bound
      ((measurable_const.indicator hE_meas).mul
        (measurable_gridMartingale n sj)).aestronglyMeasurable
      (1 / (1 - sj)) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |E.indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
      by_cases h : x ∈ E <;> simp [h]
    simpa using mul_le_mul h1 (abs_gridMartingale_le x (hs_pos _).le (hs_lt1 _))
      (abs_nonneg _) zero_le_one
  have hint_Ej2 : Integrable (fun x : Fin n → ℝ ↦
      E.indicator (fun _ ↦ (1 : ℝ)) x * (gridMartingale n x sj) ^ 2) (unifPi n) := by
    refine Integrable.of_bound
      ((measurable_const.indicator hE_meas).mul
        ((measurable_gridMartingale n sj).pow_const 2)).aestronglyMeasurable
      ((1 / (1 - sj)) ^ 2) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_sq]
    have h1 : |E.indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
      by_cases h : x ∈ E <;> simp [h]
    have hb := abs_gridMartingale_le x (hs_pos ⟨j, Nat.lt_succ_of_le hj⟩).le
      (hs_lt1 ⟨j, Nat.lt_succ_of_le hj⟩)
    simpa using mul_le_mul h1
      (sq_le_sq' (by linarith [abs_nonneg (gridMartingale n x (s ⟨j, Nat.lt_succ_of_le hj⟩))]) hb)
      (sq_nonneg _) zero_le_one
  have hmart := integral_indicator_prefixMatch_mul_martingale hn hs_mono hs_pos hs_lt1 hkj hj b
  have hlhs_val : ∫ x : Fin n → ℝ, E.indicator (fun _ ↦ (1 : ℝ)) x * (gridMartingale n x sk) ^ 2
      ∂(unifPi n) = c ^ 2 * (unifPi n).real E := by
    rw [hlhs_eq, integral_const_mul, integral_indicator hE_meas]
    simp [measureReal_def]
  have hpt : ∀ x : Fin n → ℝ,
      E.indicator (fun _ ↦ (1 : ℝ)) x * (2 * c * gridMartingale n x sj - c ^ 2) ≤
        E.indicator (fun _ ↦ (1 : ℝ)) x * (gridMartingale n x sj) ^ 2 := fun x ↦ by
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      nlinarith [sq_nonneg (gridMartingale n x sj - c)]
    · rw [Set.indicator_of_notMem hx]; simp
  have hint_diff : Integrable (fun x : Fin n → ℝ ↦
      E.indicator (fun _ ↦ (1 : ℝ)) x * (2 * c * gridMartingale n x sj - c ^ 2)) (unifPi n) := by
    have heq : (fun x : Fin n → ℝ ↦
          E.indicator (fun _ ↦ (1 : ℝ)) x * (2 * c * gridMartingale n x sj - c ^ 2)) =
        fun x ↦ (2 * c) * (E.indicator (fun _ ↦ (1 : ℝ)) x * gridMartingale n x sj) -
          c ^ 2 * E.indicator (fun _ ↦ (1 : ℝ)) x := by
      ext x; ring
    rw [heq]
    exact (hint_Ej.const_mul _).sub (hint_E.const_mul _)
  have hint_le := integral_mono hint_diff hint_Ej2 hpt
  have heval : ∫ x : Fin n → ℝ,
        E.indicator (fun _ ↦ (1 : ℝ)) x * (2 * c * gridMartingale n x sj - c ^ 2) ∂(unifPi n) =
      c ^ 2 * (unifPi n).real E := by
    have heq : (fun x : Fin n → ℝ ↦
          E.indicator (fun _ ↦ (1 : ℝ)) x * (2 * c * gridMartingale n x sj - c ^ 2)) =
        fun x ↦ (2 * c) * (E.indicator (fun _ ↦ (1 : ℝ)) x * gridMartingale n x sj) -
          c ^ 2 * E.indicator (fun _ ↦ (1 : ℝ)) x := by
      ext x; ring
    rw [heq, integral_sub (hint_Ej.const_mul _) (hint_E.const_mul _),
      integral_const_mul, integral_const_mul, hmart, integral_indicator hE_meas]
    simp [measureReal_def]
    dsimp [c]
    ring
  linarith [hlhs_val, hint_le, heval]

private def patternHit {n : ℕ} (s : ℕ → ℝ) (lam : ℝ) (r : ℕ)
    (b : Fin n → Fin (r + 1) → Bool) : Prop :=
  lam ^ 2 < gridWeight (s r) * (patternVal (s r) b) ^ 2

private instance decidablePatternHit {n : ℕ} (s : ℕ → ℝ) (lam : ℝ) (r : ℕ)
    (b : Fin n → Fin (r + 1) → Bool) : Decidable (patternHit s lam r b) :=
  Real.decidableLT _ _

private def restrictPattern {n k r : ℕ} (hr : r ≤ k)
    (b : Fin n → Fin (k + 1) → Bool) : Fin n → Fin (r + 1) → Bool :=
  fun i j ↦ b i ⟨j.1, by omega⟩

private def firstHitPatterns {n : ℕ} (s : ℕ → ℝ) (lam : ℝ) (k : ℕ) :
    Finset (Fin n → Fin (k + 1) → Bool) :=
  Finset.univ.filter fun b ↦
    patternHit s lam k b ∧ ∀ (r : ℕ) (hr : r < k), ¬ patternHit s lam r (restrictPattern hr.le b)

private def gridFirstHit {n N : ℕ} (s : Fin (N + 1) → ℝ) (lam : ℝ) (k : ℕ) (hk : k ≤ N)
    (x : Fin n → ℝ) : Prop :=
  lam ^ 2 < gridWeight (s ⟨k, Nat.lt_succ_of_le hk⟩) *
      (gridMartingale n x (s ⟨k, Nat.lt_succ_of_le hk⟩)) ^ 2 ∧
    ∀ (r : ℕ) (hr : r < k),
      ¬ (lam ^ 2 < gridWeight (s ⟨r, by omega⟩) * (gridMartingale n x (s ⟨r, by omega⟩)) ^ 2)

private lemma gridFirstHit_iff_exists_pattern {n N : ℕ} {s : Fin (N + 1) → ℝ} (lam : ℝ)
    {k : ℕ} (hk : k ≤ N) (x : Fin n → ℝ) :
    gridFirstHit s lam k hk x ↔
      ∃ b ∈ firstHitPatterns (fun r ↦ if hr : r ≤ N then s ⟨r, Nat.lt_succ_of_le hr⟩ else 0)
        lam k, prefixMatch s k hk b x := by
  let sExt : ℕ → ℝ := fun r ↦ if hr : r ≤ N then s ⟨r, Nat.lt_succ_of_le hr⟩ else 0
  have hsExt_eq : ∀ (r : ℕ) (hr : r ≤ N), sExt r = s ⟨r, Nat.lt_succ_of_le hr⟩ := fun r hr ↦
    dite_eq_left hr
  change gridFirstHit s lam k hk x ↔ ∃ b ∈ firstHitPatterns sExt lam k, prefixMatch s k hk b x
  constructor
  · rintro ⟨hhit_k, hno_prev⟩
    let b : Fin n → Fin (k + 1) → Bool := fun i j ↦ decide (x i ≤ s ⟨j.1, by omega⟩)
    have hmatch : prefixMatch s k hk b x := fun _ _ ↦ rfl
    refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_, ?_⟩, hmatch⟩
    · dsimp [patternHit]
      rw [hsExt_eq k hk, ← gridMartingale_eq_patternVal hk hmatch]
      exact hhit_k
    · intro r hr
      dsimp [patternHit]
      have hrN : r ≤ N := hr.le.trans hk
      have hmatch_r : prefixMatch s r hrN (restrictPattern hr.le b) x := fun i j ↦ rfl
      rw [hsExt_eq r hrN, ← gridMartingale_eq_patternVal hrN hmatch_r]
      exact hno_prev r hr
  · rintro ⟨b, hb, hmatch⟩
    obtain ⟨_, hhit_k, hno_prev⟩ := Finset.mem_filter.mp hb
    refine ⟨?_, fun r hr ↦ ?_⟩
    · dsimp [patternHit] at hhit_k
      rw [hsExt_eq k hk, ← gridMartingale_eq_patternVal hk hmatch] at hhit_k
      exact hhit_k
    · have hprev := hno_prev r hr
      dsimp [patternHit] at hprev
      have hrN : r ≤ N := hr.le.trans hk
      have hmatch_r : prefixMatch s r hrN (restrictPattern hr.le b) x := fun i j ↦
        hmatch i ⟨j.1, by omega⟩
      rw [hsExt_eq r hrN, ← gridMartingale_eq_patternVal hrN hmatch_r] at hprev
      exact hprev

/-- Finite-grid weighted optional-stopping maximal inequality along any strictly increasing grid
`s : Fin (N + 1) → ℝ` in `(0, 1)`. -/
theorem probReal_max_grid_gt_le {n N : ℕ} (hn : 0 < n) {s : Fin (N + 1) → ℝ}
    (hs_mono : StrictMono s) (hs_pos : ∀ r : Fin (N + 1), 0 < s r)
    (hs_lt1 : ∀ r : Fin (N + 1), s r < 1) {lam : ℝ} (hlam : 0 < lam) :
    (unifPi n).real
        {x : Fin n → ℝ | ∃ r : Fin (N + 1),
          lam < |@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x (s r) - s r| /
            √(s r * (1 - s r))} ≤
      lam⁻¹ ^ 2 * (n : ℝ)⁻¹ *
        ((∑ k : Fin N,
          (s k.succ - s k.castSucc) / (s k.succ * (1 - s k.castSucc))) + 1) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let sExt : ℕ → ℝ := fun r ↦ if hr : r ≤ N then s ⟨r, Nat.lt_succ_of_le hr⟩ else 0
  let hitSet : ∀ k ≤ N, Set (Fin n → ℝ) := fun k hk ↦ {x | gridFirstHit s lam k hk x}
  have hhitSet_eq : ∀ k (hk : k ≤ N),
      hitSet k hk = ⋃ b ∈ firstHitPatterns sExt lam k, {x | prefixMatch s k hk b x} :=
    fun k hk ↦ by
      ext x
      simp only [hitSet, Set.mem_ofPred_eq, Set.mem_iUnion, gridFirstHit_iff_exists_pattern lam hk,
        exists_prop]
      rfl
  have hhitSet_meas : ∀ k (hk : k ≤ N), MeasurableSet (hitSet k hk) := fun k hk ↦ by
    rw [hhitSet_eq]
    exact Finset.measurableSet_biUnion _ fun b _ ↦ measurableSet_prefixMatch s k hk b
  have hpat_disj : ∀ k (hk : k ≤ N) (b₁ b₂ : Fin n → Fin (k + 1) → Bool), b₁ ≠ b₂ →
      Disjoint {x : Fin n → ℝ | prefixMatch s k hk b₁ x}
        {x : Fin n → ℝ | prefixMatch s k hk b₂ x} := by
    intro k hk b₁ b₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    ext i r
    exact (hx₁ i r).symm.trans (hx₂ i r)
  have hhit_ind : ∀ k (hk : k ≤ N) (x : Fin n → ℝ),
      (hitSet k hk).indicator (fun _ ↦ (1 : ℝ)) x =
        ∑ b ∈ firstHitPatterns sExt lam k,
          {x | prefixMatch s k hk b x}.indicator (fun _ ↦ (1 : ℝ)) x := fun k hk x ↦ by
    rw [hhitSet_eq]
    by_cases hx : ∃ b ∈ firstHitPatterns sExt lam k, x ∈ {x | prefixMatch s k hk b x}
    · obtain ⟨b₀, hb₀, hxb₀⟩ := hx
      have hmem : x ∈ ⋃ b ∈ firstHitPatterns sExt lam k, {x | prefixMatch s k hk b x} :=
        Set.mem_biUnion hb₀ hxb₀
      rw [Set.indicator_of_mem hmem, Finset.sum_eq_single b₀]
      · exact (Set.indicator_of_mem hxb₀ (fun _ ↦ (1 : ℝ))).symm
      · intro b _ hbb₀
        have hnot : x ∉ {x | prefixMatch s k hk b x} :=
          Set.disjoint_left.mp (hpat_disj k hk b₀ b hbb₀.symm) hxb₀
        exact Set.indicator_of_notMem hnot (fun _ ↦ (1 : ℝ))
      · intro hnot; exact absurd hb₀ hnot
    · push Not at hx
      have hnot : x ∉ ⋃ b ∈ firstHitPatterns sExt lam k, {x | prefixMatch s k hk b x} := by
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, not_exists, not_and] at hx ⊢
        exact hx
      rw [Set.indicator_of_notMem hnot]
      symm
      exact Finset.sum_eq_zero fun b hb ↦ Set.indicator_of_notMem (hx b hb) _
  have hhit_sq_le : ∀ (k j : ℕ) (hkj : k ≤ j) (hj : j ≤ N),
      ∫ x : Fin n → ℝ,
          (hitSet k (hkj.trans hj)).indicator (fun _ ↦ (1 : ℝ)) x *
            (gridMartingale n x (s ⟨k, Nat.lt_succ_of_le (hkj.trans hj)⟩)) ^ 2 ∂(unifPi n) ≤
        ∫ x : Fin n → ℝ,
          (hitSet k (hkj.trans hj)).indicator (fun _ ↦ (1 : ℝ)) x *
            (gridMartingale n x (s ⟨j, Nat.lt_succ_of_le hj⟩)) ^ 2 ∂(unifPi n) := by
    intro k j hkj hj
    have h1 : (fun x : Fin n → ℝ ↦
          (hitSet k (hkj.trans hj)).indicator (fun _ ↦ (1 : ℝ)) x *
            (gridMartingale n x (s ⟨k, Nat.lt_succ_of_le (hkj.trans hj)⟩)) ^ 2) =
        fun x ↦ ∑ b ∈ firstHitPatterns sExt lam k,
          {x | prefixMatch s k (hkj.trans hj) b x}.indicator (fun _ ↦ (1 : ℝ)) x *
            (gridMartingale n x (s ⟨k, Nat.lt_succ_of_le (hkj.trans hj)⟩)) ^ 2 := by
      ext x; rw [hhit_ind, Finset.sum_mul]
    have h2 : (fun x : Fin n → ℝ ↦
          (hitSet k (hkj.trans hj)).indicator (fun _ ↦ (1 : ℝ)) x *
            (gridMartingale n x (s ⟨j, Nat.lt_succ_of_le hj⟩)) ^ 2) =
        fun x ↦ ∑ b ∈ firstHitPatterns sExt lam k,
          {x | prefixMatch s k (hkj.trans hj) b x}.indicator (fun _ ↦ (1 : ℝ)) x *
            (gridMartingale n x (s ⟨j, Nat.lt_succ_of_le hj⟩)) ^ 2 := by
      ext x; rw [hhit_ind, Finset.sum_mul]
    have hint_b : ∀ (r : ℕ) (hr : r ≤ N) (b : Fin n → Fin (k + 1) → Bool),
        Integrable (fun x : Fin n → ℝ ↦
          {x | prefixMatch s k (hkj.trans hj) b x}.indicator (fun _ ↦ (1 : ℝ)) x *
            (gridMartingale n x (s ⟨r, Nat.lt_succ_of_le hr⟩)) ^ 2) (unifPi n) := by
      intro r hr b
      refine Integrable.of_bound
        ((measurable_const.indicator (measurableSet_prefixMatch s k (hkj.trans hj) b)).mul
          ((measurable_gridMartingale n (s ⟨r, Nat.lt_succ_of_le hr⟩)).pow_const
            2)).aestronglyMeasurable
        ((1 / (1 - s ⟨r, Nat.lt_succ_of_le hr⟩)) ^ 2) (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_sq]
      have h1_ind : |{x | prefixMatch s k (hkj.trans hj) b x}.indicator (fun _ ↦ (1 : ℝ)) x| ≤
          1 := by
        by_cases h : prefixMatch s k (hkj.trans hj) b x <;> simp [h]
      have hb_m := abs_gridMartingale_le x (hs_pos ⟨r, Nat.lt_succ_of_le hr⟩).le
        (hs_lt1 ⟨r, Nat.lt_succ_of_le hr⟩)
      simpa using mul_le_mul h1_ind
        (sq_le_sq' (by linarith [abs_nonneg (gridMartingale n x (s ⟨r, Nat.lt_succ_of_le hr⟩))])
          hb_m)
        (sq_nonneg _) zero_le_one
    rw [h1, h2, integral_finsetSum _ fun b _ ↦ hint_b k (hkj.trans hj) b,
      integral_finsetSum _ fun b _ ↦ hint_b j hj b]
    exact Finset.sum_le_sum fun b _ ↦
      integral_indicator_prefixMatch_sq_le hn hs_mono hs_pos hs_lt1 hkj hj b
  let E_all : Set (Fin n → ℝ) :=
    {x | ∃ r : Fin (N + 1),
      lam < |@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x (s r) - s r| / √(s r * (1 - s r))}
  have hE_all_eq : E_all =
      ⋃ (k : ℕ) (hk : k ≤ N), hitSet k hk := by
    ext x
    simp only [E_all, hitSet, gridFirstHit, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨r, hr⟩
      have hr_sq : lam ^ 2 <
          gridWeight (s r) * (gridMartingale n x (s r)) ^ 2 := by
        rw [gridWeight_mul_sq_eq hn x (hs_pos r) (hs_lt1 r)]
        have hnn : 0 ≤ |@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x (s r) - s r| /
            √(s r * (1 - s r)) := by positivity
        have hsq : lam ^ 2 <
            (|@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x (s r) - s r| /
              √(s r * (1 - s r))) ^ 2 :=
          sq_lt_sq' (by linarith) hr
        rwa [div_pow, sq_abs, ← div_pow] at hsq
      let P : ℕ → Prop := fun m ↦
        ∃ hm : m ≤ N, lam ^ 2 <
          gridWeight (s ⟨m, Nat.lt_succ_of_le hm⟩) *
            (gridMartingale n x (s ⟨m, Nat.lt_succ_of_le hm⟩)) ^ 2
      have hexP : ∃ m, P m := ⟨r.1, Nat.lt_succ_iff.mp r.2, hr_sq⟩
      classical
      let k₀ := Nat.find hexP
      obtain ⟨hk₀, hhit₀⟩ := Nat.find_spec hexP
      refine ⟨k₀, hk₀, hhit₀, fun m hm hbad ↦ ?_⟩
      exact Nat.find_min hexP hm ⟨hm.le.trans hk₀, hbad⟩
    · rintro ⟨k, hk, hhit, _⟩
      let r : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
      refine ⟨r, ?_⟩
      rw [gridWeight_mul_sq_eq hn x (hs_pos r) (hs_lt1 r)] at hhit
      by_contra! hle
      have hnn : 0 ≤ |@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x (s r) - s r| /
          √(s r * (1 - s r)) := by positivity
      have hsq : (|@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x (s r) - s r| /
          √(s r * (1 - s r))) ^ 2 ≤ lam ^ 2 :=
        sq_le_sq' (by linarith) hle
      rw [div_pow, sq_abs, ← div_pow] at hsq
      linarith
  have hhit_disj : ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ N) (hk₂ : k₂ ≤ N), k₁ ≠ k₂ →
      Disjoint (hitSet k₁ hk₁) (hitSet k₂ hk₂) := by
    intro k₁ k₂ hk₁ hk₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact hx₂.2 k₁ hlt hx₁.1
    · exact hne rfl
    · exact hx₁.2 k₂ hgt hx₂.1
  have hE_all_meas : MeasurableSet E_all := by
    rw [hE_all_eq]
    exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun hk ↦ hhitSet_meas k hk
  have hw_diff : ∀ (k : ℕ) (hk : k < N),
      gridWeight (s ⟨k, by omega⟩) - gridWeight (s ⟨k + 1, by omega⟩) =
        ((s ⟨k + 1, by omega⟩ - s ⟨k, by omega⟩) /
          (s ⟨k + 1, by omega⟩ * (1 - s ⟨k, by omega⟩))) *
          ((1 - s ⟨k, by omega⟩) / s ⟨k, by omega⟩) := by
    intro k hk
    set sk := s ⟨k, by omega⟩
    set sk1 := s ⟨k + 1, by omega⟩
    have hsk_pos : 0 < sk := hs_pos _
    have hsk1_pos : 0 < sk1 := hs_pos _
    have hsk_lt1 : sk < 1 := hs_lt1 _
    rw [gridWeight, gridWeight]
    field_simp [hsk_pos.ne', hsk1_pos.ne', sub_ne_zero.mpr hsk_lt1.ne']
    ring
  have hsExt_eq : ∀ (r : ℕ) (hr : r ≤ N), sExt r = s ⟨r, Nat.lt_succ_of_le hr⟩ := fun r hr ↦
    dite_eq_left hr
  have hw_tele : ∀ (k : ℕ) (hk : k ≤ N),
      gridWeight (sExt k) =
        (∑ j ∈ Finset.Ico k N, (gridWeight (sExt j) - gridWeight (sExt (j + 1)))) +
          gridWeight (sExt N) := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | of_succ j hj ih =>
      rw [Finset.sum_eq_sum_Ico_succ_bot hj, add_assoc, ← ih]
      ring
    | self => simp
  have hpt_bound : ∀ x : Fin n → ℝ,
      lam ^ 2 * E_all.indicator (fun _ ↦ (1 : ℝ)) x ≤
        (∑ j ∈ Finset.range N,
          (gridWeight (sExt j) - gridWeight (sExt (j + 1))) *
            ∑ k ∈ Finset.range (j + 1),
              (if hk : k ≤ N then (hitSet k hk).indicator (fun _ ↦ (1 : ℝ)) x else 0) *
                (gridMartingale n x (sExt k)) ^ 2) +
        gridWeight (sExt N) *
          ∑ k ∈ Finset.range (N + 1),
            (if hk : k ≤ N then (hitSet k hk).indicator (fun _ ↦ (1 : ℝ)) x else 0) *
              (gridMartingale n x (sExt k)) ^ 2 := by
    intro x
    have hsum_ind : E_all.indicator (fun _ ↦ (1 : ℝ)) x =
        ∑ k ∈ Finset.range (N + 1),
          if hk : k ≤ N then (hitSet k hk).indicator (fun _ ↦ (1 : ℝ)) x else 0 := by
      by_cases hx : x ∈ E_all
      · rw [Set.indicator_of_mem hx]
        have hx' := hx
        rw [hE_all_eq, Set.mem_iUnion] at hx'
        obtain ⟨k₀, hk₀⟩ := hx'
        rw [Set.mem_iUnion] at hk₀
        obtain ⟨hk₀_le, hxk₀⟩ := hk₀
        symm
        rw [Finset.sum_eq_single k₀]
        · rw [dite_eq_left hk₀_le, Set.indicator_of_mem hxk₀]
        · intro k _ hkk₀
          by_cases hk_le : k ≤ N
          · rw [dite_eq_left hk_le, Set.indicator_of_notMem
              (Set.disjoint_left.mp (hhit_disj k₀ k hk₀_le hk_le hkk₀.symm) hxk₀)]
          · rw [dite_eq_right hk_le]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk₀_le)) hnot
      · rw [Set.indicator_of_notMem hx]
        symm
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk_le : k ≤ N
        · have hnot : x ∉ hitSet k hk_le := fun hmem ↦ hx (by
            rw [hE_all_eq]; exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hk_le, hmem⟩⟩)
          rw [dite_eq_left hk_le, Set.indicator_of_notMem hnot]
        · rw [dite_eq_right hk_le]
    have hterm_le : ∀ k ∈ Finset.range (N + 1),
        lam ^ 2 * (if hk : k ≤ N then (hitSet k hk).indicator (fun _ ↦ (1 : ℝ)) x else 0) ≤
          (if hk : k ≤ N then (hitSet k hk).indicator (fun _ ↦ (1 : ℝ)) x else 0) *
            (gridWeight (sExt k) * (gridMartingale n x (sExt k)) ^ 2) := by
      intro k hk_mem
      have hk_le : k ≤ N := Finset.mem_range_succ_iff.mp hk_mem
      rw [dite_eq_left hk_le, hsExt_eq k hk_le]
      by_cases hx : x ∈ hitSet k hk_le
      · rw [Set.indicator_of_mem hx, mul_one, one_mul]
        exact hx.1.le
      · rw [Set.indicator_of_notMem hx]; simp
    have hsum_le : lam ^ 2 * E_all.indicator (fun _ ↦ (1 : ℝ)) x ≤
        ∑ k ∈ Finset.range (N + 1),
          (if hk : k ≤ N then (hitSet k hk).indicator (fun _ ↦ (1 : ℝ)) x else 0) *
            (gridWeight (sExt k) * (gridMartingale n x (sExt k)) ^ 2) := by
      rw [hsum_ind, Finset.mul_sum]
      exact Finset.sum_le_sum hterm_le
    refine hsum_le.trans_eq ?_
    let term : ℕ → ℝ := fun k ↦
      (if hk : k ≤ N then (hitSet k hk).indicator (fun _ ↦ (1 : ℝ)) x else 0) *
        (gridMartingale n x (sExt k)) ^ 2
    have hsplit : ∀ k ∈ Finset.range (N + 1),
        term k * gridWeight (sExt k) =
          (∑ j ∈ Finset.Ico k N,
            (gridWeight (sExt j) - gridWeight (sExt (j + 1))) * term k) +
          gridWeight (sExt N) * term k := by
      intro k hk_mem
      have hk_le : k ≤ N := Finset.mem_range_succ_iff.mp hk_mem
      rw [hw_tele k hk_le, mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ by ring
      · ring
    calc ∑ k ∈ Finset.range (N + 1),
            (if hk : k ≤ N then (hitSet k hk).indicator (fun _ ↦ (1 : ℝ)) x else 0) *
              (gridWeight (sExt k) * (gridMartingale n x (sExt k)) ^ 2)
        = ∑ k ∈ Finset.range (N + 1), term k * gridWeight (sExt k) := by
            refine Finset.sum_congr rfl fun k _ ↦ by dsimp [term]; ring
      _ = ∑ k ∈ Finset.range (N + 1),
            ((∑ j ∈ Finset.Ico k N,
              (gridWeight (sExt j) - gridWeight (sExt (j + 1))) * term k) +
            gridWeight (sExt N) * term k) :=
            Finset.sum_congr rfl hsplit
      _ = (∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.Ico k N,
              (gridWeight (sExt j) - gridWeight (sExt (j + 1))) * term k) +
            ∑ k ∈ Finset.range (N + 1),
              gridWeight (sExt N) * term k :=
            Finset.sum_add_distrib
      _ = (∑ j ∈ Finset.range N,
              (gridWeight (sExt j) - gridWeight (sExt (j + 1))) *
                ∑ k ∈ Finset.range (j + 1), term k) +
            gridWeight (sExt N) *
              ∑ k ∈ Finset.range (N + 1), term k := by
            congr 1
            · simp_rw [Finset.mul_sum]
              rw [Finset.sum_sigma', Finset.sum_sigma']
              refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
              · intro ⟨k, j⟩ hp
                simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢
                exact ⟨hp.2.2, Nat.lt_succ_of_le hp.2.1⟩
              · intro ⟨k₁, j₁⟩ _ ⟨k₂, j₂⟩ _ heq
                cases heq; rfl
              · intro ⟨j, k⟩ hq
                simp only [Finset.mem_sigma, Finset.mem_range] at hq
                refine ⟨⟨k, j⟩, Finset.mem_sigma.mpr ?_, rfl⟩
                change k ∈ Finset.range (N + 1) ∧ j ∈ Finset.Ico k N
                exact ⟨Finset.mem_range.mpr (by omega),
                  Finset.mem_Ico.mpr ⟨Nat.lt_succ_iff.mp hq.2, hq.1⟩⟩
              · intro ⟨k, j⟩ _; rfl
            · rw [← Finset.mul_sum]
  have hint_hit_sq : ∀ (k r : ℕ) (hk : k ≤ N) (hr : r ≤ N),
      Integrable (fun x : Fin n → ℝ ↦
        (hitSet k hk).indicator (fun _ ↦ (1 : ℝ)) x *
          (gridMartingale n x (s ⟨r, Nat.lt_succ_of_le hr⟩)) ^ 2) (unifPi n) := by
    intro k r hk hr
    refine Integrable.of_bound
      ((measurable_const.indicator (hhitSet_meas k hk)).mul
        ((measurable_gridMartingale n (s ⟨r, Nat.lt_succ_of_le hr⟩)).pow_const
          2)).aestronglyMeasurable
      ((1 / (1 - s ⟨r, Nat.lt_succ_of_le hr⟩)) ^ 2) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_sq]
    have h1_ind : |(hitSet k hk).indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
      by_cases h : x ∈ hitSet k hk <;> simp [h]
    have hb_m := abs_gridMartingale_le x (hs_pos ⟨r, Nat.lt_succ_of_le hr⟩).le
      (hs_lt1 ⟨r, Nat.lt_succ_of_le hr⟩)
    simpa using mul_le_mul h1_ind
      (sq_le_sq' (by linarith [abs_nonneg (gridMartingale n x (s ⟨r, Nat.lt_succ_of_le hr⟩))])
        hb_m)
      (sq_nonneg _) zero_le_one
  have hpartial_bound : ∀ (j : ℕ) (hj : j ≤ N),
      ∫ x : Fin n → ℝ,
          ∑ k ∈ Finset.range (j + 1),
            (if hk : k ≤ N then (hitSet k hk).indicator (fun _ ↦ (1 : ℝ)) x else 0) *
              (gridMartingale n x (sExt k)) ^ 2 ∂(unifPi n) ≤
        (n : ℝ)⁻¹ * (s ⟨j, Nat.lt_succ_of_le hj⟩ / (1 - s ⟨j, Nat.lt_succ_of_le hj⟩)) := by
    intro j hj
    have hint_k : ∀ k ∈ Finset.range (j + 1),
        Integrable (fun x : Fin n → ℝ ↦
          (if hk : k ≤ N then (hitSet k hk).indicator (fun _ ↦ (1 : ℝ)) x else 0) *
            (gridMartingale n x (sExt k)) ^ 2) (unifPi n) := by
      intro k hk_mem
      have hk_le : k ≤ N := (Finset.mem_range_succ_iff.mp hk_mem).trans hj
      simpa only [dite_eq_left hk_le, hsExt_eq k hk_le] using hint_hit_sq k k hk_le hk_le
    rw [integral_finsetSum _ hint_k]
    have hstep1 : (∑ k ∈ Finset.range (j + 1),
          ∫ x : Fin n → ℝ,
            (if hk : k ≤ N then (hitSet k hk).indicator (fun _ ↦ (1 : ℝ)) x else 0) *
              (gridMartingale n x (sExt k)) ^ 2 ∂(unifPi n)) ≤
        ∑ k ∈ Finset.range (j + 1),
          ∫ x : Fin n → ℝ,
            (if hk : k ≤ N then (hitSet k hk).indicator (fun _ ↦ (1 : ℝ)) x else 0) *
              (gridMartingale n x (s ⟨j, Nat.lt_succ_of_le hj⟩)) ^ 2 ∂(unifPi n) := by
      refine Finset.sum_le_sum fun k hk_mem ↦ ?_
      have hkj : k ≤ j := Finset.mem_range_succ_iff.mp hk_mem
      have hk_le : k ≤ N := hkj.trans hj
      simp only [dite_eq_left hk_le, hsExt_eq k hk_le]
      exact hhit_sq_le k j hkj hj
    have hint_j : ∀ k ∈ Finset.range (j + 1),
        Integrable (fun x : Fin n → ℝ ↦
          (if hk : k ≤ N then (hitSet k hk).indicator (fun _ ↦ (1 : ℝ)) x else 0) *
            (gridMartingale n x (s ⟨j, Nat.lt_succ_of_le hj⟩)) ^ 2) (unifPi n) := by
      intro k hk_mem
      have hk_le : k ≤ N := (Finset.mem_range_succ_iff.mp hk_mem).trans hj
      simpa only [dite_eq_left hk_le] using hint_hit_sq k j hk_le hj
    rw [← integral_finsetSum _ hint_j] at hstep1
    refine hstep1.trans ((integral_mono (integrable_finsetSum _ hint_j)
      (integrable_gridMartingale_sq n (hs_pos _).le (hs_lt1 _)) fun x ↦ ?_).trans_eq
      (integral_gridMartingale_sq hn (hs_pos _).le (hs_lt1 _)))
    rw [← Finset.sum_mul]
    have hsum_le1 : (∑ k ∈ Finset.range (j + 1),
        if hk : k ≤ N then (hitSet k hk).indicator (fun _ ↦ (1 : ℝ)) x else 0) ≤ 1 := by
      by_cases hex : ∃ k ∈ Finset.range (j + 1), ∃ hk : k ≤ N, x ∈ hitSet k hk
      · obtain ⟨k₀, hk₀_mem, hk₀_le, hxk₀⟩ := hex
        rw [Finset.sum_eq_single k₀]
        · rw [dite_eq_left hk₀_le, Set.indicator_of_mem hxk₀]
        · intro k _ hkk₀
          by_cases hk_le : k ≤ N
          · rw [dite_eq_left hk_le, Set.indicator_of_notMem
              (Set.disjoint_left.mp (hhit_disj k₀ k hk₀_le hk_le hkk₀.symm) hxk₀)]
          · rw [dite_eq_right hk_le]
        · intro hnot; exact absurd hk₀_mem hnot
      · push Not at hex
        have hz : (∑ k ∈ Finset.range (j + 1),
            if hk : k ≤ N then (hitSet k hk).indicator (fun _ ↦ (1 : ℝ)) x else 0) = 0 := by
          refine Finset.sum_eq_zero fun k hk_mem ↦ ?_
          by_cases hk_le : k ≤ N
          · rw [dite_eq_left hk_le, Set.indicator_of_notMem (hex k hk_mem hk_le)]
          · rw [dite_eq_right hk_le]
        rw [hz]; exact zero_le_one
    exact mul_le_of_le_one_left (sq_nonneg _) hsum_le1
  have hint_lhs : Integrable (fun x : Fin n → ℝ ↦ lam ^ 2 * E_all.indicator (fun _ ↦ (1 : ℝ)) x)
      (unifPi n) :=
    (integrable_indicator_one_of_finite _ hE_all_meas).const_mul _
  have hint_sum_term : ∀ (j : ℕ) (hj : j ≤ N),
      Integrable (fun x : Fin n → ℝ ↦
        ∑ k ∈ Finset.range (j + 1),
          (if hk : k ≤ N then (hitSet k hk).indicator (fun _ ↦ (1 : ℝ)) x else 0) *
            (gridMartingale n x (sExt k)) ^ 2) (unifPi n) := by
    intro j hj
    refine integrable_finsetSum _ fun k hk_mem ↦ ?_
    have hk_le : k ≤ N := (Finset.mem_range_succ_iff.mp hk_mem).trans hj
    simpa only [dite_eq_left hk_le, hsExt_eq k hk_le] using hint_hit_sq k k hk_le hk_le
  have hint_rhs : Integrable (fun x : Fin n → ℝ ↦
      (∑ j ∈ Finset.range N,
        (gridWeight (sExt j) - gridWeight (sExt (j + 1))) *
          ∑ k ∈ Finset.range (j + 1),
            (if hk : k ≤ N then (hitSet k hk).indicator (fun _ ↦ (1 : ℝ)) x else 0) *
              (gridMartingale n x (sExt k)) ^ 2) +
      gridWeight (sExt N) *
        ∑ k ∈ Finset.range (N + 1),
          (if hk : k ≤ N then (hitSet k hk).indicator (fun _ ↦ (1 : ℝ)) x else 0) *
            (gridMartingale n x (sExt k)) ^ 2) (unifPi n) := by
    refine Integrable.add (integrable_finsetSum _ fun j hj_mem ↦ ?_)
      ((hint_sum_term N le_rfl).const_mul _)
    exact (hint_sum_term j (Finset.mem_range.mp hj_mem).le).const_mul _
  have hint_ineq := integral_mono hint_lhs hint_rhs hpt_bound
  rw [integral_const_mul, integral_indicator hE_all_meas,
    integral_add (integrable_finsetSum _ fun j hj_mem ↦
      ((hint_sum_term j (Finset.mem_range.mp hj_mem).le).const_mul _))
      ((hint_sum_term N le_rfl).const_mul _),
    integral_finsetSum _ fun j hj_mem ↦
      ((hint_sum_term j (Finset.mem_range.mp hj_mem).le).const_mul _),
    integral_const_mul] at hint_ineq
  have hrestrict_univ : ((unifPi n).restrict E_all).real univ = (unifPi n).real E_all := by
    simp [measureReal_def]
  rw [integral_const, smul_eq_mul, mul_one, hrestrict_univ] at hint_ineq
  have hw_nonneg : ∀ j ∈ Finset.range N,
      0 ≤ gridWeight (sExt j) - gridWeight (sExt (j + 1)) := by
    intro j hj_mem
    have hj_lt : j < N := Finset.mem_range.mp hj_mem
    rw [hsExt_eq j hj_lt.le, hsExt_eq (j + 1) hj_lt, hw_diff j hj_lt]
    have hstep : 0 ≤ s ⟨j + 1, by omega⟩ - s ⟨j, by omega⟩ :=
      sub_nonneg.mpr (hs_mono.monotone (Fin.mk_le_mk.mpr (Nat.le_succ j)))
    have hpos1 : 0 < s ⟨j + 1, by omega⟩ := hs_pos _
    have hpos2 : 0 < 1 - s ⟨j, by omega⟩ := sub_pos.mpr (hs_lt1 _)
    have hpos3 : 0 < s ⟨j, by omega⟩ := hs_pos _
    positivity
  have hwN_nonneg : 0 ≤ gridWeight (sExt N) := by
    rw [hsExt_eq N le_rfl, gridWeight]
    exact div_nonneg (sub_nonneg.mpr (hs_lt1 _).le) (hs_pos _).le
  have hrhs_bound :
      (∑ j ∈ Finset.range N,
        ∫ x : Fin n → ℝ,
          (gridWeight (sExt j) - gridWeight (sExt (j + 1))) *
            ∑ k ∈ Finset.range (j + 1),
              (if hk : k ≤ N then (hitSet k hk).indicator (fun _ ↦ (1 : ℝ)) x else 0) *
                (gridMartingale n x (sExt k)) ^ 2 ∂(unifPi n)) +
      gridWeight (sExt N) *
        ∫ x : Fin n → ℝ,
          ∑ k ∈ Finset.range (N + 1),
            (if hk : k ≤ N then (hitSet k hk).indicator (fun _ ↦ (1 : ℝ)) x else 0) *
              (gridMartingale n x (sExt k)) ^ 2 ∂(unifPi n) ≤
      (n : ℝ)⁻¹ *
        ((∑ k : Fin N,
          (s k.succ - s k.castSucc) / (s k.succ * (1 - s k.castSucc))) + 1) := by
    have hsum_part :
        (∑ j ∈ Finset.range N,
          ∫ x : Fin n → ℝ,
            (gridWeight (sExt j) - gridWeight (sExt (j + 1))) *
              ∑ k ∈ Finset.range (j + 1),
                (if hk : k ≤ N then (hitSet k hk).indicator (fun _ ↦ (1 : ℝ)) x else 0) *
                  (gridMartingale n x (sExt k)) ^ 2 ∂(unifPi n)) ≤
        (n : ℝ)⁻¹ * ∑ k : Fin N,
          (s k.succ - s k.castSucc) / (s k.succ * (1 - s k.castSucc)) := by
      rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (hpartial_bound j.1 j.isLt.le)
        (hw_nonneg j.1 (Finset.mem_range.mpr j.isLt))).trans_eq ?_
      rw [hsExt_eq j.1 j.isLt.le, hsExt_eq (j.1 + 1) j.isLt, hw_diff j.1 j.isLt]
      have hsk_pos : 0 < s j.castSucc := hs_pos _
      have hsk_lt1 : s j.castSucc < 1 := hs_lt1 _
      change (((s j.succ - s j.castSucc) / (s j.succ * (1 - s j.castSucc))) *
        ((1 - s j.castSucc) / s j.castSucc)) *
        ((n : ℝ)⁻¹ * (s j.castSucc / (1 - s j.castSucc))) = _
      field_simp [hsk_pos.ne', sub_ne_zero.mpr hsk_lt1.ne']
    have hlast_part :
        gridWeight (sExt N) *
          ∫ x : Fin n → ℝ,
            ∑ k ∈ Finset.range (N + 1),
              (if hk : k ≤ N then (hitSet k hk).indicator (fun _ ↦ (1 : ℝ)) x else 0) *
                (gridMartingale n x (sExt k)) ^ 2 ∂(unifPi n) ≤
        (n : ℝ)⁻¹ := by
      refine (mul_le_mul_of_nonneg_left (hpartial_bound N le_rfl) hwN_nonneg).trans_eq ?_
      rw [hsExt_eq N le_rfl, gridWeight]
      have hsN_pos : 0 < s (Fin.last N) := hs_pos _
      have hsN_lt1 : s (Fin.last N) < 1 := hs_lt1 _
      change ((1 - s (Fin.last N)) / s (Fin.last N)) *
        ((n : ℝ)⁻¹ * (s (Fin.last N) / (1 - s (Fin.last N)))) = _
      field_simp [hsN_pos.ne', sub_ne_zero.mpr hsN_lt1.ne']
    linarith
  have hlam_sq : 0 < lam ^ 2 := sq_pos_of_pos hlam
  have hdiv := (le_div_iff₀' hlam_sq).mpr (hint_ineq.trans hrhs_bound)
  exact hdiv.trans_eq (by rw [inv_pow]; ring)

private lemma sum_fin_sub {N : ℕ} (f : Fin (N + 1) → ℝ) :
    (∑ k : Fin N, (f k.succ - f k.castSucc)) = f (Fin.last N) - f 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    have hrec := ih (fun r : Fin (N + 1) ↦ f r.castSucc)
    simp only [Fin.castSucc_succ, Fin.succ_last, Fin.castSucc_zero] at hrec ⊢
    linarith

/-- Telescoping logarithmic step bound along any strictly increasing grid in `(0, 1)`:
$$\sum_{k = 0}^{N - 1} \frac{s_{k + 1} - s_k}{s_{k + 1}(1 - s_k)}
  \le \log\!\left(\frac{s_N}{1 - s_N}\right) - \log\!\left(\frac{s_0}{1 - s_0}\right).$$ -/
theorem sum_grid_step_le_log {N : ℕ} {s : Fin (N + 1) → ℝ} (hs_mono : StrictMono s)
    (hs_pos : ∀ r : Fin (N + 1), 0 < s r) (hs_lt1 : ∀ r : Fin (N + 1), s r < 1) :
    (∑ k : Fin N,
      (s k.succ - s k.castSucc) / (s k.succ * (1 - s k.castSucc))) ≤
      Real.log (s (Fin.last N) / (1 - s (Fin.last N))) -
        Real.log (s 0 / (1 - s 0)) := by
  have hstep : ∀ k : Fin N,
      (s k.succ - s k.castSucc) / (s k.succ * (1 - s k.castSucc)) ≤
        Real.log (s k.succ / (1 - s k.succ)) -
          Real.log (s k.castSucc / (1 - s k.castSucc)) := by
    intro k
    set sk := s k.castSucc
    set sk1 := s k.succ
    have hsk_pos : 0 < sk := hs_pos _
    have hsk1_pos : 0 < sk1 := hs_pos _
    have hsk_lt1 : sk < 1 := hs_lt1 _
    have hsk1_lt1 : sk1 < 1 := hs_lt1 _
    have hsk_le_sk1 : sk ≤ sk1 := hs_mono.monotone k.castSucc_le_succ
    have hderiv : ∀ t ∈ Set.uIcc sk sk1,
        HasDerivAt (fun u : ℝ ↦ Real.log (u / (1 - u))) ((t * (1 - t))⁻¹) t := by
      intro t ht
      rw [Set.uIcc_of_le hsk_le_sk1] at ht
      have ht_pos : 0 < t := hsk_pos.trans_le ht.1
      have ht_lt1 : t < 1 := ht.2.trans_lt hsk1_lt1
      have hd1 : HasDerivAt (fun u : ℝ ↦ u / (1 - u)) (1 / (1 - t) ^ 2) t := by
        refine ((hasDerivAt_id t).div ((hasDerivAt_id t).const_sub (1 : ℝ))
          (sub_ne_zero.mpr ht_lt1.ne')).congr_deriv ?_
        dsimp only [id_eq]
        field_simp [sub_ne_zero.mpr ht_lt1.ne']
        ring
      have hd2 := hd1.log (div_pos ht_pos (sub_pos.mpr ht_lt1)).ne'
      refine hd2.congr_deriv ?_
      field_simp [ht_pos.ne', sub_ne_zero.mpr ht_lt1.ne']
    have hint_eq : ∫ t in sk..sk1, (t * (1 - t))⁻¹ =
        Real.log (sk1 / (1 - sk1)) - Real.log (sk / (1 - sk)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hsk_le_sk1]
        intro t ht
        have ht_pos : 0 < t := hsk_pos.trans_le ht.1
        have ht_lt1 : t < 1 := ht.2.trans_lt hsk1_lt1
        exact ((continuous_id.mul (continuous_const.sub continuous_id)).continuousWithinAt).inv₀
          (mul_pos ht_pos (sub_pos.mpr ht_lt1)).ne')
    rw [← hint_eq]
    have hconst_int : ∫ _t in sk..sk1, (sk1 * (1 - sk))⁻¹ =
        (sk1 - sk) / (sk1 * (1 - sk)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv, mul_comm]
    rw [← hconst_int]
    refine intervalIntegral.integral_mono_on hsk_le_sk1
      intervalIntegrable_const (by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hsk_le_sk1]
        intro t ht
        have ht_pos : 0 < t := hsk_pos.trans_le ht.1
        have ht_lt1 : t < 1 := ht.2.trans_lt hsk1_lt1
        exact ((continuous_id.mul (continuous_const.sub continuous_id)).continuousWithinAt).inv₀
          (mul_pos ht_pos (sub_pos.mpr ht_lt1)).ne')
      fun t ht ↦ ?_
    have ht_pos : 0 < t := hsk_pos.trans_le ht.1
    have ht_lt1 : t < 1 := ht.2.trans_lt hsk1_lt1
    exact inv_anti₀ (mul_pos ht_pos (sub_pos.mpr ht_lt1))
      (mul_le_mul ht.2 (sub_le_sub_left ht.1 1) (sub_nonneg.mpr ht_lt1.le) hsk1_pos.le)
  calc ∑ k : Fin N,
          (s k.succ - s k.castSucc) / (s k.succ * (1 - s k.castSucc))
      ≤ ∑ k : Fin N,
          (Real.log (s k.succ / (1 - s k.succ)) -
            Real.log (s k.castSucc / (1 - s k.castSucc))) :=
        Finset.sum_le_sum fun k _ ↦ hstep k
    _ = Real.log (s (Fin.last N) / (1 - s (Fin.last N))) -
          Real.log (s 0 / (1 - s 0)) :=
        sum_fin_sub fun r : Fin (N + 1) ↦ Real.log (s r / (1 - s r))

end DiscreteGridMaximal

end Papers.arxiv_2512_17674

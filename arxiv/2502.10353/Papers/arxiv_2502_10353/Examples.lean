module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveen Raman, Holly Wiberg, "Matching with
   Choice: Menu Design for Patient--Provider Assignment", arXiv:2502.10353 (v3),
   https://arxiv.org/abs/2502.10353. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2502_10353.AssignmentLP
public import Papers.arxiv_2502_10353.Defs
public import Papers.arxiv_2502_10353.SAM
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Worked Examples: Value and Cost of Choice (`arXiv:2502.10353v3`)

Formalizes all three worked examples of `arXiv:2502.10353v3`:

1. **Example 1 (`ex:value-of-choice`, `sections/complexity.tex` lines 89–131)**:
   `exValueChoiceThetaHat`, `exValueChoiceTheta`, and `ex_value_of_choice`.
2. **Example 2 (`ex:sam-choice`, `sections/policies.tex` lines 257–298)**:
   `exSamChoiceThetaHat`, `exSamChoiceTheta`, `exSamChoiceMinDual`, and `ex_sam_choice`.
3. **Example 3 (`ex:sam-hurts`, `sections/policies.tex` lines 307–337)**:
   `exSamHurtsThetaHat`, `exSamHurtsTheta`, `exSamHurtsMinDual`, and `ex_sam_hurts`.
-/

namespace Papers.arxiv_2502_10353

open MeasureTheory
open scoped BigOperators Matrix

public noncomputable section

/-! ## Section 1: Uniform Measure, Product Bridges, and Selection Helpers -/

private abbrev unifM (ε : ℝ) := TauCeti.Probability.uniformMeasure (-ε) ε
private abbrev piRow (M : ℕ) (ε : ℝ) := Measure.pi (fun _ : Fin M ↦ unifM ε)
private abbrev piMat (N M : ℕ) (ε : ℝ) := Measure.pi (fun _ : Fin N ↦ piRow M ε)
private lemma unifM_prob {ε : ℝ} (hε : 0 < ε) : IsProbabilityMeasure (unifM ε) :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
private lemma fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
private lemma fin3_eq (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  fin_cases j <;> [left; (right; left); (right; right)] <;> rfl
private lemma add_max_eq (a b c : ℝ) : max (a + b) (a + c) = a + max b c := by
  rcases le_total b c with h | h <;> [rw [max_eq_right h, max_eq_right (by linarith)];
    rw [max_eq_left h, max_eq_left (by linarith)]]
private lemma integral_const_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (c : ℝ) : ∫ _, c ∂μ = c := by simp [integral_const, measureReal_def]
private lemma ae_mem_Icc_unif {ε : ℝ} : ∀ᵐ x ∂unifM ε, x ∈ Set.Icc (-ε) ε :=
  TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ hx ↦ ⟨hx.1.le, hx.2⟩
private lemma ae_prod2_Icc {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ z : ℝ × ℝ ∂(unifM ε).prod (unifM ε), z.1 ∈ Set.Icc (-ε) ε ∧ z.2 ∈ Set.Icc (-ε) ε := by
  have := unifM_prob hε
  exact Filter.Eventually.and (Measure.quasiMeasurePreserving_fst.tendsto_ae ae_mem_Icc_unif)
    (Measure.quasiMeasurePreserving_snd.tendsto_ae ae_mem_Icc_unif)
private lemma ae_pi_row_Icc {M : ℕ} (ε : ℝ) :
    ∀ᵐ r : Fin M → ℝ ∂piRow M ε, ∀ j, r j ∈ Set.Icc (-ε) ε := by
  rw [ae_all_iff]; exact fun j ↦ (Measure.quasiMeasurePreserving_eval
    (μ := fun _ : Fin M ↦ unifM ε) j).tendsto_ae ae_mem_Icc_unif
private lemma ae_pi_mat_Icc {N M : ℕ} (ε : ℝ) :
    ∀ᵐ δ : Fin N → Fin M → ℝ ∂piMat N M ε, ∀ i j, δ i j ∈ Set.Icc (-ε) ε := by
  rw [ae_all_iff]; exact fun i ↦ (Measure.quasiMeasurePreserving_eval
    (μ := fun _ : Fin N ↦ piRow M ε) i).tendsto_ae (ae_pi_row_Icc ε)
private lemma integrable_prod2_bound {ε : ℝ} (hε : 0 < ε) {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ z : ℝ × ℝ, z.1 ∈ Set.Icc (-ε) ε → z.2 ∈ Set.Icc (-ε) ε → |f z| ≤ B) :
    Integrable f ((unifM ε).prod (unifM ε)) :=
  have := unifM_prob hε; Integrable.of_bound hf.aestronglyMeasurable B
    ((ae_prod2_Icc hε).mono fun z hz ↦ by simpa [Real.norm_eq_abs] using hB z hz.1 hz.2)
private lemma integrable_pi_row_bound {M : ℕ} {ε : ℝ} (hε : 0 < ε) {f : (Fin M → ℝ) → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ r, (∀ j, r j ∈ Set.Icc (-ε) ε) → |f r| ≤ B) :
    Integrable f (piRow M ε) :=
  have := unifM_prob hε; Integrable.of_bound hf.aestronglyMeasurable B
    ((ae_pi_row_Icc ε).mono fun r hr ↦ by simpa [Real.norm_eq_abs] using hB r hr)
private lemma integrable_pi_mat_bound {N M : ℕ} {ε : ℝ} (hε : 0 < ε) {f : (Fin N → Fin M → ℝ) → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ δ, (∀ i j, δ i j ∈ Set.Icc (-ε) ε) → |f δ| ≤ B) :
    Integrable f (piMat N M ε) :=
  have := unifM_prob hε; Integrable.of_bound hf.aestronglyMeasurable B
    ((ae_pi_mat_Icc ε).mono fun δ hδ ↦ by simpa [Real.norm_eq_abs] using hB δ hδ)
private lemma integral_id_unif {ε : ℝ} (hε : 0 < ε) : ∫ x, x ∂unifM ε = 0 := by
  rw [TauCeti.Probability.integral_id_uniformMeasure (by linarith)]; ring
private lemma integral_cubic_unif {ε : ℝ} (hε : 0 < ε) (a b c d : ℝ) :
    ∫ x, (a * x ^ 3 + b * x ^ 2 + c * x + d) ∂unifM ε = b * (ε ^ 2 / 3) + d := by
  rw [TauCeti.Probability.integral_uniformMeasure (by linarith), smul_eq_mul]
  have hi : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume (-ε) ε :=
    fun _ hf ↦ hf.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    integral_pow, integral_pow, integral_id, smul_eq_mul]; field_simp; ring
private lemma integral_max_const_unif {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : x ∈ Set.Icc (-ε) ε) :
    ∫ y, max x y ∂unifM ε = (x ^ 2 + 2 * ε * x + ε ^ 2) / (4 * ε) := by
  rw [TauCeti.Probability.integral_uniformMeasure (by linarith), smul_eq_mul]
  have hc : Continuous (fun y : ℝ ↦ max x y) := continuous_const.max continuous_id
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-ε) x)
      (hc.intervalIntegrable x ε), intervalIntegral.integral_congr (g := fun _ ↦ x) fun y hy ↦ by
      rw [Set.uIcc_of_le hx.1] at hy; exact max_eq_left hy.2, intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_congr (g := fun y ↦ y) fun y hy ↦ by
      rw [Set.uIcc_of_le hx.2] at hy; exact max_eq_right hy.1, integral_id]; field_simp; ring
private lemma integral_max_sub_zero_unif {ε : ℝ} (hε : 0 < ε) {m : ℝ} (hm : m ∈ Set.Icc (-ε) ε) :
    ∫ x, max (x - m) 0 ∂unifM ε = (ε - m) ^ 2 / (4 * ε) := by
  have := unifM_prob hε
  have heq : (fun x : ℝ ↦ max (x - m) 0) = fun x ↦ max m x - m := by
    ext x; rcases le_total m x with h | h <;> [rw [max_eq_left (sub_nonneg.mpr h),
      max_eq_right h]; rw [max_eq_right (sub_nonpos.mpr h), max_eq_left h, sub_self]]
  have hmax : Integrable (fun x : ℝ ↦ max m x) (unifM ε) :=
    Integrable.of_bound (continuous_const.max continuous_id).aestronglyMeasurable ε
      (ae_mem_Icc_unif.mono fun _ hx ↦ by
        simpa [Real.norm_eq_abs] using abs_le.mpr ⟨le_max_of_le_left hm.1, max_le hm.2 hx.2⟩)
  rw [heq, integral_sub hmax (integrable_const m), integral_max_const_unif hε hm,
    integral_const_prob]; field_simp; ring
private lemma integral_Ioi_ind_unif {ε : ℝ} (hε : 0 < ε) {m : ℝ} (hm : m ∈ Set.Icc (-ε) ε) :
    ∫ x, (if m < x then (1 : ℝ) else 0) ∂unifM ε = (ε - m) / (2 * ε) := by
  have hinter : Set.Ioi m ∩ Set.Ioc (-ε) ε = Set.Ioc m ε := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hm.1.trans_lt h.1, h.2⟩⟩
  rw [show (fun x : ℝ ↦ if m < x then (1 : ℝ) else 0) = Set.indicator (Set.Ioi m) (fun _ ↦ 1) from
      by ext; simp [Set.indicator], integral_indicator measurableSet_Ioi, setIntegral_const,
    smul_eq_mul, mul_one, measureReal_def, TauCeti.Probability.uniformMeasure_apply, hinter,
    Real.volume_Ioc, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by linarith [hm.2])]; ring
private lemma integral_Iio_ind_unif {ε : ℝ} (hε : 0 < ε) {m : ℝ} (hm : m ∈ Set.Icc (-ε) ε) :
    ∫ x, (if x < m then (1 : ℝ) else 0) ∂unifM ε = (m + ε) / (2 * ε) := by
  rw [show (fun x : ℝ ↦ if x < m then (1 : ℝ) else 0) = Set.indicator (Set.Iio m) (fun _ ↦ 1) from
      by ext; simp [Set.indicator], integral_indicator measurableSet_Iio, setIntegral_const,
    smul_eq_mul, mul_one, measureReal_def,
    TauCeti.Probability.uniformMeasure_Iio (by linarith) hm.2,
    ENNReal.toReal_ofReal (div_nonneg (by linarith [hm.1]) (by linarith))]; ring
private lemma integral_prod2_of_inner {ε : ℝ} (hε : 0 < ε) (f : ℝ × ℝ → ℝ)
    (hf : Integrable f ((unifM ε).prod (unifM ε))) (a b c : ℝ)
    (hinner : ∀ y ∈ Set.Icc (-ε) ε, ∫ x, f (x, y) ∂unifM ε = a * y ^ 2 + b * y + c) :
    ∫ z, f z ∂((unifM ε).prod (unifM ε)) = a * (ε ^ 2 / 3) + c := by
  have := unifM_prob hε; rw [integral_prod_symm _ hf, integral_congr_ae (ae_mem_Icc_unif.mono
    fun y hy ↦ show ∫ x, f (x, y) ∂unifM ε = 0 * y ^ 3 + a * y ^ 2 + b * y + c from by
      rw [hinner y hy]; ring), integral_cubic_unif hε]
private lemma integrable_max_prod_unif {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun z : ℝ × ℝ ↦ max z.1 z.2) ((unifM ε).prod (unifM ε)) :=
  integrable_prod2_bound hε (by fun_prop) (B := ε) fun _ hz1 hz2 ↦
    abs_le.mpr ⟨le_max_of_le_left hz1.1, max_le hz1.2 hz2.2⟩
private lemma integral_max_prod_unif {ε : ℝ} (hε : 0 < ε) :
    ∫ z : ℝ × ℝ, max z.1 z.2 ∂((unifM ε).prod (unifM ε)) = ε / 3 := by
  rw [integral_prod2_of_inner hε _ (integrable_max_prod_unif hε) (1 / (4 * ε)) (1 / 2) (ε / 4)
    fun y hy ↦ by simp_rw [max_comm _ y]; rw [integral_max_const_unif hε hy]; field_simp; ring]
  field_simp; ring
private lemma integrable_max_sq_prod_unif {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun z : ℝ × ℝ ↦ (max z.1 z.2) ^ 2) ((unifM ε).prod (unifM ε)) :=
  integrable_prod2_bound hε (by fun_prop) (B := ε ^ 2) fun z hz1 hz2 ↦ by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (max z.1 z.2)]; exact pow_le_pow_left₀
      (abs_nonneg _) (abs_le.mpr ⟨le_max_of_le_left hz1.1, max_le hz1.2 hz2.2⟩) 2
private lemma integral_max_sq_prod_unif {ε : ℝ} (hε : 0 < ε) :
    ∫ z : ℝ × ℝ, (max z.1 z.2) ^ 2 ∂((unifM ε).prod (unifM ε)) = ε ^ 2 / 3 := by
  have := unifM_prob hε
  rw [integral_prod_symm _ (integrable_max_sq_prod_unif hε), integral_congr_ae (ae_mem_Icc_unif.mono
    fun y hy ↦ show ∫ x, (max x y) ^ 2 ∂unifM ε =
        (1 / (3 * ε)) * y ^ 3 + (1 / 2) * y ^ 2 + 0 * y + ε ^ 2 / 6 by
      have hc : Continuous (fun x : ℝ ↦ (max x y) ^ 2) := (continuous_id.max continuous_const).pow 2
      rw [TauCeti.Probability.integral_uniformMeasure (by linarith), smul_eq_mul,
        ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-ε) y)
          (hc.intervalIntegrable y ε), intervalIntegral.integral_congr (g := fun _ ↦ y ^ 2)
          fun x hx ↦ by rw [Set.uIcc_of_le hy.1] at hx; simp [max_eq_right hx.2],
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_congr
          (g := fun x ↦ x ^ 2) fun x hx ↦ by
            rw [Set.uIcc_of_le hy.2] at hx; simp [max_eq_left hx.1], integral_pow]
      field_simp; ring),
    integral_cubic_unif hε]; ring
private lemma integral_fin2_of_inner {ε : ℝ} (hε : 0 < ε) (g : ℝ → ℝ → ℝ)
    (hm : Measurable (fun z : ℝ × ℝ ↦ g z.1 z.2)) {B : ℝ}
    (hB : ∀ z : ℝ × ℝ, z.1 ∈ Set.Icc (-ε) ε → z.2 ∈ Set.Icc (-ε) ε → |g z.1 z.2| ≤ B)
    (a b c : ℝ) (hinner : ∀ y ∈ Set.Icc (-ε) ε, ∫ x, g x y ∂unifM ε = a * y ^ 2 + b * y + c) :
    ∫ r : Fin 2 → ℝ, g (r 0) (r 1) ∂piRow 2 ε = a * (ε ^ 2 / 3) + c := by
  have := unifM_prob hε; rw [show (fun r : Fin 2 → ℝ ↦ g (r 0) (r 1)) = fun r ↦
    g (MeasurableEquiv.finTwoArrow r).1 (MeasurableEquiv.finTwoArrow r).2 from rfl,
    (measurePreserving_finTwoArrow (unifM ε)).integral_comp' (fun z : ℝ × ℝ ↦ g z.1 z.2)]
  exact integral_prod2_of_inner hε _ (integrable_prod2_bound hε hm hB) a b c hinner
private lemma integral_fin3_of_inner {ε : ℝ} (hε : 0 < ε) (g : ℝ → ℝ → ℝ → ℝ)
    (hm : Measurable (fun z : ℝ × ℝ × ℝ ↦ g z.1 z.2.1 z.2.2)) {B : ℝ}
    (hB : ∀ z : ℝ × ℝ × ℝ, z.1 ∈ Set.Icc (-ε) ε → z.2.1 ∈ Set.Icc (-ε) ε →
      z.2.2 ∈ Set.Icc (-ε) ε → |g z.1 z.2.1 z.2.2| ≤ B)
    (a b c : ℝ) (hinner : ∀ p : ℝ × ℝ, p.1 ∈ Set.Icc (-ε) ε → p.2 ∈ Set.Icc (-ε) ε →
      ∫ x, g x p.1 p.2 ∂unifM ε = a * (max p.1 p.2) ^ 2 + b * max p.1 p.2 + c) :
    ∫ r : Fin 3 → ℝ, g (r 0) (r 1) (r 2) ∂piRow 3 ε = a * (ε ^ 2 / 3) + b * (ε / 3) + c := by
  have := unifM_prob hε
  have hf : Integrable (fun z : ℝ × ℝ × ℝ ↦ g z.1 z.2.1 z.2.2)
      ((unifM ε).prod ((unifM ε).prod (unifM ε))) := Integrable.of_bound hm.aestronglyMeasurable B
    (Filter.Eventually.mono (Filter.Eventually.and
      (Measure.quasiMeasurePreserving_fst.tendsto_ae ae_mem_Icc_unif)
      (Measure.quasiMeasurePreserving_snd.tendsto_ae (ae_prod2_Icc hε)))
      fun z hz ↦ by simpa [Real.norm_eq_abs] using hB z hz.1 hz.2.1 hz.2.2)
  have h1 := (integrable_max_sq_prod_unif hε).const_mul a
  have h2 := (integrable_max_prod_unif hε).const_mul b
  have h12 : Integrable (fun p : ℝ × ℝ ↦ a * (max p.1 p.2) ^ 2 + b * max p.1 p.2) _ := h1.add h2
  rw [show (fun r : Fin 3 → ℝ ↦ g (r 0) (r 1) (r 2)) = fun r ↦ g (TauCeti.finThreeArrow r).1
      (TauCeti.finThreeArrow r).2.1 (TauCeti.finThreeArrow r).2.2 from by
        ext r; simp [TauCeti.finThreeArrow_apply],
    (TauCeti.measurePreserving_finThreeArrow (unifM ε)).integral_comp'
      (fun z : ℝ × ℝ × ℝ ↦ g z.1 z.2.1 z.2.2), integral_prod_symm _ hf,
    integral_congr_ae ((ae_prod2_Icc hε).mono fun p hp ↦ hinner p hp.1 hp.2),
    integral_add h12 (integrable_const c), integral_add h1 h2, integral_const_mul,
    integral_const_mul, integral_max_sq_prod_unif hε, integral_max_prod_unif hε,
    integral_const_prob]
private lemma ae_fst_ne_of_measurable {α : Type*} [MeasurableSpace α] {ε : ℝ} (hε : 0 < ε)
    {μ2 : Measure α} [IsProbabilityMeasure μ2] {f : α → ℝ} (hf : Measurable f) :
    ∀ᵐ z : ℝ × α ∂(unifM ε).prod μ2, z.1 ≠ f z.2 := by
  have := unifM_prob hε
  have hs : MeasurableSet {z : ℝ × α | ¬z.1 ≠ f z.2} := by
    convert (measurableSet_singleton (0 : ℝ)).preimage
      (measurable_fst.sub (hf.comp measurable_snd)) using 1; ext z; simp [sub_eq_zero]
  rw [ae_iff, Measure.prod_apply_symm hs]
  simp_rw [show ∀ y : α, unifM ε ((fun x : ℝ ↦ (x, y)) ⁻¹' {z : ℝ × α | ¬z.1 ≠ f z.2}) = 0 from
    fun y ↦ by rw [TauCeti.Probability.uniformMeasure_apply, measure_mono_null (fun x hx ↦ by
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, not_not] at hx
      exact hx.1) (measure_singleton (μ := volume) (f y)), mul_zero]]; simp
private lemma integral_pi_fin2_mul {M : ℕ} {ε : ℝ} (hε : 0 < ε) (f g : (Fin M → ℝ) → ℝ) :
    ∫ δ : Fin 2 → Fin M → ℝ, f (δ 0) * g (δ 1) ∂piMat 2 M ε =
      (∫ r, f r ∂piRow M ε) * (∫ r, g r ∂piRow M ε) := by
  have := unifM_prob hε
  rw [show (fun δ : Fin 2 → Fin M → ℝ ↦ f (δ 0) * g (δ 1)) =
      fun δ ↦ f (MeasurableEquiv.finTwoArrow δ).1 * g (MeasurableEquiv.finTwoArrow δ).2 from rfl,
    (measurePreserving_finTwoArrow (piRow M ε)).integral_comp'
      (fun p : (Fin M → ℝ) × (Fin M → ℝ) ↦ f p.1 * g p.2), integral_prod_mul]
private lemma integral_pi_fin2_row0 {M : ℕ} {ε : ℝ} (hε : 0 < ε) (f : (Fin M → ℝ) → ℝ) :
    ∫ δ : Fin 2 → Fin M → ℝ, f (δ 0) ∂piMat 2 M ε = ∫ r, f r ∂piRow M ε := by
  have := unifM_prob hε
  simpa [integral_const_prob] using integral_pi_fin2_mul hε f (fun _ ↦ (1 : ℝ))
private lemma integral_pi_coord_id {M : ℕ} {ε : ℝ} (hε : 0 < ε) (j : Fin M) :
    ∫ r : Fin M → ℝ, r j ∂piRow M ε = 0 := by
  rcases M with _ | M
  · exact Fin.elim0 j
  · have := unifM_prob hε
    rw [show (fun r : Fin (M + 1) → ℝ ↦ r j) =
        fun r ↦ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ ℝ) j r).1 from rfl,
      (measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ unifM ε) j).integral_comp'
        (fun p : ℝ × (Fin M → ℝ) ↦ p.1), integral_prod _ (Integrable.of_bound
        continuous_fst.aestronglyMeasurable ε (Filter.Eventually.mono
          (Measure.quasiMeasurePreserving_fst.tendsto_ae ae_mem_Icc_unif)
          fun _ hp ↦ by simpa [Real.norm_eq_abs] using abs_le.mpr hp))]
    simp [integral_id_unif hε]
private lemma integral_pi_mat_coord_id {M : ℕ} {ε : ℝ} (hε : 0 < ε) (i : Fin 2) (j : Fin M) :
    ∫ δ : Fin 2 → Fin M → ℝ, δ i j ∂piMat 2 M ε = 0 := by
  rcases fin2_eq i with rfl | rfl
  · rw [integral_pi_fin2_row0 hε (fun r : Fin M → ℝ ↦ r j), integral_pi_coord_id hε j]
  · have := unifM_prob hε; simpa [integral_const_prob, integral_pi_coord_id hε j] using
      integral_pi_fin2_mul hε (fun _ ↦ (1 : ℝ)) (fun r ↦ r j)
private lemma integrable_pi_mat_coord {M : ℕ} {ε : ℝ} (hε : 0 < ε) (i : Fin 2) (j : Fin M) :
    Integrable (fun δ : Fin 2 → Fin M → ℝ ↦ δ i j) (piMat 2 M ε) :=
  integrable_pi_mat_bound hε ((measurable_pi_apply j).comp (measurable_pi_apply i)) (B := ε)
    fun _ hδ ↦ abs_le.mpr (hδ i j)
private lemma integral_offerAll_fin2_pattern {M : ℕ} [NeZero M] {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1 / 8) (F : (Fin 2 → Fin M → ℝ) → ℝ) (m : (Fin M → ℝ) → ℝ) (hm : Measurable m)
    (hmb : ∀ r, (∀ j, r j ∈ Set.Icc (-ε) ε) → |m r| ≤ ε) (v_m v_max p_gt p_lt : ℝ)
    (hIm : ∫ r, m r ∂piRow M ε = v_m) (hImax : ∫ r, max (r 0) (m r) ∂piRow M ε = v_max)
    (hIgt : ∫ r, (if m r < r 0 then (1 : ℝ) else 0) ∂piRow M ε = p_gt)
    (hIlt : ∫ r, (if r 0 < m r then (1 : ℝ) else 0) ∂piRow M ε = p_lt)
    (hae : ∀ᵐ δ ∂piMat 2 M ε, F δ = (1 / 2 : ℝ) * ((max (δ 0 0) (m (δ 0)) + m (δ 0)) +
        (if m (δ 0) < δ 0 0 then (1 : ℝ) else 0) * (1 / 4 + m (δ 1)) +
        (if δ 0 0 < m (δ 0) then (1 : ℝ) else 0) * (3 / 4 + δ 1 0) + (7 / 4 + δ 1 0))) :
    ∫ δ, F δ ∂piMat 2 M ε =
      7 / 8 + (1 / 2 : ℝ) * ((v_max + v_m) + p_gt * (1 / 4 + v_m) + p_lt * (3 / 4)) := by
  have := unifM_prob hε; have hr0 : Measurable (fun r : Fin M → ℝ ↦ r 0) := measurable_pi_apply 0
  let g₀ : (Fin M → ℝ) → ℝ := fun r ↦ max (r 0) (m r) + m r
  let i₁ : (Fin M → ℝ) → ℝ := fun r ↦ if m r < r 0 then 1 else 0
  let i₂ : (Fin M → ℝ) → ℝ := fun r ↦ if r 0 < m r then 1 else 0
  let h₂ : (Fin M → ℝ) → ℝ := fun r ↦ 1 / 4 + m r
  let h₃ : (Fin M → ℝ) → ℝ := fun r ↦ 3 / 4 + r 0
  have mkMul : ∀ f g : (Fin M → ℝ) → ℝ, Measurable f → Measurable g →
      (∀ r, (∀ j, r j ∈ Set.Icc (-ε) ε) → |f r| ≤ 1) →
      (∀ r, (∀ j, r j ∈ Set.Icc (-ε) ε) → |g r| ≤ 1) →
      Integrable (fun δ : Fin 2 → Fin M → ℝ ↦ f (δ 0) * g (δ 1)) (piMat 2 M ε) :=
    fun f g hmf hmg hbf hbg ↦ integrable_pi_mat_bound (N := 2) (M := M) hε
      ((hmf.comp (measurable_pi_apply 0)).mul (hmg.comp (measurable_pi_apply 1))) (B := 1)
      fun δ hδ ↦ by
        rw [abs_mul]; nlinarith [hbf (δ 0) (hδ 0), hbg (δ 1) (hδ 1),
          abs_nonneg (f (δ 0)), abs_nonneg (g (δ 1))]
  have hf1 : Integrable (fun δ : Fin 2 → Fin M → ℝ ↦ g₀ (δ 0)) (piMat 2 M ε) :=
    integrable_pi_mat_bound (N := 2) (M := M) hε (((hr0.max hm).add hm).comp
      (measurable_pi_apply 0)) (B := 2) fun δ hδ ↦ by
        have bm := abs_le.mp (hmb (δ 0) (hδ 0)); dsimp only [g₀]
        exact abs_le.mpr ⟨by linarith [(hδ 0 0).1, bm.1, le_max_left (δ 0 0) (m (δ 0)), hε1],
          by linarith [max_le (hδ 0 0).2 bm.2, bm.2, hε1]⟩
  have hf2 := mkMul i₁ h₂ (.ite (measurableSet_lt hm hr0) measurable_const measurable_const)
    (measurable_const.add hm) (fun _ _ ↦ by dsimp [i₁]; split_ifs <;> norm_num) fun r hr ↦ by
      dsimp only [h₂]; exact abs_le.mpr
        ⟨by linarith [(abs_le.mp (hmb r hr)).1, hε1], by linarith [(abs_le.mp (hmb r hr)).2, hε1]⟩
  have hf3 := mkMul i₂ h₃ (.ite (measurableSet_lt hr0 hm) measurable_const measurable_const)
    (measurable_const.add hr0) (fun _ _ ↦ by dsimp [i₂]; split_ifs <;> norm_num) fun r hr ↦ by
      dsimp only [h₃]; exact abs_le.mpr ⟨by linarith [(hr 0).1, hε1], by linarith [(hr 0).2, hε1]⟩
  have hf4 := integrable_pi_mat_coord hε (M := M) 1 0
  have h12 : Integrable (fun δ : Fin 2 → Fin M → ℝ ↦
      g₀ (δ 0) + i₁ (δ 0) * h₂ (δ 1)) (piMat 2 M ε) := hf1.add hf2
  have h123 : Integrable (fun δ : Fin 2 → Fin M → ℝ ↦
      g₀ (δ 0) + i₁ (δ 0) * h₂ (δ 1) + i₂ (δ 0) * h₃ (δ 1)) (piMat 2 M ε) := h12.add hf3
  have h1234 : Integrable (fun δ : Fin 2 → Fin M → ℝ ↦
      g₀ (δ 0) + i₁ (δ 0) * h₂ (δ 1) + i₂ (δ 0) * h₃ (δ 1) + δ 1 0) (piMat 2 M ε) := h123.add hf4
  have hg₀ : ∫ r, g₀ r ∂piRow M ε = v_max + v_m := by
    rw [integral_add (integrable_pi_row_bound hε (hr0.max hm) (B := ε) fun r hr ↦ abs_le.mpr
      ⟨le_max_of_le_left (hr 0).1, max_le (hr 0).2 (abs_le.mp (hmb r hr)).2⟩)
      (integrable_pi_row_bound hε hm hmb), hImax, hIm]
  have hh₂ : ∫ r, h₂ r ∂piRow M ε = 1 / 4 + v_m := by
    rw [integral_add (integrable_const _) (integrable_pi_row_bound hε hm hmb),
      integral_const_prob, hIm]
  have hh₃ : ∫ r, h₃ r ∂piRow M ε = 3 / 4 := by
    rw [integral_add (integrable_const _) (integrable_pi_row_bound hε hr0 (B := ε) fun r hr ↦
      abs_le.mpr (hr 0)), integral_const_prob, integral_pi_coord_id hε 0, add_zero]
  rw [integral_congr_ae (hae.mono fun δ h ↦ show F δ = 7 / 8 + (1 / 2 : ℝ) * (g₀ (δ 0) +
      i₁ (δ 0) * h₂ (δ 1) + i₂ (δ 0) * h₃ (δ 1) + δ 1 0) from by
        rw [h]; dsimp [g₀, i₁, i₂, h₂, h₃]; ring),
    integral_add (integrable_const _) (h1234.const_mul (1 / 2)), integral_const_prob,
    integral_const_mul, integral_add h123 hf4, integral_add h12 hf3, integral_add hf1 hf2,
    integral_pi_fin2_row0 hε g₀, integral_pi_fin2_mul hε i₁ h₂, integral_pi_fin2_mul hε i₂ h₃,
    integral_pi_mat_coord_id hε 1 0, hg₀, hIgt, hh₂, hIlt, hh₃]; ring
private lemma expectedWelfareOrder_fin2_uniformPMF_steps {M : ℕ} (tie : TieRule 2 M)
    (θ : Matrix (Fin 2) (Fin (M + 1)) ℝ) (X : Matrix (Fin 2) (Fin M) ℝ) (cBar : Fin M → ℕ) :
    expectedWelfareOrder tie θ X cBar (uniformPMF (Equiv.Perm (Fin 2))) =
      (1 / 2 : ℝ) * (θ 0 (selectOption tie θ X cBar 0) +
          θ 1 (selectOption tie θ X (decCap cBar (selectOption tie θ X cBar 0)) 1)) +
        (1 / 2 : ℝ) * (θ 1 (selectOption tie θ X cBar 1) +
          θ 0 (selectOption tie θ X (decCap cBar (selectOption tie θ X cBar 1)) 0)) := by
  have pcases : ∀ σ : Equiv.Perm (Fin 2),
      (σ = 1 ∧ permList σ = [0, 1]) ∨ (σ = Equiv.swap 0 1 ∧ permList σ = [1, 0]) := fun σ ↦ by
    rcases fin2_eq (σ 0) with h0 | h0
    · have h1 : σ 1 = 1 := by have := σ.injective.ne (by decide : (1 : Fin 2) ≠ 0); omega
      exact Or.inl ⟨Equiv.ext fun i ↦ by rcases fin2_eq i with rfl | rfl <;> simp [h0, h1],
        by rw [permList_def]; change [σ 0, σ 1] = _; simp [h0, h1]⟩
    · have h1 : σ 1 = 0 := by have := σ.injective.ne (by decide : (1 : Fin 2) ≠ 0); omega
      exact Or.inr ⟨Equiv.ext fun i ↦ by rcases fin2_eq i with rfl | rfl <;> simp [h0, h1],
        by rw [permList_def]; change [σ 0, σ 1] = _; simp [h0, h1]⟩
  have step : ∀ {σ : Equiv.Perm (Fin 2)} {a b : Fin 2}, a ≠ b → permList σ = [a, b] →
      realizedWelfare tie θ X cBar σ = θ a (selectOption tie θ X cBar a) +
        θ b (selectOption tie θ X (decCap cBar (selectOption tie θ X cBar a)) b) :=
    fun {σ a b} hab hl ↦ by
      have huniv : (Finset.univ : Finset (Fin 2)) = {a, b} := by
        ext i; fin_cases a <;> fin_cases b <;> fin_cases i <;> simp_all
      simpa [realizedWelfare_def, huniv, Finset.sum_pair hab, runList_def, stepSeq_cap] using
        congrArg₂ (· + ·) (congrArg (θ a) (finalChoice_eq_selectOption_of_split tie θ X cBar σ
          (i := a) (pre := []) (post := [b]) (by simpa using hl)))
          (congrArg (θ b) (finalChoice_eq_selectOption_of_split tie θ X cBar σ (i := b)
            (pre := [a]) (post := []) (by simpa using hl)))
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := fun h ↦ by
    have := congrArg (fun e : Equiv.Perm (Fin 2) ↦ e 0) h; simp at this
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases pcases σ with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
  rw [expectedWelfareOrder_def, huniv, Finset.sum_pair hne, uniformPMF_toReal, uniformPMF_toReal,
    show (Fintype.card (Equiv.Perm (Fin 2)) : ℝ)⁻¹ = 1 / 2 by
      rw [Fintype.card_perm, Fintype.card_fin, Nat.factorial_two]; norm_num,
    step (by decide) ((pcases 1).resolve_right (by rintro ⟨h, _⟩; exact hne h)).2,
    step (by decide) ((pcases (Equiv.swap 0 1)).resolve_left
      (by rintro ⟨h, _⟩; exact hne h.symm)).2]
private lemma selectOption_utility_eq_max_two {N M : ℕ} (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (X : Matrix (Fin N) (Fin M) ℝ) (cap : Fin M → ℕ)
    (i : Fin N) {j₁ j₂ : Fin M}
    (h1 : providerOpt j₁ ∈ availOptions X cap i) (h2 : providerOpt j₂ ∈ availOptions X cap i)
    (hex : θ i (exitOpt M) ≤ max (θ i (providerOpt j₁)) (θ i (providerOpt j₂)))
    (hother : ∀ j : Fin M, providerOpt j ∈ availOptions X cap i →
      selectOption tie θ X cap i = providerOpt j → j = j₁ ∨ j = j₂) :
    θ i (selectOption tie θ X cap i) = max (θ i (providerOpt j₁)) (θ i (providerOpt j₂)) := by
  refine le_antisymm ?_ (by rcases le_total (θ i (providerOpt j₁)) (θ i (providerOpt j₂)) with
    h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;>
    exact le_utility_selectOption tie θ X cap i (by assumption))
  rcases (mem_availOptions X cap i _).mp (selectOption_mem_availOptions tie θ X cap i) with
    he | ⟨j, hj, hX, hc⟩
  · rw [he]; exact hex
  · rw [hj]; rcases hother j ((providerOpt_mem_availOptions X cap i j).mpr ⟨hX, hc⟩) hj with
      rfl | rfl <;> [exact le_max_left _ _; exact le_max_right _ _]
private lemma expectedWelfareOrder_of_matching_nonneg {N M : ℕ} (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) {cBar : Fin M → ℕ} {X : Matrix (Fin N) (Fin M) ℝ}
    (hX : IsIntegralCapMatching cBar (allMenu N M) X)
    (hadv : ∀ i j, X i j = 1 → 0 ≤ utilityAdv θ i j) (D : PMF (Equiv.Perm (Fin N))) :
    expectedWelfareOrder tie θ X cBar D =
      ∑ i : Fin N, θ i (exitOpt M) + lpPrimalObj (utilityAdvMat θ) X := by
  have hsub := expectedWelfareOrder_sub_exit_eq tie θ X cBar D
  simp_rw [relRealizedWelfare_eq_lpPrimalObj_of_matching_nonneg tie θ hX hadv,
    ← Finset.sum_mul, sum_pmf_toReal_eq_one, one_mul] at hsub; linarith
private lemma isCapLPFeasible_allMenu {N M : ℕ} {cBar : Fin M → ℕ} {Y : Matrix (Fin N) (Fin M) ℝ}
    (h0 : ∀ i j, 0 ≤ Y i j) (hrow : ∀ i, ∑ j, Y i j ≤ 1)
    (hcol : ∀ j, ∑ i, Y i j ≤ (cBar j : ℝ)) : IsCapLPFeasible cBar (allMenu N M) Y :=
  isCapLPFeasible_iff.mpr ⟨h0, fun i j h ↦ absurd (allMenu_apply N M i j) h, hrow, hcol⟩
private lemma perturbed_posPart_mPop {M : ℕ} {ε : ℝ} (hε : 0 < ε)
    (θHat : Matrix (Fin 2) (Fin (M + 1)) ℝ)
    (θ : (Fin 2 → Fin M → ℝ) → Matrix (Fin 2) (Fin (M + 1)) ℝ) (lamBar : Fin M → ℝ)
    (hExit : ∀ δ i, θ δ i (exitOpt M) = 0)
    (hProv : ∀ δ i j, θ δ i (providerOpt j) = θHat i (providerOpt j) + δ i j)
    (hnn : ∀ i j, lamBar j + ε ≤ θHat i (providerOpt j)) :
    Matrix.of (fun i j ↦ ∫ δ, max (utilityAdv (θ δ) i j - lamBar j) 0 ∂piMat 2 M ε) =
      Matrix.of (fun i j ↦ θHat i (providerOpt j) - lamBar j) := by
  have := unifM_prob hε; ext i j
  have hpt : ∀ᵐ δ ∂piMat 2 M ε, max (utilityAdv (θ δ) i j - lamBar j) 0 =
      (θHat i (providerOpt j) - lamBar j) + δ i j := (ae_pi_mat_Icc ε).mono fun δ hδ ↦ by
    have hge : 0 ≤ θHat i (providerOpt j) + δ i j - lamBar j := by linarith [(hδ i j).1, hnn i j]
    rw [utilityAdv_def, hProv, hExit, sub_zero, max_eq_left hge]; ring
  rw [Matrix.of_apply, Matrix.of_apply, integral_congr_ae hpt,
    integral_add (integrable_const _) (integrable_pi_mat_coord hε i j),
    integral_pi_mat_coord_id hε i j, add_zero, integral_const_prob]
private lemma minDual_lam0_sq_le {M : ℕ} [NeZero M] {w : Matrix (Fin 2) (Fin M) ℝ}
    {cBar : Fin M → ℕ} {μStar μ' : Fin 2 → ℝ} {lam lam' : Fin M → ℝ}
    {yStar : Matrix (Fin 2) (Fin M) ℝ} (jStar : Fin M)
    (hyStar : IsCapLPFeasible cBar (allMenu 2 M) yStar)
    (hopt_base : IsCapDualOptimal w cBar (allMenu 2 M) μStar lam)
    (heq : lpPrimalObj w yStar = lpDualObj cBar μStar lam)
    (hopt' : IsCapDualOptimal w cBar (allMenu 2 M) μ' lam') (hy0j : yStar 0 jStar = 1)
    (hlam0 : lam 0 = max (w 0 0 - w 0 jStar) 0) (hother : ∀ j : Fin M, j ≠ 0 → lam j = 0) :
    ∑ j : Fin M, (lam j) ^ 2 ≤ ∑ j : Fin M, (lam' j) ^ 2 := by
  have hopt'd := (isCapDualOptimal_iff.mp hopt').1
  have hcs := ((capLP_complementary_slackness_iff hyStar hopt'd).mp (by
    have := lpDualObj_eq_menuLPVal_of_isCapDualOptimal hopt_base
    have := lpDualObj_eq_menuLPVal_of_isCapDualOptimal hopt'; linarith)).2.2
    0 jStar (allMenu_apply 2 M 0 jStar); rw [hy0j, mul_one] at hcs
  have h00_feas := hopt'd.le_add (allMenu_apply 2 M 0 0)
  have hlam0_le' : lam 0 ≤ lam' 0 := by
    rw [hlam0]; exact max_le (by linarith [hopt'd.lambda_nonneg jStar]) (hopt'd.lambda_nonneg 0)
  have hsq : (lam 0) ^ 2 ≤ (lam' 0) ^ 2 :=
    pow_le_pow_left₀ (by rw [hlam0]; exact le_max_right _ _) hlam0_le' 2
  rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hother j hj]) (by simp)]
  exact hsq.trans (Finset.single_le_sum (fun j _ ↦ sq_nonneg (lam' j)) (Finset.mem_univ 0))
private lemma ex23Y_feas {M : ℕ} [NeZero M] (cBar : Fin M → ℕ) (hc : ∀ j, cBar j = 1)
    (j₁ : Fin M) (hj₁ : j₁ ≠ 0) : IsCapLPFeasible cBar (allMenu 2 M)
      (Matrix.of fun i j ↦ if (i = 0 ∧ j = j₁) ∨ (i = 1 ∧ j = 0) then 1 else 0) :=
  isCapLPFeasible_allMenu (fun _ _ ↦ by dsimp; split_ifs <;> norm_num)
    (fun i ↦ by rcases fin2_eq i with rfl | rfl <;> [rw [Finset.sum_eq_single j₁
      (fun j _ hj ↦ by simp [hj]) (by simp)]; rw [Finset.sum_eq_single 0
      (fun j _ hj ↦ by simp [hj]) (by simp)]] <;> simp)
    (fun j ↦ by rw [Fin.sum_univ_two, hc j]; by_cases h : j = j₁ <;>
      by_cases h' : j = 0 <;> simp [h, h', hj₁, hj₁.symm])
private lemma ex23Y_primal {M : ℕ} [NeZero M] (w : Matrix (Fin 2) (Fin M) ℝ) (j₁ : Fin M) :
    lpPrimalObj w (Matrix.of fun i j ↦ if (i = 0 ∧ j = j₁) ∨ (i = 1 ∧ j = 0) then 1 else 0) =
      w 0 j₁ + w 1 0 := by
  rw [lpPrimalObj_def, Fin.sum_univ_two, Finset.sum_eq_single j₁ (fun j _ hj ↦ by simp [hj])
    (by simp), Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hj]) (by simp)]; simp
private lemma ex23_offerOne_val {M : ℕ} [NeZero M] (θHat : Matrix (Fin 2) (Fin (M + 1)) ℝ)
    (cBar : Fin M → ℕ) (hc : ∀ j, cBar j = 1) (j₁ : Fin M) (hj₁ : j₁ ≠ 0)
    (he : ∀ i, θHat i (exitOpt M) = 0) (h0 : ∀ j, θHat 0 (providerOpt j) = 1 / 2)
    (h10 : θHat 1 (providerOpt 0) = 3 / 4) (h1o : ∀ j ≠ 0, θHat 1 (providerOpt j) = 1 / 4) :
    lpPrimalObj (utilityAdvMat θHat) (offerOneMenu θHat cBar) = 5 / 4 := by
  have hd : IsCapDualFeasible (utilityAdvMat θHat) (allMenu 2 M) ![1 / 2, 3 / 4] 0 :=
    isCapDualFeasible_iff.mpr ⟨fun i ↦ by rcases fin2_eq i with rfl | rfl <;> norm_num,
      fun _ ↦ le_rfl, fun i j _ ↦ by
        simp only [utilityAdvMat_apply, utilityAdv_def, he, sub_zero, Pi.zero_apply, add_zero]
        rcases fin2_eq i with rfl | rfl <;>
          [rw [h0 j]; by_cases hj : j = 0 <;> [rw [hj, h10]; rw [h1o j hj]]] <;> norm_num⟩
  have heq : lpPrimalObj (utilityAdvMat θHat) (Matrix.of fun i j ↦
      if (i = 0 ∧ j = j₁) ∨ (i = 1 ∧ j = 0) then 1 else 0) = lpDualObj cBar ![1 / 2, 3 / 4] 0 := by
    rw [ex23Y_primal, lpDualObj_def]; simp [Fin.sum_univ_two, utilityAdv_def, he, h0 j₁, h10]
  rw [lpPrimalObj_offerOneMenu, ← lpDualObj_eq_menuLPVal_of_isCapDualOptimal
    (isCapDualOptimal_of_eq_primal (ex23Y_feas cBar hc j₁ hj₁) hd heq), lpDualObj_def]
  simp [Fin.sum_univ_two]; norm_num
private lemma ex23_minDual_optimal_and_minNorm {M : ℕ} [NeZero M] {ε : ℝ} (hε1 : ε < 1 / 8)
    (θHat θ : Matrix (Fin 2) (Fin (M + 1)) ℝ) (cBar : Fin M → ℕ) (hc : ∀ j, cBar j = 1)
    (δ : Fin 2 → Fin M → ℝ) (hδ : ∀ i j, |δ i j| ≤ ε) (lam : Fin M → ℝ) (m : ℝ) (jStar : Fin M)
    (hjStar : jStar ≠ 0) (hm_Icc : m ∈ Set.Icc (-ε) ε) (hm_ge : ∀ j ≠ 0, δ 0 j ≤ m)
    (hm_eq : δ 0 jStar = m) (hlam0 : lam 0 = max (δ 0 0 - m) 0) (hlam_o : ∀ j ≠ 0, lam j = 0)
    (hw : ∀ i j, utilityAdvMat θ i j = θHat i (providerOpt j) + δ i j)
    (h0 : ∀ j, θHat 0 (providerOpt j) = 1 / 2)
    (h10 : θHat 1 (providerOpt 0) = 3 / 4) (h1o : ∀ j ≠ 0, θHat 1 (providerOpt j) = 1 / 4) :
    (∃ μStar, IsCapDualOptimal (utilityAdvMat θ) cBar (allMenu 2 M) μStar lam) ∧
      ∀ μ' lam', IsCapDualOptimal (utilityAdvMat θ) cBar (allMenu 2 M) μ' lam' →
        ∑ j : Fin M, (lam j) ^ 2 ≤ ∑ j : Fin M, (lam' j) ^ 2 := by
  have hb : ∀ i j, δ i j ∈ Set.Icc (-ε) ε := fun i j ↦ abs_le.mp (hδ i j)
  let μStar : Fin 2 → ℝ := ![1 / 2 + m, 3 / 4 + δ 1 0 - lam 0]
  have hlam0_le : lam 0 ≤ 2 * ε := by
    rw [hlam0]; exact max_le (by linarith [(hb 0 0).2, hm_Icc.1])
      (by linarith [abs_nonneg (δ 0 0), hδ 0 0])
  have hd : IsCapDualFeasible (utilityAdvMat θ) (allMenu 2 M) μStar lam := by
    rw [isCapDualFeasible_iff]; refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i j _ ↦ ?_⟩
    · rcases fin2_eq i with rfl | rfl <;>
        simp only [μStar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
        linarith [hm_Icc.1, (hb 1 0).1, hlam0_le, hε1]
    · by_cases hj : j = 0
      · rw [hj, hlam0]; positivity
      · rw [hlam_o j hj]
    · rw [hw]; rcases fin2_eq i with rfl | rfl <;> by_cases hj : j = 0
      · rw [hj, h0 0, hlam0]; simp only [μStar, Matrix.cons_val_zero]
        linarith [le_max_left (δ 0 0 - m) 0]
      · rw [h0 j, hlam_o j hj, add_zero]; simp only [μStar, Matrix.cons_val_zero]
        linarith [hm_ge j hj]
      · rw [hj, h10]; simp only [μStar, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
      · rw [h1o j hj, hlam_o j hj, add_zero]; simp only [μStar, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]; linarith [(hb 1 j).2, (hb 1 0).1, hlam0_le, hε1]
  let yStar : Matrix (Fin 2) (Fin M) ℝ :=
    Matrix.of fun i j ↦ if (i = 0 ∧ j = jStar) ∨ (i = 1 ∧ j = 0) then 1 else 0
  have hyStar := ex23Y_feas cBar hc jStar hjStar
  have heq : lpPrimalObj (utilityAdvMat θ) yStar = lpDualObj cBar μStar lam := by
    rw [ex23Y_primal, lpDualObj_def, Fin.sum_univ_two,
      Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hlam_o j hj]) (by simp)]
    simp only [hw, h0 jStar, hm_eq, h10, μStar, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hc 0, Nat.cast_one]; ring
  have hopt_base := isCapDualOptimal_of_eq_primal hyStar hd heq
  refine ⟨⟨μStar, hopt_base⟩, fun μ' lam' hopt' ↦ minDual_lam0_sq_le jStar hyStar hopt_base heq
    hopt' (by simp) ?_ hlam_o⟩
  rw [hlam0, hw 0 0, hw 0 jStar, h0 0, h0 jStar, hm_eq]
  rw [show (1 / 2 + δ 0 0) - (1 / 2 + m) = δ 0 0 - m from by ring]
private lemma ex23_sel1_strict {M : ℕ} [NeZero M] {ε : ℝ} (hε1 : ε < 1 / 8) (tie : TieRule 2 M)
    (θHat θ : Matrix (Fin 2) (Fin (M + 1)) ℝ) (δ : Fin 2 → Fin M → ℝ)
    (hδ : ∀ i j, δ i j ∈ Set.Icc (-ε) ε) (hθe : ∀ i, θ i (exitOpt M) = 0)
    (hθp : ∀ i j, θ i (providerOpt j) = θHat i (providerOpt j) + δ i j)
    (h10 : θHat 1 (providerOpt 0) = 3 / 4) (h1o : ∀ j ≠ 0, θHat 1 (providerOpt j) = 1 / 4)
    {X : Matrix (Fin 2) (Fin M) ℝ} {cap : Fin M → ℕ} (hX : X 1 0 = 1) (hc : 0 < cap 0) :
    selectOption tie θ X cap 1 = providerOpt 0 := by
  refine selectOption_eq_of_strict_max tie _ X cap 1
    ((providerOpt_mem_availOptions X cap 1 0).mpr ⟨hX, hc⟩) fun o' _ ho' ↦ ?_
  rcases eq_exitOpt_or_exists_providerOpt o' with rfl | ⟨j, rfl⟩
  · simp only [hθe, hθp, h10]; linarith [(hδ 1 0).1, hε1]
  · rcases eq_or_ne j 0 with rfl | hj
    · exact absurd rfl ho'
    · simp only [hθp, h10, h1o j hj]; linarith [(hδ 1 0).1, (hδ 1 j).2, hε1]
private lemma ex23_offerAll_eval {M : ℕ} [NeZero M] {ε : ℝ} (hε1 : ε < 1 / 8) (tie : TieRule 2 M)
    (θHat θ : Matrix (Fin 2) (Fin (M + 1)) ℝ) (cBar : Fin M → ℕ) (hcBar : ∀ j, cBar j = 1)
    (δ : Fin 2 → Fin M → ℝ) (hδ : ∀ i j, δ i j ∈ Set.Icc (-ε) ε) (hθe : ∀ i, θ i (exitOpt M) = 0)
    (hθp : ∀ i j, θ i (providerOpt j) = θHat i (providerOpt j) + δ i j)
    (h0 : ∀ j, θHat 0 (providerOpt j) = 1 / 2) (h10 : θHat 1 (providerOpt 0) = 3 / 4)
    (h1o : ∀ j ≠ 0, θHat 1 (providerOpt j) = 1 / 4) (m0 m1 : ℝ) (jStar : Fin M)
    (hm0_ge : ∀ j ≠ 0, δ 0 j ≤ m0) (hm0_eq : δ 0 jStar = m0) (hne : δ 0 0 ≠ m0)
    (h_ne0_val : ∀ (i : Fin 2) (cap : Fin M → ℕ), (∀ j ≠ 0, 0 < cap j) →
      selectOption tie θ (allMenu 2 M) cap i ≠ providerOpt 0 →
      θ i (selectOption tie θ (allMenu 2 M) cap i) = if i = 0 then 1 / 2 + m0 else 1 / 4 + m1) :
    expectedWelfareOrder tie θ (allMenu 2 M) cBar (uniformPMF (Equiv.Perm (Fin 2))) =
      (1 / 2 : ℝ) * ((max (δ 0 0) m0 + m0) + (if m0 < δ 0 0 then (1 : ℝ) else 0) * (1 / 4 + m1) +
        (if δ 0 0 < m0 then (1 : ℝ) else 0) * (3 / 4 + δ 1 0) + (7 / 4 + δ 1 0)) := by
  let X := allMenu 2 M; let cap' := decCap cBar (providerOpt 0)
  have h1s : ∀ cap : Fin M → ℕ, 0 < cap 0 → selectOption tie θ X cap 1 = providerOpt 0 :=
    fun cap hc ↦ ex23_sel1_strict hε1 tie θHat θ δ hδ hθe hθp h10 h1o (allMenu_apply 2 M 1 0) hc
  have hc0' : cap' 0 = 0 := by dsimp [cap']; rw [decCap_providerOpt_self, hcBar 0]
  have hcp' : ∀ j : Fin M, j ≠ 0 → 0 < cap' j := fun j hj ↦ by
    dsimp [cap']; rw [decCap_providerOpt_of_ne _ hj.symm, hcBar j]; decide
  have hne_cap' : ∀ i : Fin 2, selectOption tie θ X cap' i ≠ providerOpt 0 := fun i h ↦ by
    have hm := (providerOpt_mem_availOptions X cap' i 0).mp
      (h ▸ selectOption_mem_availOptions tie θ X cap' i); omega
  rw [expectedWelfareOrder_fin2_uniformPMF_steps, h1s cBar (by rw [hcBar 0]; decide),
    h_ne0_val 0 cap' hcp' (hne_cap' 0), ite_eq_left_iff.mpr (by simp), hθp 1 0, h10]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h0ne : selectOption tie θ X cBar 0 ≠ providerOpt 0 := fun h ↦ by
      have hg := le_utility_selectOption tie θ X cBar 0 ((providerOpt_mem_availOptions X cBar 0
        jStar).mpr ⟨allMenu_apply 2 M 0 jStar, by rw [hcBar jStar]; decide⟩)
      rw [h, hθp 0 jStar, hθp 0 0, h0 jStar, h0 0, hm0_eq] at hg; linarith
    have hc0 : 0 < decCap cBar (selectOption tie θ X cBar 0) 0 := by
      rw [decCap_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h0ne, hcBar 0]; decide
    rw [h_ne0_val 0 cBar (fun j _ ↦ by rw [hcBar j]; decide) h0ne, ite_eq_left_iff.mpr (by simp),
      h1s _ hc0, hθp 1 0, h10, max_eq_right hlt.le,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlt.le),
      ite_eq_left_iff.mpr fun h ↦ absurd hlt h]; ring
  · have h0eq : selectOption tie θ X cBar 0 = providerOpt 0 :=
      selectOption_eq_of_strict_max tie θ X cBar 0 ((providerOpt_mem_availOptions X cBar 0 0).mpr
        ⟨allMenu_apply 2 M 0 0, by rw [hcBar 0]; decide⟩) fun o' _ ho' ↦ by
          rcases eq_exitOpt_or_exists_providerOpt o' with rfl | ⟨j, rfl⟩
          · rw [hθe, hθp 0 0, h0 0]; linarith [(hδ 0 0).1, hε1]
          · rcases eq_or_ne j 0 with rfl | hj <;> [exact absurd rfl ho';
              (rw [hθp 0 j, hθp 0 0, h0 j, h0 0]; linarith [hm0_ge j hj])]
    rw [h0eq, h_ne0_val 1 cap' hcp' (hne_cap' 1), ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
      hθp 0 0, h0 0, max_eq_left hgt.le, ite_eq_left_iff.mpr fun h ↦ absurd hgt h,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le)]; ring
private lemma perturbed_common_props {M : ℕ} [NeZero M] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 8)
    (tie : TieRule 2 M) (θHat : Matrix (Fin 2) (Fin (M + 1)) ℝ)
    (θ : (Fin 2 → Fin M → ℝ) → Matrix (Fin 2) (Fin (M + 1)) ℝ)
    (cBar : Fin M → ℕ) (hc : ∀ j, cBar j = 1) (j₁ : Fin M) (hj₁ : j₁ ≠ 0)
    (D : PMF (Equiv.Perm (Fin 2))) (hExitH : ∀ i, θHat i (exitOpt M) = 0)
    (hExit : ∀ δ i, θ δ i (exitOpt M) = 0)
    (hProv : ∀ δ i j, θ δ i (providerOpt j) = θHat i (providerOpt j) + δ i j)
    (h0 : ∀ j, θHat 0 (providerOpt j) = 1 / 2) (h10 : θHat 1 (providerOpt 0) = 3 / 4)
    (h1o : ∀ j ≠ 0, θHat 1 (providerOpt j) = 1 / 4)
    (hIcc : ∀ i (j : Fin M), θHat i (providerOpt j) ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) :
    IsUtilityMatrix θHat ∧ IsProbabilityMeasure (piMat 2 M ε) ∧
      (∀ᵐ δ ∂piMat 2 M ε, θ δ ∈ uncertBall θHat ε) ∧
      (∀ i o, ∫ δ, θ δ i o ∂piMat 2 M ε = θHat i o) ∧
      (∫ δ, expectedWelfareOrder tie (θ δ) (offerOneMenu θHat cBar) cBar D ∂piMat 2 M ε =
        5 / 4) := by
  have := unifM_prob hε0; let μ := piMat 2 M ε; let X := offerOneMenu θHat cBar
  have hsum : ∀ s : Finset (Fin 2 × Fin M),
      Integrable (fun δ : Fin 2 → Fin M → ℝ ↦ ∑ p ∈ s, X p.1 p.2 * δ p.1 p.2) μ ∧
        ∫ δ : Fin 2 → Fin M → ℝ, ∑ p ∈ s, X p.1 p.2 * δ p.1 p.2 ∂μ = 0 := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hps ih =>
        have hp := (integrable_pi_mat_coord hε0 p.1 p.2).const_mul (X p.1 p.2)
        simp_rw [Finset.sum_insert hps]
        exact ⟨hp.add ih.1, by rw [integral_add hp ih.1, ih.2, add_zero, integral_const_mul,
          integral_pi_mat_coord_id hε0 p.1 p.2, mul_zero]⟩
  refine ⟨isUtilityMatrix_iff.mpr fun i o ↦ by
    rcases eq_exitOpt_or_exists_providerOpt o with rfl | ⟨j, rfl⟩ <;>
      [simp [hExitH i]; exact ⟨by linarith [(hIcc i j).1], by linarith [(hIcc i j).2]⟩],
    inferInstance, (ae_pi_mat_Icc ε).mono fun δ hδ ↦ by
      rw [mem_uncertBall_iff, isUtilityMatrix_iff]; refine ⟨fun i o ↦ ?_, fun i o ↦ ?_⟩ <;>
        rcases eq_exitOpt_or_exists_providerOpt o with rfl | ⟨j, rfl⟩
      · simp [hExit δ i]
      · rw [hProv]; exact ⟨by linarith [(hδ i j).1, (hIcc i j).1, hε1],
          by linarith [(hδ i j).2, (hIcc i j).2, hε1]⟩
      · simp [hExit δ i, hExitH i, hε0.le]
      · rw [hProv, add_sub_cancel_left]; exact abs_le.mpr (hδ i j),
    fun i o ↦ by
      rcases eq_exitOpt_or_exists_providerOpt o with rfl | ⟨j, rfl⟩
      · simp [hExit, hExitH i]
      · simp_rw [hProv]; rw [integral_add (integrable_const _) (integrable_pi_mat_coord hε0 i j),
          integral_pi_mat_coord_id hε0 i j, add_zero, integral_const_prob], ?_⟩
  have hpt : ∀ᵐ δ ∂μ, expectedWelfareOrder tie (θ δ) X cBar D =
      lpPrimalObj (utilityAdvMat θHat) X + ∑ p : Fin 2 × Fin M, X p.1 p.2 * δ p.1 p.2 :=
    (ae_pi_mat_Icc ε).mono fun δ hδ ↦ by
      have hsub := expectedWelfareOrder_of_matching_nonneg tie (θ δ)
        (isIntegralCapMatching_offerOneMenu θHat cBar) (fun i j _ ↦ by
          rw [utilityAdv_def, hProv, hExit, sub_zero]; linarith [(hδ i j).1, (hIcc i j).1, hε1]) D
      rw [show ∑ i : Fin 2, θ δ i (exitOpt M) = 0 from by simp [hExit], zero_add] at hsub
      rw [hsub, lpPrimalObj_def, lpPrimalObj_def, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [utilityAdvMat_apply, utilityAdv_def, hProv, hExit, hExitH, sub_zero]; ring
  rw [integral_congr_ae hpt, integral_add (integrable_const _) (hsum Finset.univ).1,
    integral_const_prob, (hsum Finset.univ).2, add_zero,
    ex23_offerOne_val θHat cBar hc j₁ hj₁ hExitH h0 h10 h1o]

/-! ## Section 2: Example 1 (`ex:value-of-choice`) -/

/-- Estimated utility matrix for Example 1 (`N = 1, M = 2`). -/
def exValueChoiceThetaHat : Matrix (Fin 1) (Fin 3) ℝ := ![![1 / 2, 1 / 2, 0]]
theorem exValueChoiceThetaHat_def : exValueChoiceThetaHat = ![![1 / 2, 1 / 2, 0]] := by
  unfold exValueChoiceThetaHat; rfl
/-- Perturbed utility matrix for Example 1 with noise `(δ₁, δ₂)`. -/
def exValueChoiceTheta (δ₁ δ₂ : ℝ) : Matrix (Fin 1) (Fin 3) ℝ :=
  ![![1 / 2 + δ₁, 1 / 2 + δ₂, 0]]
theorem exValueChoiceTheta_def (δ₁ δ₂ : ℝ) :
    exValueChoiceTheta δ₁ δ₂ = ![![1 / 2 + δ₁, 1 / 2 + δ₂, 0]] := by
  unfold exValueChoiceTheta; rfl
@[simp] theorem exValueChoiceTheta_0 (δ₁ δ₂ : ℝ) :
    exValueChoiceTheta δ₁ δ₂ 0 (providerOpt 0) = 1 / 2 + δ₁ := by
  simp [exValueChoiceTheta_def, providerOpt_def]
@[simp] theorem exValueChoiceTheta_1 (δ₁ δ₂ : ℝ) :
    exValueChoiceTheta δ₁ δ₂ 0 (providerOpt 1) = 1 / 2 + δ₂ := by
  simp [exValueChoiceTheta_def, providerOpt_def]
@[simp] theorem exValueChoiceTheta_exit (δ₁ δ₂ : ℝ) :
    exValueChoiceTheta δ₁ δ₂ 0 (exitOpt 2) = 0 := by simp [exValueChoiceTheta_def, exitOpt_def]
private lemma exValueChoiceThetaHat_entries : exValueChoiceThetaHat 0 (providerOpt 0) = 1 / 2 ∧
    exValueChoiceThetaHat 0 (providerOpt 1) = 1 / 2 ∧ exValueChoiceThetaHat 0 (exitOpt 2) = 0 := by
  simp [exValueChoiceThetaHat_def, providerOpt_def, exitOpt_def]
private lemma exValueChoice_offerOne_pt {ε : ℝ} (hε1 : ε ≤ 1 / 2)
    (tie : TieRule 1 2) (D : PMF (Equiv.Perm (Fin 1))) :
    let XOne := offerOneMenu exValueChoiceThetaHat ![1, 1]
    ∀ z : ℝ × ℝ, z.1 ∈ Set.Icc (-ε) ε ∧ z.2 ∈ Set.Icc (-ε) ε →
      expectedWelfareOrder tie (exValueChoiceTheta z.1 z.2) XOne ![1, 1] D =
        1 / 2 + (XOne 0 0 * z.1 + XOne 0 1 * z.2) := by
  intro XOne; obtain ⟨hh0, hh1, hhe⟩ := exValueChoiceThetaHat_entries
  have hXOne := isIntegralCapMatching_offerOneMenu exValueChoiceThetaHat ![1, 1]
  have hopt := isCapLPOptimal_iff.mp (isCapLPOptimal_offerOneMenu exValueChoiceThetaHat ![1, 1])
  let Y : Matrix (Fin 1) (Fin 2) ℝ := ![![1, 0]]
  have hobj : lpPrimalObj (utilityAdvMat exValueChoiceThetaHat) Y = 1 / 2 ∧
      lpPrimalObj (utilityAdvMat exValueChoiceThetaHat) XOne = (1 / 2) * (XOne 0 0 + XOne 0 1) := by
    rw [lpPrimalObj_def, lpPrimalObj_def, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_two,
      Fin.sum_univ_two, utilityAdvMat_apply, utilityAdvMat_apply, utilityAdv_def, utilityAdv_def,
      hh0, hh1, hhe]; exact ⟨by simp [Y], by ring⟩
  have hX_sum : XOne 0 0 + XOne 0 1 = 1 := by
    have hge : 1 / 2 ≤ (1 / 2) * (XOne 0 0 + XOne 0 1) := by
      rw [← hobj.2, ← hobj.1]; exact hopt.2 Y (isCapLPFeasible_allMenu
        (fun i j ↦ by fin_cases i; rcases fin2_eq j with rfl | rfl <;> norm_num [Y])
        (fun i ↦ by fin_cases i; simp [Fin.sum_univ_two, Y])
        (fun j ↦ by rcases fin2_eq j with rfl | rfl <;> simp [Y]))
    have hle : XOne 0 0 + XOne 0 1 ≤ 1 := by simpa [Fin.sum_univ_two] using hopt.1.row_sum_le 0
    linarith
  intro z hz
  have hsub := expectedWelfareOrder_of_matching_nonneg tie (exValueChoiceTheta z.1 z.2) hXOne
    (fun i j _ ↦ by
      rw [Subsingleton.elim i 0]; rcases fin2_eq j with rfl | rfl <;>
        [rw [utilityAdv_def, exValueChoiceTheta_0, exValueChoiceTheta_exit];
          rw [utilityAdv_def, exValueChoiceTheta_1, exValueChoiceTheta_exit]] <;>
        linarith [hz.1.1, hz.2.1, hε1]) D
  simp only [Fin.sum_univ_one, lpPrimalObj_def, Fin.sum_univ_two, utilityAdvMat_apply,
    utilityAdv_def, exValueChoiceTheta_0, exValueChoiceTheta_1, exValueChoiceTheta_exit, sub_zero,
    zero_add] at hsub
  dsimp only [XOne] at hsub ⊢; linarith
private lemma exValueChoice_offerAll_pt {ε : ℝ} (hε1 : ε ≤ 1 / 2) (tie : TieRule 1 2)
    (D : PMF (Equiv.Perm (Fin 1))) (z : ℝ × ℝ)
    (hz : z.1 ∈ Set.Icc (-ε) ε ∧ z.2 ∈ Set.Icc (-ε) ε) :
    expectedWelfareOrder tie (exValueChoiceTheta z.1 z.2) (allMenu 1 2) ![1, 1] D =
      1 / 2 + max z.1 z.2 := by
  have hreal : ∀ σ : Equiv.Perm (Fin 1),
      realizedWelfare tie (exValueChoiceTheta z.1 z.2) (allMenu 1 2) ![1, 1] σ =
        1 / 2 + max z.1 z.2 := fun σ ↦ by
    have hperm : permList σ = [0] := by
      rw [permList_def]; change [σ 0] = [0]; rw [Subsingleton.elim (σ 0) 0]
    rw [realizedWelfare_def, Fin.sum_univ_one, finalChoice_def, hperm, runList_def,
      List.foldl_cons, List.foldl_nil]; simp only [stepSeq_choice, Function.update_self]
    rw [selectOption_utility_eq_max_two tie (exValueChoiceTheta z.1 z.2) (allMenu 1 2) ![1, 1] 0
      (j₁ := 0) (j₂ := 1) (by rw [providerOpt_mem_availOptions]; exact ⟨allMenu_apply _ _ _ _,
        by decide⟩) (by rw [providerOpt_mem_availOptions]; exact ⟨allMenu_apply _ _ _ _, by decide⟩)
      (by simp only [exValueChoiceTheta_exit, exValueChoiceTheta_0, exValueChoiceTheta_1]
          exact le_trans (by linarith [hz.1.1, hε1]) (le_max_left _ _)) (fun j _ _ ↦ fin2_eq j),
      exValueChoiceTheta_0, exValueChoiceTheta_1, add_max_eq]
  rw [expectedWelfareOrder_def]; simp_rw [hreal, ← Finset.sum_mul, sum_pmf_toReal_eq_one, one_mul]
/-- **Example 1 (`ex:value-of-choice`)**: With $N = 1$, $M = 2$, $k = 2$, unit capacities, and
i.i.d.\ uniform noise on $[-\varepsilon, \varepsilon]$, Offer-One achieves expected welfare $1/2$
while Offer-All achieves $1/2 + \varepsilon / 3$. -/
theorem ex_value_of_choice {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (tie : TieRule 1 2) (D : PMF (Equiv.Perm (Fin 1))) :
    let ν := TauCeti.Probability.uniformMeasure (-ε) ε
    let μ := ν.prod ν
    IsUtilityMatrix exValueChoiceThetaHat ∧ IsProbabilityMeasure μ ∧
      (∀ᵐ z ∂μ, exValueChoiceTheta z.1 z.2 ∈ uncertBall exValueChoiceThetaHat ε) ∧
      (∀ j, ∫ z, exValueChoiceTheta z.1 z.2 0 j ∂μ = exValueChoiceThetaHat 0 j) ∧
      (∫ z, expectedWelfareOrder tie (exValueChoiceTheta z.1 z.2)
          (offerOneMenu exValueChoiceThetaHat ![1, 1]) ![1, 1] D ∂μ = 1 / 2) ∧
      (∫ z, expectedWelfareOrder tie (exValueChoiceTheta z.1 z.2)
          (allMenu 1 2) ![1, 1] D ∂μ = 1 / 2 + ε / 3) := by
  intro ν μ; have := unifM_prob hε0; have hae_μ := ae_prod2_Icc hε0
  have hx1 := integrable_prod2_bound hε0 continuous_fst.measurable (B := ε) fun _ h _ ↦
    abs_le.mpr h
  have hx2 := integrable_prod2_bound hε0 continuous_snd.measurable (B := ε) fun _ _ h ↦
    abs_le.mpr h
  have h_x1 : ∫ z : ℝ × ℝ, z.1 ∂μ = 0 := by rw [integral_prod _ hx1]; simp [integral_id_unif hε0]
  have h_x2 : ∫ z : ℝ × ℝ, z.2 ∂μ = 0 := by rw [integral_prod _ hx2]; simp [integral_id_unif hε0]
  obtain ⟨hh0, hh1, hhe⟩ := exValueChoiceThetaHat_entries
  refine ⟨isUtilityMatrix_iff.mpr fun i j ↦ by
    fin_cases i; fin_cases j <;> norm_num [exValueChoiceThetaHat_def],
    inferInstance, hae_μ.mono fun z hz ↦ ?_, fun o ↦ ?_, ?_, ?_⟩
  · rw [mem_uncertBall_iff, isUtilityMatrix_iff]; refine ⟨fun i o ↦ ?_, fun i o ↦ ?_⟩ <;>
      rw [Subsingleton.elim i 0] <;> rcases eq_exitOpt_or_exists_providerOpt o with rfl | ⟨j, rfl⟩
    · simp
    · rcases fin2_eq j with rfl | rfl <;> [rw [exValueChoiceTheta_0]; rw [exValueChoiceTheta_1]] <;>
        exact ⟨by linarith [hz.1.1, hz.2.1, hε1], by linarith [hz.1.2, hz.2.2, hε1]⟩
    · simp [hhe, hε0.le]
    · rcases fin2_eq j with rfl | rfl
      · rw [exValueChoiceTheta_0, hh0, add_sub_cancel_left]; exact abs_le.mpr hz.1
      · rw [exValueChoiceTheta_1, hh1, add_sub_cancel_left]; exact abs_le.mpr hz.2
  · rcases eq_exitOpt_or_exists_providerOpt o with rfl | ⟨j, rfl⟩
    · simp [hhe]
    · rcases fin2_eq j with rfl | rfl <;>
        [simp_rw [exValueChoiceTheta_0]; simp_rw [exValueChoiceTheta_1]] <;>
        [rw [integral_add (integrable_const _) hx1, integral_const_prob, h_x1, add_zero, hh0];
          rw [integral_add (integrable_const _) hx2, integral_const_prob, h_x2, add_zero, hh1]]
  · let XOne := offerOneMenu exValueChoiceThetaHat ![1, 1]
    have ht12 : Integrable (fun z : ℝ × ℝ ↦ XOne 0 0 * z.1 + XOne 0 1 * z.2) μ :=
      (hx1.const_mul (XOne 0 0)).add (hx2.const_mul (XOne 0 1))
    rw [integral_congr_ae (hae_μ.mono (exValueChoice_offerOne_pt hε1 tie D)),
      integral_add (integrable_const _) ht12, integral_add (hx1.const_mul _) (hx2.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_prob, h_x1, h_x2]; ring
  · rw [integral_congr_ae (hae_μ.mono (exValueChoice_offerAll_pt hε1 tie D)),
      integral_add (integrable_const _) (integrable_max_prod_unif hε0), integral_const_prob,
      integral_max_prod_unif hε0]

/-! ## Section 3: Example 2 (`ex:sam-choice`) -/

/-- Estimated utility matrix for Example 2 (`N = 2, M = 3`). -/
def exSamChoiceThetaHat : Matrix (Fin 2) (Fin 4) ℝ :=
  ![![1 / 2, 1 / 2, 1 / 2, 0], ![3 / 4, 1 / 4, 1 / 4, 0]]
theorem exSamChoiceThetaHat_def :
    exSamChoiceThetaHat = ![![1 / 2, 1 / 2, 1 / 2, 0], ![3 / 4, 1 / 4, 1 / 4, 0]] := by
  unfold exSamChoiceThetaHat; rfl
/-- Perturbed utility matrix for Example 2 with noise `δ : Fin 2 → Fin 3 → ℝ`. -/
def exSamChoiceTheta (δ : Fin 2 → Fin 3 → ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun i o ↦ match optToOption o with
    | none => 0 | some j => exSamChoiceThetaHat i (providerOpt j) + δ i j
theorem exSamChoiceTheta_def (δ : Fin 2 → Fin 3 → ℝ) :
    exSamChoiceTheta δ = Matrix.of fun i o ↦ match optToOption o with
      | none => 0 | some j => exSamChoiceThetaHat i (providerOpt j) + δ i j := by
  unfold exSamChoiceTheta; rfl
@[simp] theorem exSamChoiceTheta_providerOpt (δ : Fin 2 → Fin 3 → ℝ) (i : Fin 2) (j : Fin 3) :
    exSamChoiceTheta δ i (providerOpt j) = exSamChoiceThetaHat i (providerOpt j) + δ i j := by
  unfold exSamChoiceTheta; simp
@[simp] theorem exSamChoiceTheta_exitOpt (δ : Fin 2 → Fin 3 → ℝ) (i : Fin 2) :
    exSamChoiceTheta δ i (exitOpt 3) = 0 := by unfold exSamChoiceTheta; simp
/-- Minimum-norm LP dual shadow-price vector for Example 2 under noise `δ`. -/
def exSamChoiceMinDual (δ : Fin 2 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![max (δ 0 0 - max (δ 0 1) (δ 0 2)) 0, 0, 0]
theorem exSamChoiceMinDual_def (δ : Fin 2 → Fin 3 → ℝ) :
    exSamChoiceMinDual δ = ![max (δ 0 0 - max (δ 0 1) (δ 0 2)) 0, 0, 0] := by
  unfold exSamChoiceMinDual; rfl
private lemma exSamChoiceThetaHat_entries :
    exSamChoiceThetaHat 0 (providerOpt 0) = 1 / 2 ∧ exSamChoiceThetaHat 0 (providerOpt 1) = 1 / 2 ∧
      exSamChoiceThetaHat 0 (providerOpt 2) = 1 / 2 ∧
      exSamChoiceThetaHat 1 (providerOpt 0) = 3 / 4 ∧
      exSamChoiceThetaHat 1 (providerOpt 1) = 1 / 4 ∧
      exSamChoiceThetaHat 1 (providerOpt 2) = 1 / 4 ∧
      (∀ i : Fin 2, exSamChoiceThetaHat i (exitOpt 3) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun i ↦ ?_⟩ <;> first
    | (simp [exSamChoiceThetaHat_def, providerOpt_def]; done)
    | (rcases fin2_eq i with rfl | rfl <;> simp [exSamChoiceThetaHat_def, exitOpt_def])
private lemma exSamChoiceThetaHat_mem_Icc (i : Fin 2) (j : Fin 3) :
    exSamChoiceThetaHat i (providerOpt j) ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
  obtain ⟨h00, h01, h02, h10, h11, h12, _⟩ := exSamChoiceThetaHat_entries
  rcases fin2_eq i with rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
    simp only [h00, h01, h02, h10, h11, h12, Set.mem_Icc] <;> norm_num
private abbrev exSamChoicePop (ε : ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  ![![1 / 2 - ε / 6, 1 / 2, 1 / 2], ![3 / 4 - ε / 6, 1 / 4, 1 / 4]]
private lemma exSamChoice_samRank_top0 {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε < 1 / 8)
    (tieP : Fin 2 → Equiv.Perm (Fin 3)) :
    samRank (exSamChoicePop ε) tieP 0 1 < 2 ∧ samRank (exSamChoicePop ε) tieP 0 2 < 2 := by
  classical
  constructor
  · refine (samRank_le_card_ge (exSamChoicePop ε) tieP 0 1).trans_lt ?_
    have hsub : (Finset.univ.filter fun ℓ : Fin 3 ↦ ℓ ≠ 1 ∧ 0 < exSamChoicePop ε 0 ℓ ∧
        exSamChoicePop ε 0 1 ≤ exSamChoicePop ε 0 ℓ) ⊆ {2} := by
      intro ℓ hℓ
      have h := (Finset.mem_filter.mp hℓ).2
      rcases fin3_eq ℓ with rfl | rfl | rfl
      · norm_num at h; linarith
      · exact absurd rfl h.1
      · exact Finset.mem_singleton_self _
    exact (Finset.card_le_card hsub).trans_lt (by decide)
  · refine (samRank_le_card_ge (exSamChoicePop ε) tieP 0 2).trans_lt ?_
    have hsub : (Finset.univ.filter fun ℓ : Fin 3 ↦ ℓ ≠ 2 ∧ 0 < exSamChoicePop ε 0 ℓ ∧
        exSamChoicePop ε 0 2 ≤ exSamChoicePop ε 0 ℓ) ⊆ {1} := by
      intro ℓ hℓ
      have h := (Finset.mem_filter.mp hℓ).2
      rcases fin3_eq ℓ with rfl | rfl | rfl
      · norm_num at h; linarith
      · exact Finset.mem_singleton_self _
      · exact absurd rfl h.1
    exact (Finset.card_le_card hsub).trans_lt (by decide)
private lemma exSamChoice_samMenu_row0 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 8)
    (tieP : Fin 2 → Equiv.Perm (Fin 3)) : samMenu (exSamChoicePop ε) 2 tieP 0 0 = 0 ∧
      samMenu (exSamChoicePop ε) 2 tieP 0 1 = 1 ∧ samMenu (exSamChoicePop ε) 2 tieP 0 2 = 1 := by
  obtain ⟨hr1, hr2⟩ := exSamChoice_samRank_top0 hε0 hε1 tieP
  have h1 : samMenu (exSamChoicePop ε) 2 tieP 0 1 = 1 := by
    rw [samMenu_apply, ite_eq_left_iff]; exact fun h ↦ absurd ⟨by norm_num, hr1⟩ h
  have h2 : samMenu (exSamChoicePop ε) 2 tieP 0 2 = 1 := by
    rw [samMenu_apply, ite_eq_left_iff]; exact fun h ↦ absurd ⟨by norm_num, hr2⟩ h
  have hfeas := (isFeasibleMenu_iff.mp (isFeasibleMenu_samMenu (exSamChoicePop ε) 2 tieP)).2 0
  rw [menuSize_def, Fin.sum_univ_three, h1, h2] at hfeas
  rcases (isBinaryMenu_iff.mp (isBinaryMenu_samMenu (exSamChoicePop ε) 2 tieP)) 0 0 with h0 | h0
  · exact ⟨h0, h1, h2⟩
  · exfalso; rw [h0] at hfeas; norm_num at hfeas
private lemma exSamChoice_samMenu_char {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 8)
    (tieP : Fin 2 → Equiv.Perm (Fin 3)) : samMenu (exSamChoicePop ε) 2 tieP 0 0 = 0 ∧
      samMenu (exSamChoicePop ε) 2 tieP 0 1 = 1 ∧ samMenu (exSamChoicePop ε) 2 tieP 0 2 = 1 ∧
      samMenu (exSamChoicePop ε) 2 tieP 1 0 = 1 := by
  obtain ⟨h0, h1, h2⟩ := exSamChoice_samMenu_row0 hε0 hε1 tieP
  refine ⟨h0, h1, h2, samMenu_top_mem tieP (by decide) (by norm_num; linarith) ?_⟩
  refine (samDesignated_eq_of_strict_max (exSamChoicePop ε) tieP 1 fun ℓ hℓ ↦ ?_).symm
  rcases fin3_eq ℓ with rfl | rfl | rfl <;>
    [exact absurd rfl hℓ; (norm_num; linarith); (norm_num; linarith)]
private lemma exSamChoice_max12_of_ne0 {ε : ℝ} (hε1 : ε < 1 / 8) (tie : TieRule 2 3)
    (δ : Fin 2 → Fin 3 → ℝ) (hδ : ∀ i j, δ i j ∈ Set.Icc (-ε) ε)
    {X : Matrix (Fin 2) (Fin 3) ℝ} {cap : Fin 3 → ℕ} {i : Fin 2}
    (h1 : providerOpt 1 ∈ availOptions X cap i) (h2 : providerOpt 2 ∈ availOptions X cap i)
    (hne0 : selectOption tie (exSamChoiceTheta δ) X cap i ≠ providerOpt 0) :
    exSamChoiceTheta δ i (selectOption tie (exSamChoiceTheta δ) X cap i) =
      exSamChoiceThetaHat i (providerOpt 1) + max (δ i 1) (δ i 2) := by
  obtain ⟨_, h01, h02, _, h11, h12, _⟩ := exSamChoiceThetaHat_entries
  have hm := selectOption_utility_eq_max_two tie (exSamChoiceTheta δ) X cap i h1 h2 (by
    rcases fin2_eq i with rfl | rfl <;>
      simp only [exSamChoiceTheta_exitOpt, exSamChoiceTheta_providerOpt, h01, h02, h11, h12] <;>
      exact le_trans (by linarith [(hδ 0 1).1, (hδ 1 1).1, hε1]) (le_max_left _ _))
    fun j _ hj ↦ by
      rcases fin3_eq j with rfl | rfl | rfl <;>
        [exact absurd hj hne0; exact Or.inl rfl; exact Or.inr rfl]
  rcases fin2_eq i with rfl | rfl <;>
    simp only [exSamChoiceTheta_providerOpt, h01, h02, h11, h12, add_max_eq] at hm ⊢ <;> exact hm
private lemma exSamChoice_sam_pt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 8) (tie : TieRule 2 3)
    (tieP : Fin 2 → Equiv.Perm (Fin 3)) (δ : Fin 2 → Fin 3 → ℝ)
    (hδ : ∀ i j, δ i j ∈ Set.Icc (-ε) ε) : expectedWelfareOrder tie (exSamChoiceTheta δ)
      (samMenu (exSamChoicePop ε) 2 tieP) ![1, 1, 1] (uniformPMF (Equiv.Perm (Fin 2))) =
      5 / 4 + max (δ 0 1) (δ 0 2) + δ 1 0 := by
  obtain ⟨_, h01, _, h10, h11, h12, _⟩ := exSamChoiceThetaHat_entries
  obtain ⟨hX00, hX01, hX02, hX10⟩ := exSamChoice_samMenu_char hε0 hε1 tieP
  let XSAM := samMenu (exSamChoicePop ε) 2 tieP
  have h1s : ∀ cap : Fin 3 → ℕ, 0 < cap 0 →
      selectOption tie (exSamChoiceTheta δ) XSAM cap 1 = providerOpt 0 := fun cap hc ↦
    ex23_sel1_strict hε1 tie exSamChoiceThetaHat (exSamChoiceTheta δ) δ hδ
      (exSamChoiceTheta_exitOpt δ) (exSamChoiceTheta_providerOpt δ) h10 (fun j hj ↦ by
        rcases fin3_eq j with rfl | rfl | rfl <;> [exact absurd rfl hj; exact h11; exact h12])
      hX10 hc
  have hne0 : ∀ cap : Fin 3 → ℕ, selectOption tie (exSamChoiceTheta δ) XSAM cap 0 ≠ providerOpt 0 :=
    fun cap heq ↦ by
      have hm := (providerOpt_mem_availOptions XSAM cap 0 0).mp
        (heq ▸ selectOption_mem_availOptions tie (exSamChoiceTheta δ) XSAM cap 0)
      linarith [hm.1, hX00]
  have av := fun (cap : Fin 3 → ℕ) j (hX : XSAM 0 j = 1) (hc : 0 < cap j) ↦
    (providerOpt_mem_availOptions XSAM cap 0 j).mpr ⟨hX, hc⟩
  have h1p : ∀ j : Fin 3, j ≠ 0 → 0 < decCap ![1, 1, 1] (providerOpt 0) j := fun j hj ↦ by
    rw [decCap_providerOpt_of_ne _ hj.symm]; fin_cases j <;> decide
  rw [expectedWelfareOrder_fin2_uniformPMF_steps, exSamChoice_max12_of_ne0 hε1 tie δ hδ
    (av _ 1 hX01 (by decide)) (av _ 2 hX02 (by decide)) (hne0 _),
    h1s _ (by rw [decCap_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (hne0 _)]; decide),
    h1s ![1, 1, 1] (by decide), exSamChoiceTheta_providerOpt, exSamChoice_max12_of_ne0 hε1 tie δ hδ
    (av _ 1 hX01 (h1p 1 (by decide))) (av _ 2 hX02 (h1p 2 (by decide))) (hne0 _), h01, h10]; ring
private lemma exSamChoice_offerAll_pt {ε : ℝ} (hε1 : ε < 1 / 8) (tie : TieRule 2 3)
    (δ : Fin 2 → Fin 3 → ℝ) (hδ : ∀ i j, δ i j ∈ Set.Icc (-ε) ε)
    (hne : δ 0 0 ≠ max (δ 0 1) (δ 0 2)) :
    expectedWelfareOrder tie (exSamChoiceTheta δ) (allMenu 2 3) ![1, 1, 1]
        (uniformPMF (Equiv.Perm (Fin 2))) =
      (1 / 2 : ℝ) * ((max (δ 0 0) (max (δ 0 1) (δ 0 2)) + max (δ 0 1) (δ 0 2)) +
          (if max (δ 0 1) (δ 0 2) < δ 0 0 then (1 : ℝ) else 0) * (1 / 4 + max (δ 1 1) (δ 1 2)) +
          (if δ 0 0 < max (δ 0 1) (δ 0 2) then (1 : ℝ) else 0) * (3 / 4 + δ 1 0) +
          (7 / 4 + δ 1 0)) := by
  obtain ⟨h00, h01, h02, h10, h11, h12, _⟩ := exSamChoiceThetaHat_entries
  refine ex23_offerAll_eval hε1 tie exSamChoiceThetaHat (exSamChoiceTheta δ) ![1, 1, 1]
    (fun j ↦ by fin_cases j <;> rfl) δ hδ (exSamChoiceTheta_exitOpt δ)
    (exSamChoiceTheta_providerOpt δ)
    (fun j ↦ by rcases fin3_eq j with rfl | rfl | rfl <;> simp [h00, h01, h02]) h10
    (fun j hj ↦ by
      rcases fin3_eq j with rfl | rfl | rfl <;> [exact absurd rfl hj; exact h11; exact h12])
    (max (δ 0 1) (δ 0 2)) (max (δ 1 1) (δ 1 2)) (if δ 0 2 ≤ δ 0 1 then 1 else 2)
    (fun j hj ↦ by
      rcases fin3_eq j with rfl | rfl | rfl <;>
        [exact absurd rfl hj; exact le_max_left _ _; exact le_max_right _ _])
    (by split_ifs with h <;> symm <;> [exact max_eq_left h; exact max_eq_right (le_of_not_ge h)])
    hne fun i cap hcp hni ↦ by
      rw [exSamChoice_max12_of_ne0 hε1 tie δ hδ
        ((providerOpt_mem_availOptions _ cap i 1).mpr ⟨allMenu_apply 2 3 i 1, hcp 1 (by decide)⟩)
        ((providerOpt_mem_availOptions _ cap i 2).mpr ⟨allMenu_apply 2 3 i 2, hcp 2 (by decide)⟩)
        hni]
      rcases fin2_eq i with rfl | rfl <;> simp [h01, h11]
private lemma exSamChoice_max12_row {ε : ℝ} (hε0 : 0 < ε) :
    ∫ r : Fin 3 → ℝ, max (r 1) (r 2) ∂piRow 3 ε = ε / 3 := by
  have := unifM_prob hε0
  linarith [integral_fin3_of_inner hε0 (fun _ y z ↦ max y z) (by fun_prop) (B := ε)
    (fun z _ hz1 hz2 ↦ abs_le.mpr ⟨le_max_of_le_left hz1.1, max_le hz1.2 hz2.2⟩) 0 1 0
    fun _ _ _ ↦ by simp]
private lemma exSamChoice_offerAll_integral {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 8)
    (tie : TieRule 2 3) :
    ∫ δ, expectedWelfareOrder tie (exSamChoiceTheta δ) (allMenu 2 3) ![1, 1, 1]
        (uniformPMF (Equiv.Perm (Fin 2))) ∂piMat 2 3 ε = 7 / 6 + 17 / 36 * ε := by
  have := unifM_prob hε0
  have hae_row : ∀ᵐ r : Fin 3 → ℝ ∂piRow 3 ε, r 0 ≠ max (r 1) (r 2) := Filter.Eventually.mono
    ((TauCeti.measurePreserving_finThreeArrow (unifM ε)).quasiMeasurePreserving.tendsto_ae
      (ae_fst_ne_of_measurable hε0 (μ2 := (unifM ε).prod (unifM ε))
        (f := fun p : ℝ × ℝ ↦ max p.1 p.2) (by fun_prop)))
    fun r h ↦ by simpa [TauCeti.finThreeArrow_apply] using h
  have hae_ne : ∀ᵐ δ : Fin 2 → Fin 3 → ℝ ∂piMat 2 3 ε, δ 0 0 ≠ max (δ 0 1) (δ 0 2) :=
    (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin 2 ↦ piRow 3 ε) 0).tendsto_ae hae_row
  rw [integral_offerAll_fin2_pattern hε0 hε1 _ (fun r : Fin 3 → ℝ ↦ max (r 1) (r 2))
    ((measurable_pi_apply 1).max (measurable_pi_apply 2))
    (fun r hr ↦ abs_le.mpr ⟨le_max_of_le_left (hr 1).1, max_le (hr 1).2 (hr 2).2⟩)
    (ε / 3) (ε / 2) (1 / 3) (2 / 3) (exSamChoice_max12_row hε0)
    (by rw [integral_fin3_of_inner hε0 (fun x y z ↦ max x (max y z)) (by fun_prop) (B := ε)
          (fun _ hz1 hz21 hz22 ↦ abs_le.mpr ⟨le_max_of_le_left hz1.1,
            max_le hz1.2 (max_le hz21.2 hz22.2)⟩) (1 / (4 * ε)) (1 / 2) (ε / 4) fun p h1 h2 ↦ by
            simp_rw [max_comm _ (max p.1 p.2)]
            rw [integral_max_const_unif hε0 ⟨le_max_of_le_left h1.1, max_le h1.2 h2.2⟩]
            field_simp; ring]; field_simp; ring)
    (by rw [integral_fin3_of_inner hε0 (fun x y z ↦ if max y z < x then 1 else 0)
          (.ite (measurableSet_lt (continuous_snd.fst.max continuous_snd.snd).measurable
            measurable_fst) measurable_const measurable_const) (B := 1)
          (fun _ _ _ _ ↦ by split_ifs <;> norm_num) 0 (-1 / (2 * ε)) (1 / 2) fun p h1 h2 ↦ by
            rw [integral_Ioi_ind_unif hε0 ⟨le_max_of_le_left h1.1, max_le h1.2 h2.2⟩]
            field_simp; ring]; field_simp; ring)
    (by rw [integral_fin3_of_inner hε0 (fun x y z ↦ if x < max y z then 1 else 0)
          (.ite (measurableSet_lt measurable_fst
            (continuous_snd.fst.max continuous_snd.snd).measurable) measurable_const
            measurable_const) (B := 1) (fun _ _ _ _ ↦ by split_ifs <;> norm_num) 0 (1 / (2 * ε))
          (1 / 2) fun p h1 h2 ↦ by
            rw [integral_Iio_ind_unif hε0 ⟨le_max_of_le_left h1.1, max_le h1.2 h2.2⟩]
            field_simp; ring]; field_simp; ring)
    ((Filter.Eventually.and (ae_pi_mat_Icc (N := 2) (M := 3) ε) hae_ne).mono fun δ ⟨hδ, hne⟩ ↦
      exSamChoice_offerAll_pt hε1 tie δ hδ hne)]; ring
/-- **Example 2 (`ex:sam-choice`)**: With $N = 2$, $M = 3$, $k = 2$, unit capacities, uniform
arrival order, and $0 < \varepsilon < 1/8$, SAM offers providers `{1, 2}` to patient `0` and `0` to
patient `1`, achieving expected welfare $5/4 + \varepsilon/3$, strictly beating Offer-One ($5/4$)
and Offer-All ($7/6 + 17\varepsilon/36$). -/
theorem ex_sam_choice {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 8) (tie : TieRule 2 3) :
    let cBar : Fin 3 → ℕ := ![1, 1, 1]
    let D := uniformPMF (Equiv.Perm (Fin 2))
    let ν := TauCeti.Probability.uniformMeasure (-ε) ε
    let μ := Measure.pi (fun _ : Fin 2 ↦ Measure.pi (fun _ : Fin 3 ↦ ν))
    let lamBar : Fin 3 → ℝ := ![ε / 6, 0, 0]
    let mPop : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ ∫ δ, max (utilityAdv (exSamChoiceTheta δ) i j - lamBar j) 0 ∂μ
    IsUtilityMatrix exSamChoiceThetaHat ∧ IsProbabilityMeasure μ ∧
      (∀ᵐ δ ∂μ, exSamChoiceTheta δ ∈ uncertBall exSamChoiceThetaHat ε) ∧
      (∀ i o, ∫ δ, exSamChoiceTheta δ i o ∂μ = exSamChoiceThetaHat i o) ∧
      (∫ δ, expectedWelfareOrder tie (exSamChoiceTheta δ)
          (offerOneMenu exSamChoiceThetaHat cBar) cBar D ∂μ = 5 / 4) ∧
      (∀ δ, (∀ i j, |δ i j| ≤ ε) →
        (∃ μStar, IsCapDualOptimal (utilityAdvMat (exSamChoiceTheta δ)) cBar (allMenu 2 3)
          μStar (exSamChoiceMinDual δ)) ∧
        ∀ μ' lam', IsCapDualOptimal (utilityAdvMat (exSamChoiceTheta δ)) cBar (allMenu 2 3)
          μ' lam' → ∑ j : Fin 3, (exSamChoiceMinDual δ j) ^ 2 ≤ ∑ j : Fin 3, (lam' j) ^ 2) ∧
      ((∫ δ, exSamChoiceMinDual δ 0 ∂μ = ε / 6) ∧
        (∫ δ, exSamChoiceMinDual δ 1 ∂μ = 0) ∧ (∫ δ, exSamChoiceMinDual δ 2 ∂μ = 0)) ∧
      (mPop = ![![1 / 2 - ε / 6, 1 / 2, 1 / 2], ![3 / 4 - ε / 6, 1 / 4, 1 / 4]]) ∧
      (∀ tieP : Fin 2 → Equiv.Perm (Fin 3),
        samMenu mPop 2 tieP 0 0 = 0 ∧ samMenu mPop 2 tieP 0 1 = 1 ∧
          samMenu mPop 2 tieP 0 2 = 1 ∧ samMenu mPop 2 tieP 1 0 = 1 ∧
          ∫ δ, expectedWelfareOrder tie (exSamChoiceTheta δ)
            (samMenu mPop 2 tieP) cBar D ∂μ = 5 / 4 + ε / 3) ∧
      ((∫ δ, expectedWelfareOrder tie (exSamChoiceTheta δ) (allMenu 2 3) cBar D ∂μ =
          7 / 6 + 17 / 36 * ε) ∧
        5 / 4 < 5 / 4 + ε / 3 ∧ 7 / 6 + 17 / 36 * ε < 5 / 4 + ε / 3) := by
  intro cBar D ν μ lamBar mPop; have := unifM_prob hε0
  obtain ⟨hh00, hh01, hh02, hh10, hh11, hh12, hhe⟩ := exSamChoiceThetaHat_entries
  have h0 : ∀ j, exSamChoiceThetaHat 0 (providerOpt j) = 1 / 2 := fun j ↦ by
    rcases fin3_eq j with rfl | rfl | rfl <;> simp [hh00, hh01, hh02]
  have h1o : ∀ j ≠ 0, exSamChoiceThetaHat 1 (providerOpt j) = 1 / 4 := fun j hj ↦ by
    rcases fin3_eq j with rfl | rfl | rfl <;> [exact absurd rfl hj; exact hh11; exact hh12]
  obtain ⟨hhat, hprob, hball, hmean, hone⟩ := perturbed_common_props hε0 hε1 tie exSamChoiceThetaHat
    exSamChoiceTheta cBar (fun j ↦ by fin_cases j <;> rfl) 1 (by decide) D hhe
    exSamChoiceTheta_exitOpt exSamChoiceTheta_providerOpt h0 hh10 h1o exSamChoiceThetaHat_mem_Icc
  have hmPop_eq : mPop = exSamChoicePop ε := by
    dsimp only [mPop]; rw [perturbed_posPart_mPop (M := 3) hε0 exSamChoiceThetaHat exSamChoiceTheta
      lamBar exSamChoiceTheta_exitOpt exSamChoiceTheta_providerOpt fun i j ↦ by
        have hI := exSamChoiceThetaHat_mem_Icc i j
        rcases fin3_eq j with rfl | rfl | rfl <;> simp [lamBar] <;> linarith [hI.1]]
    ext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
      simp [hh00, hh01, hh02, hh10, hh11, hh12, lamBar]
  refine ⟨hhat, hprob, hball, hmean, hone, fun δ hδ ↦ ?_, ⟨?_, by simp [exSamChoiceMinDual_def],
    by simp [exSamChoiceMinDual_def]⟩, hmPop_eq, fun tieP ↦ ?_,
    exSamChoice_offerAll_integral hε0 hε1 tie, by linarith, by linarith⟩
  · have hb : ∀ i j, δ i j ∈ Set.Icc (-ε) ε := fun i j ↦ abs_le.mp (hδ i j)
    refine ex23_minDual_optimal_and_minNorm hε1 exSamChoiceThetaHat (exSamChoiceTheta δ) cBar
      (fun j ↦ by fin_cases j <;> rfl) δ hδ (exSamChoiceMinDual δ) (max (δ 0 1) (δ 0 2))
      (if δ 0 2 ≤ δ 0 1 then 1 else 2) (by split_ifs <;> decide)
      ⟨le_max_of_le_left (hb 0 1).1, max_le (hb 0 1).2 (hb 0 2).2⟩
      (fun j hj ↦ by rcases fin3_eq j with rfl | rfl | rfl <;>
        [exact absurd rfl hj; exact le_max_left _ _; exact le_max_right _ _])
      (by split_ifs with h <;> symm <;> [exact max_eq_left h; exact max_eq_right (le_of_not_ge h)])
      (by simp [exSamChoiceMinDual_def])
      (fun j hj ↦ by
        rcases fin3_eq j with rfl | rfl | rfl <;>
          [exact absurd rfl hj; simp [exSamChoiceMinDual_def]; simp [exSamChoiceMinDual_def]])
      (fun i j ↦ by simp [utilityAdv_def]) h0 hh10 h1o
  · rw [show (fun δ : Fin 2 → Fin 3 → ℝ ↦ exSamChoiceMinDual δ 0) =
        fun δ ↦ max (δ 0 0 - max (δ 0 1) (δ 0 2)) 0 from by ext δ; simp [exSamChoiceMinDual_def],
      integral_pi_fin2_row0 hε0 (fun r : Fin 3 → ℝ ↦ max (r 0 - max (r 1) (r 2)) 0),
      integral_fin3_of_inner hε0 (fun x y z ↦ max (x - max y z) 0) (by fun_prop) (B := 2 * ε)
        (fun z hz1 hz21 _ ↦ by
          rw [abs_of_nonneg (le_max_right _ _)]
          exact max_le (by linarith [hz1.2, hz21.1, le_max_left z.2.1 z.2.2]) (by linarith))
        (1 / (4 * ε)) (-1 / 2) (ε / 4) fun p hp1 hp2 ↦ by
          rw [integral_max_sub_zero_unif hε0 ⟨le_max_of_le_left hp1.1, max_le hp1.2 hp2.2⟩]
          field_simp; ring]
    field_simp; ring
  · rw [hmPop_eq]; obtain ⟨hs00, hs01, hs02, hs10⟩ := exSamChoice_samMenu_char hε0 hε1 tieP
    refine ⟨hs00, hs01, hs02, hs10, ?_⟩
    have hint_m := integrable_pi_mat_bound hε0
      (((measurable_pi_apply (1 : Fin 3)).comp (measurable_pi_apply (0 : Fin 2))).max
        ((measurable_pi_apply (2 : Fin 3)).comp (measurable_pi_apply (0 : Fin 2)))) (B := ε)
      fun δ hδ ↦ abs_le.mpr ⟨le_max_of_le_left (hδ 0 1).1, max_le (hδ 0 1).2 (hδ 0 2).2⟩
    have hsum1 : Integrable (fun δ : Fin 2 → Fin 3 → ℝ ↦
        (5 / 4 : ℝ) + max (δ 0 1) (δ 0 2)) μ := (integrable_const _).add hint_m
    rw [integral_congr_ae ((ae_pi_mat_Icc (N := 2) (M := 3) ε).mono
        (exSamChoice_sam_pt hε0 hε1 tie tieP)),
      integral_add hsum1 (integrable_pi_mat_coord (M := 3) hε0 1 0),
      integral_add (integrable_const _) hint_m, integral_pi_fin2_row0 hε0 (fun r : Fin 3 → ℝ ↦
        max (r 1) (r 2)), exSamChoice_max12_row hε0, integral_pi_mat_coord_id hε0 1 0, add_zero,
      integral_const_prob]

/-! ## Section 4: Example 3 (`ex:sam-hurts`) -/

/-- Estimated utility matrix for Example 3 (`N = 2, M = 2`). -/
def exSamHurtsThetaHat : Matrix (Fin 2) (Fin 3) ℝ := ![![1 / 2, 1 / 2, 0], ![3 / 4, 1 / 4, 0]]
theorem exSamHurtsThetaHat_def :
    exSamHurtsThetaHat = ![![1 / 2, 1 / 2, 0], ![3 / 4, 1 / 4, 0]] := by
  unfold exSamHurtsThetaHat; rfl
/-- Perturbed utility matrix for Example 3 with noise `δ : Fin 2 → Fin 2 → ℝ`. -/
def exSamHurtsTheta (δ : Fin 2 → Fin 2 → ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i o ↦ match optToOption o with
    | none => 0 | some j => exSamHurtsThetaHat i (providerOpt j) + δ i j
theorem exSamHurtsTheta_def (δ : Fin 2 → Fin 2 → ℝ) :
    exSamHurtsTheta δ = Matrix.of fun i o ↦ match optToOption o with
      | none => 0 | some j => exSamHurtsThetaHat i (providerOpt j) + δ i j := by
  unfold exSamHurtsTheta; rfl
@[simp] theorem exSamHurtsTheta_providerOpt (δ : Fin 2 → Fin 2 → ℝ) (i : Fin 2) (j : Fin 2) :
    exSamHurtsTheta δ i (providerOpt j) = exSamHurtsThetaHat i (providerOpt j) + δ i j := by
  unfold exSamHurtsTheta; simp
@[simp] theorem exSamHurtsTheta_exitOpt (δ : Fin 2 → Fin 2 → ℝ) (i : Fin 2) :
    exSamHurtsTheta δ i (exitOpt 2) = 0 := by unfold exSamHurtsTheta; simp
/-- Minimum-norm LP dual shadow-price vector for Example 3 under noise `δ`. -/
def exSamHurtsMinDual (δ : Fin 2 → Fin 2 → ℝ) : Fin 2 → ℝ := ![max (δ 0 0 - δ 0 1) 0, 0]
theorem exSamHurtsMinDual_def (δ : Fin 2 → Fin 2 → ℝ) :
    exSamHurtsMinDual δ = ![max (δ 0 0 - δ 0 1) 0, 0] := by unfold exSamHurtsMinDual; rfl
private lemma exSamHurtsThetaHat_entries :
    exSamHurtsThetaHat 0 (providerOpt 0) = 1 / 2 ∧ exSamHurtsThetaHat 0 (providerOpt 1) = 1 / 2 ∧
      exSamHurtsThetaHat 1 (providerOpt 0) = 3 / 4 ∧ exSamHurtsThetaHat 1 (providerOpt 1) = 1 / 4 ∧
      (∀ i : Fin 2, exSamHurtsThetaHat i (exitOpt 2) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, fun i ↦ ?_⟩ <;> first
    | (simp [exSamHurtsThetaHat_def, providerOpt_def]; done)
    | (rcases fin2_eq i with rfl | rfl <;> simp [exSamHurtsThetaHat_def, exitOpt_def])
private lemma exSamHurtsThetaHat_mem_Icc (i : Fin 2) (j : Fin 2) :
    exSamHurtsThetaHat i (providerOpt j) ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
  obtain ⟨h00, h01, h10, h11, _⟩ := exSamHurtsThetaHat_entries
  rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
    simp only [h00, h01, h10, h11, Set.mem_Icc] <;> norm_num
private abbrev exSamHurtsPop (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1 / 2 - ε / 3, 1 / 2], ![3 / 4 - ε / 3, 1 / 4]]
private lemma exSamHurts_samRank_second {ε : ℝ} (_hε0 : 0 < ε) (_hε1 : ε < 1 / 8)
    (tieP : Fin 2 → Equiv.Perm (Fin 2)) :
    samRank (exSamHurtsPop ε) tieP 0 0 < 2 ∧ samRank (exSamHurtsPop ε) tieP 1 1 < 2 := by
  classical
  constructor
  · refine (samRank_le_card_ge (exSamHurtsPop ε) tieP 0 0).trans_lt ?_
    have hsub : (Finset.univ.filter fun ℓ : Fin 2 ↦ ℓ ≠ 0 ∧ 0 < exSamHurtsPop ε 0 ℓ ∧
        exSamHurtsPop ε 0 0 ≤ exSamHurtsPop ε 0 ℓ) ⊆ {1} := by
      intro ℓ hℓ; rcases fin2_eq ℓ with rfl | rfl
      · exact absurd rfl (Finset.mem_filter.mp hℓ).2.1
      · exact Finset.mem_singleton_self _
    exact (Finset.card_le_card hsub).trans_lt (by decide)
  · refine (samRank_le_card_ge (exSamHurtsPop ε) tieP 1 1).trans_lt ?_
    have hsub : (Finset.univ.filter fun ℓ : Fin 2 ↦ ℓ ≠ 1 ∧ 0 < exSamHurtsPop ε 1 ℓ ∧
        exSamHurtsPop ε 1 1 ≤ exSamHurtsPop ε 1 ℓ) ⊆ {0} := by
      intro ℓ hℓ; rcases fin2_eq ℓ with rfl | rfl
      · exact Finset.mem_singleton_self _
      · exact absurd rfl (Finset.mem_filter.mp hℓ).2.1
    exact (Finset.card_le_card hsub).trans_lt (by decide)
private lemma exSamHurts_samMenu_char {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 8)
    (tieP : Fin 2 → Equiv.Perm (Fin 2)) : samMenu (exSamHurtsPop ε) 2 tieP = allMenu 2 2 := by
  obtain ⟨hr00, hr11⟩ := exSamHurts_samRank_second hε0 hε1 tieP
  have h01 : samMenu (exSamHurtsPop ε) 2 tieP 0 1 = 1 :=
    samMenu_top_mem tieP (by decide) (by norm_num)
      (samDesignated_eq_of_strict_max (exSamHurtsPop ε) tieP 0 fun ℓ hℓ ↦ by
        rcases fin2_eq ℓ with rfl | rfl <;> [(norm_num; linarith); exact absurd rfl hℓ]).symm
  have h10 : samMenu (exSamHurtsPop ε) 2 tieP 1 0 = 1 :=
    samMenu_top_mem tieP (by decide) (by norm_num; linarith)
      (samDesignated_eq_of_strict_max (exSamHurtsPop ε) tieP 1 fun ℓ hℓ ↦ by
        rcases fin2_eq ℓ with rfl | rfl <;> [exact absurd rfl hℓ; (norm_num; linarith)]).symm
  ext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
    simp only [allMenu_apply, h01, h10, samMenu_apply, ite_eq_left_iff]
  · exact fun h ↦ absurd ⟨by norm_num; linarith, hr00⟩ h
  · exact fun h ↦ absurd ⟨by norm_num, hr11⟩ h
private lemma exSamHurts_offerAll_pt {ε : ℝ} (hε1 : ε < 1 / 8) (tie : TieRule 2 2)
    (δ : Fin 2 → Fin 2 → ℝ) (hδ : ∀ i j, δ i j ∈ Set.Icc (-ε) ε) (hne : δ 0 0 ≠ δ 0 1) :
    expectedWelfareOrder tie (exSamHurtsTheta δ) (allMenu 2 2) ![1, 1]
        (uniformPMF (Equiv.Perm (Fin 2))) =
      (1 / 2 : ℝ) * ((max (δ 0 0) (δ 0 1) + δ 0 1) +
          (if δ 0 1 < δ 0 0 then (1 : ℝ) else 0) * (1 / 4 + δ 1 1) +
          (if δ 0 0 < δ 0 1 then (1 : ℝ) else 0) * (3 / 4 + δ 1 0) + (7 / 4 + δ 1 0)) := by
  obtain ⟨h00, h01, h10, h11, _⟩ := exSamHurtsThetaHat_entries
  refine ex23_offerAll_eval hε1 tie exSamHurtsThetaHat (exSamHurtsTheta δ) ![1, 1]
    (fun j ↦ by fin_cases j <;> rfl) δ hδ (exSamHurtsTheta_exitOpt δ)
    (exSamHurtsTheta_providerOpt δ)
    (fun j ↦ by rcases fin2_eq j with rfl | rfl <;> simp [h00, h01]) h10
    (fun j hj ↦ by rcases fin2_eq j with rfl | rfl <;> [exact absurd rfl hj; exact h11])
    (δ 0 1) (δ 1 1) 1 (fun j hj ↦ by
      rcases fin2_eq j with rfl | rfl <;> [exact absurd rfl hj; exact le_rfl]) rfl hne
    fun i cap hcp hni ↦ by
      have hs : selectOption tie (exSamHurtsTheta δ) (allMenu 2 2) cap i = providerOpt 1 := by
        rcases (mem_availOptions _ cap i _).mp (selectOption_mem_availOptions _ _ _ _ _) with
          he | ⟨k, hk, _⟩
        · have hg := le_utility_selectOption tie (exSamHurtsTheta δ) (allMenu 2 2) cap i
            ((providerOpt_mem_availOptions _ cap i 1).mpr
              ⟨allMenu_apply 2 2 i 1, hcp 1 (by decide)⟩)
          rw [he] at hg; simp only [exSamHurtsTheta_exitOpt, exSamHurtsTheta_providerOpt] at hg
          linarith [(hδ i 1).1, (exSamHurtsThetaHat_mem_Icc i 1).1, hε1]
        · rw [hk]; rcases fin2_eq k with rfl | rfl <;> [exact absurd hk hni; rfl]
      rw [hs, exSamHurtsTheta_providerOpt]; rcases fin2_eq i with rfl | rfl <;> simp [h01, h11]
private lemma exSamHurts_offerAll_integral {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 8)
    (tie : TieRule 2 2) :
    ∫ δ, expectedWelfareOrder tie (exSamHurtsTheta δ) (allMenu 2 2) ![1, 1]
        (uniformPMF (Equiv.Perm (Fin 2))) ∂piMat 2 2 ε = 9 / 8 + ε / 6 := by
  have := unifM_prob hε0; have hmp2 := measurePreserving_finTwoArrow (unifM ε)
  rw [integral_offerAll_fin2_pattern hε0 hε1 _ (fun r : Fin 2 → ℝ ↦ r 1) (measurable_pi_apply 1)
    (fun r hr ↦ abs_le.mpr (hr 1)) 0 (ε / 3) (1 / 2) (1 / 2) (integral_pi_coord_id hε0 1)
    (by rw [show (fun r : Fin 2 → ℝ ↦ max (r 0) (r 1)) = fun r ↦ max
          (MeasurableEquiv.finTwoArrow r).1 (MeasurableEquiv.finTwoArrow r).2 from rfl,
          hmp2.integral_comp' (fun z : ℝ × ℝ ↦ max z.1 z.2), integral_max_prod_unif hε0])
    (by rw [integral_fin2_of_inner hε0 (fun x y ↦ if y < x then 1 else 0)
          (.ite (measurableSet_lt continuous_snd.measurable continuous_fst.measurable)
            measurable_const measurable_const) (B := 1) (fun _ _ _ ↦ by split_ifs <;> norm_num)
          0 (-1 / (2 * ε)) (1 / 2) fun y hy ↦ by
            rw [integral_Ioi_ind_unif hε0 hy]; field_simp; ring]; ring)
    (by rw [integral_fin2_of_inner hε0 (fun x y ↦ if x < y then 1 else 0)
          (.ite (measurableSet_lt continuous_fst.measurable continuous_snd.measurable)
            measurable_const measurable_const) (B := 1) (fun _ _ _ ↦ by split_ifs <;> norm_num)
          0 (1 / (2 * ε)) (1 / 2) fun y hy ↦ by
            rw [integral_Iio_ind_unif hε0 hy]; field_simp; ring]; ring)
    ((Filter.Eventually.and (ae_pi_mat_Icc (N := 2) (M := 2) ε)
      ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin 2 ↦ piRow 2 ε) 0).tendsto_ae
        (hmp2.quasiMeasurePreserving.tendsto_ae
          (ae_fst_ne_of_measurable hε0 (μ2 := unifM ε) measurable_id)))).mono
      fun δ ⟨hδ, hne⟩ ↦ exSamHurts_offerAll_pt hε1 tie δ hδ hne)]; ring
/-- **Example 3 (`ex:sam-hurts`)**: With $N = M = 2$, $k = 2$, unit capacities, uniform arrival
order, and $0 < \varepsilon < 1/8$, SAM coincides with Offer-All and achieves expected welfare
$9/8 + \varepsilon/6 < 5/4$, strictly worse than Offer-One. -/
theorem ex_sam_hurts {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 8) (tie : TieRule 2 2) :
    let cBar : Fin 2 → ℕ := ![1, 1]
    let D := uniformPMF (Equiv.Perm (Fin 2))
    let ν := TauCeti.Probability.uniformMeasure (-ε) ε
    let μ := Measure.pi (fun _ : Fin 2 ↦ Measure.pi (fun _ : Fin 2 ↦ ν))
    let lamBar : Fin 2 → ℝ := ![ε / 3, 0]
    let mPop : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ ∫ δ, max (utilityAdv (exSamHurtsTheta δ) i j - lamBar j) 0 ∂μ
    IsUtilityMatrix exSamHurtsThetaHat ∧ IsProbabilityMeasure μ ∧
      (∀ᵐ δ ∂μ, exSamHurtsTheta δ ∈ uncertBall exSamHurtsThetaHat ε) ∧
      (∀ i o, ∫ δ, exSamHurtsTheta δ i o ∂μ = exSamHurtsThetaHat i o) ∧
      (∫ δ, expectedWelfareOrder tie (exSamHurtsTheta δ)
          (offerOneMenu exSamHurtsThetaHat cBar) cBar D ∂μ = 5 / 4) ∧
      (∀ δ, (∀ i j, |δ i j| ≤ ε) →
        (∃ μStar, IsCapDualOptimal (utilityAdvMat (exSamHurtsTheta δ)) cBar (allMenu 2 2)
          μStar (exSamHurtsMinDual δ)) ∧
        ∀ μ' lam', IsCapDualOptimal (utilityAdvMat (exSamHurtsTheta δ)) cBar (allMenu 2 2)
          μ' lam' → ∑ j : Fin 2, (exSamHurtsMinDual δ j) ^ 2 ≤ ∑ j : Fin 2, (lam' j) ^ 2) ∧
      ((∫ δ, exSamHurtsMinDual δ 0 ∂μ = ε / 3) ∧ (∫ δ, exSamHurtsMinDual δ 1 ∂μ = 0)) ∧
      (mPop = ![![1 / 2 - ε / 3, 1 / 2], ![3 / 4 - ε / 3, 1 / 4]]) ∧
      (∀ tieP : Fin 2 → Equiv.Perm (Fin 2),
        samMenu mPop 2 tieP = allMenu 2 2 ∧
          ∫ δ, expectedWelfareOrder tie (exSamHurtsTheta δ)
            (samMenu mPop 2 tieP) cBar D ∂μ = 9 / 8 + ε / 6) ∧
      9 / 8 + ε / 6 < 5 / 4 := by
  intro cBar D ν μ lamBar mPop; have := unifM_prob hε0
  obtain ⟨hh00, hh01, hh10, hh11, hhe⟩ := exSamHurtsThetaHat_entries
  have h0 : ∀ j, exSamHurtsThetaHat 0 (providerOpt j) = 1 / 2 := fun j ↦ by
    rcases fin2_eq j with rfl | rfl <;> simp [hh00, hh01]
  have h1o : ∀ j ≠ 0, exSamHurtsThetaHat 1 (providerOpt j) = 1 / 4 := fun j hj ↦ by
    rcases fin2_eq j with rfl | rfl <;> [exact absurd rfl hj; exact hh11]
  obtain ⟨hhat, hprob, hball, hmean, hone⟩ := perturbed_common_props hε0 hε1 tie exSamHurtsThetaHat
    exSamHurtsTheta cBar (fun j ↦ by fin_cases j <;> rfl) 1 (by decide) D hhe
    exSamHurtsTheta_exitOpt exSamHurtsTheta_providerOpt h0 hh10 h1o exSamHurtsThetaHat_mem_Icc
  have hmPop_eq : mPop = exSamHurtsPop ε := by
    dsimp only [mPop]; rw [perturbed_posPart_mPop (M := 2) hε0 exSamHurtsThetaHat exSamHurtsTheta
      lamBar exSamHurtsTheta_exitOpt exSamHurtsTheta_providerOpt fun i j ↦ by
        have hI := exSamHurtsThetaHat_mem_Icc i j
        rcases fin2_eq j with rfl | rfl <;> simp [lamBar] <;> linarith [hI.1]]
    ext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
      simp [hh00, hh01, hh10, hh11, lamBar]
  refine ⟨hhat, hprob, hball, hmean, hone, fun δ hδ ↦ ex23_minDual_optimal_and_minNorm hε1
    exSamHurtsThetaHat (exSamHurtsTheta δ) cBar (fun j ↦ by fin_cases j <;> rfl) δ hδ
    (exSamHurtsMinDual δ) (δ 0 1) 1 (by decide) (abs_le.mp (hδ 0 1)) (fun j hj ↦ by
      rcases fin2_eq j with rfl | rfl <;> [exact absurd rfl hj; exact le_rfl]) rfl
    (by simp [exSamHurtsMinDual_def]) (fun j hj ↦ by
      rcases fin2_eq j with rfl | rfl <;> [exact absurd rfl hj; simp [exSamHurtsMinDual_def]])
    (fun i j ↦ by simp [utilityAdv_def]) h0 hh10 h1o,
    ⟨?_, by simp [exSamHurtsMinDual_def]⟩, hmPop_eq, fun tieP ↦ ?_, by linarith⟩
  · rw [show (fun δ : Fin 2 → Fin 2 → ℝ ↦ exSamHurtsMinDual δ 0) =
        fun δ ↦ max (δ 0 0 - δ 0 1) 0 from by ext δ; simp [exSamHurtsMinDual_def],
      integral_pi_fin2_row0 hε0 (fun r : Fin 2 → ℝ ↦ max (r 0 - r 1) 0),
      integral_fin2_of_inner hε0 (fun x y ↦ max (x - y) 0) (by fun_prop) (B := 2 * ε)
        (fun _ hz1 hz2 ↦ by
          rw [abs_of_nonneg (le_max_right _ _)]
          exact max_le (by linarith [hz1.2, hz2.1]) (by linarith))
        (1 / (4 * ε)) (-1 / 2) (ε / 4) fun y hy ↦ by
          rw [integral_max_sub_zero_unif hε0 hy]; field_simp; ring]
    field_simp; ring
  · have hsam := hmPop_eq ▸ exSamHurts_samMenu_char hε0 hε1 tieP
    exact ⟨hsam, hsam ▸ exSamHurts_offerAll_integral hε0 hε1 tie⟩

end
end Papers.arxiv_2502_10353

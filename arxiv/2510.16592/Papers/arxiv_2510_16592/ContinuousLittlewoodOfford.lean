module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisa Sauermann, Zixuan Xu, "Improved lower
   bound for hypercube edge slicing", arXiv:2510.16592, https://arxiv.org/abs/2510.16592.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.AntiConcentration.LogConcave
public import Papers.arxiv_2510_16592.Preliminaries

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Continuous Littlewood–Offord Lemma and Uniform Product Space Helpers

This module formalizes Lemma 3.6 (`lem:continuous-littlewood-offord`) from Sauermann and Xu
("Improved lower bound for hypercube edge slicing", `arXiv:2510.16592`) via Bobkov–Chistyakov
log-concave anti-concentration (`PaperLib.Probability.AntiConcentration.LogConcave`), and
provides the canonical `U[-1, 1]` product-measure helpers used in constructing `X = X₀ + X₁`.

## Main declarations

* `continuous_littlewood_offord`: open-ball anti-concentration for sums of independent
  `U[a i, b i]` (`a i < b i`) random variables on a nonempty finite index type.
* `continuous_littlewood_offord_fin`: `Fin n` specialization (`0 < n`) matching the paper's
  statement.
* `continuous_littlewood_offord_le`: closed-ball `≤ t` version.
* `unifIccMeasure`, `prodUnifMeasure`: canonical uniform measure on `[-1, 1]` and its finite
  product measure `U[-1, 1]^ι`.
* `prodUnifMeasure_weighted_sum_abs_sub_le_le`,
  `prodUnifMeasure_weighted_sum_abs_sub_lt_le`: continuous Littlewood–Offord bounds for linear
  combinations of independent `U[-1, 1]` coordinates.
* `prodUnifMeasure_weighted_sum_chernoff_le`: two-sided Hoeffding bound for linear combinations
  of independent `U[-1, 1]` coordinates (guarding the `∑ c i ^ 2 = 0` boundary).
* `unifIcc_two_var_linear_box_le`: 2-variable linear conditioning bound for `|A| ≤ 0.9`.
* `measurePreserving_update_update_prodUnifMeasure`: two-coordinate refresh invariance on
  `prodUnifMeasure ι`.

## Source correspondence

* Continuous Littlewood–Offord (`main.tex`): `continuous_littlewood_offord`,
  `continuous_littlewood_offord_fin`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_16592

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset

/-! ### Continuous Littlewood–Offord Inequality -/

section ContinuousLittlewoodOfford

/-- **Continuous Littlewood–Offord lemma** (general nonempty finite index type): for independent
random variables `X i ~ U[a i, b i]` with `a i < b i` over a nonempty finite index type `ι`, and
any `t > 0`, `b₀ : ℝ`,
`P(|∑ i, X i - b₀| < t) ≤ 2 * t / √(Var(∑ i, X i))`. -/
theorem continuous_littlewood_offord {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → ℝ} {a b : ι → ℝ}
    (hIndep : ProbabilityTheory.iIndepFun X P) (hab : ∀ i : ι, a i < b i)
    (hX : ∀ i : ι, MeasureTheory.pdf.IsUniform (X i) (Set.Icc (a i) (b i)) P)
    {t : ℝ} (ht : 0 < t) (b₀ : ℝ) :
    P.real {ω | |∑ i : ι, X i ω - b₀| < t} ≤
      2 * t / Real.sqrt (ProbabilityTheory.variance (fun ω ↦ ∑ i : ι, X i ω) P) :=
  hIndep.measureReal_sum_abs_sub_lt_le_of_isUniform_Icc Finset.univ_nonempty
    (fun i _ ↦ hab i) (fun i _ ↦ hX i) b₀ ht.le

/-- **Continuous Littlewood–Offord lemma** (`Fin n` specialization for `0 < n`): for independent
random variables `X i ~ U[a i, b i]` with `a i < b i` (`i : Fin n`, `0 < n`), `t > 0`, and
`b₀ : ℝ`, `P(|∑ i, X i - b₀| < t) ≤ 2 * t / √(Var(∑ i, X i))`. -/
theorem continuous_littlewood_offord_fin {n : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin n → Ω → ℝ} {a b : Fin n → ℝ}
    (hIndep : ProbabilityTheory.iIndepFun X P) (hab : ∀ i : Fin n, a i < b i)
    (hX : ∀ i : Fin n, MeasureTheory.pdf.IsUniform (X i) (Set.Icc (a i) (b i)) P)
    {t : ℝ} (ht : 0 < t) (b₀ : ℝ) :
    P.real {ω | |∑ i : Fin n, X i ω - b₀| < t} ≤
      2 * t / Real.sqrt (ProbabilityTheory.variance (fun ω ↦ ∑ i : Fin n, X i ω) P) :=
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  continuous_littlewood_offord hIndep hab hX ht b₀

/-- Closed-ball variant of `continuous_littlewood_offord` (`≤ t` with `0 ≤ t`). -/
theorem continuous_littlewood_offord_le {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → ℝ} {a b : ι → ℝ}
    (hIndep : ProbabilityTheory.iIndepFun X P) (hab : ∀ i : ι, a i < b i)
    (hX : ∀ i : ι, MeasureTheory.pdf.IsUniform (X i) (Set.Icc (a i) (b i)) P)
    {t : ℝ} (ht : 0 ≤ t) (b₀ : ℝ) :
    P.real {ω | |∑ i : ι, X i ω - b₀| ≤ t} ≤
      2 * t / Real.sqrt (ProbabilityTheory.variance (fun ω ↦ ∑ i : ι, X i ω) P) :=
  hIndep.measureReal_sum_abs_sub_le_le_of_isUniform_Icc Finset.univ_nonempty
    (fun i _ ↦ hab i) (fun i _ ↦ hX i) b₀ ht

end ContinuousLittlewoodOfford

/-! ### Canonical `U[-1, 1]` Measure and Product Space API -/

section UniformProduct

/-- The uniform probability measure on the real interval `[-1, 1]`. -/
noncomputable def unifIccMeasure : Measure ℝ :=
  volume[|Set.Icc (-1 : ℝ) 1]

/-- Definitional unfolding of `unifIccMeasure`. -/
theorem unifIccMeasure_def : unifIccMeasure = volume[|Set.Icc (-1 : ℝ) 1] := rfl

/-- `unifIccMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUnifIccMeasure : IsProbabilityMeasure unifIccMeasure := by
  rw [unifIccMeasure_def]
  exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (by rw [Real.volume_Icc]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne')
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

/-- Almost everywhere under `unifIccMeasure`, a point lies in `[-1, 1]`. -/
theorem ae_mem_Icc_unifIccMeasure : ∀ᵐ x ∂unifIccMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
  change unifIccMeasure (Set.Icc (-1 : ℝ) 1)ᶜ = 0
  rw [unifIccMeasure_def, ProbabilityTheory.cond_apply measurableSet_Icc]
  simp

/-- Upper bound on the `unifIccMeasure`-mass of any closed interval `[u, v]` (`u ≤ v`). -/
theorem unifIccMeasure_real_Icc_le {u v : ℝ} (huv : u ≤ v) :
    unifIccMeasure.real (Set.Icc u v) ≤ (v - u) / 2 := by
  rw [unifIccMeasure_def, measureReal_def, ProbabilityTheory.cond_apply measurableSet_Icc]
  have hvol1 : volume (Set.Icc (-1 : ℝ) 1) = ENNReal.ofReal 2 := by
    rw [Real.volume_Icc]; norm_num
  have hmono : volume (Set.Icc (-1 : ℝ) 1 ∩ Set.Icc u v) ≤ volume (Set.Icc u v) :=
    measure_mono Set.inter_subset_right
  have hle : (volume (Set.Icc (-1 : ℝ) 1))⁻¹ * volume (Set.Icc (-1 : ℝ) 1 ∩ Set.Icc u v) ≤
      (ENNReal.ofReal 2)⁻¹ * ENNReal.ofReal (v - u) := by
    rw [hvol1]
    exact mul_le_mul_of_nonneg_left (hmono.trans (by rw [Real.volume_Icc])) bot_le
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hle).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (sub_nonneg.mpr huv)]
  ring_nf
  exact le_rfl

/-- Upper bound on the `unifIccMeasure`-mass of `{x | |x - c| ≤ r}` for `0 ≤ r`. -/
theorem unifIccMeasure_real_abs_sub_le_le (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    unifIccMeasure.real {x : ℝ | |x - c| ≤ r} ≤ r := by
  have hset : {x : ℝ | |x - c| ≤ r} = Set.Icc (c - r) (c + r) := by
    ext x
    simp only [Set.mem_ofPred_eq, abs_sub_le_iff, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [hset]
  exact (unifIccMeasure_real_Icc_le (by linarith)).trans_eq (by ring)

/-- The finite product probability measure of independent `U[-1, 1]` coordinates on `ι → ℝ`. -/
noncomputable def prodUnifMeasure (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι ↦ unifIccMeasure

/-- Definitional unfolding of `prodUnifMeasure`. -/
theorem prodUnifMeasure_def (ι : Type*) [Fintype ι] :
    prodUnifMeasure ι = Measure.pi fun _ : ι ↦ unifIccMeasure := rfl

/-- `prodUnifMeasure ι` is a probability measure on `ι → ℝ`. -/
instance instIsProbabilityMeasureProdUnifMeasure (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (prodUnifMeasure ι) := by
  rw [prodUnifMeasure_def]
  infer_instance

/-- Coordinate projections `α ↦ α i` are mutually independent under `prodUnifMeasure ι`. -/
theorem iIndepFun_eval_prodUnifMeasure (ι : Type*) [Fintype ι] :
    ProbabilityTheory.iIndepFun (fun (i : ι) (α : ι → ℝ) ↦ α i) (prodUnifMeasure ι) := by
  rw [prodUnifMeasure_def]
  exact ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id

/-- Each coordinate `α ↦ α i` is uniformly distributed on `[-1, 1]` under `prodUnifMeasure ι`. -/
theorem isUniform_eval_prodUnifMeasure {ι : Type*} [Fintype ι] (i : ι) :
    MeasureTheory.pdf.IsUniform (fun α : ι → ℝ ↦ α i) (Set.Icc (-1 : ℝ) 1)
      (prodUnifMeasure ι) :=
  ⟨(measurable_pi_apply i).aemeasurable,
    (measurePreserving_eval (fun _ : ι ↦ unifIccMeasure) i).map_eq⟩

/-- Almost everywhere under `prodUnifMeasure ι`, each coordinate `α i` lies in `[-1, 1]`. -/
theorem ae_mem_Icc_eval_prodUnifMeasure {ι : Type*} [Fintype ι] (i : ι) :
    ∀ᵐ α ∂prodUnifMeasure ι, α i ∈ Set.Icc (-1 : ℝ) 1 := by
  have hmp : MeasurePreserving (fun α : ι → ℝ ↦ α i) (prodUnifMeasure ι) unifIccMeasure :=
    measurePreserving_eval (fun _ : ι ↦ unifIccMeasure) i
  exact hmp.quasiMeasurePreserving.ae ae_mem_Icc_unifIccMeasure

/-- Each coordinate `α ↦ α i` is integrable under `prodUnifMeasure ι`. -/
theorem integrable_eval_prodUnifMeasure {ι : Type*} [Fintype ι] (i : ι) :
    Integrable (fun α : ι → ℝ ↦ α i) (prodUnifMeasure ι) := by
  refine Integrable.of_mem_Icc (-1) 1 (measurable_pi_apply i).aemeasurable ?_
  exact ae_mem_Icc_eval_prodUnifMeasure i

/-- Under `prodUnifMeasure ι`, each coordinate `α ↦ α i` has expectation `0`. -/
theorem integral_eval_prodUnifMeasure {ι : Type*} [Fintype ι] (i : ι) :
    ∫ α : ι → ℝ, α i ∂prodUnifMeasure ι = 0 := by
  have hmp : MeasurePreserving (fun α : ι → ℝ ↦ α i) (prodUnifMeasure ι) unifIccMeasure :=
    measurePreserving_eval (fun _ : ι ↦ unifIccMeasure) i
  have hint_map : ∫ x : ℝ, x ∂(Measure.map (fun α : ι → ℝ ↦ α i) (prodUnifMeasure ι)) =
      ∫ α : ι → ℝ, α i ∂prodUnifMeasure ι :=
    integral_map (measurable_pi_apply i).aemeasurable continuous_id.aestronglyMeasurable
  rw [← hint_map, hmp.map_eq]
  change ∫ x : ℝ, x ∂volume[|Set.Icc (-1 : ℝ) 1] = 0
  have hvol : volume (Set.Icc (-1 : ℝ) 1) = ENNReal.ofReal 2 := by
    rw [Real.volume_Icc]; norm_num
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, hvol,
    ENNReal.toReal_ofReal (by norm_num), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  simp

/-- Weighted linear combinations `α ↦ ∑ i ∈ s, c i * α i` have expectation `0` under
`prodUnifMeasure ι`. -/
theorem integral_finset_sum_mul_prodUnifMeasure {ι : Type*} [Fintype ι] (s : Finset ι)
    (c : ι → ℝ) :
    ∫ α : ι → ℝ, (∑ i ∈ s, c i * α i) ∂prodUnifMeasure ι = 0 := by
  rw [integral_finsetSum _ fun i _ ↦ (integrable_eval_prodUnifMeasure i).const_mul (c i)]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [integral_const_mul, integral_eval_prodUnifMeasure, mul_zero]

/-- Weighted continuous Littlewood–Offord inequality (closed ball) for `prodUnifMeasure ι`:
if `0 < ∑ i ∈ s, c i ^ 2` and `0 ≤ t`, then
`(prodUnifMeasure ι).real {α | |∑ i ∈ s, c i * α i - y| ≤ t} ≤`
`2 * t / √((∑ i ∈ s, c i ^ 2) / 3)`. -/
theorem prodUnifMeasure_weighted_sum_abs_sub_le_le {ι : Type*} [Fintype ι] (s : Finset ι)
    (c : ι → ℝ) (hc : 0 < ∑ i ∈ s, c i ^ 2) (y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (prodUnifMeasure ι).real {α : ι → ℝ | |∑ i ∈ s, c i * α i - y| ≤ t} ≤
      2 * t / Real.sqrt ((∑ i ∈ s, c i ^ 2) / 3) := by
  have hsum_pos : 0 < ∑ i ∈ s, c i ^ 2 * ((1 : ℝ) - (-1 : ℝ)) ^ 2 := by
    have h4 : ∑ i ∈ s, c i ^ 2 * ((1 : ℝ) - (-1 : ℝ)) ^ 2 = 4 * ∑ i ∈ s, c i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hle :=
    (iIndepFun_eval_prodUnifMeasure ι).measureReal_sum_mul_abs_sub_le_le_of_isUniform_Icc_sum
      (a := fun _ ↦ (-1 : ℝ)) (b := fun _ ↦ (1 : ℝ))
      (fun _ _ ↦ by norm_num) (fun i _ ↦ isUniform_eval_prodUnifMeasure i) c hsum_pos y ht
  have hvar_eq : (∑ i ∈ s, c i ^ 2 * ((1 : ℝ) - (-1 : ℝ)) ^ 2) / 12 =
      (∑ i ∈ s, c i ^ 2) / 3 := by
    rw [show (∑ i ∈ s, c i ^ 2 * ((1 : ℝ) - (-1 : ℝ)) ^ 2) = 4 * ∑ i ∈ s, c i ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring]
    ring
  simpa only [hvar_eq] using hle

/-- Weighted continuous Littlewood–Offord inequality (open ball) for `prodUnifMeasure ι`. -/
theorem prodUnifMeasure_weighted_sum_abs_sub_lt_le {ι : Type*} [Fintype ι] (s : Finset ι)
    (c : ι → ℝ) (hc : 0 < ∑ i ∈ s, c i ^ 2) (y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (prodUnifMeasure ι).real {α : ι → ℝ | |∑ i ∈ s, c i * α i - y| < t} ≤
      2 * t / Real.sqrt ((∑ i ∈ s, c i ^ 2) / 3) := by
  exact (measureReal_mono (fun _ hz ↦ (Set.mem_ofPred_eq.mp hz).le)
    (measure_ne_top _ _)).trans (prodUnifMeasure_weighted_sum_abs_sub_le_le s c hc y ht)

/-- Two-sided Hoeffding inequality for a weighted sum `∑ i ∈ s, c i * α i` under
`prodUnifMeasure ι`, guarding the degenerate case `∑ i ∈ s, c i ^ 2 = 0`. -/
theorem prodUnifMeasure_weighted_sum_chernoff_le {ι : Type*} [Fintype ι] (s : Finset ι)
    (c : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    (prodUnifMeasure ι).real {α : ι → ℝ | t ≤ |∑ i ∈ s, c i * α i|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ∑ i ∈ s, c i ^ 2)) := by
  by_cases hsum : ∑ i ∈ s, c i ^ 2 = 0
  · have hzero : ∀ i ∈ s, c i = 0 := fun i hi ↦ by
      have hsq : c i ^ 2 = 0 := le_antisymm
        ((Finset.single_le_sum (f := fun j ↦ c j ^ 2) (fun j _ ↦ sq_nonneg _) hi).trans hsum.le)
        (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq
    have hset : {α : ι → ℝ | t ≤ |∑ i ∈ s, c i * α i|} = ∅ := by
      ext α
      have hs0 : ∑ i ∈ s, c i * α i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hzero i hi]
      simp [hs0, ht.not_ge]
    rw [hset, measureReal_empty]
    positivity
  · let Z : ι → (ι → ℝ) → ℝ := fun i α ↦ c i * α i
    have hIndep_Z : ProbabilityTheory.iIndepFun Z (prodUnifMeasure ι) :=
      (iIndepFun_eval_prodUnifMeasure ι).comp (fun i x ↦ c i * x)
        (fun i ↦ measurable_const.mul measurable_id)
    have hmeas_Z : ∀ i ∈ s, AEMeasurable (Z i) (prodUnifMeasure ι) := fun i _ ↦
      (measurable_const.mul (measurable_pi_apply i)).aemeasurable
    have hbdd_Z : ∀ i ∈ s, ∀ᵐ α ∂prodUnifMeasure ι, Z i α ∈ Set.Icc (-|c i|) |c i| :=
      fun i _ ↦ by
        filter_upwards [ae_mem_Icc_eval_prodUnifMeasure i] with α ⟨h1, h2⟩
        have hmul : |c i * α i| ≤ |c i| := by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨h1, h2⟩)
        exact abs_le.mp hmul
    have hhoef := hIndep_Z.measureReal_abs_sum_sub_integral_ge_le_of_mem_Icc
      (s := s) (a := fun i ↦ -|c i|) (b := fun i ↦ |c i|) hmeas_Z hbdd_Z ht.le
    have hint0 : ∫ α', (∑ i ∈ s, Z i α') ∂prodUnifMeasure ι = 0 :=
      integral_finset_sum_mul_prodUnifMeasure s c
    have hdenom : ∑ i ∈ s, (|c i| - (-|c i|)) ^ 2 = 4 * ∑ i ∈ s, c i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [sub_neg_eq_add, ← two_mul, mul_pow, sq_abs]; ring
    have hexp_eq : -2 * t ^ 2 / ∑ i ∈ s, (|c i| - -|c i|) ^ 2 =
        -t ^ 2 / (2 * ∑ i ∈ s, c i ^ 2) := by
      rw [hdenom]
      field_simp
      norm_num
    simpa only [Z, hint0, sub_zero, hexp_eq] using hhoef

/-- Two-variable conditioning estimate for `lem:almost-indep`: under
`unifIccMeasure.prod unifIccMeasure`, when `|A| ≤ 0.9` and `0 ≤ r₁ ≤ r₂`, the probability that
`|x + A * y - u₁| ≤ r₁` and `|y + A * x - u₂| ≤ r₂` is at most `20 * r₂ * r₁`. -/
theorem unifIcc_two_var_linear_box_le {A : ℝ} (hA : |A| ≤ 9 / 10)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (u₁ u₂ : ℝ) :
    (unifIccMeasure.prod unifIccMeasure).real
        {p : ℝ × ℝ | |p.1 + A * p.2 - u₁| ≤ r₁ ∧ |p.2 + A * p.1 - u₂| ≤ r₂} ≤
      20 * r₂ * r₁ := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1 + A * p.2 - u₁| ≤ r₁ ∧ |p.2 + A * p.1 - u₂| ≤ r₂}
  have hS_meas : MeasurableSet S :=
    (isClosed_le ((continuous_fst.add (continuous_const.mul continuous_snd)).sub
        continuous_const).abs continuous_const).measurableSet.inter
      (isClosed_le ((continuous_snd.add (continuous_const.mul continuous_fst)).sub
        continuous_const).abs continuous_const).measurableSet
  have hS_int : Integrable (S.indicator (1 : ℝ × ℝ → ℝ)) (unifIccMeasure.prod unifIccMeasure) :=
    (integrable_const (1 : ℝ)).indicator hS_meas
  have hA2 : 1 / 10 ≤ 1 - A ^ 2 := by
    have hsq : A ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := by
      rw [← sq_abs A]
      exact pow_le_pow_left₀ (abs_nonneg A) hA 2
    linarith
  have hden_pos : 0 < 1 - A ^ 2 := by linarith
  let c₂ : ℝ := (u₂ - A * u₁) / (1 - A ^ 2)
  let δ₂ : ℝ := 2 * r₂ / (1 - A ^ 2)
  have hδ₂_nonneg : 0 ≤ δ₂ := div_nonneg (by linarith) hden_pos.le
  let I₂ : Set ℝ := {y : ℝ | |y - c₂| ≤ δ₂}
  have hI₂_meas : MeasurableSet I₂ :=
    (isClosed_le (continuous_id.sub continuous_const).abs continuous_const).measurableSet
  have hI₂_prob : unifIccMeasure.real I₂ ≤ 20 * r₂ := by
    have h1 := unifIccMeasure_real_abs_sub_le_le c₂ hδ₂_nonneg
    have h2 : δ₂ ≤ 20 * r₂ := by
      dsimp only [δ₂]
      rw [div_le_iff₀ hden_pos]
      nlinarith [show 0 ≤ r₂ by linarith]
    exact h1.trans h2
  have hslice_le : ∀ y : ℝ,
      ∫ x : ℝ, S.indicator (1 : ℝ × ℝ → ℝ) (x, y) ∂unifIccMeasure ≤
        I₂.indicator (fun _ ↦ r₁) y := by
    intro y
    by_cases hy : y ∈ I₂
    · rw [Set.indicator_of_mem hy]
      let Jx : Set ℝ := {x : ℝ | |x - (u₁ - A * y)| ≤ r₁}
      have hsub : {x : ℝ | (x, y) ∈ S} ⊆ Jx := fun x hx ↦ by
        dsimp only [Jx, Set.mem_ofPred_eq]
        rw [show x - (u₁ - A * y) = x + A * y - u₁ by ring]
        exact hx.1
      have hind_eq : (fun x : ℝ ↦ S.indicator (1 : ℝ × ℝ → ℝ) (x, y)) =
          fun x : ℝ ↦ {x : ℝ | (x, y) ∈ S}.indicator (1 : ℝ → ℝ) x :=
        funext fun x ↦ by by_cases hx : (x, y) ∈ S <;> simp [hx]
      have hxy_meas : MeasurableSet {x : ℝ | (x, y) ∈ S} :=
        hS_meas.preimage (measurable_id.prodMk measurable_const)
      rw [hind_eq, integral_indicator_one hxy_meas]
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans
        (unifIccMeasure_real_abs_sub_le_le (u₁ - A * y) hr₁)
    · rw [Set.indicator_of_notMem hy]
      have hempty : ∀ x : ℝ, (x, y) ∉ S := fun x hx ↦ by
        apply hy
        dsimp only [I₂, Set.mem_ofPred_eq]
        have hcomb : (1 - A ^ 2) * y - (u₂ - A * u₁) =
            (y + A * x - u₂) - A * (x + A * y - u₁) := by ring
        have h1 : |(1 - A ^ 2) * y - (u₂ - A * u₁)| ≤ 2 * r₂ := by
          calc |(1 - A ^ 2) * y - (u₂ - A * u₁)|
              = |(y + A * x - u₂) - A * (x + A * y - u₁)| := by rw [hcomb]
            _ ≤ |y + A * x - u₂| + |A * (x + A * y - u₁)| := abs_sub _ _
            _ = |y + A * x - u₂| + |A| * |x + A * y - u₁| := by rw [abs_mul]
            _ ≤ r₂ + 1 * r₁ := by
                have hA1 : |A| ≤ 1 := hA.trans (by norm_num)
                gcongr
                · exact hx.2
                · exact hx.1
            _ ≤ 2 * r₂ := by linarith
        have hfactor : (1 - A ^ 2) * (y - c₂) = (1 - A ^ 2) * y - (u₂ - A * u₁) := by
          dsimp only [c₂]; field_simp [hden_pos.ne']
        have habs : (1 - A ^ 2) * |y - c₂| ≤ 2 * r₂ := by
          rw [← abs_of_pos hden_pos, ← abs_mul, hfactor]
          exact h1
        dsimp only [δ₂]
        exact (le_div_iff₀' hden_pos).mpr habs
      have hzero : (fun x : ℝ ↦ S.indicator (1 : ℝ × ℝ → ℝ) (x, y)) = fun _ ↦ 0 :=
        funext fun x ↦ by simp [hempty x]
      rw [hzero, integral_zero]
  rw [← integral_indicator_one hS_meas, integral_prod_symm _ hS_int]
  have hint_slice : Integrable
      (fun y : ℝ ↦ ∫ x : ℝ, S.indicator (1 : ℝ × ℝ → ℝ) (x, y) ∂unifIccMeasure) unifIccMeasure :=
    hS_int.integral_prod_right
  have hint_rhs : Integrable (I₂.indicator fun _ : ℝ ↦ r₁) unifIccMeasure :=
    (integrable_const r₁).indicator hI₂_meas
  calc ∫ y : ℝ, ∫ x : ℝ, S.indicator (1 : ℝ × ℝ → ℝ) (x, y) ∂unifIccMeasure ∂unifIccMeasure
      ≤ ∫ y : ℝ, I₂.indicator (fun _ ↦ r₁) y ∂unifIccMeasure :=
        integral_mono hint_slice hint_rhs hslice_le
    _ = unifIccMeasure.real I₂ * r₁ := by
        rw [integral_indicator hI₂_meas, setIntegral_const, smul_eq_mul]
    _ ≤ (20 * r₂) * r₁ := mul_le_mul_of_nonneg_right hI₂_prob hr₁
    _ = 20 * r₂ * r₁ := by ring

/-- Updating two distinct coordinates `i ≠ j` of a `prodUnifMeasure ι`-distributed sample by an
independent `unifIccMeasure.prod unifIccMeasure` pair preserves `prodUnifMeasure ι`. -/
theorem measurePreserving_update_update_prodUnifMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) :
    MeasurePreserving
      (fun w : (ι → ℝ) × (ℝ × ℝ) ↦ Function.update (Function.update w.1 i w.2.1) j w.2.2)
      ((prodUnifMeasure ι).prod (unifIccMeasure.prod unifIccMeasure))
      (prodUnifMeasure ι) :=
  TauCeti.measurePreserving_update_update (fun _ : ι ↦ unifIccMeasure) hij

end UniformProduct

end Papers.arxiv_2510_16592

end

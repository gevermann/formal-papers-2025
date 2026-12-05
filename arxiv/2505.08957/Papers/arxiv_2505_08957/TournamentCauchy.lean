module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Feng, Piotr Indyk, "Even Faster
   Algorithm for the Chamfer Distance", arXiv:2505.08957, https://arxiv.org/abs/2505.08957.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Finset.Median
public import CslibFrontier.Foundations.Probability.Cauchy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2505_08957.Defs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 & Appendix B: Cauchy Projections and Lemma 4.1

Formalization of the Cauchy-projection foundation and Appendix B (Proof of Lemma 4.1,
L1103–1119) of Ying Feng and Piotr Indyk, *Even Faster Algorithm for the Chamfer Distance*
(`arXiv:2505.08957`):
- Exact half-Cauchy CDF `Pr[|Z| ≤ t] = (2 / π) * arctan t` (`cauchyMeasure_abs_le_eq_arctan`).
- Exact 1-stability of `Cauchy(0, 1)^d` inner products via
  `ProbabilityTheory.pi_cauchyMeasure_map_dotProduct` (`cauchyVecMeasure_map_dotProduct_eq`).
- **Lemma 4.1 & Appendix B (`lemma_comparison`)**: Median of `r` i.i.d. `Cauchy(0, 1)^d` inner
  products estimates `‖x - y‖₁` within `(1 ± c)` with probability `≥ 1 - 2 exp(-r c² / 50)` for
  `0 < c < 1/2`, proved via `Cslib.median` and Hoeffding
  (`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`).

## Main definitions

* `Papers.arxiv_2505_08957.cauchyVecMeasure`, `Papers.arxiv_2505_08957.cauchyProjMeasure`:
  i.i.d. `Cauchy(0, 1)^d` vector and `r`-projection product probability measures.

## Main results

* `Papers.arxiv_2505_08957.cauchyMeasure_abs_le_eq_arctan`: exact half-Cauchy CDF.
* `Papers.arxiv_2505_08957.cauchyVecMeasure_map_dotProduct_eq`: 1-stability of Cauchy dot
  products.
* `Papers.arxiv_2505_08957.lemma_comparison_bad_cover`,
  `Papers.arxiv_2505_08957.lemma_comparison`: Lemma 4.1 & Appendix B.
-/

public section

namespace Papers.arxiv_2505_08957

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal BigOperators

/-! ### Cauchy Vector Projections and Appendix B (Proof of Lemma 4.1) -/

/-- Product probability measure of `d` i.i.d. standard Cauchy(`0, 1`) coordinates. -/
noncomputable def cauchyVecMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ ProbabilityTheory.cauchyMeasure 0 1

/-- `cauchyVecMeasure d` is a probability measure. -/
theorem isProbabilityMeasure_cauchyVecMeasure (d : ℕ) :
    IsProbabilityMeasure (cauchyVecMeasure d) := by
  unfold cauchyVecMeasure
  infer_instance

/-- Product probability measure of `r` i.i.d. Cauchy projection vectors in `ℝ^d`. -/
noncomputable def cauchyProjMeasure (r d : ℕ) : Measure (Fin r → Fin d → ℝ) :=
  Measure.pi fun _ : Fin r ↦ cauchyVecMeasure d

/-- `cauchyProjMeasure r d` is a probability measure. -/
theorem isProbabilityMeasure_cauchyProjMeasure (r d : ℕ) :
    IsProbabilityMeasure (cauchyProjMeasure r d) := by
  have : IsProbabilityMeasure (cauchyVecMeasure d) := isProbabilityMeasure_cauchyVecMeasure d
  unfold cauchyProjMeasure
  infer_instance

/-- Exact CDF of `|Z|` for `Z ~ Cauchy(0, 1)`:
`Pr[|Z| ≤ t] = (2 / π) * arctan t` for every `t ≥ 0`. -/
theorem cauchyMeasure_abs_le_eq_arctan {t : ℝ} (ht : 0 ≤ t) :
    (ProbabilityTheory.cauchyMeasure 0 1).real {z : ℝ | |z| ≤ t} =
      (2 / Real.pi) * Real.arctan t := by
  have hset : {z : ℝ | |z| ≤ t} = Set.Icc (-t) t := by
    ext z; simp [abs_le]
  rw [hset, ProbabilityTheory.cauchyMeasure_of_scale_ne_zero 0 one_ne_zero, Measure.real_def,
    withDensity_apply _ measurableSet_Icc]
  have hint_on : IntegrableOn (ProbabilityTheory.cauchyPDFReal 0 1) (Set.Icc (-t) t) volume :=
    (ProbabilityTheory.integrable_cauchyPDFReal 0 (γ := 1)).integrableOn
  have hnonneg : ∀ᵐ x ∂volume.restrict (Set.Icc (-t) t),
      0 ≤ ProbabilityTheory.cauchyPDFReal 0 1 x :=
    Filter.Eventually.of_forall fun x ↦ (ProbabilityTheory.cauchyPDF_pos 0 one_ne_zero x).le
  have hlint : ∫⁻ x in Set.Icc (-t) t, ProbabilityTheory.cauchyPDF 0 1 x =
      ENNReal.ofReal (∫ x in Set.Icc (-t) t, ProbabilityTheory.cauchyPDFReal 0 1 x) := by
    simp_rw [ProbabilityTheory.cauchyPDF_def]
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_on hnonneg).symm
  rw [hlint, ENNReal.toReal_ofReal (integral_nonneg fun x ↦
    (ProbabilityTheory.cauchyPDF_pos 0 one_ne_zero x).le)]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hpdf : ∀ x : ℝ, ProbabilityTheory.cauchyPDFReal 0 1 x =
      Real.pi⁻¹ * (1 / (1 + x ^ 2)) := by
    intro x
    rw [ProbabilityTheory.cauchyPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one, one_pow, add_comm (x ^ 2) 1, one_div]
  simp_rw [hpdf]
  have hderiv : ∀ x ∈ Set.uIcc (-t) t,
      HasDerivAt (fun u : ℝ ↦ Real.pi⁻¹ * Real.arctan u) (Real.pi⁻¹ * (1 / (1 + x ^ 2))) x :=
    fun x _ ↦ (Real.hasDerivAt_arctan x).const_mul Real.pi⁻¹
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.pi⁻¹ * (1 / (1 + x ^ 2))) volume (-t) t :=
    ((ProbabilityTheory.integrable_cauchyPDFReal 0 (γ := 1)).congr
      (Filter.Eventually.of_forall hpdf)).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.arctan_neg]
  ring

/-- Lower-tail bound for standard Cauchy (`0 < c < 1/2`):
`Pr[|Z| < 1 - c] < 1/2 - c/10` (Appendix B, L1113). -/
private theorem cauchyMeasure_abs_lt_one_sub_lt {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    (ProbabilityTheory.cauchyMeasure 0 1).real {z : ℝ | |z| < 1 - c} < 1 / 2 - c / 10 := by
  have hle : (ProbabilityTheory.cauchyMeasure 0 1).real {z : ℝ | |z| < 1 - c} ≤
      (ProbabilityTheory.cauchyMeasure 0 1).real {z : ℝ | |z| ≤ 1 - c} :=
    measureReal_mono (fun z (hz : |z| < 1 - c) ↦ le_of_lt hz)
  rw [cauchyMeasure_abs_le_eq_arctan (by linarith)] at hle
  have hcont : Continuous (fun u : ℝ ↦ (1 : ℝ) / (1 + u ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) (fun u ↦ by positivity)
  have harctan_diff : Real.arctan 1 - Real.arctan (1 - c) =
      ∫ u in (1 - c)..1, (1 : ℝ) / (1 + u ^ 2) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ Real.hasDerivAt_arctan x) (hcont.intervalIntegrable _ _)).symm
  have hint_ge : c / 2 ≤ ∫ u in (1 - c)..1, (1 : ℝ) / (1 + u ^ 2) := by
    have hconst : ∫ _ in (1 - c)..1, (1 / 2 : ℝ) = c / 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by linarith)
      (continuous_const.intervalIntegrable _ _) (hcont.intervalIntegrable _ _) ?_
    intro u hu
    have h1 : 1 + u ^ 2 ≤ 2 := by nlinarith [hu.1, hu.2]
    have hpos : 0 < 1 + u ^ 2 := by positivity
    rw [one_div, one_div]
    exact inv_anti₀ hpos h1
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have h1 : (2 / Real.pi) * Real.arctan (1 - c) ≤ 1 / 2 - c / Real.pi := by
    have h2 : Real.arctan (1 - c) ≤ Real.pi / 4 - c / 2 := by
      rw [← Real.arctan_one]; linarith
    have hmul : (2 / Real.pi) * Real.arctan (1 - c) ≤ (2 / Real.pi) * (Real.pi / 4 - c / 2) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have hsimp : (2 / Real.pi) * (Real.pi / 4 - c / 2) = 1 / 2 - c / Real.pi := by
      field_simp; ring
    linarith
  have h2 : c / 10 < c / Real.pi := by
    exact div_lt_div_of_pos_left hc0 hpi_pos (by linarith)
  linarith

/-- Upper-tail bound for standard Cauchy (`0 < c < 1/2`):
`Pr[|Z| > 1 + c] < 1/2 - c/10` (Appendix B, L1107–1111). -/
private theorem cauchyMeasure_abs_gt_one_add_lt {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    (ProbabilityTheory.cauchyMeasure 0 1).real {z : ℝ | 1 + c < |z|} < 1 / 2 - c / 10 := by
  have hcompl : {z : ℝ | 1 + c < |z|} = ({z : ℝ | |z| ≤ 1 + c})ᶜ := by
    ext z; simp [not_le]
  have hm : MeasurableSet {z : ℝ | |z| ≤ 1 + c} :=
    measurableSet_le continuous_abs.measurable measurable_const
  rw [hcompl, probReal_compl_eq_one_sub hm, cauchyMeasure_abs_le_eq_arctan (by linarith)]
  have hcont : Continuous (fun u : ℝ ↦ (1 : ℝ) / (1 + u ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) (fun u ↦ by positivity)
  have harctan_diff : Real.arctan (1 + c) - Real.arctan 1 =
      ∫ u in (1 : ℝ)..(1 + c), (1 : ℝ) / (1 + u ^ 2) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ Real.hasDerivAt_arctan x) (hcont.intervalIntegrable _ _)).symm
  have hint_ge : 4 * c / 13 ≤ ∫ u in (1 : ℝ)..(1 + c), (1 : ℝ) / (1 + u ^ 2) := by
    have hconst : ∫ _ in (1 : ℝ)..(1 + c), (4 / 13 : ℝ) = 4 * c / 13 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by linarith)
      (continuous_const.intervalIntegrable _ _) (hcont.intervalIntegrable _ _) ?_
    intro u hu
    have hu_le : u ≤ 3 / 2 := by linarith [hu.2]
    have h1 : 1 + u ^ 2 ≤ 13 / 4 := by nlinarith [hu.1, hu_le]
    have hpos : 0 < 1 + u ^ 2 := by positivity
    rw [one_div]
    have hinv : (13 / 4 : ℝ)⁻¹ ≤ (1 + u ^ 2)⁻¹ := inv_anti₀ hpos h1
    linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have h1 : 1 - (2 / Real.pi) * Real.arctan (1 + c) ≤ 1 / 2 - (8 * c) / (13 * Real.pi) := by
    have h2 : Real.pi / 4 + 4 * c / 13 ≤ Real.arctan (1 + c) := by
      rw [← Real.arctan_one]; linarith
    have hmul : (2 / Real.pi) * (Real.pi / 4 + 4 * c / 13) ≤ (2 / Real.pi) * Real.arctan (1 + c) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have hsimp : (2 / Real.pi) * (Real.pi / 4 + 4 * c / 13) = 1 / 2 + (8 * c) / (13 * Real.pi) := by
      field_simp; ring
    linarith
  have h2 : c / 10 < (8 * c) / (13 * Real.pi) := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 10) (by positivity)]
    nlinarith
  linarith

/-- 1-stability reduction: for `x ≠ y`, the law of `v ⬝ᵥ (x - y)` under `cauchyVecMeasure d`
equals the pushforward of `cauchyMeasure 0 1` by `l1Dist x y * ·`. -/
theorem cauchyVecMeasure_map_dotProduct_eq {d : ℕ} (x y : Fin d → ℝ) :
    (cauchyVecMeasure d).map (fun v : Fin d → ℝ ↦ v ⬝ᵥ (x - y)) =
      (ProbabilityTheory.cauchyMeasure 0 1).map (fun z : ℝ ↦ l1Dist x y * z) := by
  have hcomm : (fun v : Fin d → ℝ ↦ v ⬝ᵥ (x - y)) = (fun v ↦ (x - y) ⬝ᵥ v) := by
    funext v; exact dotProduct_comm v (x - y)
  rw [hcomm, cauchyVecMeasure, ProbabilityTheory.pi_cauchyMeasure_map_dotProduct (x - y),
    ProbabilityTheory.cauchyMeasure_map_const_mul]
  congr 1
  · simp
  · ext
    simp only [NNReal.coe_sum, coe_nnNorm, Pi.sub_apply, Real.norm_eq_abs, mul_one, l1Dist_eq_sum]
    exact (abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).symm

/-- Helper: measurable dot product `v ↦ v ⬝ᵥ u`. -/
private theorem measurable_dotProduct_right {d : ℕ} (u : Fin d → ℝ) :
    Measurable fun v : Fin d → ℝ ↦ v ⬝ᵥ u := by
  unfold dotProduct
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_pi_apply j).mul measurable_const

/-- Explicit measurable bad-event cover for Lemma 4.1 (`lemma_comparison_bad_cover`):
there exists a measurable set `B ⊆ Fin r → Fin d → ℝ` covering the complement of the `(1 ± c)`
median-approximation event with probability at most `2 * exp(-(r * c^2 / 50))`. -/
theorem lemma_comparison_bad_cover {d r : ℕ} (hr : 1 ≤ r) (x y : Fin d → ℝ) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    ∃ B : Set (Fin r → Fin d → ℝ), MeasurableSet B ∧
      {V : Fin r → Fin d → ℝ |
        ¬ ((1 - c) * l1Dist x y ≤ Cslib.median (fun i ↦ |V i ⬝ᵥ (x - y)|) ∧
           Cslib.median (fun i ↦ |V i ⬝ᵥ (x - y)|) ≤ (1 + c) * l1Dist x y)} ⊆ B ∧
      (cauchyProjMeasure r d).real B ≤ 2 * Real.exp (-((r : ℝ) * c ^ 2 / 50)) := by
  have : IsProbabilityMeasure (cauchyVecMeasure d) := isProbabilityMeasure_cauchyVecMeasure d
  have : IsProbabilityMeasure (cauchyProjMeasure r d) := isProbabilityMeasure_cauchyProjMeasure r d
  set μ := cauchyProjMeasure r d
  by_cases hxy : x = y
  · subst hxy
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    refine ⟨∅, MeasurableSet.empty, ?_, ?_⟩
    · intro V hV
      simp only [Set.mem_ofPred_eq, sub_self, dotProduct_zero, abs_zero, Cslib.median_const,
        l1Dist_self, mul_zero, le_refl, and_self, not_true_eq_false] at hV
    · simp only [measureReal_empty]
      positivity
  · have hdist_pos : 0 < l1Dist x y := l1Dist_pos.mpr hxy
    have hhoeff : ∀ (B : Set (Fin d → ℝ)), MeasurableSet B →
        (cauchyVecMeasure d).real B < 1 / 2 - c / 10 →
        μ.real {V : Fin r → Fin d → ℝ |
            (r : ℝ) / 2 ≤ ∑ i : Fin r, B.indicator (fun _ ↦ (1 : ℝ)) (V i)} ≤
          Real.exp (-((r : ℝ) * c ^ 2 / 50)) := by
      intro B hB_meas hB_prob
      let p := (cauchyVecMeasure d).real B
      let g : (Fin d → ℝ) → ℝ := fun v ↦ B.indicator (fun _ ↦ (1 : ℝ)) v - p
      let A : Fin r → (Fin r → Fin d → ℝ) → ℝ := fun i V ↦ B.indicator (fun _ ↦ (1 : ℝ)) (V i)
      let X : Fin r → (Fin r → Fin d → ℝ) → ℝ := fun i V ↦ g (V i)
      have hm_ind : Measurable (B.indicator (fun _ : Fin d → ℝ ↦ (1 : ℝ))) :=
        measurable_const.indicator hB_meas
      have hindep : iIndepFun X μ :=
        ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin r ↦ cauchyVecMeasure d)
          (X := fun _ ↦ g) fun _ ↦ (hm_ind.sub measurable_const).aemeasurable
      have hmean : ∀ i : Fin r, μ[A i] = p := by
        intro i
        have hmp : MeasurePreserving (Function.eval i) μ (cauchyVecMeasure d) :=
          MeasureTheory.measurePreserving_eval (μ := fun _ : Fin r ↦ cauchyVecMeasure d) i
        have hpre : A i = ((Function.eval i) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) := by
          funext V; rfl
        rw [hpre, integral_indicator_const (1 : ℝ) (hB_meas.preimage (measurable_pi_apply i)),
          smul_eq_mul, mul_one, Measure.real_def,
          hmp.measure_preimage hB_meas.nullMeasurableSet, ← Measure.real_def]
      have hsubG : ∀ i ∈ (Finset.univ : Finset (Fin r)),
          HasSubgaussianMGF (X i) ((1 / 2 : ℝ≥0) ^ 2) μ := by
        intro i _
        have hX_eq : X i = fun V ↦ A i V - μ[A i] := by
          funext V; dsimp only [X]; rw [hmean i]
        rw [hX_eq]
        have hmAi : AEMeasurable (A i) μ := (hm_ind.comp (measurable_pi_apply i)).aemeasurable
        have hIcc : ∀ᵐ V ∂μ, A i V ∈ Set.Icc (0 : ℝ) 1 := Filter.Eventually.of_forall fun V ↦ by
          dsimp only [A, Set.indicator]
          split_ifs <;> simp
        have h := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (a := (0 : ℝ)) (b := 1) hmAi hIcc
        have hnorm : (‖(1 : ℝ) - 0‖₊ / 2 : ℝ≥0) ^ 2 = (1 / 2 : ℝ≥0) ^ 2 := by
          ext; simp
        rwa [hnorm] at h
      have hsub_set : {V : Fin r → Fin d → ℝ | (r : ℝ) / 2 ≤ ∑ i : Fin r, A i V} ⊆
          {V : Fin r → Fin d → ℝ | (r : ℝ) * (c / 10) ≤ ∑ i : Fin r, X i V} := by
        intro V hV
        simp only [Set.mem_ofPred_eq] at hV ⊢
        have hsum : ∑ i : Fin r, X i V = (∑ i : Fin r, A i V) - (r : ℝ) * p := by
          simp only [X, g, A, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
        rw [hsum]
        have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
        nlinarith
      have hmono : μ.real {V | (r : ℝ) / 2 ≤ ∑ i : Fin r, A i V} ≤
          μ.real {V | (r : ℝ) * (c / 10) ≤ ∑ i : Fin r, X i V} :=
        measureReal_mono hsub_set
      have hbound := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
        hindep hsubG (ε := (r : ℝ) * (c / 10)) (by positivity)
      have hcalc : -(((r : ℝ) * (c / 10)) ^ 2) /
          (2 * ∑ _i ∈ (Finset.univ : Finset (Fin r)), (((1 / 2 : ℝ≥0) ^ 2 : ℝ≥0) : ℝ)) =
          -((r : ℝ) * c ^ 2 / 50) := by
        have hr_ne : (r : ℝ) ≠ 0 := by positivity
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
        field_simp
        ring
      have hbound' : μ.real {V | (r : ℝ) * (c / 10) ≤ ∑ i : Fin r, X i V} ≤
          Real.exp (-((r : ℝ) * c ^ 2 / 50)) := by
        simpa only [NNReal.coe_sum, hcalc] using hbound
      exact le_trans hmono hbound'
    let B_lo : Set (Fin d → ℝ) := {v | |v ⬝ᵥ (x - y)| < (1 - c) * l1Dist x y}
    let B_hi : Set (Fin d → ℝ) := {v | (1 + c) * l1Dist x y < |v ⬝ᵥ (x - y)|}
    have hBlo_meas : MeasurableSet B_lo :=
      measurableSet_lt (continuous_abs.measurable.comp (measurable_dotProduct_right (x - y)))
        measurable_const
    have hBhi_meas : MeasurableSet B_hi :=
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (measurable_dotProduct_right (x - y)))
    have hBlo_prob : (cauchyVecMeasure d).real B_lo < 1 / 2 - c / 10 := by
      let S_lo : Set ℝ := {u | |u| < (1 - c) * l1Dist x y}
      have hSlo : MeasurableSet S_lo := measurableSet_lt continuous_abs.measurable measurable_const
      have hpre : B_lo = (fun v : Fin d → ℝ ↦ v ⬝ᵥ (x - y)) ⁻¹' S_lo := rfl
      have h1 : (cauchyVecMeasure d).real B_lo =
          ((cauchyVecMeasure d).map (fun v ↦ v ⬝ᵥ (x - y))).real S_lo := by
        rw [Measure.real_def, Measure.real_def,
          Measure.map_apply (measurable_dotProduct_right (x - y)) hSlo, hpre]
      rw [h1, cauchyVecMeasure_map_dotProduct_eq, Measure.real_def,
        Measure.map_apply (measurable_const_mul (l1Dist x y)) hSlo, ← Measure.real_def]
      have hpre2 : (fun z : ℝ ↦ l1Dist x y * z) ⁻¹' S_lo = {z : ℝ | |z| < 1 - c} := by
        ext z
        simp only [Set.mem_preimage, S_lo, Set.mem_ofPred_eq, abs_mul, abs_of_pos hdist_pos]
        constructor <;> intro h <;> nlinarith
      rw [hpre2]
      exact cauchyMeasure_abs_lt_one_sub_lt hc0 hc1
    have hBhi_prob : (cauchyVecMeasure d).real B_hi < 1 / 2 - c / 10 := by
      let S_hi : Set ℝ := {u | (1 + c) * l1Dist x y < |u|}
      have hShi : MeasurableSet S_hi := measurableSet_lt measurable_const continuous_abs.measurable
      have hpre : B_hi = (fun v : Fin d → ℝ ↦ v ⬝ᵥ (x - y)) ⁻¹' S_hi := rfl
      have h1 : (cauchyVecMeasure d).real B_hi =
          ((cauchyVecMeasure d).map (fun v ↦ v ⬝ᵥ (x - y))).real S_hi := by
        rw [Measure.real_def, Measure.real_def,
          Measure.map_apply (measurable_dotProduct_right (x - y)) hShi, hpre]
      rw [h1, cauchyVecMeasure_map_dotProduct_eq, Measure.real_def,
        Measure.map_apply (measurable_const_mul (l1Dist x y)) hShi, ← Measure.real_def]
      have hpre2 : (fun z : ℝ ↦ l1Dist x y * z) ⁻¹' S_hi = {z : ℝ | 1 + c < |z|} := by
        ext z
        simp only [Set.mem_preimage, S_hi, Set.mem_ofPred_eq, abs_mul, abs_of_pos hdist_pos]
        constructor <;> intro h <;> nlinarith
      rw [hpre2]
      exact cauchyMeasure_abs_gt_one_add_lt hc0 hc1
    let BadLo : Set (Fin r → Fin d → ℝ) :=
      {V | (r : ℝ) / 2 ≤ ∑ i : Fin r, B_lo.indicator (fun _ ↦ (1 : ℝ)) (V i)}
    let BadHi : Set (Fin r → Fin d → ℝ) :=
      {V | (r : ℝ) / 2 ≤ ∑ i : Fin r, B_hi.indicator (fun _ ↦ (1 : ℝ)) (V i)}
    have hBadLo_meas : MeasurableSet BadLo :=
      measurableSet_le measurable_const
        (Finset.measurable_sum Finset.univ fun i _ ↦
          (measurable_const.indicator hBlo_meas).comp (measurable_pi_apply i))
    have hBadHi_meas : MeasurableSet BadHi :=
      measurableSet_le measurable_const
        (Finset.measurable_sum Finset.univ fun i _ ↦
          (measurable_const.indicator hBhi_meas).comp (measurable_pi_apply i))
    refine ⟨BadLo ∪ BadHi, hBadLo_meas.union hBadHi_meas, ?_, ?_⟩
    · intro V hV
      by_contra hnot
      simp only [Set.mem_union, not_or, BadLo, BadHi, Set.mem_ofPred_eq, not_le] at hnot
      obtain ⟨hlo, hhi⟩ := hnot
      apply hV
      refine ⟨Cslib.le_median ?_, Cslib.median_le ?_⟩
      · have hsum_card : ∑ i : Fin r, B_lo.indicator (fun _ ↦ (1 : ℝ)) (V i) =
            ((Finset.univ.filter fun i : Fin r ↦ V i ∈ B_lo).card : ℝ) := by
          classical
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hm : V i ∈ B_lo <;> simp [hm]
        rw [hsum_card] at hlo
        have hcomp : (Finset.univ.filter fun i : Fin r ↦ V i ∈ B_lo).card +
            (Finset.univ.filter fun i : Fin r ↦ (1 - c) * l1Dist x y ≤ |V i ⬝ᵥ (x - y)|).card =
            r := by
          classical
          have hdisj : Disjoint (Finset.univ.filter fun i : Fin r ↦ V i ∈ B_lo)
              (Finset.univ.filter fun i : Fin r ↦ (1 - c) * l1Dist x y ≤ |V i ⬝ᵥ (x - y)|) := by
            rw [Finset.disjoint_filter]
            intro i _ h1 h2; exact not_le_of_gt h1 h2
          have hunion : (Finset.univ.filter fun i : Fin r ↦ V i ∈ B_lo) ∪
              (Finset.univ.filter fun i : Fin r ↦ (1 - c) * l1Dist x y ≤ |V i ⬝ᵥ (x - y)|) =
              Finset.univ := by
            ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              B_lo, Set.mem_ofPred_eq, iff_true]
            exact lt_or_ge _ _
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
        simp only [Fintype.card_fin]
        have hlt_nat : 2 * (Finset.univ.filter fun i : Fin r ↦ V i ∈ B_lo).card < r := by
          have : (2 * ((Finset.univ.filter fun i : Fin r ↦ V i ∈ B_lo).card : ℝ)) < (r : ℝ) := by
            linarith
          exact_mod_cast this
        omega
      · have hsum_card : ∑ i : Fin r, B_hi.indicator (fun _ ↦ (1 : ℝ)) (V i) =
            ((Finset.univ.filter fun i : Fin r ↦ V i ∈ B_hi).card : ℝ) := by
          classical
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hm : V i ∈ B_hi <;> simp [hm]
        rw [hsum_card] at hhi
        have hcomp : (Finset.univ.filter fun i : Fin r ↦ V i ∈ B_hi).card +
            (Finset.univ.filter fun i : Fin r ↦ |V i ⬝ᵥ (x - y)| ≤ (1 + c) * l1Dist x y).card =
            r := by
          classical
          have hdisj : Disjoint (Finset.univ.filter fun i : Fin r ↦ V i ∈ B_hi)
              (Finset.univ.filter fun i : Fin r ↦ |V i ⬝ᵥ (x - y)| ≤ (1 + c) * l1Dist x y) := by
            rw [Finset.disjoint_filter]
            intro i _ h1 h2; exact not_le_of_gt h1 h2
          have hunion : (Finset.univ.filter fun i : Fin r ↦ V i ∈ B_hi) ∪
              (Finset.univ.filter fun i : Fin r ↦ |V i ⬝ᵥ (x - y)| ≤ (1 + c) * l1Dist x y) =
              Finset.univ := by
            ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              B_hi, Set.mem_ofPred_eq, iff_true]
            exact (le_or_gt _ _).symm
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
        simp only [Fintype.card_fin]
        have hlt_nat : 2 * (Finset.univ.filter fun i : Fin r ↦ V i ∈ B_hi).card < r := by
          have : (2 * ((Finset.univ.filter fun i : Fin r ↦ V i ∈ B_hi).card : ℝ)) < (r : ℝ) := by
            linarith
          exact_mod_cast this
        omega
    · have hunion : μ.real (BadLo ∪ BadHi) ≤ μ.real BadLo + μ.real BadHi :=
        measureReal_union_le BadLo BadHi
      have hlo_b := hhoeff B_lo hBlo_meas hBlo_prob
      have hhi_b := hhoeff B_hi hBhi_meas hBhi_prob
      linarith

/-- **Lemma 4.1 & Appendix B (`lemma_comparison`, L745–747 & L1103–1119)**:
For any `x, y ∈ ℝ^d`, `0 < c < 1/2`, and `r ≥ 1`, when `v_1, ..., v_r ~ (Cauchy(0, 1))^d` i.i.d.,
`Cslib.median (fun i ↦ |v_i ⬝ᵥ (x - y)|) ∈ [(1 - c) ‖x - y‖₁, (1 + c) ‖x - y‖₁]`
with probability at least `1 - 2 * exp(-(r * c^2 / 50))`. -/
theorem lemma_comparison {d r : ℕ} (hr : 1 ≤ r) (x y : Fin d → ℝ) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    1 - 2 * Real.exp (-((r : ℝ) * c ^ 2 / 50)) ≤
      (cauchyProjMeasure r d).real
        {V : Fin r → Fin d → ℝ |
          (1 - c) * l1Dist x y ≤ Cslib.median (fun i ↦ |V i ⬝ᵥ (x - y)|) ∧
          Cslib.median (fun i ↦ |V i ⬝ᵥ (x - y)|) ≤ (1 + c) * l1Dist x y} := by
  have : IsProbabilityMeasure (cauchyProjMeasure r d) := isProbabilityMeasure_cauchyProjMeasure r d
  obtain ⟨B, hB_meas, hB_sub, hB_le⟩ := lemma_comparison_bad_cover hr x y hc0 hc1
  have hcompl : Bᶜ ⊆ {V : Fin r → Fin d → ℝ |
      (1 - c) * l1Dist x y ≤ Cslib.median (fun i ↦ |V i ⬝ᵥ (x - y)|) ∧
      Cslib.median (fun i ↦ |V i ⬝ᵥ (x - y)|) ≤ (1 + c) * l1Dist x y} := by
    intro V hV; by_contra hnot; exact hV (hB_sub hnot)
  have h1 := measureReal_mono (μ := cauchyProjMeasure r d) hcompl
  rw [probReal_compl_eq_one_sub hB_meas] at h1
  linarith


end Papers.arxiv_2505_08957

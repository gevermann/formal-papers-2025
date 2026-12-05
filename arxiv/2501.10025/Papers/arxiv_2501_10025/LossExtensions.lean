module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liu, Matey Neykov, "Robust density
   estimation over star-shaped density classes", arXiv:2501.10025,
   https://arxiv.org/abs/2501.10025. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10025.MinimaxRate

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Kernel.Composition.CompMap

/-!
# Extensions to Proper Estimators, KL Divergences, and Squared Hellinger Loss (`arxiv-2501.10025`)

Formalizes the Remark (`main.tex:598-600`) extending the robust
minimax rate (`MinimaxRate.lean`) to **proper** estimators valued in the density class
`↥(toL2MemSet μ F)` under:

1. Squared $L_2(\mu)$ loss (`l2SqLossProper`),
2. Forward Kullback–Leibler divergence (`klLossProper`),
3. Reverse Kullback–Leibler divergence (`klRevLossProper`),
4. Squared Hellinger distance (`hellingerSqLossProper`).

## Main declarations

- Proper loss functions and Borel measurability: `l2SqLossProper`, `measurable_l2SqLossProper`,
  `klLossProper`, `measurable_klLossProper`, `klRevLossProper`, `measurable_klRevLossProper`,
  `hellingerSqLossProper`, `measurable_hellingerSqLossProper`.
- Proper minimax risks and transfer lemmas: `corruptedProperKernelRisk`,
  `robustProperMinimaxRiskDet`, `robustProperMinimaxRiskRand`, `uncorruptedProperMinimaxRisk`,
  `robustProperMinimaxRiskDet_le_robustProperMinimaxRiskRand`,
  `robustMinimaxRiskDet_le_robustProperMinimaxRiskDet`,
  `robustMinimaxRiskRand_le_robustProperMinimaxRiskRand`, `sieveEstimatorProperL2`,
  `sieveEstimatorProperKernel`, `corruptedProperKernelRisk_sieveEstimatorProperKernel`,
  `corruptedProperKernelRisk_le_mul_of_pointwise`, `robust_proper_minimax_risk_mono`.
- Pointwise `ENNReal` equivalences and minimax rate theorems: `klLossProper_equiv_l2SqLossProper`,
  `klRevLossProper_equiv_l2SqLossProper`, `hellingerSqLossProper_equiv_l2SqLossProper`,
  `robust_minimax_rate_proper_l2`, `robust_minimax_rate_kl`, `robust_minimax_rate_kl_rev`,
  `robust_minimax_rate_hellinger`, `loss_extensions_nonvacuity`.

## Source correspondence

Formalizes Remark (`main.tex:598-600`) of `arXiv:2501.10025v1` using the KL–$L_2$ and
Hellinger–$L_2$ equivalences from `KLEquivalence.lean` and the optimal minimax rate from
`MinimaxRate.lean`.

## Formalization Notes

None in this module; all results are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2501_10025

/-! ### 1. Proper Loss Functions and Borel Measurability on `↥(toL2MemSet μ F)` -/

section ProperLosses

variable {B : Type*} [MeasurableSpace B]

private lemma abs_log_div_le_div_alpha {α a b : ℝ} (hα : 0 < α) (ha : α ≤ a) (hb : α ≤ b) :
    |Real.log (b / a)| ≤ |a - b| / α := by
  have ha0 : 0 < a := lt_of_lt_of_le hα ha
  have hb0 : 0 < b := lt_of_lt_of_le hα hb
  rw [abs_le]
  have h1 : Real.log (b / a) ≤ |a - b| / α := by
    calc Real.log (b / a)
        ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
      _ = (b - a) / a := by field_simp [ha0.ne']
      _ ≤ |a - b| / a := by
          rw [abs_sub_comm]; exact div_le_div_of_nonneg_right (le_abs_self _) ha0.le
      _ ≤ |a - b| / α := div_le_div_of_nonneg_left (abs_nonneg _) hα ha
  have h2 : -(|a - b| / α) ≤ Real.log (b / a) := by
    have hinv : Real.log (a / b) = -Real.log (b / a) := by
      rw [Real.log_div ha0.ne' hb0.ne', Real.log_div hb0.ne' ha0.ne']; ring
    have h3 : Real.log (a / b) ≤ |a - b| / α := by
      calc Real.log (a / b)
          ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
        _ = (a - b) / b := by field_simp [hb0.ne']
        _ ≤ |a - b| / b := div_le_div_of_nonneg_right (le_abs_self _) hb0.le
        _ ≤ |a - b| / α := div_le_div_of_nonneg_left (abs_nonneg _) hα hb
    linarith
  exact ⟨h2, h1⟩

private lemma abs_log_div_le_log_beta_div_alpha {α β a c : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (ha : α ≤ a ∧ a ≤ β) (hc : α ≤ c ∧ c ≤ β) :
    |Real.log (a / c)| ≤ Real.log (β / α) := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have ha0 : 0 < a := lt_of_lt_of_le hα ha.1
  have hc0 : 0 < c := lt_of_lt_of_le hα hc.1
  have hlo : α / β ≤ a / c :=
    (div_le_div_of_nonneg_left hα.le hc0 hc.2).trans (div_le_div_of_nonneg_right ha.1 hc0.le)
  have hhi : a / c ≤ β / α :=
    (div_le_div_of_nonneg_right ha.2 hc0.le).trans (div_le_div_of_nonneg_left hβ.le hα hc.1)
  have hlog_lo : -Real.log (β / α) ≤ Real.log (a / c) := by
    have hinv : Real.log (α / β) = -Real.log (β / α) := by
      rw [Real.log_div hα.ne' hβ.ne', Real.log_div hβ.ne' hα.ne']; ring
    rw [← hinv]
    exact Real.log_le_log (div_pos hα hβ) hlo
  have hlog_hi : Real.log (a / c) ≤ Real.log (β / α) :=
    Real.log_le_log (div_pos ha0 hc0) hhi
  exact abs_le.mpr ⟨hlog_lo, hlog_hi⟩

private lemma abs_mul_log_sub_le {α β a b c : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (ha : α ≤ a ∧ a ≤ β) (hb : α ≤ b ∧ b ≤ β) (hc : α ≤ c ∧ c ≤ β) :
    |a * Real.log (a / c) - b * Real.log (b / c)| ≤ (1 + Real.log (β / α)) * |a - b| := by
  have haux : ∀ {u v : ℝ}, α ≤ u ∧ u ≤ β → α ≤ v ∧ v ≤ β → v ≤ u →
      |u * Real.log (u / c) - v * Real.log (v / c)| ≤ (1 + Real.log (β / α)) * |u - v| := by
    intro u v hu hv hvu
    have hu0 : 0 < u := lt_of_lt_of_le hα hu.1
    have hv0 : 0 < v := lt_of_lt_of_le hα hv.1
    have hc0 : 0 < c := lt_of_lt_of_le hα hc.1
    have hsplit : u * Real.log (u / c) - v * Real.log (v / c) =
        (u - v) * Real.log (u / c) + v * Real.log (u / v) := by
      rw [Real.log_div hu0.ne' hc0.ne', Real.log_div hv0.ne' hc0.ne', Real.log_div hu0.ne' hv0.ne']
      ring
    have h1le : 1 ≤ u / v := (one_le_div hv0).mpr hvu
    have hlog_nn : 0 ≤ Real.log (u / v) := Real.log_nonneg h1le
    have hvlog_le : v * Real.log (u / v) ≤ u - v := by
      have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hu0 hv0)) hv0.le
      refine h.trans_eq ?_
      field_simp [hv0.ne']
    have hvlog_abs : |v * Real.log (u / v)| ≤ |u - v| := by
      rw [abs_of_nonneg (mul_nonneg hv0.le hlog_nn), abs_of_nonneg (sub_nonneg.mpr hvu)]
      exact hvlog_le
    have hlog_u := abs_log_div_le_log_beta_div_alpha hα hαβ hu hc
    calc |u * Real.log (u / c) - v * Real.log (v / c)|
        = |(u - v) * Real.log (u / c) + v * Real.log (u / v)| := by rw [hsplit]
      _ ≤ |(u - v) * Real.log (u / c)| + |v * Real.log (u / v)| := abs_add_le _ _
      _ = |u - v| * |Real.log (u / c)| + |v * Real.log (u / v)| := by rw [abs_mul]
      _ ≤ |u - v| * Real.log (β / α) + |u - v| :=
          add_le_add (mul_le_mul_of_nonneg_left hlog_u (abs_nonneg _)) hvlog_abs
      _ = (1 + Real.log (β / α)) * |u - v| := by ring
  rcases le_total b a with hba | hab
  · exact haux ha hb hba
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact haux hb ha hab

/-- Proper squared $L_2(\mu)$ loss on `↥(toL2MemSet μ F)`. -/
noncomputable def l2SqLossProper (μ : Measure B) [IsFiniteMeasure μ] {α β : ℝ} (hα : 0 ≤ α)
    {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) (f : F)
    (y : ↥(toL2MemSet μ F)) : ℝ≥0∞ :=
  l2SqLoss μ (toL2Member μ f.1 (memLp_two_of_mem_ambientDensityClass hα (hF f.2))) y.1

lemma l2SqLossProper_def (μ : Measure B) [IsFiniteMeasure μ] {α β : ℝ} (hα : 0 ≤ α)
    {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) (f : F)
    (y : ↥(toL2MemSet μ F)) :
    l2SqLossProper μ hα hF f y =
      l2SqLoss μ (toL2Member μ f.1 (memLp_two_of_mem_ambientDensityClass hα (hF f.2))) y.1 := by
  rfl

lemma l2SqLossProper_eq_ofReal (μ : Measure B) [IsFiniteMeasure μ] {α β : ℝ} (hα : 0 ≤ α)
    {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) (f : F)
    (y : ↥(toL2MemSet μ F)) :
    l2SqLossProper μ hα hF f y = ENNReal.ofReal (l2Norm μ (f.1 - y.1.toFun) ^ 2) := by
  rw [l2SqLossProper_def, l2SqLoss_def, dist_comm, dist_l2Member_eq, toL2Member_toFun]

/-- `l2SqLossProper μ hα hF f` is Borel measurable on `↥(toL2MemSet μ F)`. -/
theorem measurable_l2SqLossProper (μ : Measure B) [IsFiniteMeasure μ] {α β : ℝ} (hα : 0 ≤ α)
    {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) (f : F) :
    Measurable (l2SqLossProper μ hα hF f) :=
  (measurable_l2SqLoss μ _).comp measurable_subtype_coe

/-- Proper forward Kullback–Leibler divergence loss $d_{\mathrm{KL}}(f \| \hat{f})$ on
`↥(toL2MemSet μ F)`. -/
noncomputable def klLossProper (μ : Measure B) {F : Set (B → ℝ)} (f : F)
    (y : ↥(toL2MemSet μ F)) : ℝ≥0∞ :=
  klDiv (densityMeasure μ f.1) (densityMeasure μ y.1.toFun)

lemma klLossProper_def (μ : Measure B) {F : Set (B → ℝ)} (f : F) (y : ↥(toL2MemSet μ F)) :
    klLossProper μ f y = klDiv (densityMeasure μ f.1) (densityMeasure μ y.1.toFun) := by rfl

private lemma klLossProper_eq_ofReal {μ : Measure B} [IsFiniteMeasure μ] {α β : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    (f : F) (y : ↥(toL2MemSet μ F)) :
    klLossProper μ f y = ENNReal.ofReal (densityKLDiv μ f.1 y.1.toFun) := by
  rw [klLossProper_def, ← toReal_klDiv_densityMeasure_eq hα hαβ (hF f.2) (hF y.2),
    ENNReal.ofReal_toReal (klDiv_densityMeasure_ne_top hα hαβ (hF f.2) (hF y.2))]

/-- Forward KL divergence `y ↦ klLossProper μ f y` is Borel measurable on `↥(toL2MemSet μ F)` via
`(β / α)`-Lipschitz continuity in the $L_2(\mu)$ pseudometric. -/
theorem measurable_klLossProper {μ : Measure B} [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) (f : F) :
    Measurable (klLossProper μ f) := by
  have : BorelSpace ↥(toL2MemSet μ F) := inferInstance
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have heq : klLossProper μ f = fun y ↦ ENNReal.ofReal (densityKLDiv μ f.1 y.1.toFun) :=
    funext fun y ↦ klLossProper_eq_ofReal hα hαβ hF f y
  rw [heq]
  have hlip : LipschitzWith ⟨β / α, by positivity⟩
      (fun y : ↥(toL2MemSet μ F) ↦ densityKLDiv μ f.1 y.1.toFun) := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [Real.dist_eq, densityKLDiv_def, densityKLDiv_def]
    have hf := hF f.2; have hg₁ := hF y₁.2; have hg₂ := hF y₂.2
    have hi₁ := integrable_densityKL_integrand hα hαβ hf hg₁
    have hi₂ := integrable_densityKL_integrand hα hαβ hf hg₂
    have hmem : MemLp (y₁.1.toFun - y₂.1.toFun) 2 μ := y₁.1.memLp.sub y₂.1.memLp
    have hsub : (∫ x, f.1 x * Real.log (f.1 x / y₁.1.toFun x) ∂μ) -
        (∫ x, f.1 x * Real.log (f.1 x / y₂.1.toFun x) ∂μ) =
        ∫ x, f.1 x * Real.log (y₂.1.toFun x / y₁.1.toFun x) ∂μ := by
      rw [← integral_sub hi₁ hi₂]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      have hfx : 0 < f.1 x := lt_of_lt_of_le hα (hf.2.1 x).1
      have hg₁x : 0 < y₁.1.toFun x := lt_of_lt_of_le hα (hg₁.2.1 x).1
      have hg₂x : 0 < y₂.1.toFun x := lt_of_lt_of_le hα (hg₂.2.1 x).1
      rw [Real.log_div hfx.ne' hg₁x.ne', Real.log_div hfx.ne' hg₂x.ne',
        Real.log_div hg₂x.ne' hg₁x.ne']
      ring
    rw [hsub]
    have habs_int : Integrable (fun x ↦ (β / α) * |y₁.1.toFun x - y₂.1.toFun x|) μ :=
      (hmem.integrable one_le_two).abs.const_mul (β / α)
    calc |∫ x, f.1 x * Real.log (y₂.1.toFun x / y₁.1.toFun x) ∂μ|
        ≤ ∫ x, |f.1 x * Real.log (y₂.1.toFun x / y₁.1.toFun x)| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, (β / α) * |y₁.1.toFun x - y₂.1.toFun x| ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) habs_int
            (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [abs_mul, abs_of_nonneg (hα.le.trans (hf.2.1 x).1)]
          have hl := abs_log_div_le_div_alpha hα (hg₁.2.1 x).1 (hg₂.2.1 x).1
          calc f.1 x * |Real.log (y₂.1.toFun x / y₁.1.toFun x)|
              ≤ β * (|y₁.1.toFun x - y₂.1.toFun x| / α) :=
                mul_le_mul (hf.2.1 x).2 hl (abs_nonneg _) hβ.le
            _ = (β / α) * |y₁.1.toFun x - y₂.1.toFun x| := by ring
      _ = (β / α) * ∫ x, |y₁.1.toFun x - y₂.1.toFun x| ∂μ := integral_const_mul _ _
      _ ≤ (β / α) * l2Norm μ (y₁.1.toFun - y₂.1.toFun) :=
          mul_le_mul_of_nonneg_left (by simpa [Pi.sub_apply] using integral_abs_le_l2Norm hmem)
            (by positivity)
      _ = (β / α) * dist y₁ y₂ := rfl
  exact hlip.continuous.measurable.ennreal_ofReal

/-- Proper reverse Kullback–Leibler divergence loss $d_{\mathrm{KL}}(\hat{f} \| f)$ on
`↥(toL2MemSet μ F)`. -/
noncomputable def klRevLossProper (μ : Measure B) {F : Set (B → ℝ)} (f : F)
    (y : ↥(toL2MemSet μ F)) : ℝ≥0∞ :=
  klDiv (densityMeasure μ y.1.toFun) (densityMeasure μ f.1)

lemma klRevLossProper_def (μ : Measure B) {F : Set (B → ℝ)} (f : F) (y : ↥(toL2MemSet μ F)) :
    klRevLossProper μ f y = klDiv (densityMeasure μ y.1.toFun) (densityMeasure μ f.1) := by rfl

private lemma klRevLossProper_eq_ofReal {μ : Measure B} [IsFiniteMeasure μ] {α β : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    (f : F) (y : ↥(toL2MemSet μ F)) :
    klRevLossProper μ f y = ENNReal.ofReal (densityKLDiv μ y.1.toFun f.1) := by
  rw [klRevLossProper_def, ← toReal_klDiv_densityMeasure_eq hα hαβ (hF y.2) (hF f.2),
    ENNReal.ofReal_toReal (klDiv_densityMeasure_ne_top hα hαβ (hF y.2) (hF f.2))]

/-- Reverse KL divergence `y ↦ klRevLossProper μ f y` is Borel measurable on `↥(toL2MemSet μ F)`
via `(1 + log (β / α))`-Lipschitz continuity in the $L_2(\mu)$ pseudometric. -/
theorem measurable_klRevLossProper {μ : Measure B} [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) (f : F) :
    Measurable (klRevLossProper μ f) := by
  have : BorelSpace ↥(toL2MemSet μ F) := inferInstance
  have hlog_nn : 0 ≤ Real.log (β / α) := Real.log_nonneg ((one_le_div hα).mpr hαβ)
  have hL_nn : 0 ≤ 1 + Real.log (β / α) := by linarith
  have heq : klRevLossProper μ f = fun y ↦ ENNReal.ofReal (densityKLDiv μ y.1.toFun f.1) :=
    funext fun y ↦ klRevLossProper_eq_ofReal hα hαβ hF f y
  rw [heq]
  have hlip : LipschitzWith ⟨1 + Real.log (β / α), hL_nn⟩
      (fun y : ↥(toL2MemSet μ F) ↦ densityKLDiv μ y.1.toFun f.1) := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [Real.dist_eq, densityKLDiv_def, densityKLDiv_def]
    have hf := hF f.2; have hg₁ := hF y₁.2; have hg₂ := hF y₂.2
    have hi₁ := integrable_densityKL_integrand hα hαβ hg₁ hf
    have hi₂ := integrable_densityKL_integrand hα hαβ hg₂ hf
    have hmem : MemLp (y₁.1.toFun - y₂.1.toFun) 2 μ := y₁.1.memLp.sub y₂.1.memLp
    rw [← integral_sub hi₁ hi₂]
    have habs_int : Integrable (fun x ↦ (1 + Real.log (β / α)) * |y₁.1.toFun x - y₂.1.toFun x|) μ :=
      (hmem.integrable one_le_two).abs.const_mul _
    calc |∫ x, (y₁.1.toFun x * Real.log (y₁.1.toFun x / f.1 x) -
            y₂.1.toFun x * Real.log (y₂.1.toFun x / f.1 x)) ∂μ|
        ≤ ∫ x, |y₁.1.toFun x * Real.log (y₁.1.toFun x / f.1 x) -
            y₂.1.toFun x * Real.log (y₂.1.toFun x / f.1 x)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, (1 + Real.log (β / α)) * |y₁.1.toFun x - y₂.1.toFun x| ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) habs_int
            (ae_of_all _ fun x ↦
              abs_mul_log_sub_le hα hαβ (hg₁.2.1 x) (hg₂.2.1 x) (hf.2.1 x))
      _ = (1 + Real.log (β / α)) * ∫ x, |y₁.1.toFun x - y₂.1.toFun x| ∂μ := integral_const_mul _ _
      _ ≤ (1 + Real.log (β / α)) * l2Norm μ (y₁.1.toFun - y₂.1.toFun) :=
          mul_le_mul_of_nonneg_left
            (by simpa [Pi.sub_apply] using integral_abs_le_l2Norm hmem) hL_nn
      _ = (1 + Real.log (β / α)) * dist y₁ y₂ := rfl
  exact hlip.continuous.measurable.ennreal_ofReal

/-- Proper squared Hellinger distance loss $H^2(P_f, P_{\hat{f}})$ on `↥(toL2MemSet μ F)`. -/
noncomputable def hellingerSqLossProper (μ : Measure B) {F : Set (B → ℝ)} (f : F)
    (y : ↥(toL2MemSet μ F)) : ℝ≥0∞ :=
  ENNReal.ofReal (hellingerSq (densityMeasure μ f.1) (densityMeasure μ y.1.toFun))

lemma hellingerSqLossProper_def (μ : Measure B) {F : Set (B → ℝ)} (f : F)
    (y : ↥(toL2MemSet μ F)) :
    hellingerSqLossProper μ f y =
      ENNReal.ofReal (hellingerSq (densityMeasure μ f.1) (densityMeasure μ y.1.toFun)) := by rfl

/-- Squared Hellinger loss `y ↦ hellingerSqLossProper μ f y` is Borel measurable on
`↥(toL2MemSet μ F)` via `2 * √(β / α)`-Lipschitz continuity in the $L_2(\mu)$ pseudometric. -/
theorem measurable_hellingerSqLossProper {μ : Measure B} [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) (f : F) :
    Measurable (hellingerSqLossProper μ f) := by
  have : BorelSpace ↥(toL2MemSet μ F) := inferInstance
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hL_nn : 0 ≤ 2 * Real.sqrt (β / α) := by positivity
  have hlip : LipschitzWith ⟨2 * Real.sqrt (β / α), hL_nn⟩
      (fun y : ↥(toL2MemSet μ F) ↦
        hellingerSq (densityMeasure μ f.1) (densityMeasure μ y.1.toFun)) := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    have hf := hF f.2; have hg₁ := hF y₁.2; have hg₂ := hF y₂.2
    rw [Real.dist_eq, hellingerSq_densityMeasure_eq hα.le hf hg₁,
      hellingerSq_densityMeasure_eq hα.le hf hg₂]
    have hint_sq : ∀ {g : B → ℝ}, g ∈ ambientDensityClass μ α β →
        Integrable (fun x ↦ (Real.sqrt (f.1 x) - Real.sqrt (g x)) ^ 2) μ := fun {g} hg ↦ by
      refine Integrable.of_bound ((hf.1.sqrt.sub hg.1.sqrt).pow_const 2).aestronglyMeasurable
        ((2 * Real.sqrt β) ^ 2) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ?_) 2
      have hsf := Real.sqrt_le_sqrt (hf.2.1 x).2
      have hsg := Real.sqrt_le_sqrt (hg.2.1 x).2
      exact ⟨by linarith [Real.sqrt_nonneg (f.1 x)], by linarith [Real.sqrt_nonneg (g x)]⟩
    rw [← integral_sub (hint_sq hg₁) (hint_sq hg₂)]
    have hmem : MemLp (y₁.1.toFun - y₂.1.toFun) 2 μ := y₁.1.memLp.sub y₂.1.memLp
    have habs_int : Integrable (fun x ↦ 2 * Real.sqrt (β / α) * |y₁.1.toFun x - y₂.1.toFun x|) μ :=
      (hmem.integrable one_le_two).abs.const_mul _
    calc |∫ x, ((Real.sqrt (f.1 x) - Real.sqrt (y₁.1.toFun x)) ^ 2 -
            (Real.sqrt (f.1 x) - Real.sqrt (y₂.1.toFun x)) ^ 2) ∂μ|
        ≤ ∫ x, |(Real.sqrt (f.1 x) - Real.sqrt (y₁.1.toFun x)) ^ 2 -
            (Real.sqrt (f.1 x) - Real.sqrt (y₂.1.toFun x)) ^ 2| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, 2 * Real.sqrt (β / α) * |y₁.1.toFun x - y₂.1.toFun x| ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) habs_int
            (ae_of_all _ fun x ↦ ?_)
          dsimp only
          have hsf := Real.sqrt_le_sqrt (hf.2.1 x).2
          have hsg₁_hi := Real.sqrt_le_sqrt (hg₁.2.1 x).2
          have hsg₂_hi := Real.sqrt_le_sqrt (hg₂.2.1 x).2
          have hsg₁_lo := Real.sqrt_le_sqrt (hg₁.2.1 x).1
          have hsg₂_lo := Real.sqrt_le_sqrt (hg₂.2.1 x).1
          have hsum_ge : 2 * Real.sqrt α ≤ Real.sqrt (y₁.1.toFun x) + Real.sqrt (y₂.1.toFun x) := by
            linarith
          have hsum_pos : 0 < Real.sqrt (y₁.1.toFun x) + Real.sqrt (y₂.1.toFun x) := by
            linarith [Real.sqrt_pos.mpr hα]
          have hfac : (Real.sqrt (f.1 x) - Real.sqrt (y₁.1.toFun x)) ^ 2 -
              (Real.sqrt (f.1 x) - Real.sqrt (y₂.1.toFun x)) ^ 2 =
              (Real.sqrt (y₂.1.toFun x) - Real.sqrt (y₁.1.toFun x)) *
                (2 * Real.sqrt (f.1 x) - Real.sqrt (y₁.1.toFun x) - Real.sqrt (y₂.1.toFun x)) := by
            ring
          have hdiff_abs : |Real.sqrt (y₂.1.toFun x) - Real.sqrt (y₁.1.toFun x)| ≤
              |y₁.1.toFun x - y₂.1.toFun x| / (2 * Real.sqrt α) := by
            have hid : (Real.sqrt (y₁.1.toFun x) - Real.sqrt (y₂.1.toFun x)) *
                (Real.sqrt (y₁.1.toFun x) + Real.sqrt (y₂.1.toFun x)) =
                y₁.1.toFun x - y₂.1.toFun x := by
              nlinarith [Real.sq_sqrt (hα.le.trans (hg₁.2.1 x).1),
                Real.sq_sqrt (hα.le.trans (hg₂.2.1 x).1)]
            rw [abs_sub_comm,
              show |Real.sqrt (y₁.1.toFun x) - Real.sqrt (y₂.1.toFun x)| =
                |y₁.1.toFun x - y₂.1.toFun x| /
                  (Real.sqrt (y₁.1.toFun x) + Real.sqrt (y₂.1.toFun x)) by
                rw [eq_div_iff hsum_pos.ne', ← abs_of_pos hsum_pos, ← abs_mul, hid]]
            exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hsum_ge
          have hbd_sum :
              |2 * Real.sqrt (f.1 x) - Real.sqrt (y₁.1.toFun x) - Real.sqrt (y₂.1.toFun x)| ≤
                4 * Real.sqrt β := by
            rw [abs_le]
            exact ⟨by linarith [Real.sqrt_nonneg (f.1 x), Real.sqrt_nonneg β],
              by linarith [Real.sqrt_nonneg (y₁.1.toFun x), Real.sqrt_nonneg (y₂.1.toFun x),
                Real.sqrt_nonneg β]⟩
          rw [hfac, abs_mul]
          calc |Real.sqrt (y₂.1.toFun x) - Real.sqrt (y₁.1.toFun x)| *
                |2 * Real.sqrt (f.1 x) - Real.sqrt (y₁.1.toFun x) - Real.sqrt (y₂.1.toFun x)|
              ≤ (|y₁.1.toFun x - y₂.1.toFun x| / (2 * Real.sqrt α)) * (4 * Real.sqrt β) :=
                mul_le_mul hdiff_abs hbd_sum (abs_nonneg _) (by positivity)
            _ = 2 * Real.sqrt (β / α) * |y₁.1.toFun x - y₂.1.toFun x| := by
                rw [Real.sqrt_div hβ.le]
                have hsqα : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
                field_simp [hsqα]
                ring
      _ = 2 * Real.sqrt (β / α) * ∫ x, |y₁.1.toFun x - y₂.1.toFun x| ∂μ := integral_const_mul _ _
      _ ≤ 2 * Real.sqrt (β / α) * l2Norm μ (y₁.1.toFun - y₂.1.toFun) :=
          mul_le_mul_of_nonneg_left
            (by simpa [Pi.sub_apply] using integral_abs_le_l2Norm hmem) hL_nn
      _ = 2 * Real.sqrt (β / α) * dist y₁ y₂ := rfl
  exact hlip.continuous.measurable.ennreal_ofReal

end ProperLosses

/-! ### 2. Proper Minimax Risks, Kernel Transfer, and Sieve Factorization -/

section ProperRisks

variable {B : Type*} [MeasurableSpace B]

/-- Expected risk under a proper loss `ℓ : F → ↥(toL2MemSet μ F) → ℝ≥0∞` of a proper Markov-kernel
estimator `κ_est : Kernel (Fin N → B) ↥(toL2MemSet μ F)` under corruption `κ_c`. -/
noncomputable def corruptedProperKernelRisk (μ : Measure B) (F : Set (B → ℝ)) (N : ℕ)
    (ℓ : F → ↥(toL2MemSet μ F) → ℝ≥0∞)
    (κ_est : Kernel (Fin N → B) ↥(toL2MemSet μ F))
    (κ_c : Kernel (Fin N → B) (Fin N → B)) (f : F) : ℝ≥0∞ :=
  ∫⁻ y : ↥(toL2MemSet μ F), ℓ f y ∂((κ_est ∘ₖ κ_c) ∘ₘ iidDensityProduct μ f.1 N)

lemma corruptedProperKernelRisk_def (μ : Measure B) (F : Set (B → ℝ)) (N : ℕ)
    (ℓ : F → ↥(toL2MemSet μ F) → ℝ≥0∞)
    (κ_est : Kernel (Fin N → B) ↥(toL2MemSet μ F))
    (κ_c : Kernel (Fin N → B) (Fin N → B)) (f : F) :
    corruptedProperKernelRisk μ F N ℓ κ_est κ_c f =
      ∫⁻ y : ↥(toL2MemSet μ F), ℓ f y ∂((κ_est ∘ₖ κ_c) ∘ₘ iidDensityProduct μ f.1 N) := by rfl

/-- Robust proper minimax risk over proper Markov-kernel estimators and deterministic
`ε`-corruptions. -/
noncomputable def robustProperMinimaxRiskDet (μ : Measure B) (F : Set (B → ℝ)) (N : ℕ) (ε : ℝ)
    (ℓ : F → ↥(toL2MemSet μ F) → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (κ_est : Kernel (Fin N → B) ↥(toL2MemSet μ F)) (_ : IsMarkovKernel κ_est),
    ⨆ (f : F) (c : (Fin N → B) → (Fin N → B)) (hc : IsDetCorrupt N ε c),
      corruptedProperKernelRisk μ F N ℓ κ_est (Kernel.deterministic c hc.1) f

lemma robustProperMinimaxRiskDet_def (μ : Measure B) (F : Set (B → ℝ)) (N : ℕ) (ε : ℝ)
    (ℓ : F → ↥(toL2MemSet μ F) → ℝ≥0∞) :
    robustProperMinimaxRiskDet μ F N ε ℓ =
      ⨅ (κ_est : Kernel (Fin N → B) ↥(toL2MemSet μ F)) (_ : IsMarkovKernel κ_est),
        ⨆ (f : F) (c : (Fin N → B) → (Fin N → B)) (hc : IsDetCorrupt N ε c),
          corruptedProperKernelRisk μ F N ℓ κ_est (Kernel.deterministic c hc.1) f := by rfl

/-- Robust proper minimax risk over proper Markov-kernel estimators and randomized
`ε`-corruptions. -/
noncomputable def robustProperMinimaxRiskRand (μ : Measure B) (F : Set (B → ℝ)) (N : ℕ) (ε : ℝ)
    (ℓ : F → ↥(toL2MemSet μ F) → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (κ_est : Kernel (Fin N → B) ↥(toL2MemSet μ F)) (_ : IsMarkovKernel κ_est),
    ⨆ (f : F) (κ_c : Kernel (Fin N → B) (Fin N → B)) (_ : IsRandCorrupt N ε κ_c),
      corruptedProperKernelRisk μ F N ℓ κ_est κ_c f

lemma robustProperMinimaxRiskRand_def (μ : Measure B) (F : Set (B → ℝ)) (N : ℕ) (ε : ℝ)
    (ℓ : F → ↥(toL2MemSet μ F) → ℝ≥0∞) :
    robustProperMinimaxRiskRand μ F N ε ℓ =
      ⨅ (κ_est : Kernel (Fin N → B) ↥(toL2MemSet μ F)) (_ : IsMarkovKernel κ_est),
        ⨆ (f : F) (κ_c : Kernel (Fin N → B) (Fin N → B)) (_ : IsRandCorrupt N ε κ_c),
          corruptedProperKernelRisk μ F N ℓ κ_est κ_c f := by rfl

/-- Uncorrupted proper minimax risk over proper Markov-kernel estimators (`ε = 0`). -/
noncomputable def uncorruptedProperMinimaxRisk (μ : Measure B) (F : Set (B → ℝ)) (N : ℕ)
    (ℓ : F → ↥(toL2MemSet μ F) → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (κ_est : Kernel (Fin N → B) ↥(toL2MemSet μ F)) (_ : IsMarkovKernel κ_est),
    ⨆ (f : F), corruptedProperKernelRisk μ F N ℓ κ_est Kernel.id f

lemma uncorruptedProperMinimaxRisk_def (μ : Measure B) (F : Set (B → ℝ)) (N : ℕ)
    (ℓ : F → ↥(toL2MemSet μ F) → ℝ≥0∞) :
    uncorruptedProperMinimaxRisk μ F N ℓ =
      ⨅ (κ_est : Kernel (Fin N → B) ↥(toL2MemSet μ F)) (_ : IsMarkovKernel κ_est),
        ⨆ (f : F), corruptedProperKernelRisk μ F N ℓ κ_est Kernel.id f := by rfl

theorem robustProperMinimaxRiskDet_le_robustProperMinimaxRiskRand (μ : Measure B)
    [MeasurableSingletonClass B] (F : Set (B → ℝ)) (N : ℕ) (ε : ℝ)
    (ℓ : F → ↥(toL2MemSet μ F) → ℝ≥0∞) :
    robustProperMinimaxRiskDet μ F N ε ℓ ≤ robustProperMinimaxRiskRand μ F N ε ℓ := by
  refine iInf₂_mono fun κ_est _ ↦ iSup_le fun f ↦ iSup₂_le fun c hc ↦ ?_
  exact le_iSup_of_le f (le_iSup₂_of_le (Kernel.deterministic c hc.1)
    (isRandCorrupt_deterministic hc) le_rfl)

private lemma comp_map_subtype_val_compProd {μ : Measure B} {F : Set (B → ℝ)} {N : ℕ}
    (κ_est : Kernel (Fin N → B) ↥(toL2MemSet μ F))
    (κ_c : Kernel (Fin N → B) (Fin N → B)) (P : Measure (Fin N → B)) :
    ((κ_est.map Subtype.val ∘ₖ κ_c) ∘ₘ P) = ((κ_est ∘ₖ κ_c) ∘ₘ P).map Subtype.val := by
  rw [← Kernel.map_comp, Measure.map_comp _ _ measurable_subtype_coe]

/-- Pushing a proper estimator `κ_est` into `L2Member μ` via `Subtype.val` preserves squared
$L_2(\mu)$ risk identically. -/
theorem corruptedProperKernelRisk_l2SqLossProper_eq {μ : Measure B} [IsProbabilityMeasure μ]
    {α β : ℝ} (hα : 0 ≤ α) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) (N : ℕ)
    (κ_est : Kernel (Fin N → B) ↥(toL2MemSet μ F))
    (κ_c : Kernel (Fin N → B) (Fin N → B)) (f : F) :
    corruptedProperKernelRisk μ F N (l2SqLossProper μ hα hF) κ_est κ_c f =
      corruptedKernelRisk μ hα F hF N (κ_est.map Subtype.val) κ_c f := by
  rw [corruptedKernelRisk_def, corruptedProperKernelRisk_def, comp_map_subtype_val_compProd,
    lintegral_map (measurable_l2SqLoss μ _) measurable_subtype_coe]
  refine lintegral_congr fun y ↦ l2SqLossProper_def μ hα hF f y

/-- Proper squared-$L_2$ deterministic minimax risk dominates improper deterministic
minimax risk. -/
theorem robustMinimaxRiskDet_le_robustProperMinimaxRiskDet (μ : Measure B) [IsProbabilityMeasure μ]
    {α β : ℝ} (hα : 0 ≤ α) (F : Set (B → ℝ)) (hF : F ⊆ ambientDensityClass μ α β)
    (N : ℕ) (ε : ℝ) :
    robustMinimaxRiskDet μ hα F hF N ε ≤
      robustProperMinimaxRiskDet μ F N ε (l2SqLossProper μ hα hF) := by
  rw [robustMinimaxRiskDet_def, robustProperMinimaxRiskDet_def]
  refine le_iInf₂ fun κ_est hκ ↦ ?_
  have hmap : IsMarkovKernel (κ_est.map (Subtype.val : ↥(toL2MemSet μ F) → L2Member μ)) :=
    Kernel.IsMarkovKernel.map κ_est measurable_subtype_coe
  refine iInf₂_le_of_le (κ_est.map Subtype.val) hmap ?_
  refine iSup_mono fun f ↦ iSup₂_mono fun c hc ↦ ?_
  exact (corruptedProperKernelRisk_l2SqLossProper_eq hα hF N κ_est _ f).ge

/-- Proper squared-$L_2$ randomized minimax risk dominates improper randomized minimax risk. -/
theorem robustMinimaxRiskRand_le_robustProperMinimaxRiskRand (μ : Measure B)
    [IsProbabilityMeasure μ] {α β : ℝ} (hα : 0 ≤ α) (F : Set (B → ℝ))
    (hF : F ⊆ ambientDensityClass μ α β) (N : ℕ) (ε : ℝ) :
    robustMinimaxRiskRand μ hα F hF N ε ≤
      robustProperMinimaxRiskRand μ F N ε (l2SqLossProper μ hα hF) := by
  rw [robustMinimaxRiskRand_def, robustProperMinimaxRiskRand_def]
  refine le_iInf₂ fun κ_est hκ ↦ ?_
  have hmap : IsMarkovKernel (κ_est.map (Subtype.val : ↥(toL2MemSet μ F) → L2Member μ)) :=
    Kernel.IsMarkovKernel.map κ_est measurable_subtype_coe
  refine iInf₂_le_of_le (κ_est.map Subtype.val) hmap ?_
  refine iSup_mono fun f ↦ iSup₂_mono fun κ_c hκc ↦ ?_
  exact (corruptedProperKernelRisk_l2SqLossProper_eq hα hF N κ_est κ_c f).ge

/-- Proper output of the multistage sieve estimator in `↥(toL2MemSet μ F)`. -/
noncomputable def sieveEstimatorProperL2 {μ : Measure B} [IsProbabilityMeasure μ] {α β C : ℝ}
    (hα : 0 ≤ α) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) {ν₁ : B → ℝ}
    {J_max : ℕ} (T : PrunedSieveTree μ F ν₁ (2 * (C + 1)) J_max) (N : ℕ) (ε : ℝ)
    (X : Fin N → B) : ↥(toL2MemSet μ F) :=
  ⟨sieveEstimatorL2 hα hF T N ε X, T.levelNode_mem J_max T.depth_pos le_rfl _⟩

lemma sieveEstimatorProperL2_val {μ : Measure B} [IsProbabilityMeasure μ] {α β C : ℝ}
    (hα : 0 ≤ α) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) {ν₁ : B → ℝ}
    {J_max : ℕ} (T : PrunedSieveTree μ F ν₁ (2 * (C + 1)) J_max) (N : ℕ) (ε : ℝ)
    (X : Fin N → B) :
    (sieveEstimatorProperL2 hα hF T N ε X).1 = sieveEstimatorL2 hα hF T N ε X := by rfl

theorem measurable_sieveEstimatorProperL2 {μ : Measure B} [IsProbabilityMeasure μ] {α β C : ℝ}
    (hα : 0 ≤ α) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) {ν₁ : B → ℝ}
    {J_max : ℕ} (T : PrunedSieveTree μ F ν₁ (2 * (C + 1)) J_max) (N : ℕ) (ε : ℝ) :
    Measurable (sieveEstimatorProperL2 hα hF T N ε) :=
  (measurable_sieveEstimatorL2 hα hF T N ε).subtype_mk

/-- Deterministic proper Markov kernel induced by `sieveEstimatorProperL2`. -/
noncomputable def sieveEstimatorProperKernel {μ : Measure B} [IsProbabilityMeasure μ]
    {α β C : ℝ} (hα : 0 ≤ α) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    {ν₁ : B → ℝ} {J_max : ℕ} (T : PrunedSieveTree μ F ν₁ (2 * (C + 1)) J_max) (N : ℕ)
    (ε : ℝ) : Kernel (Fin N → B) ↥(toL2MemSet μ F) :=
  Kernel.deterministic (sieveEstimatorProperL2 hα hF T N ε)
    (measurable_sieveEstimatorProperL2 hα hF T N ε)

lemma sieveEstimatorProperKernel_def {μ : Measure B} [IsProbabilityMeasure μ]
    {α β C : ℝ} (hα : 0 ≤ α) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    {ν₁ : B → ℝ} {J_max : ℕ} (T : PrunedSieveTree μ F ν₁ (2 * (C + 1)) J_max) (N : ℕ)
    (ε : ℝ) :
    sieveEstimatorProperKernel hα hF T N ε =
      Kernel.deterministic (sieveEstimatorProperL2 hα hF T N ε)
        (measurable_sieveEstimatorProperL2 hα hF T N ε) := by rfl

instance instIsMarkovKernelSieveEstimatorProperKernel {μ : Measure B} [IsProbabilityMeasure μ]
    {α β C : ℝ} (hα : 0 ≤ α) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    {ν₁ : B → ℝ} {J_max : ℕ} (T : PrunedSieveTree μ F ν₁ (2 * (C + 1)) J_max) (N : ℕ)
    (ε : ℝ) : IsMarkovKernel (sieveEstimatorProperKernel hα hF T N ε) := by
  rw [sieveEstimatorProperKernel_def]
  infer_instance

/-- The proper sieve estimator has the exact same squared-$L_2$ risk as `sieveEstimatorKernel`. -/
theorem corruptedProperKernelRisk_sieveEstimatorProperKernel {μ : Measure B}
    [IsProbabilityMeasure μ] {α β C : ℝ} (hα : 0 ≤ α) {F : Set (B → ℝ)}
    (hF : F ⊆ ambientDensityClass μ α β) {ν₁ : B → ℝ} {J_max : ℕ}
    (T : PrunedSieveTree μ F ν₁ (2 * (C + 1)) J_max) (N : ℕ) (ε : ℝ)
    (κ_c : Kernel (Fin N → B) (Fin N → B)) (f : F) :
    corruptedProperKernelRisk μ F N (l2SqLossProper μ hα hF)
        (sieveEstimatorProperKernel hα hF T N ε) κ_c f =
      corruptedKernelRisk μ hα F hF N (sieveEstimatorKernel hα hF T N ε) κ_c f := by
  rw [corruptedProperKernelRisk_l2SqLossProper_eq]
  have hmap : (sieveEstimatorProperKernel hα hF T N ε).map Subtype.val =
      sieveEstimatorKernel hα hF T N ε := by
    rw [sieveEstimatorProperKernel_def, sieveEstimatorKernel_def,
      Kernel.deterministic_map _ measurable_subtype_coe]
    congr 1
  rw [hmap]

/-- Pointwise loss scaling upper bound for proper kernel risk. -/
theorem corruptedProperKernelRisk_le_mul_of_pointwise {μ : Measure B} {F : Set (B → ℝ)} {N : ℕ}
    {ℓ ℓ₀ : F → ↥(toL2MemSet μ F) → ℝ≥0∞} {c : ℝ}
    (κ_est : Kernel (Fin N → B) ↥(toL2MemSet μ F)) (κ_c : Kernel (Fin N → B) (Fin N → B)) (f : F)
    (hpt : ∀ y, ℓ f y ≤ ENNReal.ofReal c * ℓ₀ f y) :
    corruptedProperKernelRisk μ F N ℓ κ_est κ_c f ≤
      ENNReal.ofReal c * corruptedProperKernelRisk μ F N ℓ₀ κ_est κ_c f := by
  rw [corruptedProperKernelRisk_def, corruptedProperKernelRisk_def,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono hpt

/-- Pointwise loss scaling lower bound for proper kernel risk. -/
theorem mul_corruptedProperKernelRisk_le_of_pointwise {μ : Measure B} {F : Set (B → ℝ)} {N : ℕ}
    {ℓ ℓ₀ : F → ↥(toL2MemSet μ F) → ℝ≥0∞} {c : ℝ}
    (κ_est : Kernel (Fin N → B) ↥(toL2MemSet μ F)) (κ_c : Kernel (Fin N → B) (Fin N → B)) (f : F)
    (hpt : ∀ y, ENNReal.ofReal c * ℓ₀ f y ≤ ℓ f y) :
    ENNReal.ofReal c * corruptedProperKernelRisk μ F N ℓ₀ κ_est κ_c f ≤
      corruptedProperKernelRisk μ F N ℓ κ_est κ_c f := by
  rw [corruptedProperKernelRisk_def, corruptedProperKernelRisk_def,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono hpt

/-- Monotonicity of proper deterministic and randomized minimax risks under pointwise loss order. -/
theorem robust_proper_minimax_risk_mono {μ : Measure B} {F : Set (B → ℝ)} {N : ℕ} {ε : ℝ}
    {ℓ₁ ℓ₂ : F → ↥(toL2MemSet μ F) → ℝ≥0∞} (hpt : ∀ f y, ℓ₁ f y ≤ ℓ₂ f y) :
    robustProperMinimaxRiskDet μ F N ε ℓ₁ ≤ robustProperMinimaxRiskDet μ F N ε ℓ₂ ∧
      robustProperMinimaxRiskRand μ F N ε ℓ₁ ≤ robustProperMinimaxRiskRand μ F N ε ℓ₂ := by
  refine ⟨iInf₂_mono fun κ_est _ ↦ iSup_mono fun f ↦ iSup₂_mono fun c hc ↦
      lintegral_mono (hpt f),
    iInf₂_mono fun κ_est _ ↦ iSup_mono fun f ↦ iSup₂_mono fun κ_c _ ↦
      lintegral_mono (hpt f)⟩

/-- Scaling lower bound on deterministic proper minimax risk from a pointwise lower bound. -/
theorem mul_robustProperMinimaxRiskDet_le_of_pointwise {μ : Measure B} {F : Set (B → ℝ)} {N : ℕ}
    {ε c : ℝ} {ℓ ℓ₀ : F → ↥(toL2MemSet μ F) → ℝ≥0∞}
    (hpt : ∀ f y, ENNReal.ofReal c * ℓ₀ f y ≤ ℓ f y) :
    ENNReal.ofReal c * robustProperMinimaxRiskDet μ F N ε ℓ₀ ≤
      robustProperMinimaxRiskDet μ F N ε ℓ := by
  rw [robustProperMinimaxRiskDet_def, robustProperMinimaxRiskDet_def]
  refine le_iInf₂ fun κ_est hκ ↦ ?_
  calc ENNReal.ofReal c *
        ⨅ (κ : Kernel (Fin N → B) ↥(toL2MemSet μ F)) (_ : IsMarkovKernel κ),
          ⨆ (f : F) (d : (Fin N → B) → (Fin N → B)) (hd : IsDetCorrupt N ε d),
            corruptedProperKernelRisk μ F N ℓ₀ κ (Kernel.deterministic d hd.1) f
      ≤ ENNReal.ofReal c *
          ⨆ (f : F) (d : (Fin N → B) → (Fin N → B)) (hd : IsDetCorrupt N ε d),
            corruptedProperKernelRisk μ F N ℓ₀ κ_est (Kernel.deterministic d hd.1) f :=
        mul_le_mul_right (iInf₂_le κ_est hκ) _
    _ = ⨆ (f : F) (d : (Fin N → B) → (Fin N → B)) (hd : IsDetCorrupt N ε d),
          ENNReal.ofReal c *
            corruptedProperKernelRisk μ F N ℓ₀ κ_est (Kernel.deterministic d hd.1) f := by
        simp only [ENNReal.mul_iSup]
    _ ≤ ⨆ (f : F) (d : (Fin N → B) → (Fin N → B)) (hd : IsDetCorrupt N ε d),
          corruptedProperKernelRisk μ F N ℓ κ_est (Kernel.deterministic d hd.1) f :=
        iSup_mono fun f ↦ iSup₂_mono fun d hd ↦
          mul_corruptedProperKernelRisk_le_of_pointwise κ_est _ f (hpt f)

end ProperRisks

/-! ### 3. Pointwise Equivalences and Optimal Proper Minimax Rates (`main.tex:598-600`) -/

section MinimaxRateExtensions

variable {B : Type*} [MeasurableSpace B]

/-- Pointwise `ENNReal` equivalence between `klLossProper` and `l2SqLossProper`. -/
theorem klLossProper_equiv_l2SqLossProper {μ : Measure B} [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    (f : F) (y : ↥(toL2MemSet μ F)) :
    ENNReal.ofReal (klLowerConst α β) * l2SqLossProper μ hα.le hF f y ≤ klLossProper μ f y ∧
      klLossProper μ f y ≤ ENNReal.ofReal (1 / α) * l2SqLossProper μ hα.le hF f y := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have ⟨hlo, hhi⟩ := kl_l2_equivalence hα hαβ (hF f.2) (hF y.2)
  rw [klLossProper_eq_ofReal hα hαβ hF f y, l2SqLossProper_eq_ofReal μ hα.le hF f y,
    ← ENNReal.ofReal_mul (klLowerConst_pos hα hβ).le, ← ENNReal.ofReal_mul (by positivity)]
  exact ⟨ENNReal.ofReal_le_ofReal hlo, ENNReal.ofReal_le_ofReal hhi⟩

/-- Pointwise `ENNReal` equivalence between `klRevLossProper` and `l2SqLossProper`. -/
theorem klRevLossProper_equiv_l2SqLossProper {μ : Measure B} [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    (f : F) (y : ↥(toL2MemSet μ F)) :
    ENNReal.ofReal (klLowerConst α β) * l2SqLossProper μ hα.le hF f y ≤ klRevLossProper μ f y ∧
      klRevLossProper μ f y ≤ ENNReal.ofReal (1 / α) * l2SqLossProper μ hα.le hF f y := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have ⟨hlo, hhi⟩ := kl_l2_equivalence hα hαβ (hF y.2) (hF f.2)
  have hsym : l2Norm μ (y.1.toFun - f.1) = l2Norm μ (f.1 - y.1.toFun) := by
    rw [← l2Norm_neg μ (y.1.toFun - f.1), neg_sub]
  rw [hsym] at hlo hhi
  rw [klRevLossProper_eq_ofReal hα hαβ hF f y, l2SqLossProper_eq_ofReal μ hα.le hF f y,
    ← ENNReal.ofReal_mul (klLowerConst_pos hα hβ).le, ← ENNReal.ofReal_mul (by positivity)]
  exact ⟨ENNReal.ofReal_le_ofReal hlo, ENNReal.ofReal_le_ofReal hhi⟩

/-- Pointwise `ENNReal` equivalence between `hellingerSqLossProper` and `l2SqLossProper`. -/
theorem hellingerSqLossProper_equiv_l2SqLossProper {μ : Measure B} [IsProbabilityMeasure μ]
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    (f : F) (y : ↥(toL2MemSet μ F)) :
    ENNReal.ofReal (1 / (4 * β)) * l2SqLossProper μ hα.le hF f y ≤ hellingerSqLossProper μ f y ∧
      hellingerSqLossProper μ f y ≤
        ENNReal.ofReal (1 / (4 * α)) * l2SqLossProper μ hα.le hF f y := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have ⟨hlo, hhi⟩ := hellingerSq_l2_equivalence hα hαβ (hF f.2) (hF y.2)
  rw [hellingerSqLossProper_def, l2SqLossProper_eq_ofReal μ hα.le hF f y,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact ⟨ENNReal.ofReal_le_ofReal hlo, ENNReal.ofReal_le_ofReal hhi⟩

/-- **Proper minimax rate in squared $L_2(\mu)$ loss**: the pruned-tree sieve estimator is proper
(`sieveEstimatorProperKernel`) and achieves the same optimal minimax rate over proper estimators
as over arbitrary `L2Member μ` estimators. -/
theorem robust_minimax_rate_proper_l2 {μ : Measure B} [IsProbabilityMeasure μ]
    [MeasurableSingletonClass B] {α β c ε c₀ k : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hc : minimaxThresholdC α β k < c) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3)
    {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) {f₀ : B → ℝ} (hf₀ : f₀ ∈ F)
    (hstar : StarConvex ℝ f₀ F) (N : ℕ) (hN : 1 ≤ N)
    (hopt : IsConditionOptimal μ F N ε c₀ k) :
    let rate := max (min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2)) (min ε (l2Diam μ F ^ 2))
    ENNReal.ofReal (minimaxLowerConst α c c₀ * rate) ≤
        robustProperMinimaxRiskDet μ F N ε (l2SqLossProper μ hα.le hF) ∧
      robustProperMinimaxRiskDet μ F N ε (l2SqLossProper μ hα.le hF) ≤
        robustProperMinimaxRiskRand μ F N ε (l2SqLossProper μ hα.le hF) ∧
      robustProperMinimaxRiskRand μ F N ε (l2SqLossProper μ hα.le hF) ≤
        ENNReal.ofReal (minimaxUpperConst α β c (5 / 4) * rate) := by
  intro rate
  obtain ⟨T, hrisk, hdet_lo, _, _, _⟩ := robust_minimax_rate_tree (φ := 5 / 4) hα hαβ hc
    (by norm_num) (by norm_num) hε0 hε1 hF hf₀ hstar N hN hopt
  have hproper_lo : ENNReal.ofReal (minimaxLowerConst α c c₀ * rate) ≤
      robustProperMinimaxRiskDet μ F N ε (l2SqLossProper μ hα.le hF) :=
    hdet_lo.trans (robustMinimaxRiskDet_le_robustProperMinimaxRiskDet μ hα.le F hF N ε)
  have hproper_up : robustProperMinimaxRiskRand μ F N ε (l2SqLossProper μ hα.le hF) ≤
      ENNReal.ofReal (minimaxUpperConst α β c (5 / 4) * rate) := by
    rw [robustProperMinimaxRiskRand_def]
    refine iInf₂_le_of_le (sieveEstimatorProperKernel hα.le hF T N ε) inferInstance ?_
    refine iSup_le fun f ↦ iSup₂_le fun κ_c hκc ↦ ?_
    rw [corruptedProperKernelRisk_sieveEstimatorProperKernel]
    exact hrisk f κ_c hκc
  exact ⟨hproper_lo,
    robustProperMinimaxRiskDet_le_robustProperMinimaxRiskRand μ F N ε (l2SqLossProper μ hα.le hF),
    hproper_up⟩

private lemma robust_minimax_rate_of_equiv {μ : Measure B} [IsProbabilityMeasure μ]
    [MeasurableSingletonClass B] {α β c ε c₀ k m_lo m_hi : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hc : minimaxThresholdC α β k < c) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3)
    (hlo_pos : 0 < m_lo) (hhi_pos : 0 < m_hi)
    {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) {f₀ : B → ℝ} (hf₀ : f₀ ∈ F)
    (hstar : StarConvex ℝ f₀ F) (N : ℕ) (hN : 1 ≤ N)
    (hopt : IsConditionOptimal μ F N ε c₀ k) {ℓ : F → ↥(toL2MemSet μ F) → ℝ≥0∞}
    (hequiv : ∀ f y,
      ENNReal.ofReal m_lo * l2SqLossProper μ hα.le hF f y ≤ ℓ f y ∧
        ℓ f y ≤ ENNReal.ofReal m_hi * l2SqLossProper μ hα.le hF f y) :
    let rate := max (min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2)) (min ε (l2Diam μ F ^ 2))
    ENNReal.ofReal (m_lo * minimaxLowerConst α c c₀ * rate) ≤
        robustProperMinimaxRiskDet μ F N ε ℓ ∧
      robustProperMinimaxRiskDet μ F N ε ℓ ≤ robustProperMinimaxRiskRand μ F N ε ℓ ∧
      robustProperMinimaxRiskRand μ F N ε ℓ ≤
        ENNReal.ofReal (m_hi * minimaxUpperConst α β c (5 / 4) * rate) := by
  intro rate
  obtain ⟨T, hrisk, hdet_lo, _, _, _⟩ := robust_minimax_rate_tree (φ := 5 / 4) hα hαβ hc
    (by norm_num) (by norm_num) hε0 hε1 hF hf₀ hstar N hN hopt
  have hlo : ENNReal.ofReal (m_lo * minimaxLowerConst α c c₀ * rate) ≤
      robustProperMinimaxRiskDet μ F N ε ℓ := by
    rw [mul_assoc, ENNReal.ofReal_mul hlo_pos.le]
    have h1 := hdet_lo.trans (robustMinimaxRiskDet_le_robustProperMinimaxRiskDet μ hα.le F hF N ε)
    exact (mul_le_mul_right h1 _).trans
      (mul_robustProperMinimaxRiskDet_le_of_pointwise fun f y ↦ (hequiv f y).1)
  have hup : robustProperMinimaxRiskRand μ F N ε ℓ ≤
      ENNReal.ofReal (m_hi * minimaxUpperConst α β c (5 / 4) * rate) := by
    rw [robustProperMinimaxRiskRand_def]
    refine iInf₂_le_of_le (sieveEstimatorProperKernel hα.le hF T N ε) inferInstance ?_
    refine iSup_le fun f ↦ iSup₂_le fun κ_c hκc ↦ ?_
    calc corruptedProperKernelRisk μ F N ℓ (sieveEstimatorProperKernel hα.le hF T N ε) κ_c f
        ≤ ENNReal.ofReal m_hi * corruptedProperKernelRisk μ F N (l2SqLossProper μ hα.le hF)
            (sieveEstimatorProperKernel hα.le hF T N ε) κ_c f :=
          corruptedProperKernelRisk_le_mul_of_pointwise _ _ f fun y ↦ (hequiv f y).2
      _ = ENNReal.ofReal m_hi *
            corruptedKernelRisk μ hα.le F hF N (sieveEstimatorKernel hα.le hF T N ε) κ_c f := by
          rw [corruptedProperKernelRisk_sieveEstimatorProperKernel]
      _ ≤ ENNReal.ofReal m_hi * ENNReal.ofReal (minimaxUpperConst α β c (5 / 4) * rate) :=
          mul_le_mul_right (hrisk f κ_c hκc) _
      _ = ENNReal.ofReal (m_hi * minimaxUpperConst α β c (5 / 4) * rate) := by
          rw [← ENNReal.ofReal_mul hhi_pos.le, mul_assoc]
  exact ⟨hlo, robustProperMinimaxRiskDet_le_robustProperMinimaxRiskRand μ F N ε ℓ, hup⟩

/-- **Remark (`main.tex:598-600`): robust minimax rate under forward KL divergence**
$d_{\mathrm{KL}}(f \| \hat{f})$. -/
theorem robust_minimax_rate_kl {μ : Measure B} [IsProbabilityMeasure μ]
    [MeasurableSingletonClass B] {α β c ε c₀ k : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hc : minimaxThresholdC α β k < c) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3)
    {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) {f₀ : B → ℝ} (hf₀ : f₀ ∈ F)
    (hstar : StarConvex ℝ f₀ F) (N : ℕ) (hN : 1 ≤ N)
    (hopt : IsConditionOptimal μ F N ε c₀ k) :
    let rate := max (min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2)) (min ε (l2Diam μ F ^ 2))
    ENNReal.ofReal (klLowerConst α β * minimaxLowerConst α c c₀ * rate) ≤
        robustProperMinimaxRiskDet μ F N ε (klLossProper μ) ∧
      robustProperMinimaxRiskDet μ F N ε (klLossProper μ) ≤
        robustProperMinimaxRiskRand μ F N ε (klLossProper μ) ∧
      robustProperMinimaxRiskRand μ F N ε (klLossProper μ) ≤
        ENNReal.ofReal ((1 / α) * minimaxUpperConst α β c (5 / 4) * rate) :=
  robust_minimax_rate_of_equiv hα hαβ hc hε0 hε1 (klLowerConst_pos hα (hα.trans hαβ))
    (by positivity) hF hf₀ hstar N hN hopt
    (klLossProper_equiv_l2SqLossProper hα hαβ.le hF)

/-- **Remark (`main.tex:598-600`): robust minimax rate under reverse KL divergence**
$d_{\mathrm{KL}}(\hat{f} \| f)$. -/
theorem robust_minimax_rate_kl_rev {μ : Measure B} [IsProbabilityMeasure μ]
    [MeasurableSingletonClass B] {α β c ε c₀ k : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hc : minimaxThresholdC α β k < c) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3)
    {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) {f₀ : B → ℝ} (hf₀ : f₀ ∈ F)
    (hstar : StarConvex ℝ f₀ F) (N : ℕ) (hN : 1 ≤ N)
    (hopt : IsConditionOptimal μ F N ε c₀ k) :
    let rate := max (min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2)) (min ε (l2Diam μ F ^ 2))
    ENNReal.ofReal (klLowerConst α β * minimaxLowerConst α c c₀ * rate) ≤
        robustProperMinimaxRiskDet μ F N ε (klRevLossProper μ) ∧
      robustProperMinimaxRiskDet μ F N ε (klRevLossProper μ) ≤
        robustProperMinimaxRiskRand μ F N ε (klRevLossProper μ) ∧
      robustProperMinimaxRiskRand μ F N ε (klRevLossProper μ) ≤
        ENNReal.ofReal ((1 / α) * minimaxUpperConst α β c (5 / 4) * rate) :=
  robust_minimax_rate_of_equiv hα hαβ hc hε0 hε1 (klLowerConst_pos hα (hα.trans hαβ))
    (by positivity) hF hf₀ hstar N hN hopt
    (klRevLossProper_equiv_l2SqLossProper hα hαβ.le hF)

/-- **Remark (`main.tex:598-600`): robust minimax rate under squared Hellinger distance**
$H^2(P_f, P_{\hat{f}})$. -/
theorem robust_minimax_rate_hellinger {μ : Measure B} [IsProbabilityMeasure μ]
    [MeasurableSingletonClass B] {α β c ε c₀ k : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hc : minimaxThresholdC α β k < c) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3)
    {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) {f₀ : B → ℝ} (hf₀ : f₀ ∈ F)
    (hstar : StarConvex ℝ f₀ F) (N : ℕ) (hN : 1 ≤ N)
    (hopt : IsConditionOptimal μ F N ε c₀ k) :
    let rate := max (min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2)) (min ε (l2Diam μ F ^ 2))
    ENNReal.ofReal ((1 / (4 * β)) * minimaxLowerConst α c c₀ * rate) ≤
        robustProperMinimaxRiskDet μ F N ε (hellingerSqLossProper μ) ∧
      robustProperMinimaxRiskDet μ F N ε (hellingerSqLossProper μ) ≤
        robustProperMinimaxRiskRand μ F N ε (hellingerSqLossProper μ) ∧
      robustProperMinimaxRiskRand μ F N ε (hellingerSqLossProper μ) ≤
        ENNReal.ofReal ((1 / (4 * α)) * minimaxUpperConst α β c (5 / 4) * rate) :=
  robust_minimax_rate_of_equiv hα hαβ hc hε0 hε1
    (by have hβ : 0 < β := hα.trans hαβ; positivity)
    (by positivity) hF hf₀ hstar N hN hopt
    (hellingerSqLossProper_equiv_l2SqLossProper hα hαβ.le hF)

/-- Joint non-vacuity witness for all four proper minimax rate extensions on
`unitIntervalProbMeasure` (`N = 32`, `ε = 1 / 4`, monotone densities in `[1 / 2, 3 / 2]`). -/
theorem loss_extensions_nonvacuity :
    let F : Set (Set.Icc (0 : ℝ) 1 → ℝ) :=
      {f | f ∈ ambientDensityClass unitIntervalProbMeasure (1 / 2) (3 / 2) ∧ Monotone f}
    let hF : F ⊆ ambientDensityClass unitIntervalProbMeasure (1 / 2) (3 / 2) := fun _ hf ↦ hf.1
    let c : ℝ := minimaxThresholdC (1 / 2) (3 / 2) 8 + 1
    let rate := max (min (tauStar unitIntervalProbMeasure F 32 c ^ 2)
      (l2Diam unitIntervalProbMeasure F ^ 2))
      (min (1 / 4 : ℝ) (l2Diam unitIntervalProbMeasure F ^ 2))
    0 < rate ∧
      0 < klLowerConst (1 / 2) (3 / 2) * minimaxLowerConst (1 / 2) c (1 / 4) ∧
      ENNReal.ofReal (minimaxLowerConst (1 / 2) c (1 / 4) * rate) ≤
        robustProperMinimaxRiskDet unitIntervalProbMeasure F 32 (1 / 4)
          (l2SqLossProper unitIntervalProbMeasure (by norm_num) hF) ∧
      robustProperMinimaxRiskRand unitIntervalProbMeasure F 32 (1 / 4)
          (l2SqLossProper unitIntervalProbMeasure (by norm_num) hF) ≤
        ENNReal.ofReal (minimaxUpperConst (1 / 2) (3 / 2) c (5 / 4) * rate) ∧
      ENNReal.ofReal (klLowerConst (1 / 2) (3 / 2) * minimaxLowerConst (1 / 2) c (1 / 4) * rate) ≤
        robustProperMinimaxRiskDet unitIntervalProbMeasure F 32 (1 / 4)
          (klLossProper unitIntervalProbMeasure) ∧
      robustProperMinimaxRiskRand unitIntervalProbMeasure F 32 (1 / 4)
          (klLossProper unitIntervalProbMeasure) ≤
        ENNReal.ofReal ((1 / (1 / 2 : ℝ)) * minimaxUpperConst (1 / 2) (3 / 2) c (5 / 4) * rate) ∧
      ENNReal.ofReal (klLowerConst (1 / 2) (3 / 2) * minimaxLowerConst (1 / 2) c (1 / 4) * rate) ≤
        robustProperMinimaxRiskDet unitIntervalProbMeasure F 32 (1 / 4)
          (klRevLossProper unitIntervalProbMeasure) ∧
      robustProperMinimaxRiskRand unitIntervalProbMeasure F 32 (1 / 4)
          (klRevLossProper unitIntervalProbMeasure) ≤
        ENNReal.ofReal ((1 / (1 / 2 : ℝ)) * minimaxUpperConst (1 / 2) (3 / 2) c (5 / 4) * rate) ∧
      ENNReal.ofReal ((1 / (4 * (3 / 2 : ℝ))) * minimaxLowerConst (1 / 2) c (1 / 4) * rate) ≤
        robustProperMinimaxRiskDet unitIntervalProbMeasure F 32 (1 / 4)
          (hellingerSqLossProper unitIntervalProbMeasure) ∧
      robustProperMinimaxRiskRand unitIntervalProbMeasure F 32 (1 / 4)
          (hellingerSqLossProper unitIntervalProbMeasure) ≤
        ENNReal.ofReal
          ((1 / (4 * (1 / 2 : ℝ))) * minimaxUpperConst (1 / 2) (3 / 2) c (5 / 4) * rate) := by
  intro F hF c rate
  obtain ⟨hstar, _, hopt⟩ := isConditionOptimal_piecewiseOptimal (N := 32) (by omega)
    (ε := 1 / 4) (by norm_num) (by norm_num)
  have h1mem : (fun _ : Set.Icc (0 : ℝ) 1 ↦ (1 : ℝ)) ∈ F := by
    refine ⟨⟨measurable_const, fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩, monotone_const⟩
    simp [probReal_univ]
  have hc : minimaxThresholdC (1 / 2) (3 / 2) 8 < c := by dsimp [c]; linarith
  obtain ⟨hlo_pos, _, hrate_pos, _, _⟩ := minimax_rate_nonvacuity
  have hkl_pos : 0 < klLowerConst (1 / 2) (3 / 2) * minimaxLowerConst (1 / 2) c (1 / 4) :=
    mul_pos (klLowerConst_pos (by norm_num) (by norm_num)) hlo_pos
  obtain ⟨hl2_lo, _, hl2_up⟩ := robust_minimax_rate_proper_l2 (μ := unitIntervalProbMeasure)
    (α := 1 / 2) (β := 3 / 2) (c := c) (ε := 1 / 4) (c₀ := 1 / 4) (k := 8)
    (by norm_num) (by norm_num) hc (by norm_num) (by norm_num) hF h1mem hstar 32 (by omega) hopt
  obtain ⟨hkl_lo, _, hkl_up⟩ := robust_minimax_rate_kl (μ := unitIntervalProbMeasure)
    (α := 1 / 2) (β := 3 / 2) (c := c) (ε := 1 / 4) (c₀ := 1 / 4) (k := 8)
    (by norm_num) (by norm_num) hc (by norm_num) (by norm_num) hF h1mem hstar 32 (by omega) hopt
  obtain ⟨hrev_lo, _, hrev_up⟩ := robust_minimax_rate_kl_rev (μ := unitIntervalProbMeasure)
    (α := 1 / 2) (β := 3 / 2) (c := c) (ε := 1 / 4) (c₀ := 1 / 4) (k := 8)
    (by norm_num) (by norm_num) hc (by norm_num) (by norm_num) hF h1mem hstar 32 (by omega) hopt
  obtain ⟨hhel_lo, _, hhel_up⟩ := robust_minimax_rate_hellinger (μ := unitIntervalProbMeasure)
    (α := 1 / 2) (β := 3 / 2) (c := c) (ε := 1 / 4) (c₀ := 1 / 4) (k := 8)
    (by norm_num) (by norm_num) hc (by norm_num) (by norm_num) hF h1mem hstar 32 (by omega) hopt
  exact ⟨hrate_pos, hkl_pos, hl2_lo, hl2_up, hkl_lo, hkl_up, hrev_lo, hrev_up, hhel_lo, hhel_up⟩

end MinimaxRateExtensions

end Papers.arxiv_2501_10025

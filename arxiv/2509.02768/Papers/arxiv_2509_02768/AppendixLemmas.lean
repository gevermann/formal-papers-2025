module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyan Xie, Ruizhi Zhang, "Sequential Change
   Detection With Differential Privacy", arXiv:2509.02768, https://arxiv.org/abs/2509.02768,
   DOI: https://doi.org/10.1109/tit.2025.3644744. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2509_02768.Defs

import PaperLib.Statistics.Sequential.Ville
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Independence.InfinitePi

/-!
# Appendix Lemmas and Exact CUSUM Performance (`arXiv:2509.02768`)

Supporting appendix lemmas and exact CUSUM performance theorem for Liyan Xie and Ruizhi Zhang,
*Sequential Change Detection with Differential Privacy*
(`TIT_final.tex`, `arXiv:2509.02768`):
closed-form `cusumStat` and `ChangePoint.lean` bridge, prefix-neighbor sensitivity, PDF–LLR
bridge, pre-change CUSUM tail bound, pre-change
CUSUM MGF bound, and exact CUSUM ARL/WADD
performance.

## Main declarations

- `Papers.arxiv_2509_02768.max_zero_cusumStat_eq_cusumProcess`,
  `Papers.arxiv_2509_02768.cusumStat_eq_sup'_sum_Ico`,
  `Papers.arxiv_2509_02768.cusumStop_eq_cusumStoppingTime_of_pos`,
  `Papers.arxiv_2509_02768.cusumStat_mono_of_prefixNeighbors`,
  `Papers.arxiv_2509_02768.abs_cusumStat_sub_le_llrSensitivity`.
- `Papers.arxiv_2509_02768.isProbabilityMeasure_withDensity_ofReal`,
  `Papers.arxiv_2509_02768.measurable_llr_of_pdf`,
  `Papers.arxiv_2509_02768.withDensity_ofReal_eq_withDensity_div`,
  `Papers.arxiv_2509_02768.withDensity_ofReal_absolutelyContinuous`,
  `Papers.arxiv_2509_02768.integrable_exp_llr_of_pdf`,
  `Papers.arxiv_2509_02768.integral_exp_llr_eq_one_of_pdf`,
  `Papers.arxiv_2509_02768.integral_llr_eq_toReal_klDiv_of_pdf`,
  `Papers.arxiv_2509_02768.integral_llr_pos_of_pdf`.
- `Papers.arxiv_2509_02768.measure_cusumStat_ge_le_ofReal_exp_neg`,
  `Papers.arxiv_2509_02768.measureReal_cusumStat_ge_le_exp_neg`,
  `Papers.arxiv_2509_02768.measureReal_cusumStat_ge_le_exp_neg_of_pdf`,
  `Papers.arxiv_2509_02768.integrable_exp_mul_cusumStat`,
  `Papers.arxiv_2509_02768.integral_exp_mul_cusumStat_le`,
  `Papers.arxiv_2509_02768.integral_exp_mul_cusumStat_le_of_pdf`.
- `Papers.arxiv_2509_02768.classicalArl_cusumStop_log_ge`,
  `Papers.arxiv_2509_02768.classicalWadd_cusumStop_eq`,
  `Papers.arxiv_2509_02768.tendsto_classicalWadd_cusumStop_log_div`,
  `Papers.arxiv_2509_02768.exactCusum_performance_of_pdf`.

## Source correspondence

From `TIT_final.tex`:
- `\label{eq:1}`: `Papers.arxiv_2509_02768.cusumStat_eq_sup'_sum_Ico`,
  `Papers.arxiv_2509_02768.max_zero_cusumStat_eq_cusumProcess`,
  `Papers.arxiv_2509_02768.cusumStop_eq_cusumStoppingTime_of_pos`.
- `\label{lem:sensi}`: `Papers.arxiv_2509_02768.cusumStat_mono_of_prefixNeighbors`,
  `Papers.arxiv_2509_02768.abs_cusumStat_sub_le_llrSensitivity`.
- `\label{lem:mei}`: `Papers.arxiv_2509_02768.measureReal_cusumStat_ge_le_exp_neg`,
  `Papers.arxiv_2509_02768.measure_cusumStat_ge_le_ofReal_exp_neg`,
  `Papers.arxiv_2509_02768.measureReal_cusumStat_ge_le_exp_neg_of_pdf`.
- `\label{cor:cusumMGF}`, `\label{eq:cusumMGF}`:
  `Papers.arxiv_2509_02768.integrable_exp_mul_cusumStat`,
  `Papers.arxiv_2509_02768.integral_exp_mul_cusumStat_le`,
  `Papers.arxiv_2509_02768.integral_exp_mul_cusumStat_le_of_pdf`.
- `\label{lem:1}`, `\label{eq:perfCUSUM}`:
  `Papers.arxiv_2509_02768.classicalArl_cusumStop_log_ge`,
  `Papers.arxiv_2509_02768.classicalWadd_cusumStop_eq`,
  `Papers.arxiv_2509_02768.tendsto_classicalWadd_cusumStop_log_div`,
  `Papers.arxiv_2509_02768.exactCusum_performance_of_pdf`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2509_02768

/-! ### Closed-form CUSUM and bridge to `ChangePoint.lean` -/

section ClosedFormBridge

/-- Pointwise bridge between `max 0 (cusumStat ℓ t x)` and `cusumProcess`. -/
theorem max_zero_cusumStat_eq_cusumProcess {E : Type*} (ℓ : E → ℝ) (t : ℕ) (x : ℕ → E) :
    max 0 (cusumStat ℓ t x) = cusumProcess (fun k x' ↦ ℓ (x' k)) t x := by
  induction t with
  | zero => simp [cusumStat_zero, cusumProcess_zero]
  | succ k ih => rw [cusumStat_succ, cusumProcess_succ, ← ih, max_comm 0]

/-- Closed-form suffix-sum maximum representation of `cusumStat` for `0 < t`. -/
theorem cusumStat_eq_sup'_sum_Ico {E : Type*} (ℓ : E → ℝ) {t : ℕ} (ht : 0 < t) (x : ℕ → E) :
    cusumStat ℓ t x = (Finset.range t).sup' (Finset.nonempty_range_iff.mpr ht.ne')
      (fun k ↦ ∑ j ∈ Finset.Ico k t, ℓ (x j)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [cusumStat_succ, max_zero_cusumStat_eq_cusumProcess, cusumProcess_eq_sup'_sum_Ico]
  have hne := Finset.nonempty_range_add_one (n := n)
  have hadd : (Finset.range (n + 1)).sup' hne (fun k ↦ ∑ j ∈ Finset.Ico k n, ℓ (x j)) + ℓ (x n) =
      (Finset.range (n + 1)).sup' hne (fun k ↦ (∑ j ∈ Finset.Ico k n, ℓ (x j)) + ℓ (x n)) := by
    refine le_antisymm ?_ (Finset.sup'_le hne _ fun k hk ↦ add_le_add
      (Finset.le_sup' (fun j ↦ ∑ m ∈ Finset.Ico j n, ℓ (x m)) hk) le_rfl)
    obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun k ↦ ∑ j ∈ Finset.Ico k n, ℓ (x j))
    exact hmax ▸ Finset.le_sup' (fun j ↦ (∑ m ∈ Finset.Ico j n, ℓ (x m)) + ℓ (x n)) hk
  rw [hadd]; exact Finset.sup'_congr hne rfl fun k hk ↦
    (Finset.sum_Ico_succ_top (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) (fun j ↦ ℓ (x j))).symm

/-- For `0 < b`, `cusumStop ℓ b x` coincides with `cusumStoppingTime (fun k x' ↦ ℓ (x' k)) b x`. -/
theorem cusumStop_eq_cusumStoppingTime_of_pos {E : Type*} (ℓ : E → ℝ) {b : ℝ} (hb : 0 < b)
    (x : ℕ → E) : cusumStop ℓ b x = cusumStoppingTime (fun k x' ↦ ℓ (x' k)) b x := by
  rw [cusumStop_def, cusumStoppingTime_def]; congr 2; ext t
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [cusumProcess_zero, hb.not_ge]
  · simp only [Set.mem_ofPred_eq, ht, true_and, ← max_zero_cusumStat_eq_cusumProcess]
    exact ⟨fun h ↦ h.trans (le_max_right 0 _), fun h ↦ (le_max_iff.mp h).resolve_left hb.not_ge⟩

end ClosedFormBridge

/-! ### CUSUM sensitivity under prefix-neighbor perturbations -/

section Sensitivity

private lemma cusumStat_eq_of_lt {E : Type*} (ℓ : E → ℝ) {m : ℕ} {x x' : ℕ → E}
    (h : ∀ j < m, x j = x' j) : cusumStat ℓ m x = cusumStat ℓ m x' := by
  induction m with
  | zero => simp [cusumStat_zero]
  | succ k ih => rw [cusumStat_succ, cusumStat_succ,
      ih (fun j hj ↦ h j (hj.trans (Nat.lt_succ_self k))), h k (Nat.lt_succ_self k)]

/-- Monotonicity dichotomy for `cusumStat` along prefix-neighboring streams up to horizon `n`. -/
theorem cusumStat_mono_of_prefixNeighbors {E : Type*} (ℓ : E → ℝ) {n : ℕ} {x x' : ℕ → E}
    (h : PrefixNeighbors n x x') :
    (∀ j ≤ n, cusumStat ℓ j x ≤ cusumStat ℓ j x') ∨
      (∀ j ≤ n, cusumStat ℓ j x' ≤ cusumStat ℓ j x) := by
  rw [PrefixNeighbors_def] at h; rcases h with ⟨k, hk, hkj⟩
  have hstep : ∀ {y y' : ℕ → E}, (∀ j < n, j ≠ k → y j = y' j) →
      cusumStat ℓ (k + 1) y ≤ cusumStat ℓ (k + 1) y' →
      ∀ j ≤ n, cusumStat ℓ j y ≤ cusumStat ℓ j y' := by
    intro y y' hy hle j hjn
    rcases le_or_gt j k with hjk | hkj'
    · exact (cusumStat_eq_of_lt ℓ fun i hi ↦
        hy i (hi.trans_le (hjk.trans hk.le)) (hi.trans_le hjk).ne).le
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hkj'); clear hkj'
      induction d with
      | zero => simpa using hle
      | succ d ih =>
        have hdn : k + 1 + d < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hjn
        rw [show k + 1 + (d + 1) = (k + 1 + d) + 1 by omega, cusumStat_succ, cusumStat_succ,
          hy (k + 1 + d) hdn (by omega)]
        exact add_le_add (max_le_max_left 0 (ih hdn.le)) le_rfl
  rcases le_total (cusumStat ℓ (k + 1) x) (cusumStat ℓ (k + 1) x') with hxy | hyx
  · exact Or.inl (hstep hkj hxy)
  · exact Or.inr (hstep (fun j hj hne ↦ (hkj j hj hne).symm) hyx)

/-- Prefix-neighbor sensitivity bound: if `PrefixNeighbors n x x'` and the sensitivity of `ℓ` is
bounded above, then `|cusumStat ℓ j x - cusumStat ℓ j x'| ≤ llrSensitivity ℓ` for all `j ≤ n`. -/
theorem abs_cusumStat_sub_le_llrSensitivity {E : Type*} {ℓ : E → ℝ} {n : ℕ} {x x' : ℕ → E}
    (h : PrefixNeighbors n x x') (hbdd : BddAbove (Set.range fun p : E × E ↦ |ℓ p.1 - ℓ p.2|)) :
    ∀ j ≤ n, |cusumStat ℓ j x - cusumStat ℓ j x'| ≤ llrSensitivity ℓ := by
  rw [PrefixNeighbors_def] at h; rcases h with ⟨k, hk, hkj⟩; intro j hjn
  have hmax : ∀ a b : ℝ, max 0 a - max 0 b ≤ |a - b| := fun a b ↦ sub_le_iff_le_add.mpr <|
    max_le (by linarith [le_max_left 0 b, abs_nonneg (a - b)])
      (by linarith [le_max_right 0 b, le_abs_self (a - b)])
  induction j with
  | zero => simpa [cusumStat_zero] using llrSensitivity_nonneg ℓ
  | succ m ih =>
    have hm : m < n := hjn; rw [cusumStat_succ, cusumStat_succ]
    by_cases hmk : m = k
    · subst hmk; rw [cusumStat_eq_of_lt ℓ fun i hi ↦ hkj i (hi.trans hk) hi.ne,
        add_sub_add_left_eq_sub]; exact abs_sub_le_llrSensitivity hbdd (x m) (x' m)
    · rw [hkj m hm hmk, add_sub_add_right_eq_sub]
      refine (abs_le.mpr ⟨?_, hmax _ _⟩).trans (ih hm.le)
      linarith [hmax (cusumStat ℓ m x') (cusumStat ℓ m x),
        abs_sub_comm (cusumStat ℓ m x) (cusumStat ℓ m x')]

end Sensitivity

/-! ### PDF–LLR bridge -/

section PdfLlrBridge

variable {E : Type*} [MeasurableSpace E]

/-- A function `f` with `∫⁻ x, ENNReal.ofReal (f x) ∂ν = 1` induces a probability measure
`ν.withDensity (fun x ↦ ENNReal.ofReal (f x))`. -/
lemma isProbabilityMeasure_withDensity_ofReal (ν : Measure E) {f : E → ℝ}
    (hf_int : ∫⁻ x, ENNReal.ofReal (f x) ∂ν = 1) :
    IsProbabilityMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hf_int⟩

/-- Measurability of the log-likelihood ratio `ℓ x = Real.log (f₁ x / f₀ x)`. -/
lemma measurable_llr_of_pdf {f₀ f₁ ℓ : E → ℝ} (hf₀ : Measurable f₀) (hf₁ : Measurable f₁)
    (hℓ : ∀ x, ℓ x = Real.log (f₁ x / f₀ x)) : Measurable ℓ := by
  rw [show ℓ = fun x ↦ Real.log (f₁ x / f₀ x) from funext hℓ]; exact (hf₁.div hf₀).log

/-- Density-ratio factorization for measurable `f₀, f₁` with `0 ≤ f₀` and `f₀ x = 0 → f₁ x = 0`. -/
lemma withDensity_ofReal_eq_withDensity_div (ν : Measure E) {f₀ f₁ : E → ℝ} (hf₀ : Measurable f₀)
    (hf₁ : Measurable f₁) (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hsupp : ∀ x, f₀ x = 0 → f₁ x = 0) :
    ν.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)) =
      (ν.withDensity (fun x ↦ ENNReal.ofReal (f₀ x))).withDensity
        (fun x ↦ ENNReal.ofReal (f₁ x / f₀ x)) := by
  have h1 : Measurable (fun x ↦ ENNReal.ofReal (f₀ x)) := hf₀.ennreal_ofReal
  have h2 : Measurable (fun x ↦ ENNReal.ofReal (f₁ x / f₀ x)) := (hf₁.div hf₀).ennreal_ofReal
  rw [← withDensity_mul ν h1 h2]; congr 1; ext x; simp only [Pi.mul_apply]
  by_cases h0 : f₀ x = 0
  · simp [h0, hsupp x h0]
  · rw [← ENNReal.ofReal_mul (hf₀_nn x),
      mul_div_cancel₀ _ (lt_of_le_of_ne (hf₀_nn x) (Ne.symm h0)).ne']

/-- Absolute continuity `ν.withDensity (ENNReal.ofReal ∘ f₁) ≪ ν.withDensity (ENNReal.ofReal ∘ f₀)`
for measurable `f₀, f₁` with `0 ≤ f₀` and `f₀ x = 0 → f₁ x = 0`. -/
lemma withDensity_ofReal_absolutelyContinuous (ν : Measure E) {f₀ f₁ : E → ℝ} (hf₀ : Measurable f₀)
    (hf₁ : Measurable f₁) (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hsupp : ∀ x, f₀ x = 0 → f₁ x = 0) :
    ν.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)) ≪
      ν.withDensity (fun x ↦ ENNReal.ofReal (f₀ x)) := by
  rw [withDensity_ofReal_eq_withDensity_div ν hf₀ hf₁ hf₀_nn hsupp]
  exact withDensity_absolutelyContinuous _ _

private lemma lintegral_ofReal_exp_llr_eq_one (ν : Measure E) {f₀ f₁ ℓ : E → ℝ}
    (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) (hf₀_nn : ∀ x, 0 ≤ f₀ x)
    (hf₁_nn : ∀ x, 0 ≤ f₁ x) (hsupp : ∀ x, f₀ x = 0 ↔ f₁ x = 0)
    (hf₁_int : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂ν = 1) (hℓ : ∀ x, ℓ x = Real.log (f₁ x / f₀ x)) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (ℓ x)) ∂(ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) = 1 := by
  let μ₀ := ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x)
  have hpos₀ : ∀ᵐ x ∂μ₀, 0 < f₀ x := by
    rw [ae_iff, show {x | ¬ 0 < f₀ x} = {x | f₀ x = 0} by
      ext x; exact ⟨fun h ↦ le_antisymm (not_lt.mp h) (hf₀_nn x),
        fun h hlt ↦ by rw [h] at hlt; exact lt_irrefl 0 hlt⟩]
    have hm : MeasurableSet {x | f₀ x = 0} := hf₀ (measurableSet_singleton 0)
    rw [withDensity_apply _ hm, setLIntegral_congr_fun hm (fun x hx ↦ by
      simp [Set.mem_ofPred_eq.mp hx] : EqOn (fun x ↦ ENNReal.ofReal (f₀ x)) 0 {x | f₀ x = 0})]
    simp
  have hae : (fun x ↦ ENNReal.ofReal (Real.exp (ℓ x))) =ᵐ[μ₀]
      fun x ↦ ENNReal.ofReal (f₁ x / f₀ x) := hpos₀.mono fun x hx₀ ↦ by
    dsimp only; rw [hℓ x, Real.exp_log (div_pos (lt_of_le_of_ne (hf₁_nn x)
      fun h ↦ hx₀.ne' ((hsupp x).mpr h.symm)) hx₀)]
  rw [lintegral_congr_ae hae, ← Measure.restrict_univ (μ := μ₀),
    ← withDensity_apply _ MeasurableSet.univ,
    ← withDensity_ofReal_eq_withDensity_div ν hf₀ hf₁ hf₀_nn fun x ↦ (hsupp x).mp,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hf₁_int

/-- Under densities `f₀, f₁` with common zero-set and `∫⁻ ENNReal.ofReal ∘ f₁ ∂ν = 1`,
`exp (ℓ x)` is integrable under `ν.withDensity (fun x ↦ ENNReal.ofReal (f₀ x))`. -/
lemma integrable_exp_llr_of_pdf (ν : Measure E) {f₀ f₁ ℓ : E → ℝ} (hf₀ : Measurable f₀)
    (hf₁ : Measurable f₁) (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hsupp : ∀ x, f₀ x = 0 ↔ f₁ x = 0) (hf₁_int : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂ν = 1)
    (hℓ : ∀ x, ℓ x = Real.log (f₁ x / f₀ x)) :
    Integrable (fun x ↦ Real.exp (ℓ x)) (ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) := by
  have hm : Measurable (fun x ↦ Real.exp (ℓ x)) :=
    Real.continuous_exp.measurable.comp (measurable_llr_of_pdf hf₀ hf₁ hℓ)
  refine (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).mp ?_
  rw [lintegral_ofReal_exp_llr_eq_one ν hf₀ hf₁ hf₀_nn hf₁_nn hsupp hf₁_int hℓ]
  exact ENNReal.one_ne_top

/-- Under densities `f₀, f₁` with common zero-set and `∫⁻ ENNReal.ofReal ∘ f₁ ∂ν = 1`, the
pre-change expectation of `exp (ℓ x)` equals `1`. -/
lemma integral_exp_llr_eq_one_of_pdf (ν : Measure E) {f₀ f₁ ℓ : E → ℝ} (hf₀ : Measurable f₀)
    (hf₁ : Measurable f₁) (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hsupp : ∀ x, f₀ x = 0 ↔ f₁ x = 0) (hf₁_int : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂ν = 1)
    (hℓ : ∀ x, ℓ x = Real.log (f₁ x / f₀ x)) :
    ∫ x, Real.exp (ℓ x) ∂(ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) = 1 := by
  have h_eq : ENNReal.ofReal
      (∫ x, Real.exp (ℓ x) ∂(ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x))) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal
        (integrable_exp_llr_of_pdf ν hf₀ hf₁ hf₀_nn hf₁_nn hsupp hf₁_int hℓ)
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    exact lintegral_ofReal_exp_llr_eq_one ν hf₀ hf₁ hf₀_nn hf₁_nn hsupp hf₁_int hℓ
  rw [← ENNReal.toReal_one, ← h_eq,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]

private lemma llr_withDensity_ae_eq (ν : Measure E) {f₀ f₁ ℓ : E → ℝ} (hf₀ : Measurable f₀)
    (hf₁ : Measurable f₁) (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hsupp : ∀ x, f₀ x = 0 → f₁ x = 0) (hf₀_int : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂ν = 1)
    (hℓ : ∀ x, ℓ x = Real.log (f₁ x / f₀ x)) :
    llr (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
        (ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) =ᵐ[
          ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x)] ℓ := by
  let μ₀ := ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x)
  have _ := isProbabilityMeasure_withDensity_ofReal ν hf₀_int
  have hrn : (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x)).rnDeriv μ₀ =ᵐ[μ₀]
      fun x ↦ ENNReal.ofReal (f₁ x / f₀ x) := by
    rw [withDensity_ofReal_eq_withDensity_div ν hf₀ hf₁ hf₀_nn hsupp]
    exact Measure.rnDeriv_withDensity μ₀ (hf₁.div hf₀).ennreal_ofReal
  filter_upwards [(withDensity_ofReal_absolutelyContinuous ν hf₀ hf₁ hf₀_nn hsupp).ae_le hrn]
    with x hx; rw [llr, hx, ENNReal.toReal_ofReal (div_nonneg (hf₁_nn x) (hf₀_nn x)), hℓ x]

/-- For probability densities `f₀, f₁` with `f₀ x = 0 → f₁ x = 0`, the post-change mean of
`ℓ x = Real.log (f₁ x / f₀ x)` equals `(InformationTheory.klDiv μ₁ μ₀).toReal`. -/
lemma integral_llr_eq_toReal_klDiv_of_pdf (ν : Measure E) {f₀ f₁ ℓ : E → ℝ} (hf₀ : Measurable f₀)
    (hf₁ : Measurable f₁) (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hsupp : ∀ x, f₀ x = 0 → f₁ x = 0) (hf₀_int : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂ν = 1)
    (hf₁_int : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂ν = 1) (hℓ : ∀ x, ℓ x = Real.log (f₁ x / f₀ x)) :
    ∫ x, ℓ x ∂(ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) =
      (InformationTheory.klDiv (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
        (ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x))).toReal := by
  have _ := isProbabilityMeasure_withDensity_ofReal ν hf₀_int
  have _ := isProbabilityMeasure_withDensity_ofReal ν hf₁_int
  rw [← integral_congr_ae (llr_withDensity_ae_eq ν hf₀ hf₁ hf₀_nn hf₁_nn hsupp hf₀_int hℓ),
    InformationTheory.toReal_klDiv_of_measure_eq
      (withDensity_ofReal_absolutelyContinuous ν hf₀ hf₁ hf₀_nn hsupp) (by simp)]

/-- When the probability measures induced by `f₀, f₁` are distinct and `ℓ` is integrable under
the post-change law `μ₁`, the KL divergence `∫ x, ℓ x ∂μ₁` is strictly positive. -/
lemma integral_llr_pos_of_pdf (ν : Measure E) {f₀ f₁ ℓ : E → ℝ} (hf₀ : Measurable f₀)
    (hf₁ : Measurable f₁) (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hsupp : ∀ x, f₀ x = 0 → f₁ x = 0) (hf₀_int : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂ν = 1)
    (hf₁_int : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂ν = 1) (hℓ : ∀ x, ℓ x = Real.log (f₁ x / f₀ x))
    (hne : (ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) ≠
      (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x)))
    (hℓ_int : Integrable ℓ (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x))) :
    0 < ∫ x, ℓ x ∂(ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) := by
  have _ := isProbabilityMeasure_withDensity_ofReal ν hf₀_int
  have _ := isProbabilityMeasure_withDensity_ofReal ν hf₁_int
  rw [integral_llr_eq_toReal_klDiv_of_pdf ν hf₀ hf₁ hf₀_nn hf₁_nn hsupp hf₀_int hf₁_int hℓ]
  exact ENNReal.toReal_pos (InformationTheory.klDiv_eq_zero_iff.not.mpr hne.symm)
    (InformationTheory.klDiv_ne_top (withDensity_ofReal_absolutelyContinuous ν hf₀ hf₁ hf₀_nn hsupp)
      (hℓ_int.congr (llr_withDensity_ae_eq ν hf₀ hf₁ hf₀_nn hf₁_nn hsupp hf₀_int hℓ).symm))

end PdfLlrBridge

/-! ### Pre-change tail bound via time reversal and Ville's inequality -/

section PreChangeTailBound

variable {E : Type*} [MeasurableSpace E]

private lemma dataFiltration_eq_prefixFiltration :
    dataFiltration E =
      prefixFiltration (fun k (x : ℕ → E) ↦ x k) (fun k ↦ measurable_pi_apply k) :=
  Filtration.ext (funext fun n ↦ (dataFiltration_def E n).trans (prefixFiltration_def _ _ n).symm)

private lemma indep_dataFiltration_eval (μ : ℕ → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    (n : ℕ) :
    Indep (dataFiltration E n) (MeasurableSpace.comap (fun x : ℕ → E ↦ x n) inferInstance)
      (Measure.infinitePi μ) := by
  rw [dataFiltration_eq_prefixFiltration]
  exact (iIndepFun_infinitePi (X := fun _ ↦ (id : E → E))
    (fun _ ↦ measurable_id)).indep_prefixFiltration measurable_pi_apply n

private lemma integrable_comp_eval_preChange (μ : Measure E) [IsProbabilityMeasure μ]
    {g : E → ℝ} (hg : Measurable g) (hg_int : Integrable g μ) (k : ℕ) :
    Integrable (fun x : ℕ → E ↦ g (x k)) (preChangeStreamLaw μ) := by
  have hm : Integrable g ((preChangeStreamLaw μ).map fun x : ℕ → E ↦ x k) := by
    rwa [preChangeStreamLaw_map_eval]
  exact (integrable_map_measure hg.aestronglyMeasurable
    (measurable_pi_apply k).aemeasurable).mp hm

private lemma integral_comp_eval_preChange (μ : Measure E) [IsProbabilityMeasure μ]
    {g : E → ℝ} (hg : Measurable g) (k : ℕ) :
    ∫ x : ℕ → E, g (x k) ∂(preChangeStreamLaw μ) = ∫ y, g y ∂μ := by
  change ∫ x : ℕ → E, g ((fun y : ℕ → E ↦ y k) x) ∂(preChangeStreamLaw μ) = _
  rw [← integral_map (measurable_pi_apply k).aemeasurable hg.aestronglyMeasurable,
    preChangeStreamLaw_map_eval]

private lemma supermartingale_prod_exp_preChange {μ₀ : Measure E} [IsProbabilityMeasure μ₀]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) (h_int : Integrable (fun x ↦ Real.exp (ℓ x)) μ₀)
    (h_le : ∫ x, Real.exp (ℓ x) ∂μ₀ ≤ 1) :
    Supermartingale (fun m (x : ℕ → E) ↦ ∏ i ∈ Finset.range m, Real.exp (ℓ (x i)))
      (dataFiltration E) (preChangeStreamLaw μ₀) := by
  let P₀ := preChangeStreamLaw μ₀
  let M : ℕ → (ℕ → E) → ℝ := fun m x ↦ ∏ i ∈ Finset.range m, Real.exp (ℓ (x i))
  let L : ℕ → (ℕ → E) → ℝ := fun m x ↦ Real.exp (ℓ (x m))
  have hexp : Measurable (fun y ↦ Real.exp (ℓ y)) := Real.continuous_exp.measurable.comp hℓ
  have hM_meas : ∀ m, Measurable[dataFiltration E m] (M m) := fun m ↦
    Finset.measurable_prod (Finset.range m) fun i hi ↦
      hexp.comp (measurable_dataFiltration_of_lt (Finset.mem_range.mp hi))
  have hIndep : ∀ m, Indep (dataFiltration E m)
      (MeasurableSpace.comap (fun x : ℕ → E ↦ x m) inferInstance) P₀ := fun m ↦ by
    rw [show P₀ = Measure.infinitePi fun _ ↦ μ₀ from preChangeStreamLaw_def μ₀]
    exact indep_dataFiltration_eval (fun _ ↦ μ₀) m
  have hM_int : ∀ m, Integrable (M m) P₀ := fun m ↦ by
    induction m with
    | zero => simp [M]
    | succ k ih =>
      rw [show M (k + 1) = M k * L k from funext fun x ↦ Finset.prod_range_succ _ k]
      exact IndepFun.integrable_mul (show M k ⟂ᵢ[P₀] L k from indep_of_indep_of_le_left
        (indep_of_indep_of_le_right (hIndep k) (hexp.comp (comap_measurable _)).comap_le)
        (hM_meas k).comap_le) ih (integrable_comp_eval_preChange μ₀ hexp h_int k)
  refine supermartingale_of_setIntegral_succ_le (fun m ↦ (hM_meas m).stronglyMeasurable)
    hM_int fun m s hs ↦ ?_
  have hs_amb : MeasurableSet s := (dataFiltration E).le m s hs
  have hind : s.indicator (M m) ⟂ᵢ[P₀] L m := indep_of_indep_of_le_left
    (indep_of_indep_of_le_right (hIndep m) (hexp.comp (comap_measurable _)).comap_le)
    ((hM_meas m).indicator hs).comap_le
  have h_prod : s.indicator (M (m + 1)) = fun x ↦ s.indicator (M m) x * L m x := by
    ext x; by_cases hx : x ∈ s <;> simp [M, L, Finset.prod_range_succ, hx]
  calc ∫ x in s, M (m + 1) x ∂P₀ = ∫ x, s.indicator (M (m + 1)) x ∂P₀ :=
        (integral_indicator hs_amb).symm
    _ = (∫ x, s.indicator (M m) x ∂P₀) * (∫ x, L m x ∂P₀) := by
        simp_rw [h_prod]; exact hind.integral_fun_mul_eq_mul_integral
          (((hM_meas m).indicator hs).mono ((dataFiltration E).le m) le_rfl).aestronglyMeasurable
          (integrable_comp_eval_preChange μ₀ hexp h_int m).aestronglyMeasurable
    _ = (∫ x in s, M m x ∂P₀) * (∫ y, Real.exp (ℓ y) ∂μ₀) := by
        rw [integral_indicator hs_amb, integral_comp_eval_preChange μ₀ hexp m]
    _ ≤ (∫ x in s, M m x ∂P₀) * 1 := mul_le_mul_of_nonneg_left h_le
        (setIntegral_nonneg hs_amb fun x _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    _ = ∫ x in s, M m x ∂P₀ := mul_one _

/-- Extended-nonnegative pre-change CUSUM tail bound: under
`∫ exp (ℓ) ∂μ₀ ≤ 1`, for every `t : ℕ` and `0 ≤ b`,
`preChangeStreamLaw μ₀ {x | b ≤ cusumStat ℓ t x} ≤ ENNReal.ofReal (Real.exp (-b))`. -/
theorem measure_cusumStat_ge_le_ofReal_exp_neg {μ₀ : Measure E} [IsProbabilityMeasure μ₀]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) (h_int : Integrable (fun x ↦ Real.exp (ℓ x)) μ₀)
    (h_le : ∫ x, Real.exp (ℓ x) ∂μ₀ ≤ 1) (t : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    preChangeStreamLaw μ₀ {x | b ≤ cusumStat ℓ t x} ≤ ENNReal.ofReal (Real.exp (-b)) := by
  rcases hb.eq_or_lt with rfl | hb_pos
  · simpa using (measure_mono (Set.subset_univ _) :
      preChangeStreamLaw μ₀ {x | 0 ≤ cusumStat ℓ t x} ≤ preChangeStreamLaw μ₀ Set.univ)
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp [cusumStat_zero, hb_pos.not_ge]
  let P₀ := preChangeStreamLaw μ₀; let σ : ℕ → ℕ := fun i ↦ if i < t then t - 1 - i else i
  have hσ_inj : Function.Injective σ := fun i j hij ↦ by
    dsimp [σ] at hij; split_ifs at hij <;> omega
  let rev : (ℕ → E) → (ℕ → E) := fun x i ↦ x (σ i)
  let M : ℕ → (ℕ → E) → ℝ := fun m x ↦ ∏ i ∈ Finset.range m, Real.exp (ℓ (x i))
  have hrev_prod : ∀ k < t, ∀ x : ℕ → E,
      ∏ i ∈ Finset.range (t - k), Real.exp (ℓ (rev x i)) =
        ∏ j ∈ Finset.Ico k t, Real.exp (ℓ (x j)) := fun k hk x ↦
    Finset.prod_nbij' (fun i ↦ t - 1 - i) (fun j ↦ t - 1 - j)
      (fun i hi ↦ Finset.mem_Ico.mpr (by rw [Finset.mem_range] at hi; omega))
      (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hj; omega))
      (fun i hi ↦ by rw [Finset.mem_range] at hi; omega)
      (fun j hj ↦ by rw [Finset.mem_Ico] at hj; omega)
      (fun i hi ↦ by rw [Finset.mem_range] at hi; dsimp [rev, σ]; rw [ite_eq_left (by omega)])
  have hset_eq : {x : ℕ → E | b ≤ cusumStat ℓ t x} =
      rev ⁻¹' {y : ℕ → E | ∃ m ≤ t, Real.exp b ≤ M m y} := by
    ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [cusumStat_eq_sup'_sum_Ico ℓ ht_pos x, Finset.le_sup'_iff]; constructor
    · rintro ⟨k, hk, hbk⟩; rw [Finset.mem_range] at hk; refine ⟨t - k, Nat.sub_le t k, ?_⟩
      dsimp [M]; rw [hrev_prod k hk x, ← Real.exp_sum]; exact Real.exp_le_exp.mpr hbk
    · rintro ⟨m, hmt, hbm⟩
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
        simp only [M, hm0, Finset.range_zero, Finset.prod_empty] at hbm
        exact (Real.one_lt_exp_iff.mpr hb_pos).not_ge hbm
      refine ⟨t - m, Finset.mem_range.mpr (by omega), ?_⟩; dsimp [M] at hbm
      rw [← (by omega : t - (t - m) = m), hrev_prod (t - m) (by omega) x, ← Real.exp_sum] at hbm
      exact Real.exp_le_exp.mp hbm
  have hmeas_evt : MeasurableSet {y : ℕ → E | ∃ m ≤ t, Real.exp b ≤ M m y} := by
    rw [show {y : ℕ → E | ∃ m ≤ t, Real.exp b ≤ M m y} =
      ⋃ (m : ℕ) (_ : m ≤ t), {y | Real.exp b ≤ M m y} by ext; simp]
    exact MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_le
      measurable_const (Finset.measurable_prod (Finset.range m) fun i _ ↦
        Real.continuous_exp.measurable.comp (hℓ.comp (measurable_pi_apply i)))
  have h_ville := (supermartingale_prod_exp_preChange hℓ h_int h_le).mul_measure_exists_le_ge_le
    (fun _ ↦ Eventually.of_forall fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    t (Real.toNNReal (Real.exp b))
  rw [show ∫ x, M 0 x ∂P₀ = 1 by simp [M], ENNReal.ofReal_one,
    Real.coe_toNNReal _ (Real.exp_pos b).le] at h_ville
  have hrev_map : P₀.map rev = P₀ := by
    simp only [P₀, preChangeStreamLaw_def, rev]
    exact Measure.map_infinitePi_infinitePi_of_inj hσ_inj
  change P₀ {x | b ≤ cusumStat ℓ t x} ≤ _
  rw [hset_eq, ← Measure.map_apply (Measurable.of_eval fun i ↦ measurable_pi_apply (σ i))
    hmeas_evt, hrev_map]
  calc P₀ {y : ℕ → E | ∃ m ≤ t, Real.exp b ≤ M m y}
      = ENNReal.ofReal (Real.exp (-b)) * (ENNReal.ofReal (Real.exp b) *
          P₀ {y : ℕ → E | ∃ m ≤ t, Real.exp b ≤ M m y}) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos (-b)).le, ← Real.exp_add,
            neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-b)) * 1 := by gcongr; exact h_ville
    _ = ENNReal.ofReal (Real.exp (-b)) := mul_one _

/-- Real-valued pre-change CUSUM tail bound: under `∫ exp (ℓ) ∂μ₀ ≤ 1`, for
every `t : ℕ` and `0 ≤ b`, `(preChangeStreamLaw μ₀).real {x | b ≤ cusumStat ℓ t x} ≤ exp (-b)`. -/
theorem measureReal_cusumStat_ge_le_exp_neg {μ₀ : Measure E} [IsProbabilityMeasure μ₀]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) (h_int : Integrable (fun x ↦ Real.exp (ℓ x)) μ₀)
    (h_le : ∫ x, Real.exp (ℓ x) ∂μ₀ ≤ 1) (t : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (preChangeStreamLaw μ₀).real {x | b ≤ cusumStat ℓ t x} ≤ Real.exp (-b) := by
  rw [measureReal_def, ← ENNReal.toReal_ofReal (Real.exp_pos (-b)).le]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (measure_cusumStat_ge_le_ofReal_exp_neg hℓ h_int h_le t hb)

/-- PDF specialization of the pre-change CUSUM tail bound for `0 ≤ b` and
nonnegative probability densities `f₀, f₁` sharing their zero-set. -/
theorem measureReal_cusumStat_ge_le_exp_neg_of_pdf (ν : Measure E) {f₀ f₁ ℓ : E → ℝ}
    (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) (hf₀_nn : ∀ x, 0 ≤ f₀ x)
    (hf₁_nn : ∀ x, 0 ≤ f₁ x) (hsupp : ∀ x, f₀ x = 0 ↔ f₁ x = 0)
    (hf₀_int : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂ν = 1) (hf₁_int : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂ν = 1)
    (hℓ : ∀ x, ℓ x = Real.log (f₁ x / f₀ x)) (t : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (preChangeStreamLaw (ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x))).real
        {x | b ≤ cusumStat ℓ t x} ≤ Real.exp (-b) := by
  have _ := isProbabilityMeasure_withDensity_ofReal ν hf₀_int
  exact measureReal_cusumStat_ge_le_exp_neg (measurable_llr_of_pdf hf₀ hf₁ hℓ)
    (integrable_exp_llr_of_pdf ν hf₀ hf₁ hf₀_nn hf₁_nn hsupp hf₁_int hℓ)
    (integral_exp_llr_eq_one_of_pdf ν hf₀ hf₁ hf₀_nn hf₁_nn hsupp hf₁_int hℓ).le t hb

end PreChangeTailBound

/-! ### Pre-change CUSUM moment generating function bound -/

section PreChangeMGF

variable {E : Type*} [MeasurableSpace E]

private lemma lintegral_ofReal_exp_mul_cusumStat_le {μ₀ : Measure E} [IsProbabilityMeasure μ₀]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) (h_int : Integrable (fun x ↦ Real.exp (ℓ x)) μ₀)
    (h_le : ∫ x, Real.exp (ℓ x) ∂μ₀ ≤ 1) (t : ℕ) {lam : ℝ} (hlam : lam ∈ Set.Ioo 0 1) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (lam * cusumStat ℓ t x)) ∂(preChangeStreamLaw μ₀) ≤
      ENNReal.ofReal (1 / (1 - lam)) := by
  let P₀ := preChangeStreamLaw μ₀; let vol : Measure ℝ := volume
  have hS_meas : Measurable (cusumStat ℓ t) :=
    ((stronglyAdapted_cusumStat hℓ t).mono ((dataFiltration E).le t)).measurable
  let F : (ℕ → E) → ℝ → ℝ≥0∞ := fun x u ↦
    (Set.Iic (cusumStat ℓ t x)).indicator (fun y ↦ ENNReal.ofReal (lam * Real.exp (lam * y))) u
  have h_ftc : ∀ x : ℕ → E, ENNReal.ofReal (Real.exp (lam * cusumStat ℓ t x)) ≤
      1 + ∫⁻ u in Set.Ioi (0 : ℝ), F x u ∂vol := fun x ↦ by
    by_cases hs : cusumStat ℓ t x ≤ 0
    · exact (ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos hlam.1.le hs))).trans (by simp)
    · push Not at hs
      have hderiv : ∀ u ∈ Set.uIcc 0 (cusumStat ℓ t x),
          HasDerivAt (fun v ↦ Real.exp (lam * v)) (lam * Real.exp (lam * u)) u := fun u _ ↦ by
        simpa [mul_comm] using ((hasDerivAt_id u).const_mul lam).exp
      have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
          lam).intervalIntegrable 0 (cusumStat ℓ t x))
      simp only [mul_zero, Real.exp_zero] at hint_eq
      rw [intervalIntegral.integral_of_le hs.le] at hint_eq
      have h_int_Ioc : IntegrableOn (fun u ↦ lam * Real.exp (lam * u))
          (Set.Ioc 0 (cusumStat ℓ t x)) vol :=
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
          lam).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      have h_res : vol.restrict (Set.Ioc (0 : ℝ) (cusumStat ℓ t x)) =
          (vol.restrict (Set.Ioi (0 : ℝ))).restrict (Set.Iic (cusumStat ℓ t x)) := by
        rw [Measure.restrict_restrict measurableSet_Iic, Set.inter_comm]; rfl
      rw [show Real.exp (lam * cusumStat ℓ t x) =
            1 + ∫ u in Set.Ioc 0 (cusumStat ℓ t x), lam * Real.exp (lam * u) ∂vol by linarith,
        ENNReal.ofReal_add zero_le_one (setIntegral_nonneg measurableSet_Ioc
          fun u _ ↦ mul_nonneg hlam.1.le (Real.exp_pos _).le), ENNReal.ofReal_one,
        ofReal_integral_eq_lintegral_ofReal h_int_Ioc
          (Eventually.of_forall fun _ ↦ mul_nonneg hlam.1.le (Real.exp_pos _).le),
        h_res, lintegral_indicator measurableSet_Iic]
  have hm_pair : Measurable (Function.uncurry F) := by
    rw [show (Function.uncurry F) = {p : (ℕ → E) × ℝ | p.2 ≤ cusumStat ℓ t p.1}.indicator
        (fun p ↦ ENNReal.ofReal (lam * Real.exp (lam * p.2))) by
      ext ⟨x, u⟩; by_cases hu : u ≤ cusumStat ℓ t x <;> simp [F, hu]]
    exact (ENNReal.measurable_ofReal.comp (measurable_const.mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd)))).indicator
      (measurableSet_le measurable_snd (hS_meas.comp measurable_fst))
  have h_inner : ∀ᵐ u ∂(vol.restrict (Set.Ioi (0 : ℝ))),
      (∫⁻ x, F x u ∂P₀) ≤ ENNReal.ofReal (lam * Real.exp ((lam - 1) * u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [show (fun x ↦ F x u) = {x' : ℕ → E | u ≤ cusumStat ℓ t x'}.indicator
        (fun _ ↦ ENNReal.ofReal (lam * Real.exp (lam * u))) by
      ext x; by_cases hx : u ≤ cusumStat ℓ t x <;> simp [F, hx],
      lintegral_indicator (measurableSet_le measurable_const hS_meas), setLIntegral_const]
    refine (mul_le_mul_right (measure_cusumStat_ge_le_ofReal_exp_neg hℓ h_int h_le t
      (Set.mem_Ioi.mp hu).le) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hlam.1.le (Real.exp_pos _).le)]
    congr 1; rw [mul_assoc, ← Real.exp_add]; ring_nf
  have h_val : ∫ u in Set.Ioi (0 : ℝ), lam * Real.exp ((lam - 1) * u) ∂vol = lam / (1 - lam) := by
    rw [integral_const_mul, integral_exp_mul_Ioi (sub_neg.mpr hlam.2) 0, mul_zero, Real.exp_zero]
    have := (sub_neg.mpr hlam.2).ne; have := (sub_pos.mpr hlam.2).ne'; field_simp; ring
  calc ∫⁻ x, ENNReal.ofReal (Real.exp (lam * cusumStat ℓ t x)) ∂P₀
      ≤ ∫⁻ x, (1 + ∫⁻ u in Set.Ioi (0 : ℝ), F x u ∂vol) ∂P₀ := lintegral_mono h_ftc
    _ = 1 + ∫⁻ u in Set.Ioi (0 : ℝ), (∫⁻ x, F x u ∂P₀) ∂vol := by
          rw [lintegral_add_left measurable_const, lintegral_one, measure_univ,
            lintegral_lintegral_swap hm_pair.aemeasurable]
    _ ≤ 1 + ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (lam * Real.exp ((lam - 1) * u)) ∂vol :=
          add_le_add_right (lintegral_mono_ae h_inner) 1
    _ = ENNReal.ofReal (1 / (1 - lam)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal
            ((integrableOn_exp_mul_Ioi (sub_neg.mpr hlam.2) 0).const_mul lam)
            (Eventually.of_forall fun _ ↦ mul_nonneg hlam.1.le (Real.exp_pos _).le),
            h_val, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (div_nonneg hlam.1.le (sub_pos.mpr hlam.2).le)]
          congr 1; have := (sub_pos.mpr hlam.2).ne'; field_simp; ring

/-- Pre-change exponential integrability for `λ ∈ (0, 1)`. -/
theorem integrable_exp_mul_cusumStat {μ₀ : Measure E} [IsProbabilityMeasure μ₀]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) (h_int : Integrable (fun x ↦ Real.exp (ℓ x)) μ₀)
    (h_le : ∫ x, Real.exp (ℓ x) ∂μ₀ ≤ 1) (t : ℕ) {lam : ℝ} (hlam : lam ∈ Set.Ioo 0 1) :
    Integrable (fun x ↦ Real.exp (lam * cusumStat ℓ t x)) (preChangeStreamLaw μ₀) := by
  have hS_meas : Measurable (cusumStat ℓ t) :=
    ((stronglyAdapted_cusumStat hℓ t).mono ((dataFiltration E).le t)).measurable
  refine (lintegral_ofReal_ne_top_iff_integrable
    (Real.continuous_exp.measurable.comp (measurable_const.mul hS_meas)).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).mp ?_
  exact ((lintegral_ofReal_exp_mul_cusumStat_le hℓ h_int h_le t hlam).trans_lt
    ENNReal.ofReal_lt_top).ne

/-- Pre-change CUSUM MGF bound:
`∫ x, Real.exp (λ * cusumStat ℓ t x) ∂(preChangeStreamLaw μ₀) ≤ 1 / (1 - λ)` for `λ ∈ (0, 1)`. -/
theorem integral_exp_mul_cusumStat_le {μ₀ : Measure E} [IsProbabilityMeasure μ₀]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) (h_int : Integrable (fun x ↦ Real.exp (ℓ x)) μ₀)
    (h_le : ∫ x, Real.exp (ℓ x) ∂μ₀ ≤ 1) (t : ℕ) {lam : ℝ} (hlam : lam ∈ Set.Ioo 0 1) :
    ∫ x, Real.exp (lam * cusumStat ℓ t x) ∂(preChangeStreamLaw μ₀) ≤ 1 / (1 - lam) := by
  have hint := integrable_exp_mul_cusumStat hℓ h_int h_le t hlam
  rw [← ENNReal.ofReal_le_ofReal_iff (div_nonneg zero_le_one (sub_pos.mpr hlam.2).le),
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  exact lintegral_ofReal_exp_mul_cusumStat_le hℓ h_int h_le t hlam

/-- PDF specialization of the pre-change CUSUM MGF bound for `λ ∈ (0, 1)`
and nonnegative probability densities `f₀, f₁` sharing their zero-set. -/
theorem integral_exp_mul_cusumStat_le_of_pdf (ν : Measure E) {f₀ f₁ ℓ : E → ℝ}
    (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) (hf₀_nn : ∀ x, 0 ≤ f₀ x)
    (hf₁_nn : ∀ x, 0 ≤ f₁ x) (hsupp : ∀ x, f₀ x = 0 ↔ f₁ x = 0)
    (hf₀_int : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂ν = 1) (hf₁_int : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂ν = 1)
    (hℓ : ∀ x, ℓ x = Real.log (f₁ x / f₀ x)) (t : ℕ) {lam : ℝ} (hlam : lam ∈ Set.Ioo 0 1) :
    ∫ x, Real.exp (lam * cusumStat ℓ t x)
        ∂(preChangeStreamLaw (ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x))) ≤
      1 / (1 - lam) := by
  have _ := isProbabilityMeasure_withDensity_ofReal ν hf₀_int
  exact integral_exp_mul_cusumStat_le (measurable_llr_of_pdf hf₀ hf₁ hℓ)
    (integrable_exp_llr_of_pdf ν hf₀ hf₁ hf₀_nn hf₁_nn hsupp hf₁_int hℓ)
    (integral_exp_llr_eq_one_of_pdf ν hf₀ hf₁ hf₀_nn hf₁_nn hsupp hf₁_int hℓ).le t hlam

end PreChangeMGF

/-! ### Exact CUSUM performance -/

section ExactCusumHelpers

private lemma cusumStat_shift_le {E : Type*} (ℓ : E → ℝ) (τ : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (x : ℕ → E) : cusumStat ℓ k (fun j ↦ x (τ + j)) ≤ cusumStat ℓ (τ + k) x := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [cusumStat_succ, cusumStat_zero, cusumStat_succ, max_self, zero_add, add_zero]
    simpa only [zero_add] using add_le_add (le_max_left 0 (cusumStat ℓ τ x)) le_rfl
  | succ m hm ih =>
    rw [cusumStat_succ, ← add_assoc, cusumStat_succ]
    exact add_le_add (max_le_max_left 0 ih) le_rfl

private lemma toENNReal_cusumStop_sub_le_shift {E : Type*} (ℓ : E → ℝ) (τ : ℕ) (b : ℝ)
    (x : ℕ → E) :
    ENat.toENNReal (cusumStop ℓ b x) - (τ : ℝ≥0∞) ≤
      ENat.toENNReal (cusumStop ℓ b (fun j ↦ x (τ + j))) := by
  refine tsub_le_iff_left.mpr ?_
  by_cases htop : cusumStop ℓ b (fun j ↦ x (τ + j)) = ⊤
  · rw [show ENat.toENNReal (cusumStop ℓ b (fun j ↦ x (τ + j))) = ⊤ from
      htop ▸ ENat.toENNReal_top, add_top]; exact le_top
  · have hge : b ≤ stoppedValue (cusumStat ℓ) (cusumStop ℓ b) (fun j ↦ x (τ + j)) := by
      rw [cusumStop_eq_hittingAfter] at htop ⊢; exact hittingAfter_mem_set_of_ne_top htop
    have h1 := one_le_cusumStop ℓ b (fun j ↦ x (τ + j))
    lift cusumStop ℓ b (fun j ↦ x (τ + j)) to ℕ using htop with m hm
    have hm1 : 1 ≤ m := WithTop.coe_le_coe.mp (hm ▸ h1)
    have hb_le : b ≤ cusumStat ℓ m (fun j ↦ x (τ + j)) := by
      rw [stoppedValue, ← hm] at hge; exact hge
    have hle_sum : cusumStop ℓ b x ≤ ((τ + m : ℕ) : ℕ∞) := cusumStop_le_iff.mpr
      ⟨τ + m, Nat.add_pos_right τ hm1, le_rfl, hb_le.trans (cusumStat_shift_le ℓ τ hm1 x)⟩
    have h_coe : ENat.toENNReal ((τ + m : ℕ) : ℕ∞) =
        (τ : ℝ≥0∞) + ENat.toENNReal (m : ℕ∞) := by simp [Nat.cast_add]
    exact (ENat.toENNReal_mono hle_sum).trans_eq h_coe

private lemma cusumStat_mono_of_le {E : Type*} {ℓ₁ ℓ₂ : E → ℝ} (h : ∀ y, ℓ₁ y ≤ ℓ₂ y)
    (t : ℕ) (x : ℕ → E) : cusumStat ℓ₁ t x ≤ cusumStat ℓ₂ t x := by
  induction t with
  | zero => simp [cusumStat_zero]
  | succ k ih => rw [cusumStat_succ, cusumStat_succ]; exact add_le_add (max_le_max_left 0 ih) (h _)

private lemma abs_min_le_abs_of_nonneg {a M : ℝ} (hM : 0 ≤ M) : |min a M| ≤ |a| := by
  by_cases ha : a ≤ M
  · simp [min_eq_left ha]
  · rw [min_eq_right (le_of_not_ge ha), abs_of_nonneg hM]
    exact (le_of_not_ge ha).trans (le_abs_self a)

private lemma cusumProcess_le_of_tendsto_div {a : ℕ → ℝ} {I₀ c : ℝ} (hc : I₀ < c) (hI₀ : 0 < I₀)
    (hlim : Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, a j) / n) atTop (𝓝 I₀)) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ t ≤ N, cusumProcess (fun k (_ : Unit) ↦ a k) t () ≤ c * N := by
  let η : ℝ := (c - I₀) / 3; have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hlim η hη
  let K₁ : ℕ := max K₀ 1; let B : ℝ := ∑ n ∈ Finset.range K₁, |∑ j ∈ Finset.range n, a j - n * I₀|
  have h_all : ∀ n : ℕ, |∑ j ∈ Finset.range n, a j - n * I₀| ≤ η * n + B := fun n ↦ by
    by_cases hn : n < K₁
    · exact (Finset.single_le_sum (f := fun m ↦ |∑ j ∈ Finset.range m, a j - m * I₀|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hn)).trans
        (le_add_of_nonneg_left (mul_nonneg hη.le (Nat.cast_nonneg n)))
    · have hn_pos : (0 : ℝ) < n := by
        exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one ((le_max_right K₀ 1).trans (le_of_not_gt hn))
      have hdiv := (Real.dist_eq _ _ ▸ hK₀ n ((le_max_left K₀ 1).trans (le_of_not_gt hn))).le
      rw [show (∑ j ∈ Finset.range n, a j) / n - I₀ =
        ((∑ j ∈ Finset.range n, a j) - n * I₀) / n by field_simp [hn_pos.ne'],
        abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos] at hdiv
      exact hdiv.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  refine ⟨max K₁ (Nat.ceil (2 * B / η)), fun N hNK t htN ↦ ?_⟩
  rw [cusumProcess_eq_sup'_sum_Ico]
  refine Finset.sup'_le Finset.nonempty_range_add_one _ fun k hk ↦ ?_
  have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hI_le : (t : ℝ) * I₀ - (k : ℝ) * I₀ ≤ N * I₀ := by
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_right
      (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), (Nat.cast_le.mpr htN : (t : ℝ) ≤ N)])
      hI₀.le
  have h2B : 2 * B ≤ η * N := by
    rw [mul_comm η]; exact (div_le_iff₀ hη).mp ((Nat.le_ceil _).trans
      (Nat.cast_le.mpr ((le_max_right K₁ _).trans hNK)))
  have hcN_eq : c * N = N * I₀ + 3 * (η * N) := by
    have hc_eq : I₀ + 3 * η = c := by dsimp [η]; ring
    rw [← hc_eq]; ring
  rw [eq_sub_of_add_eq' (Finset.sum_range_add_sum_Ico a hkt), hcN_eq]
  linarith [(le_abs_self _).trans (h_all t), (neg_le_abs _).trans (h_all k),
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr htN) hη.le,
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hkt.trans htN)) hη.le]

end ExactCusumHelpers

section ExactCusumPerformance

variable {E : Type*} [MeasurableSpace E]

private lemma condExp_coord_comp_preChange (μ : Measure E) [IsProbabilityMeasure μ]
    {g : E → ℝ} (hg : Measurable g) (n : ℕ) :
    (preChangeStreamLaw μ)[fun x : ℕ → E ↦ g (x n) | dataFiltration E n] =ᵐ[preChangeStreamLaw μ]
      fun _ ↦ ∫ y, g y ∂μ := by
  have hindep : ∀ k, Indep (dataFiltration E k)
      (MeasurableSpace.comap (fun x : ℕ → E ↦ g (x k)) inferInstance) (preChangeStreamLaw μ) :=
    fun k ↦ by
      rw [show (fun x : ℕ → E ↦ g (x k)) = g ∘ (fun x ↦ x k) from rfl,
        ← MeasurableSpace.comap_comp, preChangeStreamLaw_def]
      exact indep_of_indep_of_le_right (indep_dataFiltration_eval (fun _ ↦ μ) k)
        (MeasurableSpace.comap_mono hg.comap_le)
  filter_upwards [condExp_comp_of_indep
    (fun k ↦ (hg.comp (measurable_dataFiltration_succ E k)).stronglyMeasurable)
    hindep id measurable_id n] with x hx
  exact hx.trans (integral_comp_eval_preChange μ hg n)

/-- Pre-change ARL lower bound for classical CUSUM at threshold `b = Real.log γ` (`1 < γ`). -/
theorem classicalArl_cusumStop_log_ge {μ₀ : Measure E} [IsProbabilityMeasure μ₀]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) (h_int : Integrable (fun x ↦ Real.exp (ℓ x)) μ₀)
    (h_le : ∫ x, Real.exp (ℓ x) ∂μ₀ ≤ 1) {γ : ℝ} (hγ : 1 < γ) :
    ENNReal.ofReal γ ≤ classicalArl μ₀ (cusumStop ℓ (Real.log γ)) := by
  have hexp_meas : Measurable (fun y ↦ Real.exp (ℓ y)) := Real.continuous_exp.measurable.comp hℓ
  rw [classicalArl_def]; simp_rw [cusumStop_eq_cusumStoppingTime_of_pos ℓ (Real.log_pos hγ)]
  refine ofReal_le_lintegral_cusumStoppingTime_log hγ
    (fun k ↦ (hℓ.comp (measurable_dataFiltration_succ E k)).stronglyMeasurable)
    (integrable_comp_eval_preChange μ₀ hexp_meas h_int) (fun k ↦ ?_)
  filter_upwards [condExp_coord_comp_preChange μ₀ hexp_meas k] with x hx; exact hx.le.trans h_le

/-- Reduction of Lorden's WADD to the `τ = 0` post-change expectation for classical CUSUM. -/
theorem classicalWadd_cusumStop_eq (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] {ℓ : E → ℝ} (hℓ : Measurable ℓ) (b : ℝ) :
    classicalWadd μ₀ μ₁ (cusumStop ℓ b) =
      ∫⁻ x, ENat.toENNReal (cusumStop ℓ b x) ∂(preChangeStreamLaw μ₁) := by
  rw [classicalWadd_def]; refine le_antisymm (iSup_le fun τ ↦ ?_) ?_
  · let Pτ := dataStreamLaw μ₀ μ₁ τ; let shiftStream : (ℕ → E) → (ℕ → E) := fun x j ↦ x (τ + j)
    let g : (ℕ → E) → ℝ≥0∞ := fun x ↦ ENat.toENNReal (cusumStop ℓ b x)
    have hg_meas : Measurable g := (measurable_of_countable _).comp
      (isStoppingTime_cusumStop hℓ b).measurable'
    refine (condEssSup_mono (dataFiltration E τ) Pτ
      (toENNReal_cusumStop_sub_le_shift ℓ τ b)).trans (condEssSup_le_of_forall fun s hs ↦ ?_)
    let S : Set ℕ := {k : ℕ | k < τ}; let T : Set ℕ := {k : ℕ | τ ≤ k}
    have hST : Disjoint S T :=
      Set.disjoint_left.mpr fun k h1 h2 ↦ (Set.mem_ofPred_eq.mp h1).not_ge (Set.mem_ofPred_eq.mp h2)
    have hprob : ∀ i : ℕ, IsProbabilityMeasure (if i < τ then μ₀ else μ₁) := fun i ↦ by
      split_ifs <;> infer_instance
    have hind : Indep (MeasurableSpace.comap (S.domRestrict : (ℕ → E) → S → E) inferInstance)
        (MeasurableSpace.comap (T.domRestrict : (ℕ → E) → T → E) inferInstance) Pτ := by
      rw [show Pτ = Measure.infinitePi fun i ↦ if i < τ then μ₀ else μ₁ from
        dataStreamLaw_def μ₀ μ₁ τ]
      exact TauCeti.Probability.indepFun_domRestrict_infinitePi _ hST
    have hF_le : dataFiltration E τ ≤
        MeasurableSpace.comap (S.domRestrict : (ℕ → E) → S → E) inferInstance := by
      rw [dataFiltration_def]; refine iSup₂_le fun k hk ↦ ?_
      change MeasurableSpace.comap
        ((fun z : S → E ↦ z ⟨k, hk⟩) ∘ (S.domRestrict : (ℕ → E) → S → E)) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply (⟨k, hk⟩ : S)).comap_le
    have hT_proj : Measurable (fun (z : T → E) j ↦ z ⟨τ + j, Nat.le_add_right τ j⟩) :=
      Measurable.of_eval fun j ↦ measurable_pi_apply (⟨τ + j, Nat.le_add_right τ j⟩ : T)
    have hg_shift_meas : Measurable[MeasurableSpace.comap
        (T.domRestrict : (ℕ → E) → T → E) inferInstance] (fun x ↦ g (shiftStream x)) :=
      (hg_meas.comp hT_proj).comp (comap_measurable (T.domRestrict : (ℕ → E) → T → E))
    have hmap : Pτ.map shiftStream = preChangeStreamLaw μ₁ := by
      rw [show Pτ = Measure.infinitePi fun i ↦ if i < τ then μ₀ else μ₁ from
        dataStreamLaw_def μ₀ μ₁ τ, preChangeStreamLaw_def,
        show shiftStream = fun x j ↦ x (τ + j) from rfl,
        Measure.map_infinitePi_infinitePi_of_inj (add_right_injective τ)]
      congr 1; ext j; simp
    have hs_amb : MeasurableSet s := (dataFiltration E).le τ s hs
    have h_ind_mul : s.indicator (fun x ↦ g (shiftStream x)) =
        fun x ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) x * g (shiftStream x) := by
      ext x; by_cases hx : x ∈ s <;> simp [hx]
    have h_mul := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      (f := s.indicator fun _ ↦ (1 : ℝ≥0∞)) (S.measurable_restrict).comap_le
      (T.measurable_restrict).comap_le hind (measurable_const.indicator (hF_le s hs)) hg_shift_meas
    rw [← lintegral_indicator hs_amb, h_ind_mul, h_mul, lintegral_indicator hs_amb,
      setLIntegral_const s 1, one_mul,
      ← lintegral_map hg_meas (Measurable.of_eval fun j ↦ measurable_pi_apply (τ + j)),
      hmap, mul_comm]
  · refine le_iSup_of_le 0 ?_; rw [dataFiltration_zero, dataStreamLaw_zero, condEssSup_bot]; simp

private lemma lintegral_cusumStop_log_le_of_trunc (μ₁ : Measure E) [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) (hℓ_int : Integrable ℓ μ₁) {M : ℝ} (hM : 0 ≤ M)
    (hμM : 0 < ∫ y, min (ℓ y) M ∂μ₁) {γ : ℝ} (hγ : 1 < γ) :
    ∫⁻ x, ENat.toENNReal (cusumStop ℓ (Real.log γ) x) ∂(preChangeStreamLaw μ₁) ≤
      ENNReal.ofReal ((Real.log γ + M) / ∫ y, min (ℓ y) M ∂μ₁) := by
  let P₁ := preChangeStreamLaw μ₁; let ℓM : E → ℝ := fun y ↦ min (ℓ y) M
  have hℓM_meas : Measurable ℓM := hℓ.min measurable_const
  have hℓM_int : Integrable ℓM μ₁ := hℓ_int.mono hℓM_meas.aestronglyMeasurable
    (Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using abs_min_le_abs_of_nonneg hM)
  have hstop_le : ∀ x, cusumStop ℓ (Real.log γ) x ≤
      cusumStoppingTime (fun k x' ↦ ℓM (x' k)) (Real.log γ) x := fun x ↦ by
    refine le_trans ?_ (cusumStop_eq_cusumStoppingTime_of_pos ℓM (Real.log_pos hγ) x).le
    rw [cusumStop_def, cusumStop_def]; refine le_sInf ?_; rintro _ ⟨t, ⟨ht, hbt⟩, rfl⟩
    exact sInf_le ⟨t, ⟨ht, hbt.trans (cusumStat_mono_of_le (fun y ↦ min_le_left _ M) t x)⟩, rfl⟩
  refine (lintegral_mono fun x ↦ ENat.toENNReal_mono (hstop_le x)).trans
    (lintegral_cusumStoppingTime_log_le_ofReal_div hγ hμM hM
      (fun k ↦ (hℓM_meas.comp (measurable_dataFiltration_succ E k)).stronglyMeasurable)
      (integrable_comp_eval_preChange μ₁ hℓM_meas hℓM_int) (fun k ↦ ?_)
      fun k ↦ Eventually.of_forall fun x ↦ min_le_right _ M)
  filter_upwards [condExp_coord_comp_preChange μ₁ hℓM_meas k] with x hx; exact hx.symm.le

private lemma ae_cusumProcess_le_eventually (μ₁ : Measure E) [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) (hℓ_int : Integrable ℓ μ₁) {c : ℝ} (hc : ∫ y, ℓ y ∂μ₁ < c)
    (hI₀ : 0 < ∫ y, ℓ y ∂μ₁) :
    ∀ᵐ x ∂(preChangeStreamLaw μ₁), ∃ K : ℕ, ∀ N ≥ K, ∀ t ≤ N,
      cusumProcess (fun k x' ↦ ℓ (x' k)) t x ≤ c * N := by
  let P₁ := preChangeStreamLaw μ₁; let X : ℕ → (ℕ → E) → ℝ := fun k x ↦ ℓ (x k)
  have hindep : Pairwise ((· ⟂ᵢ[P₁] ·) on X) := fun i j hij ↦ by
    have hi : iIndepFun X P₁ := by
      rw [show P₁ = Measure.infinitePi fun _ ↦ μ₁ from preChangeStreamLaw_def μ₁]
      exact iIndepFun_infinitePi (X := fun _ ↦ ℓ) fun _ ↦ hℓ
    exact hi.indepFun hij
  have hident : ∀ i, IdentDistrib (X i) (X 0) P₁ P₁ := fun i ↦
    ⟨(hℓ.comp (measurable_pi_apply i)).aemeasurable,
     (hℓ.comp (measurable_pi_apply 0)).aemeasurable, by
       change P₁.map (ℓ ∘ fun x ↦ x i) = P₁.map (ℓ ∘ fun x ↦ x 0)
       rw [← Measure.map_map hℓ (measurable_pi_apply i),
         ← Measure.map_map hℓ (measurable_pi_apply 0),
         preChangeStreamLaw_map_eval, preChangeStreamLaw_map_eval]⟩
  have hslln := strong_law_ae_real X (integrable_comp_eval_preChange μ₁ hℓ hℓ_int 0) hindep hident
  rw [integral_comp_eval_preChange μ₁ hℓ 0] at hslln
  filter_upwards [hslln] with x hx
  have hproc : ∀ t, cusumProcess (fun k x' ↦ ℓ (x' k)) t x =
      cusumProcess (fun k (_ : Unit) ↦ ℓ (x k)) t () := fun t ↦ by
    induction t with
    | zero => simp [cusumProcess_zero]
    | succ k ih => rw [cusumProcess_succ, cusumProcess_succ, ih]
  obtain ⟨K, hK⟩ := cusumProcess_le_of_tendsto_div hc hI₀ hx
  exact ⟨K, fun N hN t htN ↦ (hproc t).le.trans (hK N hN t htN)⟩

/-- First-order asymptotic optimality of classical CUSUM WADD: for `Integrable ℓ μ₁` with `0 <
I₀ := ∫ x, ℓ x ∂μ₁`,
`(classicalWadd μ₀ μ₁ (cusumStop ℓ (Real.log γ))).toReal / (Real.log γ / I₀) → 1` as `γ → ∞`. -/
theorem tendsto_classicalWadd_cusumStop_log_div (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] {ℓ : E → ℝ} (hℓ : Measurable ℓ) (hℓ_int : Integrable ℓ μ₁)
    (hI₀ : 0 < ∫ x, ℓ x ∂μ₁) :
    Tendsto (fun γ : ℝ ↦
        (classicalWadd μ₀ μ₁ (cusumStop ℓ (Real.log γ))).toReal / (Real.log γ / ∫ x, ℓ x ∂μ₁))
      atTop (𝓝 1) := by
  let I₀ : ℝ := ∫ x, ℓ x ∂μ₁; let P₁ := preChangeStreamLaw μ₁
  let ratio : ℝ → ℝ := fun γ ↦
    (classicalWadd μ₀ μ₁ (cusumStop ℓ (Real.log γ))).toReal / (Real.log γ / I₀)
  have h_wadd_eq : ∀ b : ℝ, classicalWadd μ₀ μ₁ (cusumStop ℓ b) =
      ∫⁻ x, ENat.toENNReal (cusumStop ℓ b x) ∂P₁ := fun b ↦ classicalWadd_cusumStop_eq μ₀ μ₁ hℓ b
  have h_trunc_lim : Tendsto (fun M : ℕ ↦ ∫ y, min (ℓ y) (M : ℝ) ∂μ₁) atTop (𝓝 I₀) :=
    tendsto_integral_of_dominated_convergence (fun y ↦ |ℓ y|)
      (fun M ↦ (hℓ.min measurable_const).aestronglyMeasurable) hℓ_int.abs
      (fun M ↦ Eventually.of_forall fun y ↦ by
        simpa [Real.norm_eq_abs] using abs_min_le_abs_of_nonneg (Nat.cast_nonneg M))
      (Eventually.of_forall fun y ↦ tendsto_const_nhds.congr' <| by
        obtain ⟨M₀, hM₀⟩ := exists_nat_ge (ℓ y)
        filter_upwards [eventually_ge_atTop M₀] with M hM
        exact (min_eq_left (hM₀.trans (Nat.cast_le.mpr hM))).symm)
  have h_wadd_ne_top : ∀ {γ : ℝ}, 1 < γ →
      classicalWadd μ₀ μ₁ (cusumStop ℓ (Real.log γ)) ≠ ⊤ := fun {γ} hγ ↦ by
    obtain ⟨M₀, hM₀⟩ := ((tendsto_order.1 h_trunc_lim).1 0 hI₀).exists; rw [h_wadd_eq]
    exact ((lintegral_cusumStop_log_le_of_trunc μ₁ hℓ hℓ_int (Nat.cast_nonneg M₀) hM₀ hγ).trans_lt
      ENNReal.ofReal_lt_top).ne
  rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let a₀ : ℝ := max a (1 / 2)
    have ha₀_pos : 0 < a₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have ha₀_lt : a₀ < 1 := max_lt ha (by norm_num)
    let δ : ℝ := (1 - a₀) / 4
    have h1δ_pos : 0 < 1 - δ := by dsimp [δ]; linarith [ha₀_lt, ha₀_pos]
    have hcube : a₀ < (1 - δ) ^ 3 :=
      (by dsimp [δ]; linarith [ha₀_lt] : a₀ < 1 - 3 * δ).trans_le (by nlinarith [sq_nonneg δ])
    let c : ℝ := I₀ / (1 - δ)
    have hc : I₀ < c := (lt_div_iff₀ h1δ_pos).mpr (by dsimp [δ]; nlinarith [ha₀_lt, ha₀_pos])
    let G : ℕ → Set (ℕ → E) := fun K ↦
      {x | ∀ N ≥ K, ∀ t ≤ N, cusumProcess (fun k x' ↦ ℓ (x' k)) t x ≤ c * N}
    have hG_meas : ∀ K, MeasurableSet (G K) := fun K ↦ by
      rw [show G K = ⋂ (N : ℕ) (_ : K ≤ N) (t : ℕ) (_ : t ≤ N),
        {x | cusumProcess (fun k x' ↦ ℓ (x' k)) t x ≤ c * N} by ext; simp [G]]
      exact MeasurableSet.iInter fun N ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun _ ↦
          measurableSet_le ((stronglyAdapted_cusumProcess (ℱ := dataFiltration E) fun k ↦
            (hℓ.comp (measurable_dataFiltration_succ E k)).stronglyMeasurable) t |>.mono
              ((dataFiltration E).le t)).measurable measurable_const
    have hG_univ : P₁ (⋃ K : ℕ, G K) = 1 := by
      have hsub : (⋃ K : ℕ, G K)ᶜ ⊆ {x | ¬ ∃ K : ℕ, ∀ N ≥ K, ∀ t ≤ N,
          cusumProcess (fun k x' ↦ ℓ (x' k)) t x ≤ c * N} := fun x hx hmem ↦
        hx (Set.mem_iUnion.mpr hmem)
      exact (prob_compl_eq_zero_iff (MeasurableSet.iUnion hG_meas)).mp
        (measure_mono_null hsub (ae_iff.mp (ae_cusumProcess_le_eventually μ₁ hℓ hℓ_int hc hI₀)))
    have hG_lim : Tendsto (fun K : ℕ ↦ P₁ (G K)) atTop (𝓝 1) :=
      (tendsto_measure_iUnion_atTop (s := G) fun _ _ hmn _ hx N hN t ht ↦ by
        dsimp [G] at hx ⊢; exact hx N (hmn.trans hN) t ht).trans (by rw [hG_univ])
    let p : ℝ := 1 - δ
    obtain ⟨K, hGK⟩ := ((tendsto_order.1 hG_lim).1 (ENNReal.ofReal p)
      (ENNReal.ofReal_lt_one.mpr (by dsimp [p, δ]; linarith [ha₀_lt]))).exists
    have hlim_rhs : Tendsto (fun γ : ℝ ↦ p * ((1 - δ) ^ 2 - I₀ / Real.log γ))
        atTop (𝓝 (p * (1 - δ) ^ 2)) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop))
    have h_N_lim : Tendsto (fun γ : ℝ ↦ Nat.floor ((1 - δ) * (Real.log γ / c))) atTop atTop :=
      tendsto_nat_floor_atTop.comp
        ((Real.tendsto_log_atTop.atTop_div_const (hI₀.trans hc)).const_mul_atTop h1δ_pos)
    filter_upwards [eventually_gt_atTop (1 : ℝ), h_N_lim.eventually_ge_atTop K,
      (tendsto_order.1 hlim_rhs).1 a₀ (by
        have hp_eq : p * (1 - δ) ^ 2 = (1 - δ) ^ 3 := by dsimp [p]; ring
        exact hp_eq ▸ hcube)] with γ hγ hNK hγ_lb
    let N : ℕ := Nat.floor ((1 - δ) * (Real.log γ / c))
    have hlog_pos : 0 < Real.log γ := Real.log_pos hγ
    have hc_pos : 0 < c := hI₀.trans hc
    have hcN_lt : c * N < Real.log γ := by
      have hN_le := Nat.floor_le (mul_nonneg h1δ_pos.le (div_nonneg hlog_pos.le hc_pos.le))
      calc c * (N : ℝ) ≤ (1 - δ) * Real.log γ :=
            (mul_le_mul_of_nonneg_left hN_le hc_pos.le).trans_eq (by field_simp [hc_pos.ne'])
        _ < Real.log γ := by dsimp [δ]; nlinarith [ha₀_lt]
    have hN_lt_stop : ∀ x ∈ G K, (N : WithTop ℕ) < cusumStop ℓ (Real.log γ) x := by
      intro x hx; by_contra hle; push Not at hle
      obtain ⟨t, _, htN, hbt⟩ := cusumStop_le_iff.mp hle
      linarith [hbt.trans ((max_zero_cusumStat_eq_cusumProcess ℓ t x ▸ le_max_right 0 _).trans
        (hx N hNK t htN))]
    have h_real_le : (N : ℝ) * p ≤ (classicalWadd μ₀ μ₁ (cusumStop ℓ (Real.log γ))).toReal := by
      have hp0 : 0 ≤ p := h1δ_pos.le
      have h_enn_le : (N : ℝ≥0∞) * ENNReal.ofReal p ≤
          classicalWadd μ₀ μ₁ (cusumStop ℓ (Real.log γ)) := by
        rw [h_wadd_eq]
        calc (N : ℝ≥0∞) * ENNReal.ofReal p ≤ (N : ℝ≥0∞) * P₁ (G K) := by gcongr
          _ = ∫⁻ _ in G K, (N : ℝ≥0∞) ∂P₁ := (setLIntegral_const (G K) (N : ℝ≥0∞)).symm
          _ ≤ ∫⁻ x in G K, ENat.toENNReal (cusumStop ℓ (Real.log γ) x) ∂P₁ :=
              setLIntegral_mono' (hG_meas K) fun x hx ↦
                ENat.toENNReal_coe N ▸ ENat.toENNReal_mono (hN_lt_stop x hx).le
          _ ≤ ∫⁻ x, ENat.toENNReal (cusumStop ℓ (Real.log γ) x) ∂P₁ :=
              setLIntegral_le_lintegral _ _
      simpa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hp0] using
        ENNReal.toReal_mono (h_wadd_ne_top hγ) h_enn_le
    have h_lb : p * ((1 - δ) ^ 2 - I₀ / Real.log γ) < ratio γ := by
      have h1 := mul_lt_mul_of_pos_right (Nat.sub_one_lt_floor ((1 - δ) * (Real.log γ / c))) h1δ_pos
      refine (div_lt_div_of_pos_right (h1.trans_le h_real_le) (div_pos hlog_pos hI₀)).trans_eq' ?_
      dsimp [c, ratio, I₀]; have := hlog_pos.ne'; have := hI₀.ne'; have := h1δ_pos.ne'
      field_simp; ring
    exact (le_max_left a (1 / 2)).trans_lt (hγ_lb.trans h_lb)
  · have hdiv_lim : Tendsto (fun M : ℕ ↦ I₀ / ∫ y, min (ℓ y) (M : ℝ) ∂μ₁) atTop (𝓝 1) := by
      rw [← div_self hI₀.ne']; exact (tendsto_const_nhds (x := I₀)).div h_trunc_lim hI₀.ne'
    obtain ⟨M, hμM_pos, hμM_lt⟩ := (((tendsto_order.1 h_trunc_lim).1 0 hI₀).and
      ((tendsto_order.1 hdiv_lim).2 ((1 + b) / 2) (by linarith))).exists
    let μM : ℝ := ∫ y, min (ℓ y) (M : ℝ) ∂μ₁
    have h0 : Tendsto (fun γ : ℝ ↦ 1 + (M : ℝ) / Real.log γ) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
    have h_rhs_lim : Tendsto (fun γ : ℝ ↦ (I₀ / μM) * (1 + (M : ℝ) / Real.log γ))
        atTop (𝓝 (I₀ / μM)) := by
      simpa only [add_zero, mul_one] using (tendsto_const_nhds (x := I₀ / μM)).mul h0
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      (tendsto_order.1 h_rhs_lim).2 b (by linarith)] with γ hγ hγ_rhs
    have hlog_pos : 0 < Real.log γ := Real.log_pos hγ
    have hwadd_le : (classicalWadd μ₀ μ₁ (cusumStop ℓ (Real.log γ))).toReal ≤
        (Real.log γ + M) / μM := by
      rw [h_wadd_eq]
      have h_toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (lintegral_cusumStop_log_le_of_trunc μ₁ hℓ hℓ_int (Nat.cast_nonneg M) hμM_pos hγ)
      rwa [ENNReal.toReal_ofReal (div_nonneg (add_nonneg hlog_pos.le (Nat.cast_nonneg M))
        hμM_pos.le)] at h_toReal
    have hratio_le : ratio γ ≤ (I₀ / μM) * (1 + (M : ℝ) / Real.log γ) := by
      dsimp [ratio, I₀]
      refine (div_le_div_of_nonneg_right hwadd_le (div_pos hlog_pos hI₀).le).trans_eq ?_
      have := hlog_pos.ne'; have := hI₀.ne'; have := hμM_pos.ne'; field_simp
    exact hratio_le.trans_lt hγ_rhs

/-- Complete PDF specialization of Lemma 1 for distinct
induced probability laws and `Integrable ℓ μ₁`: pre-change ARL lower bound and asymptotic WADD. -/
theorem exactCusum_performance_of_pdf (ν : Measure E) {f₀ f₁ ℓ : E → ℝ} (hf₀ : Measurable f₀)
    (hf₁ : Measurable f₁) (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hsupp : ∀ x, f₀ x = 0 ↔ f₁ x = 0) (hf₀_int : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂ν = 1)
    (hf₁_int : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂ν = 1) (hℓ : ∀ x, ℓ x = Real.log (f₁ x / f₀ x))
    (hne : (ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) ≠
      (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x)))
    (hℓ_int : Integrable ℓ (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x))) :
    (∀ γ : ℝ, 1 < γ →
        ENNReal.ofReal γ ≤
          classicalArl (ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x))
            (cusumStop ℓ (Real.log γ))) ∧
      Tendsto (fun γ : ℝ ↦
          (classicalWadd (ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x))
            (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
            (cusumStop ℓ (Real.log γ))).toReal /
            (Real.log γ / ∫ x, ℓ x ∂(ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x))))
        atTop (𝓝 1) := by
  let μ₀ := ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x)
  let μ₁ := ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x)
  have _ := isProbabilityMeasure_withDensity_ofReal ν hf₀_int
  have _ := isProbabilityMeasure_withDensity_ofReal ν hf₁_int
  have hℓ_meas := measurable_llr_of_pdf hf₀ hf₁ hℓ
  have hI₀ := integral_llr_pos_of_pdf ν hf₀ hf₁ hf₀_nn hf₁_nn
    (fun x ↦ (hsupp x).mp) hf₀_int hf₁_int hℓ hne hℓ_int
  refine ⟨fun γ hγ ↦ classicalArl_cusumStop_log_ge hℓ_meas
    (integrable_exp_llr_of_pdf ν hf₀ hf₁ hf₀_nn hf₁_nn hsupp hf₁_int hℓ)
    (integral_exp_llr_eq_one_of_pdf ν hf₀ hf₁ hf₀_nn hf₁_nn hsupp hf₁_int hℓ).le hγ,
    tendsto_classicalWadd_cusumStop_log_div μ₀ μ₁ hℓ_meas hℓ_int hI₀⟩

end ExactCusumPerformance

end Papers.arxiv_2509_02768

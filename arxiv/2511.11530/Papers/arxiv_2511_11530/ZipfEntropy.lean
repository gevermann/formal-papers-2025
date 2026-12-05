module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Pérez-Casany, Ariel Duarte-López, and
   Jordi Valero, "Exploring the Zipf Distribution Through the Lens of Mixtures", arXiv:2511.11530
   (v1), https://arxiv.org/abs/2511.11530v1. Original paper copyright (c) 2025 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2511_11530/README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2511_11530.ZipfMLE

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Section 2.4: Maximum Shannon Entropy Characterization of the Zipf Distribution

Formalization of the maximum Shannon entropy characterization (Visser 2013) and concrete entropy
witnesses of Marta Pérez-Casany, Ariel Duarte-López, and Jordi Valero, *Exploring the Zipf
Distribution Through the Lens of Mixtures* (`arXiv:2511.11530v1`), using
`TauCeti.Probability.zipfMeasure` as the canonical carrier on `ℕ` and
`InformationTheory.shannonEntropy` as the canonical entropy carrier.

## Main declarations

- **Maximum Shannon entropy**:
  - `Papers.arxiv_2511_11530.shannonEntropy_zipfMeasure`,
    `Papers.arxiv_2511_11530.shannonEntropy_zipfMeasure_ne_top`,
    `Papers.arxiv_2511_11530.zipfMeasure_max_entropy`,
    `Papers.arxiv_2511_11530.zipfMeasure_max_entropy_eq_iff`,
    `Papers.arxiv_2511_11530.existsUnique_zipfMeasure_max_entropy_of_log_mean`: closed form for
    `InformationTheory.shannonEntropy (zipfMeasure α)`, finiteness, and unique entropy maximization
    on `{1, 2, ...}` for fixed `E[log X]` (both for fixed `α` and for arbitrary `c > 0`).
- **Concrete entropy witnesses**:
  - `Papers.arxiv_2511_11530.zipf_two_mle_and_max_entropy_witness`,
    `Papers.arxiv_2511_11530.zipf_max_entropy_strict_witness`.

## Source correspondence

- `template.tex` (`arXiv:2511.11530v1`, Section 2
  `\label{section_zipf}`, line 187):
  - Maximum Shannon entropy (line 187): `InformationTheory.shannonEntropy`,
    `shannonEntropy_zipfMeasure`, `shannonEntropy_zipfMeasure_ne_top`,
    `zipfMeasure_max_entropy`, `zipfMeasure_max_entropy_eq_iff`,
    `existsUnique_zipfMeasure_max_entropy_of_log_mean`.
-/

@[expose] public section

noncomputable section

open Filter InformationTheory MeasureTheory Real Set TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2511_11530

private lemma tsum_measureReal_singleton_eq_one (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    HasSum (fun k : ℕ ↦ μ.real {k}) 1 := by
  have hint : Integrable (fun _ : ℕ ↦ (1 : ℝ)) μ := integrable_const 1
  have heq : ∫ _ : ℕ, (1 : ℝ) ∂μ = 1 := by simp
  have hsum := summable_measureReal_mul_norm_of_integrable hint
  simp only [norm_one, mul_one] at hsum
  have htsum : ∑' k : ℕ, μ.real {k} = 1 := by
    simpa [integral_countable hint] using heq
  rw [← htsum]
  exact hsum.hasSum

/-! ### Maximum Shannon Entropy (Visser 2013) -/

private lemma negMulLog_le_neg_mul_log_add_sub {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    Real.negMulLog p ≤ -p * Real.log q + (q - p) ∧
      (Real.negMulLog p = -p * Real.log q + (q - p) ↔ p = q) := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp only [Real.negMulLog_zero, neg_zero, zero_mul, sub_zero, zero_add]
    exact ⟨hq.le, trivial⟩
  · have hdiv_pos : 0 < q / p := div_pos hq hp_pos
    have hlog := Real.log_le_sub_one_of_pos hdiv_pos
    have hdiff : (-p * Real.log q + (q - p)) - Real.negMulLog p =
        p * (q / p - 1 - Real.log (q / p)) := by
      rw [Real.negMulLog_def]
      dsimp only
      rw [Real.log_div hq.ne' hp_pos.ne']
      field_simp [hp_pos.ne']
      ring
    have hlog_eq : Real.log (q / p) = q / p - 1 ↔ q / p = 1 :=
      ⟨fun h ↦ by by_contra hne; exact (Real.log_lt_sub_one_of_pos hdiv_pos hne).ne h,
        fun h ↦ by rw [h, Real.log_one, sub_self]⟩
    have hiff : Real.negMulLog p = -p * Real.log q + (q - p) ↔
        (-p * Real.log q + (q - p)) - Real.negMulLog p = 0 := by
      rw [sub_eq_zero, eq_comm]
    refine ⟨by linarith [mul_nonneg hp_pos.le (sub_nonneg.mpr hlog)], ?_⟩
    rw [hiff, hdiff, mul_eq_zero, or_iff_right hp_pos.ne', sub_eq_zero, eq_comm, hlog_eq,
      div_eq_one_iff_eq hp_pos.ne', eq_comm]

/-- Closed form of the Shannon entropy of `zipfMeasure α` for `1 < α`:
`shannonEntropy (zipfMeasure α) = ENNReal.ofReal (α * ∫ log + Real.log (riemannZeta α).re)`. -/
theorem shannonEntropy_zipfMeasure {α : ℝ} (hα : 1 < α) :
    shannonEntropy (zipfMeasure α) =
      ENNReal.ofReal
        (α * (∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α) + Real.log (riemannZeta α).re) := by
  have hprob := isProbabilityMeasure_zipf hα
  have hlog_int := integrable_log_zipfMeasure hα
  have hlog_sum : HasSum (fun k : ℕ ↦ (zipfMeasure α).real {k} * Real.log (k : ℝ))
      (∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α) := by
    have h0 : Summable fun k : ℕ ↦ (zipfMeasure α).real {k} * Real.log (k : ℝ) := by
      refine (summable_measureReal_mul_norm_of_integrable hlog_int).congr fun k ↦ ?_
      rw [Real.norm_of_nonneg (Real.log_natCast_nonneg k)]
    rw [integral_countable hlog_int]
    simpa [smul_eq_mul] using h0.hasSum
  have h1_sum : HasSum (fun k : ℕ ↦ (zipfMeasure α).real {k} * Real.log (riemannZeta α).re)
      (Real.log (riemannZeta α).re) := by
    simpa using (tsum_measureReal_singleton_eq_one (zipfMeasure α)).mul_right
      (Real.log (riemannZeta α).re)
  have htot : HasSum (fun k : ℕ ↦ Real.negMulLog ((zipfMeasure α).real {k}))
      (α * (∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α) + Real.log (riemannZeta α).re) := by
    refine ((hlog_sum.mul_left α).add h1_sum).congr_fun fun k ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk
    · simp [zipf_pmf_zero]
    · rw [Real.negMulLog_def]
      dsimp only
      rw [zipf_log_pmf_eq hα (Nat.pos_of_ne_zero hk)]
      ring
  have hnn : ∀ k : ℕ, 0 ≤ Real.negMulLog ((zipfMeasure α).real {k}) := fun k ↦
    Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one
  rw [shannonEntropy_def, ← ENNReal.ofReal_tsum_of_nonneg hnn htot.summable, htot.tsum_eq]

/-- For `1 < α`, the discrete Shannon entropy of `zipfMeasure α` is finite. -/
theorem shannonEntropy_zipfMeasure_ne_top {α : ℝ} (hα : 1 < α) :
    shannonEntropy (zipfMeasure α) ≠ ⊤ := by
  rw [shannonEntropy_zipfMeasure hα]
  exact ENNReal.ofReal_ne_top

private lemma zipfMeasure_entropy_comparison_setup {α : ℝ} (hα : 1 < α) {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hμ0 : μ {0} = 0)
    (hμint : Integrable (fun k : ℕ ↦ Real.log (k : ℝ)) μ)
    (hμmean : ∫ k : ℕ, Real.log (k : ℝ) ∂μ = ∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α) :
    let rhs : ℕ → ℝ := fun k ↦
      μ.real {k} * (α * Real.log (k : ℝ) + Real.log (riemannZeta α).re) +
        ((zipfMeasure α).real {k} - μ.real {k})
    Summable rhs ∧
      HasSum rhs (α * (∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α) + Real.log (riemannZeta α).re) ∧
      Summable (fun k : ℕ ↦ Real.negMulLog (μ.real {k})) ∧
      (∀ k : ℕ, Real.negMulLog (μ.real {k}) ≤ rhs k) ∧
      (∀ k : ℕ, 1 ≤ k → (Real.negMulLog (μ.real {k}) = rhs k ↔
        μ.real {k} = (zipfMeasure α).real {k})) := by
  intro rhs
  have hprob := isProbabilityMeasure_zipf hα
  have hp_sum : HasSum (fun k : ℕ ↦ μ.real {k}) 1 := tsum_measureReal_singleton_eq_one μ
  have hq_sum : HasSum (fun k : ℕ ↦ (zipfMeasure α).real {k}) 1 :=
    tsum_measureReal_singleton_eq_one (zipfMeasure α)
  have hlog_sum : HasSum (fun k : ℕ ↦ μ.real {k} * Real.log (k : ℝ))
      (∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α) := by
    have h0 : Summable fun k : ℕ ↦ μ.real {k} * Real.log (k : ℝ) := by
      refine (summable_measureReal_mul_norm_of_integrable hμint).congr fun k ↦ ?_
      rw [Real.norm_of_nonneg (Real.log_natCast_nonneg k)]
    rw [← hμmean, integral_countable hμint]
    simpa [smul_eq_mul] using h0.hasSum
  have hrhs_hasSum : HasSum rhs
      (α * (∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α) + Real.log (riemannZeta α).re) := by
    have h1 := ((hlog_sum.mul_left α).add (hp_sum.mul_right (Real.log (riemannZeta α).re))).add
      (hq_sum.sub hp_sum)
    have hgoal : α * (∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α) +
        1 * Real.log (riemannZeta α).re + (1 - 1) =
        α * (∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α) + Real.log (riemannZeta α).re := by ring
    rw [hgoal] at h1
    refine h1.congr_fun fun k ↦ ?_
    dsimp only [rhs]
    ring
  have hle : ∀ k : ℕ, Real.negMulLog (μ.real {k}) ≤ rhs k := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · have hp0 : μ.real {0} = 0 := by simp [Measure.real, hμ0]
      simp [rhs, hp0, zipf_pmf_zero]
    · have hq_pos : 0 < (zipfMeasure α).real {k} := zipf_pmf_pos hα (Nat.pos_of_ne_zero hk)
      have hgibbs :=
        (negMulLog_le_neg_mul_log_add_sub (p := μ.real {k}) measureReal_nonneg hq_pos).1
      rw [zipf_log_pmf_eq hα (Nat.pos_of_ne_zero hk)] at hgibbs
      simpa [rhs, neg_mul, sub_eq_add_neg, mul_add, add_assoc] using hgibbs
  have hsumm_lhs : Summable (fun k : ℕ ↦ Real.negMulLog (μ.real {k})) :=
    hrhs_hasSum.summable.of_nonneg_of_le
      (fun k ↦ Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one) hle
  refine ⟨hrhs_hasSum.summable, hrhs_hasSum, hsumm_lhs, hle, fun k hk ↦ ?_⟩
  have hq_pos : 0 < (zipfMeasure α).real {k} := zipf_pmf_pos hα hk
  have hgibbs := (negMulLog_le_neg_mul_log_add_sub (p := μ.real {k}) measureReal_nonneg hq_pos).2
  rw [zipf_log_pmf_eq hα hk] at hgibbs
  simpa [rhs, neg_mul, sub_eq_add_neg, mul_add, add_assoc] using hgibbs

/-- Maximum Shannon entropy (Visser 2013): among all probability measures `μ` on `ℕ` supported on
`{1, 2, ...}` (`μ {0} = 0`) with finite `∫ log ∂μ` equal to `∫ log ∂zipfMeasure α`,
`zipfMeasure α` maximizes `shannonEntropy`. -/
theorem zipfMeasure_max_entropy {α : ℝ} (hα : 1 < α) {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (hμint : Integrable (fun k : ℕ ↦ Real.log (k : ℝ)) μ)
    (hμmean : ∫ k : ℕ, Real.log (k : ℝ) ∂μ = ∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α) :
    shannonEntropy μ ≤ shannonEntropy (zipfMeasure α) := by
  obtain ⟨hrhs_sum, hrhs_hasSum, hlhs_sum, hle, _⟩ :=
    zipfMeasure_entropy_comparison_setup hα hμ0 hμint hμmean
  have hnn : ∀ k : ℕ, 0 ≤ Real.negMulLog (μ.real {k}) := fun k ↦
    Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one
  rw [shannonEntropy_def, ← ENNReal.ofReal_tsum_of_nonneg hnn hlhs_sum,
    shannonEntropy_zipfMeasure hα, ← hrhs_hasSum.tsum_eq]
  exact ENNReal.ofReal_le_ofReal (hlhs_sum.tsum_le_tsum hle hrhs_sum)

/-- Uniqueness of the maximum-entropy law: under the hypotheses of `zipfMeasure_max_entropy`,
equality of discrete Shannon entropies holds if and only if `μ = zipfMeasure α`. -/
theorem zipfMeasure_max_entropy_eq_iff {α : ℝ} (hα : 1 < α) {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hμ0 : μ {0} = 0)
    (hμint : Integrable (fun k : ℕ ↦ Real.log (k : ℝ)) μ)
    (hμmean : ∫ k : ℕ, Real.log (k : ℝ) ∂μ = ∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α) :
    shannonEntropy μ = shannonEntropy (zipfMeasure α) ↔ μ = zipfMeasure α := by
  constructor
  · intro heq
    obtain ⟨hrhs_sum, hrhs_hasSum, hlhs_sum, hle, heq_pt⟩ :=
      zipfMeasure_entropy_comparison_setup hα hμ0 hμint hμmean
    have hnn : ∀ k : ℕ, 0 ≤ Real.negMulLog (μ.real {k}) := fun k ↦
      Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one
    rw [shannonEntropy_def, ← ENNReal.ofReal_tsum_of_nonneg hnn hlhs_sum,
      shannonEntropy_zipfMeasure hα, ← hrhs_hasSum.tsum_eq] at heq
    have hsum_nn : 0 ≤ ∑' k : ℕ, Real.negMulLog (μ.real {k}) := tsum_nonneg hnn
    have hrhs_nn : 0 ≤ ∑' k : ℕ, (μ.real {k} * (α * Real.log (k : ℝ) +
        Real.log (riemannZeta α).re) + ((zipfMeasure α).real {k} - μ.real {k})) :=
      hsum_nn.trans (hlhs_sum.tsum_le_tsum hle hrhs_sum)
    have htsum_eq : ∑' k : ℕ, Real.negMulLog (μ.real {k}) =
        ∑' k : ℕ, (μ.real {k} * (α * Real.log (k : ℝ) + Real.log (riemannZeta α).re) +
          ((zipfMeasure α).real {k} - μ.real {k})) :=
      (ENNReal.ofReal_eq_ofReal_iff hsum_nn hrhs_nn).mp heq
    have hdiff_sum : Summable fun k : ℕ ↦
        (μ.real {k} * (α * Real.log (k : ℝ) + Real.log (riemannZeta α).re) +
          ((zipfMeasure α).real {k} - μ.real {k})) - Real.negMulLog (μ.real {k}) :=
      hrhs_sum.sub hlhs_sum
    have hdiff_zero : ∑' k : ℕ,
        ((μ.real {k} * (α * Real.log (k : ℝ) + Real.log (riemannZeta α).re) +
          ((zipfMeasure α).real {k} - μ.real {k})) - Real.negMulLog (μ.real {k})) = 0 := by
      rw [hrhs_sum.tsum_sub hlhs_sum, htsum_eq, sub_self]
    have hpt_zero : ∀ k : ℕ,
        (μ.real {k} * (α * Real.log (k : ℝ) + Real.log (riemannZeta α).re) +
          ((zipfMeasure α).real {k} - μ.real {k})) - Real.negMulLog (μ.real {k}) = 0 :=
      fun k ↦ le_antisymm
        (hdiff_zero ▸ hdiff_sum.le_tsum k fun j _ ↦ sub_nonneg.mpr (hle j))
        (sub_nonneg.mpr (hle k))
    have hprob := isProbabilityMeasure_zipf hα
    refine MeasureTheory.ext_iff_measureReal_singleton.mpr fun k ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk
    · simp [Measure.real, hμ0]
    · exact (heq_pt k (Nat.pos_of_ne_zero hk)).mp (sub_eq_zero.mp (hpt_zero k)).symm
  · rintro rfl
    rfl

/-! ### Concrete MLE and Entropy Witnesses -/

/-- Benchmark at `α = 2`: MLE average log-likelihood on sample `![1, 2]` and finite Shannon
entropy for `zipfMeasure 2`. -/
theorem zipf_two_mle_and_max_entropy_witness :
    let x : Fin 2 → ℕ := ![1, 2]
    zipfAvgLogLikelihood x 2 =
        (2 : ℝ)⁻¹ * ∑ i : Fin 2, Real.log ((zipfMeasure 2).real {x i}) ∧
      shannonEntropy (zipfMeasure 2) =
        ENNReal.ofReal
          (2 * (∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure 2) + Real.log (riemannZeta 2).re) ∧
      shannonEntropy (zipfMeasure 2) ≠ ⊤ := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  refine ⟨?_, shannonEntropy_zipfMeasure h2, shannonEntropy_zipfMeasure_ne_top h2⟩
  refine zipfAvgLogLikelihood_eq_mean_log_pmf (by norm_num) ![1, 2] (fun i ↦ ?_) h2
  fin_cases i <;> norm_num

/-- Combined existence, uniqueness, and maximum-entropy characterization (Visser 2013): for every
`c > 0`, there exists a unique `1 < α` with `E_{zipfMeasure α}[log X] = c`, and `zipfMeasure α` is
the unique probability measure on `{1, 2, ...}` with `E[log X] = c` maximizing discrete Shannon
entropy. -/
theorem existsUnique_zipfMeasure_max_entropy_of_log_mean {c : ℝ} (hc : 0 < c) :
    ∃! α : ℝ, 1 < α ∧ ∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α = c ∧
      ∀ μ : Measure ℕ, IsProbabilityMeasure μ → μ {0} = 0 →
        Integrable (fun k : ℕ ↦ Real.log (k : ℝ)) μ →
        ∫ k : ℕ, Real.log (k : ℝ) ∂μ = c →
        shannonEntropy μ ≤ shannonEntropy (zipfMeasure α) ∧
          (shannonEntropy μ = shannonEntropy (zipfMeasure α) ↔ μ = zipfMeasure α) := by
  obtain ⟨α, ⟨hα, hα_eq⟩, huniq⟩ := existsUnique_integral_log_zipfMeasure_eq hc
  refine ⟨α, ⟨hα, hα_eq, fun μ hprob hμ0 hμint hμmean ↦ ?_⟩, ?_⟩
  · have : IsProbabilityMeasure μ := hprob
    exact ⟨zipfMeasure_max_entropy hα hμ0 hμint (hμmean.trans hα_eq.symm),
      zipfMeasure_max_entropy_eq_iff hα hμ0 hμint (hμmean.trans hα_eq.symm)⟩
  · rintro β ⟨hβ, hβ_eq, _⟩
    exact huniq β ⟨hβ, hβ_eq⟩

/-- Non-vacuity and strict separation witness for maximum Shannon entropy at `α = 2`: there exists
a two-point probability measure `μ ≠ zipfMeasure 2` with `μ {0} = 0` and identical `E[log X]`
whose Shannon entropy is strictly smaller than `shannonEntropy (zipfMeasure 2)`. -/
theorem zipf_max_entropy_strict_witness :
    ∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧ μ {0} = 0 ∧
      Integrable (fun k : ℕ ↦ Real.log (k : ℝ)) μ ∧
      ∫ k : ℕ, Real.log (k : ℝ) ∂μ = ∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure 2 ∧
      μ ≠ zipfMeasure 2 ∧
      shannonEntropy μ < shannonEntropy (zipfMeasure 2) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  set m : ℝ := ∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure 2
  have hm_pos : 0 < m := integral_log_zipfMeasure_pos h2
  obtain ⟨N, hN⟩ := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop m
    |>.exists_forall_of_atTop
  set K : ℕ := max N 2
  have hm_lt : m < Real.log (K : ℝ) := hN K (le_max_left N 2)
  have hlogK_pos : 0 < Real.log (K : ℝ) := hm_pos.trans hm_lt
  set p : ℝ := m / Real.log (K : ℝ)
  have hp0 : 0 < p := div_pos hm_pos hlogK_pos
  have hp1 : p < 1 := (div_lt_one hlogK_pos).mpr hm_lt
  let μ : Measure ℕ :=
    ENNReal.ofReal (1 - p) • Measure.dirac 1 + ENNReal.ofReal p • Measure.dirac K
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp [μ, ← ENNReal.ofReal_add (sub_nonneg.mpr hp1.le) hp0.le]
  have hμ0 : μ {0} = 0 := by
    have hK0 : (0 : ℕ) ≠ K := by omega
    simp [μ, Measure.dirac_apply' _ (measurableSet_singleton 0), hK0]
  have hμint : Integrable (fun k : ℕ ↦ Real.log (k : ℝ)) μ :=
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne)
  have hμmean : ∫ k : ℕ, Real.log (k : ℝ) ∂μ = m := by
    rw [integral_add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [Nat.cast_one, Real.log_one, smul_eq_mul, mul_zero, zero_add,
      ENNReal.toReal_ofReal hp0.le, p]
    exact div_mul_cancel₀ m hlogK_pos.ne'
  have hne : μ ≠ zipfMeasure 2 := by
    intro heq
    have hK1 : (1 : ℕ) ∉ ({K + 1} : Set ℕ) := by simp; omega
    have hKsucc : K ∉ ({K + 1} : Set ℕ) := by simp
    have hmass0 : μ {K + 1} = 0 := by
      rw [add_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ (measurableSet_singleton (K + 1)),
        Measure.dirac_apply' _ (measurableSet_singleton (K + 1)),
        Set.indicator_of_notMem hK1, Set.indicator_of_notMem hKsucc,
        smul_zero, smul_zero, add_zero]
    have hmass_pos : (zipfMeasure 2) {K + 1} ≠ 0 :=
      (zipfMeasure_singleton_ne_zero_iff h2 (K + 1)).mpr (by omega)
    exact hmass_pos (heq ▸ hmass0)
  have hlt : shannonEntropy μ < shannonEntropy (zipfMeasure 2) :=
    lt_of_le_of_ne (zipfMeasure_max_entropy h2 hμ0 hμint hμmean)
      (mt (zipfMeasure_max_entropy_eq_iff h2 hμ0 hμint hμmean).mp hne)
  exact ⟨μ, hprob, hμ0, hμint, hμmean, hne, hlt⟩

end Papers.arxiv_2511_11530

end

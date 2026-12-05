module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejeet Maity, Aritra Mitra,
   "Corruption-Tolerant Asynchronous Q-Learning with Near-Optimal Rates", arXiv:2509.08933 (v2),
   https://arxiv.org/abs/2509.08933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08933.Defs
public import Papers.arxiv_2509_08933.KnownMomentsAdv
public import TauCeti.Probability.Moments.Azuma
public import TauCeti.Probability.Moments.Bernstein
public import PaperLib.Probability.Martingale.ProbabilisticAzuma
public import PaperLib.Statistics.Robust.TrimmedMean.Concentration

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Filtration, Martingale-Difference Properties, and Tool Bridges (`arXiv:2509.08933v2`)

External concentration bridges (`lemma:bernstein`, `lemma:AHinequality`, `thm:lugosi_SC`,
`thm:lugosi`, `theorem:1986result`), algebraic burn-in and geometric summation helpers, and
trajectory independence, filtration adaptedness, and martingale-difference verification
(`eqn:filtration`) for `zetaNoise` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_08933.bernstein_mean_tail`,
  `Papers.arxiv_2509_08933.bernstein_mean_tail_of_abs_le`,
  `Papers.arxiv_2509_08933.azumaHoeffding_mds`,
  `Papers.arxiv_2509_08933.azumaHoeffding_mds_of_succ`,
  `Papers.arxiv_2509_08933.trimmedMeanSC_concentration`,
  `Papers.arxiv_2509_08933.trimmedMeanHuber_concentration`,
  `Papers.arxiv_2509_08933.probabilisticAzuma_concentration`,
  `Papers.arxiv_2509_08933.probabilisticAzuma_concentration_strict`:
  paper-facing concentration tool bridges.
- `Papers.arxiv_2509_08933.burnInTime_log_div_le_one`,
  `Papers.arxiv_2509_08933.sum_geom_le`,
  `Papers.arxiv_2509_08933.sum_geom_sq_le`:
  burn-in logarithm and discounted geometric sum helpers.
- `Papers.arxiv_2509_08933.hlaw_tr_of_step_law`,
  `Papers.arxiv_2509_08933.iIndepFun_tr_of_indep_step`,
  `Papers.arxiv_2509_08933.measurable_trimRewardEstimate`,
  `Papers.arxiv_2509_08933.measurable_asyncQIter_of_adapted`,
  `Papers.arxiv_2509_08933.measurable_asyncQIter`,
  `Papers.arxiv_2509_08933.zetaNoise_condExp_eq_zero`,
  `Papers.arxiv_2509_08933.zetaNoise_condExp_eq_zero_asyncQIter`,
  `Papers.arxiv_2509_08933.zetaNoise_martingale`,
  `Papers.arxiv_2509_08933.zetaNoise_asyncQIter_martingale`:
  filtration adaptedness, independence, and martingale properties of the asynchronous noise term.

## Source correspondence

Corresponds to `icml2026_final-v2.tex` (`arXiv:2509.08933v2`):
- Sections 3, 4 (`\label{thm:lugosi}`, lines 193–201; `\label{theorem:1986result}`,
  lines 365–375)
- Appendix A (`\label{lemma:bernstein}`, lines 451–457; `\label{lemma:AHinequality}`,
  lines 459–465)
- Appendix B (`\label{thm:lugosi_SC}`, lines 585–592)
- Appendix C (`\label{eqn:filtration}`, lines 788–799).
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2509_08933

/-! ### 1. External Concentration Tool Bridges -/

section ToolBridges

/-- Bernstein's inequality for the sample mean `(1 / N) * ∑ i, X i` of independent random
variables with common mean `μ` and centered deviation bound `|X i - μ| ≤ c` a.s.
(`lemma:bernstein`). -/
theorem bernstein_mean_tail
    {Ω : Type*} [MeasurableSpace Ω] {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → ℝ}
    (hX : ∀ i : Fin N, Measurable (X i)) (hIndep : iIndepFun X Pmeas)
    {μ c σSq ε : ℝ} (hmean : ∀ i : Fin N, ∫ ω, X i ω ∂Pmeas = μ)
    (hb : ∀ i : Fin N, ∀ᵐ ω ∂Pmeas, |X i ω - μ| ≤ c)
    (hvar : (1 / (N : ℝ)) * ∑ i : Fin N, ∫ ω, (X i ω - μ) ^ 2 ∂Pmeas ≤ σSq)
    (hε : 0 ≤ ε) :
    Pmeas.real {ω | ε ≤ |(1 / (N : ℝ)) * ∑ i : Fin N, X i ω - μ|} ≤
      2 * Real.exp (-(N : ℝ) * ε ^ 2 / (2 * σSq + 2 * c * ε / 3)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc0 : 0 ≤ c := by
    obtain ⟨ω, hω⟩ := (hb ⟨0, hN⟩).exists
    exact (abs_nonneg _).trans hω
  let Y : Fin N → Ω → ℝ := fun i ω ↦ X i ω - μ
  have hY_meas : ∀ i : Fin N, Measurable (Y i) := fun i ↦ (hX i).sub_const μ
  have hY_indep : iIndepFun Y Pmeas :=
    hIndep.comp (fun _ x ↦ x - μ) (fun _ ↦ measurable_id.sub_const μ)
  have hY_int : ∀ i : Fin N, Integrable (Y i) Pmeas := fun i ↦
    Integrable.of_bound (hY_meas i).aestronglyMeasurable c (by simpa [Y] using hb i)
  have hX_int : ∀ i : Fin N, Integrable (X i) Pmeas := fun i ↦ by
    have heq : X i = fun ω ↦ Y i ω + μ := by ext ω; simp [Y]
    rw [heq]; exact (hY_int i).add (integrable_const μ)
  have hY_mean : ∀ i ∈ (Finset.univ : Finset (Fin N)), Pmeas[Y i] = 0 := fun i _ ↦ by
    simp only [Y, integral_sub (hX_int i) (integrable_const μ), hmean i, integral_const,
      smul_eq_mul, probReal_univ, one_mul, sub_self]
  have hbern := hY_indep.measureReal_abs_sum_ge_le_of_abs_le (s := Finset.univ) (b := c)
    (ε := (N : ℝ) * ε) (fun i _ ↦ (hY_meas i).aemeasurable) hY_mean
    (fun i _ ↦ hb i) (mul_nonneg hN_pos.le hε)
  have hev : {ω | ε ≤ |(1 / (N : ℝ)) * ∑ i : Fin N, X i ω - μ|} =
      {ω | (N : ℝ) * ε ≤ |∑ i ∈ (Finset.univ : Finset (Fin N)), Y i ω|} := by
    ext ω
    have hdiff : (1 / (N : ℝ)) * ∑ i : Fin N, X i ω - μ =
        (1 / (N : ℝ)) * ∑ i : Fin N, Y i ω := by
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hdiff, abs_mul, abs_of_nonneg (by positivity)]
    constructor
    · intro h
      have := mul_le_mul_of_nonneg_left h hN_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hN_pos.ne', one_mul] at this
    · intro h
      have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (1 / (N : ℝ)))
      rwa [← mul_assoc, one_div_mul_cancel hN_pos.ne', one_mul] at this
  rw [hev]
  let v : ℝ := ∑ i : Fin N, ∫ ω, Y i ω ^ 2 ∂Pmeas
  have hv0 : 0 ≤ v := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
  have hv_le : v ≤ (N : ℝ) * σSq := by
    have := mul_le_mul_of_nonneg_left hvar hN_pos.le
    rwa [← mul_assoc, mul_one_div_cancel hN_pos.ne', one_mul] at this
  have hσ0 : 0 ≤ σSq := by nlinarith [hv_le, hv0]
  rcases eq_or_lt_of_le (by positivity : 0 ≤ 2 * (v + c * ((N : ℝ) * ε) / 3)) with h0 | hpos
  · have hsum_pos : v + c * ((N : ℝ) * ε) / 3 = 0 := by linarith
    rcases eq_or_lt_of_le (by positivity : 0 ≤ 2 * σSq + 2 * c * ε / 3) with hd0 | _hdpos
    · have hexp_ge : 1 ≤ Real.exp (-(N : ℝ) * ε ^ 2 / (2 * σSq + 2 * c * ε / 3)) := by
        rw [← hd0, div_zero, Real.exp_zero]
      exact measureReal_le_one.trans (by linarith)
    · have hv_zero : v = 0 := by
        have hcε : 0 ≤ c * ((N : ℝ) * ε) / 3 := by positivity
        linarith
      have hcε0 : c * ((N : ℝ) * ε) / 3 = 0 := by linarith
      have hc_or_ε : c = 0 ∨ ε = 0 := by
        have := mul_eq_zero.mp (by linarith : c * ((N : ℝ) * ε) = 0)
        rcases this with h | h
        · exact Or.inl h
        · exact Or.inr ((mul_eq_zero.mp h).resolve_left hN_pos.ne')
      rcases hc_or_ε with hc0_eq | rfl
      · have hzero : ∀ i : Fin N, ∀ᵐ ω ∂Pmeas, Y i ω = 0 := fun i ↦ by
          filter_upwards [hb i] with ω hω
          rw [hc0_eq] at hω
          exact abs_eq_zero.mp (le_antisymm hω (abs_nonneg _))
        have hall : ∀ᵐ ω ∂Pmeas, ∑ i : Fin N, Y i ω = 0 := by
          filter_upwards [ae_all_iff.mpr hzero] with ω hω
          exact Finset.sum_eq_zero fun i _ ↦ hω i
        rcases hε.eq_or_lt with rfl | hε_pos
        · simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_div, Real.exp_zero, mul_one]
          exact measureReal_le_one.trans (by norm_num)
        · have hnull : Pmeas {ω | (N : ℝ) * ε ≤ |∑ i : Fin N, Y i ω|} = 0 := by
            refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hall)
            simp only [Set.mem_ofPred_eq] at hω ⊢
            intro hsum0
            rw [hsum0, abs_zero] at hω
            have : 0 < (N : ℝ) * ε := mul_pos hN_pos hε_pos
            linarith
          rw [measureReal_def, hnull, ENNReal.toReal_zero]
          positivity
      · simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_div, Real.exp_zero, mul_one]
        exact measureReal_le_one.trans (by norm_num)
  · refine hbern.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hden_le : 2 * (v + c * ((N : ℝ) * ε) / 3) ≤ (N : ℝ) * (2 * σSq + 2 * c * ε / 3) := by
      linarith
    have hdiv_le : ((N : ℝ) * ε) ^ 2 / ((N : ℝ) * (2 * σSq + 2 * c * ε / 3)) ≤
        ((N : ℝ) * ε) ^ 2 / (2 * (v + c * ((N : ℝ) * ε) / 3)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hpos hden_le
    have hsimp : ((N : ℝ) * ε) ^ 2 / ((N : ℝ) * (2 * σSq + 2 * c * ε / 3)) =
        (N : ℝ) * ε ^ 2 / (2 * σSq + 2 * c * ε / 3) := by
      field_simp [hN_pos.ne']
    rw [neg_div, neg_mul, neg_div]
    exact neg_le_neg (hsimp ▸ hdiv_le)

/-- Bernstein's inequality for the sample mean `(1 / N) * ∑ i, X i` when `|X i| ≤ c` a.s.
(so centered deviations satisfy `|X i - μ| ≤ 2 * c`; cf. `lemma:bernstein`). -/
theorem bernstein_mean_tail_of_abs_le
    {Ω : Type*} [MeasurableSpace Ω] {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → ℝ}
    (hX : ∀ i : Fin N, Measurable (X i)) (hIndep : iIndepFun X Pmeas)
    {μ c σSq ε : ℝ} (hmean : ∀ i : Fin N, ∫ ω, X i ω ∂Pmeas = μ)
    (hb : ∀ i : Fin N, ∀ᵐ ω ∂Pmeas, |X i ω| ≤ c)
    (hvar : (1 / (N : ℝ)) * ∑ i : Fin N, ∫ ω, (X i ω - μ) ^ 2 ∂Pmeas ≤ σSq)
    (hε : 0 ≤ ε) :
    Pmeas.real {ω | ε ≤ |(1 / (N : ℝ)) * ∑ i : Fin N, X i ω - μ|} ≤
      2 * Real.exp (-(N : ℝ) * ε ^ 2 / (2 * σSq + 4 * c * ε / 3)) := by
  have hc_bd : ∀ i : Fin N, ∀ᵐ ω ∂Pmeas, |X i ω - μ| ≤ 2 * c := fun i ↦ by
    have hXi_int : Integrable (X i) Pmeas :=
      Integrable.of_bound (hX i).aestronglyMeasurable c (hb i)
    have hμ_le : |μ| ≤ c := by
      rw [← hmean i]
      calc |∫ ω, X i ω ∂Pmeas| ≤ ∫ ω, |X i ω| ∂Pmeas := abs_integral_le_integral_abs
        _ ≤ ∫ _, c ∂Pmeas := integral_mono_ae hXi_int.abs (integrable_const c) (hb i)
        _ = c := by simp
    filter_upwards [hb i] with ω hω
    calc |X i ω - μ| ≤ |X i ω| + |μ| := abs_sub _ _
      _ ≤ c + c := add_le_add hω hμ_le
      _ = 2 * c := by ring
  simpa [show 2 * (2 * c) * ε / 3 = 4 * c * ε / 3 by ring] using
    bernstein_mean_tail hN hX hIndep hmean hc_bd hvar hε

/-- Two-sided Azuma–Hoeffding inequality for a martingale difference sequence with `ℝ`-valued
step bounds (`lemma:AHinequality`). -/
theorem azumaHoeffding_mds
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {ℱ : Filtration ℕ mΩ} {Y : ℕ → Ω → ℝ}
    (h_adapted : StronglyAdapted ℱ Y) (n : ℕ) {c : ℕ → ℝ} (hc : ∀ i < n, 0 ≤ c i)
    (hbound : ∀ i < n, ∀ᵐ ω ∂Pmeas, |Y i ω| ≤ c i)
    (hmean0 : ∫ ω, Y 0 ω ∂Pmeas = 0)
    (hmean : ∀ i < n - 1, Pmeas[Y (i + 1) | ℱ i] =ᵐ[Pmeas] 0)
    {ε : ℝ} (hε : 0 ≤ ε) :
    Pmeas.real {ω | ε ≤ |∑ i ∈ Finset.range n, Y i ω|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * ∑ i ∈ Finset.range n, c i ^ 2)) := by
  let b : ℕ → ℝ≥0 := fun i ↦ Real.toNNReal (c i)
  have hb_eq : ∀ i < n, (b i : ℝ) = c i := fun i hi ↦ Real.coe_toNNReal (c i) (hc i hi)
  have hsum_eq : ∑ i ∈ Finset.range n, (b i : ℝ) ^ 2 = ∑ i ∈ Finset.range n, c i ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hb_eq i (Finset.mem_range.mp hi)]
  have haz := TauCeti.Probability.measureReal_abs_sum_range_ge_le_of_bounded_martingale_differences
    h_adapted n (fun i hi ↦ by rw [hb_eq i hi]; exact hbound i hi) hmean0 hmean hε
  rwa [hsum_eq] at haz

/-- Shifted-filtration two-sided Azuma–Hoeffding inequality when `Y i` is `ℱ (i + 1)`-measurable
and `Pmeas[Y i | ℱ i] =ᵐ[Pmeas] 0` for every `i < n`. -/
theorem azumaHoeffding_mds_of_succ
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {ℱ : Filtration ℕ mΩ} {Y : ℕ → Ω → ℝ} (n : ℕ)
    (h_meas : ∀ i < n, StronglyMeasurable[ℱ (i + 1)] (Y i))
    {c : ℕ → ℝ} (hc : ∀ i < n, 0 ≤ c i)
    (hbound : ∀ i < n, ∀ᵐ ω ∂Pmeas, |Y i ω| ≤ c i)
    (hmean : ∀ i < n, Pmeas[Y i | ℱ i] =ᵐ[Pmeas] 0)
    {ε : ℝ} (hε : 0 ≤ ε) :
    Pmeas.real {ω | ε ≤ |∑ i ∈ Finset.range n, Y i ω|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * ∑ i ∈ Finset.range n, c i ^ 2)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rcases hε.eq_or_lt with rfl | hε_pos
    · simp only [Finset.range_zero, Finset.sum_empty, abs_zero]
      exact measureReal_le_one.trans (by norm_num)
    · have hempty : {ω | ε ≤ |∑ i ∈ Finset.range 0, Y i ω|} = ∅ := by
        ext ω; simp [hε_pos]
      rw [hempty, measureReal_empty]
      positivity
  · let 𝒢 : Filtration ℕ mΩ :=
      { seq := fun i ↦ ℱ (i + 1)
        mono' := fun i j hij ↦ ℱ.mono (Nat.add_le_add_right hij 1)
        le' := fun i ↦ ℱ.le (i + 1) }
    let Y' : ℕ → Ω → ℝ := fun i ↦ if i < n then Y i else 0
    have hY'_adp : StronglyAdapted 𝒢 Y' := fun i ↦ by
      dsimp only [Y', 𝒢]
      split_ifs with hi
      · exact h_meas i hi
      · exact stronglyMeasurable_zero
    have hY'_bd : ∀ i < n, ∀ᵐ ω ∂Pmeas, |Y' i ω| ≤ c i := fun i hi ↦ by
      simpa [Y', hi] using hbound i hi
    have hY'_mean0 : ∫ ω, Y' 0 ω ∂Pmeas = 0 := by
      simp only [Y', hn_pos, ↓reduceIte]
      rw [← integral_condExp (ℱ.le 0), integral_congr_ae (hmean 0 hn_pos)]
      simp
    have hY'_mean : ∀ i < n - 1, Pmeas[Y' (i + 1) | 𝒢 i] =ᵐ[Pmeas] 0 := fun i hi ↦ by
      have hi1 : i + 1 < n := by omega
      simpa [Y', hi1, 𝒢] using hmean (i + 1) hi1
    have hsum_eq : ∀ ω, ∑ i ∈ Finset.range n, Y' i ω = ∑ i ∈ Finset.range n, Y i ω := fun ω ↦
      Finset.sum_congr rfl fun i hi ↦ by simp [Y', Finset.mem_range.mp hi]
    simpa only [hsum_eq] using
      azumaHoeffding_mds hY'_adp n hc hY'_bd hY'_mean0 hY'_mean hε

/-- Strong-contamination concentration of `trimmedMeanSC` guarded by
`12 * η + 128 * Real.log (4 / δ) / M ≤ 1 / 4` (`thm:lugosi_SC`). -/
theorem trimmedMeanSC_concentration
    {Ω : Type*} [MeasurableSpace Ω] {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {M : ℕ} (hM : 0 < M) {η δ μ σ : ℝ}
    (hη : 0 ≤ η) (hσ : 0 ≤ σ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hζ : 12 * η + 128 * Real.log (4 / δ) / M ≤ 1 / 4)
    {X : Fin M → Ω → ℝ} (hindep : iIndepFun X Pmeas)
    (hident : ∀ i, IdentDistrib (X i) (X ⟨0, hM⟩) Pmeas Pmeas)
    (hL2 : ∀ i, MemLp (X i) 2 Pmeas)
    (hmean : ∀ i, ∫ ω, X i ω ∂Pmeas = μ)
    (hvar : ∀ i, ∫ ω, (X i ω - μ) ^ 2 ∂Pmeas ≤ σ ^ 2)
    {XTilde : Fin M → Ω → ℝ}
    (hdiff : ∀ ω, ((Finset.univ.filter fun i ↦ XTilde i ω ≠ X i ω).card : ℝ) ≤ η * M) :
    Pmeas.real {ω | trimmedMeanSCConst * σ * (Real.sqrt η + Real.sqrt (Real.log (4 / δ) / M)) <
      |trimmedMeanSC (12 * η + 128 * Real.log (4 / δ) / M)
        (fun i ↦ XTilde i ω) - μ|} ≤ δ :=
  measureReal_abs_trimmedMeanSC_sub_gt_le hM hη hσ hδ0 hδ1 hζ hindep hident hL2 hmean hvar hdiff

/-- Huber-contamination concentration of `trimmedMeanHuber` guarded by
`18 * ε + 320 * Real.log (8 / δ) / M ≤ 1 / 4` (`thm:lugosi`). -/
theorem trimmedMeanHuber_concentration
    {Ω : Type*} [MeasurableSpace Ω] {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {M : ℕ} (hM : 0 < M) {ε δ μ σ : ℝ}
    (hε : 0 ≤ ε) (hσ : 0 ≤ σ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hguard : 18 * ε + 320 * Real.log (8 / δ) / M ≤ 1 / 4)
    {X : Fin M → Ω → ℝ} (hindepX : iIndepFun X Pmeas)
    (hidentX : ∀ i, IdentDistrib (X i) (X ⟨0, hM⟩) Pmeas Pmeas)
    (hL2 : ∀ i, MemLp (X i) 2 Pmeas)
    (hmean : ∀ i, ∫ ω, X i ω ∂Pmeas = μ)
    (hvar : ∀ i, ∫ ω, (X i ω - μ) ^ 2 ∂Pmeas ≤ σ ^ 2)
    {B : Fin M → Ω → Bool} (hindepB : iIndepFun B Pmeas)
    (hBmeas : ∀ i, Measurable (B i))
    (hBprob : ∀ i, Pmeas.real {ω | B i ω = true} = ε)
    (Z : Fin M → Ω → ℝ) :
    Pmeas.real {ω | trimmedMeanHuberConst * σ * (Real.sqrt ε + Real.sqrt (Real.log (8 / δ) / M)) <
      |trimmedMeanHuber ε δ (fun i ↦ if B i ω then Z i ω else X i ω) - μ|} ≤ δ :=
  measureReal_abs_trimmedMeanHuber_sub_gt_le hM hε hσ hδ0 hδ1 hguard hindepX hidentX hL2 hmean hvar
    hindepB hBmeas hBprob Z

/-- Shamir–Spencer probabilistic Azuma–Hoeffding inequality (`8`-constant form with `0`-based
variance sum `∑ i ∈ Finset.range n, c i ^ 2`, `theorem:1986result`). -/
theorem probabilisticAzuma_concentration
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ Pmeas)
    (n : ℕ) (b c : ℕ → ℝ) (r δ : ℝ)
    (hr : 0 ≤ r) (hb : ∀ i < n, 0 ≤ b i) (hbc : ∀ i < n, b i * Real.sqrt r ≤ c i)
    (hdet : ∀ i < n, ∀ᵐ ω ∂Pmeas, |X (i + 1) ω - X i ω| ≤ b i)
    (hprob : ∀ i < n, Pmeas.real {ω | c i < |X (i + 1) ω - X i ω|} ≤ r)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Pmeas.real {ω | Real.sqrt (8 * (∑ i ∈ Finset.range n, c i ^ 2) * Real.log (2 / δ)) +
        (∑ i ∈ Finset.range n, b i) * Real.sqrt r < |X n ω - X 0 ω|} ≤
      δ + 2 * (n : ℝ) * Real.sqrt r :=
  hX.measureReal_abs_sub_gt_le_of_prob_bounded_increments n b c r δ hr hb hbc hdet hprob hδ0 hδ1

/-- Strict `<` `32`-constant Shamir–Spencer probabilistic Azuma–Hoeffding inequality
(`0`-based `∑ i ∈ Finset.range n, c i ^ 2`, `theorem:1986result`). -/
theorem probabilisticAzuma_concentration_strict
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ Pmeas)
    (n : ℕ) (b c : ℕ → ℝ) (r δ : ℝ)
    (hr : 0 ≤ r) (hb : ∀ i < n, 0 ≤ b i) (hbc : ∀ i < n, b i * Real.sqrt r ≤ c i)
    (hdet : ∀ i < n, ∀ᵐ ω ∂Pmeas, |X (i + 1) ω - X i ω| ≤ b i)
    (hprob : ∀ i < n, Pmeas.real {ω | c i < |X (i + 1) ω - X i ω|} ≤ r)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Pmeas.real {ω | Real.sqrt (32 * (∑ i ∈ Finset.range n, c i ^ 2) * Real.log (2 / δ)) +
        (∑ i ∈ Finset.range n, b i) * Real.sqrt r < |X n ω - X 0 ω|} <
      δ + 2 * (n : ℝ) * Real.sqrt r :=
  hX.measureReal_abs_sub_gt_lt_of_prob_bounded_increments n b c r δ hr hb hbc hdet hprob hδ0 hδ1

end ToolBridges

/-! ### 2. Shared Algebraic and Burn-in Helpers -/

section AlgebraicHelpers

/-- After `burnInTime cardSA T lamMin δ₁`, the normalized logarithmic ratio
`4 * log (8 / δ₁) / (3 * lamMin * k)` is at most `1`. -/
lemma burnInTime_log_div_le_one
    {cardSA T Tbar k : ℕ} {lamMin δ₁ : ℝ}
    (hcard : 1 ≤ cardSA) (hT : 1 ≤ T) (hlam : 0 < lamMin) (hδ₁0 : 0 < δ₁) (hδ₁1 : δ₁ < 1)
    (hTbar : burnInTime cardSA T lamMin δ₁ ≤ Tbar) (hk : Tbar < k) :
    4 * Real.log (8 / δ₁) / (3 * lamMin * k) ≤ 1 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  have hcard_ge : (1 : ℝ) ≤ cardSA := by exact_mod_cast hcard
  have hT_ge : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hlog_le : Real.log (8 / δ₁) ≤ Real.log (8 * cardSA * T / δ₁) := by
    refine Real.log_le_log (div_pos (by norm_num) hδ₁0) ?_
    refine div_le_div_of_nonneg_right ?_ hδ₁0.le
    nlinarith
  have hlog_nonneg : 0 ≤ Real.log (8 / δ₁) :=
    Real.log_nonneg ((one_le_div hδ₁0).mpr (by linarith))
  have hceil : (104 / (3 * lamMin)) * Real.log (8 * cardSA * T / δ₁) ≤ (k : ℝ) := by
    have h1 : (104 / (3 * lamMin)) * Real.log (8 * cardSA * T / δ₁) ≤
        (burnInTime cardSA T lamMin δ₁ : ℝ) := by
      rw [burnInTime_def]; exact Nat.le_ceil _
    have h2 : (burnInTime cardSA T lamMin δ₁ : ℝ) ≤ k := by exact_mod_cast hTbar.trans hk.le
    exact h1.trans h2
  have hmul_le : 104 * Real.log (8 / δ₁) ≤ 3 * lamMin * k := by
    have h1 : (104 / (3 * lamMin)) * Real.log (8 / δ₁) ≤ (k : ℝ) :=
      (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans hceil
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * lamMin)
    have hlam_ne : lamMin ≠ 0 := hlam.ne'
    calc 104 * Real.log (8 / δ₁)
        = 3 * lamMin * ((104 / (3 * lamMin)) * Real.log (8 / δ₁)) := by field_simp
      _ ≤ 3 * lamMin * k := h2
  rw [div_le_one (by positivity)]
  linarith

private lemma sum_geom_le_aux {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (t : ℕ) :
    ∑ k ∈ Finset.range (t + 1), (1 - x) ^ (t - k) ≤ 1 / x := by
  have hrev : ∑ k ∈ Finset.range (t + 1), (1 - x) ^ (t - k) =
      ∑ r ∈ Finset.range (t + 1), (1 - x) ^ r := by
    refine Finset.sum_bij (fun k _ ↦ t - k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
      (fun r hr ↦ ⟨t - r, ?_, ?_⟩) (fun _ _ ↦ rfl)
    · rw [Finset.mem_range] at hk ⊢; omega
    · rw [Finset.mem_range] at hk₁ hk₂; omega
    · rw [Finset.mem_range] at hr ⊢; omega
    · rw [Finset.mem_range] at hr; omega
  have hgs := geom_sum_mul_neg (1 - x) (t + 1)
  rw [sub_sub_cancel] at hgs
  have hpow : 0 ≤ (1 - x) ^ (t + 1) := pow_nonneg (sub_nonneg.mpr hx1) (t + 1)
  have hmul : (∑ r ∈ Finset.range (t + 1), (1 - x) ^ r) * x ≤ 1 := by
    rw [hgs]; linarith
  rw [hrev]
  exact (le_div_iff₀ hx0).mpr hmul

/-- Geometric sum upper bound `∑ k ∈ range (t + 1), (1 - α * lamMin)^(t - k) ≤ 1 / (α * lamMin)`.
-/
lemma sum_geom_le {α lamMin : ℝ} (hα : 0 < α) (hlam : 0 < lamMin) (hαlam : α * lamMin ≤ 1)
    (t : ℕ) :
    ∑ k ∈ Finset.range (t + 1), (1 - α * lamMin) ^ (t - k) ≤ 1 / (α * lamMin) :=
  sum_geom_le_aux (mul_pos hα hlam) hαlam t

/-- Squared geometric sum bound for `lamMin ≤ lam` and `α * lam ≤ 1`:
`∑ k ∈ range (t + 1), ((1 - α * lam)^(t - k))^2 ≤ 1 / (α * lamMin)`. -/
lemma sum_geom_sq_le {α lamMin lam : ℝ} (hα : 0 < α) (hlam0 : 0 < lamMin)
    (hlam_lo : lamMin ≤ lam) (hαlam : α * lam ≤ 1) (t : ℕ) :
    ∑ k ∈ Finset.range (t + 1), ((1 - α * lam) ^ (t - k)) ^ 2 ≤ 1 / (α * lamMin) := by
  have hlam_pos : 0 < lam := hlam0.trans_le hlam_lo
  have h1lam_nn : 0 ≤ 1 - α * lam := sub_nonneg.mpr hαlam
  have h1lam_le : 1 - α * lam ≤ 1 := sub_le_self 1 (mul_pos hα hlam_pos).le
  have hterm : ∀ k ∈ Finset.range (t + 1),
      ((1 - α * lam) ^ (t - k)) ^ 2 ≤ (1 - α * lam) ^ (t - k) := fun k _ ↦ by
    have hpow_nn : 0 ≤ (1 - α * lam) ^ (t - k) := pow_nonneg h1lam_nn _
    have hpow_le : (1 - α * lam) ^ (t - k) ≤ 1 := pow_le_one₀ h1lam_nn h1lam_le
    rw [sq]
    exact mul_le_of_le_one_right hpow_nn hpow_le
  have hsum1 := (Finset.sum_le_sum hterm).trans (sum_geom_le_aux (mul_pos hα hlam_pos) hαlam t)
  exact hsum1.trans (one_div_le_one_div_of_le (mul_pos hα hlam0)
    (mul_le_mul_of_nonneg_left hlam_lo hα.le))

end AlgebraicHelpers

/-! ### 3. Trajectory Independence, Filtration Adaptedness & Martingale Property -/

section FiltrationAndMartingale

/-- Marginal visitation law for `tr k` derived from the joint `(tr k, sNext k)` transition law. -/
lemma hlaw_tr_of_step_law
    {Ω S A : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype S] [Fintype A] [Nonempty S] [DecidableEq S]
    {Pmeas : Measure Ω} [IsFiniteMeasure Pmeas]
    {P : S → A → PMF S} {μ : S → PMF A} (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    {tr_k : Ω → S × A} {sNext_k : Ω → S}
    (htr : Measurable tr_k) (hsNext : Measurable sNext_k)
    (hlaw : ∀ sa : S × A, ∀ s' : S,
      Pmeas.real {ω | tr_k ω = sa ∧ sNext_k ω = s'} =
        stateActionVisitProb P μ hIrr sa * (P sa.1 sa.2 s').toReal)
    (sa : S × A) :
    Pmeas.real {ω | tr_k ω = sa} = stateActionVisitProb P μ hIrr sa := by
  let E : S → Set Ω := fun s' ↦ {ω | tr_k ω = sa ∧ sNext_k ω = s'}
  have hE_meas : ∀ s' : S, MeasurableSet (E s') := fun s' ↦
    (htr (measurableSet_singleton sa)).inter (hsNext (measurableSet_singleton s'))
  have hE_disj : Pairwise (Function.onFun Disjoint E) := fun s₁ s₂ hne ↦
    Set.disjoint_left.2 fun ω h1 h2 ↦ hne (h1.2.symm.trans h2.2)
  have hunion : {ω | tr_k ω = sa} = ⋃ s' : S, E s' := by
    ext ω; simp [E]
  rw [hunion, measureReal_iUnion_fintype hE_disj hE_meas]
  simp_rw [E, hlaw sa, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]

/-- Trajectory independence `iIndepFun (fun k : Fin T ↦ tr k.1) Pmeas` from filtration
adaptedness and one-step conditional independence of `(tr k, sNext k)` from `ℱ k`. -/
lemma iIndepFun_tr_of_indep_step
    {Ω S A : Type*} {mΩ : MeasurableSpace Ω} {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {ℱ : Filtration ℕ mΩ} {T : ℕ}
    [MeasurableSpace S] [MeasurableSpace A]
    {tr : ℕ → Ω → S × A} {sNext : ℕ → Ω → S}
    (htr : ∀ k < T, Measurable[ℱ (k + 1)] (tr k))
    (hIndep_step : ∀ k < T,
      Indep (MeasurableSpace.comap (fun ω ↦ (tr k ω, sNext k ω)) inferInstance) (ℱ k) Pmeas) :
    iIndepFun (fun k : Fin T ↦ tr k.1) Pmeas := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  have hind : ∀ (n : ℕ) (U : Finset (Fin T)) (sets : Fin T → Set (S × A)),
      (∀ i ∈ U, MeasurableSet (sets i)) → (∀ i ∈ U, i.1 < n) →
      Pmeas (⋂ i ∈ U, (tr i.1) ⁻¹' sets i) = ∏ i ∈ U, Pmeas ((tr i.1) ⁻¹' sets i) := by
    intro n
    induction n with
    | zero =>
      intro U sets _ hlt
      have hU : U = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
        Nat.not_lt_zero _ (hlt i hi)
      simp [hU]
    | succ n ih =>
      intro U sets hsets hlt
      by_cases hnT : n < T
      · let k : Fin T := ⟨n, hnT⟩
        by_cases hk : k ∈ U
        · let U' := U.erase k
          have hk_eq : ⋂ i ∈ U, (tr i.1) ⁻¹' sets i =
              (tr k.1) ⁻¹' sets k ∩ ⋂ j ∈ U', (tr j.1) ⁻¹' sets j := by
            ext ω
            simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, U']
            constructor
            · intro h
              exact ⟨h k hk, fun j hj ↦ h j (Finset.mem_of_mem_erase hj)⟩
            · rintro ⟨hk_mem, hU'⟩ i hi
              by_cases hik : i = k
              · simpa [hik] using hk_mem
              · exact hU' i (Finset.mem_erase.mpr ⟨hik, hi⟩)
          have hU'_lt : ∀ j ∈ U', j.1 < n := fun j hj ↦ by
            have hjU := Finset.mem_of_mem_erase hj
            have hjn := hlt j hjU
            have hj_ne : j.1 ≠ n := fun heq ↦ (Finset.ne_of_mem_erase hj) (Fin.ext heq)
            omega
          have hA_meas : MeasurableSet[ℱ n] (⋂ j ∈ U', (tr j.1) ⁻¹' sets j) := by
            refine Finset.measurableSet_biInter U' fun j hj ↦ ?_
            have hjU := Finset.mem_of_mem_erase hj
            have hj_lt : j.1 < n := hU'_lt j hj
            have hj_le : ℱ (j.1 + 1) ≤ ℱ n := ℱ.mono hj_lt
            exact hj_le _ ((htr j.1 j.isLt) (hsets j hjU))
          have hB_meas : MeasurableSet[MeasurableSpace.comap
              (fun ω ↦ (tr n ω, sNext n ω)) inferInstance] ((tr n) ⁻¹' sets k) := by
            refine ⟨Prod.fst ⁻¹' sets k, measurable_fst (hsets k hk), ?_⟩
            ext ω; rfl
          have hIndep_n := (Indep_iff _ _ Pmeas).mp (hIndep_step n hnT)
            ((tr n) ⁻¹' sets k) (⋂ j ∈ U', (tr j.1) ⁻¹' sets j) hB_meas hA_meas
          rw [hk_eq]
          change Pmeas ((tr n) ⁻¹' sets k ∩ ⋂ j ∈ U', (tr j.1) ⁻¹' sets j) = _
          rw [hIndep_n, ih U' sets (fun j hj ↦ hsets j (Finset.mem_of_mem_erase hj)) hU'_lt]
          exact Finset.mul_prod_erase U (fun i ↦ Pmeas ((tr i.1) ⁻¹' sets i)) hk
        · refine ih U sets hsets fun i hi ↦ ?_
          have hin := hlt i hi
          have hi_ne : i.1 ≠ n := fun heq ↦ hk (by convert hi; ext; exact heq.symm)
          omega
      · refine ih U sets hsets fun i _ ↦ ?_
        have hiT := i.isLt
        omega
  intro U sets hsets
  exact hind T U sets hsets fun i _ ↦ i.isLt

private lemma visitIndex_congr_of_eq
    {S A : Type*} [DecidableEq S] [DecidableEq A]
    {tr₁ tr₂ : ℕ → S × A} {t : ℕ} {sa₁ sa₂ : S × A}
    (hfs : visitFinset tr₁ t sa₁ = visitFinset tr₂ t sa₂)
    (hc : visitCount tr₁ t sa₁ = visitCount tr₂ t sa₂)
    (i : Fin (visitCount tr₁ t sa₁)) (j : Fin (visitCount tr₂ t sa₂))
    (hij : i.1 = j.1) :
    visitIndex tr₁ t sa₁ i = visitIndex tr₂ t sa₂ j := by
  have helper : ∀ (s₁ s₂ : Finset ℕ) (n₁ n₂ : ℕ) (_ : s₁ = s₂) (_ : n₁ = n₂)
      (h₁ : s₁.card = n₁) (h₂ : s₂.card = n₂) (a : Fin n₁) (b : Fin n₂),
      a.1 = b.1 → s₁.orderEmbOfFin h₁ a = s₂.orderEmbOfFin h₂ b := by
    intro s₁ s₂ n₁ n₂ hs hn h₁ h₂ a b hab
    subst hs; subst hn; congr 1; exact Fin.ext hab
  rw [visitIndex_def, visitIndex_def]
  exact helper (visitFinset tr₁ t sa₁) (visitFinset tr₂ t sa₂)
    (visitCount tr₁ t sa₁) (visitCount tr₂ t sa₂) hfs hc _ _ i j hij

private lemma trimmedMeanHuber_congr_of_fin_eq {N₁ N₂ : ℕ} (hN : N₁ = N₂) {ε δ₁ : ℝ}
    {x₁ : Fin N₁ → ℝ} {x₂ : Fin N₂ → ℝ}
    (hx : ∀ (i : Fin N₁) (j : Fin N₂), i.1 = j.1 → x₁ i = x₂ j) :
    trimmedMeanHuber ε δ₁ x₁ = trimmedMeanHuber ε δ₁ x₂ := by
  subst hN; congr 1; funext i; exact hx i i rfl

/-- Measurability of `trimRewardEstimate` at time `j` with respect to `ℱ (j + 1)` whenever
`tr 0..j` and `y 0..j` are `ℱ (j + 1)`-measurable. -/
lemma measurable_trimRewardEstimate
    {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [Finite S] [Finite A] [DecidableEq S] [DecidableEq A]
    {ℱ : Filtration ℕ mΩ} {tr : ℕ → Ω → S × A} {y : ℕ → Ω → ℝ}
    (ε δ₁ : ℝ) (j : ℕ)
    (htr : ∀ m ≤ j, Measurable[ℱ (j + 1)] (tr m))
    (hy : ∀ m ≤ j, Measurable[ℱ (j + 1)] (y m)) :
    Measurable[ℱ (j + 1)]
      (fun ω ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j) := by
  let : Fintype S := Fintype.ofFinite S
  let : Fintype A := Fintype.ofFinite A
  let cyl (p : Fin (j + 1) → S × A) : Set Ω := {ω | ∀ i : Fin (j + 1), tr i.1 ω = p i}
  have hcyl_meas : ∀ p, MeasurableSet[ℱ (j + 1)] (cyl p) := fun p ↦ by
    rw [show cyl p = ⋂ i : Fin (j + 1), (tr i.1) ⁻¹' {p i} by ext; simp [cyl]]
    exact MeasurableSet.iInter fun i ↦
      (htr i.1 (Nat.lt_succ_iff.mp i.isLt)) (measurableSet_singleton (p i))
  let trDet (p : Fin (j + 1) → S × A) : ℕ → S × A := fun m ↦
    if hm : m ≤ j then p ⟨m, Nat.lt_succ_of_le hm⟩ else p ⟨j, Nat.lt_succ_self j⟩
  let sa₀ (p : Fin (j + 1) → S × A) : S × A := p ⟨j, Nat.lt_succ_self j⟩
  let est (p : Fin (j + 1) → S × A) (ω : Ω) : ℝ :=
    trimmedMeanHuber ε δ₁
      (fun m : Fin (visitCount (trDet p) j (sa₀ p)) ↦ y (visitIndex (trDet p) j (sa₀ p) m) ω)
  have hest_meas : ∀ p, Measurable[ℱ (j + 1)] (est p) := fun p ↦ by
    refine (measurable_trimmedMeanHuber (M := visitCount (trDet p) j (sa₀ p)) ε δ₁).comp ?_
    refine @measurable_pi_iff Ω _ (fun _ ↦ ℝ) (ℱ (j + 1)) _ _ |>.2 fun m ↦ ?_
    have hidx_le : visitIndex (trDet p) j (sa₀ p) m ≤ j :=
      (mem_visitFinset.mp (visitIndex_mem (trDet p) j (sa₀ p) m)).1
    exact hy _ hidx_le
  have heq_on : ∀ p ω, ω ∈ cyl p →
      trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j = est p ω := fun p ω hω ↦ by
    have htr_j : tr j ω = sa₀ p := hω ⟨j, Nat.lt_succ_self j⟩
    have hfs : visitFinset (fun m ↦ tr m ω) j (tr j ω) = visitFinset (trDet p) j (sa₀ p) := by
      rw [visitFinset_def, visitFinset_def, htr_j]
      refine Finset.filter_congr fun m hm ↦ ?_
      have hm_le : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have htd : trDet p m = p ⟨m, Finset.mem_range.mp hm⟩ := by simp [trDet, hm_le]
      rw [hω ⟨m, Finset.mem_range.mp hm⟩, htd]
    have hvc : visitCount (fun m ↦ tr m ω) j (tr j ω) = visitCount (trDet p) j (sa₀ p) := by
      rw [visitCount_def, visitCount_def, hfs]
    rw [trimRewardEstimate_def]
    refine trimmedMeanHuber_congr_of_fin_eq hvc fun i m him ↦ ?_
    rw [rewardBuffer_apply, visitIndex_congr_of_eq hfs hvc i m him]
  have hfn_eq : (fun ω ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j) =
      fun ω ↦ ∑ p : Fin (j + 1) → S × A, (cyl p).indicator (est p) ω := by
    ext ω
    let p₀ : Fin (j + 1) → S × A := fun i ↦ tr i.1 ω
    have hp₀ : ω ∈ cyl p₀ := fun _ ↦ rfl
    symm
    refine (Finset.sum_eq_single p₀ (fun p _ hne ↦ ?_) (fun hmem ↦ ?_)).trans ?_
    · have hnot : ω ∉ cyl p := fun h ↦ hne (funext fun i ↦ (h i).symm)
      exact Set.indicator_of_notMem hnot _
    · exact False.elim (hmem (Finset.mem_univ p₀))
    · rw [Set.indicator_of_mem hp₀, heq_on p₀ ω hp₀]
  rw [hfn_eq]
  exact Finset.measurable_sum Finset.univ fun p _ ↦ (hest_meas p).indicator (hcyl_meas p)

private lemma measurable_stateMaxQ_apply
    {Ω S A : Type*} {m : MeasurableSpace Ω} [Fintype A] [Nonempty A]
    {Q : Ω → S × A → ℝ} (hQ : Measurable[m] Q) (s : S) :
    Measurable[m] (fun ω ↦ stateMaxQ (Q ω) s) := by
  have hQpt : ∀ a : A, Measurable[m] (fun ω ↦ Q ω (s, a)) :=
    fun a ↦ (measurable_pi_apply (s, a)).comp hQ
  have hsup : ∀ (U : Finset A) (hU : U.Nonempty),
      Measurable[m] (fun ω ↦ U.sup' hU (fun a ↦ Q ω (s, a))) := by
    intro U hU
    induction hU using Finset.Nonempty.cons_induction with
    | singleton a => simpa using hQpt a
    | cons a U ha hU ih =>
      have heq : (fun ω ↦ (Finset.cons a U ha).sup' (Finset.cons_nonempty ha)
          (fun b ↦ Q ω (s, b))) =
          fun ω ↦ max (Q ω (s, a)) (U.sup' hU (fun b ↦ Q ω (s, b))) := by
        ext ω
        exact Finset.sup'_cons (f := fun b ↦ Q ω (s, b)) (H := hU)
      rw [heq]
      exact (hQpt a).max ih
  simpa only [stateMaxQ_def] using hsup Finset.univ Finset.univ_nonempty

private lemma measurable_asyncQUpdate
    {Ω S A : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [Finite S] [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (α γ : ℝ) {sa : Ω → S × A} {sNext : Ω → S} {rTilde : Ω → ℝ} {Q : Ω → S × A → ℝ}
    (hsa : Measurable[m] sa) (hsNext : Measurable[m] sNext)
    (hr : Measurable[m] rTilde) (hQ : Measurable[m] Q) :
    Measurable[m] (fun ω ↦ asyncQUpdate α γ (sa ω) (sNext ω) (rTilde ω) (Q ω)) := by
  let : Fintype S := Fintype.ofFinite S
  refine @measurable_pi_iff Ω (S × A) (fun _ ↦ ℝ) m _ _ |>.2 fun p ↦ ?_
  have h_eq : (fun ω ↦ asyncQUpdate α γ (sa ω) (sNext ω) (rTilde ω) (Q ω) p) =
      fun ω ↦ if sa ω = p then
        (1 - α) * Q ω p + α * (rTilde ω + γ * ∑ s' : S,
          if sNext ω = s' then stateMaxQ (Q ω) s' else 0)
      else Q ω p := by
    ext ω
    rw [asyncQUpdate_apply]
    have hsum : (∑ s' : S, if sNext ω = s' then stateMaxQ (Q ω) s' else 0) =
        stateMaxQ (Q ω) (sNext ω) := by simp
    by_cases hp : p = sa ω
    · simp only [hp, ↓reduceIte, hsum]
    · simp only [eq_false hp, eq_false (Ne.symm hp), ↓reduceIte]
  rw [h_eq]
  have hQp : Measurable[m] (fun ω ↦ Q ω p) := (measurable_pi_apply p).comp hQ
  have hsmax : Measurable[m] (fun ω ↦ ∑ s' : S, if sNext ω = s' then stateMaxQ (Q ω) s' else 0) :=
    Finset.measurable_sum Finset.univ fun s' _ ↦
      Measurable.ite (hsNext (measurableSet_singleton s')) (measurable_stateMaxQ_apply hQ s')
        measurable_const
  exact Measurable.ite (hsa (measurableSet_singleton p))
    ((measurable_const.mul hQp).add (measurable_const.mul (hr.add (measurable_const.mul hsmax))))
    hQp

/-- Filtration adaptedness of `asyncQIter` for any `ℱ (k + 1)`-measurable reward proxy `rTilde`. -/
lemma measurable_asyncQIter_of_adapted
    {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [Finite S] [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    {ℱ : Filtration ℕ mΩ} {T : ℕ} (α γ : ℝ)
    {tr : ℕ → Ω → S × A} {sNext : ℕ → Ω → S} {rTilde : ℕ → Ω → ℝ} {Q₀ : Ω → S × A → ℝ}
    (hQ₀ : Measurable[ℱ 0] Q₀)
    (htr : ∀ k < T, Measurable[ℱ (k + 1)] (tr k))
    (hsNext : ∀ k < T, Measurable[ℱ (k + 1)] (sNext k))
    (hr : ∀ k < T, Measurable[ℱ (k + 1)] (rTilde k))
    {t : ℕ} (ht : t ≤ T) :
    Measurable[ℱ t]
      (fun ω ↦ asyncQIter α γ (fun m ↦ tr m ω) (fun m ↦ sNext m ω) (fun m ↦ rTilde m ω)
        (Q₀ ω) t) := by
  induction t with
  | zero => simpa only [asyncQIter_zero] using hQ₀
  | succ t ih =>
    have htT : t < T := Nat.lt_of_succ_le ht
    have hQprev : Measurable[ℱ (t + 1)]
        (fun ω ↦ asyncQIter α γ (fun m ↦ tr m ω) (fun m ↦ sNext m ω) (fun m ↦ rTilde m ω)
          (Q₀ ω) t) :=
      (ih htT.le).mono (ℱ.mono (Nat.le_succ t)) le_rfl
    simpa only [asyncQIter_succ] using
      measurable_asyncQUpdate α γ (htr t htT) (hsNext t htT) (hr t htT) hQprev

/-- Filtration adaptedness of `asyncQIter` driven by `thresholdedReward G (trimRewardEstimate ...)`:
for all `t ≤ T` and `p : S × A`, `ω ↦ Q_t(ω)(p)` is `ℱ t`-measurable. -/
lemma measurable_asyncQIter
    {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [Finite S] [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    {ℱ : Filtration ℕ mΩ} {T : ℕ} (α γ : ℝ) (G : ℕ → ℝ) (ε δ₁ : ℝ)
    {tr : ℕ → Ω → S × A} {sNext : ℕ → Ω → S} {y : ℕ → Ω → ℝ} {Q₀ : Ω → S × A → ℝ}
    (hQ₀ : Measurable[ℱ 0] Q₀)
    (htr : ∀ k < T, Measurable[ℱ (k + 1)] (tr k))
    (hsNext : ∀ k < T, Measurable[ℱ (k + 1)] (sNext k))
    (hy : ∀ k < T, Measurable[ℱ (k + 1)] (y k))
    {t : ℕ} (ht : t ≤ T) (p : S × A) :
    Measurable[ℱ t]
      (fun ω ↦ asyncQIter α γ (fun m ↦ tr m ω) (fun m ↦ sNext m ω)
        (fun m ↦ thresholdedReward G
          (fun k ↦ trimRewardEstimate (fun j ↦ tr j ω) (fun j ↦ y j ω) ε δ₁ k) m)
        (Q₀ ω) t p) := by
  have hr_meas : ∀ k < T, Measurable[ℱ (k + 1)]
      (fun ω ↦ thresholdedReward G
        (fun m ↦ trimRewardEstimate (fun j ↦ tr j ω) (fun j ↦ y j ω) ε δ₁ m) k) := by
    intro k hk
    have htrim : Measurable[ℱ (k + 1)]
        (fun ω ↦ trimRewardEstimate (fun j ↦ tr j ω) (fun j ↦ y j ω) ε δ₁ k) :=
      measurable_trimRewardEstimate ε δ₁ k
        (fun m hm ↦ (htr m (hm.trans_lt hk)).mono (ℱ.mono (Nat.add_le_add_right hm 1)) le_rfl)
        (fun m hm ↦ (hy m (hm.trans_lt hk)).mono (ℱ.mono (Nat.add_le_add_right hm 1)) le_rfl)
    have hthr_map : Measurable (fun x : ℝ ↦ if |x| > G k then (0 : ℝ) else x) :=
      Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
        measurable_const measurable_id
    have heq : (fun ω ↦ thresholdedReward G
          (fun m ↦ trimRewardEstimate (fun j ↦ tr j ω) (fun j ↦ y j ω) ε δ₁ m) k) =
        (fun x : ℝ ↦ if |x| > G k then (0 : ℝ) else x) ∘
          (fun ω ↦ trimRewardEstimate (fun j ↦ tr j ω) (fun j ↦ y j ω) ε δ₁ k) := by
      ext ω; dsimp only [Function.comp_def]; rw [thresholdedReward_def]
    rw [heq]
    exact hthr_map.comp htrim
  exact (measurable_pi_apply p).comp
    (measurable_asyncQIter_of_adapted α γ hQ₀ htr hsNext hr_meas ht)

private lemma zetaNoise_apply_of_lt_one
    {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (P : S → A → PMF S) (R : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (lam : S × A → ℝ) (sa : S × A) (sNext : S) (Q : S × A → ℝ) (p : S × A) :
    zetaNoise P R γ lam sa sNext Q p =
      (if p = sa then
        γ * (stateMaxQ Q sNext - ∑ s' : S, (P sa.1 sa.2 s').toReal * stateMaxQ Q s')
      else 0) -
        ((if p = sa then (1 : ℝ) else 0) - lam p) * (Q p - bellmanQOp P R γ Q p) := by
  have hs := asyncQIter_sub_optQValue_step (P := P) (R := R) hγ₀ hγ₁ 1 lam
    (fun _ ↦ sa) (fun _ ↦ sNext) (fun _ ↦ 0) Q 0 p
  dsimp only at hs
  have hQ1 : asyncQIter (1 : ℝ) γ (fun _ ↦ sa) (fun _ ↦ sNext) (fun _ ↦ 0) Q 1 p =
      if p = sa then γ * stateMaxQ Q sNext else Q p := by
    rw [asyncQIter_succ, asyncQIter_zero, asyncQUpdate_apply]
    split_ifs <;> ring
  rw [asyncQIter_zero, hQ1, bellmanQOp_optQValue, zetaAdv_apply] at hs
  rw [← Prod.mk.eta (p := p), bellmanQOp_apply] at hs ⊢
  by_cases hp : p = sa
  · subst hp
    simp only [↓reduceIte, one_mul] at hs ⊢
    linear_combination -hs
  · simp only [hp, ↓reduceIte, one_mul, add_zero] at hs ⊢
    linear_combination -hs

private lemma measurable_bellmanQOp_apply
    {Ω S A : Type*} {m : MeasurableSpace Ω} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (R : S → A → ℝ) (γ : ℝ) (p : S × A)
    {Q : Ω → S × A → ℝ} (hQ : Measurable[m] Q) :
    Measurable[m] (fun ω ↦ bellmanQOp P R γ (Q ω) p) := by
  rw [← Prod.mk.eta (p := p)]
  simp only [bellmanQOp_apply]
  exact measurable_const.add (measurable_const.mul
    (Finset.measurable_sum Finset.univ fun s' _ ↦
      measurable_const.mul (measurable_stateMaxQ_apply hQ s')))

/-- Martingale-difference property of `zetaNoise` with respect to `ℱ k` (`eqn:filtration`):
for any `ℱ k`-measurable bounded iterate `Q_k` and independent `(tr_k, sNext_k)` with
stationary step law `hlaw_step`, the conditional expectation given `ℱ k` of
`fun ω ↦ zetaNoise P R γ (stateActionVisitProb P μ hIrr) (tr_k ω) (sNext_k ω) (Q_k ω) p`
equals `0` almost everywhere under `Pmeas`. -/
lemma zetaNoise_condExp_eq_zero
    {Ω S A : Type*} {mΩ : MeasurableSpace Ω} {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {ℱ : Filtration ℕ mΩ}
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A]
    {P : S → A → PMF S} {μ : S → PMF A} (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    (R : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {k : ℕ} {tr_k : Ω → S × A} {sNext_k : Ω → S} {Q_k : Ω → S × A → ℝ} {B : ℝ}
    (htr : Measurable[ℱ (k + 1)] tr_k)
    (hsNext : Measurable[ℱ (k + 1)] sNext_k)
    (hQ : Measurable[ℱ k] Q_k)
    (hQ_bd : ∀ ω, ‖Q_k ω‖ ≤ B)
    (hIndep_step :
      Indep (MeasurableSpace.comap (fun ω ↦ (tr_k ω, sNext_k ω)) inferInstance) (ℱ k) Pmeas)
    (hlaw_step : ∀ sa : S × A, ∀ s' : S,
      Pmeas.real {ω | tr_k ω = sa ∧ sNext_k ω = s'} =
        stateActionVisitProb P μ hIrr sa * (P sa.1 sa.2 s').toReal)
    (p : S × A) :
    Pmeas[fun ω ↦ zetaNoise P R γ (stateActionVisitProb P μ hIrr) (tr_k ω) (sNext_k ω) (Q_k ω) p
      | ℱ k] =ᵐ[Pmeas] 0 := by
  let lam := stateActionVisitProb P μ hIrr
  have hmStep_le : MeasurableSpace.comap (fun ω ↦ (tr_k ω, sNext_k ω)) inferInstance ≤ mΩ :=
    ((htr.prodMk hsNext).mono (ℱ.le (k + 1)) le_rfl).comap_le
  have htr_mΩ : Measurable[mΩ] tr_k := htr.mono (ℱ.le (k + 1)) le_rfl
  have hsNext_mΩ : Measurable[mΩ] sNext_k := hsNext.mono (ℱ.le (k + 1)) le_rfl
  have hB0 : 0 ≤ B := by
    obtain ⟨ω₀, hω₀⟩ := (ae_of_all Pmeas hQ_bd).exists
    exact (norm_nonneg _).trans hω₀
  have hB_max : ∀ (s' : S) (ω : Ω), |stateMaxQ (Q_k ω) s'| ≤ B :=
    fun s' ω ↦ (abs_stateMaxQ_le (Q_k ω) s').trans (hQ_bd ω)
  let etaP : S → Ω → ℝ := fun s' ω ↦
    γ * (stateMaxQ (Q_k ω) s' - ∑ s'' : S, (P p.1 p.2 s'').toReal * stateMaxQ (Q_k ω) s'')
  have hetaP_bd : ∀ (s' : S) (ω : Ω), |etaP s' ω| ≤ 2 * γ * B := fun s' ω ↦ by
    dsimp only [etaP]
    rw [abs_mul, abs_of_nonneg hγ₀]
    have h2 : |∑ s'' : S, (P p.1 p.2 s'').toReal * stateMaxQ (Q_k ω) s''| ≤ B := by
      calc |∑ s'' : S, (P p.1 p.2 s'').toReal * stateMaxQ (Q_k ω) s''|
          ≤ ∑ s'' : S, (P p.1 p.2 s'').toReal * |stateMaxQ (Q_k ω) s''| :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun s'' _ ↦ by
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])
        _ ≤ ∑ s'' : S, (P p.1 p.2 s'').toReal * B :=
            Finset.sum_le_sum fun s'' _ ↦
              mul_le_mul_of_nonneg_left (hB_max s'' ω) ENNReal.toReal_nonneg
        _ = B := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    calc γ * |stateMaxQ (Q_k ω) s' - ∑ s'' : S, (P p.1 p.2 s'').toReal * stateMaxQ (Q_k ω) s''|
        ≤ γ * (|stateMaxQ (Q_k ω) s'| +
            |∑ s'' : S, (P p.1 p.2 s'').toReal * stateMaxQ (Q_k ω) s''|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) hγ₀
      _ ≤ γ * (B + B) := mul_le_mul_of_nonneg_left (add_le_add (hB_max s' ω) h2) hγ₀
      _ = 2 * γ * B := by ring
  have hetaP_meas : ∀ s', Measurable[ℱ k] (etaP s') := fun s' ↦
    measurable_const.mul ((measurable_stateMaxQ_apply hQ s').sub
      (Finset.measurable_sum Finset.univ fun s'' _ ↦
        measurable_const.mul (measurable_stateMaxQ_apply hQ s'')))
  let g₁ : S → Ω → ℝ := fun s' ω ↦ if tr_k ω = p ∧ sNext_k ω = s' then (1 : ℝ) else 0
  have hf₁_meas : ∀ s', StronglyMeasurable[ℱ k] (etaP s') :=
    fun s' ↦ (hetaP_meas s').stronglyMeasurable
  have hg₁_mStep : ∀ s',
      Measurable[MeasurableSpace.comap (fun ω ↦ (tr_k ω, sNext_k ω)) inferInstance] (g₁ s') :=
    fun s' ↦ by
      have hs : MeasurableSet[MeasurableSpace.comap (fun ω ↦ (tr_k ω, sNext_k ω)) inferInstance]
          {ω | tr_k ω = p ∧ sNext_k ω = s'} := by
        refine ⟨{(p, s')}, measurableSet_singleton (p, s'), ?_⟩
        ext ω; simp [Prod.ext_iff]
      exact Measurable.ite hs measurable_const measurable_const
  have hg₁_mΩ : ∀ s', Measurable[mΩ] (g₁ s') := fun s' ↦
    (hg₁_mStep s').mono hmStep_le le_rfl
  have hg₁_int : ∀ s', Integrable (g₁ s') Pmeas := fun s' ↦
    Integrable.of_bound (hg₁_mΩ s').aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by dsimp only [g₁]; split_ifs <;> norm_num)
  have hfg₁_int : ∀ s', Integrable (etaP s' * g₁ s') Pmeas := fun s' ↦
    Integrable.of_bound
      ((((hetaP_meas s').mono (ℱ.le k) le_rfl).mul (hg₁_mΩ s')).aestronglyMeasurable)
      (2 * γ * B) (ae_of_all _ fun ω ↦ by
        simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, g₁]
        split_ifs
        · simpa using hetaP_bd s' ω
        · simpa using mul_nonneg (mul_nonneg (by norm_num) hγ₀) hB0)
  have hg₁_mean : ∀ s', ∫ ω, g₁ s' ω ∂Pmeas = lam p * (P p.1 p.2 s').toReal := fun s' ↦ by
    have hs : MeasurableSet[mΩ] {ω | tr_k ω = p ∧ sNext_k ω = s'} :=
      (htr_mΩ (measurableSet_singleton p)).inter (hsNext_mΩ (measurableSet_singleton s'))
    have h_eq : g₁ s' = Set.indicator {ω | tr_k ω = p ∧ sNext_k ω = s'} 1 := by
      ext ω; simp [g₁, Set.indicator]
    rw [h_eq, integral_indicator_one hs]
    exact hlaw_step p s'
  have hterm1_eq :
      (fun ω ↦ if p = tr_k ω then
        γ * (stateMaxQ (Q_k ω) (sNext_k ω) -
          ∑ s' : S, (P (tr_k ω).1 (tr_k ω).2 s').toReal * stateMaxQ (Q_k ω) s')
      else 0) = ∑ s' : S, etaP s' * g₁ s' := by
    ext ω
    simp only [Finset.sum_apply, Pi.mul_apply]
    by_cases hp : tr_k ω = p
    · have hL : (if p = tr_k ω then
          γ * (stateMaxQ (Q_k ω) (sNext_k ω) -
            ∑ s' : S, (P (tr_k ω).1 (tr_k ω).2 s').toReal * stateMaxQ (Q_k ω) s')
          else 0) = etaP (sNext_k ω) ω := by
        split_ifs with h
        · rw [hp]
        · exact absurd hp.symm h
      have hR : (∑ s' : S, etaP s' ω * g₁ s' ω) = etaP (sNext_k ω) ω := by
        rw [Finset.sum_eq_single (sNext_k ω)]
        · dsimp only [g₁]
          split_ifs with h
          · exact mul_one _
          · exact absurd ⟨hp, rfl⟩ h
        · intro s' _ hs'
          dsimp only [g₁]
          split_ifs with h
          · exact absurd h.2.symm hs'
          · exact mul_zero _
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      exact hL.trans hR.symm
    · have hL : (if p = tr_k ω then
          γ * (stateMaxQ (Q_k ω) (sNext_k ω) -
            ∑ s' : S, (P (tr_k ω).1 (tr_k ω).2 s').toReal * stateMaxQ (Q_k ω) s')
          else 0) = 0 := by
        split_ifs with h
        · exact absurd h.symm hp
        · rfl
      have hR : (∑ s' : S, etaP s' ω * g₁ s' ω) = 0 := by
        refine Finset.sum_eq_zero fun s' _ ↦ ?_
        dsimp only [g₁]
        split_ifs with h
        · exact absurd h.1 hp
        · exact mul_zero _
      exact hL.trans hR.symm
  have hce1 :
      Pmeas[fun ω ↦ if p = tr_k ω then
        γ * (stateMaxQ (Q_k ω) (sNext_k ω) -
          ∑ s' : S, (P (tr_k ω).1 (tr_k ω).2 s').toReal * stateMaxQ (Q_k ω) s')
      else 0 | ℱ k] =ᵐ[Pmeas] 0 := by
    rw [hterm1_eq]
    have hsum_ce := condExp_finsetSum (μ := Pmeas) (s := (Finset.univ : Finset S))
      (f := fun s' ↦ etaP s' * g₁ s') (fun s' _ ↦ hfg₁_int s') (ℱ k)
    have hpull : ∀ s' : S, Pmeas[etaP s' * g₁ s' | ℱ k] =ᵐ[Pmeas]
        fun ω ↦ etaP s' ω * (lam p * (P p.1 p.2 s').toReal) := fun s' ↦ by
      have hm := condExp_mul_of_stronglyMeasurable_left (hf₁_meas s') (hfg₁_int s') (hg₁_int s')
      have hi := condExp_indep_eq hmStep_le (ℱ.le k) (hg₁_mStep s').stronglyMeasurable hIndep_step
      filter_upwards [hm, hi] with ω h1 h2
      rw [h1, Pi.mul_apply, h2, hg₁_mean s']
    filter_upwards [hsum_ce, ae_all_iff.mpr hpull] with ω h1 h2
    rw [h1]
    simp only [Finset.sum_apply, h2, Pi.zero_apply]
    have hfac : ∑ s' : S, etaP s' ω * (lam p * (P p.1 p.2 s').toReal) =
        lam p * γ * (∑ s' : S, (P p.1 p.2 s').toReal * stateMaxQ (Q_k ω) s' -
          (∑ s' : S, (P p.1 p.2 s').toReal) *
            ∑ s'' : S, (P p.1 p.2 s'').toReal * stateMaxQ (Q_k ω) s'') := by
      simp only [etaP]
      calc ∑ s' : S, (γ * (stateMaxQ (Q_k ω) s' -
              ∑ s'' : S, (P p.1 p.2 s'').toReal * stateMaxQ (Q_k ω) s'')) *
              (lam p * (P p.1 p.2 s').toReal)
          = ∑ s' : S, (lam p * γ * ((P p.1 p.2 s').toReal * stateMaxQ (Q_k ω) s') -
              lam p * γ * ((P p.1 p.2 s').toReal *
                ∑ s'' : S, (P p.1 p.2 s'').toReal * stateMaxQ (Q_k ω) s'')) :=
              Finset.sum_congr rfl fun s' _ ↦ by ring
        _ = _ := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
                ← mul_sub]
    rw [hfac, PMF.sum_toReal_eq_one, one_mul, sub_self, mul_zero]
  let f₂ : Ω → ℝ := fun ω ↦ Q_k ω p - bellmanQOp P R γ (Q_k ω) p
  let g₂ : Ω → ℝ := fun ω ↦ (if p = tr_k ω then (1 : ℝ) else 0) - lam p
  have hf₂_meas : StronglyMeasurable[ℱ k] f₂ :=
    (((measurable_pi_apply p).comp hQ).sub
      (measurable_bellmanQOp_apply P R γ p hQ)).stronglyMeasurable
  have hg₂_mStep :
      Measurable[MeasurableSpace.comap (fun ω ↦ (tr_k ω, sNext_k ω)) inferInstance] g₂ := by
    have hs : MeasurableSet[MeasurableSpace.comap (fun ω ↦ (tr_k ω, sNext_k ω)) inferInstance]
        {ω | p = tr_k ω} := by
      refine ⟨{z : (S × A) × S | z.1 = p}, ?_, ?_⟩
      · exact measurable_fst (measurableSet_singleton p)
      · ext ω; simp [eq_comm]
    exact (Measurable.ite hs measurable_const measurable_const).sub_const _
  have hg₂_mΩ : Measurable[mΩ] g₂ := hg₂_mStep.mono hmStep_le le_rfl
  have hg₂_int : Integrable g₂ Pmeas :=
    Integrable.of_bound hg₂_mΩ.aestronglyMeasurable (1 + |lam p|) (ae_of_all _ fun ω ↦ by
      dsimp only [g₂]; split_ifs <;> exact (abs_sub _ _).trans (by norm_num))
  have hfg₂_int : Integrable (f₂ * g₂) Pmeas := by
    have hf₂_bd : ∀ ω, |f₂ ω| ≤ |R p.1 p.2| + (1 + γ) * B := fun ω ↦ by
      have hQp : |Q_k ω p| ≤ B := (Real.norm_eq_abs _ ▸ norm_le_pi_norm (Q_k ω) p).trans (hQ_bd ω)
      have hBp : |bellmanQOp P R γ (Q_k ω) p| ≤ |R p.1 p.2| + γ * B := by
        rw [← Prod.mk.eta (p := p), bellmanQOp_apply]
        have hsum : |∑ s' : S, (P p.1 p.2 s').toReal * stateMaxQ (Q_k ω) s'| ≤ B := by
          calc |∑ s' : S, (P p.1 p.2 s').toReal * stateMaxQ (Q_k ω) s'|
              ≤ ∑ s' : S, (P p.1 p.2 s').toReal * |stateMaxQ (Q_k ω) s'| :=
                (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun s' _ ↦ by
                  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])
            _ ≤ ∑ s' : S, (P p.1 p.2 s').toReal * B :=
                Finset.sum_le_sum fun s' _ ↦
                  mul_le_mul_of_nonneg_left (hB_max s' ω) ENNReal.toReal_nonneg
            _ = B := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
        calc |R p.1 p.2 + γ * ∑ s' : S, (P p.1 p.2 s').toReal * stateMaxQ (Q_k ω) s'|
            ≤ |R p.1 p.2| + |γ * ∑ s' : S, (P p.1 p.2 s').toReal * stateMaxQ (Q_k ω) s'| :=
              abs_add_le _ _
          _ = |R p.1 p.2| + γ * |∑ s' : S, (P p.1 p.2 s').toReal * stateMaxQ (Q_k ω) s'| := by
              rw [abs_mul, abs_of_nonneg hγ₀]
          _ ≤ |R p.1 p.2| + γ * B := by gcongr
      calc |f₂ ω| ≤ |Q_k ω p| + |bellmanQOp P R γ (Q_k ω) p| := abs_sub _ _
        _ ≤ B + (|R p.1 p.2| + γ * B) := add_le_add hQp hBp
        _ = |R p.1 p.2| + (1 + γ) * B := by ring
    refine Integrable.of_bound
      ((((hf₂_meas.mono (ℱ.le k)).measurable.mul hg₂_mΩ).aestronglyMeasurable))
      ((|R p.1 p.2| + (1 + γ) * B) * (1 + |lam p|)) (ae_of_all _ fun ω ↦ by
        simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
        refine mul_le_mul (hf₂_bd ω) ?_ (abs_nonneg _) (by positivity)
        dsimp only [g₂]; split_ifs <;> exact (abs_sub _ _).trans (by norm_num))
  have hg₂_mean : ∫ ω, g₂ ω ∂Pmeas = 0 := by
    have htr_law : Pmeas.real {ω | tr_k ω = p} = lam p :=
      hlaw_tr_of_step_law hIrr htr_mΩ hsNext_mΩ hlaw_step p
    have hs : MeasurableSet[mΩ] {ω | tr_k ω = p} := htr_mΩ (measurableSet_singleton p)
    have h1_int : Integrable (fun ω ↦ if p = tr_k ω then (1 : ℝ) else 0) Pmeas := by
      have heq : (fun ω ↦ if p = tr_k ω then (1 : ℝ) else 0) =
          Set.indicator {ω | tr_k ω = p} 1 := by ext ω; simp [eq_comm, Set.indicator]
      rw [heq]; exact (integrable_const (1 : ℝ)).indicator hs
    have h1_mean : ∫ ω, (if p = tr_k ω then (1 : ℝ) else 0) ∂Pmeas = lam p := by
      have heq : (fun ω ↦ if p = tr_k ω then (1 : ℝ) else 0) =
          Set.indicator {ω | tr_k ω = p} 1 := by ext ω; simp [eq_comm, Set.indicator]
      rw [heq, integral_indicator_one hs, htr_law]
    simp only [g₂, integral_sub h1_int (integrable_const (lam p)), h1_mean, integral_const,
      smul_eq_mul, probReal_univ, one_mul, sub_self]
  have hce2 : Pmeas[f₂ * g₂ | ℱ k] =ᵐ[Pmeas] 0 := by
    have hm := condExp_mul_of_stronglyMeasurable_left hf₂_meas hfg₂_int hg₂_int
    have hi := condExp_indep_eq hmStep_le (ℱ.le k) hg₂_mStep.stronglyMeasurable hIndep_step
    filter_upwards [hm, hi] with ω h1 h2
    rw [h1, Pi.mul_apply, h2, hg₂_mean, mul_zero, Pi.zero_apply]
  have hterm1_int :
      Integrable (fun ω ↦ if p = tr_k ω then
        γ * (stateMaxQ (Q_k ω) (sNext_k ω) -
          ∑ s' : S, (P (tr_k ω).1 (tr_k ω).2 s').toReal * stateMaxQ (Q_k ω) s')
      else 0) Pmeas := by
    rw [hterm1_eq]
    exact integrable_finsetSum' _ fun s' _ ↦ hfg₁_int s'
  have hz_eq : (fun ω ↦ zetaNoise P R γ lam (tr_k ω) (sNext_k ω) (Q_k ω) p) =
      (fun ω ↦ if p = tr_k ω then
        γ * (stateMaxQ (Q_k ω) (sNext_k ω) -
          ∑ s' : S, (P (tr_k ω).1 (tr_k ω).2 s').toReal * stateMaxQ (Q_k ω) s')
      else 0) - f₂ * g₂ := by
    ext ω
    simp only [Pi.sub_apply, Pi.mul_apply, f₂, g₂]
    rw [zetaNoise_apply_of_lt_one P R hγ₀ hγ₁ lam (tr_k ω) (sNext_k ω) (Q_k ω) p]
    ring
  rw [hz_eq]
  filter_upwards [condExp_sub hterm1_int hfg₂_int (ℱ k), hce1, hce2] with ω hsub hc1 hc2
  simp only [Pi.sub_apply, Pi.zero_apply] at hsub hc1 hc2 ⊢
  linarith

/-- Martingale-difference property of `zetaNoise` specialized to `asyncQIter` driven by
`thresholdedReward G (trimRewardEstimate ...)` (`eqn:filtration`). -/
lemma zetaNoise_condExp_eq_zero_asyncQIter
    {Ω S A : Type*} {mΩ : MeasurableSpace Ω} {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {ℱ : Filtration ℕ mΩ}
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A]
    {P : S → A → PMF S} {μ : S → PMF A} (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    (R : S → A → ℝ) (α : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (G : ℕ → ℝ) (ε δ₁ : ℝ) {T : ℕ}
    {tr : ℕ → Ω → S × A} {sNext : ℕ → Ω → S} {y : ℕ → Ω → ℝ} {Q₀ : Ω → S × A → ℝ}
    (hQ₀ : Measurable[ℱ 0] Q₀)
    (htr : ∀ k < T, Measurable[ℱ (k + 1)] (tr k))
    (hsNext : ∀ k < T, Measurable[ℱ (k + 1)] (sNext k))
    (hy : ∀ k < T, Measurable[ℱ (k + 1)] (y k))
    (hIndep_step : ∀ k < T,
      Indep (MeasurableSpace.comap (fun ω ↦ (tr k ω, sNext k ω)) inferInstance) (ℱ k) Pmeas)
    (hlaw_step : ∀ k < T, ∀ sa : S × A, ∀ s' : S,
      Pmeas.real {ω | tr k ω = sa ∧ sNext k ω = s'} =
        stateActionVisitProb P μ hIrr sa * (P sa.1 sa.2 s').toReal)
    {k : ℕ} (hk : k < T) {B : ℝ}
    (hQ_bd : ∀ ω, ‖asyncQIter α γ (fun m ↦ tr m ω) (fun m ↦ sNext m ω)
      (fun m ↦ thresholdedReward G
        (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j) m)
      (Q₀ ω) k‖ ≤ B)
    (p : S × A) :
    let Q := fun ω ↦ asyncQIter α γ (fun m ↦ tr m ω) (fun m ↦ sNext m ω)
      (fun m ↦ thresholdedReward G
        (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j) m)
      (Q₀ ω) k
    Pmeas[fun ω ↦ zetaNoise P R γ (stateActionVisitProb P μ hIrr) (tr k ω) (sNext k ω) (Q ω) p
      | ℱ k] =ᵐ[Pmeas] 0 := by
  have hQk_meas : Measurable[ℱ k] (fun ω ↦ asyncQIter α γ (fun m ↦ tr m ω) (fun m ↦ sNext m ω)
      (fun m ↦ thresholdedReward G
        (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j) m)
      (Q₀ ω) k) :=
    @measurable_pi_iff Ω (S × A) (fun _ ↦ ℝ) (ℱ k) _ _ |>.2 fun q ↦
      measurable_asyncQIter α γ G ε δ₁ hQ₀ htr hsNext hy hk.le q
  exact zetaNoise_condExp_eq_zero hIrr R hγ₀ hγ₁ (htr k hk) (hsNext k hk) hQk_meas hQ_bd
    (hIndep_step k hk) (hlaw_step k hk) p

/-- Weighted stopped partial sum of `zetaNoise` terms (`0` for `k ≥ T`) is a genuine
`Martingale` with respect to `(ℱ, Pmeas)` (`eqn:filtration`). -/
lemma zetaNoise_martingale
    {Ω S A : Type*} {mΩ : MeasurableSpace Ω} {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {ℱ : Filtration ℕ mΩ}
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A]
    {P : S → A → PMF S} {μ : S → PMF A} (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    (R : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (T : ℕ) (w : ℕ → ℝ) (p : S × A)
    {tr : ℕ → Ω → S × A} {sNext : ℕ → Ω → S} {Q : ℕ → Ω → S × A → ℝ} {B : ℝ}
    (htr : ∀ k < T, Measurable[ℱ (k + 1)] (tr k))
    (hsNext : ∀ k < T, Measurable[ℱ (k + 1)] (sNext k))
    (hQ_meas : ∀ k < T, Measurable[ℱ k] (Q k))
    (hQ_bd : ∀ k < T, ∀ ω, ‖Q k ω‖ ≤ B)
    (hIndep_step : ∀ k < T,
      Indep (MeasurableSpace.comap (fun ω ↦ (tr k ω, sNext k ω)) inferInstance) (ℱ k) Pmeas)
    (hlaw_step : ∀ k < T, ∀ sa : S × A, ∀ s' : S,
      Pmeas.real {ω | tr k ω = sa ∧ sNext k ω = s'} =
        stateActionVisitProb P μ hIrr sa * (P sa.1 sa.2 s').toReal) :
    let X : ℕ → Ω → ℝ := fun m ω ↦ ∑ k ∈ Finset.range m,
      if k < T then
        w k * zetaNoise P R γ (stateActionVisitProb P μ hIrr) (tr k ω) (sNext k ω) (Q k ω) p
      else 0
    Martingale X ℱ Pmeas := by
  intro X
  let D : ℕ → Ω → ℝ := fun k ω ↦
    if k < T then
      w k * zetaNoise P R γ (stateActionVisitProb P μ hIrr) (tr k ω) (sNext k ω) (Q k ω) p
    else 0
  have hD_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k) := fun k ↦ by
    dsimp only [D]
    split_ifs with hk
    · have htr' := htr k hk
      have hsNext' := hsNext k hk
      have hQ' := (hQ_meas k hk).mono (ℱ.mono (Nat.le_succ k)) le_rfl
      have hQp : Measurable[ℱ (k + 1)] (fun ω ↦ Q k ω p) := (measurable_pi_apply p).comp hQ'
      have hB : Measurable[ℱ (k + 1)] (fun ω ↦ bellmanQOp P R γ (Q k ω) p) :=
        measurable_bellmanQOp_apply P R γ p hQ'
      have hmax_step : Measurable[ℱ (k + 1)] (fun ω ↦
          γ * (stateMaxQ (Q k ω) (sNext k ω) -
            ∑ s' : S, (P (tr k ω).1 (tr k ω).2 s').toReal * stateMaxQ (Q k ω) s')) := by
        have heq : (fun ω ↦ γ * (stateMaxQ (Q k ω) (sNext k ω) -
              ∑ s' : S, (P (tr k ω).1 (tr k ω).2 s').toReal * stateMaxQ (Q k ω) s')) =
            fun ω ↦ ∑ sa : S × A, ∑ s' : S,
              if tr k ω = sa ∧ sNext k ω = s' then
                γ * (stateMaxQ (Q k ω) s' -
                  ∑ s'' : S, (P sa.1 sa.2 s'').toReal * stateMaxQ (Q k ω) s'')
              else 0 := by
          ext ω
          symm
          rw [Finset.sum_eq_single (tr k ω)]
          · rw [Finset.sum_eq_single (sNext k ω)]
            · split_ifs with h
              · rfl
              · exact absurd ⟨rfl, rfl⟩ h
            · intro s' _ hs'
              split_ifs with h
              · exact absurd h.2.symm hs'
              · rfl
            · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
          · intro sa _ hne
            refine Finset.sum_eq_zero fun s' _ ↦ ?_
            split_ifs with h
            · exact absurd h.1.symm hne
            · rfl
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        rw [heq]
        refine Finset.measurable_sum Finset.univ fun sa _ ↦
          Finset.measurable_sum Finset.univ fun s' _ ↦ ?_
        have hs_meas : MeasurableSet[ℱ (k + 1)] {ω | tr k ω = sa ∧ sNext k ω = s'} :=
          (htr' (measurableSet_singleton sa)).inter (hsNext' (measurableSet_singleton s'))
        have hm_val : Measurable[ℱ (k + 1)] (fun ω ↦ γ * (stateMaxQ (Q k ω) s' -
            ∑ s'' : S, (P sa.1 sa.2 s'').toReal * stateMaxQ (Q k ω) s'')) :=
          measurable_const.mul ((measurable_stateMaxQ_apply hQ' s').sub
            (Finset.measurable_sum Finset.univ fun s'' _ ↦
              measurable_const.mul (measurable_stateMaxQ_apply hQ' s'')))
        exact Measurable.ite hs_meas hm_val measurable_const
      have hp_meas : MeasurableSet[ℱ (k + 1)] {ω | p = tr k ω} := by
        rw [show {ω | p = tr k ω} = tr k ⁻¹' {p} by ext ω; simp [eq_comm]]
        exact htr' (measurableSet_singleton p)
      have hz_meas : Measurable[ℱ (k + 1)]
          (fun ω ↦ zetaNoise P R γ (stateActionVisitProb P μ hIrr)
            (tr k ω) (sNext k ω) (Q k ω) p) := by
        simp_rw [zetaNoise_apply_of_lt_one P R hγ₀ hγ₁]
        exact (Measurable.ite hp_meas hmax_step measurable_const).sub
          (((Measurable.ite hp_meas measurable_const measurable_const).sub_const _).mul
            (hQp.sub hB))
      exact (measurable_const.mul hz_meas).stronglyMeasurable
    · exact stronglyMeasurable_zero
  have hD_int : ∀ k, Integrable (D k) Pmeas := fun k ↦ by
    dsimp only [D]
    split_ifs with hk
    · have hDk_meas : StronglyMeasurable[ℱ (k + 1)]
          (fun ω ↦ w k * zetaNoise P R γ (stateActionVisitProb P μ hIrr)
            (tr k ω) (sNext k ω) (Q k ω) p) := by
        simpa [D, hk] using hD_meas k
      have _hB_nn : 0 ≤ max B 0 := le_max_right B 0
      have hlam_bd : ∀ q, stateActionVisitProb P μ hIrr q ∈ Set.Icc (0 : ℝ) 1 := fun q ↦
        ⟨by rw [stateActionVisitProb_def]
            exact mul_nonneg ((isProbDist_behaviorStationary P μ hIrr).nonneg q.1)
              ENNReal.toReal_nonneg,
         stateActionVisitProb_le_one P μ hIrr q⟩
      let Rbar : ℝ := ∑ sa : S × A, |R sa.1 sa.2|
      have hRbar_nn : 0 ≤ Rbar := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hRbar : ∀ s a, |R s a| ≤ Rbar := fun s a ↦
        Finset.single_le_sum (f := fun x : S × A ↦ |R x.1 x.2|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (s, a))
      let Mbd : ℝ := Rbar + max B 0
      have hMbd_nn : 0 ≤ Mbd := by positivity
      have hQ_Mbd : ∀ ω, ‖Q k ω‖ ≤ Mbd := fun ω ↦
        (hQ_bd k hk ω).trans ((le_max_left B 0).trans (le_add_of_nonneg_left hRbar_nn))
      have hTQ_Mbd : ∀ ω, ‖bellmanQOp P R γ (Q k ω)‖ ≤ Mbd := fun ω ↦ by
        have h1 := norm_bellmanQOp_le P R hγ₀ hRbar (Q k ω) hRbar_nn
        have h2 : γ * ‖Q k ω‖ ≤ 1 * max B 0 :=
          mul_le_mul hγ₁.le ((hQ_bd k hk ω).trans (le_max_left B 0)) (norm_nonneg _) zero_le_one
        linarith
      refine Integrable.of_bound (hDk_meas.mono (ℱ.le (k + 1))).aestronglyMeasurable
        (|w k| * ((2 * γ + 2) * Mbd)) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hn := norm_zetaNoise_le (P := P) (R := R) hγ₀ hlam_bd hMbd_nn
        (hQ_Mbd ω) (hTQ_Mbd ω) (tr k ω) (sNext k ω)
      have hpt := norm_le_pi_norm (zetaNoise P R γ (stateActionVisitProb P μ hIrr)
        (tr k ω) (sNext k ω) (Q k ω)) p
      rw [Real.norm_eq_abs] at hpt
      exact hpt.trans hn
    · exact integrable_zero Ω ℝ Pmeas
  have hX_adp : StronglyAdapted ℱ X := fun m ↦ by
    change StronglyMeasurable[ℱ m] (fun ω ↦ ∑ k ∈ Finset.range m, D k ω)
    refine Finset.stronglyMeasurable_fun_sum (Finset.range m) fun k hk ↦ ?_
    exact (hD_meas k).mono (ℱ.mono (Finset.mem_range.mp hk))
  have hX_int : ∀ m, Integrable (X m) Pmeas := fun m ↦
    integrable_finsetSum _ fun k _ ↦ hD_int k
  refine martingale_of_condExp_sub_eq_zero_nat hX_adp hX_int fun m ↦ ?_
  have hsub : X (m + 1) - X m = D m := by
    ext ω
    simp only [Pi.sub_apply, X, D, Finset.sum_range_succ, add_sub_cancel_left]
  rw [hsub]
  dsimp only [D]
  split_ifs with hm
  · have hce := zetaNoise_condExp_eq_zero hIrr R hγ₀ hγ₁ (htr m hm) (hsNext m hm) (hQ_meas m hm)
      (hQ_bd m hm) (hIndep_step m hm) (hlaw_step m hm) p
    have heq : (fun ω ↦ w m * zetaNoise P R γ (stateActionVisitProb P μ hIrr)
          (tr m ω) (sNext m ω) (Q m ω) p) =
        w m • (fun ω ↦ zetaNoise P R γ (stateActionVisitProb P μ hIrr)
          (tr m ω) (sNext m ω) (Q m ω) p) := rfl
    rw [heq]
    filter_upwards [condExp_smul (w m) (fun ω ↦ zetaNoise P R γ (stateActionVisitProb P μ hIrr)
      (tr m ω) (sNext m ω) (Q m ω) p) (ℱ m), hce] with ω h1 h2
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢
    rw [h1, h2, mul_zero]
  · rw [show (fun _ : Ω ↦ (0 : ℝ)) = 0 from rfl, condExp_zero]

/-- Specialization of `zetaNoise_martingale` to `asyncQIter` driven by
`thresholdedReward G (trimRewardEstimate ...)`. -/
lemma zetaNoise_asyncQIter_martingale
    {Ω S A : Type*} {mΩ : MeasurableSpace Ω} {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {ℱ : Filtration ℕ mΩ}
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A]
    {P : S → A → PMF S} {μ : S → PMF A} (hIrr : (behaviorStateMatrix P μ).IsIrreducible)
    (R : S → A → ℝ) (α : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (G : ℕ → ℝ) (ε δ₁ : ℝ) (T : ℕ) (w : ℕ → ℝ) (p : S × A)
    {tr : ℕ → Ω → S × A} {sNext : ℕ → Ω → S} {y : ℕ → Ω → ℝ} {Q₀ : Ω → S × A → ℝ}
    (hQ₀ : Measurable[ℱ 0] Q₀)
    (htr : ∀ k < T, Measurable[ℱ (k + 1)] (tr k))
    (hsNext : ∀ k < T, Measurable[ℱ (k + 1)] (sNext k))
    (hy : ∀ k < T, Measurable[ℱ (k + 1)] (y k))
    (hIndep_step : ∀ k < T,
      Indep (MeasurableSpace.comap (fun ω ↦ (tr k ω, sNext k ω)) inferInstance) (ℱ k) Pmeas)
    (hlaw_step : ∀ k < T, ∀ sa : S × A, ∀ s' : S,
      Pmeas.real {ω | tr k ω = sa ∧ sNext k ω = s'} =
        stateActionVisitProb P μ hIrr sa * (P sa.1 sa.2 s').toReal)
    {B : ℝ}
    (hQ_bd : ∀ k < T, ∀ ω, ‖asyncQIter α γ (fun m ↦ tr m ω) (fun m ↦ sNext m ω)
      (fun m ↦ thresholdedReward G
        (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j) m)
      (Q₀ ω) k‖ ≤ B) :
    let Q := fun k ω ↦ asyncQIter α γ (fun m ↦ tr m ω) (fun m ↦ sNext m ω)
      (fun m ↦ thresholdedReward G
        (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j) m)
      (Q₀ ω) k
    let X : ℕ → Ω → ℝ := fun m ω ↦ ∑ k ∈ Finset.range m,
      if k < T then
        w k * zetaNoise P R γ (stateActionVisitProb P μ hIrr) (tr k ω) (sNext k ω) (Q k ω) p
      else 0
    Martingale X ℱ Pmeas := by
  have hQ_meas : ∀ k < T, Measurable[ℱ k] (fun ω ↦ asyncQIter α γ (fun m ↦ tr m ω)
      (fun m ↦ sNext m ω)
      (fun m ↦ thresholdedReward G
        (fun j ↦ trimRewardEstimate (fun m ↦ tr m ω) (fun m ↦ y m ω) ε δ₁ j) m)
      (Q₀ ω) k) := fun k hk ↦
    @measurable_pi_iff Ω (S × A) (fun _ ↦ ℝ) (ℱ k) _ _ |>.2 fun q ↦
      measurable_asyncQIter α γ G ε δ₁ hQ₀ htr hsNext hy hk.le q
  exact zetaNoise_martingale hIrr R hγ₀ hγ₁ T w p htr hsNext hQ_meas hQ_bd hIndep_step hlaw_step

end FiltrationAndMartingale

end Papers.arxiv_2509_08933

end
end

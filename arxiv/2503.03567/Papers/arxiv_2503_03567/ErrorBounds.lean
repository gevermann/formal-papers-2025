module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothée Mathieu, "Visual tests using
   several safe confidence intervals", arXiv:2503.03567, https://arxiv.org/abs/2503.03567.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03567.Defs
public import Papers.arxiv_2503_03567.EProcessCalculus

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Independence.Integration

/-!
# Type II and Type III Error Bounds for Visual Overlap Tests

This module formalizes the Type II and Type III error probability bounds from Timothée Mathieu,
*Visual tests using several safe confidence intervals* (`arXiv:2503.03567`):

- **Closed-threshold Ville corollary (`measureReal_exists_one_div_le_eVarProcess`)**:
  time-uniform reciprocal tail bound `P.real {ω | ∃ n : ℕ, 1 / α ≤ eVarProcess X W μ n ω} ≤ α`
  covering the closed boundary `eVarProcess = 1 / α`.
- **Theorem 8 (`th:typeII_anytime`) & Bilateral Corollary (`Remark 3`)**:
  `anytime_typeII_error_le` and `anytime_bilateral_typeII_error_le`, proving that under
  `Δ ≤ |μ_X - μ_Y|`, the anytime overlap test (Algorithm 1) and its bilateral counterpart accept
  `H₀` with probability at most `2 * α`.
- **Theorem 10 (`th:typeII_hoeffding`)**:
  `fixedTime_typeII_error_le`, proving the exponential upper bound on the fixed-time Type II
  overlap error under Hoeffding-type weights `hoeffdingFixedWeight` when `L_P + L_Q < μ_Y - μ_X`.
- **Theorem 11 (`th:typeIII`)**:
  `typeIII_error_lt_le` and `typeIII_error_gt_le`, proving the directional Type III error bounds
  `α ^ 2 + α * (exp(...) + exp(...))` when `μ_Y + Δ < μ_X` or `μ_X < μ_Y - Δ`.

## Main declarations

- `Papers.arxiv_2503_03567.measureReal_exists_one_div_le_eVarProcess_of_isTestMartingale`,
  `Papers.arxiv_2503_03567.measureReal_exists_one_div_le_eVarProcess`: closed-threshold Ville
  bounds for `eVarProcess`.
- `Papers.arxiv_2503_03567.anytime_bilateral_typeII_error_le`,
  `Papers.arxiv_2503_03567.anytime_typeII_error_le`: Theorem 8 and bilateral Type II error
  bounds.
- `Papers.arxiv_2503_03567.fixedTime_typeII_error_le`: Theorem 10 fixed-time Type II error
  bound.
- `Papers.arxiv_2503_03567.typeIII_error_lt_le`,
  `Papers.arxiv_2503_03567.typeIII_error_gt_le`: Theorem 11 Type III error bounds.

## Source correspondence

From `article.tex`:
- `\label{th:typeII_anytime}`, Remark 3:
  `anytime_bilateral_typeII_error_le`, `anytime_typeII_error_le`.
- `\label{th:typeII_hoeffding}`, `\label{sec:proof_th_typeII_hoeffding}`:
  `fixedTime_typeII_error_le`.
- `\label{th:typeIII}`, `\label{sec:proof_th_typeIII}`:
  `typeIII_error_lt_le`, `typeIII_error_gt_le`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2503_03567

/-! ### Closed-threshold Ville corollary and almost-everywhere measure comparison -/

section VilleCorollary

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma measureReal_le_of_ae_imp {P : Measure Ω} [IsFiniteMeasure P] {S T : Set Ω}
    (h : ∀ᵐ ω ∂P, ω ∈ S → ω ∈ T) : P.real S ≤ P.real T := by
  have hsub : S ⊆ T ∪ {ω | ¬(ω ∈ S → ω ∈ T)} := fun ω hω ↦
    by_cases (fun hT : ω ∈ T ↦ Or.inl hT) (fun hT ↦ Or.inr fun imp ↦ hT (imp hω))
  have hzero : P.real {ω | ¬(ω ∈ S → ω ∈ T)} = 0 := by
    rw [measureReal_def, ae_iff.mp h, ENNReal.toReal_zero]
  linarith [measureReal_mono (μ := P) hsub,
    measureReal_union_le (μ := P) T {ω | ¬(ω ∈ S → ω ∈ T)}]

/-- Closed-threshold time-uniform Ville bound from test martingales: if both positive and
negative betting wealth processes at `μ` are test martingales on a σ-finite filtration, then
`P.real {ω | ∃ n : ℕ, 1 / α ≤ eVarProcess X W μ n ω} ≤ α`. -/
theorem measureReal_exists_one_div_le_eVarProcess_of_isTestMartingale {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration P ℱ]
    {X W : ℕ → Ω → ℝ} {α μ : ℝ} (hα : 0 < α)
    (hK_pos : IsTestMartingale (bettingWealthProcess X W μ) ℱ P)
    (hK_neg : IsTestMartingale (bettingWealthProcess X (-W) μ) ℱ P) :
    P.real {ω | ∃ n : ℕ, 1 / α ≤ eVarProcess X W μ n ω} ≤ α := by
  have hsub : {ω | ∃ n : ℕ, 1 / α ≤ eVarProcess X W μ n ω} ⊆
      {ω | ∃ n : ℕ, 1 / (α / 2) ≤ bettingWealthProcess X W μ n ω} ∪
        {ω | ∃ n : ℕ, 1 / (α / 2) ≤ bettingWealthProcess X (-W) μ n ω} := by
    rintro ω ⟨n, hn⟩
    rw [eVarProcess_eq_half_max_bettingWealthProcess] at hn
    have hle :
        2 / α ≤ max (bettingWealthProcess X W μ n ω) (bettingWealthProcess X (-W) μ n ω) := by
      rw [div_le_iff₀ hα] at hn ⊢; linarith
    have heq_div : 1 / (α / 2) = 2 / α := by ring
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, heq_div]
    exact (le_max_iff.mp hle).imp (fun h1 ↦ ⟨n, h1⟩) (fun h2 ↦ ⟨n, h2⟩)
  linarith [measureReal_mono (μ := P) hsub, measureReal_union_le (μ := P)
      {ω | ∃ n : ℕ, 1 / (α / 2) ≤ bettingWealthProcess X W μ n ω}
      {ω | ∃ n : ℕ, 1 / (α / 2) ≤ bettingWealthProcess X (-W) μ n ω},
    hK_pos.isEProcess.measureReal_exists_one_div_le (half_pos hα),
    hK_neg.isEProcess.measureReal_exists_one_div_le (half_pos hα)]

/-- **Closed-threshold time-uniform Ville bound**: for independent bounded observations with mean
`μ` and predictable weights `0 ≤ W k ω`, `W k ω * (b - a) < 1`,
`P.real {ω | ∃ n : ℕ, 1 / α ≤ eVarProcess X W μ n ω} ≤ α`. -/
theorem measureReal_exists_one_div_le_eVarProcess {P : Measure Ω} [IsProbabilityMeasure P]
    {X W : ℕ → Ω → ℝ} {a b α μ : ℝ} (hα : 0 < α)
    (hXm : ∀ k, StronglyMeasurable (X k)) (hX_indep : iIndepFun X P)
    (hX_int : ∀ k, Integrable (X k) P) (hX_mean : ∀ k, ∫ ω, X k ω ∂P = μ)
    (hX_bound : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Icc a b)
    (hW_pred : ∀ k, StronglyMeasurable[obsFiltration X hXm k] (W k))
    (hW_nn : ∀ k, ∀ᵐ ω ∂P, 0 ≤ W k ω)
    (hW_lt : ∀ k, ∀ᵐ ω ∂P, W k ω * (b - a) < 1) :
    P.real {ω | ∃ n : ℕ, 1 / α ≤ eVarProcess X W μ n ω} ≤ α :=
  let ⟨hK_pos, hK_neg⟩ := isTestMartingale_bettingWealthProcess_of_iIndepFun
    hXm hX_indep hX_int hX_mean hX_bound hW_pred hW_nn hW_lt
  measureReal_exists_one_div_le_eVarProcess_of_isTestMartingale hα hK_pos hK_neg

end VilleCorollary

/-! ### Anytime Type II error bound (Theorem 8 & Remark 3) -/

section AnytimeTypeII

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma exists_sampleCounts_of_anytimeOverlapDecision_eq_decideH0
    (C_X C_Y : ℕ → Ω → Set ℝ) (t₀ : ℕ) (drawX : ℕ → Ω → Bool) (Δ : ℝ) (s : ℕ) (ω : Ω)
    (hdec : anytimeOverlapDecision C_X C_Y t₀ drawX Δ s ω = .decideH0) :
    ∃ k ≤ s,
      let (n, m) := sampleCounts t₀ (fun j ↦ drawX j ω) k
      intervalOverlap (C_X n ω) (C_Y m ω) ∧ ciLength (C_X n ω ∪ C_Y m ω) ≤ Δ := by
  induction s with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    simp only [sampleCounts_zero]
    change anytimeOverlapStep (C_X t₀ ω) (C_Y t₀ ω) Δ = .decideH0 at hdec
    rw [anytimeOverlapStep_def] at hdec
    split_ifs at hdec with hgt hlt hov
    exact hov
  | succ s ih =>
    change (if anytimeOverlapDecision C_X C_Y t₀ drawX Δ s ω ≠ .undecided then
      anytimeOverlapDecision C_X C_Y t₀ drawX Δ s ω
    else
      let (n, m) := sampleCounts t₀ (fun k ↦ drawX k ω) (s + 1)
      anytimeOverlapStep (C_X n ω) (C_Y m ω) Δ) = .decideH0 at hdec
    split_ifs at hdec with hprev
    · obtain ⟨k, hks, hk⟩ := ih hdec
      exact ⟨k, hks.trans (Nat.le_succ s), hk⟩
    · refine ⟨s + 1, le_rfl, ?_⟩
      cases hsc : sampleCounts t₀ (fun j ↦ drawX j ω) (s + 1) with
      | mk n m =>
        rw [hsc] at hdec
        dsimp only at hdec
        rw [anytimeOverlapStep_def] at hdec
        split_ifs at hdec with hgt hlt hov
        exact hov

private lemma eVarProcess_ge_one_div_of_overlap_length_le
    {X W_X Y W_Y : ℕ → Ω → ℝ} {a_P b_P a_Q b_Q μ_X μ_Y Δ α : ℝ} {n m : ℕ} {ω : Ω}
    (hn : 0 < n) (hm : 0 < m) (hα0 : 0 < α) (hα1 : α < 1)
    (hΔ : Δ ≤ |μ_X - μ_Y|)
    (hX : ∀ k ∈ range n, X k ω ∈ Icc a_P b_P)
    (hWX_pos : ∀ k ∈ range n, 0 < W_X k ω)
    (hWX_lt : ∀ k ∈ range n, W_X k ω * (b_P - a_P) < 1)
    (hY : ∀ k ∈ range m, Y k ω ∈ Icc a_Q b_Q)
    (hWY_pos : ∀ k ∈ range m, 0 < W_Y k ω)
    (hWY_lt : ∀ k ∈ range m, W_Y k ω * (b_Q - a_Q) < 1)
    (hlen : ciLength (eConfInterval X W_X α n ω ∪ eConfInterval Y W_Y α m ω) ≤ Δ) :
    1 / α ≤ eVarProcess X W_X μ_X n ω ∨ 1 / α ≤ eVarProcess Y W_Y μ_Y m ω := by
  by_cases hX_in : μ_X ∈ eConfInterval X W_X α n ω
  · by_cases hY_in : μ_Y ∈ eConfInterval Y W_Y α m ω
    · have hluX := ciLower_eConfInterval_le_ciUpper hn hα0 hα1 hX hWX_pos hWX_lt
      have hluY := ciLower_eConfInterval_le_ciUpper hm hα0 hα1 hY hWY_pos hWY_lt
      have hCX := eConfInterval_eq_Icc_ciLower_ciUpper hn hα0 hα1 hX hWX_pos hWX_lt
      have hCY := eConfInterval_eq_Icc_ciLower_ciUpper hm hα0 hα1 hY hWY_pos hWY_lt
      rw [hCX, hCY, ciLength_Icc_union_Icc hluX hluY] at hlen
      rw [hCX, Set.mem_Icc] at hX_in
      rw [hCY, Set.mem_Icc] at hY_in
      set lX := ciLower (eConfInterval X W_X α n ω)
      set uX := ciUpper (eConfInterval X W_X α n ω)
      set lY := ciLower (eConfInterval Y W_Y α m ω)
      set uY := ciUpper (eConfInterval Y W_Y α m ω)
      rcases le_total μ_Y μ_X with hYX | hXY
      · have habs : |μ_X - μ_Y| = μ_X - μ_Y := abs_of_nonneg (sub_nonneg.mpr hYX)
        have hmin : min lX lY ≤ μ_Y := (min_le_right lX lY).trans hY_in.1
        have hmax : μ_X ≤ max uX uY := hX_in.2.trans (le_max_left uX uY)
        have huX_eq : μ_X = uX := by
          have : max uX uY ≤ μ_X := by linarith
          linarith [le_max_left uX uY]
        left
        rw [huX_eq, eVarProcess_ciUpper_eq hn hα0 hα1 hX hWX_pos hWX_lt]
      · have habs : |μ_X - μ_Y| = μ_Y - μ_X := by
          rw [abs_of_nonpos (sub_nonpos.mpr hXY)]; ring
        have hmin : min lX lY ≤ μ_X := (min_le_left lX lY).trans hX_in.1
        have hmax : μ_Y ≤ max uX uY := hY_in.2.trans (le_max_right uX uY)
        have huY_eq : μ_Y = uY := by
          have : max uX uY ≤ μ_Y := by linarith
          linarith [le_max_right uX uY]
        right
        rw [huY_eq, eVarProcess_ciUpper_eq hm hα0 hα1 hY hWY_pos hWY_lt]
    · right
      rw [mem_eConfInterval_iff, not_le] at hY_in
      exact hY_in.le
  · left
    rw [mem_eConfInterval_iff, not_le] at hX_in
    exact hX_in.le

/-- **Bilateral anytime Type II error bound (`Remark 3`)**: under `0 < t₀`, `0 < α < 1`, and
`Δ ≤ |μ_X - μ_Y|`, the probability that there exists a step `s : ℕ` along `drawX` at which
`C_n(α; X, W_X)` and `C_m(α; Y, W_Y)` overlap and `L(C_n ∪ C_m) ≤ Δ` is at most `2 * α`. -/
theorem anytime_bilateral_typeII_error_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X W_X Y W_Y : ℕ → Ω → ℝ} {a_P b_P a_Q b_Q μ_X μ_Y Δ α : ℝ} {t₀ : ℕ}
    (ht₀ : 0 < t₀) (hα0 : 0 < α) (hα1 : α < 1)
    (hmean_diff : Δ ≤ |μ_X - μ_Y|)
    (hXm : ∀ k, StronglyMeasurable (X k)) (hX_indep : iIndepFun X P)
    (hX_int : ∀ k, Integrable (X k) P) (hX_mean : ∀ k, ∫ ω, X k ω ∂P = μ_X)
    (hX_bound : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Icc a_P b_P)
    (hWX_pred : ∀ k, StronglyMeasurable[obsFiltration X hXm k] (W_X k))
    (hWX_pos : ∀ k, ∀ᵐ ω ∂P, 0 < W_X k ω)
    (hWX_lt : ∀ k, ∀ᵐ ω ∂P, W_X k ω * (b_P - a_P) < 1)
    (hYm : ∀ k, StronglyMeasurable (Y k)) (hY_indep : iIndepFun Y P)
    (hY_int : ∀ k, Integrable (Y k) P) (hY_mean : ∀ k, ∫ ω, Y k ω ∂P = μ_Y)
    (hY_bound : ∀ k, ∀ᵐ ω ∂P, Y k ω ∈ Icc a_Q b_Q)
    (hWY_pred : ∀ k, StronglyMeasurable[obsFiltration Y hYm k] (W_Y k))
    (hWY_pos : ∀ k, ∀ᵐ ω ∂P, 0 < W_Y k ω)
    (hWY_lt : ∀ k, ∀ᵐ ω ∂P, W_Y k ω * (b_Q - a_Q) < 1)
    (drawX : ℕ → Ω → Bool) :
    P.real {ω | ∃ s : ℕ,
      let (n, m) := sampleCounts t₀ (fun k ↦ drawX k ω) s
      intervalOverlap (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω) ∧
        ciLength (eConfInterval X W_X α n ω ∪ eConfInterval Y W_Y α m ω) ≤ Δ} ≤ 2 * α := by
  let E_X : Set Ω := {ω | ∃ n : ℕ, 1 / α ≤ eVarProcess X W_X μ_X n ω}
  let E_Y : Set Ω := {ω | ∃ m : ℕ, 1 / α ≤ eVarProcess Y W_Y μ_Y m ω}
  have hae : ∀ᵐ ω ∂P,
      ω ∈ {ω | ∃ s : ℕ,
        let (n, m) := sampleCounts t₀ (fun k ↦ drawX k ω) s
        intervalOverlap (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω) ∧
          ciLength (eConfInterval X W_X α n ω ∪ eConfInterval Y W_Y α m ω) ≤ Δ} →
      ω ∈ E_X ∪ E_Y := by
    filter_upwards [ae_all_iff.2 hX_bound, ae_all_iff.2 hWX_pos, ae_all_iff.2 hWX_lt,
      ae_all_iff.2 hY_bound, ae_all_iff.2 hWY_pos, ae_all_iff.2 hWY_lt] with
      ω hXω hWX0 hWX1 hYω hWY0 hWY1 ⟨s, hs⟩
    have hcnt := t0_le_sampleCounts t₀ (fun k ↦ drawX k ω) s
    cases hsc : sampleCounts t₀ (fun k ↦ drawX k ω) s with
    | mk n m =>
      rw [hsc] at hs hcnt
      have hn : 0 < n := ht₀.trans_le hcnt.1
      have hm : 0 < m := ht₀.trans_le hcnt.2
      exact (eVarProcess_ge_one_div_of_overlap_length_le hn hm hα0 hα1 hmean_diff
        (fun k _ ↦ hXω k) (fun k _ ↦ hWX0 k) (fun k _ ↦ hWX1 k)
        (fun k _ ↦ hYω k) (fun k _ ↦ hWY0 k) (fun k _ ↦ hWY1 k) hs.2).imp
        (fun h1 ↦ ⟨n, h1⟩) (fun h2 ↦ ⟨m, h2⟩)
  have hPX := measureReal_exists_one_div_le_eVarProcess hα0 hXm hX_indep hX_int hX_mean hX_bound
    hWX_pred (fun k ↦ by filter_upwards [hWX_pos k] with ω h using h.le) hWX_lt
  have hPY := measureReal_exists_one_div_le_eVarProcess hα0 hYm hY_indep hY_int hY_mean hY_bound
    hWY_pred (fun k ↦ by filter_upwards [hWY_pos k] with ω h using h.le) hWY_lt
  linarith [measureReal_le_of_ae_imp hae, measureReal_union_le (μ := P) E_X E_Y]

/-- **Theorem 8 (`th:typeII_anytime`)**: under `0 < t₀`, `0 < α < 1`, and `Δ ≤ |μ_X - μ_Y|`, the
anytime overlap test (Algorithm 1) decides `H₀` at some step `s : ℕ` with probability at most
`2 * α`. -/
theorem anytime_typeII_error_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X W_X Y W_Y : ℕ → Ω → ℝ} {a_P b_P a_Q b_Q μ_X μ_Y Δ α : ℝ} {t₀ : ℕ}
    (ht₀ : 0 < t₀) (hα0 : 0 < α) (hα1 : α < 1)
    (hmean_diff : Δ ≤ |μ_X - μ_Y|)
    (hXm : ∀ k, StronglyMeasurable (X k)) (hX_indep : iIndepFun X P)
    (hX_int : ∀ k, Integrable (X k) P) (hX_mean : ∀ k, ∫ ω, X k ω ∂P = μ_X)
    (hX_bound : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Icc a_P b_P)
    (hWX_pred : ∀ k, StronglyMeasurable[obsFiltration X hXm k] (W_X k))
    (hWX_pos : ∀ k, ∀ᵐ ω ∂P, 0 < W_X k ω)
    (hWX_lt : ∀ k, ∀ᵐ ω ∂P, W_X k ω * (b_P - a_P) < 1)
    (hYm : ∀ k, StronglyMeasurable (Y k)) (hY_indep : iIndepFun Y P)
    (hY_int : ∀ k, Integrable (Y k) P) (hY_mean : ∀ k, ∫ ω, Y k ω ∂P = μ_Y)
    (hY_bound : ∀ k, ∀ᵐ ω ∂P, Y k ω ∈ Icc a_Q b_Q)
    (hWY_pred : ∀ k, StronglyMeasurable[obsFiltration Y hYm k] (W_Y k))
    (hWY_pos : ∀ k, ∀ᵐ ω ∂P, 0 < W_Y k ω)
    (hWY_lt : ∀ k, ∀ᵐ ω ∂P, W_Y k ω * (b_Q - a_Q) < 1)
    (drawX : ℕ → Ω → Bool) :
    P.real {ω | ∃ s : ℕ,
      anytimeOverlapDecision (eConfInterval X W_X α) (eConfInterval Y W_Y α) t₀ drawX Δ s ω =
        .decideH0} ≤ 2 * α := by
  have hsub :
      {ω | ∃ s : ℕ,
        anytimeOverlapDecision (eConfInterval X W_X α) (eConfInterval Y W_Y α) t₀ drawX Δ s ω =
          .decideH0} ⊆
      {ω | ∃ s : ℕ,
        let (n, m) := sampleCounts t₀ (fun k ↦ drawX k ω) s
        intervalOverlap (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω) ∧
          ciLength (eConfInterval X W_X α n ω ∪ eConfInterval Y W_Y α m ω) ≤ Δ} := by
    rintro ω ⟨s, hs⟩
    obtain ⟨k, _, hk⟩ := exists_sampleCounts_of_anytimeOverlapDecision_eq_decideH0
      (eConfInterval X W_X α) (eConfInterval Y W_Y α) t₀ drawX Δ s ω hs
    exact ⟨k, hk⟩
  exact (measureReal_mono (μ := P) hsub).trans
    (anytime_bilateral_typeII_error_le ht₀ hα0 hα1 hmean_diff hXm hX_indep hX_int hX_mean
      hX_bound hWX_pred hWX_pos hWX_lt hYm hY_indep hY_int hY_mean hY_bound hWY_pred hWY_pos
      hWY_lt drawX)

end AnytimeTypeII

/-! ### Fixed-time Hoeffding Type II error bound (Theorem 10) -/

section FixedTimeTypeII

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma isEVariable_eVarProcess_of_iIndepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {X W : ℕ → Ω → ℝ} {a b μ : ℝ}
    (hXm : ∀ k, StronglyMeasurable (X k)) (hX_indep : iIndepFun X P)
    (hX_int : ∀ k, Integrable (X k) P) (hX_mean : ∀ k, ∫ ω, X k ω ∂P = μ)
    (hX_bound : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Icc a b)
    (hW_pred : ∀ k, StronglyMeasurable[obsFiltration X hXm k] (W k))
    (hW_nn : ∀ k, ∀ᵐ ω ∂P, 0 ≤ W k ω)
    (hW_lt : ∀ k, ∀ᵐ ω ∂P, W k ω * (b - a) < 1) (n : ℕ) :
    IsEVariable (eVarProcess X W μ n) P := by
  obtain ⟨hK_pos, hK_neg⟩ := isTestMartingale_bettingWealthProcess_of_iIndepFun
    hXm hX_indep hX_int hX_mean hX_bound hW_pred hW_nn hW_lt
  let Kpos := bettingWealthProcess X W μ n
  let Kneg := bettingWealthProcess X (-W) μ n
  let E_dom : Ω → ℝ := fun ω ↦ (1 / 2 : ℝ) * Kpos ω + (1 / 2 : ℝ) * Kneg ω
  have hE_dom : IsEVariable E_dom P := by
    refine ⟨((hK_pos.integrable n).const_mul (1 / 2)).add
        ((hK_neg.integrable n).const_mul (1 / 2)), ?_, ?_⟩
    · filter_upwards [hK_pos.ae_nonneg n, hK_neg.ae_nonneg n] with ω h1 h2
      dsimp only [E_dom, Kpos, Kneg, Pi.zero_apply] at h1 h2 ⊢
      linarith
    · dsimp only [E_dom]
      rw [integral_add ((hK_pos.integrable n).const_mul (1 / 2))
        ((hK_neg.integrable n).const_mul (1 / 2)),
        integral_const_mul, integral_const_mul, hK_pos.integral_eq_one n,
        hK_neg.integral_eq_one n]
      norm_num
  have hmeas : AEStronglyMeasurable (eVarProcess X W μ n) P := by
    have heq : eVarProcess X W μ n = fun ω ↦ (1 / 2 : ℝ) * max (Kpos ω) (Kneg ω) :=
      funext fun ω ↦ eVarProcess_eq_half_max_bettingWealthProcess X W μ n ω
    rw [heq]
    exact (((hK_pos.integrable n).aestronglyMeasurable.sup
      (hK_neg.integrable n).aestronglyMeasurable).const_mul (1 / 2))
  refine hE_dom.mono hmeas ?_ ?_
  · filter_upwards [hK_pos.ae_nonneg n, hK_neg.ae_nonneg n] with ω h1 h2
    dsimp only [Pi.zero_apply]
    rw [eVarProcess_eq_half_max_bettingWealthProcess]
    exact mul_nonneg (by norm_num) (le_max_of_le_left h1)
  · filter_upwards [hK_pos.ae_nonneg n, hK_neg.ae_nonneg n] with ω h1 h2
    dsimp only [E_dom, Kpos, Kneg]
    rw [eVarProcess_eq_half_max_bettingWealthProcess]
    have hmax : max (bettingWealthProcess X W μ n ω) (bettingWealthProcess X (-W) μ n ω) ≤
        bettingWealthProcess X W μ n ω + bettingWealthProcess X (-W) μ n ω :=
      max_le (le_add_of_nonneg_right h2) (le_add_of_nonneg_left h1)
    linarith

private lemma indepFun_eVarProcess_const_weight {P : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {w_X w_Y μ_X μ_Y : ℝ} {n m : ℕ}
    (hXY : (fun ω k ↦ X k ω) ⟂ᵢ[P] (fun ω k ↦ Y k ω)) :
    eVarProcess X (fun _ _ ↦ w_X) μ_X n ⟂ᵢ[P] eVarProcess Y (fun _ _ ↦ w_Y) μ_Y m := by
  let φ_X : (ℕ → ℝ) → ℝ := fun f ↦
    (1 / 2 : ℝ) * max (∏ k ∈ range n, (1 + w_X * (f k - μ_X)))
      (∏ k ∈ range n, (1 - w_X * (f k - μ_X)))
  let φ_Y : (ℕ → ℝ) → ℝ := fun f ↦
    (1 / 2 : ℝ) * max (∏ k ∈ range m, (1 + w_Y * (f k - μ_Y)))
      (∏ k ∈ range m, (1 - w_Y * (f k - μ_Y)))
  have hφ_X : Measurable φ_X := by dsimp [φ_X]; fun_prop
  have hφ_Y : Measurable φ_Y := by dsimp [φ_Y]; fun_prop
  have heq_X : eVarProcess X (fun _ _ ↦ w_X) μ_X n = φ_X ∘ (fun ω k ↦ X k ω) := by
    ext ω; exact eVarProcess_def X (fun _ _ ↦ w_X) μ_X n ω
  have heq_Y : eVarProcess Y (fun _ _ ↦ w_Y) μ_Y m = φ_Y ∘ (fun ω k ↦ Y k ω) := by
    ext ω; exact eVarProcess_def Y (fun _ _ ↦ w_Y) μ_Y m ω
  rw [heq_X, heq_Y]
  exact hXY.comp hφ_X hφ_Y

private lemma measureReal_one_plus_prod_tail_le {P : Measure Ω} [IsProbabilityMeasure P]
    {E₁ E₂ : Ω → ℝ} {α M₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hM₂ : 1 ≤ M₂)
    (hE₁ : IsEVariable E₁ P) (hE₂ : IsEVariable E₂ P)
    (hE₂m : Measurable E₂) (hE₁₂ : E₁ ⟂ᵢ[P] E₂) :
    P.real {ω | M₂ / α ≤ E₂ ω ∨ M₂ / α ^ 2 ≤ E₁ ω * E₂ ω} ≤ α / M₂ := by
  have hM₂_pos : 0 < M₂ := zero_lt_one.trans_le hM₂
  let B : Set Ω := {ω | M₂ / α ≤ E₂ ω}
  have hB : MeasurableSet B := measurableSet_le measurable_const hE₂m
  let E₂' : Ω → ℝ := Bᶜ.indicator E₂
  have hE₂'_eq : E₂' = (fun y : ℝ ↦ if M₂ / α ≤ y then 0 else y) ∘ E₂ := by
    ext ω
    by_cases hω : M₂ / α ≤ E₂ ω
    · have hnot : ω ∉ Bᶜ := fun hc ↦ hc hω
      simp [E₂', B, hω, hnot]
    · have hmem : ω ∈ Bᶜ := hω
      simp [E₂', B, hω, hmem]
  have hg_meas : Measurable (fun y : ℝ ↦ if M₂ / α ≤ y then (0 : ℝ) else y) :=
    measurable_const.ite measurableSet_Ici measurable_id
  have hE₁₂' : E₁ ⟂ᵢ[P] E₂' := by
    rw [hE₂'_eq]; exact hE₁₂.comp measurable_id hg_meas
  have hE₂'_ev : IsEVariable E₂' P := hE₂.indicator hB.compl
  have hprod_ev : IsEVariable (E₁ * E₂') P := hE₁.mul_of_indepFun hE₁₂' hE₂'_ev
  let W : Ω → ℝ := fun ω ↦ B.indicator E₂ ω + α * (E₁ * E₂') ω
  have hW_int : Integrable W P :=
    (hE₂.integrable.indicator hB).add (hprod_ev.integrable.const_mul α)
  have hW_nn : 0 ≤ᵐ[P] W := by
    filter_upwards [hE₂.ae_nonneg, hprod_ev.ae_nonneg] with ω h2 h12
    dsimp only [W, Pi.zero_apply]
    exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ h2) ω) (mul_nonneg hα0.le h12)
  have hW_int_le : ∫ ω, W ω ∂P ≤ 1 := by
    have hprod_int : Integrable (fun ω ↦ α * (E₁ ω * E₂' ω)) P :=
      hprod_ev.integrable.const_mul α
    have h1 : ∫ ω, W ω ∂P =
        ∫ ω, B.indicator E₂ ω ∂P + α * ∫ ω, (E₁ * E₂') ω ∂P := by
      dsimp [W, Pi.mul_apply]
      rw [integral_add (hE₂.integrable.indicator hB) hprod_int]
      congr 1
      exact integral_const_mul α (fun ω ↦ E₁ ω * E₂' ω)
    have h2 : ∫ ω, (E₁ * E₂') ω ∂P ≤ ∫ ω, E₂' ω ∂P := by
      rw [hE₁₂'.integral_mul_eq_mul_integral hE₁.integrable.aestronglyMeasurable
        hE₂'_ev.integrable.aestronglyMeasurable]
      exact mul_le_of_le_one_left hE₂'_ev.integral_nonneg hE₁.integral_le_one
    have h3 : ∫ ω, B.indicator E₂ ω ∂P + α * ∫ ω, E₂' ω ∂P ≤
        ∫ ω, B.indicator E₂ ω ∂P + ∫ ω, E₂' ω ∂P := by
      nlinarith [hE₂'_ev.integral_nonneg]
    have h4 : ∫ ω, B.indicator E₂ ω ∂P + ∫ ω, E₂' ω ∂P = ∫ ω, E₂ ω ∂P := by
      dsimp [E₂']
      rw [integral_indicator hB, integral_indicator hB.compl]
      exact integral_add_compl hB hE₂.integrable
    linarith [mul_le_mul_of_nonneg_left h2 hα0.le, hE₂.integral_le_one]
  have hW_ev : IsEVariable W P := ⟨hW_int, hW_nn, hW_int_le⟩
  have hW_markov := hW_ev.measureReal_ge_le (div_pos hM₂_pos hα0)
  rw [one_div_div] at hW_markov
  have hae_W : ∀ᵐ ω ∂P,
      ω ∈ {ω | M₂ / α ≤ E₂ ω ∨ M₂ / α ^ 2 ≤ E₁ ω * E₂ ω} →
      ω ∈ {ω | M₂ / α ≤ W ω} := by
    filter_upwards [hE₁.ae_nonneg, hE₂.ae_nonneg] with ω _ _ hω
    dsimp only [W, E₂', Pi.mul_apply, mem_ofPred_eq]
    rcases hω with hBω | hCω
    · have hBmem : ω ∈ B := hBω
      have hnot : ω ∉ Bᶜ := fun hc ↦ hc hBω
      rw [Set.indicator_of_mem hBmem, Set.indicator_of_notMem hnot, mul_zero, mul_zero,
        add_zero]
      exact hBω
    · by_cases hBω : M₂ / α ≤ E₂ ω
      · have hBmem : ω ∈ B := hBω
        have hnot : ω ∉ Bᶜ := fun hc ↦ hc hBω
        rw [Set.indicator_of_mem hBmem, Set.indicator_of_notMem hnot, mul_zero, mul_zero,
          add_zero]
        exact hBω
      · have hnotB : ω ∉ B := hBω
        have hmemBc : ω ∈ Bᶜ := hBω
        rw [Set.indicator_of_notMem hnotB, Set.indicator_of_mem hmemBc, zero_add]
        have hmul := mul_le_mul_of_nonneg_left hCω hα0.le
        have heq : α * (M₂ / α ^ 2) = M₂ / α := by field_simp [hα0.ne']
        linarith
  exact (measureReal_le_of_ae_imp hae_W).trans hW_markov

private lemma measureReal_joint_eVariable_tail_le {P : Measure Ω} [IsProbabilityMeasure P]
    {E₁ E₂ : Ω → ℝ} {α M₁ M₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (hE₁ : IsEVariable E₁ P) (hE₂ : IsEVariable E₂ P)
    (hE₁m : Measurable E₁) (hE₂m : Measurable E₂)
    (hE₁₂ : E₁ ⟂ᵢ[P] E₂) :
    P.real {ω | M₁ / α ≤ E₁ ω ∨ M₂ / α ≤ E₂ ω ∨ min M₁ M₂ / α ^ 2 ≤ E₁ ω * E₂ ω} ≤
      α / M₁ + α / M₂ := by
  have hM₁_pos : 0 < M₁ := zero_lt_one.trans_le hM₁
  have hM₂_pos : 0 < M₂ := zero_lt_one.trans_le hM₂
  have hA : P.real {ω | M₁ / α ≤ E₁ ω} ≤ α / M₁ := by
    have h1 := hE₁.measureReal_ge_le (div_pos hM₁_pos hα0)
    rwa [one_div_div] at h1
  have hB : P.real {ω | M₂ / α ≤ E₂ ω} ≤ α / M₂ := by
    have h1 := hE₂.measureReal_ge_le (div_pos hM₂_pos hα0)
    rwa [one_div_div] at h1
  rcases le_total M₂ M₁ with h21 | h12
  · have hsub :
        {ω | M₁ / α ≤ E₁ ω ∨ M₂ / α ≤ E₂ ω ∨ min M₁ M₂ / α ^ 2 ≤ E₁ ω * E₂ ω} ⊆
        {ω | M₁ / α ≤ E₁ ω} ∪ {ω | M₂ / α ≤ E₂ ω ∨ M₂ / α ^ 2 ≤ E₁ ω * E₂ ω} := by
      rintro ω (h1 | h2 | h3)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · rw [min_eq_right h21] at h3; exact Or.inr (Or.inr h3)
    have hBC := measureReal_one_plus_prod_tail_le hα0 hα1 hM₂ hE₁ hE₂ hE₂m hE₁₂
    linarith [measureReal_mono (μ := P) hsub,
      measureReal_union_le (μ := P) {ω | M₁ / α ≤ E₁ ω}
        {ω | M₂ / α ≤ E₂ ω ∨ M₂ / α ^ 2 ≤ E₁ ω * E₂ ω}]
  · have hsub :
        {ω | M₁ / α ≤ E₁ ω ∨ M₂ / α ≤ E₂ ω ∨ min M₁ M₂ / α ^ 2 ≤ E₁ ω * E₂ ω} ⊆
        {ω | M₁ / α ≤ E₁ ω ∨ M₁ / α ^ 2 ≤ E₂ ω * E₁ ω} ∪ {ω | M₂ / α ≤ E₂ ω} := by
      rintro ω (h1 | h2 | h3)
      · exact Or.inl (Or.inl h1)
      · exact Or.inr h2
      · rw [min_eq_left h12, mul_comm (E₁ ω)] at h3; exact Or.inl (Or.inr h3)
    have hAC := measureReal_one_plus_prod_tail_le hα0 hα1 hM₁ hE₂ hE₁ hE₁m hE₁₂.symm
    linarith [measureReal_mono (μ := P) hsub,
      measureReal_union_le (μ := P) {ω | M₁ / α ≤ E₁ ω ∨ M₁ / α ^ 2 ≤ E₂ ω * E₁ ω}
        {ω | M₂ / α ≤ E₂ ω}]

private lemma fixedTime_overlap_eVarProcess_cases
    {X Y : ℕ → Ω → ℝ} {a_P b_P a_Q b_Q μ_X μ_Y w_P w_Q L_P L_Q α : ℝ} {n m : ℕ} {ω : Ω}
    (hn : 0 < n) (hm : 0 < m) (hα0 : 0 < α) (hα1 : α < 1)
    (hwP_pos : 0 < w_P) (hwP_lt : w_P * (b_P - a_P) < 1)
    (hwQ_pos : 0 < w_Q) (hwQ_lt : w_Q * (b_Q - a_Q) < 1)
    (hX : ∀ k ∈ range n, X k ω ∈ Icc a_P b_P)
    (hY : ∀ k ∈ range m, Y k ω ∈ Icc a_Q b_Q)
    (hμX : μ_X ∈ Icc a_P b_P) (hμY : μ_Y ∈ Icc a_Q b_Q)
    (hlenX : ciLength (eConfInterval X (fun _ _ ↦ w_P) α n ω) ≤ L_P)
    (hlenY : ciLength (eConfInterval Y (fun _ _ ↦ w_Q) α m ω) ≤ L_Q)
    (hgap : L_P + L_Q < μ_Y - μ_X)
    (hov : intervalOverlap (eConfInterval X (fun _ _ ↦ w_P) α n ω)
      (eConfInterval Y (fun _ _ ↦ w_Q) α m ω)) :
    let D := μ_Y - μ_X - L_P - L_Q
    let S_P := (n : ℝ) * (w_P / (1 + w_P * (b_P - a_P)))
    let S_Q := (m : ℝ) * (w_Q / (1 + w_Q * (b_Q - a_Q)))
    let M₁ := Real.exp (D * S_P)
    let M₂ := Real.exp (D * S_Q)
    M₁ / α ≤ eVarProcess X (fun _ _ ↦ w_P) μ_X n ω ∨
      M₂ / α ≤ eVarProcess Y (fun _ _ ↦ w_Q) μ_Y m ω ∨
      min M₁ M₂ / α ^ 2 ≤
        eVarProcess X (fun _ _ ↦ w_P) μ_X n ω * eVarProcess Y (fun _ _ ↦ w_Q) μ_Y m ω := by
  intro D S_P S_Q M₁ M₂
  let W_P : ℕ → Ω → ℝ := fun _ _ ↦ w_P
  let W_Q : ℕ → Ω → ℝ := fun _ _ ↦ w_Q
  have hD_pos : 0 < D := by dsimp [D]; linarith
  have hSP_nn : 0 ≤ S_P := by
    dsimp [S_P]; have hba : 0 ≤ b_P - a_P := sub_nonneg.mpr (hμX.1.trans hμX.2); positivity
  have hSQ_nn : 0 ≤ S_Q := by
    dsimp [S_Q]; have hba : 0 ≤ b_Q - a_Q := sub_nonneg.mpr (hμY.1.trans hμY.2); positivity
  have hluX := ciLower_eConfInterval_le_ciUpper (W := W_P) hn hα0 hα1 hX
    (fun _ _ ↦ hwP_pos) (fun _ _ ↦ hwP_lt)
  have hluY := ciLower_eConfInterval_le_ciUpper (W := W_Q) hm hα0 hα1 hY
    (fun _ _ ↦ hwQ_pos) (fun _ _ ↦ hwQ_lt)
  have hCX := eConfInterval_eq_Icc_ciLower_ciUpper (W := W_P) hn hα0 hα1 hX
    (fun _ _ ↦ hwP_pos) (fun _ _ ↦ hwP_lt)
  have hCY := eConfInterval_eq_Icc_ciLower_ciUpper (W := W_Q) hm hα0 hα1 hY
    (fun _ _ ↦ hwQ_pos) (fun _ _ ↦ hwQ_lt)
  set lX := ciLower (eConfInterval X W_P α n ω)
  set uX := ciUpper (eConfInterval X W_P α n ω)
  set lY := ciLower (eConfInterval Y W_Q α m ω)
  set uY := ciUpper (eConfInterval Y W_Q α m ω)
  have huXlX : uX - lX ≤ L_P := by
    have h1 := hlenX; change ciLength (eConfInterval X W_P α n ω) ≤ L_P at h1
    rw [hCX, ciLength_Icc hluX] at h1; exact h1
  have huYlY : uY - lY ≤ L_Q := by
    have h1 := hlenY; change ciLength (eConfInterval Y W_Q α m ω) ≤ L_Q at h1
    rw [hCY, ciLength_Icc hluY] at h1; exact h1
  obtain ⟨z, hzX, hzY⟩ := hov
  rw [hCX, Set.mem_Icc] at hzX
  rw [hCY, Set.mem_Icc] at hzY
  have huY_le : uY ≤ lX + L_P + L_Q := by linarith
  have hlX_ge : uY - L_P - L_Q ≤ lX := by linarith
  have hμhatX_le : lX ≤ crossoverPoint X W_P a_P b_P n ω :=
    ciLower_eConfInterval_le_crossoverPoint hn hα0 hα1 hX (fun _ _ ↦ hwP_pos) (fun _ _ ↦ hwP_lt)
  have hμhatY_ge : crossoverPoint Y W_Q a_Q b_Q m ω ≤ uY :=
    crossoverPoint_le_ciUpper_eConfInterval hm hα0 hα1 hY (fun _ _ ↦ hwQ_pos) (fun _ _ ↦ hwQ_lt)
  have hlogY_bound : ∀ d : ℝ, 0 ≤ d → d ≤ μ_Y - uY →
      Real.exp (d * S_Q) / α ≤ eVarProcess Y W_Q μ_Y m ω := by
    intro d hd_nn hd_le
    have hlog := log_eVarProcess_sub_ge_of_ge_crossover (W := W_Q) hm hY
      (fun _ _ ↦ hwQ_pos) (fun _ _ ↦ hwQ_lt) hμhatY_ge (by linarith) hμY.2
    have hsum_eq : ∑ k ∈ range m, W_Q k ω / (1 + W_Q k ω * (b_Q - a_Q)) = S_Q := by
      simp [W_Q, S_Q, sum_const, card_range, nsmul_eq_mul]
    rw [hsum_eq,
      eVarProcess_ciUpper_eq hm hα0 hα1 hY (fun _ _ ↦ hwQ_pos) (fun _ _ ↦ hwQ_lt)] at hlog
    have hdS : d * S_Q ≤ (μ_Y - uY) * S_Q := mul_le_mul_of_nonneg_right hd_le hSQ_nn
    have hpos_ev : 0 < eVarProcess Y W_Q μ_Y m ω :=
      (eVarProcess_pos_of_mem_Icc (W := W_Q) hY (fun _ _ ↦ hwQ_pos.le)
        (fun _ _ ↦ hwQ_lt) hμY).2.2
    have hexp := Real.exp_le_exp.mpr (show Real.log (1 / α) + d * S_Q ≤
      Real.log (eVarProcess Y W_Q μ_Y m ω) by linarith)
    rw [Real.exp_add, Real.exp_log (one_div_pos.mpr hα0), Real.exp_log hpos_ev,
      one_div_mul_eq_div] at hexp
    exact hexp
  have hlogX_bound : ∀ d : ℝ, 0 ≤ d → d ≤ lX - μ_X →
      Real.exp (d * S_P) / α ≤ eVarProcess X W_P μ_X n ω := by
    intro d hd_nn hd_le
    have hlog := log_eVarProcess_sub_ge_of_le_crossover (W := W_P) hn hX
      (fun _ _ ↦ hwP_pos) (fun _ _ ↦ hwP_lt) hμX.1 (by linarith) hμhatX_le
    have hsum_eq : ∑ k ∈ range n, W_P k ω / (1 + W_P k ω * (b_P - a_P)) = S_P := by
      simp [W_P, S_P, sum_const, card_range, nsmul_eq_mul]
    rw [hsum_eq,
      eVarProcess_ciLower_eq hn hα0 hα1 hX (fun _ _ ↦ hwP_pos) (fun _ _ ↦ hwP_lt)] at hlog
    have hdS : d * S_P ≤ (lX - μ_X) * S_P := mul_le_mul_of_nonneg_right hd_le hSP_nn
    have hpos_ev : 0 < eVarProcess X W_P μ_X n ω :=
      (eVarProcess_pos_of_mem_Icc (W := W_P) hX (fun _ _ ↦ hwP_pos.le)
        (fun _ _ ↦ hwP_lt) hμX).2.2
    have hexp := Real.exp_le_exp.mpr (show Real.log (1 / α) + d * S_P ≤
      Real.log (eVarProcess X W_P μ_X n ω) by linarith)
    rw [Real.exp_add, Real.exp_log (one_div_pos.mpr hα0), Real.exp_log hpos_ev,
      one_div_mul_eq_div] at hexp
    exact hexp
  by_cases hlX_le : lX ≤ μ_X
  · right; left
    exact hlogY_bound D hD_pos.le (by dsimp [D]; linarith)
  · push Not at hlX_le
    by_cases hμY_le : μ_Y ≤ uY
    · left
      exact hlogX_bound D hD_pos.le (by dsimp [D]; linarith)
    · push Not at hμY_le
      right; right
      have hdX : 0 ≤ lX - μ_X := by linarith
      have hdY : 0 ≤ μ_Y - uY := by linarith
      have hX_ev := hlogX_bound (lX - μ_X) hdX le_rfl
      have hY_ev := hlogY_bound (μ_Y - uY) hdY le_rfl
      have hmul := mul_le_mul hX_ev hY_ev (by positivity)
        (le_trans (by positivity) hX_ev)
      have hexp_mul :
          Real.exp ((lX - μ_X) * S_P) / α * (Real.exp ((μ_Y - uY) * S_Q) / α) =
            Real.exp ((lX - μ_X) * S_P + (μ_Y - uY) * S_Q) / α ^ 2 := by
        rw [div_mul_div_comm, ← Real.exp_add, sq]
      rw [hexp_mul] at hmul
      have hmin_le_SP : min S_P S_Q ≤ S_P := min_le_left S_P S_Q
      have hmin_le_SQ : min S_P S_Q ≤ S_Q := min_le_right S_P S_Q
      have hsum_ge : D * min S_P S_Q ≤ (lX - μ_X) * S_P + (μ_Y - uY) * S_Q := by
        have h1 : (lX - μ_X) * min S_P S_Q ≤ (lX - μ_X) * S_P :=
          mul_le_mul_of_nonneg_left hmin_le_SP hdX
        have h2 : (μ_Y - uY) * min S_P S_Q ≤ (μ_Y - uY) * S_Q :=
          mul_le_mul_of_nonneg_left hmin_le_SQ hdY
        have h3 : D * min S_P S_Q ≤ (lX - μ_X + (μ_Y - uY)) * min S_P S_Q :=
          mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) (le_min hSP_nn hSQ_nn)
        linarith
      have hmin_exp : min M₁ M₂ ≤ Real.exp ((lX - μ_X) * S_P + (μ_Y - uY) * S_Q) := by
        rcases le_total S_P S_Q with hPQ | hQP
        · calc min M₁ M₂ ≤ M₁ := min_le_left M₁ M₂
            _ = Real.exp (D * min S_P S_Q) := by dsimp [M₁]; rw [min_eq_left hPQ]
            _ ≤ Real.exp ((lX - μ_X) * S_P + (μ_Y - uY) * S_Q) := Real.exp_le_exp.mpr hsum_ge
        · calc min M₁ M₂ ≤ M₂ := min_le_right M₁ M₂
            _ = Real.exp (D * min S_P S_Q) := by dsimp [M₂]; rw [min_eq_right hQP]
            _ ≤ Real.exp ((lX - μ_X) * S_P + (μ_Y - uY) * S_Q) := Real.exp_le_exp.mpr hsum_ge
      exact (div_le_div_of_nonneg_right hmin_exp (sq_nonneg α)).trans hmul

/-- **Theorem 10 (`th:typeII_hoeffding`)**: fixed-time Type II error probability bound under
Hoeffding-type weights `hoeffdingFixedWeight` when `L_P + L_Q < μ_Y - μ_X`. -/
theorem fixedTime_typeII_error_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℕ → Ω → ℝ} {a_P b_P a_Q b_Q μ_X μ_Y c_P c_Q α : ℝ} {n m : ℕ}
    (habP : a_P < b_P) (habQ : a_Q < b_Q) (hn : 0 < n) (hm : 0 < m)
    (hcP : 0 < c_P) (hcQ : 0 < c_Q) (hα0 : 0 < α) (hα1 : α < 1)
    (hXm : ∀ k, StronglyMeasurable (X k)) (hX_indep : iIndepFun X P)
    (hX_int : ∀ k, Integrable (X k) P) (hX_mean : ∀ k, ∫ ω, X k ω ∂P = μ_X)
    (hX_bound : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Icc a_P b_P)
    (hYm : ∀ k, StronglyMeasurable (Y k)) (hY_indep : iIndepFun Y P)
    (hY_int : ∀ k, Integrable (Y k) P) (hY_mean : ∀ k, ∫ ω, Y k ω ∂P = μ_Y)
    (hY_bound : ∀ k, ∀ᵐ ω ∂P, Y k ω ∈ Icc a_Q b_Q)
    (hXY_indep : (fun ω k ↦ X k ω) ⟂ᵢ[P] (fun ω k ↦ Y k ω))
    (hdisc_P : let w := hoeffdingFixedWeight a_P b_P n c_P α
      let v := w ^ 2 / (1 - w * (b_P - a_P))
      2 * v * ((n : ℝ) * v * (b_P - a_P) ^ 2 / 8 + Real.log (2 / α)) ≤ (n : ℝ) * w ^ 2)
    (hdisc_Q : let w := hoeffdingFixedWeight a_Q b_Q m c_Q α
      let v := w ^ 2 / (1 - w * (b_Q - a_Q))
      2 * v * ((m : ℝ) * v * (b_Q - a_Q) ^ 2 / 8 + Real.log (2 / α)) ≤ (m : ℝ) * w ^ 2)
    (hgap : fixedTimeLengthBound a_P b_P n c_P α +
      fixedTimeLengthBound a_Q b_Q m c_Q α < μ_Y - μ_X) :
    let L_P := fixedTimeLengthBound a_P b_P n c_P α
    let L_Q := fixedTimeLengthBound a_Q b_Q m c_Q α
    let Δ := μ_Y - μ_X
    P.real {ω |
      intervalOverlap
        (eConfInterval X (fun _ _ ↦ hoeffdingFixedWeight a_P b_P n c_P α) α n ω)
        (eConfInterval Y (fun _ _ ↦ hoeffdingFixedWeight a_Q b_Q m c_Q α) α m ω)} ≤
      α * (Real.exp (-(Δ - L_P - L_Q) * (n : ℝ) *
          (hoeffdingFixedWeight a_P b_P n c_P α /
            (1 + hoeffdingFixedWeight a_P b_P n c_P α * (b_P - a_P)))) +
        Real.exp (-(Δ - L_P - L_Q) * (m : ℝ) *
          (hoeffdingFixedWeight a_Q b_Q m c_Q α /
            (1 + hoeffdingFixedWeight a_Q b_Q m c_Q α * (b_Q - a_Q))))) := by
  intro L_P L_Q Δ
  obtain ⟨hwP_pos, hwP_lt⟩ := hoeffdingFixedWeight_pos_and_mul_lt_one habP hn hcP hα0 hα1
  obtain ⟨hwQ_pos, hwQ_lt⟩ := hoeffdingFixedWeight_pos_and_mul_lt_one habQ hm hcQ hα0 hα1
  have hμX_mem : μ_X ∈ Icc a_P b_P := ⟨
    by simpa [hX_mean 0] using integral_mono_ae (integrable_const a_P) (hX_int 0)
        (by filter_upwards [hX_bound 0] with ω hω using hω.1),
    by simpa [hX_mean 0] using integral_mono_ae (hX_int 0) (integrable_const b_P)
        (by filter_upwards [hX_bound 0] with ω hω using hω.2)⟩
  have hμY_mem : μ_Y ∈ Icc a_Q b_Q := ⟨
    by simpa [hY_mean 0] using integral_mono_ae (integrable_const a_Q) (hY_int 0)
        (by filter_upwards [hY_bound 0] with ω hω using hω.1),
    by simpa [hY_mean 0] using integral_mono_ae (hY_int 0) (integrable_const b_Q)
        (by filter_upwards [hY_bound 0] with ω hω using hω.2)⟩
  set w_P := hoeffdingFixedWeight a_P b_P n c_P α
  set w_Q := hoeffdingFixedWeight a_Q b_Q m c_Q α
  set D := Δ - L_P - L_Q
  set S_P := (n : ℝ) * (w_P / (1 + w_P * (b_P - a_P)))
  set S_Q := (m : ℝ) * (w_Q / (1 + w_Q * (b_Q - a_Q)))
  set M₁ := Real.exp (D * S_P)
  set M₂ := Real.exp (D * S_Q)
  have hD_pos : 0 < D := by dsimp [D, Δ]; linarith
  have hSP_nn : 0 ≤ S_P := by dsimp [S_P]; have := sub_nonneg.mpr habP.le; positivity
  have hSQ_nn : 0 ≤ S_Q := by dsimp [S_Q]; have := sub_nonneg.mpr habQ.le; positivity
  have hM₁ : 1 ≤ M₁ := Real.one_le_exp (mul_nonneg hD_pos.le hSP_nn)
  have hM₂ : 1 ≤ M₂ := Real.one_le_exp (mul_nonneg hD_pos.le hSQ_nn)
  have hE₁_ev := isEVariable_eVarProcess_of_iIndepFun (W := fun _ _ ↦ w_P) hXm hX_indep hX_int
    hX_mean hX_bound (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ Eventually.of_forall fun _ ↦ hwP_pos.le)
    (fun _ ↦ Eventually.of_forall fun _ ↦ hwP_lt) n
  have hE₂_ev := isEVariable_eVarProcess_of_iIndepFun (W := fun _ _ ↦ w_Q) hYm hY_indep hY_int
    hY_mean hY_bound (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ Eventually.of_forall fun _ ↦ hwQ_pos.le)
    (fun _ ↦ Eventually.of_forall fun _ ↦ hwQ_lt) m
  have hE₁m : Measurable (eVarProcess X (fun _ _ ↦ w_P) μ_X n) := by
    have heq : eVarProcess X (fun _ _ ↦ w_P) μ_X n = fun ω ↦
        (1 / 2 : ℝ) * max (∏ k ∈ range n, (1 + w_P * (X k ω - μ_X)))
          (∏ k ∈ range n, (1 - w_P * (X k ω - μ_X))) :=
      funext fun ω ↦ eVarProcess_def X (fun _ _ ↦ w_P) μ_X n ω
    rw [heq]
    refine Measurable.const_mul (Measurable.max ?_ ?_) _
    · exact Finset.measurable_prod _ fun k _ ↦
        measurable_const.add (measurable_const.mul ((hXm k).measurable.sub measurable_const))
    · exact Finset.measurable_prod _ fun k _ ↦
        measurable_const.sub (measurable_const.mul ((hXm k).measurable.sub measurable_const))
  have hE₂m : Measurable (eVarProcess Y (fun _ _ ↦ w_Q) μ_Y m) := by
    have heq : eVarProcess Y (fun _ _ ↦ w_Q) μ_Y m = fun ω ↦
        (1 / 2 : ℝ) * max (∏ k ∈ range m, (1 + w_Q * (Y k ω - μ_Y)))
          (∏ k ∈ range m, (1 - w_Q * (Y k ω - μ_Y))) :=
      funext fun ω ↦ eVarProcess_def Y (fun _ _ ↦ w_Q) μ_Y m ω
    rw [heq]
    refine Measurable.const_mul (Measurable.max ?_ ?_) _
    · exact Finset.measurable_prod _ fun k _ ↦
        measurable_const.add (measurable_const.mul ((hYm k).measurable.sub measurable_const))
    · exact Finset.measurable_prod _ fun k _ ↦
        measurable_const.sub (measurable_const.mul ((hYm k).measurable.sub measurable_const))
  have htail := measureReal_joint_eVariable_tail_le hα0 hα1 hM₁ hM₂ hE₁_ev hE₂_ev hE₁m hE₂m
    (indepFun_eVarProcess_const_weight hXY_indep)
  have hae : ∀ᵐ ω ∂P,
      ω ∈ {ω | intervalOverlap
        (eConfInterval X (fun _ _ ↦ w_P) α n ω)
        (eConfInterval Y (fun _ _ ↦ w_Q) α m ω)} →
      ω ∈ {ω | M₁ / α ≤ eVarProcess X (fun _ _ ↦ w_P) μ_X n ω ∨
        M₂ / α ≤ eVarProcess Y (fun _ _ ↦ w_Q) μ_Y m ω ∨
        min M₁ M₂ / α ^ 2 ≤
          eVarProcess X (fun _ _ ↦ w_P) μ_X n ω * eVarProcess Y (fun _ _ ↦ w_Q) μ_Y m ω} := by
    filter_upwards [ae_all_iff.2 hX_bound, ae_all_iff.2 hY_bound] with ω hXω hYω hov
    exact fixedTime_overlap_eVarProcess_cases hn hm hα0 hα1 hwP_pos hwP_lt hwQ_pos hwQ_lt
      (fun k _ ↦ hXω k) (fun k _ ↦ hYω k) hμX_mem hμY_mem
      (ciLength_hoeffding_le habP hn hcP hα0 hα1 (fun k _ ↦ hXω k) hdisc_P)
      (ciLength_hoeffding_le habQ hm hcQ hα0 hα1 (fun k _ ↦ hYω k) hdisc_Q)
      hgap hov
  have hbound_eq : α / M₁ + α / M₂ =
      α * (Real.exp (-(Δ - L_P - L_Q) * (n : ℝ) *
          (w_P / (1 + w_P * (b_P - a_P)))) +
        Real.exp (-(Δ - L_P - L_Q) * (m : ℝ) *
          (w_Q / (1 + w_Q * (b_Q - a_Q))))) := by
    dsimp [M₁, M₂, D, S_P, S_Q]
    rw [div_eq_mul_inv α (Real.exp _), div_eq_mul_inv α (Real.exp _),
      ← Real.exp_neg, ← Real.exp_neg, ← mul_add]
    congr 2 <;> ring_nf
  exact (measureReal_le_of_ae_imp hae).trans (htail.trans_eq hbound_eq)

end FixedTimeTypeII

/-! ### Sequential Type III error bounds (Theorem 11) -/

section TypeIII

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma obsFiltration_le_comap (X : ℕ → Ω → ℝ) (hXm : ∀ k, StronglyMeasurable (X k))
    (k : ℕ) :
    obsFiltration X hXm k ≤
      MeasurableSpace.comap (fun ω : Ω ↦ fun j : ℕ ↦ X j ω) inferInstance := by
  cases k with
  | zero => rw [obsFiltration_zero]; exact bot_le
  | succ m =>
    rw [obsFiltration_succ]
    refine iSup₂_le fun j _ ↦ ?_
    have heq : X j = (fun f : ℕ → ℝ ↦ f j) ∘ (fun ω : Ω ↦ fun i : ℕ ↦ X i ω) := rfl
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply j).comap_le

private lemma measurableSet_comap_exists_notMem_eConfInterval
    {X W : ℕ → Ω → ℝ} {α μ : ℝ}
    (hXm : ∀ k, StronglyMeasurable (X k))
    (hW_pred : ∀ k, StronglyMeasurable[obsFiltration X hXm k] (W k)) :
    MeasurableSet[MeasurableSpace.comap (fun ω : Ω ↦ fun j : ℕ ↦ X j ω) inferInstance]
      {ω | ∃ n : ℕ, μ ∉ eConfInterval X W α n ω} := by
  let mX := MeasurableSpace.comap (fun ω : Ω ↦ fun j : ℕ ↦ X j ω) inferInstance
  have hX_mX : ∀ k, Measurable[mX] (X k) := fun k ↦
    (measurable_pi_apply k).comp (comap_measurable fun ω : Ω ↦ fun j : ℕ ↦ X j ω)
  have hW_mX : ∀ k, Measurable[mX] (W k) := fun k ↦
    (hW_pred k).measurable.mono (obsFiltration_le_comap X hXm k) le_rfl
  have heq : {ω | ∃ n : ℕ, μ ∉ eConfInterval X W α n ω} =
      ⋃ n : ℕ, {ω | ¬ eVarProcess X W μ n ω ≤ 1 / α} := by
    ext ω; simp [mem_eConfInterval_iff]
  rw [heq]
  refine MeasurableSet.iUnion fun n ↦ ?_
  have hev_mX : Measurable[mX] (eVarProcess X W μ n) := by
    have hdef : eVarProcess X W μ n = fun ω ↦
        (1 / 2 : ℝ) * max (∏ k ∈ range n, (1 + W k ω * (X k ω - μ)))
          (∏ k ∈ range n, (1 - W k ω * (X k ω - μ))) :=
      funext fun ω ↦ eVarProcess_def X W μ n ω
    rw [hdef]
    refine Measurable.const_mul (Measurable.max ?_ ?_) _
    · exact Finset.measurable_prod _ fun k _ ↦
        measurable_const.add ((hW_mX k).mul ((hX_mX k).sub measurable_const))
    · exact Finset.measurable_prod _ fun k _ ↦
        measurable_const.sub ((hW_mX k).mul ((hX_mX k).sub measurable_const))
  exact (measurableSet_le hev_mX measurable_const).compl

private lemma typeIII_lt_eVarProcess_cases
    {X W_X Y W_Y : ℕ → Ω → ℝ} {w_X w_Y : ℕ → ℝ} {a_P b_P a_Q b_Q μ_X μ_Y Δ α : ℝ}
    {t₀ n m : ℕ} {ω : Ω}
    (ht₀ : 0 < t₀) (hn : t₀ ≤ n) (hm : t₀ ≤ m) (hΔ : 0 < Δ) (hα0 : 0 < α) (hα1 : α < 1)
    (hgap : μ_Y + Δ < μ_X)
    (hX : ∀ k ∈ range n, X k ω ∈ Icc a_P b_P)
    (hWX_pos : ∀ k ∈ range n, 0 < W_X k ω)
    (hWX_lt : ∀ k ∈ range n, W_X k ω * (b_P - a_P) < 1)
    (hY : ∀ k ∈ range m, Y k ω ∈ Icc a_Q b_Q)
    (hWY_pos : ∀ k ∈ range m, 0 < W_Y k ω)
    (hWY_lt : ∀ k ∈ range m, W_Y k ω * (b_Q - a_Q) < 1)
    (hwX_eq : ∀ t < t₀, W_X t ω = w_X t)
    (hwY_eq : ∀ t < t₀, W_Y t ω = w_Y t)
    (hμX : μ_X ∈ Icc a_P b_P) (hμY : μ_Y ∈ Icc a_Q b_Q)
    (hlt : intervalLt (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω)) :
    let S_X := ∑ t ∈ range t₀, w_X t / (1 + w_X t * (b_P - a_P))
    let S_Y := ∑ t ∈ range t₀, w_Y t / (1 + w_Y t * (b_Q - a_Q))
    1 / (α * Real.exp (-Δ * S_X)) ≤ eVarProcess X W_X μ_X n ω ∨
      1 / (α * Real.exp (-Δ * S_Y)) ≤ eVarProcess Y W_Y μ_Y m ω ∨
      (μ_X ∉ eConfInterval X W_X α n ω ∧ μ_Y ∉ eConfInterval Y W_Y α m ω) := by
  intro S_X S_Y
  have hn_pos : 0 < n := ht₀.trans_le hn
  have hm_pos : 0 < m := ht₀.trans_le hm
  rw [intervalLt_def] at hlt
  by_cases hY_in : μ_Y ∈ eConfInterval Y W_Y α m ω
  · left
    have hCY := eConfInterval_eq_Icc_ciLower_ciUpper hm_pos hα0 hα1 hY hWY_pos hWY_lt
    rw [hCY, Set.mem_Icc] at hY_in
    set uX := ciUpper (eConfInterval X W_X α n ω)
    have hμhatX := crossoverPoint_le_ciUpper_eConfInterval hn_pos hα0 hα1 hX hWX_pos hWX_lt
    have hlog := log_eVarProcess_sub_ge_of_ge_crossover hn_pos hX hWX_pos hWX_lt
      hμhatX (by linarith [hY_in.1]) hμX.2
    rw [eVarProcess_ciUpper_eq hn_pos hα0 hα1 hX hWX_pos hWX_lt] at hlog
    have hbaP : 0 ≤ b_P - a_P := sub_nonneg.mpr (hμX.1.trans hμX.2)
    have hsum_ge : S_X ≤ ∑ k ∈ range n, W_X k ω / (1 + W_X k ω * (b_P - a_P)) := by
      calc S_X = ∑ t ∈ range t₀, W_X t ω / (1 + W_X t ω * (b_P - a_P)) :=
            sum_congr rfl fun t ht ↦ by rw [hwX_eq t (mem_range.mp ht)]
        _ ≤ ∑ k ∈ range n, W_X k ω / (1 + W_X k ω * (b_P - a_P)) :=
            sum_le_sum_of_subset_of_nonneg (range_mono hn) fun k hk _ ↦
              div_nonneg (hWX_pos k hk).le (by have := (hWX_pos k hk).le; positivity)
    have hSX_nn : 0 ≤ S_X := sum_nonneg fun t ht ↦ by
      rw [← hwX_eq t (mem_range.mp ht)]
      have hk := range_mono hn ht
      exact div_nonneg (hWX_pos t hk).le (by have := (hWX_pos t hk).le; positivity)
    have hΔS : Δ * S_X ≤ (μ_X - uX) * ∑ k ∈ range n, W_X k ω / (1 + W_X k ω * (b_P - a_P)) :=
      mul_le_mul (by linarith [hY_in.1]) hsum_ge hSX_nn (by linarith [hY_in.1])
    have hpos_ev : 0 < eVarProcess X W_X μ_X n ω :=
      (eVarProcess_pos_of_mem_Icc hX (fun k hk ↦ (hWX_pos k hk).le) hWX_lt hμX).2.2
    have hexp := Real.exp_le_exp.mpr (show Real.log (1 / α) + Δ * S_X ≤
      Real.log (eVarProcess X W_X μ_X n ω) by linarith)
    rw [Real.exp_add, Real.exp_log (one_div_pos.mpr hα0), Real.exp_log hpos_ev] at hexp
    have heq_div : 1 / (α * Real.exp (-Δ * S_X)) = (1 / α) * Real.exp (Δ * S_X) := by
      rw [show -Δ * S_X = -(Δ * S_X) by ring, Real.exp_neg]
      field_simp [hα0.ne', (Real.exp_pos (Δ * S_X)).ne']
    rwa [heq_div]
  · by_cases hX_in : μ_X ∈ eConfInterval X W_X α n ω
    · right; left
      have hCX := eConfInterval_eq_Icc_ciLower_ciUpper hn_pos hα0 hα1 hX hWX_pos hWX_lt
      rw [hCX, Set.mem_Icc] at hX_in
      set lY := ciLower (eConfInterval Y W_Y α m ω)
      have hμhatY := ciLower_eConfInterval_le_crossoverPoint hm_pos hα0 hα1 hY hWY_pos hWY_lt
      have hlog := log_eVarProcess_sub_ge_of_le_crossover hm_pos hY hWY_pos hWY_lt
        hμY.1 (by linarith [hX_in.2]) hμhatY
      rw [eVarProcess_ciLower_eq hm_pos hα0 hα1 hY hWY_pos hWY_lt] at hlog
      have hbaQ : 0 ≤ b_Q - a_Q := sub_nonneg.mpr (hμY.1.trans hμY.2)
      have hsum_ge : S_Y ≤ ∑ k ∈ range m, W_Y k ω / (1 + W_Y k ω * (b_Q - a_Q)) := by
        calc S_Y = ∑ t ∈ range t₀, W_Y t ω / (1 + W_Y t ω * (b_Q - a_Q)) :=
              sum_congr rfl fun t ht ↦ by rw [hwY_eq t (mem_range.mp ht)]
          _ ≤ ∑ k ∈ range m, W_Y k ω / (1 + W_Y k ω * (b_Q - a_Q)) :=
              sum_le_sum_of_subset_of_nonneg (range_mono hm) fun k hk _ ↦
                div_nonneg (hWY_pos k hk).le (by have := (hWY_pos k hk).le; positivity)
      have hSY_nn : 0 ≤ S_Y := sum_nonneg fun t ht ↦ by
        rw [← hwY_eq t (mem_range.mp ht)]
        have hk := range_mono hm ht
        exact div_nonneg (hWY_pos t hk).le (by have := (hWY_pos t hk).le; positivity)
      have hΔS : Δ * S_Y ≤ (lY - μ_Y) * ∑ k ∈ range m, W_Y k ω / (1 + W_Y k ω * (b_Q - a_Q)) :=
        mul_le_mul (by linarith [hX_in.2]) hsum_ge hSY_nn (by linarith [hX_in.2])
      have hpos_ev : 0 < eVarProcess Y W_Y μ_Y m ω :=
        (eVarProcess_pos_of_mem_Icc hY (fun k hk ↦ (hWY_pos k hk).le) hWY_lt hμY).2.2
      have hexp := Real.exp_le_exp.mpr (show Real.log (1 / α) + Δ * S_Y ≤
        Real.log (eVarProcess Y W_Y μ_Y m ω) by linarith)
      rw [Real.exp_add, Real.exp_log (one_div_pos.mpr hα0), Real.exp_log hpos_ev] at hexp
      have heq_div : 1 / (α * Real.exp (-Δ * S_Y)) = (1 / α) * Real.exp (Δ * S_Y) := by
        rw [show -Δ * S_Y = -(Δ * S_Y) by ring, Real.exp_neg]
        field_simp [hα0.ne', (Real.exp_pos (Δ * S_Y)).ne']
      rwa [heq_div]
    · exact Or.inr (Or.inr ⟨hX_in, hY_in⟩)

/-- **Theorem 11 (`th:typeIII`, lower tail)**: when `μ_Y + Δ < μ_X` and weights `W_X, W_Y`
agree with deterministic sequences `w_X, w_Y` on `range t₀` (`0 < t₀`),
`P.real {ω | ∃ n ≥ t₀, ∃ m ≥ t₀, intervalLt (eConfInterval X W_X α n ω)`
`(eConfInterval Y W_Y α m ω)}` is at most
`α ^ 2 + α * (exp(-Δ * ∑_{t < t₀} w_Y t / ...) + exp(-Δ * ∑_{t < t₀} w_X t / ...))`. -/
theorem typeIII_error_lt_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X W_X Y W_Y : ℕ → Ω → ℝ} {w_X w_Y : ℕ → ℝ} {a_P b_P a_Q b_Q μ_X μ_Y Δ α : ℝ} {t₀ : ℕ}
    (ht₀ : 0 < t₀) (hΔ : 0 < Δ) (hα0 : 0 < α) (hα1 : α < 1)
    (hgap : μ_Y + Δ < μ_X)
    (hXm : ∀ k, StronglyMeasurable (X k)) (hX_indep : iIndepFun X P)
    (hX_int : ∀ k, Integrable (X k) P) (hX_mean : ∀ k, ∫ ω, X k ω ∂P = μ_X)
    (hX_bound : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Icc a_P b_P)
    (hWX_pred : ∀ k, StronglyMeasurable[obsFiltration X hXm k] (W_X k))
    (hWX_pos : ∀ k, ∀ᵐ ω ∂P, 0 < W_X k ω)
    (hWX_lt : ∀ k, ∀ᵐ ω ∂P, W_X k ω * (b_P - a_P) < 1)
    (hYm : ∀ k, StronglyMeasurable (Y k)) (hY_indep : iIndepFun Y P)
    (hY_int : ∀ k, Integrable (Y k) P) (hY_mean : ∀ k, ∫ ω, Y k ω ∂P = μ_Y)
    (hY_bound : ∀ k, ∀ᵐ ω ∂P, Y k ω ∈ Icc a_Q b_Q)
    (hWY_pred : ∀ k, StronglyMeasurable[obsFiltration Y hYm k] (W_Y k))
    (hWY_pos : ∀ k, ∀ᵐ ω ∂P, 0 < W_Y k ω)
    (hWY_lt : ∀ k, ∀ᵐ ω ∂P, W_Y k ω * (b_Q - a_Q) < 1)
    (hXY_indep : (fun ω k ↦ X k ω) ⟂ᵢ[P] (fun ω k ↦ Y k ω))
    (hwX_eq : ∀ t < t₀, ∀ ω, W_X t ω = w_X t)
    (hwY_eq : ∀ t < t₀, ∀ ω, W_Y t ω = w_Y t) :
    P.real {ω | ∃ n ≥ t₀, ∃ m ≥ t₀,
      intervalLt (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω)} ≤
      α ^ 2 + α *
        (Real.exp (-Δ * ∑ t ∈ range t₀, w_Y t / (1 + w_Y t * (b_Q - a_Q))) +
          Real.exp (-Δ * ∑ t ∈ range t₀, w_X t / (1 + w_X t * (b_P - a_P)))) := by
  have hμX_mem : μ_X ∈ Icc a_P b_P := ⟨
    by simpa [hX_mean 0] using integral_mono_ae (integrable_const a_P) (hX_int 0)
        (by filter_upwards [hX_bound 0] with ω hω using hω.1),
    by simpa [hX_mean 0] using integral_mono_ae (hX_int 0) (integrable_const b_P)
        (by filter_upwards [hX_bound 0] with ω hω using hω.2)⟩
  have hμY_mem : μ_Y ∈ Icc a_Q b_Q := ⟨
    by simpa [hY_mean 0] using integral_mono_ae (integrable_const a_Q) (hY_int 0)
        (by filter_upwards [hY_bound 0] with ω hω using hω.1),
    by simpa [hY_mean 0] using integral_mono_ae (hY_int 0) (integrable_const b_Q)
        (by filter_upwards [hY_bound 0] with ω hω using hω.2)⟩
  set S_X := ∑ t ∈ range t₀, w_X t / (1 + w_X t * (b_P - a_P))
  set S_Y := ∑ t ∈ range t₀, w_Y t / (1 + w_Y t * (b_Q - a_Q))
  set α_X := α * Real.exp (-Δ * S_X)
  set α_Y := α * Real.exp (-Δ * S_Y)
  let E₁ : Set Ω := {ω | ∃ n : ℕ, 1 / α_X ≤ eVarProcess X W_X μ_X n ω}
  let E₂ : Set Ω := {ω | ∃ m : ℕ, 1 / α_Y ≤ eVarProcess Y W_Y μ_Y m ω}
  let E₃X : Set Ω := {ω | ∃ n : ℕ, μ_X ∉ eConfInterval X W_X α n ω}
  let E₃Y : Set Ω := {ω | ∃ m : ℕ, μ_Y ∉ eConfInterval Y W_Y α m ω}
  have hae : ∀ᵐ ω ∂P,
      ω ∈ {ω | ∃ n ≥ t₀, ∃ m ≥ t₀,
        intervalLt (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω)} →
      ω ∈ E₁ ∪ (E₂ ∪ (E₃X ∩ E₃Y)) := by
    filter_upwards [ae_all_iff.2 hX_bound, ae_all_iff.2 hWX_pos, ae_all_iff.2 hWX_lt,
      ae_all_iff.2 hY_bound, ae_all_iff.2 hWY_pos, ae_all_iff.2 hWY_lt] with
      ω hXω hWX0 hWX1 hYω hWY0 hWY1 ⟨n, hn, m, hm, hlt⟩
    rcases typeIII_lt_eVarProcess_cases ht₀ hn hm hΔ hα0 hα1 hgap
      (fun k _ ↦ hXω k) (fun k _ ↦ hWX0 k) (fun k _ ↦ hWX1 k)
      (fun k _ ↦ hYω k) (fun k _ ↦ hWY0 k) (fun k _ ↦ hWY1 k)
      (fun t ht ↦ hwX_eq t ht ω) (fun t ht ↦ hwY_eq t ht ω) hμX_mem hμY_mem hlt with
      h1 | h2 | ⟨h3X, h3Y⟩
    · exact Or.inl ⟨n, h1⟩
    · exact Or.inr (Or.inl ⟨m, h2⟩)
    · exact Or.inr (Or.inr ⟨⟨n, h3X⟩, ⟨m, h3Y⟩⟩)
  have hE₁ : P.real E₁ ≤ α_X :=
    measureReal_exists_one_div_le_eVarProcess (mul_pos hα0 (Real.exp_pos _))
      hXm hX_indep hX_int hX_mean hX_bound hWX_pred
      (fun k ↦ by filter_upwards [hWX_pos k] with ω h using h.le) hWX_lt
  have hE₂ : P.real E₂ ≤ α_Y :=
    measureReal_exists_one_div_le_eVarProcess (mul_pos hα0 (Real.exp_pos _))
      hYm hY_indep hY_int hY_mean hY_bound hWY_pred
      (fun k ↦ by filter_upwards [hWY_pos k] with ω h using h.le) hWY_lt
  have hE₃X : P.real E₃X ≤ α :=
    measureReal_notMem_eConfInterval_le hα0 hXm hX_indep hX_int hX_mean hX_bound hWX_pred
      (fun k ↦ by filter_upwards [hWX_pos k] with ω h using h.le) hWX_lt
  have hE₃Y : P.real E₃Y ≤ α :=
    measureReal_notMem_eConfInterval_le hα0 hYm hY_indep hY_int hY_mean hY_bound hWY_pred
      (fun k ↦ by filter_upwards [hWY_pos k] with ω h using h.le) hWY_lt
  have hE₃ : P.real (E₃X ∩ E₃Y) ≤ α ^ 2 := by
    have hind_meas : P (E₃X ∩ E₃Y) = P E₃X * P E₃Y :=
      (ProbabilityTheory.Indep.indepSet_of_measurableSet hXY_indep
        (measurableSet_comap_exists_notMem_eConfInterval (α := α) (μ := μ_X) hXm hWX_pred)
        (measurableSet_comap_exists_notMem_eConfInterval (α := α) (μ := μ_Y) hYm hWY_pred)
        ).measure_inter_eq_mul
    rw [measureReal_def, hind_meas, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, sq]
    exact mul_le_mul hE₃X hE₃Y measureReal_nonneg hα0.le
  have h_union : P.real (E₁ ∪ (E₂ ∪ (E₃X ∩ E₃Y))) ≤ P.real E₁ + P.real E₂ + P.real (E₃X ∩ E₃Y) := by
    linarith [measureReal_union_le (μ := P) E₁ (E₂ ∪ (E₃X ∩ E₃Y)),
      measureReal_union_le (μ := P) E₂ (E₃X ∩ E₃Y)]
  have h_rhs : α_X + α_Y + α ^ 2 = α ^ 2 + α * (Real.exp (-Δ * S_Y) + Real.exp (-Δ * S_X)) := by
    dsimp [α_X, α_Y]; ring
  linarith [measureReal_le_of_ae_imp hae]

/-- **Theorem 11 (`th:typeIII`, upper tail)**: symmetric bound when `μ_X < μ_Y - Δ` for the
event `∃ n ≥ t₀, ∃ m ≥ t₀, intervalGt (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω)`. -/
theorem typeIII_error_gt_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X W_X Y W_Y : ℕ → Ω → ℝ} {w_X w_Y : ℕ → ℝ} {a_P b_P a_Q b_Q μ_X μ_Y Δ α : ℝ} {t₀ : ℕ}
    (ht₀ : 0 < t₀) (hΔ : 0 < Δ) (hα0 : 0 < α) (hα1 : α < 1)
    (hgap : μ_X < μ_Y - Δ)
    (hXm : ∀ k, StronglyMeasurable (X k)) (hX_indep : iIndepFun X P)
    (hX_int : ∀ k, Integrable (X k) P) (hX_mean : ∀ k, ∫ ω, X k ω ∂P = μ_X)
    (hX_bound : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Icc a_P b_P)
    (hWX_pred : ∀ k, StronglyMeasurable[obsFiltration X hXm k] (W_X k))
    (hWX_pos : ∀ k, ∀ᵐ ω ∂P, 0 < W_X k ω)
    (hWX_lt : ∀ k, ∀ᵐ ω ∂P, W_X k ω * (b_P - a_P) < 1)
    (hYm : ∀ k, StronglyMeasurable (Y k)) (hY_indep : iIndepFun Y P)
    (hY_int : ∀ k, Integrable (Y k) P) (hY_mean : ∀ k, ∫ ω, Y k ω ∂P = μ_Y)
    (hY_bound : ∀ k, ∀ᵐ ω ∂P, Y k ω ∈ Icc a_Q b_Q)
    (hWY_pred : ∀ k, StronglyMeasurable[obsFiltration Y hYm k] (W_Y k))
    (hWY_pos : ∀ k, ∀ᵐ ω ∂P, 0 < W_Y k ω)
    (hWY_lt : ∀ k, ∀ᵐ ω ∂P, W_Y k ω * (b_Q - a_Q) < 1)
    (hXY_indep : (fun ω k ↦ X k ω) ⟂ᵢ[P] (fun ω k ↦ Y k ω))
    (hwX_eq : ∀ t < t₀, ∀ ω, W_X t ω = w_X t)
    (hwY_eq : ∀ t < t₀, ∀ ω, W_Y t ω = w_Y t) :
    P.real {ω | ∃ n ≥ t₀, ∃ m ≥ t₀,
      intervalGt (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω)} ≤
      α ^ 2 + α *
        (Real.exp (-Δ * ∑ t ∈ range t₀, w_Y t / (1 + w_Y t * (b_Q - a_Q))) +
          Real.exp (-Δ * ∑ t ∈ range t₀, w_X t / (1 + w_X t * (b_P - a_P)))) := by
  have heq_set :
      {ω | ∃ n ≥ t₀, ∃ m ≥ t₀,
        intervalGt (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω)} =
      {ω | ∃ m ≥ t₀, ∃ n ≥ t₀,
        intervalLt (eConfInterval Y W_Y α m ω) (eConfInterval X W_X α n ω)} := by
    ext ω
    simp only [mem_ofPred_eq, intervalGt_def, intervalLt_def]
    exact ⟨fun ⟨n, hn, m, hm, h⟩ ↦ ⟨m, hm, n, hn, h⟩, fun ⟨m, hm, n, hn, h⟩ ↦ ⟨n, hn, m, hm, h⟩⟩
  rw [heq_set]
  have hsym := typeIII_error_lt_le ht₀ hΔ hα0 hα1 (by linarith : μ_X + Δ < μ_Y)
    hYm hY_indep hY_int hY_mean hY_bound hWY_pred hWY_pos hWY_lt
    hXm hX_indep hX_int hX_mean hX_bound hWX_pred hWX_pos hWX_lt
    hXY_indep.symm hwY_eq hwX_eq
  linarith [show α ^ 2 + α *
      (Real.exp (-Δ * ∑ t ∈ range t₀, w_X t / (1 + w_X t * (b_P - a_P))) +
        Real.exp (-Δ * ∑ t ∈ range t₀, w_Y t / (1 + w_Y t * (b_Q - a_Q)))) =
      α ^ 2 + α *
        (Real.exp (-Δ * ∑ t ∈ range t₀, w_Y t / (1 + w_Y t * (b_Q - a_Q))) +
          Real.exp (-Δ * ∑ t ∈ range t₀, w_X t / (1 + w_X t * (b_P - a_P)))) by ring]

end TypeIII

end Papers.arxiv_2503_03567

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liviu Aolaritei, Boubacar Bangoura, Saverio
   Bolognani, Nicolas Lanzetti, Florian Dörfler, "Hedging against Black Swans in Day-Ahead
   Energy Markets", arXiv:2510.14328 (v1), https://arxiv.org/abs/2510.14328, DOI:
   https://doi.org/10.1016/j.epsr.2026.113788. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14328.ConvexReformulation

/-!
# Finnish-Scale Calibration, Hedging, and Optimality Witnesses

End-to-end concrete verification witnesses on synthetic Finnish-scale wind and market data for the
nearest-neighbor calibration and `1`-Wasserstein LP reformulation (`arXiv:2510.14328v1`,
Sections 4.1, 4.3, and 4.4):

1. **Active nearest-neighbor calibration (`finnishCalibration_fin9_witness`)**: `α = 1/3, β = 2` on
   `Fin 9` selects `{0, 1, 2}` (`d_max = 2`), assigns strictly decreasing weights `4/5, 1/5, 0`, and
   satisfies the 4D-to-6D lifting pushforward identity `map_empiricalMarketMeasure4D_eq`.
2. **End-to-end calibrated 6D OT-DRO hedging witness (`finnishCalibratedDRO_witness`)**: exact
   worst-case expected profit at `n = 10` equals `410, 405, 400` across `ε ∈ {0.5, 1.0, 1.5}`,
   over-nominating `n = 20` incurs `≤ -23280`, and large radius `ε = 5000` activates nonzero box
   multipliers `γ₁, γ₂` to tighten the worst-case profit bound from `-49585` to `-30435`.
3. **Global optimal nomination & outer LP minimax witness
   (`finnishCalibratedDRO_optimal_nomination_witness`)**: jointly verifies `n⋆ = 10` is a global
   maximizer `IsMaxOn (droPrimalObj6D 1 S P₀ 1) Set.univ 10`, certifies `sSup = 405` and the outer
   LP infimum `-405` via `sSup_range_droPrimalObj6D_l1_eq_neg_sInf_lp`, extracts the optimal dual LP
   certificate via `isMaxOn_droPrimalObj6D_l1_iff`, and compares against perfect foresight `455` via
   `droPrimalObj6D_le_sum_g_mul_s`.

## Main declarations

- `Papers.arxiv_2510_14328.finnishCalibration_fin9_witness`,
  `Papers.arxiv_2510_14328.finnishCalibratedDRO_witness`,
  `Papers.arxiv_2510_14328.finnishCalibratedDRO_optimal_nomination_witness`.

## Source correspondence

Source: `arXiv:2510.14328v1` (*Hedging against Black Swans in Day-Ahead Energy Markets*):

- Nearest-neighbor calibration (`α = 1/3, β = 2`, `main.tex:272, 336`):
  `finnishCalibration_fin9_witness`.
- Calibrated radii `ε ∈ {0.5, 1.0, 1.5}` and polyhedral LP program (`main.tex:314, 367-400`):
  `finnishCalibratedDRO_witness`, `finnishCalibratedDRO_optimal_nomination_witness`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_14328

open Filter MeasureTheory Set
open scoped ENNReal Matrix

section Witnesses

private lemma sum_subtype_fin3_eq {I : Finset (Fin 3)} (hI : I = Finset.univ)
    (f : {i : Fin 3 // i ∈ I} → ℝ)
    (h0 : (0 : Fin 3) ∈ I) (h1 : (1 : Fin 3) ∈ I) (h2 : (2 : Fin 3) ∈ I) :
    ∑ i : {i : Fin 3 // i ∈ I}, f i = f ⟨0, h0⟩ + f ⟨1, h1⟩ + f ⟨2, h2⟩ := by
  subst hI
  calc
    ∑ i : {i : Fin 3 // i ∈ Finset.univ}, f i =
        ∑ i : Fin 3, f ⟨i, Finset.mem_univ i⟩ :=
      Fintype.sum_equiv (Equiv.subtypeUnivEquiv Finset.mem_univ) f
        (fun i : Fin 3 ↦ f ⟨i, Finset.mem_univ i⟩) (fun _ ↦ rfl)
    _ = f ⟨0, h0⟩ + f ⟨1, h1⟩ + f ⟨2, h2⟩ := Fin.sum_univ_three _

private lemma finnine_abs_forecast_le :
    let histForecast : Fin 9 → ℝ := ![12, 13, 14, 20, 22, 19, 18, 25, 30]
    (∀ i ∈ ({0, 1, 2} : Finset (Fin 9)), |12 - histForecast i| ≤ 2) ∧
      (∀ j : Fin 9, j ∉ ({0, 1, 2} : Finset (Fin 9)) → 6 ≤ |12 - histForecast j|) := by
  intro histForecast
  refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> norm_num [histForecast]
  · fin_cases j <;> simp_all [histForecast] <;> norm_num

private lemma finnine_rawWeight_eval (i : Fin 9) (hi : i ∈ ({0, 1, 2} : Finset (Fin 9))) :
    let histForecast : Fin 9 → ℝ := ![12, 13, 14, 20, 22, 19, 18, 25, 30]
    rawNeighborWeight histForecast 12 2 2 i =
      if i = 0 then (1 : ℝ) else if i = 1 then (1 / 4 : ℝ) else 0 := by
  intro histForecast
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> simp [rawNeighborWeight_def, histForecast] <;> norm_num

/-- **Active `α = 1/3, β = 2` nearest-neighbor calibration witness (`main.tex:272, 336`)**:
on `Fin 9` historical forecasts with current forecast `12`, `forecastNeighbors` selects `{0, 1, 2}`
(`d_max = 2`), assigns strictly decreasing weights `4/5, 1/5, 0`, satisfies weight monotonicity,
and realizes the exact 4D-to-6D pushforward identity `map_empiricalMarketMeasure4D_eq`. -/
theorem finnishCalibration_fin9_witness :
    let histForecast : Fin 9 → ℝ := ![12, 13, 14, 20, 22, 19, 18, 25, 30]
    let histOutcome : Fin 9 → MarketOutcome := fun i ↦ ⟨10 + i.val, 40, -10, 3000⟩
    let hα : (0 : ℝ) < 1 / 3 := by norm_num
    let I := forecastNeighbors histForecast 12 (1 / 3)
    ∃ (h0 : (0 : Fin 9) ∈ I) (h1 : (1 : Fin 9) ∈ I) (h2 : (2 : Fin 9) ∈ I),
      I = {0, 1, 2} ∧
      neighborWeight histForecast 12 hα 2 ⟨0, h0⟩ = (4 / 5 : ℝ) ∧
      neighborWeight histForecast 12 hα 2 ⟨1, h1⟩ = (1 / 5 : ℝ) ∧
      neighborWeight histForecast 12 hα 2 ⟨2, h2⟩ = (0 : ℝ) ∧
      neighborWeight histForecast 12 hα 2 ⟨2, h2⟩ ≤
        neighborWeight histForecast 12 hα 2 ⟨1, h1⟩ ∧
      neighborWeight histForecast 12 hα 2 ⟨1, h1⟩ ≤
        neighborWeight histForecast 12 hα 2 ⟨0, h0⟩ ∧
      (empiricalMarketMeasure4D 1 histForecast histOutcome 12 hα 2).map
          (fun v ↦ marketLiftLp 1 (MarketOutcome.ofLp 1 v)) =
        empiricalMarketMeasure6D 1 histForecast histOutcome 12 hα 2 := by
  intro histForecast histOutcome hα I
  have hcard3 : I.card = 3 := by
    have hc := card_forecastNeighbors histForecast 12 (by norm_num : (1 / 3 : ℝ) ≤ 1)
    rw [Fintype.card_fin, neighborCount_def] at hc
    have hceil : Nat.ceil ((1 / 3 : ℝ) * (9 : ℕ)) = 3 := by norm_num
    exact hc.trans hceil
  have hsub : I ⊆ {0, 1, 2} := by
    intro j hj
    by_contra hj_not
    have hnot : ¬ ({0, 1, 2} : Finset (Fin 9)) ⊆ I := by
      intro hsub_tri
      have hssub : ({0, 1, 2} : Finset (Fin 9)) ⊂ I := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub_tri, fun heq ↦ hj_not ?_⟩
        simpa [← heq] using hj
      have hlt := Finset.card_lt_card hssub
      simp [hcard3] at hlt
    obtain ⟨i, hi_tri, hi_not⟩ := Finset.not_subset.mp hnot
    have hsep := abs_forecast_le_of_mem_of_notMem histForecast 12 (1 / 3) hj hi_not
    have h2 : |12 - histForecast i| ≤ 2 := finnine_abs_forecast_le.1 i hi_tri
    have h6 : 6 ≤ |12 - histForecast j| := finnine_abs_forecast_le.2 j hj_not
    linarith
  have hI_eq : I = {0, 1, 2} :=
    Finset.eq_of_subset_of_card_le hsub (by simp [hcard3])
  have h0 : (0 : Fin 9) ∈ I := hI_eq ▸ by simp
  have h1 : (1 : Fin 9) ∈ I := hI_eq ▸ by simp
  have h2 : (2 : Fin 9) ∈ I := hI_eq ▸ by simp
  have hI_ne : I.Nonempty := ⟨0, h0⟩
  have hdmax : maxNeighborDist histForecast I hI_ne 12 = 2 := by
    rw [maxNeighborDist_def]
    refine le_antisymm (Finset.sup'_le hI_ne _ fun i hi ↦ ?_) ?_
    · rw [hI_eq] at hi
      exact finnine_abs_forecast_le.1 i hi
    · calc
        (2 : ℝ) = |12 - histForecast 2| := by norm_num [histForecast]
        _ ≤ I.sup' hI_ne (fun i ↦ |12 - histForecast i|) :=
              Finset.le_sup' (fun i ↦ |12 - histForecast i|) h2
  have hstrict : |12 - histForecast 0| < maxNeighborDist histForecast I hI_ne 12 := by
    rw [hdmax]
    norm_num [histForecast]
  have htot : ∑ j : I, rawNeighborWeight histForecast 12 (maxNeighborDist histForecast I hI_ne 12)
      2 j.1 = 5 / 4 := by
    rw [hdmax, Finset.sum_coe_sort I fun j ↦ rawNeighborWeight histForecast 12 2 2 j]
    have hcongr : ∑ j ∈ I, rawNeighborWeight histForecast 12 2 2 j =
        ∑ j ∈ ({0, 1, 2} : Finset (Fin 9)),
          (if j = 0 then (1 : ℝ) else if j = 1 then (1 / 4 : ℝ) else 0) := by
      rw [hI_eq]
      exact Finset.sum_congr rfl fun j hj ↦ finnine_rawWeight_eval j hj
    rw [hcongr]
    simp only [Finset.mem_insert, Fin.isValue, Fin.reduceEq, Finset.mem_singleton, or_self,
      not_false_eq_true, Finset.sum_insert, Fin.one_eq_zero_iff, ↓reduceIte, Finset.sum_singleton]
    norm_num
  have hw0 : neighborWeight histForecast 12 hα 2 ⟨0, h0⟩ = 4 / 5 := by
    rw [neighborWeight_eq_normalized histForecast 12 hα 2 h0 hstrict ⟨0, h0⟩, htot, hdmax,
      finnine_rawWeight_eval 0 (by simp)]
    norm_num
  have hw1 : neighborWeight histForecast 12 hα 2 ⟨1, h1⟩ = 1 / 5 := by
    rw [neighborWeight_eq_normalized histForecast 12 hα 2 h0 hstrict ⟨1, h1⟩, htot, hdmax,
      finnine_rawWeight_eval 1 (by simp)]
    norm_num
  have hw2 : neighborWeight histForecast 12 hα 2 ⟨2, h2⟩ = 0 := by
    rw [neighborWeight_eq_normalized histForecast 12 hα 2 h0 hstrict ⟨2, h2⟩, htot, hdmax,
      finnine_rawWeight_eval 2 (by simp)]
    norm_num
  have hanti21 : neighborWeight histForecast 12 hα 2 ⟨2, h2⟩ ≤
      neighborWeight histForecast 12 hα 2 ⟨1, h1⟩ :=
    neighborWeight_anti_dist histForecast 12 hα (by norm_num) (by norm_num [histForecast])
  have hanti10 : neighborWeight histForecast 12 hα 2 ⟨1, h1⟩ ≤
      neighborWeight histForecast 12 hα 2 ⟨0, h0⟩ :=
    neighborWeight_anti_dist histForecast 12 hα (by norm_num) (by norm_num [histForecast])
  exact ⟨h0, h1, h2, hI_eq, hw0, hw1, hw2, hanti21, hanti10,
    map_empiricalMarketMeasure4D_eq 1 histForecast histOutcome 12 hα 2⟩

private lemma finthree_bounds_lo_eq :
    let histOutcome : Fin 3 → MarketOutcome :=
      ![⟨10, 40, -10, 3000⟩, ⟨15, 45, 5, 100⟩, ⟨20, 50, 10, 150⟩]
    (calibratedBounds6D histOutcome).1 = ![8, 32, -12, 80, -120, 1200] := by
  intro histOutcome
  rw [calibratedBounds6D_def]
  ext c
  have hmin (k : Fin 3) (v : ℝ)
      (hk : marketLiftVec (histOutcome k) c = v)
      (hall : ∀ i : Fin 3, v ≤ marketLiftVec (histOutcome i) c) :
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ marketLiftVec (histOutcome i) c) = v :=
    le_antisymm (hk ▸ Finset.inf'_le (fun i ↦ marketLiftVec (histOutcome i) c) (Finset.mem_univ k))
      (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ hall i)
  dsimp only
  fin_cases c
  · rw [hmin 0 10 (by simp [histOutcome])
      (fun i ↦ by fin_cases i <;> norm_num [histOutcome])]
    norm_num [enlargeLower_of_nonneg]
  · rw [hmin 0 40 (by simp [histOutcome])
      (fun i ↦ by fin_cases i <;> norm_num [histOutcome])]
    norm_num [enlargeLower_of_nonneg]
  · rw [hmin 0 (-10) (by simp [histOutcome])
      (fun i ↦ by fin_cases i <;> norm_num [histOutcome])]
    norm_num [enlargeLower_of_neg]
  · rw [hmin 1 100 (by simp [histOutcome])
      (fun i ↦ by fin_cases i <;> norm_num [histOutcome])]
    norm_num [enlargeLower_of_nonneg]
  · rw [hmin 0 (-100) (by simp [histOutcome]; norm_num)
      (fun i ↦ by fin_cases i <;> norm_num [histOutcome])]
    norm_num [enlargeLower_of_neg]
  · rw [hmin 1 1500 (by simp [histOutcome]; norm_num)
      (fun i ↦ by fin_cases i <;> norm_num [histOutcome])]
    norm_num [enlargeLower_of_nonneg]

private lemma finthree_bounds_hi_eq :
    let histOutcome : Fin 3 → MarketOutcome :=
      ![⟨10, 40, -10, 3000⟩, ⟨15, 45, 5, 100⟩, ⟨20, 50, 10, 150⟩]
    (calibratedBounds6D histOutcome).2 = ![24, 60, 12, 3600, 240, 36000] := by
  intro histOutcome
  rw [calibratedBounds6D_def]
  ext c
  have hmax (k : Fin 3) (v : ℝ)
      (hk : marketLiftVec (histOutcome k) c = v)
      (hall : ∀ i : Fin 3, marketLiftVec (histOutcome i) c ≤ v) :
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ marketLiftVec (histOutcome i) c) = v :=
    le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ hall i)
      (hk ▸ Finset.le_sup' (fun i ↦ marketLiftVec (histOutcome i) c) (Finset.mem_univ k))
  dsimp only
  fin_cases c
  · rw [hmax 2 20 (by simp [histOutcome])
      (fun i ↦ by fin_cases i <;> norm_num [histOutcome])]
    norm_num [enlargeUpper_of_nonneg]
  · rw [hmax 2 50 (by simp [histOutcome])
      (fun i ↦ by fin_cases i <;> norm_num [histOutcome])]
    norm_num [enlargeUpper_of_nonneg]
  · rw [hmax 2 10 (by simp [histOutcome])
      (fun i ↦ by fin_cases i <;> norm_num [histOutcome])]
    norm_num [enlargeUpper_of_nonneg]
  · rw [hmax 0 3000 (by simp [histOutcome])
      (fun i ↦ by fin_cases i <;> norm_num [histOutcome])]
    norm_num [enlargeUpper_of_nonneg]
  · rw [hmax 2 200 (by simp [histOutcome]; norm_num)
      (fun i ↦ by fin_cases i <;> norm_num [histOutcome])]
    norm_num [enlargeUpper_of_nonneg]
  · rw [hmax 0 30000 (by simp [histOutcome]; norm_num)
      (fun i ↦ by fin_cases i <;> norm_num [histOutcome])]
    norm_num [enlargeUpper_of_nonneg]

private lemma finthree_neighbor_weights :
    let histForecast : Fin 3 → ℝ := ![12, 13, 14]
    let I := forecastNeighbors histForecast 12 1
    I = Finset.univ ∧
      ∀ (i : Fin 3) (hi : i ∈ I),
        neighborWeight histForecast 12 zero_lt_one 2 ⟨i, hi⟩ =
          if i = 0 then 4 / 5 else if i = 1 then 1 / 5 else 0 := by
  intro histForecast I
  have hI_univ : I = Finset.univ := by
    refine Finset.eq_univ_of_card I ?_
    rw [card_forecastNeighbors _ _ le_rfl, Fintype.card_fin, neighborCount_def]
    norm_num
  have h0 : (0 : Fin 3) ∈ I := hI_univ ▸ Finset.mem_univ 0
  have h2 : (2 : Fin 3) ∈ I := hI_univ ▸ Finset.mem_univ 2
  have hI_ne : I.Nonempty := ⟨0, h0⟩
  have hdmax : maxNeighborDist histForecast I hI_ne 12 = 2 := by
    rw [maxNeighborDist_def]
    refine le_antisymm (Finset.sup'_le hI_ne _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> norm_num [histForecast]
    · calc
        (2 : ℝ) = |12 - histForecast 2| := by norm_num [histForecast]
        _ ≤ I.sup' hI_ne (fun i ↦ |12 - histForecast i|) :=
              Finset.le_sup' (fun i ↦ |12 - histForecast i|) h2
  have hstrict : |12 - histForecast 0| < maxNeighborDist histForecast I hI_ne 12 := by
    rw [hdmax]
    norm_num [histForecast]
  have htot : ∑ j : {i : Fin 3 // i ∈ I},
      rawNeighborWeight histForecast 12 (maxNeighborDist histForecast I hI_ne 12) 2 j.1 =
        5 / 4 := by
    rw [hdmax, Finset.sum_coe_sort I fun j ↦ rawNeighborWeight histForecast 12 2 2 j, hI_univ,
      Fin.sum_univ_three]
    simp [rawNeighborWeight_def, histForecast]
    norm_num
  refine ⟨hI_univ, fun i hi ↦ ?_⟩
  rw [neighborWeight_eq_normalized histForecast 12 zero_lt_one 2 h0 hstrict ⟨i, hi⟩, htot, hdmax]
  fin_cases i <;> simp [rawNeighborWeight_def, histForecast] <;> norm_num

private lemma finthree_neighbor_setup :
    let histForecast : Fin 3 → ℝ := ![12, 13, 14]
    let I := forecastNeighbors histForecast 12 1
    I = Finset.univ ∧
      (∀ (i : Fin 3) (hi : i ∈ I),
        neighborWeight histForecast 12 zero_lt_one 2 ⟨i, hi⟩ =
          if i = 0 then 4 / 5 else if i = 1 then 1 / 5 else 0) ∧
      (0 : Fin 3) ∈ I ∧ (1 : Fin 3) ∈ I ∧ (2 : Fin 3) ∈ I := by
  rcases finthree_neighbor_weights with ⟨hI_univ, hw_val⟩
  exact ⟨hI_univ, hw_val, hI_univ ▸ Finset.mem_univ 0, hI_univ ▸ Finset.mem_univ 1,
    hI_univ ▸ Finset.mem_univ 2⟩

private lemma finthree_hasFiniteMoment_empirical6D :
    let histForecast : Fin 3 → ℝ := ![12, 13, 14]
    let histOutcome : Fin 3 → MarketOutcome :=
      ![⟨10, 40, -10, 3000⟩, ⟨15, 45, 5, 100⟩, ⟨20, 50, 10, 150⟩]
    TauCeti.HasFiniteMoment 1
      (empiricalMarketMeasure6D 1 histForecast histOutcome 12 zero_lt_one 2) := by
  intro histForecast histOutcome
  rw [empiricalMarketMeasure6D_def]
  have hw := isWeightVec_neighborWeight histForecast 12 zero_lt_one 2
  exact hw.hasFiniteMoment_finiteProbMeasure _ 1

private lemma finthree_lp_lower_small (ε : ℝ) (hε : 0 ≤ ε) :
    let histForecast : Fin 3 → ℝ := ![12, 13, 14]
    let histOutcome : Fin 3 → MarketOutcome :=
      ![⟨10, 40, -10, 3000⟩, ⟨15, 45, 5, 100⟩, ⟨20, 50, 10, 150⟩]
    let w := neighborWeight histForecast 12 zero_lt_one 2
    (∀ (i : Fin 3) (hi : i ∈ forecastNeighbors histForecast 12 1),
      w ⟨i, hi⟩ = if i = 0 then 4 / 5 else if i = 1 then 1 / 5 else 0) →
    415 - 10 * ε ≤ droPrimalObj6D 1
      (WithLp.toLp 1 '' calibratedSupport6D
        (calibratedBounds6D histOutcome).1 (calibratedBounds6D histOutcome).2)
      (empiricalMarketMeasure6D 1 histForecast histOutcome 12 zero_lt_one 2) ε 10 := by
  intro histForecast histOutcome w hw_val
  let I := {i : Fin 3 // i ∈ forecastNeighbors histForecast 12 1}
  dsimp only [w] at hw_val
  have hiff := calibratedEmpirical_le_droPrimalObj6D_l1_iff_lp
    histForecast histOutcome 12 zero_lt_one 2 hε 10 (415 - 10 * ε)
  dsimp only at hiff
  refine hiff.mpr ?_
  let s : I → ℝ := fun i ↦
    if i.1 = 0 then (-400 : ℝ) else if i.1 = 1 then -475 else -600
  refine ⟨10, s, 0, 0, by norm_num, ?_, fun i ↦ ?_⟩
  · obtain ⟨hI_univ, _, h0, h1, h2⟩ := finthree_neighbor_setup
    have hsum : ∑ i : I, neighborWeight histForecast 12 zero_lt_one 2 i * s i = -415 := by
      rw [sum_subtype_fin3_eq hI_univ
          (fun i ↦ neighborWeight histForecast 12 zero_lt_one 2 i * s i) h0 h1 h2,
        hw_val 0 h0, hw_val 1 h1, hw_val 2 h2]
      norm_num [s]
    linarith
  · refine ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, ?_, ?_, ?_, ?_⟩
    · simp only [Pi.zero_apply, zero_dotProduct, add_zero]
      rcases i with ⟨i, _⟩
      fin_cases i <;> simp [histOutcome, s, dotProduct, Fin.sum_univ_six] <;> norm_num
    · simp only [Pi.zero_apply, zero_dotProduct, add_zero]
      rcases i with ⟨i, _⟩
      fin_cases i <;> simp [histOutcome, s, dotProduct, Fin.sum_univ_six] <;> norm_num
    · intro r
      fin_cases r <;> simp; norm_num
    · intro r
      fin_cases r <;> simp; norm_num

private lemma finthree_perturbation_mem_ball (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 3 / 2) :
    let histForecast : Fin 3 → ℝ := ![12, 13, 14]
    let histOutcome : Fin 3 → MarketOutcome :=
      ![⟨10, 40, -10, 3000⟩, ⟨15, 45, 5, 100⟩, ⟨20, 50, 10, 150⟩]
    let targetVec : Fin 3 → Fin 6 → ℝ :=
      ![ ![10, 40, -10, 3000, -100, 30000],
         ![15, 45 - 5 * ε, 5, 100, 75, 1500],
         ![20, 50, 10, 150, 200, 3000] ]
    let target : {i : Fin 3 // i ∈ forecastNeighbors histForecast 12 1} →
        PiLp 1 (fun _ : Fin 6 ↦ ℝ) := fun i ↦ WithLp.toLp 1 (targetVec i.1)
    finiteProbMeasure target (neighborWeight histForecast 12 zero_lt_one 2) ∈
      ChanceConstrained.wassersteinAmbiguityBall 1
        (WithLp.toLp 1 '' calibratedSupport6D
          (calibratedBounds6D histOutcome).1 (calibratedBounds6D histOutcome).2)
        (empiricalMarketMeasure6D 1 histForecast histOutcome 12 zero_lt_one 2) ε := by
  intro histForecast histOutcome targetVec target
  let bounds := calibratedBounds6D histOutcome
  let S := WithLp.toLp 1 '' calibratedSupport6D bounds.1 bounds.2
  let P₀ := empiricalMarketMeasure6D 1 histForecast histOutcome 12 zero_lt_one 2
  let I := forecastNeighbors histForecast 12 1
  let w := neighborWeight histForecast 12 zero_lt_one 2
  obtain ⟨hI_univ, hw_val, h0, h1, h2⟩ := finthree_neighbor_setup
  have hw := isWeightVec_neighborWeight histForecast 12 zero_lt_one 2
  have hQ_supp_pt : ∀ i : {i : Fin 3 // i ∈ I}, target i ∈ S := fun i ↦ by
    refine ⟨targetVec i.1, ?_, rfl⟩
    rw [mem_calibratedSupport6D_iff, finthree_bounds_lo_eq, finthree_bounds_hi_eq]
    intro c
    rcases i with ⟨i, _⟩
    fin_cases i <;> fin_cases c <;> simp [targetVec] <;> constructor <;> linarith
  have hQ_supp : finiteProbMeasure target w Sᶜ = 0 := by
    rw [finiteProbMeasure_apply_of_measurableSingletonClass]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (hQ_supp_pt i))]
  have hQ_W : TauCeti.wassersteinEDist 1 (finiteProbMeasure target w) P₀ ≤ ENNReal.ofReal ε := by
    classical
    let src : {i : Fin 3 // i ∈ I} → PiLp 1 (fun _ : Fin 6 ↦ ℝ) :=
      fun i ↦ marketLiftLp 1 (histOutcome i.1)
    dsimp only [P₀]
    rw [empiricalMarketMeasure6D_def]
    have hdiag := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
      one_ne_zero ENNReal.one_ne_top target src (MeasureTheory.isDiscreteCoupling_diag hw.nonneg)
    simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hdiag
    have hdist : ∑ i : {i : Fin 3 // i ∈ I}, ∑ j : {i : Fin 3 // i ∈ I},
        ENNReal.ofReal (if i = j then w i else 0) * edist (target i) (src j) ≤
          ENNReal.ofReal ε := by
      have hcoll : ∑ i : {i : Fin 3 // i ∈ I}, ∑ j : {i : Fin 3 // i ∈ I},
            ENNReal.ofReal (if i = j then w i else 0) * edist (target i) (src j) =
          ∑ i : {i : Fin 3 // i ∈ I}, ENNReal.ofReal (w i) * edist (target i) (src i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [hji.symm]
        · intro hi_not
          exact (hi_not (Finset.mem_univ i)).elim
      rw [hcoll]
      have hterm : ∀ i : {i : Fin 3 // i ∈ I},
          ENNReal.ofReal (w i) * edist (target i) (src i) =
            ENNReal.ofReal (w i * dist (target i) (src i)) := fun i ↦ by
        rw [edist_dist, ENNReal.ofReal_mul (hw.nonneg i)]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (hw.nonneg i) dist_nonneg)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hd0 : dist (target ⟨0, h0⟩) (src ⟨0, h0⟩) = 0 := by
        rw [dist_eq_norm, ← WithLp.toLp_sub, PiLp.norm_eq_of_L1, Fin.sum_univ_six]
        simp [targetVec, histOutcome]
        norm_num
      have hd1 : dist (target ⟨1, h1⟩) (src ⟨1, h1⟩) = 5 * ε := by
        rw [dist_eq_norm, ← WithLp.toLp_sub, PiLp.norm_eq_of_L1, Fin.sum_univ_six]
        simp only [targetVec, histOutcome, Pi.sub_apply, Matrix.cons_val_one,
          Matrix.cons_val_zero, ofLp_marketLiftLp, Real.norm_eq_abs, marketLiftVec_zero,
          marketLiftVec_one, marketLiftVec_two, marketLiftVec_three, marketLiftVec_four,
          marketLiftVec_five, Fin.isValue]
        norm_num
        exact hε0
      have hd2 : dist (target ⟨2, h2⟩) (src ⟨2, h2⟩) = 0 := by
        rw [dist_eq_norm, ← WithLp.toLp_sub, PiLp.norm_eq_of_L1, Fin.sum_univ_six]
        simp [targetVec, histOutcome]
        norm_num
      rw [sum_subtype_fin3_eq hI_univ (fun i ↦ w i * dist (target i) (src i)) h0 h1 h2,
        hd0, hd1, hd2]
      dsimp only [w]
      rw [hw_val 1 h1]
      norm_num
      linarith
    exact hdiag.trans hdist
  exact ⟨isProbabilityMeasure_finiteProbMeasure target hw, hQ_supp, hQ_W⟩

private lemma finthree_dro_eq_of_radius (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 3 / 2) :
    let histForecast : Fin 3 → ℝ := ![12, 13, 14]
    let histOutcome : Fin 3 → MarketOutcome :=
      ![⟨10, 40, -10, 3000⟩, ⟨15, 45, 5, 100⟩, ⟨20, 50, 10, 150⟩]
    droPrimalObj6D 1
      (WithLp.toLp 1 '' calibratedSupport6D
        (calibratedBounds6D histOutcome).1 (calibratedBounds6D histOutcome).2)
      (empiricalMarketMeasure6D 1 histForecast histOutcome 12 zero_lt_one 2) ε 10 =
        415 - 10 * ε := by
  intro histForecast histOutcome
  let bounds := calibratedBounds6D histOutcome
  let S := WithLp.toLp 1 '' calibratedSupport6D bounds.1 bounds.2
  let P₀ := empiricalMarketMeasure6D 1 histForecast histOutcome 12 zero_lt_one 2
  let I := forecastNeighbors histForecast 12 1
  let w := neighborWeight histForecast 12 zero_lt_one 2
  obtain ⟨hI_univ, hw_val, h0, h1, h2⟩ := finthree_neighbor_setup
  have hge : 415 - 10 * ε ≤ droPrimalObj6D 1 S P₀ ε 10 :=
    finthree_lp_lower_small ε hε0 hw_val
  have hw := isWeightVec_neighborWeight histForecast 12 zero_lt_one 2
  have hP₀m : TauCeti.HasFiniteMoment 1 P₀ := finthree_hasFiniteMoment_empirical6D
  have : IsProbabilityMeasure P₀ := isProbabilityMeasure_finiteProbMeasure _ hw
  let targetVec : Fin 3 → Fin 6 → ℝ :=
    ![ ![10, 40, -10, 3000, -100, 30000],
       ![15, 45 - 5 * ε, 5, 100, 75, 1500],
       ![20, 50, 10, 150, 200, 3000] ]
  let target : {i : Fin 3 // i ∈ I} → PiLp 1 (fun _ : Fin 6 ↦ ℝ) :=
    fun i ↦ WithLp.toLp 1 (targetVec i.1)
  let Q := finiteProbMeasure target w
  have hQ_mem : Q ∈ ChanceConstrained.wassersteinAmbiguityBall 1 S P₀ ε :=
    finthree_perturbation_mem_ball ε hε0 hε1
  have hQ_int : ∫ v, liftedProfit 10 (WithLp.ofLp v) ∂Q = 415 - 10 * ε := by
    rw [integral_finiteProbMeasure target hw.nonneg]
    simp_rw [smul_eq_mul]
    have hp0 : liftedProfit 10 (targetVec 0) = 400 := by
      simp [targetVec, liftedProfit_eq_neg_max, dotProduct, Fin.sum_univ_six]; norm_num
    have hp1 : liftedProfit 10 (targetVec 1) = 475 - 50 * ε := by
      have hd1 : nominationLossVec₁ 10 ⬝ᵥ targetVec 1 = 50 * ε - 950 := by
        simp [targetVec, dotProduct, Fin.sum_univ_six]; ring
      have hd2 : nominationLossVec₂ 10 ⬝ᵥ targetVec 1 = 50 * ε - 475 := by
        simp [targetVec, dotProduct, Fin.sum_univ_six]; ring
      rw [liftedProfit_eq_neg_max, hd1, hd2, max_eq_right] <;> linarith
    have hp2 : liftedProfit 10 (targetVec 2) = 600 := by
      simp [targetVec, liftedProfit_eq_neg_max, dotProduct, Fin.sum_univ_six]; norm_num
    rw [sum_subtype_fin3_eq hI_univ (fun i ↦ w i * liftedProfit 10 (WithLp.ofLp (target i)))
      h0 h1 h2]
    change w ⟨0, h0⟩ * liftedProfit 10 (targetVec 0) +
        w ⟨1, h1⟩ * liftedProfit 10 (targetVec 1) +
        w ⟨2, h2⟩ * liftedProfit 10 (targetVec 2) = _
    rw [hp0, hp1, hp2]
    dsimp only [w]
    rw [hw_val 0 h0, hw_val 1 h1, hw_val 2 h2]
    norm_num
    ring
  have hle : droPrimalObj6D 1 S P₀ ε 10 ≤ 415 - 10 * ε := by
    rw [droPrimalObj6D_def, ← hQ_int]
    exact csInf_le (bddBelow_integral_liftedProfit S P₀ hP₀m ε 10) ⟨Q, hQ_mem, rfl⟩
  exact le_antisymm hle hge

/-- **End-to-end calibrated Finnish-scale 6D OT-DRO witness (`main.tex:272, 314, 370-400`)**:
on a 3-scenario Finnish market dataset (`g ∈ {10, 15, 20}`, spike `r^+ = 3000` at scenario `0`),
nearest-neighbor weights `(4/5, 1/5, 0)` and the 20%-enlarged support `calibratedSupport6D` satisfy:
1. Exact worst-case expected profit across all three paper radii `ε ∈ {0.5, 1.0, 1.5}` at `n = 10`
   equals `410, 405, 400`, strictly decreasing in `ε`.
2. Over-nominating `n = 20` at `ε = 1` incurs worst-case expected profit `≤ -23280 < 405`.
3. At `ε = 5000`, nonzero polyhedral box dual multipliers `γ₁, γ₂ ≠ 0` reduce `lam` from `10` to
   `5` and tighten the worst-case profit lower bound from unconstrained `-49585` to `-30435`. -/
theorem finnishCalibratedDRO_witness :
    let histForecast : Fin 3 → ℝ := ![12, 13, 14]
    let histOutcome : Fin 3 → MarketOutcome :=
      ![⟨10, 40, -10, 3000⟩, ⟨15, 45, 5, 100⟩, ⟨20, 50, 10, 150⟩]
    let bounds := calibratedBounds6D histOutcome
    let S := WithLp.toLp 1 '' calibratedSupport6D bounds.1 bounds.2
    let P₀ := empiricalMarketMeasure6D 1 histForecast histOutcome 12 zero_lt_one 2
    droPrimalObj6D 1 S P₀ (1 / 2) 10 = 410 ∧
      droPrimalObj6D 1 S P₀ 1 10 = 405 ∧
      droPrimalObj6D 1 S P₀ (3 / 2) 10 = 400 ∧
      droPrimalObj6D 1 S P₀ (3 / 2) 10 < droPrimalObj6D 1 S P₀ 1 10 ∧
      droPrimalObj6D 1 S P₀ 1 10 < droPrimalObj6D 1 S P₀ (1 / 2) 10 ∧
      droPrimalObj6D 1 S P₀ 1 20 ≤ -23280 ∧
      -30435 ≤ droPrimalObj6D 1 S P₀ 5000 10 := by
  intro histForecast histOutcome bounds S P₀
  let I := forecastNeighbors histForecast 12 1
  obtain ⟨hI_univ, hw_val, h0, h1, h2⟩ := finthree_neighbor_setup
  have hhalf : droPrimalObj6D 1 S P₀ (1 / 2) 10 = 410 := by
    simpa [bounds, S, P₀] using
      (finthree_dro_eq_of_radius (1 / 2) (by norm_num) (by norm_num)).trans (by norm_num)
  have hone : droPrimalObj6D 1 S P₀ 1 10 = 405 := by
    simpa [bounds, S, P₀] using
      (finthree_dro_eq_of_radius 1 (by norm_num) (by norm_num)).trans (by norm_num)
  have hthreehalf : droPrimalObj6D 1 S P₀ (3 / 2) 10 = 400 := by
    simpa [bounds, S, P₀] using
      (finthree_dro_eq_of_radius (3 / 2) (by norm_num) (by norm_num)).trans (by norm_num)
  have hw := isWeightVec_neighborWeight histForecast 12 zero_lt_one 2
  have hP₀m : TauCeti.HasFiniteMoment 1 P₀ := finthree_hasFiniteMoment_empirical6D
  have : IsProbabilityMeasure P₀ := isProbabilityMeasure_finiteProbMeasure _ hw
  have hP₀_supp : P₀ Sᶜ = 0 := by
    change empiricalMarketMeasure6D 1 histForecast histOutcome 12 zero_lt_one 2 Sᶜ = 0
    rw [empiricalMarketMeasure6D_def, finiteProbMeasure_apply_of_measurableSingletonClass]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hmem_pt : marketLiftLp 1 (histOutcome i.1) ∈ S :=
      ⟨marketLiftVec (histOutcome i.1), marketLiftVec_mem_calibratedSupport6D histOutcome i.1, rfl⟩
    simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem_pt)]
  have hcrash : droPrimalObj6D 1 S P₀ 1 20 ≤ -23280 := by
    have hP₀_mem : P₀ ∈ ChanceConstrained.wassersteinAmbiguityBall 1 S P₀ 1 :=
      ChanceConstrained.self_mem_wassersteinAmbiguityBall 1 S P₀ 1 hP₀_supp
    have hint : ∫ v, liftedProfit 20 (WithLp.ofLp v) ∂P₀ = -23280 := by
      change ∫ v, liftedProfit 20 (WithLp.ofLp v) ∂
        empiricalMarketMeasure6D 1 histForecast histOutcome 12 zero_lt_one 2 = -23280
      rw [empiricalMarketMeasure6D_def, integral_finiteProbMeasure _ hw.nonneg]
      simp_rw [smul_eq_mul, ofLp_marketLiftLp]
      have hl0 : liftedProfit 20 (marketLiftVec (histOutcome 0)) = -29200 := by
        rw [liftedProfit_marketLiftVec_eq 20 (by norm_num [histOutcome])]
        simp [histOutcome, dayAheadProfit_apply]; norm_num
      have hl1 : liftedProfit 20 (marketLiftVec (histOutcome 1)) = 400 := by
        rw [liftedProfit_marketLiftVec_eq 20 (by norm_num [histOutcome])]
        simp [histOutcome, dayAheadProfit_apply]; norm_num
      have hl2 : liftedProfit 20 (marketLiftVec (histOutcome 2)) = 1000 := by
        rw [liftedProfit_marketLiftVec_eq 20 (by norm_num [histOutcome])]
        simp [histOutcome, dayAheadProfit_apply]; norm_num
      rw [sum_subtype_fin3_eq hI_univ
        (fun i ↦ neighborWeight histForecast 12 zero_lt_one 2 i *
          liftedProfit 20 (marketLiftVec (histOutcome i.1))) h0 h1 h2,
        hw_val 0 h0, hw_val 1 h1, hw_val 2 h2, hl0, hl1, hl2]
      norm_num
    rw [droPrimalObj6D_def, ← hint]
    exact csInf_le (bddBelow_integral_liftedProfit S P₀ hP₀m 1 20) ⟨P₀, hP₀_mem, rfl⟩
  have hbox_dual : -30435 ≤ droPrimalObj6D 1 S P₀ 5000 10 := by
    have hiff := calibratedEmpirical_le_droPrimalObj6D_l1_iff_lp
      histForecast histOutcome 12 zero_lt_one 2 (ε := 5000) (by norm_num) 10 (-30435)
    dsimp only at hiff
    refine hiff.mpr ?_
    let s : {i : Fin 3 // i ∈ I} → ℝ := fun i ↦
      if i.1 = 0 then (2640 : ℝ) else if i.1 = 1 then 16615 else 15340
    let γ₁ : {i : Fin 3 // i ∈ I} → Fin 12 → ℝ :=
      fun _ r ↦ if r = 3 ∨ r = 7 then (5 : ℝ) else 0
    let γ₂ : {i : Fin 3 // i ∈ I} → Fin 12 → ℝ :=
      fun _ r ↦ if r = 2 ∨ r = 7 then (5 : ℝ) else 0
    refine ⟨5, s, γ₁, γ₂, by norm_num, ?_, fun i ↦ ?_⟩
    · have hsum : ∑ i : {i : Fin 3 // i ∈ I},
          neighborWeight histForecast 12 zero_lt_one 2 i * s i = 5435 := by
        rw [sum_subtype_fin3_eq hI_univ
          (fun i ↦ neighborWeight histForecast 12 zero_lt_one 2 i * s i) h0 h1 h2,
          hw_val 0 h0, hw_val 1 h1, hw_val 2 h2]
        norm_num [s]
      linarith
    · refine ⟨fun r ↦ ?_, fun r ↦ ?_, ?_, ?_, ?_, ?_⟩
      · fin_cases r <;> norm_num [γ₁]
      · fin_cases r <;> norm_num [γ₂]
      · rw [calibratedBoxRhs_sub_mulVec_dotProduct, finthree_bounds_lo_eq, finthree_bounds_hi_eq,
          Fin.sum_univ_six]
        rcases i with ⟨i, _⟩
        fin_cases i <;>
          simp [histOutcome, γ₁, s, dotProduct, Fin.sum_univ_six] <;> norm_num
      · rw [calibratedBoxRhs_sub_mulVec_dotProduct, finthree_bounds_lo_eq, finthree_bounds_hi_eq,
          Fin.sum_univ_six]
        rcases i with ⟨i, _⟩
        fin_cases i <;>
          simp [histOutcome, γ₂, s, dotProduct, Fin.sum_univ_six] <;> norm_num
      · intro r
        rw [Pi.sub_apply, calibratedBoxMatrix_transpose_mulVec]
        fin_cases r <;> simp [γ₁] <;> norm_num
      · intro r
        rw [Pi.sub_apply, calibratedBoxMatrix_transpose_mulVec]
        fin_cases r <;> simp [γ₂] <;> norm_num
  refine ⟨hhalf, hone, hthreehalf, by linarith, by linarith, hcrash, hbox_dual⟩

/-- **Joint global optimal nomination & outer minimax witness (`main.tex:369, 394`)**:
on the same 3-scenario Finnish market dataset at `ε = 1` (standing price ordering `r^- < s < r^+`),
`nStar = 10` globally maximizes `droPrimalObj6D 1 S P₀ 1` over `Set.univ` with optimal value `405`
strictly below the perfect-foresight benchmark `455`, saturates the outer LP minimax infimum
`-sInf {lpObj} = 405`, and satisfies the dual LP optimality characterization
`isMaxOn_droPrimalObj6D_l1_iff`. -/
theorem finnishCalibratedDRO_optimal_nomination_witness :
    let histForecast : Fin 3 → ℝ := ![12, 13, 14]
    let histOutcome : Fin 3 → MarketOutcome :=
      ![⟨10, 40, -10, 3000⟩, ⟨15, 45, 5, 100⟩, ⟨20, 50, 10, 150⟩]
    let bounds := calibratedBounds6D histOutcome
    let S := WithLp.toLp 1 '' calibratedSupport6D bounds.1 bounds.2
    let P₀ := empiricalMarketMeasure6D 1 histForecast histOutcome 12 zero_lt_one 2
    let I := {i : Fin 3 // i ∈ forecastNeighbors histForecast 12 1}
    let w := neighborWeight histForecast 12 zero_lt_one 2
    let ξHat : I → Fin 6 → ℝ := fun i ↦ marketLiftVec (histOutcome i.1)
    let lpObj : ℝ → ℝ → (I → ℝ) → ℝ := fun _ lam s ↦ lam * 1 + ∑ i : I, w i * s i
    let LPFeas : Set ℝ := {val : ℝ | ∃ n ∈ (Set.univ : Set ℝ),
      ∃ (lam : ℝ) (s : I → ℝ) (γ₁ γ₂ : I → Fin 12 → ℝ),
        0 ≤ lam ∧
        val = lpObj n lam s ∧
        ∀ i : I,
          0 ≤ γ₁ i ∧
          0 ≤ γ₂ i ∧
          nominationLossVec₁ n ⬝ᵥ ξHat i +
            γ₁ i ⬝ᵥ (calibratedBoxRhs bounds.1 bounds.2 - calibratedBoxMatrix *ᵥ ξHat i) ≤ s i ∧
          nominationLossVec₂ n ⬝ᵥ ξHat i +
            γ₂ i ⬝ᵥ (calibratedBoxRhs bounds.1 bounds.2 - calibratedBoxMatrix *ᵥ ξHat i) ≤ s i ∧
          (∀ r : Fin 6, -lam ≤ (calibratedBoxMatrixᵀ *ᵥ γ₁ i - nominationLossVec₁ n) r ∧
            (calibratedBoxMatrixᵀ *ᵥ γ₁ i - nominationLossVec₁ n) r ≤ lam) ∧
          (∀ r : Fin 6, -lam ≤ (calibratedBoxMatrixᵀ *ᵥ γ₂ i - nominationLossVec₂ n) r ∧
            (calibratedBoxMatrixᵀ *ᵥ γ₂ i - nominationLossVec₂ n) r ≤ lam)}
    IsMaxOn (droPrimalObj6D 1 S P₀ 1) Set.univ 10 ∧
      sSup (Set.range (droPrimalObj6D 1 S P₀ 1)) = 405 ∧
      sInf {val : ℝ | ∃ (n : ℝ) (lam : ℝ) (s : I → ℝ) (γ₁ γ₂ : I → Fin 12 → ℝ),
        0 ≤ lam ∧
        val = lpObj n lam s ∧
        ∀ i : I,
          0 ≤ γ₁ i ∧
          0 ≤ γ₂ i ∧
          nominationLossVec₁ n ⬝ᵥ ξHat i +
            γ₁ i ⬝ᵥ (calibratedBoxRhs bounds.1 bounds.2 - calibratedBoxMatrix *ᵥ ξHat i) ≤ s i ∧
          nominationLossVec₂ n ⬝ᵥ ξHat i +
            γ₂ i ⬝ᵥ (calibratedBoxRhs bounds.1 bounds.2 - calibratedBoxMatrix *ᵥ ξHat i) ≤ s i ∧
          (∀ r : Fin 6, -lam ≤ (calibratedBoxMatrixᵀ *ᵥ γ₁ i - nominationLossVec₁ n) r ∧
            (calibratedBoxMatrixᵀ *ᵥ γ₁ i - nominationLossVec₁ n) r ≤ lam) ∧
          (∀ r : Fin 6, -lam ≤ (calibratedBoxMatrixᵀ *ᵥ γ₂ i - nominationLossVec₂ n) r ∧
            (calibratedBoxMatrixᵀ *ᵥ γ₂ i - nominationLossVec₂ n) r ≤ lam)} = -405 ∧
      droPrimalObj6D 1 S P₀ 1 10 ≤ ∑ i : I, w i * ((histOutcome i.1).g * (histOutcome i.1).s) ∧
      ∑ i : I, w i * ((histOutcome i.1).g * (histOutcome i.1).s) = 455 ∧
      ∃ (lam : ℝ) (s : I → ℝ) (γ₁ γ₂ : I → Fin 12 → ℝ),
        0 ≤ lam ∧
        (∀ i : I,
          0 ≤ γ₁ i ∧
          0 ≤ γ₂ i ∧
          nominationLossVec₁ 10 ⬝ᵥ ξHat i +
            γ₁ i ⬝ᵥ (calibratedBoxRhs bounds.1 bounds.2 - calibratedBoxMatrix *ᵥ ξHat i) ≤ s i ∧
          nominationLossVec₂ 10 ⬝ᵥ ξHat i +
            γ₂ i ⬝ᵥ (calibratedBoxRhs bounds.1 bounds.2 - calibratedBoxMatrix *ᵥ ξHat i) ≤ s i ∧
          (∀ r : Fin 6, -lam ≤ (calibratedBoxMatrixᵀ *ᵥ γ₁ i - nominationLossVec₁ 10) r ∧
            (calibratedBoxMatrixᵀ *ᵥ γ₁ i - nominationLossVec₁ 10) r ≤ lam) ∧
          (∀ r : Fin 6, -lam ≤ (calibratedBoxMatrixᵀ *ᵥ γ₂ i - nominationLossVec₂ 10) r ∧
            (calibratedBoxMatrixᵀ *ᵥ γ₂ i - nominationLossVec₂ 10) r ≤ lam)) ∧
        IsLeast LPFeas (lpObj 10 lam s) := by
  intro histForecast histOutcome bounds S P₀ I w ξHat lpObj LPFeas
  obtain ⟨hI_univ, hw_val, h0, h1, h2⟩ := finthree_neighbor_setup
  have hw := isWeightVec_neighborWeight histForecast 12 zero_lt_one 2
  have hP₀m : TauCeti.HasFiniteMoment 1 P₀ := finthree_hasFiniteMoment_empirical6D
  have : IsProbabilityMeasure P₀ := isProbabilityMeasure_finiteProbMeasure _ hw
  have hone : droPrimalObj6D 1 S P₀ 1 10 = 405 := finnishCalibratedDRO_witness.2.1
  let targetVec : Fin 3 → Fin 6 → ℝ :=
    ![ ![10, 40, -10, 3000, -100, 30000],
       ![15, 40, 5, 100, 75, 1500],
       ![20, 50, 10, 150, 200, 3000] ]
  let target : I → PiLp 1 (fun _ : Fin 6 ↦ ℝ) := fun i ↦ WithLp.toLp 1 (targetVec i.1)
  let Q := finiteProbMeasure target w
  have hQ_mem : Q ∈ ChanceConstrained.wassersteinAmbiguityBall 1 S P₀ 1 := by
    have hmem := finthree_perturbation_mem_ball 1 zero_le_one (by norm_num)
    dsimp only at hmem
    have h40 : (45 : ℝ) - 5 * 1 = 40 := by norm_num
    rw [h40] at hmem
    exact hmem
  have hmax : IsMaxOn (droPrimalObj6D 1 S P₀ 1) Set.univ 10 := by
    intro n _
    have hint : ∫ v, liftedProfit n (WithLp.ofLp v) ∂Q ≤ 405 := by
      rw [integral_finiteProbMeasure target hw.nonneg]
      simp_rw [smul_eq_mul]
      rw [sum_subtype_fin3_eq hI_univ (fun i ↦ w i * liftedProfit n (WithLp.ofLp (target i)))
        h0 h1 h2]
      have hdot0a : nominationLossVec₁ n ⬝ᵥ targetVec 0 = 2960 * n - 30000 := by
        simp [targetVec, dotProduct, Fin.sum_univ_six]; ring
      have hdot0b : nominationLossVec₂ n ⬝ᵥ targetVec 0 = -50 * n + 100 := by
        simp [targetVec, dotProduct, Fin.sum_univ_six]; ring
      have hdot1b : nominationLossVec₂ n ⬝ᵥ targetVec 1 = -35 * n - 75 := by
        simp [targetVec, dotProduct, Fin.sum_univ_six]; ring
      have hp0_le_a : liftedProfit n (WithLp.ofLp (target ⟨0, h0⟩)) ≤ 30000 - 2960 * n := by
        change liftedProfit n (targetVec 0) ≤ _
        rw [liftedProfit_eq_neg_max, hdot0a]
        have := le_max_left (2960 * n - 30000) (nominationLossVec₂ n ⬝ᵥ targetVec 0)
        linarith
      have hp0_le_b : liftedProfit n (WithLp.ofLp (target ⟨0, h0⟩)) ≤ 50 * n - 100 := by
        change liftedProfit n (targetVec 0) ≤ _
        rw [liftedProfit_eq_neg_max, hdot0b]
        have := le_max_right (nominationLossVec₁ n ⬝ᵥ targetVec 0) (-50 * n + 100)
        linarith
      have hp1_le_b : liftedProfit n (WithLp.ofLp (target ⟨1, h1⟩)) ≤ 35 * n + 75 := by
        change liftedProfit n (targetVec 1) ≤ _
        rw [liftedProfit_eq_neg_max, hdot1b]
        have := le_max_right (nominationLossVec₁ n ⬝ᵥ targetVec 1) (-35 * n - 75)
        linarith
      have hw0' : w ⟨0, h0⟩ = 4 / 5 := by dsimp only [w]; rw [hw_val 0 h0]; norm_num
      have hw1' : w ⟨1, h1⟩ = 1 / 5 := by dsimp only [w]; rw [hw_val 1 h1]; norm_num
      have hw2' : w ⟨2, h2⟩ = 0 := by dsimp only [w]; rw [hw_val 2 h2]; norm_num
      rw [hw0', hw1', hw2']
      rcases le_total n 10 with hn10 | hn10
      · linarith
      · linarith
    have hle_Q : droPrimalObj6D 1 S P₀ 1 n ≤ ∫ v, liftedProfit n (WithLp.ofLp v) ∂Q := by
      rw [droPrimalObj6D_def]
      exact csInf_le (bddBelow_integral_liftedProfit S P₀ hP₀m 1 n) ⟨Q, hQ_mem, rfl⟩
    exact (hle_Q.trans hint).trans_eq hone.symm
  have hξ : ∀ i : I, ξHat i ∈
      Matrix.matrixPolyhedron calibratedBoxMatrix (calibratedBoxRhs bounds.1 bounds.2) :=
    fun i ↦ by
      rw [← calibratedSupport6D_def bounds.1 bounds.2]
      exact marketLiftVec_mem_calibratedSupport6D histOutcome i.1
  have hord : ∀ i : I, ξHat i 2 ≤ ξHat i 1 ∧ ξHat i 1 ≤ ξHat i 3 := fun i ↦ by
    rcases i with ⟨i, _⟩
    fin_cases i <;> simp [ξHat, histOutcome] <;> norm_num
  have hsSup : sSup (Set.range (droPrimalObj6D 1 S P₀ 1)) = 405 := by
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
    · rintro _ ⟨n, rfl⟩
      exact (hmax (Set.mem_univ n)).trans_eq hone
    · have hξ_S : ∀ i : I, WithLp.toLp 1 (ξHat i) ∈ S := fun i ↦
        ⟨ξHat i, marketLiftVec_mem_calibratedSupport6D histOutcome i.1, rfl⟩
      have hbdd : BddAbove (Set.range (droPrimalObj6D 1 S P₀ 1)) :=
        bddAbove_range_droPrimalObj6D hξ_S hord hw 1
      exact hone ▸ le_csSup hbdd (Set.mem_range_self 10)
  have hinf_lp : sInf {val : ℝ | ∃ (n : ℝ) (lam : ℝ) (s : I → ℝ) (γ₁ γ₂ : I → Fin 12 → ℝ),
      0 ≤ lam ∧
      val = lpObj n lam s ∧
      ∀ i : I,
        0 ≤ γ₁ i ∧
        0 ≤ γ₂ i ∧
        nominationLossVec₁ n ⬝ᵥ ξHat i +
          γ₁ i ⬝ᵥ (calibratedBoxRhs bounds.1 bounds.2 - calibratedBoxMatrix *ᵥ ξHat i) ≤ s i ∧
        nominationLossVec₂ n ⬝ᵥ ξHat i +
          γ₂ i ⬝ᵥ (calibratedBoxRhs bounds.1 bounds.2 - calibratedBoxMatrix *ᵥ ξHat i) ≤ s i ∧
        (∀ r : Fin 6, -lam ≤ (calibratedBoxMatrixᵀ *ᵥ γ₁ i - nominationLossVec₁ n) r ∧
          (calibratedBoxMatrixᵀ *ᵥ γ₁ i - nominationLossVec₁ n) r ≤ lam) ∧
        (∀ r : Fin 6, -lam ≤ (calibratedBoxMatrixᵀ *ᵥ γ₂ i - nominationLossVec₂ n) r ∧
          (calibratedBoxMatrixᵀ *ᵥ γ₂ i - nominationLossVec₂ n) r ≤ lam)} = -405 := by
    have hminimax :=
      sSup_range_droPrimalObj6D_l1_eq_neg_sInf_lp hξ hord hw zero_le_one
    change sSup (Set.range (droPrimalObj6D 1 S P₀ 1)) = -sInf _ at hminimax
    rw [hsSup] at hminimax
    dsimp only [lpObj, w]
    linarith
  have hhx : ∀ i : I, marketLiftLp 1 (histOutcome i.1) ∈ S := fun i ↦
    ⟨ξHat i, marketLiftVec_mem_calibratedSupport6D histOutcome i.1, rfl⟩
  have hhord : ∀ i : I, (histOutcome i.1).rMinus ≤ (histOutcome i.1).s ∧
      (histOutcome i.1).s ≤ (histOutcome i.1).rPlus := fun i ↦ by
    rcases i with ⟨i, _⟩
    fin_cases i <;> simp [histOutcome] <;> norm_num
  have hpf_le : droPrimalObj6D 1 S P₀ 1 10 ≤
      ∑ i : I, w i * ((histOutcome i.1).g * (histOutcome i.1).s) := by
    simpa [P₀, empiricalMarketMeasure6D_def] using
      droPrimalObj6D_le_sum_g_mul_s hhx hhord hw 1 10
  have hpf_eq : ∑ i : I, w i * ((histOutcome i.1).g * (histOutcome i.1).s) = 455 := by
    rw [sum_subtype_fin3_eq hI_univ
      (fun i ↦ w i * ((histOutcome i.1).g * (histOutcome i.1).s)) h0 h1 h2]
    dsimp only [w]
    rw [hw_val 0 h0, hw_val 1 h1, hw_val 2 h2]
    norm_num [histOutcome]
  have hopt_iff : ∃ (lam : ℝ) (s : I → ℝ) (γ₁ γ₂ : I → Fin 12 → ℝ),
      0 ≤ lam ∧
      (∀ i : I,
        0 ≤ γ₁ i ∧
        0 ≤ γ₂ i ∧
        nominationLossVec₁ 10 ⬝ᵥ ξHat i +
          γ₁ i ⬝ᵥ (calibratedBoxRhs bounds.1 bounds.2 - calibratedBoxMatrix *ᵥ ξHat i) ≤ s i ∧
        nominationLossVec₂ 10 ⬝ᵥ ξHat i +
          γ₂ i ⬝ᵥ (calibratedBoxRhs bounds.1 bounds.2 - calibratedBoxMatrix *ᵥ ξHat i) ≤ s i ∧
        (∀ r : Fin 6, -lam ≤ (calibratedBoxMatrixᵀ *ᵥ γ₁ i - nominationLossVec₁ 10) r ∧
          (calibratedBoxMatrixᵀ *ᵥ γ₁ i - nominationLossVec₁ 10) r ≤ lam) ∧
        (∀ r : Fin 6, -lam ≤ (calibratedBoxMatrixᵀ *ᵥ γ₂ i - nominationLossVec₂ 10) r ∧
          (calibratedBoxMatrixᵀ *ᵥ γ₂ i - nominationLossVec₂ 10) r ≤ lam)) ∧
      IsLeast LPFeas (lpObj 10 lam s) := by
    have hiff :=
      isMaxOn_droPrimalObj6D_l1_iff hξ hw zero_le_one (Set.univ : Set ℝ) (Set.mem_univ (10 : ℝ))
    dsimp only at hiff
    exact hiff.mp hmax
  exact ⟨hmax, hsSup, hinf_lp, hpf_le, hpf_eq, hopt_iff⟩

end Witnesses

end Papers.arxiv_2510_14328

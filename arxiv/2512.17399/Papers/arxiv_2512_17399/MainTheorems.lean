module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Marionnet, "Minimizing numerical
   radius of weighted cyclic matrices under permutation of the weights", arXiv:2512.17399,
   https://arxiv.org/abs/2512.17399, DOI: https://doi.org/10.1016/j.laa.2026.02.007. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2512_17399.Criteria

/-!
# Main Theorems: Classification of Numerical-Radius Minimizers for $n = 6$

Formalization of the main classification theorems (Theorems 3.1 and 3.2) of Simon Marionnet,
*Minimizing numerical radius of weighted cyclic matrices under permutation of the weights*
(`arXiv:2512.17399`, DOI `10.1016/j.laa.2026.02.007`), proved under standard Lean axioms:

* Elimination of five family minimizers (`numericalRadius_p45236_lt_p46325`,
  `numericalRadius_p45236_lt_p46235`, `numericalRadius_p36245_lt_p36254`,
  `numericalRadius_p45236_lt_p35246`, `numericalRadius_p45236_lt_p36245`), yielding the inclusion
  $\mathcal{M}_6 \subseteq \mathrm{finalFive}$ (`thm_il_en_reste_5`, `thm_il_en_reste_5_quot`).
* Five rational weight witnesses (`witness53426`, `witness45326`, `witness54326`, `witness54236`,
  `witness45236`), showing that every permutation in `finalFive` uniquely minimizes the numerical
  radius on its witness (`forall_numericalRadius_le_of_finalFive`).
* Exact characterization $\mathcal{M}_6 = \mathrm{finalFive}$ (`thm_final`, `thm_final_quot`) and
  cardinality $|\mathcal{M}_6| = 5 > 1$ (`ncard_minimizingReps_six`, `ncard_minimizingQuot_six`,
  `card_minimizingReps_six_gt_one`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2512_17399

/-! ### Private algebraic and localization helpers -/

private lemma validWeights_sq_lt {a : Fin 6 → ℝ} (ha : IsValidWeights a) {i j : Fin 6}
    (hij : i < j) : a i ^ 2 < a j ^ 2 := by
  have ⟨hnn, hsm⟩ := isValidWeights_iff.mp ha
  have hlt : a i < a j := hsm hij
  have h0 : 0 ≤ a i := hnn i
  nlinarith

private lemma validWeights_sq_le {a : Fin 6 → ℝ} (ha : IsValidWeights a) {i j : Fin 6}
    (hij : i ≤ j) : a i ^ 2 ≤ a j ^ 2 := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (validWeights_sq_lt ha hlt).le

private lemma minAdjSum_p45236 {a : Fin 6 → ℝ} (ha : IsValidWeights a) :
    minAdjSum a p45236 = min (a 0 + a 3) (a 1 + a 2) := by
  have hm := (isValidWeights_iff.mp ha).2.monotone
  have h01 : a 0 ≤ a 1 := hm (by decide)
  have h12 : a 1 ≤ a 2 := hm (by decide)
  have h23 : a 2 ≤ a 3 := hm (by decide)
  have h34 : a 3 ≤ a 4 := hm (by decide)
  have h45 : a 4 ≤ a 5 := hm (by decide)
  apply le_antisymm
  · refine le_min ?_ ?_
    · simpa [p45236_apply] using minAdjSum_le a p45236 0
    · simpa [p45236_apply] using minAdjSum_le a p45236 3
  · rw [le_minAdjSum_iff]
    have hp0 : p45236 0 = 0 := by simp [p45236_apply]
    have hp1 : p45236 1 = 3 := by simp [p45236_apply]
    have hp2 : p45236 2 = 4 := by simp [p45236_apply]
    have hp3 : p45236 3 = 1 := by simp [p45236_apply]
    have hp4 : p45236 4 = 2 := by simp [p45236_apply]
    have hp5 : p45236 5 = 5 := by simp [p45236_apply]
    intro i
    rw [min_le_iff]
    fin_cases i
    · left; change a 0 + a 3 ≤ a (p45236 0) + a (p45236 1); rw [hp0, hp1]
    · right; change a 1 + a 2 ≤ a (p45236 1) + a (p45236 2); rw [hp1, hp2]; linarith
    · right; change a 1 + a 2 ≤ a (p45236 2) + a (p45236 3); rw [hp2, hp3]; linarith
    · right; change a 1 + a 2 ≤ a (p45236 3) + a (p45236 4); rw [hp3, hp4]
    · right; change a 1 + a 2 ≤ a (p45236 4) + a (p45236 5); rw [hp4, hp5]; linarith
    · left; change a 0 + a 3 ≤ a (p45236 5) + a (p45236 0); rw [hp5, hp0]; linarith

private lemma minAdjSum_p36245 {a : Fin 6 → ℝ} (ha : IsValidWeights a) :
    minAdjSum a p36245 = a 0 + a 2 := by
  have hm := (isValidWeights_iff.mp ha).2.monotone
  have h01 : a 0 ≤ a 1 := hm (by decide)
  have h12 : a 1 ≤ a 2 := hm (by decide)
  have h23 : a 2 ≤ a 3 := hm (by decide)
  have h34 : a 3 ≤ a 4 := hm (by decide)
  have h45 : a 4 ≤ a 5 := hm (by decide)
  apply le_antisymm
  · simpa [p36245_apply] using minAdjSum_le a p36245 0
  · rw [le_minAdjSum_iff]
    have hp0 : p36245 0 = 0 := by simp [p36245_apply]
    have hp1 : p36245 1 = 2 := by simp [p36245_apply]
    have hp2 : p36245 2 = 5 := by simp [p36245_apply]
    have hp3 : p36245 3 = 1 := by simp [p36245_apply]
    have hp4 : p36245 4 = 3 := by simp [p36245_apply]
    have hp5 : p36245 5 = 4 := by simp [p36245_apply]
    intro i
    fin_cases i
    · change a 0 + a 2 ≤ a (p36245 0) + a (p36245 1); rw [hp0, hp1]
    · change a 0 + a 2 ≤ a (p36245 1) + a (p36245 2); rw [hp1, hp2]; linarith
    · change a 0 + a 2 ≤ a (p36245 2) + a (p36245 3); rw [hp2, hp3]; linarith
    · change a 0 + a 2 ≤ a (p36245 3) + a (p36245 4); rw [hp3, hp4]; linarith
    · change a 0 + a 2 ≤ a (p36245 4) + a (p36245 5); rw [hp4, hp5]; linarith
    · change a 0 + a 2 ≤ a (p36245 5) + a (p36245 0); rw [hp5, hp0]; linarith

private lemma discriminantDelta_p45236_ge {a : Fin 6 → ℝ} (ha : IsValidWeights a) :
    (a 1 ^ 2 + a 4 ^ 2) ^ 2 ≤ discriminantDelta a p45236 := by
  have hrem := lemma_id_remar a p45236
  have hΔ : discriminantDelta a p45236 =
      (∑ i : Fin 6, a i ^ 4) + 2 * adjSqSum a p45236 - nonAdjSqSum a p45236 := by
    rw [discriminantDelta_def]
    linarith
  have h01 := validWeights_sq_le ha (show (0 : Fin 6) ≤ 1 by decide)
  have h12 := validWeights_sq_le ha (show (1 : Fin 6) ≤ 2 by decide)
  have h23 := validWeights_sq_le ha (show (2 : Fin 6) ≤ 3 by decide)
  have h34 := validWeights_sq_le ha (show (3 : Fin 6) ≤ 4 by decide)
  have h45 := validWeights_sq_le ha (show (4 : Fin 6) ≤ 5 by decide)
  have hs0 : 0 ≤ a 0 ^ 2 := sq_nonneg _
  have hs1 : 0 ≤ a 1 ^ 2 := sq_nonneg _
  have hs2 : 0 ≤ a 2 ^ 2 := sq_nonneg _
  have hs3 : 0 ≤ a 3 ^ 2 := sq_nonneg _
  have hs4 : 0 ≤ a 4 ^ 2 := sq_nonneg _
  have hs5 : 0 ≤ a 5 ^ 2 := sq_nonneg _
  have h1 : a 0 ^ 2 * a 4 ^ 2 ≤ a 5 ^ 2 * a 0 ^ 2 := by nlinarith
  have h2 : a 0 ^ 2 * a 1 ^ 2 ≤ a 0 ^ 2 * a 3 ^ 2 := by nlinarith
  have h3 : a 0 ^ 2 * a 2 ^ 2 ≤ a 0 ^ 2 * a 3 ^ 2 := by nlinarith
  have h4 : a 3 ^ 2 * a 1 ^ 2 ≤ a 3 ^ 2 * a 4 ^ 2 := by nlinarith
  have h5 : a 4 ^ 2 * a 2 ^ 2 ≤ a 2 ^ 2 * a 5 ^ 2 := by nlinarith
  have h6 : a 1 ^ 2 * a 5 ^ 2 ≤ a 2 ^ 2 * a 5 ^ 2 := by nlinarith
  have hid :
      discriminantDelta a p45236 - (a 1 ^ 2 + a 4 ^ 2) ^ 2 =
        a 0 ^ 4 + a 2 ^ 4 / 2 + (a 5 ^ 4 - a 4 ^ 4) / 2 + 2 * a 1 ^ 2 * a 2 ^ 2 +
          a 5 ^ 2 * a 0 ^ 2 + (a 5 ^ 2 * a 0 ^ 2 - a 0 ^ 2 * a 4 ^ 2) +
          (a 0 ^ 2 * a 3 ^ 2 - a 0 ^ 2 * a 1 ^ 2) + (a 0 ^ 2 * a 3 ^ 2 - a 0 ^ 2 * a 2 ^ 2) +
          (a 3 ^ 2 * a 4 ^ 2 - a 3 ^ 2 * a 1 ^ 2) + (a 2 ^ 2 * a 5 ^ 2 - a 4 ^ 2 * a 2 ^ 2) +
          (a 2 ^ 2 * a 5 ^ 2 - a 1 ^ 2 * a 5 ^ 2) +
          (a 5 ^ 2 - a 3 ^ 2 - a 4 ^ 2) ^ 2 / 2 + (a 3 ^ 2 - a 2 ^ 2) ^ 2 / 2 := by
    rw [hΔ]
    simp only [Fin.sum_univ_six, adjSqSum_def, nonAdjSqSum_def, p45236_apply]
    norm_num
    ring
  have hpos :
      0 ≤ a 0 ^ 4 + a 2 ^ 4 / 2 + (a 5 ^ 4 - a 4 ^ 4) / 2 + 2 * a 1 ^ 2 * a 2 ^ 2 +
        a 5 ^ 2 * a 0 ^ 2 + (a 5 ^ 2 * a 0 ^ 2 - a 0 ^ 2 * a 4 ^ 2) +
        (a 0 ^ 2 * a 3 ^ 2 - a 0 ^ 2 * a 1 ^ 2) + (a 0 ^ 2 * a 3 ^ 2 - a 0 ^ 2 * a 2 ^ 2) +
        (a 3 ^ 2 * a 4 ^ 2 - a 3 ^ 2 * a 1 ^ 2) + (a 2 ^ 2 * a 5 ^ 2 - a 4 ^ 2 * a 2 ^ 2) +
        (a 2 ^ 2 * a 5 ^ 2 - a 1 ^ 2 * a 5 ^ 2) +
        (a 5 ^ 2 - a 3 ^ 2 - a 4 ^ 2) ^ 2 / 2 + (a 3 ^ 2 - a 2 ^ 2) ^ 2 / 2 := by
    have hnn := (isValidWeights_iff.mp ha).1
    have h9 : 0 ≤ a 0 ^ 4 := pow_nonneg (hnn 0) 4
    have h10 : 0 ≤ a 2 ^ 4 := pow_nonneg (hnn 2) 4
    have h11 : 0 ≤ a 5 ^ 4 - a 4 ^ 4 := by nlinarith
    have h12' : 0 ≤ a 1 ^ 2 * a 2 ^ 2 := mul_nonneg hs1 hs2
    have h13 : 0 ≤ a 5 ^ 2 * a 0 ^ 2 := mul_nonneg hs5 hs0
    have h14 : 0 ≤ (a 5 ^ 2 - a 3 ^ 2 - a 4 ^ 2) ^ 2 := sq_nonneg _
    have h15 : 0 ≤ (a 3 ^ 2 - a 2 ^ 2) ^ 2 := sq_nonneg _
    linarith
  linarith

private lemma sqrt_discriminantDelta_p45236_ge {a : Fin 6 → ℝ} (ha : IsValidWeights a) :
    a 1 ^ 2 + a 4 ^ 2 ≤ Real.sqrt (discriminantDelta a p45236) := by
  have hnn : 0 ≤ a 1 ^ 2 + a 4 ^ 2 := by positivity
  calc a 1 ^ 2 + a 4 ^ 2 = Real.sqrt ((a 1 ^ 2 + a 4 ^ 2) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt (discriminantDelta a p45236) :=
        Real.sqrt_le_sqrt (discriminantDelta_p45236_ge ha)

/-! ### Elimination of five family minimizers -/

/-- Strict numerical-radius dominance `w(A_{p45236}) < w(A_{p46325})` for all valid weights. -/
theorem numericalRadius_p45236_lt_p46325 {a : Fin 6 → ℝ} (ha : IsValidWeights a) :
    (weightedCyclicMatrixC a p45236).numericalRadius <
      (weightedCyclicMatrixC a p46325).numericalRadius := by
  have hα_eq : alphaDiff a p45236 p46325 = (a 0 ^ 2 - a 3 ^ 2) * (a 4 ^ 2 - a 5 ^ 2) := by
    simp only [alphaDiff_def, nonAdjSqSum_def, p45236_apply, p46325_apply]
    norm_num
    ring
  have hβ_eq : betaDiff a p45236 p46325 =
      (a 3 ^ 2 - a 0 ^ 2) * (a 4 ^ 2 * a 2 ^ 2 - a 1 ^ 2 * a 5 ^ 2) := by
    simp only [betaDiff_def, evenOddProdSqSum_def, p45236_apply, p46325_apply]
    norm_num
    ring
  have h03 : a 0 ^ 2 < a 3 ^ 2 := validWeights_sq_lt ha (by decide)
  have h12 : a 1 ^ 2 < a 2 ^ 2 := validWeights_sq_lt ha (by decide)
  have h45 : a 4 ^ 2 < a 5 ^ 2 := validWeights_sq_lt ha (by decide)
  have hα : 0 < alphaDiff a p45236 p46325 := by
    rw [hα_eq]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr h03) (sub_neg.mpr h45)
  have hgap : ∀ x : ℝ, a 1 ^ 2 < x ^ 2 →
      0 < (a 3 ^ 2 - a 0 ^ 2) * ((a 5 ^ 2 - a 4 ^ 2) * (x ^ 2 - a 1 ^ 2) +
        a 4 ^ 2 * (a 2 ^ 2 - a 1 ^ 2)) := by
    intro x hx
    have ht1 : 0 < (a 5 ^ 2 - a 4 ^ 2) * (x ^ 2 - a 1 ^ 2) :=
      mul_pos (sub_pos.mpr h45) (sub_pos.mpr hx)
    have ht2 : 0 ≤ a 4 ^ 2 * (a 2 ^ 2 - a 1 ^ 2) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h12.le)
    exact mul_pos (sub_pos.mpr h03) (by linarith)
  have hγ : -betaDiff a p45236 p46325 / alphaDiff a p45236 p46325 < minAdjSum a p45236 ^ 2 := by
    rw [div_lt_iff₀ hα]
    have hmin := minAdjSum_p45236 ha
    have h_or : minAdjSum a p45236 = a 0 + a 3 ∨ minAdjSum a p45236 = a 1 + a 2 := by
      rw [hmin]
      exact min_choice (a 0 + a 3) (a 1 + a 2)
    have hnn := (isValidWeights_iff.mp ha).1
    have hsm := (isValidWeights_iff.mp ha).2
    rcases h_or with heq | heq
    · have hlt1 : a 1 < a 0 + a 3 := by linarith [hnn 0, hsm (show (1 : Fin 6) < 3 by decide)]
      have hsq1 : a 1 ^ 2 < (a 0 + a 3) ^ 2 := by nlinarith [hnn 1, hnn 0, hnn 3]
      have hid : minAdjSum a p45236 ^ 2 * alphaDiff a p45236 p46325 + betaDiff a p45236 p46325 =
          (a 3 ^ 2 - a 0 ^ 2) * ((a 5 ^ 2 - a 4 ^ 2) * ((a 0 + a 3) ^ 2 - a 1 ^ 2) +
            a 4 ^ 2 * (a 2 ^ 2 - a 1 ^ 2)) := by
        rw [heq, hα_eq, hβ_eq]
        ring
      linarith [hgap (a 0 + a 3) hsq1]
    · have hlt1 : a 1 < a 1 + a 2 := by linarith [ha.pos_of_ne_zero (by decide : (2 : Fin 6) ≠ 0)]
      have hsq1 : a 1 ^ 2 < (a 1 + a 2) ^ 2 := by nlinarith [hnn 1, hnn 2]
      have hid : minAdjSum a p45236 ^ 2 * alphaDiff a p45236 p46325 + betaDiff a p45236 p46325 =
          (a 3 ^ 2 - a 0 ^ 2) * ((a 5 ^ 2 - a 4 ^ 2) * ((a 1 + a 2) ^ 2 - a 1 ^ 2) +
            a 4 ^ 2 * (a 2 ^ 2 - a 1 ^ 2)) := by
        rw [heq, hα_eq, hβ_eq]
        ring
      linarith [hgap (a 1 + a 2) hsq1]
  exact prop_gershgo_alpha_pos ha hα hγ

/-- Strict numerical-radius dominance `w(A_{p45236}) < w(A_{p46235})` for all valid weights. -/
theorem numericalRadius_p45236_lt_p46235 {a : Fin 6 → ℝ} (ha : IsValidWeights a) :
    (weightedCyclicMatrixC a p45236).numericalRadius <
      (weightedCyclicMatrixC a p46235).numericalRadius := by
  have hα_eq : alphaDiff a p45236 p46235 =
      (a 5 ^ 2 - a 4 ^ 2) * (a 3 ^ 2 + a 1 ^ 2 - a 2 ^ 2 - a 0 ^ 2) := by
    simp only [alphaDiff_def, nonAdjSqSum_def, p45236_apply, p46235_apply]
    norm_num
    ring
  have hβ_eq : betaDiff a p45236 p46235 =
      (a 5 ^ 2 - a 4 ^ 2) * (a 0 ^ 2 * a 2 ^ 2 - a 1 ^ 2 * a 3 ^ 2) := by
    simp only [betaDiff_def, evenOddProdSqSum_def, p45236_apply, p46235_apply]
    norm_num
    ring
  have h01 : a 0 ^ 2 < a 1 ^ 2 := validWeights_sq_lt ha (by decide)
  have h23 : a 2 ^ 2 < a 3 ^ 2 := validWeights_sq_lt ha (by decide)
  have h45 : a 4 ^ 2 < a 5 ^ 2 := validWeights_sq_lt ha (by decide)
  have hdiff_pos : 0 < a 3 ^ 2 + a 1 ^ 2 - a 2 ^ 2 - a 0 ^ 2 := by linarith
  have hα : 0 < alphaDiff a p45236 p46235 := by
    rw [hα_eq]
    exact mul_pos (sub_pos.mpr h45) hdiff_pos
  have hγ : -betaDiff a p45236 p46235 / alphaDiff a p45236 p46235 < minAdjSum a p45236 ^ 2 := by
    rw [div_lt_iff₀ hα]
    have h_or : minAdjSum a p45236 = a 0 + a 3 ∨ minAdjSum a p45236 = a 1 + a 2 := by
      rw [minAdjSum_p45236 ha]
      exact min_choice (a 0 + a 3) (a 1 + a 2)
    have hnn := (isValidWeights_iff.mp ha).1
    have h3pos : 0 < a 3 := ha.pos_of_ne_zero (by decide)
    have h1pos : 0 < a 1 := ha.pos_of_ne_zero (by decide)
    rcases h_or with heq | heq
    · have hid : minAdjSum a p45236 ^ 2 * alphaDiff a p45236 p46235 + betaDiff a p45236 p46235 =
          (a 5 ^ 2 - a 4 ^ 2) * (a 0 ^ 2 * (a 1 ^ 2 - a 0 ^ 2) + a 3 ^ 2 * (a 3 ^ 2 - a 2 ^ 2) +
            2 * a 0 * a 3 * (a 1 ^ 2 + a 3 ^ 2 - a 2 ^ 2 - a 0 ^ 2)) := by
        rw [heq, hα_eq, hβ_eq]
        ring
      have hterm1 : 0 ≤ a 0 ^ 2 * (a 1 ^ 2 - a 0 ^ 2) :=
        mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h01.le)
      have hterm2 : 0 < a 3 ^ 2 * (a 3 ^ 2 - a 2 ^ 2) :=
        mul_pos (sq_pos_of_pos h3pos) (sub_pos.mpr h23)
      have hterm3 : 0 ≤ 2 * a 0 * a 3 * (a 1 ^ 2 + a 3 ^ 2 - a 2 ^ 2 - a 0 ^ 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hnn 0)) (hnn 3)) (by linarith)
      have hprod : 0 < (a 5 ^ 2 - a 4 ^ 2) *
          (a 0 ^ 2 * (a 1 ^ 2 - a 0 ^ 2) + a 3 ^ 2 * (a 3 ^ 2 - a 2 ^ 2) +
            2 * a 0 * a 3 * (a 1 ^ 2 + a 3 ^ 2 - a 2 ^ 2 - a 0 ^ 2)) :=
        mul_pos (sub_pos.mpr h45) (by linarith)
      linarith
    · have hid : minAdjSum a p45236 ^ 2 * alphaDiff a p45236 p46235 + betaDiff a p45236 p46235 =
          (a 5 ^ 2 - a 4 ^ 2) * (a 1 ^ 2 * (a 1 ^ 2 - a 0 ^ 2) + a 2 ^ 2 * (a 3 ^ 2 - a 2 ^ 2) +
            2 * a 1 * a 2 * (a 1 ^ 2 + a 3 ^ 2 - a 2 ^ 2 - a 0 ^ 2)) := by
        rw [heq, hα_eq, hβ_eq]
        ring
      have hterm1 : 0 < a 1 ^ 2 * (a 1 ^ 2 - a 0 ^ 2) :=
        mul_pos (sq_pos_of_pos h1pos) (sub_pos.mpr h01)
      have hterm2 : 0 ≤ a 2 ^ 2 * (a 3 ^ 2 - a 2 ^ 2) :=
        mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h23.le)
      have hterm3 : 0 ≤ 2 * a 1 * a 2 * (a 1 ^ 2 + a 3 ^ 2 - a 2 ^ 2 - a 0 ^ 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hnn 1)) (hnn 2)) (by linarith)
      have hprod : 0 < (a 5 ^ 2 - a 4 ^ 2) *
          (a 1 ^ 2 * (a 1 ^ 2 - a 0 ^ 2) + a 2 ^ 2 * (a 3 ^ 2 - a 2 ^ 2) +
            2 * a 1 * a 2 * (a 1 ^ 2 + a 3 ^ 2 - a 2 ^ 2 - a 0 ^ 2)) :=
        mul_pos (sub_pos.mpr h45) (by linarith)
      linarith
  exact prop_gershgo_alpha_pos ha hα hγ

private lemma alphaDiff_p36245_p36254_eq (a : Fin 6 → ℝ) :
    alphaDiff a p36245 p36254 = (a 0 ^ 2 - a 1 ^ 2) * (a 3 ^ 2 - a 4 ^ 2) := by
  simp only [alphaDiff_def, nonAdjSqSum_def, p36245_apply, p36254_apply]
  norm_num
  ring

private lemma betaDiff_p36245_p36254_eq (a : Fin 6 → ℝ) :
    betaDiff a p36245 p36254 = (a 4 ^ 2 - a 3 ^ 2) * (a 0 ^ 2 * a 5 ^ 2 - a 2 ^ 2 * a 1 ^ 2) := by
  simp only [betaDiff_def, evenOddProdSqSum_def, p36245_apply, p36254_apply]
  norm_num
  ring

/-- Boundary equality: when `a 0 = 0`, the Gershgorin threshold `γ` for `(p36245, p36254)` equals
`minAdjSum a p36245 ^ 2`. -/
theorem gamma_p36245_p36254_eq_sq_of_zero {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    (ha0 : a 0 = 0) :
    -betaDiff a p36245 p36254 / alphaDiff a p36245 p36254 = minAdjSum a p36245 ^ 2 := by
  have h01 : a 0 ^ 2 < a 1 ^ 2 := validWeights_sq_lt ha (by decide)
  have h34 : a 3 ^ 2 < a 4 ^ 2 := validWeights_sq_lt ha (by decide)
  have hα : alphaDiff a p36245 p36254 ≠ 0 := by
    rw [alphaDiff_p36245_p36254_eq]
    exact mul_ne_zero (sub_ne_zero.mpr h01.ne) (sub_ne_zero.mpr h34.ne)
  rw [div_eq_iff hα, minAdjSum_p36245 ha, alphaDiff_p36245_p36254_eq, betaDiff_p36245_p36254_eq,
    ha0]
  ring

/-- Strict inequality: when `0 < a 0`, the Gershgorin threshold `γ` for `(p36245, p36254)` lies
strictly below `minAdjSum a p36245 ^ 2`. -/
theorem gamma_p36245_p36254_lt_sq_of_pos {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    (ha0 : 0 < a 0) :
    -betaDiff a p36245 p36254 / alphaDiff a p36245 p36254 < minAdjSum a p36245 ^ 2 := by
  have h01 : a 0 ^ 2 < a 1 ^ 2 := validWeights_sq_lt ha (by decide)
  have h25 : a 2 ^ 2 < a 5 ^ 2 := validWeights_sq_lt ha (by decide)
  have h34 : a 3 ^ 2 < a 4 ^ 2 := validWeights_sq_lt ha (by decide)
  have hα : 0 < alphaDiff a p36245 p36254 := by
    rw [alphaDiff_p36245_p36254_eq]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr h01) (sub_neg.mpr h34)
  rw [div_lt_iff₀ hα, minAdjSum_p36245 ha]
  have hid : (a 0 + a 2) ^ 2 * alphaDiff a p36245 p36254 + betaDiff a p36245 p36254 =
      (a 4 ^ 2 - a 3 ^ 2) * (a 0 ^ 2 * (a 1 ^ 2 - a 0 ^ 2) +
        2 * a 0 * a 2 * (a 1 ^ 2 - a 0 ^ 2) + a 0 ^ 2 * (a 5 ^ 2 - a 2 ^ 2)) := by
    rw [alphaDiff_p36245_p36254_eq, betaDiff_p36245_p36254_eq]
    ring
  have h2pos : 0 < a 2 := ha.pos_of_ne_zero (by decide)
  have hprod : 0 < (a 4 ^ 2 - a 3 ^ 2) * (a 0 ^ 2 * (a 1 ^ 2 - a 0 ^ 2) +
      2 * a 0 * a 2 * (a 1 ^ 2 - a 0 ^ 2) + a 0 ^ 2 * (a 5 ^ 2 - a 2 ^ 2)) := by
    refine mul_pos (sub_pos.mpr h34) ?_
    nlinarith [sq_pos_of_pos ha0, mul_pos ha0 h2pos]
  linarith

/-- Strict numerical-radius dominance `w(A_{p36245}) < w(A_{p36254})` for all valid weights
(using the non-strict Gershgorin bound at the `a 0 = 0` boundary). -/
theorem numericalRadius_p36245_lt_p36254 {a : Fin 6 → ℝ} (ha : IsValidWeights a) :
    (weightedCyclicMatrixC a p36245).numericalRadius <
      (weightedCyclicMatrixC a p36254).numericalRadius := by
  have h01 : a 0 ^ 2 < a 1 ^ 2 := validWeights_sq_lt ha (by decide)
  have h34 : a 3 ^ 2 < a 4 ^ 2 := validWeights_sq_lt ha (by decide)
  have hα : 0 < alphaDiff a p36245 p36254 := by
    rw [alphaDiff_p36245_p36254_eq]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr h01) (sub_neg.mpr h34)
  have hγ : -betaDiff a p36245 p36254 / alphaDiff a p36245 p36254 ≤ minAdjSum a p36245 ^ 2 := by
    rcases eq_or_lt_of_le ((isValidWeights_iff.mp ha).1 0) with h0 | hpos
    · exact (gamma_p36245_p36254_eq_sq_of_zero ha h0.symm).le
    · exact (gamma_p36245_p36254_lt_sq_of_pos ha hpos).le
  exact prop_gershgo_alpha_pos_le ha hα hγ

/-- Strict numerical-radius dominance `w(A_{p45236}) < w(A_{p35246})` for all valid weights. -/
theorem numericalRadius_p45236_lt_p35246 {a : Fin 6 → ℝ} (ha : IsValidWeights a) :
    (weightedCyclicMatrixC a p45236).numericalRadius <
      (weightedCyclicMatrixC a p35246).numericalRadius := by
  have hα_eq : alphaDiff a p45236 p35246 =
      (a 3 ^ 2 - a 2 ^ 2) * (a 1 ^ 2 + a 5 ^ 2 - a 0 ^ 2 - a 4 ^ 2) := by
    simp only [alphaDiff_def, nonAdjSqSum_def, p45236_apply, p35246_apply]
    norm_num
    ring
  have hβ_eq : betaDiff a p45236 p35246 =
      (a 2 ^ 2 - a 3 ^ 2) * (a 1 ^ 2 * a 5 ^ 2 - a 0 ^ 2 * a 4 ^ 2) := by
    simp only [betaDiff_def, evenOddProdSqSum_def, p45236_apply, p35246_apply]
    norm_num
    ring
  have h01 : a 0 ^ 2 < a 1 ^ 2 := validWeights_sq_lt ha (by decide)
  have h12 : a 1 ^ 2 < a 2 ^ 2 := validWeights_sq_lt ha (by decide)
  have h23 : a 2 ^ 2 < a 3 ^ 2 := validWeights_sq_lt ha (by decide)
  have h34 : a 3 ^ 2 < a 4 ^ 2 := validWeights_sq_lt ha (by decide)
  have h45 : a 4 ^ 2 < a 5 ^ 2 := validWeights_sq_lt ha (by decide)
  have hD_pos : 0 < a 1 ^ 2 + a 5 ^ 2 - a 0 ^ 2 - a 4 ^ 2 := by linarith
  have hα : 0 < alphaDiff a p45236 p35246 := by
    rw [hα_eq]
    exact mul_pos (sub_pos.mpr h23) hD_pos
  have hγ : -betaDiff a p45236 p35246 / alphaDiff a p45236 p35246 ≤ critPointMax a p45236 := by
    rw [critPointMax_def, le_div_iff₀ (by norm_num), div_mul_eq_mul_div, div_le_iff₀ hα]
    let S := ∑ i : Fin 6, a i ^ 2
    let R := Real.sqrt (discriminantDelta a p45236)
    let D := a 1 ^ 2 + a 5 ^ 2 - a 0 ^ 2 - a 4 ^ 2
    let r0 := a 0 ^ 2
    let r1 := a 1 ^ 2 - a 0 ^ 2
    let r2 := a 2 ^ 2 - a 1 ^ 2
    let r3 := a 3 ^ 2 - a 2 ^ 2
    let r4 := a 4 ^ 2 - a 3 ^ 2
    let r5 := a 5 ^ 2 - a 4 ^ 2
    have hR : a 1 ^ 2 + a 4 ^ 2 ≤ R := sqrt_discriminantDelta_p45236_ge ha
    have hid :
        (S + R) * D - 3 * (a 1 ^ 2 * a 5 ^ 2 - a 0 ^ 2 * a 4 ^ 2) =
          (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2) * (a 1 ^ 2 - a 0 ^ 2) +
          (a 2 ^ 2 + a 3 ^ 2 + a 4 ^ 2 + a 5 ^ 2) * (a 5 ^ 2 - a 4 ^ 2) +
          (R - (a 1 ^ 2 + a 4 ^ 2)) * D +
          (r5 * (r0 + r1 + r2 + r3 + r4) + r1 * (r0 + r1)) := by
      simp only [S, Fin.sum_univ_six, D, r0, r1, r2, r3, r4, r5]
      ring
    have ht1 : 0 ≤ (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2) * (a 1 ^ 2 - a 0 ^ 2) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr h01.le)
    have ht2 : 0 ≤ (a 2 ^ 2 + a 3 ^ 2 + a 4 ^ 2 + a 5 ^ 2) * (a 5 ^ 2 - a 4 ^ 2) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr h45.le)
    have ht3 : 0 ≤ (R - (a 1 ^ 2 + a 4 ^ 2)) * D :=
      mul_nonneg (sub_nonneg.mpr hR) hD_pos.le
    have hr0 : 0 ≤ r0 := sq_nonneg _
    have hr1 : 0 ≤ r1 := sub_nonneg.mpr h01.le
    have hr2 : 0 ≤ r2 := sub_nonneg.mpr h12.le
    have hr3 : 0 ≤ r3 := sub_nonneg.mpr h23.le
    have hr4 : 0 ≤ r4 := sub_nonneg.mpr h34.le
    have hr5 : 0 ≤ r5 := sub_nonneg.mpr h45.le
    have ht4 : 0 ≤ r5 * (r0 + r1 + r2 + r3 + r4) + r1 * (r0 + r1) := by positivity
    have hmain : 3 * (a 1 ^ 2 * a 5 ^ 2 - a 0 ^ 2 * a 4 ^ 2) ≤ (S + R) * D := by linarith
    have hfactor :
        alphaDiff a p45236 p35246 * (S + R) + 3 * betaDiff a p45236 p35246 =
          (a 3 ^ 2 - a 2 ^ 2) * ((S + R) * D - 3 * (a 1 ^ 2 * a 5 ^ 2 - a 0 ^ 2 * a 4 ^ 2)) := by
      rw [hα_eq, hβ_eq]
      dsimp only [D]
      ring
    have hmul := mul_nonneg (sub_nonneg.mpr h23.le) (sub_nonneg.mpr hmain)
    change -betaDiff a p45236 p35246 * 3 ≤ (S + R) * alphaDiff a p45236 p35246
    linarith
  exact prop_delta_alpha_pos ha hα hγ

/-- Strict numerical-radius dominance `w(A_{p45236}) < w(A_{p36245})` for all valid weights. -/
theorem numericalRadius_p45236_lt_p36245 {a : Fin 6 → ℝ} (ha : IsValidWeights a) :
    (weightedCyclicMatrixC a p45236).numericalRadius <
      (weightedCyclicMatrixC a p36245).numericalRadius := by
  have hα_eq : alphaDiff a p45236 p36245 =
      (a 1 ^ 2 - a 0 ^ 2) * (a 3 ^ 2 + a 5 ^ 2 - a 2 ^ 2 - a 4 ^ 2) := by
    simp only [alphaDiff_def, nonAdjSqSum_def, p45236_apply, p36245_apply]
    norm_num
    ring
  have hβ_eq : betaDiff a p45236 p36245 =
      (a 1 ^ 2 - a 0 ^ 2) * (a 4 ^ 2 * a 2 ^ 2 - a 3 ^ 2 * a 5 ^ 2) := by
    simp only [betaDiff_def, evenOddProdSqSum_def, p45236_apply, p36245_apply]
    norm_num
    ring
  have h01 : a 0 ^ 2 < a 1 ^ 2 := validWeights_sq_lt ha (by decide)
  have h12 : a 1 ^ 2 < a 2 ^ 2 := validWeights_sq_lt ha (by decide)
  have h23 : a 2 ^ 2 < a 3 ^ 2 := validWeights_sq_lt ha (by decide)
  have h34 : a 3 ^ 2 < a 4 ^ 2 := validWeights_sq_lt ha (by decide)
  have h45 : a 4 ^ 2 < a 5 ^ 2 := validWeights_sq_lt ha (by decide)
  have hD_pos : 0 < a 3 ^ 2 + a 5 ^ 2 - a 2 ^ 2 - a 4 ^ 2 := by linarith
  have hα : 0 < alphaDiff a p45236 p36245 := by
    rw [hα_eq]
    exact mul_pos (sub_pos.mpr h01) hD_pos
  have hγ : -betaDiff a p45236 p36245 / alphaDiff a p45236 p36245 ≤ critPointMax a p45236 := by
    rw [critPointMax_def, le_div_iff₀ (by norm_num), div_mul_eq_mul_div, div_le_iff₀ hα]
    let S := ∑ i : Fin 6, a i ^ 2
    let R := Real.sqrt (discriminantDelta a p45236)
    let D := a 3 ^ 2 + a 5 ^ 2 - a 2 ^ 2 - a 4 ^ 2
    let r0 := a 0 ^ 2
    let r1 := a 1 ^ 2 - a 0 ^ 2
    let r3 := a 3 ^ 2 - a 2 ^ 2
    let r4 := a 4 ^ 2 - a 3 ^ 2
    let r5 := a 5 ^ 2 - a 4 ^ 2
    have hR : a 1 ^ 2 + a 4 ^ 2 ≤ R := sqrt_discriminantDelta_p45236_ge ha
    have hid :
        (S + R) * D - 3 * (a 3 ^ 2 * a 5 ^ 2 - a 2 ^ 2 * a 4 ^ 2) =
          (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2) * (a 3 ^ 2 - a 2 ^ 2) +
          (a 0 ^ 2 + a 1 ^ 2 + a 4 ^ 2 + a 5 ^ 2) * (a 5 ^ 2 - a 4 ^ 2) +
          (R - (a 1 ^ 2 + a 4 ^ 2)) * D +
          (r3 * (r0 + r1) + r5 * (r0 + r1 + r4)) := by
      simp only [S, Fin.sum_univ_six, D, r0, r1, r3, r4, r5]
      ring
    have ht1 : 0 ≤ (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2) * (a 3 ^ 2 - a 2 ^ 2) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr h23.le)
    have ht2 : 0 ≤ (a 0 ^ 2 + a 1 ^ 2 + a 4 ^ 2 + a 5 ^ 2) * (a 5 ^ 2 - a 4 ^ 2) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr h45.le)
    have ht3 : 0 ≤ (R - (a 1 ^ 2 + a 4 ^ 2)) * D :=
      mul_nonneg (sub_nonneg.mpr hR) hD_pos.le
    have hr0 : 0 ≤ r0 := sq_nonneg _
    have hr1 : 0 ≤ r1 := sub_nonneg.mpr h01.le
    have hr3 : 0 ≤ r3 := sub_nonneg.mpr h23.le
    have hr4 : 0 ≤ r4 := sub_nonneg.mpr h34.le
    have hr5 : 0 ≤ r5 := sub_nonneg.mpr h45.le
    have ht4 : 0 ≤ r3 * (r0 + r1) + r5 * (r0 + r1 + r4) := by positivity
    have hmain : 3 * (a 3 ^ 2 * a 5 ^ 2 - a 2 ^ 2 * a 4 ^ 2) ≤ (S + R) * D := by linarith
    have hfactor :
        alphaDiff a p45236 p36245 * (S + R) + 3 * betaDiff a p45236 p36245 =
          (a 1 ^ 2 - a 0 ^ 2) * ((S + R) * D - 3 * (a 3 ^ 2 * a 5 ^ 2 - a 2 ^ 2 * a 4 ^ 2)) := by
      rw [hα_eq, hβ_eq]
      dsimp only [D]
      ring
    have hmul := mul_nonneg (sub_nonneg.mpr h01.le) (sub_nonneg.mpr hmain)
    change -betaDiff a p45236 p36245 * 3 ≤ (S + R) * alphaDiff a p45236 p36245
    linarith
  exact prop_delta_alpha_pos ha hα hγ

/-- Every canonical minimizing permutation for $n = 6$ belongs to `finalFive`. -/
theorem thm_il_en_reste_5 :
    minimizingReps 6 ⊆ (finalFive : Set (Equiv.Perm (Fin 6))) := by
  intro σ hσ
  have hfam : σ ∈ familyMinimizers := mem_familyMinimizers_of_mem_minimizingReps hσ
  obtain ⟨_, a, ha, hmin⟩ := mem_minimizingReps_iff.mp hσ
  simp only [familyMinimizers_def, Finset.mem_insert, Finset.mem_singleton] at hfam
  simp only [Finset.mem_coe, finalFive_def, Finset.mem_insert, Finset.mem_singleton]
  rcases hfam with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · left; rfl
  · right; right; left; rfl
  · right; left; rfl
  · exfalso; linarith [hmin p45236, numericalRadius_p45236_lt_p46325 ha]
  · right; right; right; left; rfl
  · right; right; right; right; rfl
  · exfalso; linarith [hmin p45236, numericalRadius_p45236_lt_p46235 ha]
  · exfalso; linarith [hmin p45236, numericalRadius_p45236_lt_p35246 ha]
  · exfalso; linarith [hmin p45236, numericalRadius_p45236_lt_p36245 ha]
  · exfalso; linarith [hmin p36245, numericalRadius_p36245_lt_p36254 ha]

/-- Every minimizing coset in $S_6 / H_6$ is represented by a permutation in `finalFive`. -/
theorem thm_il_en_reste_5_quot :
    minimizingQuot 6 ⊆
      ((fun σ : Equiv.Perm (Fin 6) ↦ (σ : Equiv.Perm (Fin 6) ⧸ dihedralSubgroup 6)) ''
        (finalFive : Set (Equiv.Perm (Fin 6)))) := by
  intro q hq
  obtain ⟨σ, hσ, rfl⟩ := (mem_minimizingQuot_iff_exists_canonicalRep (n := 6) (by decide)).mp hq
  exact ⟨σ, thm_il_en_reste_5 hσ, rfl⟩

/-! ### Global reduction to `finalFive` -/

/-- If a permutation `σ` achieves at most the numerical radius of all five permutations in
`finalFive` for valid weights `a`, then it minimizes the numerical radius over all of $S_6$. -/
theorem forall_numericalRadius_le_of_finalFive {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    {σ : Equiv.Perm (Fin 6)}
    (hfive : ∀ τ ∈ finalFive,
      (weightedCyclicMatrixC a σ).numericalRadius ≤ (weightedCyclicMatrixC a τ).numericalRadius)
    (μ : Equiv.Perm (Fin 6)) :
    (weightedCyclicMatrixC a σ).numericalRadius ≤ (weightedCyclicMatrixC a μ).numericalRadius := by
  obtain ⟨h, hh, hcan⟩ := exists_isCanonicalRep_mul_mem_dihedral (n := 6) (by decide) μ
  have hinv : (weightedCyclicMatrixC a (μ * h)).numericalRadius =
      (weightedCyclicMatrixC a μ).numericalRadius :=
    numericalRadius_weightedCyclic_mul_mem_dihedral a μ hh
  obtain ⟨κ, hκ, hodd⟩ := exists_familyMinimizer_same_oddIndexSet hcan
  have hle_fam : (weightedCyclicMatrixC a κ).numericalRadius ≤
      (weightedCyclicMatrixC a (μ * h)).numericalRadius :=
    prop_min_des_familles ha hκ hcan hodd
  have hle_five : ∃ τ ∈ finalFive,
      (weightedCyclicMatrixC a τ).numericalRadius ≤
        (weightedCyclicMatrixC a κ).numericalRadius := by
    simp only [familyMinimizers_def, Finset.mem_insert, Finset.mem_singleton] at hκ
    rcases hκ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨p53426, by simp [finalFive_def], le_rfl⟩
    · exact ⟨p54326, by simp [finalFive_def], le_rfl⟩
    · exact ⟨p45326, by simp [finalFive_def], le_rfl⟩
    · exact ⟨p45236, by simp [finalFive_def], (numericalRadius_p45236_lt_p46325 ha).le⟩
    · exact ⟨p54236, by simp [finalFive_def], le_rfl⟩
    · exact ⟨p45236, by simp [finalFive_def], le_rfl⟩
    · exact ⟨p45236, by simp [finalFive_def], (numericalRadius_p45236_lt_p46235 ha).le⟩
    · exact ⟨p45236, by simp [finalFive_def], (numericalRadius_p45236_lt_p35246 ha).le⟩
    · exact ⟨p45236, by simp [finalFive_def], (numericalRadius_p45236_lt_p36245 ha).le⟩
    · exact ⟨p45236, by simp [finalFive_def],
        ((numericalRadius_p45236_lt_p36245 ha).trans (numericalRadius_p36245_lt_p36254 ha)).le⟩
  obtain ⟨τ, hτ, hτκ⟩ := hle_five
  calc (weightedCyclicMatrixC a σ).numericalRadius
      ≤ (weightedCyclicMatrixC a τ).numericalRadius := hfive τ hτ
    _ ≤ (weightedCyclicMatrixC a κ).numericalRadius := hτκ
    _ ≤ (weightedCyclicMatrixC a (μ * h)).numericalRadius := hle_fam
    _ = (weightedCyclicMatrixC a μ).numericalRadius := hinv

/-! ### Explicit rational witness sequences for `finalFive` -/

/-- Rational weight witness realizing `p53426` as the unique numerical-radius minimizer. -/
noncomputable def witness53426 : Fin 6 → ℝ :=
  ![1, 13 / 10, 17 / 10, 63 / 10, 68 / 10, 71 / 10]

/-- Definitional unfolding of `witness53426`. -/
theorem witness53426_def :
    witness53426 = ![1, 13 / 10, 17 / 10, 63 / 10, 68 / 10, 71 / 10] := by rfl

/-- Evaluation of `witness53426`. -/
@[simp]
theorem witness53426_apply (i : Fin 6) :
    witness53426 i = ![1, 13 / 10, 17 / 10, 63 / 10, 68 / 10, 71 / 10] i := by rfl

/-- Rational weight witness realizing `p45326` as the unique numerical-radius minimizer. -/
noncomputable def witness45326 : Fin 6 → ℝ :=
  ![1, 13 / 10, 14 / 10, 16 / 10, 2, 5]

/-- Definitional unfolding of `witness45326`. -/
theorem witness45326_def :
    witness45326 = ![1, 13 / 10, 14 / 10, 16 / 10, 2, 5] := by rfl

/-- Evaluation of `witness45326`. -/
@[simp]
theorem witness45326_apply (i : Fin 6) :
    witness45326 i = ![1, 13 / 10, 14 / 10, 16 / 10, 2, 5] i := by rfl

/-- Rational weight witness realizing `p54326` as the unique numerical-radius minimizer. -/
noncomputable def witness54326 : Fin 6 → ℝ :=
  ![1, 115 / 100, 122 / 100, 125 / 100, 13 / 10, 16 / 10]

/-- Definitional unfolding of `witness54326`. -/
theorem witness54326_def :
    witness54326 = ![1, 115 / 100, 122 / 100, 125 / 100, 13 / 10, 16 / 10] := by rfl

/-- Evaluation of `witness54326`. -/
@[simp]
theorem witness54326_apply (i : Fin 6) :
    witness54326 i = ![1, 115 / 100, 122 / 100, 125 / 100, 13 / 10, 16 / 10] i := by rfl

/-- Rational weight witness realizing `p54236` as the unique numerical-radius minimizer. -/
noncomputable def witness54236 : Fin 6 → ℝ :=
  ![1, 34 / 10, 38 / 10, 42 / 10, 43 / 10, 45 / 10]

/-- Definitional unfolding of `witness54236`. -/
theorem witness54236_def :
    witness54236 = ![1, 34 / 10, 38 / 10, 42 / 10, 43 / 10, 45 / 10] := by rfl

/-- Evaluation of `witness54236`. -/
@[simp]
theorem witness54236_apply (i : Fin 6) :
    witness54236 i = ![1, 34 / 10, 38 / 10, 42 / 10, 43 / 10, 45 / 10] i := by rfl

/-- Rational weight witness realizing `p45236` as the unique numerical-radius minimizer. -/
noncomputable def witness45236 : Fin 6 → ℝ :=
  ![1, 103 / 100, 497 / 10, 535 / 10, 537 / 10, 547 / 10]

/-- Definitional unfolding of `witness45236`. -/
theorem witness45236_def :
    witness45236 = ![1, 103 / 100, 497 / 10, 535 / 10, 537 / 10, 547 / 10] := by rfl

/-- Evaluation of `witness45236`. -/
@[simp]
theorem witness45236_apply (i : Fin 6) :
    witness45236 i = ![1, 103 / 100, 497 / 10, 535 / 10, 537 / 10, 547 / 10] i := by rfl

private lemma isValidWeights_of_fin_cases {a : Fin 6 → ℝ}
    (h0 : 0 ≤ a 0) (h01 : a 0 < a 1) (h12 : a 1 < a 2) (h23 : a 2 < a 3)
    (h34 : a 3 < a 4) (h45 : a 4 < a 5) : IsValidWeights a := by
  rw [isValidWeights_iff_zero_le, Fin.strictMono_iff_lt_succ]
  refine ⟨h0, fun i ↦ ?_⟩
  fin_cases i <;> simpa using ‹_›

private lemma witness_lt_of_alpha_pos {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    {σ μ : Equiv.Perm (Fin 6)} {g : ℝ} (hg : g ≤ minAdjSum a σ) (hg_nn : 0 ≤ g)
    (hα : 0 < alphaDiff a σ μ) (hγ : -betaDiff a σ μ < g ^ 2 * alphaDiff a σ μ) :
    (weightedCyclicMatrixC a σ).numericalRadius <
      (weightedCyclicMatrixC a μ).numericalRadius := by
  apply prop_gershgo_alpha_pos ha hα
  rw [div_lt_iff₀ hα]
  have hsq : g ^ 2 ≤ minAdjSum a σ ^ 2 := by nlinarith
  have hmul : g ^ 2 * alphaDiff a σ μ ≤ minAdjSum a σ ^ 2 * alphaDiff a σ μ :=
    mul_le_mul_of_nonneg_right hsq hα.le
  linarith

private lemma witness_lt_of_alpha_neg {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    {σ μ : Equiv.Perm (Fin 6)} {G : ℝ} (hG : maxAdjSum a σ ≤ G) (hα : alphaDiff a σ μ < 0)
    (hγ : -betaDiff a σ μ < G ^ 2 * alphaDiff a σ μ) :
    (weightedCyclicMatrixC a σ).numericalRadius <
      (weightedCyclicMatrixC a μ).numericalRadius := by
  apply prop_gershgo_alpha_neg ha hα
  have hG_nn : 0 ≤ maxAdjSum a σ := by
    have hle := le_maxAdjSum a σ 0
    have hnn := (isValidWeights_iff.mp ha).1
    linarith [hnn (σ 0), hnn (σ (0 + 1))]
  have hsq : maxAdjSum a σ ^ 2 ≤ G ^ 2 := by nlinarith
  have hmul : G ^ 2 * alphaDiff a σ μ ≤ maxAdjSum a σ ^ 2 * alphaDiff a σ μ :=
    mul_le_mul_of_nonpos_right hsq hα.le
  have hlt : -betaDiff a σ μ < maxAdjSum a σ ^ 2 * alphaDiff a σ μ := lt_of_lt_of_le hγ hmul
  by_contra hnot
  have hle : -betaDiff a σ μ / alphaDiff a σ μ ≤ maxAdjSum a σ ^ 2 := le_of_not_gt hnot
  have h1 := mul_le_mul_of_nonpos_right hle hα.le
  rw [div_mul_cancel₀ _ (ne_of_lt hα)] at h1
  linarith

/-- `witness53426` is a valid weight sequence in $\mathcal{A}_6$. -/
theorem isValidWeights_witness53426 : IsValidWeights witness53426 :=
  isValidWeights_of_fin_cases (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- `witness45326` is a valid weight sequence in $\mathcal{A}_6$. -/
theorem isValidWeights_witness45326 : IsValidWeights witness45326 :=
  isValidWeights_of_fin_cases (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- `witness54326` is a valid weight sequence in $\mathcal{A}_6$. -/
theorem isValidWeights_witness54326 : IsValidWeights witness54326 :=
  isValidWeights_of_fin_cases (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- `witness54236` is a valid weight sequence in $\mathcal{A}_6$. -/
theorem isValidWeights_witness54236 : IsValidWeights witness54236 :=
  isValidWeights_of_fin_cases (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- `witness45236` is a valid weight sequence in $\mathcal{A}_6$. -/
theorem isValidWeights_witness45236 : IsValidWeights witness45236 :=
  isValidWeights_of_fin_cases (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private lemma minAdjSum_witness53426 : (38 / 5 : ℝ) ≤ minAdjSum witness53426 p53426 := by
  rw [le_minAdjSum_iff]
  intro i
  fin_cases i <;> simp only [witness53426_apply, p53426_apply] <;> norm_num [Fin.reduceAdd]

private lemma minAdjSum_witness45326 : (13 / 5 : ℝ) ≤ minAdjSum witness45326 p45326 := by
  rw [le_minAdjSum_iff]
  intro i
  fin_cases i <;> simp only [witness45326_apply, p45326_apply] <;> norm_num [Fin.reduceAdd]

private lemma maxAdjSum_witness45326 : maxAdjSum witness45326 p45326 ≤ (63 / 10 : ℝ) := by
  rw [maxAdjSum_le_iff]
  intro i
  fin_cases i <;> simp only [witness45326_apply, p45326_apply] <;> norm_num [Fin.reduceAdd]

private lemma minAdjSum_witness54326 : (23 / 10 : ℝ) ≤ minAdjSum witness54326 p54326 := by
  rw [le_minAdjSum_iff]
  intro i
  fin_cases i <;> simp only [witness54326_apply, p54326_apply] <;> norm_num [Fin.reduceAdd]

private lemma maxAdjSum_witness54326 : maxAdjSum witness54326 p54326 ≤ (11 / 4 : ℝ) := by
  rw [maxAdjSum_le_iff]
  intro i
  fin_cases i <;> simp only [witness54326_apply, p54326_apply] <;> norm_num [Fin.reduceAdd]

private lemma minAdjSum_witness54236 : (53 / 10 : ℝ) ≤ minAdjSum witness54236 p54236 := by
  rw [le_minAdjSum_iff]
  intro i
  fin_cases i <;> simp only [witness54236_apply, p54236_apply] <;> norm_num [Fin.reduceAdd]

private lemma maxAdjSum_witness54236 : maxAdjSum witness54236 p54236 ≤ (17 / 2 : ℝ) := by
  rw [maxAdjSum_le_iff]
  intro i
  fin_cases i <;> simp only [witness54236_apply, p54236_apply] <;> norm_num [Fin.reduceAdd]

private lemma maxAdjSum_witness45236 : maxAdjSum witness45236 p45236 ≤ (536 / 5 : ℝ) := by
  rw [maxAdjSum_le_iff]
  intro i
  fin_cases i <;> simp only [witness45236_apply, p45236_apply] <;> norm_num [Fin.reduceAdd]

/-- `p53426` belongs to `minimizingReps 6` (witnessed by `witness53426`). -/
theorem p53426_mem_minimizingReps : p53426 ∈ minimizingReps 6 := by
  rw [mem_minimizingReps_iff]
  refine ⟨isCanonicalRep_of_mem_finalFive (by simp [finalFive_def]), witness53426,
    isValidWeights_witness53426, forall_numericalRadius_le_of_finalFive isValidWeights_witness53426
      ?_⟩
  intro τ hτ
  simp only [finalFive_def, Finset.mem_insert, Finset.mem_singleton] at hτ
  rcases hτ with rfl | rfl | rfl | rfl | rfl
  · exact le_rfl
  · refine (witness_lt_of_alpha_pos isValidWeights_witness53426 minAdjSum_witness53426
      (by norm_num) ?_ ?_).le <;>
      simp only [alphaDiff_def, betaDiff_def, nonAdjSqSum_def, evenOddProdSqSum_def,
        p53426_apply, p45326_apply, witness53426_apply] <;> norm_num
  · refine (witness_lt_of_alpha_pos isValidWeights_witness53426 minAdjSum_witness53426
      (by norm_num) ?_ ?_).le <;>
      simp only [alphaDiff_def, betaDiff_def, nonAdjSqSum_def, evenOddProdSqSum_def,
        p53426_apply, p54326_apply, witness53426_apply] <;> norm_num
  · refine (witness_lt_of_alpha_pos isValidWeights_witness53426 minAdjSum_witness53426
      (by norm_num) ?_ ?_).le <;>
      simp only [alphaDiff_def, betaDiff_def, nonAdjSqSum_def, evenOddProdSqSum_def,
        p53426_apply, p54236_apply, witness53426_apply] <;> norm_num
  · refine (witness_lt_of_alpha_pos isValidWeights_witness53426 minAdjSum_witness53426
      (by norm_num) ?_ ?_).le <;>
      simp only [alphaDiff_def, betaDiff_def, nonAdjSqSum_def, evenOddProdSqSum_def,
        p53426_apply, p45236_apply, witness53426_apply] <;> norm_num

/-- `p45326` belongs to `minimizingReps 6` (witnessed by `witness45326`). -/
theorem p45326_mem_minimizingReps : p45326 ∈ minimizingReps 6 := by
  rw [mem_minimizingReps_iff]
  refine ⟨isCanonicalRep_of_mem_finalFive (by simp [finalFive_def]), witness45326,
    isValidWeights_witness45326, forall_numericalRadius_le_of_finalFive isValidWeights_witness45326
      ?_⟩
  intro τ hτ
  simp only [finalFive_def, Finset.mem_insert, Finset.mem_singleton] at hτ
  rcases hτ with rfl | rfl | rfl | rfl | rfl
  · refine (witness_lt_of_alpha_neg isValidWeights_witness45326 maxAdjSum_witness45326
      ?_ ?_).le <;>
      simp only [alphaDiff_def, betaDiff_def, nonAdjSqSum_def, evenOddProdSqSum_def,
        p45326_apply, p53426_apply, witness45326_apply] <;> norm_num
  · exact le_rfl
  · refine (witness_lt_of_alpha_neg isValidWeights_witness45326 maxAdjSum_witness45326
      ?_ ?_).le <;>
      simp only [alphaDiff_def, betaDiff_def, nonAdjSqSum_def, evenOddProdSqSum_def,
        p45326_apply, p54326_apply, witness45326_apply] <;> norm_num
  · refine (witness_lt_of_alpha_pos isValidWeights_witness45326 minAdjSum_witness45326
      (by norm_num) ?_ ?_).le <;>
      simp only [alphaDiff_def, betaDiff_def, nonAdjSqSum_def, evenOddProdSqSum_def,
        p45326_apply, p54236_apply, witness45326_apply] <;> norm_num
  · refine (witness_lt_of_alpha_pos isValidWeights_witness45326 minAdjSum_witness45326
      (by norm_num) ?_ ?_).le <;>
      simp only [alphaDiff_def, betaDiff_def, nonAdjSqSum_def, evenOddProdSqSum_def,
        p45326_apply, p45236_apply, witness45326_apply] <;> norm_num

/-- `p54326` belongs to `minimizingReps 6` (witnessed by `witness54326`). -/
theorem p54326_mem_minimizingReps : p54326 ∈ minimizingReps 6 := by
  rw [mem_minimizingReps_iff]
  refine ⟨isCanonicalRep_of_mem_finalFive (by simp [finalFive_def]), witness54326,
    isValidWeights_witness54326, forall_numericalRadius_le_of_finalFive isValidWeights_witness54326
      ?_⟩
  intro τ hτ
  simp only [finalFive_def, Finset.mem_insert, Finset.mem_singleton] at hτ
  rcases hτ with rfl | rfl | rfl | rfl | rfl
  · refine (witness_lt_of_alpha_neg isValidWeights_witness54326 maxAdjSum_witness54326
      ?_ ?_).le <;>
      simp only [alphaDiff_def, betaDiff_def, nonAdjSqSum_def, evenOddProdSqSum_def,
        p54326_apply, p53426_apply, witness54326_apply] <;> norm_num
  · refine (witness_lt_of_alpha_pos isValidWeights_witness54326 minAdjSum_witness54326
      (by norm_num) ?_ ?_).le <;>
      simp only [alphaDiff_def, betaDiff_def, nonAdjSqSum_def, evenOddProdSqSum_def,
        p54326_apply, p45326_apply, witness54326_apply] <;> norm_num
  · exact le_rfl
  · refine (witness_lt_of_alpha_pos isValidWeights_witness54326 minAdjSum_witness54326
      (by norm_num) ?_ ?_).le <;>
      simp only [alphaDiff_def, betaDiff_def, nonAdjSqSum_def, evenOddProdSqSum_def,
        p54326_apply, p54236_apply, witness54326_apply] <;> norm_num
  · refine (witness_lt_of_alpha_pos isValidWeights_witness54326 minAdjSum_witness54326
      (by norm_num) ?_ ?_).le <;>
      simp only [alphaDiff_def, betaDiff_def, nonAdjSqSum_def, evenOddProdSqSum_def,
        p54326_apply, p45236_apply, witness54326_apply] <;> norm_num

/-- `p54236` belongs to `minimizingReps 6` (witnessed by `witness54236`). -/
theorem p54236_mem_minimizingReps : p54236 ∈ minimizingReps 6 := by
  rw [mem_minimizingReps_iff]
  refine ⟨isCanonicalRep_of_mem_finalFive (by simp [finalFive_def]), witness54236,
    isValidWeights_witness54236, forall_numericalRadius_le_of_finalFive isValidWeights_witness54236
      ?_⟩
  intro τ hτ
  simp only [finalFive_def, Finset.mem_insert, Finset.mem_singleton] at hτ
  rcases hτ with rfl | rfl | rfl | rfl | rfl
  · refine (witness_lt_of_alpha_neg isValidWeights_witness54236 maxAdjSum_witness54236
      ?_ ?_).le <;>
      simp only [alphaDiff_def, betaDiff_def, nonAdjSqSum_def, evenOddProdSqSum_def,
        p54236_apply, p53426_apply, witness54236_apply] <;> norm_num
  · refine (witness_lt_of_alpha_pos isValidWeights_witness54236 minAdjSum_witness54236
      (by norm_num) ?_ ?_).le <;>
      simp only [alphaDiff_def, betaDiff_def, nonAdjSqSum_def, evenOddProdSqSum_def,
        p54236_apply, p45326_apply, witness54236_apply] <;> norm_num
  · refine (witness_lt_of_alpha_neg isValidWeights_witness54236 maxAdjSum_witness54236
      ?_ ?_).le <;>
      simp only [alphaDiff_def, betaDiff_def, nonAdjSqSum_def, evenOddProdSqSum_def,
        p54236_apply, p54326_apply, witness54236_apply] <;> norm_num
  · exact le_rfl
  · refine (witness_lt_of_alpha_pos isValidWeights_witness54236 minAdjSum_witness54236
      (by norm_num) ?_ ?_).le <;>
      simp only [alphaDiff_def, betaDiff_def, nonAdjSqSum_def, evenOddProdSqSum_def,
        p54236_apply, p45236_apply, witness54236_apply] <;> norm_num

/-- `p45236` belongs to `minimizingReps 6` (witnessed by `witness45236`). -/
theorem p45236_mem_minimizingReps : p45236 ∈ minimizingReps 6 := by
  rw [mem_minimizingReps_iff]
  refine ⟨isCanonicalRep_of_mem_finalFive (by simp [finalFive_def]), witness45236,
    isValidWeights_witness45236, forall_numericalRadius_le_of_finalFive isValidWeights_witness45236
      ?_⟩
  intro τ hτ
  simp only [finalFive_def, Finset.mem_insert, Finset.mem_singleton] at hτ
  rcases hτ with rfl | rfl | rfl | rfl | rfl
  · refine (witness_lt_of_alpha_neg isValidWeights_witness45236 maxAdjSum_witness45236
      ?_ ?_).le <;>
      simp only [alphaDiff_def, betaDiff_def, nonAdjSqSum_def, evenOddProdSqSum_def,
        p45236_apply, p53426_apply, witness45236_apply] <;> norm_num
  · refine (witness_lt_of_alpha_neg isValidWeights_witness45236 maxAdjSum_witness45236
      ?_ ?_).le <;>
      simp only [alphaDiff_def, betaDiff_def, nonAdjSqSum_def, evenOddProdSqSum_def,
        p45236_apply, p45326_apply, witness45236_apply] <;> norm_num
  · refine (witness_lt_of_alpha_neg isValidWeights_witness45236 maxAdjSum_witness45236
      ?_ ?_).le <;>
      simp only [alphaDiff_def, betaDiff_def, nonAdjSqSum_def, evenOddProdSqSum_def,
        p45236_apply, p54326_apply, witness45236_apply] <;> norm_num
  · refine (witness_lt_of_alpha_neg isValidWeights_witness45236 maxAdjSum_witness45236
      ?_ ?_).le <;>
      simp only [alphaDiff_def, betaDiff_def, nonAdjSqSum_def, evenOddProdSqSum_def,
        p45236_apply, p54236_apply, witness45236_apply] <;> norm_num
  · exact le_rfl

/-! ### Exact classification of $\mathcal{M}_6$ and its cardinality -/

/-- Exact characterization of the canonical minimizing permutations for $n = 6$:
$\mathcal{M}_6 = \{\mathrm{p53426}, \mathrm{p45326}, \mathrm{p54326}, \mathrm{p54236},
\mathrm{p45236}\}$. -/
theorem thm_final :
    minimizingReps 6 = (finalFive : Set (Equiv.Perm (Fin 6))) := by
  refine subset_antisymm thm_il_en_reste_5 fun σ hσ ↦ ?_
  simp only [Finset.mem_coe, finalFive_def, Finset.mem_insert, Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl
  · exact p53426_mem_minimizingReps
  · exact p45326_mem_minimizingReps
  · exact p54326_mem_minimizingReps
  · exact p54236_mem_minimizingReps
  · exact p45236_mem_minimizingReps

/-- Exact characterization of the minimizing coset set $\mathcal{M}_6 \subseteq S_6 / H_6$. -/
theorem thm_final_quot :
    minimizingQuot 6 =
      ((fun σ : Equiv.Perm (Fin 6) ↦ (σ : Equiv.Perm (Fin 6) ⧸ dihedralSubgroup 6)) ''
        (finalFive : Set (Equiv.Perm (Fin 6)))) := by
  refine subset_antisymm thm_il_en_reste_5_quot ?_
  rintro q ⟨σ, hσ, rfl⟩
  rw [mem_minimizingQuot_iff_exists_canonicalRep (n := 6) (by decide)]
  refine ⟨σ, ?_, rfl⟩
  rw [thm_final]
  exact hσ

/-- There are exactly 5 canonical minimizing permutations in $\mathcal{M}_6$. -/
theorem ncard_minimizingReps_six : Set.ncard (minimizingReps 6) = 5 := by
  rw [thm_final, Set.ncard_coe_finset, card_finalFive]

/-- There are exactly 5 minimizing cosets in $\mathcal{M}_6 \subseteq S_6 / H_6$. -/
theorem ncard_minimizingQuot_six : Set.ncard (minimizingQuot 6) = 5 := by
  rw [thm_final_quot]
  let qmap : Equiv.Perm (Fin 6) → Equiv.Perm (Fin 6) ⧸ dihedralSubgroup 6 :=
    fun σ ↦ (σ : Equiv.Perm (Fin 6) ⧸ dihedralSubgroup 6)
  have hinj : Set.InjOn qmap (finalFive : Set (Equiv.Perm (Fin 6))) := by
    intro σ hσ τ hτ hq
    have hmem : τ⁻¹ * σ ∈ dihedralSubgroup 6 := by
      have h' : (τ : Equiv.Perm (Fin 6) ⧸ dihedralSubgroup 6) = σ := hq.symm
      rwa [QuotientGroup.eq] at h'
    exact eq_of_isCanonicalRep_mul_mem_dihedral
      (isCanonicalRep_of_mem_finalFive hσ) (isCanonicalRep_of_mem_finalFive hτ) hmem (by simp)
  rw [Set.InjOn.ncard_image hinj, Set.ncard_coe_finset, card_finalFive]

/-- For $n = 6$, the cardinality of $\mathcal{M}_6$ exceeds 1 (in contrast to $n < 6$). -/
theorem card_minimizingReps_six_gt_one : 1 < Set.ncard (minimizingReps 6) := by
  rw [ncard_minimizingReps_six]
  decide

end Papers.arxiv_2512_17399

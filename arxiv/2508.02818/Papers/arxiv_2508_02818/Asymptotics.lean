module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsz Ho Chan, Laura Holmes, Michael Liu,
   Jose Villarreal, "Numbers with Four Close Factorizations", arXiv:2508.02818,
   https://arxiv.org/abs/2508.02818v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02818.PellLocalChecks
public import Papers.arxiv_2508_02818.PellMachinery

import Mathlib.Tactic

/-!
# Asymptotic Ratio Formula and Case Bounds for Four Close Factorizations

Asymptotic approximation of the closeness ratio $R_4 = A / a_2^3$ (in $0$-based indexing) in terms
of the generalized Pell parameters $(D_{21}, D_{31}, D_{32}, d_a, d_b, k, m)$ with
$O(\alpha_1^{-2})$ error when all skews are at most $5$, together with exact evaluation of the
maximal limiting ratio at $(1, 3, 4, 1, 1, 6, 4)$ and rigorous upper bounds across all $24$
admissible parameter tuples.

## Main declarations

- `Papers.arxiv_2508_02818.limitRatioFour`,
  `Papers.arxiv_2508_02818.limitRatioFour_def`: limiting closeness ratio expression in terms of
  $(D_{21}, D_{31}, D_{32}, d_a, d_b, k, m)$.
- `Papers.arxiv_2508_02818.lem14`: uniform asymptotic bound
  $|R_4 - \mathrm{limitRatioFour}| \le C_0 / \alpha_1^2$ whenever $D_{21}, D_{31}, D_{32} \le 5$.
- `Papers.arxiv_2508_02818.limitRatioFour_max_case`: exact evaluation
  `limitRatioFour 1 3 4 1 1 6 4 = optimalRatioConst`.
- `Papers.arxiv_2508_02818.fortyOne_div_thousand_lt_optimalRatioConst`: strict inequality
  $41 / 1000 < \mathrm{optimalRatioConst}$.
- `Papers.arxiv_2508_02818.limitRatioFour_le_of_sq_bounds`: monotonicity criterion bounding
  `limitRatioFour` by $41 / 1000$ from rational square brackets around $k m / (d_a d_b)$.
- `Papers.arxiv_2508_02818.limitRatioFour_le_fortyOne_div_thousand`: upper bound
  $\mathrm{limitRatioFour} \le 41 / 1000$ for all $23$ non-maximal tuples in `solvablePellParams`.
- `Papers.arxiv_2508_02818.limitRatioFour_le_optimal`: global upper bound
  $\mathrm{limitRatioFour} \le \mathrm{optimalRatioConst}$ across all tuples in
  `solvablePellParams`.

## Source correspondence

- `4CloseFactors.tex` (`arXiv:2508.02818v1`):
  - Section 8 (`\label{lem14}`, lines 908--954): `limitRatioFour`,
    `limitRatioFour_def`, `lem14`.
  - Section 9 (Table 17, lines 958--1020): `limitRatioFour_max_case`,
    `fortyOne_div_thousand_lt_optimalRatioConst`, `limitRatioFour_le_of_sq_bounds`,
    `limitRatioFour_le_fortyOne_div_thousand`, `limitRatioFour_le_optimal`.

## Formalization notes

None in the formalized statements. Table 17 in `4CloseFactors.tex`
omits four solvable tuples from Tables 9 and 16 — $(2, 4, 3)$ with $(d_a, d_b, k, m) \in
\{(1, 1, 6, 1), (1, 2, 12, 1), (2, 1, 6, 2)\}$ and $(4, 5, 3, 4, 1, 5, 6)$ — all of which have
limiting ratio below $41 / 1000$; `limitRatioFour_le_fortyOne_div_thousand` and
`limitRatioFour_le_optimal` verify all $24$ tuples in `solvablePellParams`.
-/

@[expose] public section

namespace Papers.arxiv_2508_02818

/-! ### Limiting ratio formula -/

/-- Limiting closeness ratio associated with generalized Pell parameters
$(D_{21}, D_{31}, D_{32}, d_a, d_b, k, m)$. -/
noncomputable def limitRatioFour (D21 D31 D32 da db k m : ℤ) : ℝ :=
  let s := Real.sqrt ((k * m : ℝ) / (da * db : ℝ))
  let sinv := Real.sqrt ((da * db : ℝ) / (k * m : ℝ))
  ((m : ℝ) * ((D31 : ℝ) - D21) * ((D21 : ℝ) * s + (D32 : ℝ) * D31) *
    ((D21 : ℝ) + (D31 : ℝ) * sinv * ((D32 : ℝ) - D31 + D21))) /
  ((D21 : ℝ) * (D31 : ℝ) ^ 2 * (da : ℝ) * (s + D32) ^ 3)

/-- Unfolding identity for `limitRatioFour`. -/
theorem limitRatioFour_def (D21 D31 D32 da db k m : ℤ) :
    limitRatioFour D21 D31 D32 da db k m =
      let s := Real.sqrt ((k * m : ℝ) / (da * db : ℝ))
      let sinv := Real.sqrt ((da * db : ℝ) / (k * m : ℝ))
      ((m : ℝ) * ((D31 : ℝ) - D21) * ((D21 : ℝ) * s + (D32 : ℝ) * D31) *
        ((D21 : ℝ) + (D31 : ℝ) * sinv * ((D32 : ℝ) - D31 + D21))) /
      ((D21 : ℝ) * (D31 : ℝ) ^ 2 * (da : ℝ) * (s + D32) ^ 3) :=
  rfl

/-! ### Rational representation and asymptotic error bound -/

private def pellRatioNum (D21 D31 D32 da db k m t : ℝ) : ℝ :=
  (D31 - D21) * da *
    (D21 * k * t + da * D31 * D32) *
    (D21 * m + db * D31 * (D32 + D21 - D31) * t)

private def pellRatioDen (D21 D31 D32 da k t : ℝ) : ℝ :=
  D21 * D31 ^ 2 * (k * t + da * D32) ^ 3

private lemma eq_of_pos_of_sq_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hsq : x ^ 2 = y ^ 2) :
    x = y := by
  have hmul : (x - y) * (x + y) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hmul with h | h <;> linarith

private lemma limitRatioFour_eq_pellRatio (D21 D31 D32 da db k m : ℤ)
    (hda : 0 < da) (hdb : 0 < db) (hk : 0 < k) (hm : 0 < m) :
    limitRatioFour D21 D31 D32 da db k m =
      pellRatioNum D21 D31 D32 da db k m
          (Real.sqrt ((da * m : ℝ) / (db * k : ℝ))) /
        pellRatioDen D21 D31 D32 da k
          (Real.sqrt ((da * m : ℝ) / (db * k : ℝ))) := by
  have hdaR : (0 : ℝ) < da := Int.cast_pos.mpr hda
  have hdbR : (0 : ℝ) < db := Int.cast_pos.mpr hdb
  have hkR : (0 : ℝ) < k := Int.cast_pos.mpr hk
  have hmR : (0 : ℝ) < m := Int.cast_pos.mpr hm
  set s : ℝ := Real.sqrt ((k * m : ℝ) / (da * db : ℝ))
  set sinv : ℝ := Real.sqrt ((da * db : ℝ) / (k * m : ℝ))
  set t₂ : ℝ := Real.sqrt ((da * m : ℝ) / (db * k : ℝ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hsinv_pos : 0 < sinv := Real.sqrt_pos.mpr (by positivity)
  have ht₂_pos : 0 < t₂ := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = (k * m : ℝ) / (da * db : ℝ) := Real.sq_sqrt (by positivity)
  have hsinv_sq : sinv ^ 2 = (da * db : ℝ) / (k * m : ℝ) := Real.sq_sqrt (by positivity)
  have ht₂_sq : t₂ ^ 2 = (da * m : ℝ) / (db * k : ℝ) := Real.sq_sqrt (by positivity)
  have hkt₂ : (k : ℝ) * t₂ = (da : ℝ) * s := by
    refine eq_of_pos_of_sq_eq (by positivity) (by positivity) ?_
    calc
      ((k : ℝ) * t₂) ^ 2 = (k : ℝ) ^ 2 * t₂ ^ 2 := by ring
      _ = (k : ℝ) ^ 2 * ((da * m : ℝ) / (db * k : ℝ)) := by rw [ht₂_sq]
      _ = (da : ℝ) ^ 2 * ((k * m : ℝ) / (da * db : ℝ)) := by field_simp
      _ = (da : ℝ) ^ 2 * s ^ 2 := by rw [hs_sq]
      _ = ((da : ℝ) * s) ^ 2 := by ring
  have hdbt₂ : (db : ℝ) * t₂ = (m : ℝ) * sinv := by
    refine eq_of_pos_of_sq_eq (by positivity) (by positivity) ?_
    calc
      ((db : ℝ) * t₂) ^ 2 = (db : ℝ) ^ 2 * t₂ ^ 2 := by ring
      _ = (db : ℝ) ^ 2 * ((da * m : ℝ) / (db * k : ℝ)) := by rw [ht₂_sq]
      _ = (m : ℝ) ^ 2 * ((da * db : ℝ) / (k * m : ℝ)) := by field_simp
      _ = (m : ℝ) ^ 2 * sinv ^ 2 := by rw [hsinv_sq]
      _ = ((m : ℝ) * sinv) ^ 2 := by ring
  rw [limitRatioFour_def]
  dsimp only
  change _ / _ = pellRatioNum D21 D31 D32 da db k m t₂ / pellRatioDen D21 D31 D32 da k t₂
  rw [← mul_div_mul_left _ _ (pow_ne_zero 2 hdaR.ne')]
  congr 1
  · calc
      (da : ℝ) ^ 2 * ((m : ℝ) * ((D31 : ℝ) - D21) * ((D21 : ℝ) * s + (D32 : ℝ) * D31) *
          ((D21 : ℝ) + (D31 : ℝ) * sinv * ((D32 : ℝ) - D31 + D21)))
        = ((D31 : ℝ) - D21) * (da : ℝ) *
            ((D21 : ℝ) * ((da : ℝ) * s) + (da : ℝ) * D31 * D32) *
            ((D21 : ℝ) * m + ((m : ℝ) * sinv) * D31 * ((D32 : ℝ) + D21 - D31)) := by ring
      _ = pellRatioNum D21 D31 D32 da db k m t₂ := by
            rw [← hkt₂, ← hdbt₂, pellRatioNum]
            ring
  · calc
      (da : ℝ) ^ 2 * ((D21 : ℝ) * (D31 : ℝ) ^ 2 * (da : ℝ) * (s + D32) ^ 3)
        = (D21 : ℝ) * (D31 : ℝ) ^ 2 * ((da : ℝ) * s + (da : ℝ) * D32) ^ 3 := by ring
      _ = pellRatioDen D21 D31 D32 da k t₂ := by
            rw [← hkt₂, pellRatioDen]

private noncomputable def pellLipConst : ℝ :=
  (4 * 5 * (5 * 500 * 7600 + 127625 * 100)) * (5 * 25 * 25525 ^ 3) +
    (4 * 5 * 127625 * 7600) * (5 * 25 * 500 * (3 * 25525 ^ 2))

private lemma one_le_pellRatioDen {D21 D31 D32 da k t : ℝ}
    (hD21 : 1 ≤ D21) (hD31 : 1 ≤ D31) (hD32 : 1 ≤ D32) (hda : 1 ≤ da) (hk : 0 ≤ k)
    (ht : 0 ≤ t) :
    1 ≤ pellRatioDen D21 D31 D32 da k t := by
  rw [pellRatioDen]
  have hkt : 0 ≤ k * t := mul_nonneg hk ht
  have hda32 : 1 ≤ da * D32 := one_le_mul_of_one_le_of_one_le hda hD32
  have hlin : 1 ≤ k * t + da * D32 := by linarith
  have hcube : 1 ≤ (k * t + da * D32) ^ 3 := one_le_pow₀ hlin
  have hsq : 1 ≤ D31 ^ 2 := one_le_pow₀ hD31
  have h12 : 1 ≤ D21 * D31 ^ 2 := one_le_mul_of_one_le_of_one_le hD21 hsq
  exact one_le_mul_of_one_le_of_one_le h12 hcube

private lemma pellRatio_lip {D21 D31 D32 da db k m t₁ t₂ : ℝ}
    (hD21_lo : 1 ≤ D21) (hD21_lt : 1 ≤ D31 - D21) (hD31_hi : D31 ≤ 5)
    (hD32_lo : 1 ≤ D32) (hD32_hi : D32 ≤ 5) (htri : D31 < D32 + D21)
    (hda_lo : 1 ≤ da) (hda_hi : da ≤ 5) (hdb_lo : 1 ≤ db) (hdb_hi : db ≤ 5)
    (hk_lo : 1 ≤ k) (hk_hi : k ≤ 500) (hm_lo : 1 ≤ m) (hm_hi : m ≤ 500)
    (ht₂_lo : 0 ≤ t₂) (ht₂_le : t₂ ≤ t₁) (ht₁_hi : t₁ ≤ 51) :
    |pellRatioNum D21 D31 D32 da db k m t₁ / pellRatioDen D21 D31 D32 da k t₁ -
      pellRatioNum D21 D31 D32 da db k m t₂ / pellRatioDen D21 D31 D32 da k t₂| ≤
      pellLipConst * (t₁ - t₂) := by
  have hD21_hi : D21 ≤ 5 := by linarith
  have hD31_lo : 1 ≤ D31 := by linarith
  have hden₁ : 1 ≤ pellRatioDen D21 D31 D32 da k t₁ :=
    one_le_pellRatioDen hD21_lo hD31_lo hD32_lo hda_lo (by linarith) (by linarith)
  have hden₂ : 1 ≤ pellRatioDen D21 D31 D32 da k t₂ :=
    one_le_pellRatioDen hD21_lo hD31_lo hD32_lo hda_lo (by linarith) ht₂_lo
  have hden_prod : 1 ≤ pellRatioDen D21 D31 D32 da k t₁ * pellRatioDen D21 D31 D32 da k t₂ :=
    one_le_mul_of_one_le_of_one_le hden₁ hden₂
  have hden_pos : 0 < pellRatioDen D21 D31 D32 da k t₁ * pellRatioDen D21 D31 D32 da k t₂ := by
    linarith
  have hsub_eq :
      pellRatioNum D21 D31 D32 da db k m t₁ / pellRatioDen D21 D31 D32 da k t₁ -
        pellRatioNum D21 D31 D32 da db k m t₂ / pellRatioDen D21 D31 D32 da k t₂ =
      (pellRatioNum D21 D31 D32 da db k m t₁ * pellRatioDen D21 D31 D32 da k t₂ -
        pellRatioNum D21 D31 D32 da db k m t₂ * pellRatioDen D21 D31 D32 da k t₁) /
      (pellRatioDen D21 D31 D32 da k t₁ * pellRatioDen D21 D31 D32 da k t₂) := by
    field_simp
  rw [hsub_eq, abs_div, abs_of_pos hden_pos]
  have hdiv_le :
      |pellRatioNum D21 D31 D32 da db k m t₁ * pellRatioDen D21 D31 D32 da k t₂ -
        pellRatioNum D21 D31 D32 da db k m t₂ * pellRatioDen D21 D31 D32 da k t₁| /
      (pellRatioDen D21 D31 D32 da k t₁ * pellRatioDen D21 D31 D32 da k t₂) ≤
      |pellRatioNum D21 D31 D32 da db k m t₁ * pellRatioDen D21 D31 D32 da k t₂ -
        pellRatioNum D21 D31 D32 da db k m t₂ * pellRatioDen D21 D31 D32 da k t₁| :=
    div_le_self (abs_nonneg _) hden_prod
  refine hdiv_le.trans ?_
  set P₁ : ℝ → ℝ := fun t ↦ D21 * k * t + da * D31 * D32
  set P₂ : ℝ → ℝ := fun t ↦ D21 * m + db * D31 * (D32 + D21 - D31) * t
  set Q : ℝ → ℝ := fun t ↦ k * t + da * D32
  have hnum_diff :
      pellRatioNum D21 D31 D32 da db k m t₁ - pellRatioNum D21 D31 D32 da db k m t₂ =
        (D31 - D21) * da * (D21 * k * P₂ t₁ + P₁ t₂ * (db * D31 * (D32 + D21 - D31))) *
          (t₁ - t₂) := by
    simp only [pellRatioNum, P₁, P₂]
    ring
  have hden_diff :
      pellRatioDen D21 D31 D32 da k t₁ - pellRatioDen D21 D31 D32 da k t₂ =
        D21 * D31 ^ 2 * k * (Q t₁ ^ 2 + Q t₁ * Q t₂ + Q t₂ ^ 2) * (t₁ - t₂) := by
    simp only [pellRatioDen, Q]
    ring
  have hcross_eq :
      pellRatioNum D21 D31 D32 da db k m t₁ * pellRatioDen D21 D31 D32 da k t₂ -
        pellRatioNum D21 D31 D32 da db k m t₂ * pellRatioDen D21 D31 D32 da k t₁ =
      (pellRatioNum D21 D31 D32 da db k m t₁ - pellRatioNum D21 D31 D32 da db k m t₂) *
        pellRatioDen D21 D31 D32 da k t₂ -
      pellRatioNum D21 D31 D32 da db k m t₂ *
        (pellRatioDen D21 D31 D32 da k t₁ - pellRatioDen D21 D31 D32 da k t₂) := by
    ring
  have hP₁_nonneg : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ P₁ t := fun ht ↦ by positivity
  have hP₂_nonneg : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ P₂ t := fun {t} ht ↦ by
    have htri' : 0 ≤ D32 + D21 - D31 := by linarith
    positivity
  have hQ_nonneg : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ Q t := fun ht ↦ by positivity
  have hP₁_ub : ∀ {t : ℝ}, 0 ≤ t → t ≤ 51 → P₁ t ≤ 127625 := fun {t} ht ht51 ↦ by
    dsimp only [P₁]
    have h1 : D21 * k * t ≤ 5 * 500 * 51 := by gcongr
    have h2 : da * D31 * D32 ≤ 5 * 5 * 5 := by gcongr
    linarith
  have hP₂_ub : ∀ {t : ℝ}, 0 ≤ t → t ≤ 51 → P₂ t ≤ 7600 := fun {t} ht ht51 ↦ by
    dsimp only [P₂]
    have htri_nonneg : 0 ≤ D32 + D21 - D31 := by linarith
    have htri_ub : D32 + D21 - D31 ≤ 4 := by linarith
    have h1 : D21 * m ≤ 5 * 500 := by gcongr
    have h2 : db * D31 * (D32 + D21 - D31) * t ≤ 5 * 5 * 4 * 51 := by gcongr
    linarith
  have hQ_ub : ∀ {t : ℝ}, 0 ≤ t → t ≤ 51 → Q t ≤ 25525 := fun {t} ht ht51 ↦ by
    dsimp only [Q]
    have h1 : k * t ≤ 500 * 51 := by gcongr
    have h2 : da * D32 ≤ 5 * 5 := by gcongr
    linarith
  have ht₁_nonneg : 0 ≤ t₁ := by linarith
  have ht₂_ub : t₂ ≤ 51 := by linarith
  have hnum₂_nonneg : 0 ≤ pellRatioNum D21 D31 D32 da db k m t₂ := by
    rw [pellRatioNum]
    have h1 : 0 ≤ D31 - D21 := by linarith
    have h2 := hP₁_nonneg ht₂_lo
    have h3 := hP₂_nonneg ht₂_lo
    positivity
  have hnum₂_ub : pellRatioNum D21 D31 D32 da db k m t₂ ≤ 4 * 5 * 127625 * 7600 := by
    rw [pellRatioNum]
    have h1 : D31 - D21 ≤ 4 := by linarith
    have h2 : 0 ≤ D31 - D21 := by linarith
    have h3 := hP₁_nonneg ht₂_lo
    have h4 := hP₁_ub ht₂_lo ht₂_ub
    have h5 := hP₂_nonneg ht₂_lo
    have h6 := hP₂_ub ht₂_lo ht₂_ub
    gcongr
  have hden₂_ub : pellRatioDen D21 D31 D32 da k t₂ ≤ 5 * 25 * 25525 ^ 3 := by
    rw [pellRatioDen]
    have hQ2 := hQ_nonneg ht₂_lo
    have hQ2_ub := hQ_ub ht₂_lo ht₂_ub
    have h31_sq : D31 ^ 2 ≤ 25 := by nlinarith only [hD31_lo, hD31_hi]
    have hQ_cube : Q t₂ ^ 3 ≤ 25525 ^ 3 := by gcongr
    have h12 : D21 * D31 ^ 2 ≤ 5 * 25 := by gcongr
    exact mul_le_mul h12 hQ_cube (by positivity) (by positivity)
  have hnum_lip :
      |pellRatioNum D21 D31 D32 da db k m t₁ - pellRatioNum D21 D31 D32 da db k m t₂| ≤
        (4 * 5 * (5 * 500 * 7600 + 127625 * 100)) * (t₁ - t₂) := by
    rw [hnum_diff]
    have hdiff_nonneg : 0 ≤ D31 - D21 := by linarith
    have htri_nonneg : 0 ≤ D32 + D21 - D31 := by linarith
    have ht_nonneg : 0 ≤ t₁ - t₂ := by linarith
    have hP2_1 := hP₂_nonneg ht₁_nonneg
    have hP1_2 := hP₁_nonneg ht₂_lo
    rw [abs_of_nonneg (by positivity)]
    have h1 : D31 - D21 ≤ 4 := by linarith
    have h2 : P₂ t₁ ≤ 7600 := hP₂_ub ht₁_nonneg ht₁_hi
    have h3 : P₁ t₂ ≤ 127625 := hP₁_ub ht₂_lo ht₂_ub
    have h4 : db * D31 * (D32 + D21 - D31) ≤ 100 := by
      have htri_ub : D32 + D21 - D31 ≤ 4 := by linarith
      have hmul4 : db * D31 * (D32 + D21 - D31) ≤ 5 * 5 * 4 := by gcongr
      linarith
    gcongr
  have hden_lip :
      |pellRatioDen D21 D31 D32 da k t₁ - pellRatioDen D21 D31 D32 da k t₂| ≤
        (5 * 25 * 500 * (3 * 25525 ^ 2)) * (t₁ - t₂) := by
    rw [hden_diff]
    have ht_nonneg : 0 ≤ t₁ - t₂ := by linarith
    have hQ1 := hQ_nonneg ht₁_nonneg
    have hQ2 := hQ_nonneg ht₂_lo
    rw [abs_of_nonneg (by positivity)]
    have hQ1_ub : Q t₁ ≤ 25525 := hQ_ub ht₁_nonneg ht₁_hi
    have hQ2_ub : Q t₂ ≤ 25525 := hQ_ub ht₂_lo ht₂_ub
    have hQ_sum : Q t₁ ^ 2 + Q t₁ * Q t₂ + Q t₂ ^ 2 ≤ 3 * 25525 ^ 2 := by
      nlinarith only [hQ1, hQ2, hQ1_ub, hQ2_ub]
    have h31_sq : D31 ^ 2 ≤ 25 := by nlinarith only [hD31_lo, hD31_hi]
    have h12 : D21 * D31 ^ 2 ≤ 5 * 25 := by gcongr
    have h12k : D21 * D31 ^ 2 * k ≤ 5 * 25 * 500 := by gcongr
    have h12kQ :
        D21 * D31 ^ 2 * k * (Q t₁ ^ 2 + Q t₁ * Q t₂ + Q t₂ ^ 2) ≤
          5 * 25 * 500 * (3 * 25525 ^ 2) :=
      mul_le_mul h12k hQ_sum (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right h12kQ ht_nonneg
  have hden₂_pos : 0 < pellRatioDen D21 D31 D32 da k t₂ := by linarith
  calc
    |pellRatioNum D21 D31 D32 da db k m t₁ * pellRatioDen D21 D31 D32 da k t₂ -
      pellRatioNum D21 D31 D32 da db k m t₂ * pellRatioDen D21 D31 D32 da k t₁|
      = |(pellRatioNum D21 D31 D32 da db k m t₁ - pellRatioNum D21 D31 D32 da db k m t₂) *
          pellRatioDen D21 D31 D32 da k t₂ -
        pellRatioNum D21 D31 D32 da db k m t₂ *
          (pellRatioDen D21 D31 D32 da k t₁ - pellRatioDen D21 D31 D32 da k t₂)| := by
          rw [hcross_eq]
    _ ≤ |(pellRatioNum D21 D31 D32 da db k m t₁ - pellRatioNum D21 D31 D32 da db k m t₂) *
          pellRatioDen D21 D31 D32 da k t₂| +
        |pellRatioNum D21 D31 D32 da db k m t₂ *
          (pellRatioDen D21 D31 D32 da k t₁ - pellRatioDen D21 D31 D32 da k t₂)| :=
          abs_sub _ _
    _ = |pellRatioNum D21 D31 D32 da db k m t₁ - pellRatioNum D21 D31 D32 da db k m t₂| *
          pellRatioDen D21 D31 D32 da k t₂ +
        pellRatioNum D21 D31 D32 da db k m t₂ *
          |pellRatioDen D21 D31 D32 da k t₁ - pellRatioDen D21 D31 D32 da k t₂| := by
          rw [abs_mul, abs_mul, abs_of_pos hden₂_pos, abs_of_nonneg hnum₂_nonneg]
    _ ≤ ((4 * 5 * (5 * 500 * 7600 + 127625 * 100)) * (t₁ - t₂)) * (5 * 25 * 25525 ^ 3) +
        (4 * 5 * 127625 * 7600) * ((5 * 25 * 500 * (3 * 25525 ^ 2)) * (t₁ - t₂)) := by
          gcongr
    _ = pellLipConst * (t₁ - t₂) := by
          rw [pellLipConst]
          ring

private lemma lem14_real_bound {D21 D31 D32 da db k m a1 b1 : ℝ}
    (hD21_lo : 1 ≤ D21) (hD21_lt : 1 ≤ D31 - D21) (hD31_hi : D31 ≤ 5)
    (hD32_lo : 1 ≤ D32) (hD32_hi : D32 ≤ 5) (htri : D31 < D32 + D21)
    (hda_lo : 1 ≤ da) (hda_hi : da ≤ 5) (hdb_lo : 1 ≤ db) (hdb_hi : db ≤ 5)
    (hk_lo : 1 ≤ k) (hk_hi : k ≤ 500) (hm_lo : 1 ≤ m) (hm_hi : m ≤ 500)
    (ha1_lo : 1 ≤ a1) (hb1_lo : 1 ≤ b1)
    (hpell : db * k * b1 ^ 2 - da * m * a1 ^ 2 = D31 * (D31 - D21)) :
    |pellRatioNum D21 D31 D32 da db k m (b1 / a1) / pellRatioDen D21 D31 D32 da k (b1 / a1) -
      pellRatioNum D21 D31 D32 da db k m (Real.sqrt ((da * m) / (db * k))) /
        pellRatioDen D21 D31 D32 da k (Real.sqrt ((da * m) / (db * k)))| ≤
      1000 * pellLipConst / a1 ^ 2 := by
  have hD31_pos : 0 < D31 := by linarith
  have hdiff_pos : 0 < D31 - D21 := by linarith
  set t₁ : ℝ := b1 / a1
  set t₂ : ℝ := Real.sqrt ((da * m) / (db * k))
  have ht₁_pos : 0 < t₁ := by positivity
  have ht₂_pos : 0 < t₂ := Real.sqrt_pos.mpr (by positivity)
  have ht₂_sq : t₂ ^ 2 = (da * m) / (db * k) := Real.sq_sqrt (by positivity)
  have hsq_diff : t₁ ^ 2 - t₂ ^ 2 = (D31 * (D31 - D21)) / (db * k * a1 ^ 2) := by
    dsimp only [t₁]
    rw [ht₂_sq]
    field_simp
    linear_combination hpell
  have hsq_diff_pos : 0 < t₁ ^ 2 - t₂ ^ 2 := by
    rw [hsq_diff]
    positivity
  have ht₂_lt_t₁ : t₂ < t₁ := by
    have hmul : (t₁ - t₂) * (t₁ + t₂) = t₁ ^ 2 - t₂ ^ 2 := by ring
    nlinarith only [ht₁_pos, ht₂_pos, hsq_diff_pos, hmul]
  have ht₁_ub : t₁ ≤ 51 := by
    have ht₂_sq_ub : t₂ ^ 2 ≤ 2500 := by
      rw [ht₂_sq]
      have hnum : da * m ≤ 2500 := by nlinarith only [hda_lo, hda_hi, hm_lo, hm_hi]
      have hden : 1 ≤ db * k := one_le_mul_of_one_le_of_one_le hdb_lo hk_lo
      have hdiv : (da * m) / (db * k) ≤ 2500 / 1 :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
      linarith
    have hrem_ub : (D31 * (D31 - D21)) / (db * k * a1 ^ 2) ≤ 20 := by
      have hdiff_ub : D31 - D21 ≤ 4 := by linarith
      have hnum : D31 * (D31 - D21) ≤ 20 := by
        nlinarith only [hD31_pos, hD31_hi, hdiff_pos, hdiff_ub]
      have hden : 1 ≤ db * k * a1 ^ 2 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hdb_lo hk_lo)
          (one_le_pow₀ ha1_lo)
      have hdiv : (D31 * (D31 - D21)) / (db * k * a1 ^ 2) ≤ 20 / 1 :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
      linarith
    have ht₁_sq_ub : t₁ ^ 2 ≤ 51 ^ 2 := by linarith
    nlinarith only [ht₁_pos, ht₁_sq_ub]
  have ht₂_lb : 1 / 50 ≤ t₂ := by
    have ht₂_sq_lb : (1 / 50 : ℝ) ^ 2 ≤ t₂ ^ 2 := by
      rw [ht₂_sq]
      have hnum : 1 ≤ da * m := one_le_mul_of_one_le_of_one_le hda_lo hm_lo
      have hden : db * k ≤ 2500 := by nlinarith only [hdb_lo, hdb_hi, hk_lo, hk_hi]
      have hdiv : (1 : ℝ) / 2500 ≤ (da * m) / (db * k) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
      linarith
    nlinarith only [ht₂_pos, ht₂_sq_lb]
  have htdiff_ub : t₁ - t₂ ≤ 1000 / a1 ^ 2 := by
    have hnum_ub : (D31 * (D31 - D21)) / (db * k * a1 ^ 2) ≤ 20 / a1 ^ 2 := by
      have hdiff_ub : D31 - D21 ≤ 4 := by linarith
      have hnum : D31 * (D31 - D21) ≤ 20 := by
        nlinarith only [hD31_pos, hD31_hi, hdiff_pos, hdiff_ub]
      have hden : 1 ≤ db * k := one_le_mul_of_one_le_of_one_le hdb_lo hk_lo
      have hden_le : a1 ^ 2 ≤ db * k * a1 ^ 2 := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right hden (sq_nonneg a1)
      calc
        (D31 * (D31 - D21)) / (db * k * a1 ^ 2)
          ≤ 20 / (db * k * a1 ^ 2) := div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ 20 / a1 ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le
    have hsum_lb : (1 / 50 : ℝ) ≤ t₁ + t₂ := by linarith
    have htdiff_eq : t₁ - t₂ = (t₁ ^ 2 - t₂ ^ 2) / (t₁ + t₂) := by
      field_simp
      ring
    rw [htdiff_eq, hsq_diff]
    calc
      ((D31 * (D31 - D21)) / (db * k * a1 ^ 2)) / (t₁ + t₂)
        ≤ (20 / a1 ^ 2) / (1 / 50 : ℝ) :=
          div_le_div₀ (by positivity) hnum_ub (by norm_num) hsum_lb
      _ = 1000 / a1 ^ 2 := by ring
  have hlip := pellRatio_lip hD21_lo hD21_lt hD31_hi hD32_lo hD32_hi htri
    hda_lo hda_hi hdb_lo hdb_hi hk_lo hk_hi hm_lo hm_hi ht₂_pos.le ht₂_lt_t₁.le ht₁_ub
  have hlip_nonneg : 0 ≤ pellLipConst := by
    rw [pellLipConst]
    norm_num
  calc
    |pellRatioNum D21 D31 D32 da db k m t₁ / pellRatioDen D21 D31 D32 da k t₁ -
      pellRatioNum D21 D31 D32 da db k m t₂ / pellRatioDen D21 D31 D32 da k t₂|
      ≤ pellLipConst * (t₁ - t₂) := hlip
    _ ≤ pellLipConst * (1000 / a1 ^ 2) := mul_le_mul_of_nonneg_left htdiff_ub hlip_nonneg
    _ = 1000 * pellLipConst / a1 ^ 2 := by ring

/-- Asymptotic approximation of `ratioFour A a` by `limitRatioFour` with $O(\alpha_1^{-2})$ error
whenever all three skews are at most $5$. -/
theorem lem14 :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (n A B : ℤ) (a b : Fin 3 → ℤ) (C : ℝ),
        CloseFactorizations 4 n A B a b C →
        skew (k := 4) a b 1 0 ≤ 5 →
        skew (k := 4) a b 2 0 ≤ 5 →
        skew (k := 4) a b 2 1 ≤ 5 →
        |ratioFour A a -
          limitRatioFour (skew (k := 4) a b 1 0) (skew (k := 4) a b 2 0)
            (skew (k := 4) a b 2 1) (da a) (db b) (pellK a b) (pellM a b)| ≤
          C₀ / (alpha1 a : ℝ) ^ 2 := by
  refine ⟨1000 * pellLipConst, by rw [pellLipConst]; norm_num,
    fun n A B a b C h h21_le h31_le h32_le ↦ ?_⟩
  have h21_pos : 0 < skew (k := 4) a b 1 0 := skew_pos h (by decide : (0 : Fin 3) < 1)
  have h31_pos : 0 < skew (k := 4) a b 2 0 := skew_pos h (by decide : (0 : Fin 3) < 2)
  have h32_pos : 0 < skew (k := 4) a b 2 1 := skew_pos h (by decide : (1 : Fin 3) < 2)
  have h4 : skew (k := 4) a b 1 0 < skew (k := 4) a b 2 0 := lem4 h
  have h5 : skew (k := 4) a b 2 0 < skew (k := 4) a b 2 1 + skew (k := 4) a b 1 0 := lem5 h
  have hda_pos : 1 ≤ da a := one_le_da h
  have hdb_pos : 1 ≤ db b := one_le_db h
  have ha1_pos : 1 ≤ alpha1 a := one_le_alpha1 h
  have hb1_pos : 1 ≤ beta1 b := one_le_beta1 h
  have hk_pos : 1 ≤ pellK a b := one_le_pellK h
  have hm_pos : 1 ≤ pellM a b := one_le_pellM h
  have hdadb_le : da a * db b ≤ 5 := by
    have hle : da a * db b ≤ skew (k := 4) a b 1 0 :=
      Int.le_of_dvd h21_pos (da_mul_db_dvd_D21 h)
    omega
  have hda_le : da a ≤ 5 := by nlinarith
  have hdb_le : db b ≤ 5 := by nlinarith
  have hkm_le : pellK a b * pellM a b ≤ 500 := by
    have hkm := D21_mul_pellK_mul_pellM h
    have htri : skew (k := 4) a b 2 1 + skew (k := 4) a b 1 0 - skew (k := 4) a b 2 0 ≤ 4 := by
      omega
    have htri_pos :
        0 < skew (k := 4) a b 2 1 + skew (k := 4) a b 1 0 - skew (k := 4) a b 2 0 := by
      omega
    have h12 : da a * db b * skew (k := 4) a b 2 1 ≤ 25 :=
      mul_le_mul hdadb_le h32_le h32_pos.le (by omega)
    have h123 : da a * db b * skew (k := 4) a b 2 1 * skew (k := 4) a b 2 0 ≤ 125 :=
      mul_le_mul h12 h31_le h31_pos.le (by omega)
    have hrhs :
        da a * db b * skew (k := 4) a b 2 1 * skew (k := 4) a b 2 0 *
          (skew (k := 4) a b 2 1 + skew (k := 4) a b 1 0 - skew (k := 4) a b 2 0) ≤ 500 :=
      mul_le_mul h123 htri htri_pos.le (by omega)
    have hlhs : pellK a b * pellM a b ≤ skew (k := 4) a b 1 0 * pellK a b * pellM a b := by
      calc
        pellK a b * pellM a b
          = 1 * (pellK a b * pellM a b) := (one_mul _).symm
        _ ≤ skew (k := 4) a b 1 0 * (pellK a b * pellM a b) :=
            mul_le_mul_of_nonneg_right (by omega) (by positivity)
        _ = skew (k := 4) a b 1 0 * pellK a b * pellM a b := by ring
    omega
  have hk_le : pellK a b ≤ 500 := by nlinarith
  have hm_le : pellM a b ≤ 500 := by nlinarith
  have hratio_eq :
      ratioFour A a =
        pellRatioNum (skew (k := 4) a b 1 0) (skew (k := 4) a b 2 0)
            (skew (k := 4) a b 2 1) (da a) (db b) (pellK a b) (pellM a b)
            ((beta1 b : ℝ) / (alpha1 a : ℝ)) /
          pellRatioDen (skew (k := 4) a b 1 0) (skew (k := 4) a b 2 0)
            (skew (k := 4) a b 2 1) (da a) (pellK a b)
            ((beta1 b : ℝ) / (alpha1 a : ℝ)) := by
    rw [ratioFour_exact_pell h, pellRatioNum, pellRatioDen]
  have hlimit_eq :
      limitRatioFour (skew (k := 4) a b 1 0) (skew (k := 4) a b 2 0)
          (skew (k := 4) a b 2 1) (da a) (db b) (pellK a b) (pellM a b) =
        pellRatioNum (skew (k := 4) a b 1 0) (skew (k := 4) a b 2 0)
            (skew (k := 4) a b 2 1) (da a) (db b) (pellK a b) (pellM a b)
            (Real.sqrt ((da a * pellM a b : ℝ) / (db b * pellK a b : ℝ))) /
          pellRatioDen (skew (k := 4) a b 1 0) (skew (k := 4) a b 2 0)
            (skew (k := 4) a b 2 1) (da a) (pellK a b)
            (Real.sqrt ((da a * pellM a b : ℝ) / (db b * pellK a b : ℝ))) :=
    limitRatioFour_eq_pellRatio _ _ _ _ _ _ _ hda_pos hdb_pos hk_pos hm_pos
  rw [hratio_eq, hlimit_eq]
  exact lem14_real_bound
    (by exact_mod_cast (by omega : 1 ≤ skew (k := 4) a b 1 0))
    (by exact_mod_cast (by omega : 1 ≤ skew (k := 4) a b 2 0 - skew (k := 4) a b 1 0))
    (by exact_mod_cast h31_le)
    (by exact_mod_cast (by omega : 1 ≤ skew (k := 4) a b 2 1))
    (by exact_mod_cast h32_le) (by exact_mod_cast h5)
    (by exact_mod_cast hda_pos) (by exact_mod_cast hda_le)
    (by exact_mod_cast hdb_pos) (by exact_mod_cast hdb_le)
    (by exact_mod_cast hk_pos) (by exact_mod_cast hk_le)
    (by exact_mod_cast hm_pos) (by exact_mod_cast hm_le)
    (by exact_mod_cast ha1_pos) (by exact_mod_cast hb1_pos)
    (by exact_mod_cast pell_eq h)

/-! ### Maximal limiting ratio and Table 17 case bounds -/

/-- Exact evaluation of `limitRatioFour` at the extremal parameter tuple $(1, 3, 4, 1, 1, 6, 4)$. -/
theorem limitRatioFour_max_case :
    limitRatioFour 1 3 4 1 1 6 4 = optimalRatioConst := by
  rw [limitRatioFour_def, optimalRatioConst_def]
  have hs24 : Real.sqrt (((6 : ℤ) * (4 : ℤ) : ℝ) / ((1 : ℤ) * (1 : ℤ) : ℝ)) =
      2 * Real.sqrt 6 := by
    have h24 : (((6 : ℤ) * (4 : ℤ) : ℝ) / ((1 : ℤ) * (1 : ℤ) : ℝ)) = 2 ^ 2 * 6 := by
      norm_num
    rw [h24, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsinv : Real.sqrt (((1 : ℤ) * (1 : ℤ) : ℝ) / ((6 : ℤ) * (4 : ℤ) : ℝ)) =
      (2 * Real.sqrt 6)⁻¹ := by
    have h124 : (((1 : ℤ) * (1 : ℤ) : ℝ) / ((6 : ℤ) * (4 : ℤ) : ℝ)) =
        (((6 : ℤ) * (4 : ℤ) : ℝ) / ((1 : ℤ) * (1 : ℤ) : ℝ))⁻¹ := by
      norm_num
    rw [h124, Real.sqrt_inv, hs24]
  dsimp only
  rw [hs24, hsinv]
  have hs6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hne1 : (2 * Real.sqrt 6) ≠ 0 := by positivity
  have hne2 : (2 + Real.sqrt 6) ≠ 0 := by positivity
  have hne3 : (2 * Real.sqrt 6 + ((4 : ℤ) : ℝ)) ≠ 0 := by positivity
  have hsq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 6 ^ 3 = 6 * Real.sqrt 6 := by linear_combination Real.sqrt 6 * hsq
  have hs4 : Real.sqrt 6 ^ 4 = 36 := by linear_combination (Real.sqrt 6 ^ 2 + 6) * hsq
  have hs5 : Real.sqrt 6 ^ 5 = 36 * Real.sqrt 6 := by
    linear_combination (Real.sqrt 6 ^ 3 + 6 * Real.sqrt 6) * hsq
  field_simp
  ring_nf
  rw [hsq, hs3, hs4, hs5]
  ring

/-- Strict lower bound $41 / 1000 < \mathrm{optimalRatioConst}$. -/
theorem fortyOne_div_thousand_lt_optimalRatioConst :
    (41 : ℝ) / 1000 < optimalRatioConst := by
  rw [optimalRatioConst_def]
  have hs_lo : 2 < Real.sqrt 6 := Real.lt_sqrt_of_sq_lt (by norm_num : (2 : ℝ) ^ 2 < 6)
  have hs_hi : Real.sqrt 6 < 5 / 2 :=
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 5 / 2)).mpr (by norm_num)
  have hnum : (8 : ℝ) < 6 + Real.sqrt 6 := by linarith
  have hden_pos : 0 < 9 * (2 + Real.sqrt 6) ^ 2 := by positivity
  have hden_hi : 9 * (2 + Real.sqrt 6) ^ 2 < 729 / 4 := by nlinarith
  have hcmp : (41 : ℝ) / 1000 < 32 / 729 := by norm_num
  have hdiv : (32 : ℝ) / 729 < (6 + Real.sqrt 6) / (9 * (2 + Real.sqrt 6) ^ 2) := by
    calc
      (32 : ℝ) / 729 = 8 / (729 / 4) := by norm_num
      _ < (6 + Real.sqrt 6) / (9 * (2 + Real.sqrt 6) ^ 2) :=
          div_lt_div₀ hnum hden_hi.le (by positivity) hden_pos
  exact hcmp.trans hdiv

private lemma limitRatioFour_div_eq (D21 D31 D32 da m s : ℝ)
    (hD21 : D21 ≠ 0) (hD31 : D31 ≠ 0) (hda : da ≠ 0) (hs : s ≠ 0) (hs32 : s + D32 ≠ 0) :
    (m * (D31 - D21) * (D21 * s + D32 * D31) *
        (D21 + D31 * (1 / s) * (D32 - D31 + D21))) /
      (D21 * D31 ^ 2 * da * (s + D32) ^ 3) =
      (m * (D31 - D21) * (D21 * s + D32 * D31) *
        (D21 * s + D31 * (D32 - D31 + D21))) /
      (D21 * D31 ^ 2 * da * s * (s + D32) ^ 3) := by
  field_simp

/-- General monotonicity criterion bounding `limitRatioFour` by $41 / 1000$ from rational or real
square bounds $q_1^2 \le k m / (d_a d_b) \le q_2^2$. -/
theorem limitRatioFour_le_of_sq_bounds (D21 D31 D32 da db k m : ℤ) (q₁ q₂ : ℝ)
    (hD21 : 0 < D21) (hD21_lt : D21 < D31) (htri : D31 < D32 + D21)
    (hda : 0 < da) (hdb : 0 < db) (hk : 0 < k) (hm : 0 < m)
    (hq₁ : 0 < q₁) (hq₂ : 0 ≤ q₂)
    (hlo : q₁ ^ 2 ≤ (k * m : ℝ) / (da * db : ℝ))
    (hhi : (k * m : ℝ) / (da * db : ℝ) ≤ q₂ ^ 2)
    (hbound : ((m : ℝ) * (D31 - D21) * (D21 * q₂ + D32 * D31) *
        (D21 * q₂ + D31 * (D32 - D31 + D21))) /
      ((D21 : ℝ) * D31 ^ 2 * da * q₁ * (q₁ + D32) ^ 3) ≤ 41 / 1000) :
    limitRatioFour D21 D31 D32 da db k m ≤ 41 / 1000 := by
  have hD21R : (0 : ℝ) < D21 := Int.cast_pos.mpr hD21
  have hD31R : (0 : ℝ) < D31 := Int.cast_pos.mpr (by omega)
  have hD32R : (0 : ℝ) < D32 := Int.cast_pos.mpr (by omega)
  have hdiff1 : (0 : ℝ) < (D31 : ℝ) - D21 := by exact_mod_cast (by omega : 0 < D31 - D21)
  have hdiff2 : (0 : ℝ) < (D32 : ℝ) - D31 + D21 := by
    exact_mod_cast (by omega : 0 < D32 - D31 + D21)
  have hdaR : (0 : ℝ) < da := Int.cast_pos.mpr hda
  have hdbR : (0 : ℝ) < db := Int.cast_pos.mpr hdb
  have hkR : (0 : ℝ) < k := Int.cast_pos.mpr hk
  have hmR : (0 : ℝ) < m := Int.cast_pos.mpr hm
  set r : ℝ := (k * m : ℝ) / (da * db : ℝ)
  set s : ℝ := Real.sqrt r
  have hr_pos : 0 < r := by positivity
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hr_pos
  have hsinv_eq : Real.sqrt ((da * db : ℝ) / (k * m : ℝ)) = 1 / s := by
    have hinv : ((da * db : ℝ) / (k * m : ℝ)) = r⁻¹ := by
      dsimp only [r]
      rw [inv_div]
    rw [hinv, Real.sqrt_inv, one_div]
  have hq₁_le_s : q₁ ≤ s := Real.le_sqrt_of_sq_le hlo
  have hs_le_q₂ : s ≤ q₂ := Real.sqrt_le_iff.mpr ⟨hq₂, hhi⟩
  have hlim_eq :
      limitRatioFour D21 D31 D32 da db k m =
        ((m : ℝ) * (D31 - D21) * (D21 * s + D32 * D31) *
          (D21 * s + D31 * (D32 - D31 + D21))) /
        ((D21 : ℝ) * D31 ^ 2 * da * s * (s + D32) ^ 3) := by
    rw [limitRatioFour_def]
    dsimp only
    change ((m : ℝ) * ((D31 : ℝ) - D21) * ((D21 : ℝ) * s + (D32 : ℝ) * D31) *
        ((D21 : ℝ) + (D31 : ℝ) * Real.sqrt ((da * db : ℝ) / (k * m : ℝ)) *
          ((D32 : ℝ) - D31 + D21))) /
      ((D21 : ℝ) * (D31 : ℝ) ^ 2 * (da : ℝ) * (s + D32) ^ 3) = _
    rw [hsinv_eq]
    exact limitRatioFour_div_eq D21 D31 D32 da m s hD21R.ne' hD31R.ne' hdaR.ne' hs_pos.ne'
      (by positivity)
  rw [hlim_eq]
  have hnum_le :
      (m : ℝ) * (D31 - D21) * (D21 * s + D32 * D31) *
          (D21 * s + D31 * (D32 - D31 + D21)) ≤
        (m : ℝ) * (D31 - D21) * (D21 * q₂ + D32 * D31) *
          (D21 * q₂ + D31 * (D32 - D31 + D21)) := by
    have h1 : (D21 : ℝ) * s + D32 * D31 ≤ D21 * q₂ + D32 * D31 := by gcongr
    have h2 : (D21 : ℝ) * s + D31 * (D32 - D31 + D21) ≤
        D21 * q₂ + D31 * (D32 - D31 + D21) := by gcongr
    have h1_pos : 0 < (D21 : ℝ) * s + D32 * D31 := by positivity
    have h2_pos : 0 < (D21 : ℝ) * s + D31 * (D32 - D31 + D21) := by positivity
    have hm_pos : 0 < (m : ℝ) * (D31 - D21) := by positivity
    gcongr
  have hden_pos : 0 < (D21 : ℝ) * D31 ^ 2 * da * q₁ * (q₁ + D32) ^ 3 := by positivity
  have hden_le :
      (D21 : ℝ) * D31 ^ 2 * da * q₁ * (q₁ + D32) ^ 3 ≤
        (D21 : ℝ) * D31 ^ 2 * da * s * (s + D32) ^ 3 := by
    have hq_add_pos : 0 < q₁ + D32 := by positivity
    have hq_add_le : q₁ + D32 ≤ s + D32 := by gcongr
    have hcube : (q₁ + D32) ^ 3 ≤ (s + D32) ^ 3 := by gcongr
    have h1 : (D21 : ℝ) * D31 ^ 2 * da * q₁ ≤ (D21 : ℝ) * D31 ^ 2 * da * s := by gcongr
    exact mul_le_mul h1 hcube (by positivity) (by positivity)
  exact (div_le_div₀ (by positivity) hnum_le hden_pos hden_le).trans hbound

private lemma limitRatioFour_le_of_real_bounds (D21 D31 D32 da db k m : ℤ) (q₁ q₂ : ℝ)
    (hD21 : 0 < D21 := by norm_num) (hD21_lt : D21 < D31 := by norm_num)
    (htri : D31 < D32 + D21 := by norm_num)
    (hda : 0 < da := by norm_num) (hdb : 0 < db := by norm_num)
    (hk : 0 < k := by norm_num) (hm : 0 < m := by norm_num)
    (hq₁ : 0 < q₁ := by norm_num) (hq₂ : 0 ≤ q₂ := by norm_num)
    (hlo : q₁ ^ 2 ≤ (k * m : ℝ) / (da * db : ℝ) := by norm_num)
    (hhi : (k * m : ℝ) / (da * db : ℝ) ≤ q₂ ^ 2 := by norm_num)
    (hbound : ((m : ℝ) * (D31 - D21) * (D21 * q₂ + D32 * D31) *
        (D21 * q₂ + D31 * (D32 - D31 + D21))) /
      ((D21 : ℝ) * D31 ^ 2 * da * q₁ * (q₁ + D32) ^ 3) ≤ 41 / 1000 := by norm_num) :
    limitRatioFour D21 D31 D32 da db k m ≤ 41 / 1000 :=
  limitRatioFour_le_of_sq_bounds D21 D31 D32 da db k m q₁ q₂
    hD21 hD21_lt htri hda hdb hk hm hq₁ hq₂ hlo hhi hbound

/-- Upper bound `limitRatioFour ≤ 41 / 1000` for every non-maximal parameter tuple in
`solvablePellParams`. -/
theorem limitRatioFour_le_fortyOne_div_thousand
    (p : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)
    (hp : p ∈ solvablePellParams)
    (hne : p ≠ (1, 3, 4, 1, 1, 6, 4)) :
    limitRatioFour p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 ≤
      41 / 1000 := by
  rw [mem_solvablePellParams] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact limitRatioFour_le_of_real_bounds 1 2 4 1 1 6 4 (489 / 100) (49 / 10)
  · exact limitRatioFour_le_of_real_bounds 1 2 5 1 1 20 2 6 7
  · exact absurd rfl hne
  · exact limitRatioFour_le_of_real_bounds 1 4 5 1 1 8 5 (25 / 4) (13 / 2)
  · exact limitRatioFour_le_of_real_bounds 1 4 5 1 1 20 2 6 7
  · exact limitRatioFour_le_of_real_bounds 2 3 2 1 1 3 1 (17 / 10) (9 / 5)
  · exact limitRatioFour_le_of_real_bounds 2 3 2 1 2 6 1 (17 / 10) (9 / 5)
  · exact limitRatioFour_le_of_real_bounds 2 3 2 2 1 3 2 (17 / 10) (9 / 5)
  · exact limitRatioFour_le_of_real_bounds 2 3 4 1 1 6 3 4 5
  · exact limitRatioFour_le_of_real_bounds 2 4 3 1 1 6 1 2 (5 / 2)
  · exact limitRatioFour_le_of_real_bounds 2 4 3 1 2 12 1 2 (5 / 2)
  · exact limitRatioFour_le_of_real_bounds 2 4 3 2 1 6 2 2 (5 / 2)
  · exact limitRatioFour_le_of_real_bounds 2 4 5 2 1 12 5 5 6
  · exact limitRatioFour_le_of_real_bounds 3 4 2 3 1 4 2 (3 / 2) 2
  · exact limitRatioFour_le_of_real_bounds 3 4 3 1 1 4 2 (5 / 2) 3
  · exact limitRatioFour_le_of_real_bounds 3 4 3 1 1 8 1 2 3
  · exact limitRatioFour_le_of_real_bounds 3 4 3 1 3 12 2 (5 / 2) 3
  · exact limitRatioFour_le_of_real_bounds 3 4 3 3 1 4 6 (5 / 2) 3
  · exact limitRatioFour_le_of_real_bounds 3 4 5 3 1 16 5 5 6
  · exact limitRatioFour_le_of_real_bounds 4 5 2 2 1 5 1 (3 / 2) 2
  · exact limitRatioFour_le_of_real_bounds 4 5 2 4 1 5 2 (3 / 2) 2
  · exact limitRatioFour_le_of_real_bounds 4 5 3 1 2 15 1 2 3
  · exact limitRatioFour_le_of_real_bounds 4 5 3 2 1 5 3 2 3
  · exact limitRatioFour_le_of_real_bounds 4 5 3 4 1 5 6 2 3

/-- Global upper bound `limitRatioFour ≤ optimalRatioConst` across all $24$ parameter tuples in
`solvablePellParams`. -/
theorem limitRatioFour_le_optimal
    (p : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)
    (hp : p ∈ solvablePellParams) :
    limitRatioFour p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 ≤
      optimalRatioConst := by
  by_cases hmax : p = (1, 3, 4, 1, 1, 6, 4)
  · subst hmax
    exact limitRatioFour_max_case.le
  · exact (limitRatioFour_le_fortyOne_div_thousand p hp hmax).trans
      fortyOne_div_thousand_lt_optimalRatioConst.le

end Papers.arxiv_2508_02818

end

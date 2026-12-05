module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Alfredo Marín, Justo
   Puerto, "Exact Matrix Seriation through Mathematical Optimization: Stress and
   Effectiveness-Based Models", arXiv:2506.19821, https://arxiv.org/abs/2506.19821. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19821.EffectivenessDefs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Homogeneity Measure Bounds, Chessboard Characterization, and Stress Scaling

Formalization of the modified homogeneity measure properties (`\mathcal{H}_p(A)`) and
normalization/stress scaling results from `heatmaps_arxiv.tex`
(`arXiv:2506.19821`, Sections 1 and 2), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Homogeneity bounds**: `homogeneityMeasure_nonneg`, `homogeneityMeasure_eq_zero_of_const`,
  `homogeneityMeasure_le_one`, `homogeneityMeasure_mem_Icc`, `homogeneityMeasure_lt_one_of_refl`,
  `homogeneityMeasure_vonNeumann_lt_one`.
- **Punctured von Neumann characterizations**: `mem_punctureVN_iff`, `punctureVN_nonempty`,
  `homogeneityMeasure_punctureVN_eq_zero_iff`, `homogeneityMeasure_punctureVN_eq_one_iff`,
  `homogeneityMeasure_punctureVN_eq_one_iff_of_binary`.
- **Normalization and stress scaling**: `minmaxNormalizeMatrix_mem_Icc`,
  `paperNormalizeMatrix_mem_Icc`, `exists_one_lt_paperNormalizeMatrix_of_minEntry_neg`,
  `exists_paperNormalizeMatrix_lt_zero_of_maxEntry_neg`, `entryStress_shift_scale`,
  `totalStress_shift_scale`, `totalStress_eq_paperNormalizeMatrix`,
  `totalStress_eq_minmaxNormalizeMatrix`, and optimal seriation / minimum stress equivalences
  for both uncoordinated and coordinated stress seriation.

## Formalization Notes

- For reflexive neighborhoods such as `vonNeumannNeighborhood`, `homogeneityMeasure A N p < 1`
  holds strictly on `[0, 1]` matrices whenever `0 < p`; achieving `1` on chessboard matrices
  requires the punctured neighborhood `punctureNeighborhood (vonNeumannNeighborhood n m)`.
- The paper's transformation `(a_{ij} - a_{\min}) / a_{\max}` (`paperNormalizeMatrix`) maps
  entries into `[0, 1]` under `0 ≤ minEntry A` and `0 < maxEntry A`, whereas
  `minmaxNormalizeMatrix` unconditionally maps all matrix entries into `[0, 1]`.
-/

public section

namespace Papers.arxiv_2506_19821

open Finset

/-! ### Bounds and constancy for the modified homogeneity measure -/

section HomogeneityBounds

/-- The modified homogeneity measure is always nonnegative. -/
theorem homogeneityMeasure_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ) :
    0 ≤ homogeneityMeasure A N p := by
  rw [homogeneityMeasure_def]
  refine mul_nonneg (one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg m))) ?_
  refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ ?_
  refine mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) ?_
  exact Finset.sum_nonneg fun kl' _ ↦ Real.rpow_nonneg (abs_nonneg _) _

/-- A constant matrix has zero homogeneity measure whenever `p ≠ 0`. -/
theorem homogeneityMeasure_eq_zero_of_const {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) {p : ℝ} (hp : p ≠ 0)
    (hconst : ∀ i j i' j', A i j = A i' j') :
    homogeneityMeasure A N p = 0 := by
  rw [homogeneityMeasure_def]
  have hterm : ∀ k : Fin n, ∀ l : Fin m, ∀ kl' ∈ N (k, l),
      |A k l - A kl'.1 kl'.2| ^ p = 0 := by
    intro k l kl' _
    rw [hconst k l kl'.1 kl'.2, sub_self, abs_zero, Real.zero_rpow hp]
  have hsum : ∀ k : Fin n, ∀ l : Fin m,
      ∑ kl' ∈ N (k, l), |A k l - A kl'.1 kl'.2| ^ p = 0 := fun k l ↦
    Finset.sum_eq_zero fun kl' hkl' ↦ hterm k l kl' hkl'
  simp [hsum]

private lemma abs_sub_le_one_of_mem_Icc {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |a - b| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

private lemma local_avg_le_one {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) {p : ℝ} (hp : 0 ≤ p)
    (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1) (k : Fin n) (l : Fin m) :
    (1 / ((N (k, l)).card : ℝ)) * ∑ kl' ∈ N (k, l), |A k l - A kl'.1 kl'.2| ^ p ≤ 1 := by
  by_cases hcard : (N (k, l)).card = 0
  · rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty, mul_zero]
    exact zero_le_one
  · have hpos : (0 : ℝ) < ((N (k, l)).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    have hsum : ∑ kl' ∈ N (k, l), |A k l - A kl'.1 kl'.2| ^ p ≤ ((N (k, l)).card : ℝ) := by
      calc ∑ kl' ∈ N (k, l), |A k l - A kl'.1 kl'.2| ^ p
          ≤ ∑ _kl' ∈ N (k, l), (1 : ℝ) := by
            refine Finset.sum_le_sum fun kl' _ ↦ ?_
            exact Real.rpow_le_one (abs_nonneg _)
              (abs_sub_le_one_of_mem_Icc (hA k l) (hA kl'.1 kl'.2)) hp
        _ = ((N (k, l)).card : ℝ) := by simp
    calc (1 / ((N (k, l)).card : ℝ)) * ∑ kl' ∈ N (k, l), |A k l - A kl'.1 kl'.2| ^ p
        ≤ (1 / ((N (k, l)).card : ℝ)) * ((N (k, l)).card : ℝ) :=
          mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr hpos.le)
      _ = 1 := one_div_mul_cancel hpos.ne'

/-- If all entries lie in `[0, 1]` and `0 ≤ p`, the homogeneity measure is at most `1`. -/
theorem homogeneityMeasure_le_one {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) {p : ℝ} (hp : 0 ≤ p)
    (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1) :
    homogeneityMeasure A N p ≤ 1 := by
  rw [homogeneityMeasure_def]
  by_cases hnm : n = 0 ∨ m = 0
  · rcases hnm with rfl | rfl <;> simp
  · push Not at hnm
    have hpos : (0 : ℝ) < (n : ℝ) * (m : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnm.1))
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnm.2))
    have hsum :
        ∑ k : Fin n, ∑ l : Fin m,
            (1 / ((N (k, l)).card : ℝ)) * ∑ kl' ∈ N (k, l), |A k l - A kl'.1 kl'.2| ^ p ≤
          (n : ℝ) * (m : ℝ) := by
      calc ∑ k : Fin n, ∑ l : Fin m,
              (1 / ((N (k, l)).card : ℝ)) * ∑ kl' ∈ N (k, l), |A k l - A kl'.1 kl'.2| ^ p
          ≤ ∑ _k : Fin n, ∑ _l : Fin m, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦
              local_avg_le_one A N hp hA k l
        _ = (n : ℝ) * (m : ℝ) := by simp
    calc (1 / ((n : ℝ) * (m : ℝ))) *
            ∑ k : Fin n, ∑ l : Fin m,
              (1 / ((N (k, l)).card : ℝ)) * ∑ kl' ∈ N (k, l), |A k l - A kl'.1 kl'.2| ^ p
        ≤ (1 / ((n : ℝ) * (m : ℝ))) * ((n : ℝ) * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr hpos.le)
      _ = 1 := one_div_mul_cancel hpos.ne'

/-- If all entries lie in `[0, 1]` and `0 ≤ p`, the homogeneity measure belongs to `[0, 1]`. -/
theorem homogeneityMeasure_mem_Icc {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) {p : ℝ} (hp : 0 ≤ p)
    (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1) :
    homogeneityMeasure A N p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨homogeneityMeasure_nonneg A N p, homogeneityMeasure_le_one A N hp hA⟩

/-- When every cell belongs to its own neighborhood, a matrix with entries in `[0, 1]` has
strictly less than `1` homogeneity measure for any `p > 0`. -/
theorem homogeneityMeasure_lt_one_of_refl {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (hrefl : ∀ k l, (k, l) ∈ N (k, l))
    {p : ℝ} (hp : 0 < p) (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1) :
    homogeneityMeasure A N p < 1 := by
  rw [homogeneityMeasure_def]
  by_cases hnm : n = 0 ∨ m = 0
  · rcases hnm with rfl | rfl <;> simp
  · push Not at hnm
    have hn : 0 < n := Nat.pos_of_ne_zero hnm.1
    have hm : 0 < m := Nat.pos_of_ne_zero hnm.2
    have hpos : (0 : ℝ) < (n : ℝ) * (m : ℝ) :=
      mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hm)
    have hlocal : ∀ k : Fin n, ∀ l : Fin m,
        (1 / ((N (k, l)).card : ℝ)) * ∑ kl' ∈ N (k, l), |A k l - A kl'.1 kl'.2| ^ p < 1 := by
      intro k l
      have hcard_pos : 0 < (N (k, l)).card := Finset.card_pos.mpr ⟨(k, l), hrefl k l⟩
      have hcardR : (0 : ℝ) < ((N (k, l)).card : ℝ) := Nat.cast_pos.mpr hcard_pos
      have hsplit :
          ∑ kl' ∈ N (k, l), |A k l - A kl'.1 kl'.2| ^ p =
            ∑ kl' ∈ (N (k, l)).erase (k, l), |A k l - A kl'.1 kl'.2| ^ p := by
        rw [← Finset.add_sum_erase (N (k, l)) _ (hrefl k l), sub_self, abs_zero,
          Real.zero_rpow hp.ne', zero_add]
      have hle_erase :
          ∑ kl' ∈ (N (k, l)).erase (k, l), |A k l - A kl'.1 kl'.2| ^ p ≤
            (((N (k, l)).card - 1 : ℕ) : ℝ) := by
        calc ∑ kl' ∈ (N (k, l)).erase (k, l), |A k l - A kl'.1 kl'.2| ^ p
            ≤ ∑ _kl' ∈ (N (k, l)).erase (k, l), (1 : ℝ) := by
              refine Finset.sum_le_sum fun kl' _ ↦ ?_
              exact Real.rpow_le_one (abs_nonneg _)
                (abs_sub_le_one_of_mem_Icc (hA k l) (hA kl'.1 kl'.2)) hp.le
          _ = (((N (k, l)).erase (k, l)).card : ℝ) := by simp
          _ = (((N (k, l)).card - 1 : ℕ) : ℝ) := by
            rw [Finset.card_erase_of_mem (hrefl k l)]
      have hlt_card : (((N (k, l)).card - 1 : ℕ) : ℝ) < ((N (k, l)).card : ℝ) := by
        have hsub : (N (k, l)).card - 1 < (N (k, l)).card := Nat.sub_lt hcard_pos Nat.one_pos
        exact_mod_cast hsub
      calc (1 / ((N (k, l)).card : ℝ)) * ∑ kl' ∈ N (k, l), |A k l - A kl'.1 kl'.2| ^ p
          = (1 / ((N (k, l)).card : ℝ)) *
              ∑ kl' ∈ (N (k, l)).erase (k, l), |A k l - A kl'.1 kl'.2| ^ p := by rw [hsplit]
        _ ≤ (1 / ((N (k, l)).card : ℝ)) * (((N (k, l)).card - 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hle_erase (one_div_nonneg.mpr hcardR.le)
        _ < (1 / ((N (k, l)).card : ℝ)) * ((N (k, l)).card : ℝ) :=
            mul_lt_mul_of_pos_left hlt_card (one_div_pos.mpr hcardR)
        _ = 1 := one_div_mul_cancel hcardR.ne'
    have hsum_lt :
        ∑ k : Fin n, ∑ l : Fin m,
            (1 / ((N (k, l)).card : ℝ)) * ∑ kl' ∈ N (k, l), |A k l - A kl'.1 kl'.2| ^ p <
          (n : ℝ) * (m : ℝ) := by
      have hlt_row : ∀ k : Fin n,
          ∑ l : Fin m,
              (1 / ((N (k, l)).card : ℝ)) * ∑ kl' ∈ N (k, l), |A k l - A kl'.1 kl'.2| ^ p <
            (m : ℝ) := by
        intro k
        have hne_m : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        calc ∑ l : Fin m,
                (1 / ((N (k, l)).card : ℝ)) * ∑ kl' ∈ N (k, l), |A k l - A kl'.1 kl'.2| ^ p
            < ∑ _l : Fin m, (1 : ℝ) :=
              Finset.sum_lt_sum_of_nonempty hne_m fun l _ ↦ hlocal k l
          _ = (m : ℝ) := by simp
      have hne_n : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      calc ∑ k : Fin n, ∑ l : Fin m,
              (1 / ((N (k, l)).card : ℝ)) * ∑ kl' ∈ N (k, l), |A k l - A kl'.1 kl'.2| ^ p
          < ∑ _k : Fin n, (m : ℝ) :=
            Finset.sum_lt_sum_of_nonempty hne_n fun k _ ↦ hlt_row k
        _ = (n : ℝ) * (m : ℝ) := by simp
    calc (1 / ((n : ℝ) * (m : ℝ))) *
            ∑ k : Fin n, ∑ l : Fin m,
              (1 / ((N (k, l)).card : ℝ)) * ∑ kl' ∈ N (k, l), |A k l - A kl'.1 kl'.2| ^ p
        < (1 / ((n : ℝ) * (m : ℝ))) * ((n : ℝ) * (m : ℝ)) :=
          mul_lt_mul_of_pos_left hsum_lt (one_div_pos.mpr hpos)
      _ = 1 := one_div_mul_cancel hpos.ne'

/-- With the reflexive von Neumann neighborhood, the homogeneity measure of any `[0, 1]`
matrix is strictly less than `1` when `p > 0`. -/
theorem homogeneityMeasure_vonNeumann_lt_one {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    {p : ℝ} (hp : 0 < p) (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1) :
    homogeneityMeasure A (vonNeumannNeighborhood n m) p < 1 :=
  homogeneityMeasure_lt_one_of_refl A (vonNeumannNeighborhood n m)
    (fun k l ↦ by rw [vonNeumannNeighborhood_def]; exact self_mem_ballNeighborhood zero_le_one _)
    hp hA

/-- With the reflexive Moore neighborhood, the homogeneity measure of any `[0, 1]` matrix
is strictly less than `1` when `p > 0`. -/
theorem homogeneityMeasure_moore_lt_one {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    {p : ℝ} (hp : 0 < p) (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1) :
    homogeneityMeasure A (mooreNeighborhood n m) p < 1 :=
  homogeneityMeasure_lt_one_of_refl A (mooreNeighborhood n m)
    (fun k l ↦ by rw [mooreNeighborhood_def]; exact self_mem_ballNeighborhood (by norm_num) _)
    hp hA

/-- With the reflexive radius-2 neighborhood, the homogeneity measure of any `[0, 1]` matrix
is strictly less than `1` when `p > 0`. -/
theorem homogeneityMeasure_radiusTwo_lt_one {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    {p : ℝ} (hp : 0 < p) (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1) :
    homogeneityMeasure A (radiusTwoNeighborhood n m) p < 1 :=
  homogeneityMeasure_lt_one_of_refl A (radiusTwoNeighborhood n m)
    (fun k l ↦ by rw [radiusTwoNeighborhood_def]; exact self_mem_ballNeighborhood (by norm_num) _)
    hp hA

/-- With the reflexive two-step cross neighborhood, the homogeneity measure of any `[0, 1]`
matrix is strictly less than `1` when `p > 0`. -/
theorem homogeneityMeasure_crossTwo_lt_one {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    {p : ℝ} (hp : 0 < p) (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1) :
    homogeneityMeasure A (crossTwoNeighborhood n m) p < 1 :=
  homogeneityMeasure_lt_one_of_refl A (crossTwoNeighborhood n m)
    (fun k l ↦ self_mem_crossTwoNeighborhood (k, l)) hp hA

end HomogeneityBounds

/-! ### Punctured von Neumann neighborhood, constancy, and chessboard matrices -/

section PuncturedVonNeumann

/-- Membership in the punctured von Neumann neighborhood is equivalent to unit `ℓ₁` grid
distance. -/
theorem mem_punctureVN_iff {n m : ℕ} {p q : Fin n × Fin m} :
    q ∈ punctureNeighborhood (vonNeumannNeighborhood n m) p ↔
      |(q.1 : ℤ) - (p.1 : ℤ)| + |(q.2 : ℤ) - (p.2 : ℤ)| = 1 := by
  rw [mem_punctureNeighborhood_iff, mem_vonNeumannNeighborhood_iff]
  constructor
  · rintro ⟨hne, hle⟩
    by_contra hne1
    have h1 : 0 ≤ |(q.1 : ℤ) - (p.1 : ℤ)| := abs_nonneg _
    have h2 : 0 ≤ |(q.2 : ℤ) - (p.2 : ℤ)| := abs_nonneg _
    have hz1 : |(q.1 : ℤ) - (p.1 : ℤ)| = 0 := by omega
    have hz2 : |(q.2 : ℤ) - (p.2 : ℤ)| = 0 := by omega
    have hq1 : q.1 = p.1 := Fin.ext (by have := abs_eq_zero.mp hz1; omega)
    have hq2 : q.2 = p.2 := Fin.ext (by have := abs_eq_zero.mp hz2; omega)
    exact hne (Prod.ext hq1 hq2)
  · intro heq
    refine ⟨?_, heq.le⟩
    intro hqp
    subst hqp
    simp at heq

private lemma succ_row_mem_punctureVN {n m : ℕ} {k : Fin n} {l : Fin m}
    (hk : k.val + 1 < n) :
    (⟨k.val + 1, hk⟩, l) ∈ punctureNeighborhood (vonNeumannNeighborhood n m) (k, l) := by
  rw [mem_punctureVN_iff]
  simp [abs_of_nonneg]

private lemma pred_row_mem_punctureVN {n m : ℕ} {k : Fin n} {l : Fin m}
    (hk : 0 < k.val) :
    (⟨k.val - 1, by omega⟩, l) ∈
      punctureNeighborhood (vonNeumannNeighborhood n m) (k, l) := by
  rw [mem_punctureVN_iff]
  have h1 : ((k.val - 1 : ℕ) : ℤ) - (k : ℤ) = -1 := by omega
  simp [h1]

private lemma succ_col_mem_punctureVN {n m : ℕ} {k : Fin n} {l : Fin m}
    (hl : l.val + 1 < m) :
    (k, ⟨l.val + 1, hl⟩) ∈ punctureNeighborhood (vonNeumannNeighborhood n m) (k, l) := by
  rw [mem_punctureVN_iff]
  simp [abs_of_nonneg]

private lemma pred_col_mem_punctureVN {n m : ℕ} {k : Fin n} {l : Fin m}
    (hl : 0 < l.val) :
    (k, ⟨l.val - 1, by omega⟩) ∈
      punctureNeighborhood (vonNeumannNeighborhood n m) (k, l) := by
  rw [mem_punctureVN_iff]
  have h1 : ((l.val - 1 : ℕ) : ℤ) - (l : ℤ) = -1 := by omega
  simp [h1]

/-- On any grid with `1 < n * m`, every cell has at least one punctured von Neumann neighbor. -/
theorem punctureVN_nonempty {n m : ℕ} (hnm : 1 < n * m) (p : Fin n × Fin m) :
    (punctureNeighborhood (vonNeumannNeighborhood n m) p).Nonempty := by
  rcases p with ⟨k, l⟩
  have hgt : 1 < n ∨ 1 < m := by
    by_contra hle
    push Not at hle
    have : n * m ≤ 1 * 1 := Nat.mul_le_mul hle.1 hle.2
    omega
  rcases hgt with hn | hm
  · by_cases hk : k.val + 1 < n
    · exact ⟨(_, l), succ_row_mem_punctureVN hk⟩
    · exact ⟨(_, l), pred_row_mem_punctureVN (by omega)⟩
  · by_cases hl : l.val + 1 < m
    · exact ⟨(k, _), succ_col_mem_punctureVN hl⟩
    · exact ⟨(k, _), pred_col_mem_punctureVN (by omega)⟩

/-- Under the punctured von Neumann neighborhood and `p > 0`, the homogeneity measure vanishes
if and only if the matrix is constant. -/
theorem homogeneityMeasure_punctureVN_eq_zero_iff {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) {p : ℝ} (hp : 0 < p) :
    homogeneityMeasure A (punctureNeighborhood (vonNeumannNeighborhood n m)) p = 0 ↔
      ∀ i j i' j', A i j = A i' j' := by
  constructor
  · intro hzero
    by_cases hnm : n = 0 ∨ m = 0
    · intro i j
      rcases hnm with rfl | rfl
      · exact i.elim0
      · exact j.elim0
    · push Not at hnm
      have hn : 0 < n := Nat.pos_of_ne_zero hnm.1
      have hm : 0 < m := Nat.pos_of_ne_zero hnm.2
      let N' := punctureNeighborhood (vonNeumannNeighborhood n m)
      have hpos : (0 : ℝ) < (n : ℝ) * (m : ℝ) :=
        mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hm)
      rw [homogeneityMeasure_def] at hzero
      have hsum0 :
          ∑ k : Fin n, ∑ l : Fin m,
              (1 / ((N' (k, l)).card : ℝ)) *
                ∑ kl' ∈ N' (k, l), |A k l - A kl'.1 kl'.2| ^ p = 0 :=
        (mul_eq_zero.mp hzero).resolve_left (one_div_ne_zero hpos.ne')
      have houter0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        Finset.sum_nonneg fun l _ ↦ mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun kl' _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).mp hsum0
      have hadj : ∀ k : Fin n, ∀ l : Fin m, ∀ kl' ∈ N' (k, l), A k l = A kl'.1 kl'.2 := by
        intro k l kl' hkl'
        have hinner0 := (Finset.sum_eq_zero_iff_of_nonneg fun l' _ ↦
          mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).mp
          (houter0 k (Finset.mem_univ k)) l (Finset.mem_univ l)
        have hcard : (0 : ℝ) < ((N' (k, l)).card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨kl', hkl'⟩)
        have hinner : ∑ x ∈ N' (k, l), |A k l - A x.1 x.2| ^ p = 0 :=
          (mul_eq_zero.mp hinner0).resolve_left (one_div_ne_zero hcard.ne')
        have hpow : |A k l - A kl'.1 kl'.2| ^ p = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
            Real.rpow_nonneg (abs_nonneg _) _).mp hinner kl' hkl'
        have habs : |A k l - A kl'.1 kl'.2| = 0 :=
          (Real.rpow_eq_zero (abs_nonneg _) hp.ne').mp hpow
        exact sub_eq_zero.mp (abs_eq_zero.mp habs)
      have hcol0 : ∀ (k : ℕ) (hk : k < n), A ⟨k, hk⟩ ⟨0, hm⟩ = A ⟨0, hn⟩ ⟨0, hm⟩ := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ih =>
          have hk0 : k < n := Nat.lt_of_succ_lt hk
          exact (hadj ⟨k, hk0⟩ ⟨0, hm⟩ _ (succ_row_mem_punctureVN hk)).symm.trans (ih hk0)
      have hall : ∀ k : Fin n, ∀ l : Fin m, A k l = A ⟨0, hn⟩ ⟨0, hm⟩ := by
        intro k l
        have hrow : ∀ (lv : ℕ) (hl : lv < m), A k ⟨lv, hl⟩ = A k ⟨0, hm⟩ := by
          intro lv hl
          induction lv with
          | zero => rfl
          | succ lv ih =>
            have hl0 : lv < m := Nat.lt_of_succ_lt hl
            exact (hadj k ⟨lv, hl0⟩ _ (succ_col_mem_punctureVN hl)).symm.trans (ih hl0)
        exact (hrow l.val l.isLt).trans (hcol0 k.val k.isLt)
      intro i j i' j'
      exact (hall i j).trans (hall i' j').symm
  · intro hconst
    exact homogeneityMeasure_eq_zero_of_const A _ hp.ne' hconst

private lemma eq_one_of_sum_eq_card {ι : Type*} {s : Finset ι} {g : ι → ℝ}
    (hle : ∀ x ∈ s, g x ≤ 1) (hsum : ∑ x ∈ s, g x = (s.card : ℝ)) :
    ∀ x ∈ s, g x = 1 := by
  have hzero : ∑ x ∈ s, (1 - g x) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hsum, sub_self]
  intro x hx
  have hsub := (Finset.sum_eq_zero_iff_of_nonneg fun y hy ↦
    sub_nonneg.mpr (hle y hy)).mp hzero x hx
  linarith

private lemma eq_one_of_double_sum_eq {n m : ℕ} {g : Fin n → Fin m → ℝ}
    (hle : ∀ k l, g k l ≤ 1) (hsum : ∑ k : Fin n, ∑ l : Fin m, g k l = (n : ℝ) * (m : ℝ)) :
    ∀ k l, g k l = 1 := by
  have hzero : ∑ k : Fin n, ∑ l : Fin m, (1 - g k l) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hsum]
    ring
  have houter := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    Finset.sum_nonneg fun l _ ↦ sub_nonneg.mpr (hle k l)).mp hzero
  intro k l
  have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun l' _ ↦
    sub_nonneg.mpr (hle k l')).mp (houter k (Finset.mem_univ k)) l (Finset.mem_univ l)
  linarith

private lemma parity_ne_of_abs_add_eq_one {a b c d : ℕ}
    (h : |(a : ℤ) - (c : ℤ)| + |(b : ℤ) - (d : ℤ)| = 1) :
    (a + b) % 2 ≠ (c + d) % 2 := by
  rcases le_total (a : ℤ) c with h1 | h1 <;> rcases le_total (b : ℤ) d with h2 | h2
  · rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (sub_nonpos.mpr h2)] at h; omega
  · rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonneg (sub_nonneg.mpr h2)] at h; omega
  · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonpos (sub_nonpos.mpr h2)] at h; omega
  · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr h2)] at h; omega

/-- Under the punctured von Neumann neighborhood with `1 < n * m` and `p > 0`, a `[0, 1]`
matrix achieves homogeneity measure `1` if and only if it is one of the two alternating
`0`/`1` chessboard matrices. -/
theorem homogeneityMeasure_punctureVN_eq_one_iff {n m : ℕ} (hnm : 1 < n * m)
    (A : Matrix (Fin n) (Fin m) ℝ) {p : ℝ} (hp : 0 < p)
    (hA : ∀ k l, A k l ∈ Set.Icc (0 : ℝ) 1) :
    homogeneityMeasure A (punctureNeighborhood (vonNeumannNeighborhood n m)) p = 1 ↔
      ∃ c : ℝ, (c = 0 ∨ c = 1) ∧
        ∀ k : Fin n, ∀ l : Fin m,
          A k l = if (k.val + l.val) % 2 = 0 then c else 1 - c := by
  let N' := punctureNeighborhood (vonNeumannNeighborhood n m)
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hnm
  have hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hnm
  have hpos : (0 : ℝ) < (n : ℝ) * (m : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hm)
  constructor
  · intro hone
    rw [homogeneityMeasure_def] at hone
    have hsum1 :
        ∑ k : Fin n, ∑ l : Fin m,
            (1 / ((N' (k, l)).card : ℝ)) *
              ∑ kl' ∈ N' (k, l), |A k l - A kl'.1 kl'.2| ^ p = (n : ℝ) * (m : ℝ) := by
      calc ∑ k : Fin n, ∑ l : Fin m,
              (1 / ((N' (k, l)).card : ℝ)) *
                ∑ kl' ∈ N' (k, l), |A k l - A kl'.1 kl'.2| ^ p
          = ((n : ℝ) * (m : ℝ)) *
              ((1 / ((n : ℝ) * (m : ℝ))) *
                ∑ k : Fin n, ∑ l : Fin m,
                  (1 / ((N' (k, l)).card : ℝ)) *
                    ∑ kl' ∈ N' (k, l), |A k l - A kl'.1 kl'.2| ^ p) := by
            rw [← mul_assoc, mul_one_div_cancel hpos.ne', one_mul]
        _ = (n : ℝ) * (m : ℝ) := by rw [hone, mul_one]
    have havg1 : ∀ k : Fin n, ∀ l : Fin m,
        (1 / ((N' (k, l)).card : ℝ)) * ∑ kl' ∈ N' (k, l), |A k l - A kl'.1 kl'.2| ^ p = 1 :=
      eq_one_of_double_sum_eq (fun k l ↦ local_avg_le_one A N' hp.le hA k l) hsum1
    have hadj_pow1 : ∀ k : Fin n, ∀ l : Fin m, ∀ kl' ∈ N' (k, l),
        |A k l - A kl'.1 kl'.2| ^ p = 1 := by
      intro k l kl' hkl'
      have hcard : (0 : ℝ) < ((N' (k, l)).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (punctureVN_nonempty hnm (k, l)))
      have hsum_card : ∑ x ∈ N' (k, l), |A k l - A x.1 x.2| ^ p = ((N' (k, l)).card : ℝ) := by
        calc ∑ x ∈ N' (k, l), |A k l - A x.1 x.2| ^ p
            = ((N' (k, l)).card : ℝ) *
                ((1 / ((N' (k, l)).card : ℝ)) *
                  ∑ x ∈ N' (k, l), |A k l - A x.1 x.2| ^ p) := by
              rw [← mul_assoc, mul_one_div_cancel hcard.ne', one_mul]
          _ = ((N' (k, l)).card : ℝ) := by rw [havg1 k l, mul_one]
      exact eq_one_of_sum_eq_card
        (fun x _ ↦ Real.rpow_le_one (abs_nonneg _)
          (abs_sub_le_one_of_mem_Icc (hA k l) (hA x.1 x.2)) hp.le)
        hsum_card kl' hkl'
    have hadj_bin : ∀ k : Fin n, ∀ l : Fin m, ∀ kl' ∈ N' (k, l),
        (A k l = 0 ∨ A k l = 1) ∧ A kl'.1 kl'.2 = 1 - A k l := by
      intro k l kl' hkl'
      have hpow1 := hadj_pow1 k l kl' hkl'
      have hle1 : |A k l - A kl'.1 kl'.2| ≤ 1 :=
        abs_sub_le_one_of_mem_Icc (hA k l) (hA kl'.1 kl'.2)
      have habs1 : |A k l - A kl'.1 kl'.2| = 1 := by
        refine le_antisymm hle1 ?_
        by_contra hlt
        push Not at hlt
        linarith [Real.rpow_lt_one (abs_nonneg _) hlt hp]
      rcases (abs_eq zero_le_one).mp habs1 with hpos1 | hneg1
      · have hk1 : A k l = 1 := by linarith [(hA k l).2, (hA kl'.1 kl'.2).1]
        exact ⟨Or.inr hk1, by linarith⟩
      · have hk0 : A k l = 0 := by linarith [(hA k l).1, (hA kl'.1 kl'.2).2]
        exact ⟨Or.inl hk0, by linarith⟩
    let c : ℝ := A ⟨0, hn⟩ ⟨0, hm⟩
    obtain ⟨kl₀, hkl₀⟩ := punctureVN_nonempty hnm (⟨0, hn⟩, ⟨0, hm⟩)
    have hc : c = 0 ∨ c = 1 := (hadj_bin ⟨0, hn⟩ ⟨0, hm⟩ kl₀ hkl₀).1
    have hstep : ∀ {k : Fin n} {l : Fin m} {kl' : Fin n × Fin m},
        kl' ∈ N' (k, l) → A k l = (if (k.val + l.val) % 2 = 0 then c else 1 - c) →
        A kl'.1 kl'.2 = if (kl'.1.val + kl'.2.val) % 2 = 0 then c else 1 - c := by
      intro k l kl' hkl' heq
      have hdist := mem_punctureVN_iff.mp hkl'
      dsimp only at hdist
      have hpar := parity_ne_of_abs_add_eq_one hdist
      rw [(hadj_bin k l kl' hkl').2, heq]
      split_ifs with hp1 hp2 hp2
      · exact absurd (hp2.trans hp1.symm) hpar
      · rfl
      · ring
      · omega
    have hcol0 : ∀ (k : ℕ) (hk : k < n),
        A ⟨k, hk⟩ ⟨0, hm⟩ = if (k + 0) % 2 = 0 then c else 1 - c := by
      intro k hk
      induction k with
      | zero => simp [c]
      | succ k ih => exact hstep (succ_row_mem_punctureVN hk) (ih (Nat.lt_of_succ_lt hk))
    refine ⟨c, hc, fun k l ↦ ?_⟩
    have hrow : ∀ (lv : ℕ) (hl : lv < m),
        A k ⟨lv, hl⟩ = if (k.val + lv) % 2 = 0 then c else 1 - c := by
      intro lv hl
      induction lv with
      | zero => simpa using hcol0 k.val k.isLt
      | succ lv ih => exact hstep (succ_col_mem_punctureVN hl) (ih (Nat.lt_of_succ_lt hl))
    exact hrow l.val l.isLt
  · rintro ⟨c, hc, hchess⟩
    have hterm1 : ∀ k : Fin n, ∀ l : Fin m, ∀ kl' ∈ N' (k, l),
        |A k l - A kl'.1 kl'.2| ^ p = 1 := by
      intro k l kl' hkl'
      have hdist := mem_punctureVN_iff.mp hkl'
      dsimp only at hdist
      have hpar := parity_ne_of_abs_add_eq_one hdist
      rw [hchess k l, hchess kl'.1 kl'.2]
      have habs1 :
          |(if (k.val + l.val) % 2 = 0 then c else 1 - c) -
            if (kl'.1.val + kl'.2.val) % 2 = 0 then c else 1 - c| = 1 := by
        split_ifs with hp1 hp2
        · exact absurd (hp2.trans hp1.symm) hpar
        · rcases hc with rfl | rfl <;> norm_num
        · rcases hc with rfl | rfl <;> norm_num
        · omega
      rw [habs1, Real.one_rpow]
    have havg1 : ∀ k : Fin n, ∀ l : Fin m,
        (1 / ((N' (k, l)).card : ℝ)) * ∑ kl' ∈ N' (k, l), |A k l - A kl'.1 kl'.2| ^ p = 1 := by
      intro k l
      have hcard : (0 : ℝ) < ((N' (k, l)).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (punctureVN_nonempty hnm (k, l)))
      rw [Finset.sum_congr rfl fun kl' hkl' ↦ hterm1 k l kl' hkl',
        Finset.sum_const, nsmul_eq_mul, mul_one, one_div_mul_cancel hcard.ne']
    rw [homogeneityMeasure_def, Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ havg1 k l]
    have hones : ∑ _k : Fin n, ∑ _l : Fin m, (1 : ℝ) = (n : ℝ) * (m : ℝ) := by simp
    rw [hones, one_div_mul_cancel hpos.ne']

/-- Specialization of `homogeneityMeasure_punctureVN_eq_one_iff` to binary `{0, 1}` matrices. -/
theorem homogeneityMeasure_punctureVN_eq_one_iff_of_binary {n m : ℕ} (hnm : 1 < n * m)
    (A : Matrix (Fin n) (Fin m) ℝ) {p : ℝ} (hp : 0 < p)
    (hbin : ∀ k l, A k l = 0 ∨ A k l = 1) :
    homogeneityMeasure A (punctureNeighborhood (vonNeumannNeighborhood n m)) p = 1 ↔
      ∃ c : ℝ, (c = 0 ∨ c = 1) ∧
        ∀ k : Fin n, ∀ l : Fin m,
          A k l = if (k.val + l.val) % 2 = 0 then c else 1 - c :=
  homogeneityMeasure_punctureVN_eq_one_iff hnm A hp fun k l ↦ by
    rcases hbin k l with h | h <;> simp [h]

end PuncturedVonNeumann

/-! ### Matrix normalization and affine stress scaling -/

section NormalizationAndStress

/-- Standard min-max normalization unconditionally maps all matrix entries into `[0, 1]`. -/
theorem minmaxNormalizeMatrix_mem_Icc {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin n) (j : Fin m) :
    minmaxNormalizeMatrix A i j ∈ Set.Icc (0 : ℝ) 1 := by
  have hn : 0 < n := Fin.pos i
  have hm : 0 < m := Fin.pos j
  have hmin : minEntry A ≤ A i j := minEntry_le hn hm A i j
  have hmax : A i j ≤ maxEntry A := le_maxEntry hn hm A i j
  have hminmax : minEntry A ≤ maxEntry A := minEntry_le_maxEntry hn hm A
  rw [minmaxNormalizeMatrix_apply]
  by_cases hzero : maxEntry A - minEntry A = 0
  · rw [hzero, div_zero]
    exact ⟨le_rfl, zero_le_one⟩
  · have hpos : 0 < maxEntry A - minEntry A :=
      lt_of_le_of_ne (sub_nonneg.mpr hminmax) (Ne.symm hzero)
    refine ⟨div_nonneg (sub_nonneg.mpr hmin) hpos.le, ?_⟩
    rw [div_le_one hpos]
    linarith

/-- When all entries are nonnegative and `maxEntry A > 0`, the paper's normalization
`(a_{ij} - a_{\min}) / a_{\max}` maps every entry into `[0, 1]`. -/
theorem paperNormalizeMatrix_mem_Icc {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (hmin : 0 ≤ minEntry A) (hmax : 0 < maxEntry A) (i : Fin n) (j : Fin m) :
    paperNormalizeMatrix A i j ∈ Set.Icc (0 : ℝ) 1 := by
  have hn : 0 < n := Fin.pos i
  have hm : 0 < m := Fin.pos j
  rw [paperNormalizeMatrix_apply]
  refine ⟨div_nonneg (sub_nonneg.mpr (minEntry_le hn hm A i j)) hmax.le, ?_⟩
  rw [div_le_one hmax]
  linarith [le_maxEntry hn hm A i j]

private lemma exists_entry_eq_maxEntry {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (A : Matrix (Fin n) (Fin m) ℝ) :
    ∃ i : Fin n, ∃ j : Fin m, A i j = maxEntry A := by
  have hne : (Finset.univ : Finset (Fin n × Fin m)).Nonempty :=
    ⟨(⟨0, hn⟩, ⟨0, hm⟩), Finset.mem_univ _⟩
  obtain ⟨⟨i, j⟩, _, hij⟩ := Finset.exists_mem_eq_sup' hne (fun kl : Fin n × Fin m ↦ A kl.1 kl.2)
  refine ⟨i, j, ?_⟩
  rw [maxEntry_def]
  split_ifs with h
  · exact hij.symm
  · exact absurd ⟨hn, hm⟩ h

/-- If `minEntry A < 0` and `0 < maxEntry A`, then `paperNormalizeMatrix A` has an entry
strictly greater than `1`. -/
theorem exists_one_lt_paperNormalizeMatrix_of_minEntry_neg {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (A : Matrix (Fin n) (Fin m) ℝ) (hmin : minEntry A < 0) (hmax : 0 < maxEntry A) :
    ∃ i : Fin n, ∃ j : Fin m, 1 < paperNormalizeMatrix A i j := by
  obtain ⟨i, j, hAij⟩ := exists_entry_eq_maxEntry hn hm A
  refine ⟨i, j, ?_⟩
  rw [paperNormalizeMatrix_apply, hAij, one_lt_div hmax]
  linarith

/-- If `minEntry A < maxEntry A < 0`, then `paperNormalizeMatrix A` has a negative entry. -/
theorem exists_paperNormalizeMatrix_lt_zero_of_maxEntry_neg {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (A : Matrix (Fin n) (Fin m) ℝ) (hdiff : minEntry A < maxEntry A) (hmax : maxEntry A < 0) :
    ∃ i : Fin n, ∃ j : Fin m, paperNormalizeMatrix A i j < 0 := by
  obtain ⟨i, j, hAij⟩ := exists_entry_eq_maxEntry hn hm A
  refine ⟨i, j, ?_⟩
  rw [paperNormalizeMatrix_apply, hAij]
  exact div_neg_of_pos_of_neg (sub_pos.mpr hdiff) hmax

/-- Local entry stress scales by `|β| ^ p` under any affine entry transformation
`(A i j - α) / β` with `β ≠ 0`. -/
theorem entryStress_shift_scale {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p α : ℝ) {β : ℝ} (hβ : β ≠ 0)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) (i : Fin n) (j : Fin m) :
    entryStress A N p σr σc i j =
      |β| ^ p *
        entryStress (Matrix.of fun r c ↦ (A r c - α) / β) N p σr σc i j := by
  rw [entryStress_def, entryStress_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun kl _ ↦ ?_
  simp only [Matrix.of_apply]
  have hsub : (A i j - α) / β - (A kl.1 kl.2 - α) / β = (A i j - A kl.1 kl.2) / β := by
    field_simp
    ring
  rw [hsub, abs_div]
  have hmul : |A i j - A kl.1 kl.2| = |β| * (|A i j - A kl.1 kl.2| / |β|) :=
    (mul_div_cancel₀ _ (abs_ne_zero.mpr hβ)).symm
  conv_lhs => rw [hmul]
  exact Real.mul_rpow (abs_nonneg _) (div_nonneg (abs_nonneg _) (abs_nonneg _))

/-- Total stress scales by `|β| ^ p` under any affine entry transformation `(A i j - α) / β`
with `β ≠ 0`. -/
theorem totalStress_shift_scale {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p α : ℝ) {β : ℝ} (hβ : β ≠ 0)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    totalStress A N p σr σc =
      |β| ^ p *
        totalStress (Matrix.of fun r c ↦ (A r c - α) / β) N p σr σc := by
  rw [totalStress_def, totalStress_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ entryStress_shift_scale A N p α hβ σr σc i j

/-- Total stress scaling for the paper normalization `paperNormalizeMatrix A` when
`maxEntry A ≠ 0`. -/
theorem totalStress_eq_paperNormalizeMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ) (hmax : maxEntry A ≠ 0)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    totalStress A N p σr σc =
      |maxEntry A| ^ p * totalStress (paperNormalizeMatrix A) N p σr σc := by
  rw [paperNormalizeMatrix_def]
  exact totalStress_shift_scale A N p (minEntry A) hmax σr σc

/-- Total stress scaling for the min-max normalization `minmaxNormalizeMatrix A` when
`minEntry A < maxEntry A`. -/
theorem totalStress_eq_minmaxNormalizeMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ) (hdiff : minEntry A < maxEntry A)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    totalStress A N p σr σc =
      (maxEntry A - minEntry A) ^ p * totalStress (minmaxNormalizeMatrix A) N p σr σc := by
  have hpos : 0 < maxEntry A - minEntry A := sub_pos.mpr hdiff
  have h := totalStress_shift_scale A N p (minEntry A) hpos.ne' σr σc
  rwa [abs_of_pos hpos, ← minmaxNormalizeMatrix_def] at h

/-- Optimal uncoordinated stress seriations are invariant under affine shift-scaling
`(A i j - α) / β` with `β ≠ 0`. -/
theorem isOptimalStressSeriation_shift_scale_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p α : ℝ) {β : ℝ} (hβ : β ≠ 0)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    IsOptimalStressSeriation A N p σr σc ↔
      IsOptimalStressSeriation (Matrix.of fun r c ↦ (A r c - α) / β) N p σr σc := by
  have hc : 0 < |β| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hβ) p
  simp only [isOptimalStressSeriation_iff]
  constructor <;> intro h τr τc
  · have hτ := h τr τc
    rw [totalStress_shift_scale A N p α hβ σr σc,
      totalStress_shift_scale A N p α hβ τr τc] at hτ
    exact (mul_le_mul_iff_right₀ hc).mp hτ
  · rw [totalStress_shift_scale A N p α hβ σr σc,
      totalStress_shift_scale A N p α hβ τr τc]
    exact (mul_le_mul_iff_right₀ hc).mpr (h τr τc)

/-- Optimal coordinated stress seriations are invariant under affine shift-scaling
`(A i j - α) / β` with `β ≠ 0`. -/
theorem isOptimalCoordStressSeriation_shift_scale_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n × Fin n → Finset (Fin n × Fin n)) (p α : ℝ) {β : ℝ} (hβ : β ≠ 0)
    (σ : Equiv.Perm (Fin n)) :
    IsOptimalCoordStressSeriation A N p σ ↔
      IsOptimalCoordStressSeriation (Matrix.of fun r c ↦ (A r c - α) / β) N p σ := by
  have hc : 0 < |β| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hβ) p
  simp only [isOptimalCoordStressSeriation_iff]
  constructor <;> intro h τ
  · have hτ := h τ
    rw [totalStress_shift_scale A N p α hβ σ σ,
      totalStress_shift_scale A N p α hβ τ τ] at hτ
    exact (mul_le_mul_iff_right₀ hc).mp hτ
  · rw [totalStress_shift_scale A N p α hβ σ σ,
      totalStress_shift_scale A N p α hβ τ τ]
    exact (mul_le_mul_iff_right₀ hc).mpr (h τ)

/-- Minimum uncoordinated stress scales by `|β| ^ p` under affine shift-scaling `(A i j - α) / β`
with `β ≠ 0`. -/
theorem minStress_shift_scale {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p α : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    minStress A N p =
      |β| ^ p * minStress (Matrix.of fun r c ↦ (A r c - α) / β) N p := by
  obtain ⟨σr, σc, hopt, hmin⟩ := exists_isOptimalStressSeriation A N p
  have hopt' := (isOptimalStressSeriation_shift_scale_iff A N p α hβ σr σc).mp hopt
  have hmin' := (isOptimalStressSeriation_iff_eq_minStress _ N p σr σc).mp hopt'
  rw [← hmin, ← hmin']
  exact totalStress_shift_scale A N p α hβ σr σc

/-- Minimum coordinated stress scales by `|β| ^ p` under affine shift-scaling
`(A i j - α) / β` with `β ≠ 0`. -/
theorem minCoordStress_shift_scale {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n × Fin n → Finset (Fin n × Fin n)) (p α : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    minCoordStress A N p =
      |β| ^ p * minCoordStress (Matrix.of fun r c ↦ (A r c - α) / β) N p := by
  obtain ⟨σ, hopt, hmin⟩ := exists_isOptimalCoordStressSeriation A N p
  have hopt' := (isOptimalCoordStressSeriation_shift_scale_iff A N p α hβ σ).mp hopt
  have hmin' := (isOptimalCoordStressSeriation_iff_eq_minCoordStress _ N p σ).mp hopt'
  rw [← hmin, ← hmin']
  exact totalStress_shift_scale A N p α hβ σ σ

/-- Optimal uncoordinated stress seriations of `A` coincide with those of `paperNormalizeMatrix A`
whenever `maxEntry A ≠ 0`. -/
theorem isOptimalStressSeriation_paperNormalizeMatrix_iff {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (hmax : maxEntry A ≠ 0) (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    IsOptimalStressSeriation A N p σr σc ↔
      IsOptimalStressSeriation (paperNormalizeMatrix A) N p σr σc := by
  rw [paperNormalizeMatrix_def]
  exact isOptimalStressSeriation_shift_scale_iff A N p (minEntry A) hmax σr σc

/-- Optimal coordinated stress seriations of `A` coincide with those of `paperNormalizeMatrix A`
whenever `maxEntry A ≠ 0`. -/
theorem isOptimalCoordStressSeriation_paperNormalizeMatrix_iff {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (N : Fin n × Fin n → Finset (Fin n × Fin n)) (p : ℝ)
    (hmax : maxEntry A ≠ 0) (σ : Equiv.Perm (Fin n)) :
    IsOptimalCoordStressSeriation A N p σ ↔
      IsOptimalCoordStressSeriation (paperNormalizeMatrix A) N p σ := by
  rw [paperNormalizeMatrix_def]
  exact isOptimalCoordStressSeriation_shift_scale_iff A N p (minEntry A) hmax σ

/-- Minimum uncoordinated stress identity `ρ = |a_{\max}|^p \tilde{ρ}` for
`paperNormalizeMatrix A` when `maxEntry A ≠ 0`. -/
theorem minStress_eq_paperNormalizeMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ) (hmax : maxEntry A ≠ 0) :
    minStress A N p = |maxEntry A| ^ p * minStress (paperNormalizeMatrix A) N p := by
  rw [paperNormalizeMatrix_def]
  exact minStress_shift_scale A N p (minEntry A) hmax

/-- Minimum coordinated stress identity `ρ = |a_{\max}|^p \tilde{ρ}` for
`paperNormalizeMatrix A` when `maxEntry A ≠ 0`. -/
theorem minCoordStress_eq_paperNormalizeMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n × Fin n → Finset (Fin n × Fin n)) (p : ℝ) (hmax : maxEntry A ≠ 0) :
    minCoordStress A N p = |maxEntry A| ^ p * minCoordStress (paperNormalizeMatrix A) N p := by
  rw [paperNormalizeMatrix_def]
  exact minCoordStress_shift_scale A N p (minEntry A) hmax

/-- Optimal uncoordinated stress seriations of `A` coincide with those of
`minmaxNormalizeMatrix A` whenever `minEntry A < maxEntry A`. -/
theorem isOptimalStressSeriation_minmaxNormalizeMatrix_iff {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (hdiff : minEntry A < maxEntry A)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    IsOptimalStressSeriation A N p σr σc ↔
      IsOptimalStressSeriation (minmaxNormalizeMatrix A) N p σr σc := by
  rw [minmaxNormalizeMatrix_def]
  exact isOptimalStressSeriation_shift_scale_iff A N p (minEntry A)
    (sub_pos.mpr hdiff).ne' σr σc

/-- Optimal coordinated stress seriations of `A` coincide with those of `minmaxNormalizeMatrix A`
whenever `minEntry A < maxEntry A`. -/
theorem isOptimalCoordStressSeriation_minmaxNormalizeMatrix_iff {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (N : Fin n × Fin n → Finset (Fin n × Fin n)) (p : ℝ)
    (hdiff : minEntry A < maxEntry A) (σ : Equiv.Perm (Fin n)) :
    IsOptimalCoordStressSeriation A N p σ ↔
      IsOptimalCoordStressSeriation (minmaxNormalizeMatrix A) N p σ := by
  rw [minmaxNormalizeMatrix_def]
  exact isOptimalCoordStressSeriation_shift_scale_iff A N p (minEntry A)
    (sub_pos.mpr hdiff).ne' σ

/-- Minimum uncoordinated stress scaling for `minmaxNormalizeMatrix A` when
`minEntry A < maxEntry A`. -/
theorem minStress_eq_minmaxNormalizeMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ) (hdiff : minEntry A < maxEntry A) :
    minStress A N p =
      (maxEntry A - minEntry A) ^ p * minStress (minmaxNormalizeMatrix A) N p := by
  have hpos : 0 < maxEntry A - minEntry A := sub_pos.mpr hdiff
  have h := minStress_shift_scale A N p (minEntry A) hpos.ne'
  rwa [abs_of_pos hpos, ← minmaxNormalizeMatrix_def] at h

/-- Minimum coordinated stress scaling for `minmaxNormalizeMatrix A` when
`minEntry A < maxEntry A`. -/
theorem minCoordStress_eq_minmaxNormalizeMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n × Fin n → Finset (Fin n × Fin n)) (p : ℝ) (hdiff : minEntry A < maxEntry A) :
    minCoordStress A N p =
      (maxEntry A - minEntry A) ^ p * minCoordStress (minmaxNormalizeMatrix A) N p := by
  have hpos : 0 < maxEntry A - minEntry A := sub_pos.mpr hdiff
  have h := minCoordStress_shift_scale A N p (minEntry A) hpos.ne'
  rwa [abs_of_pos hpos, ← minmaxNormalizeMatrix_def] at h

end NormalizationAndStress

end Papers.arxiv_2506_19821

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Abundancy of $z$-\v
   Solt\'es' digraphs", arXiv:2501.00102 (v1), https://arxiv.org/abs/2501.00102v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00102.CirculantFormula

import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Detailed Circulant Sums and Sandwich Constructions

Exact evaluations at `a = 6 * m - 1` (`r = m` and `r = 0`), single-step `r`-bounds, rough
`D(n, [1, m])` approximation (`exists_circulant_Icc_near_z`), the safe odd-jump pool
`circulantSafeOddPool m ℓ` inside `circulantBaseSet m ℓ \ circulantMinSet m ℓ`, and
list/permutation detour-avoidance lemmas (`half_decomposition_m`, `half_decomposition_m_sub_one`,
`exists_list_in_S_of_base`, `exists_perm_avoid_target`) used to prove the odd-jump sandwich
distance and Wiener-difference invariance in `Papers/arxiv_2501_00102/MainTheorem.lean`,
formalizing Section 2 and Appendix B of Stijn Cambie, *"Abundancy of $z$-\v Solt\'es' digraphs"*
(`arXiv:2501.00102v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_00102.sum_detours_appB_top`,
  `Papers.arxiv_2501_00102.two_mul_totalDist_sub_deleteVert_appB_top`,
  `Papers.arxiv_2501_00102.sum_detours_appB_bot`,
  `Papers.arxiv_2501_00102.two_mul_totalDist_sub_deleteVert_appB_bot`,
  `Papers.arxiv_2501_00102.totalDist_sub_deleteVert_appB_step`,
  `Papers.arxiv_2501_00102.exists_circulant_Icc_near_z`
- `Papers.arxiv_2501_00102.circulantSafeOddPool`,
  `Papers.arxiv_2501_00102.circulantSafeOddPool_subset_circulantBaseSet`,
  `Papers.arxiv_2501_00102.card_circulantSafeOddPool`,
  `Papers.arxiv_2501_00102.circulantMinSet_subset_sdiff_safeOddPool`,
  `Papers.arxiv_2501_00102.half_decomposition_m`,
  `Papers.arxiv_2501_00102.half_decomposition_m_sub_one`,
  `Papers.arxiv_2501_00102.exists_list_in_S_of_base`,
  `Papers.arxiv_2501_00102.exists_perm_avoid_target`

## Source correspondence

- `SD.tex`:
  - Section 2, Claim 7 (lines 242–276): `exists_circulant_Icc_near_z`.
  - Section 2, odd-jump pruning list/avoidance prerequisites (lines 295–298; the sandwich
    distance and `W(D) - W(D \ v)` invariance theorems sit in
    `Papers/arxiv_2501_00102/MainTheorem.lean`): `circulantSafeOddPool`,
    `circulantMinSet_subset_sdiff_safeOddPool`, `half_decomposition_m`,
    `half_decomposition_m_sub_one`, `exists_list_in_S_of_base`, `exists_perm_avoid_target`.
  - Appendix B (lines 346–371): `sum_detours_appB_top`,
    `two_mul_totalDist_sub_deleteVert_appB_top`, `sum_detours_appB_bot`,
    `two_mul_totalDist_sub_deleteVert_appB_bot`,
    `totalDist_sub_deleteVert_appB_step`.

## Formalization Notes

None in the scope of this module (both Appendix B sums and Claim 7 hold as stated; see
`Papers/arxiv_2501_00102/CirculantFormula.lean` and `README.md#formalization-notes` for the
`(ℓ - 1).choose 2` shift in the proof of Claim 8).
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2501_00102

/-! ### Section 1: Appendix B Sums and Rough `D(n, [1, m])` Approximation -/

section AppendixBAndRoughApproximation

private def diagDetourSum (m a r : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 a, ∑ j ∈ Finset.Icc 1 (a - i),
    ((a * (m + 1) + 1 + r - j - i + m - 1) / m - (j + i))

private lemma diagDetourSum_eq_sum_s (m a r : ℕ) :
    diagDetourSum m a r =
      ∑ s ∈ Finset.Icc 2 a, (s - 1) * ((a * (m + 1) + 1 + r - s + m - 1) / m - s) := by
  let S := (Finset.Icc 1 a).sigma fun i ↦ Finset.Icc 1 (a - i)
  rw [diagDetourSum, Finset.sum_sigma']
  have hfib : (∑ s ∈ Finset.Icc 2 a, ∑ q ∈ S with q.1 + q.2 = s,
      ((a * (m + 1) + 1 + r - q.2 - q.1 + m - 1) / m - (q.2 + q.1))) =
      ∑ q ∈ S, ((a * (m + 1) + 1 + r - q.2 - q.1 + m - 1) / m - (q.2 + q.1)) :=
    Finset.sum_fiberwise_of_maps_to (fun q hq ↦ by
      simp only [S, Finset.mem_sigma, Finset.mem_Icc] at hq
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩) _
  rw [← hfib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs' := Finset.mem_Icc.mp hs
  have hconst : ∀ q ∈ S.filter (fun q ↦ q.1 + q.2 = s),
      ((a * (m + 1) + 1 + r - q.2 - q.1 + m - 1) / m - (q.2 + q.1)) =
        ((a * (m + 1) + 1 + r - s + m - 1) / m - s) := fun q hq ↦ by
    have heq := (Finset.mem_filter.mp hq).2
    rw [show q.2 + q.1 = s by omega,
      show a * (m + 1) + 1 + r - q.2 - q.1 = a * (m + 1) + 1 + r - s by omega]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  congr 1
  have hcard : (S.filter (fun q ↦ q.1 + q.2 = s)).card = (Finset.Icc 1 (s - 1)).card := by
    refine Finset.card_bij (fun q _ ↦ q.1) ?_ ?_ ?_
    · intro ⟨i, j⟩ hq
      simp only [S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc] at hq
      rcases hq with ⟨⟨⟨hi1, _⟩, ⟨hj1, _⟩⟩, hsum⟩
      have hi_le : i ≤ s - 1 := by change i + j = s at hsum; omega
      exact Finset.mem_Icc.mpr ⟨hi1, hi_le⟩
    · intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ hi
      simp only [S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc] at h₁ h₂
      dsimp only at hi
      have hj : j₁ = j₂ := by omega
      subst hi; subst hj; rfl
    · intro i hi
      have hi' := Finset.mem_Icc.mp hi
      refine ⟨⟨i, s - i⟩, ?_, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc]
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
  rw [hcard, Nat.card_Icc]; omega

private lemma sum_Icc_linear_mul_choose_two (n : ℕ) :
    2 * (∑ s ∈ Finset.Icc 1 n, s) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]; ring

private lemma two_mul_choose_two_eq (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

private lemma two_mul_choose_two_z {n : ℕ} (hn : 1 ≤ n) :
    2 * ((n.choose 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  have h := two_mul_choose_two_eq n
  zify [hn] at h
  exact h

private lemma sum_Icc_eq_choose_two (n : ℕ) :
    (∑ s ∈ Finset.Icc 1 n, s) = (n + 1).choose 2 := by
  have h1 := sum_Icc_linear_mul_choose_two n
  have h2 := two_mul_choose_two_eq (n + 1)
  rw [show n + 1 - 1 = n by omega] at h2
  nlinarith

private lemma sum_Icc_one_sub_mul (a : ℕ) :
    (∑ s ∈ Finset.Icc 1 a, s * (a - s)) = (a + 1).choose 3 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, mul_zero, add_zero]
    have hsplit : ∑ s ∈ Finset.Icc 1 a, s * (a + 1 - s) =
        ∑ s ∈ Finset.Icc 1 a, (s * (a - s) + s) :=
      Finset.sum_congr rfl fun s hs ↦ by
        have := (Finset.mem_Icc.mp hs).2
        rw [show a + 1 - s = (a - s) + 1 by omega, mul_add, mul_one]
    rw [hsplit, Finset.sum_add_distrib, ih, sum_Icc_eq_choose_two a,
      add_comm ((a + 1).choose 3)]
    exact (Nat.choose_succ_succ (a + 1) 2).symm

private lemma sum_Icc_two_shift (n : ℕ) (f : ℕ → ℕ) :
    (∑ s ∈ Finset.Icc 2 n, f (s - 1)) = ∑ t ∈ Finset.Icc 1 (n - 1), f t :=
  Finset.sum_bij (fun s _ ↦ s - 1)
    (fun s hs ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hs; omega,
      by have := Finset.mem_Icc.mp hs; omega⟩)
    (fun s₁ h₁ s₂ h₂ eq ↦ by
      have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega)
    (fun t ht ↦ ⟨t + 1, Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp ht; omega,
      by have := Finset.mem_Icc.mp ht; omega⟩, by omega⟩)
    (fun _ _ ↦ rfl)

private lemma sum_Icc_two_sub_mul_succ (a : ℕ) :
    (∑ s ∈ Finset.Icc 2 a, (s - 1) * (a - s)) = a.choose 3 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha1
  · simp
  · have hcongr : ∑ s ∈ Finset.Icc 2 a, (s - 1) * (a - s) =
        ∑ s ∈ Finset.Icc 2 a, (s - 1) * ((a - 1) - (s - 1)) :=
      Finset.sum_congr rfl fun s hs ↦ by
        have := Finset.mem_Icc.mp hs; congr 1; omega
    rw [hcongr, sum_Icc_two_shift a (fun t ↦ t * ((a - 1) - t)),
      sum_Icc_one_sub_mul (a - 1), Nat.sub_add_cancel ha1]

private lemma ceilDiv_add_mul {x k m : ℕ} (hm : 1 ≤ m) :
    (x + k * m + m - 1) / m = k + (x + m - 1) / m := by
  have h1 : x + k * m + m - 1 = (x + m - 1) + k * m := by omega
  rw [h1, Nat.add_mul_div_right _ _ hm, add_comm]

private lemma sum_Icc_one_six (f : ℕ → ℕ) :
    (∑ k ∈ Finset.Icc 1 6, f k) = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  have hI : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
  rw [hI, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma sum_weighted_ceilDiv_6m (m : ℕ) (hm : 2 ≤ m) :
    (∑ t ∈ Finset.Icc 1 (6 * m - 2), t * ((6 * m - 1 - t + m - 1) / m)) =
      ∑ k ∈ Finset.Icc 1 6, (k * m - 1).choose 2 := by
  have hceil_step : ∀ t ∈ Finset.Icc 1 (6 * m - 2),
      t * ((6 * m - 1 - t + m - 1) / m) =
        ∑ k ∈ Finset.Icc 1 6, (if t ≤ k * m - 2 then t else 0) := by
    intro t ht
    have ht' := Finset.mem_Icc.mp ht
    have hdiv : ∀ q : ℕ, 1 ≤ q → q ≤ 6 →
        (q - 1) * m + 1 ≤ 6 * m - 1 - t → 6 * m - 1 - t ≤ q * m →
        (6 * m - 1 - t + m - 1) / m = q := fun q hq1 hq6 hlo hhi ↦ by
      have h1 : q * m ≤ 6 * m - 1 - t + m - 1 := by
        have hqm : (q - 1) * m + m = q * m := calc
          (q - 1) * m + m = (q - 1 + 1) * m := by ring
          _ = q * m := by rw [Nat.sub_add_cancel hq1]
        omega
      have h2 : 6 * m - 1 - t + m - 1 < (q + 1) * m := by
        have : (q + 1) * m = q * m + m := by ring
        omega
      exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr h2))
        ((Nat.le_div_iff_mul_le (by omega)).mpr h1)
    rw [sum_Icc_one_six (fun k ↦ if t ≤ k * m - 2 then t else 0), one_mul]
    by_cases h1 : t ≤ m - 2
    · rw [hdiv 6 (by omega) (by omega) (by omega) (by omega)]
      simp [h1, show t ≤ 2 * m - 2 by omega, show t ≤ 3 * m - 2 by omega,
        show t ≤ 4 * m - 2 by omega, show t ≤ 5 * m - 2 by omega,
        show t ≤ 6 * m - 2 by omega]; ring
    · by_cases h2 : t ≤ 2 * m - 2
      · rw [hdiv 5 (by omega) (by omega) (by omega) (by omega)]
        simp [h1, h2, show t ≤ 3 * m - 2 by omega, show t ≤ 4 * m - 2 by omega,
          show t ≤ 5 * m - 2 by omega, show t ≤ 6 * m - 2 by omega]; ring
      · by_cases h3 : t ≤ 3 * m - 2
        · rw [hdiv 4 (by omega) (by omega) (by omega) (by omega)]
          simp [h1, h2, h3, show t ≤ 4 * m - 2 by omega, show t ≤ 5 * m - 2 by omega,
            show t ≤ 6 * m - 2 by omega]; ring
        · by_cases h4 : t ≤ 4 * m - 2
          · rw [hdiv 3 (by omega) (by omega) (by omega) (by omega)]
            simp [h1, h2, h3, h4, show t ≤ 5 * m - 2 by omega,
              show t ≤ 6 * m - 2 by omega]; ring
          · by_cases h5 : t ≤ 5 * m - 2
            · rw [hdiv 2 (by omega) (by omega) (by omega) (by omega)]
              simp [h1, h2, h3, h4, h5, show t ≤ 6 * m - 2 by omega]; ring
            · rw [hdiv 1 (by omega) (by omega) (by omega) (by omega)]
              simp [h1, h2, h3, h4, h5, ht'.2]
  rw [Finset.sum_congr rfl hceil_step, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := Finset.mem_Icc.mp hk
  have hk2 : 2 ≤ k * m := by nlinarith
  have hk_le : k * m - 2 ≤ 6 * m - 2 := by
    have := Nat.mul_le_mul_right m hk'.2; omega
  have hcond : ∀ t ∈ Finset.Icc 1 (k * m - 2), (if t ≤ k * m - 2 then t else 0) = t := fun t ht ↦
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mp ht).2 h
  have hsplit_k : Finset.Icc 1 (6 * m - 2) = Finset.Icc 1 (k * m - 2) ∪
      Finset.Icc (k * m - 1) (6 * m - 2) := by
    ext t; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 (k * m - 2)) (Finset.Icc (k * m - 1) (6 * m - 2)) :=
    Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
      simp only [Finset.mem_Icc] at ht1 ht2; omega
  have hzero : ∀ t ∈ Finset.Icc (k * m - 1) (6 * m - 2),
      (if t ≤ k * m - 2 then t else 0) = 0 := fun t ht ↦
    ite_eq_right_iff.mpr fun h ↦ by simp only [Finset.mem_Icc] at ht; omega
  rw [hsplit_k, Finset.sum_union hdisj, Finset.sum_eq_zero hzero, add_zero,
    Finset.sum_congr rfl hcond, sum_Icc_eq_choose_two, show k * m - 2 + 1 = k * m - 1 by omega]

private lemma diagDetourSum_appB_top (m : ℕ) (hm : 2 ≤ m) :
    diagDetourSum m (6 * m - 1) m =
      (6 * m).choose 3 + ∑ k ∈ Finset.Icc 1 6, (k * m - 1).choose 2 := by
  rw [diagDetourSum_eq_sum_s]
  have hterm : ∀ s ∈ Finset.Icc 2 (6 * m - 1),
      (s - 1) * (((6 * m - 1) * (m + 1) + 1 + m - s + m - 1) / m - s) =
        (s - 1) * ((6 * m - s) + (6 * m - s + m - 1) / m) := by
    intro s hs
    have hs' := Finset.mem_Icc.mp hs
    have hn : (6 * m - 1) * (m + 1) + 1 + m = 6 * m * m + 6 * m := by
      zify [show 1 ≤ 6 * m by omega]; ring
    have hs_le : s ≤ 6 * m * m + 6 * m := by nlinarith
    have hmul : (6 * m - 1) * (m + 1) + 1 + m - s + m - 1 =
        (6 * m - s) + (6 * m) * m + m - 1 := by
      rw [hn]
      zify [show s ≤ 6 * m by omega, hs_le,
        show 1 ≤ 6 * m * m + 6 * m - s + m by nlinarith,
        show 1 ≤ (6 * m - s) + (6 * m) * m + m by nlinarith]; ring
    rw [hmul, ceilDiv_add_mul (by omega)]
    congr 1
    exact Nat.sub_add_comm (show s ≤ 6 * m by omega)
  rw [Finset.sum_congr rfl hterm]
  have hsplit : (∑ s ∈ Finset.Icc 2 (6 * m - 1),
      (s - 1) * ((6 * m - s) + (6 * m - s + m - 1) / m)) =
      (∑ s ∈ Finset.Icc 2 (6 * m - 1), (s - 1) * (6 * m - s)) +
      (∑ s ∈ Finset.Icc 2 (6 * m - 1), (s - 1) * ((6 * m - s + m - 1) / m)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hsplit]
  have hfirst : (∑ s ∈ Finset.Icc 2 (6 * m - 1), (s - 1) * (6 * m - s)) = (6 * m).choose 3 := by
    have h1 := sum_Icc_two_sub_mul_succ (6 * m)
    rw [show 6 * m = (6 * m - 1) + 1 by omega,
      Finset.sum_Icc_succ_top (by omega) (fun s ↦ (s - 1) * ((6 * m - 1 + 1) - s)),
      Nat.sub_self, mul_zero, add_zero] at h1
    simpa [show 6 * m - 1 + 1 = 6 * m by omega] using h1
  rw [hfirst]; congr 1
  have hcongr : (∑ s ∈ Finset.Icc 2 (6 * m - 1), (s - 1) * ((6 * m - s + m - 1) / m)) =
      ∑ s ∈ Finset.Icc 2 (6 * m - 1), (s - 1) * ((6 * m - 1 - (s - 1) + m - 1) / m) :=
    Finset.sum_congr rfl fun s hs ↦ by
      have := Finset.mem_Icc.mp hs
      rw [show 6 * m - 1 - (s - 1) = 6 * m - s by omega]
  rw [hcongr, sum_Icc_two_shift (6 * m - 1) (fun t ↦ t * ((6 * m - 1 - t + m - 1) / m)),
    show 6 * m - 1 - 1 = 6 * m - 2 by omega, sum_weighted_ceilDiv_6m m hm]

/-- **Top-endpoint detour sum** (`a = 6m - 1`, `r = m`):
exact closed form of the vertex-deletion detour sum on `D(6m(m + 1), [1, m])`. -/
theorem sum_detours_appB_top {m : ℕ} (hm : 2 ≤ m) :
    (∑ u : {x : ZMod ((6 * m - 1) * (m + 1) + 1 + m) // x ≠ 0},
      ∑ w : {x : ZMod ((6 * m - 1) * (m + 1) + 1 + m) // x ≠ 0},
        ((deleteVert (circulantDigraph ((6 * m - 1) * (m + 1) + 1 + m) (Finset.Icc 1 m)) 0).dist
            u w -
          (circulantDigraph ((6 * m - 1) * (m + 1) + 1 + m) (Finset.Icc 1 m)).dist u.1 w.1)) =
      (6 * m).choose 3 + (∑ k ∈ Finset.Icc 1 6, (k * m - 1).choose 2) + (6 * m - 1).choose 2 := by
  rw [sum_detours_circulant_Icc hm (by omega) le_rfl]
  exact congrArg (· + (6 * m - 1).choose 2) (diagDetourSum_appB_top m hm)

private lemma two_mul_choose_two_sub_one_z {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) :
    2 * (((k * m - 1).choose 2 : ℕ) : ℤ) = ((k : ℤ) * m - 1) * ((k : ℤ) * m - 2) := by
  have hk2 : 2 ≤ k * m := Nat.le_trans hm (Nat.le_mul_of_pos_left m hk)
  have h := two_mul_choose_two_z (show 1 ≤ k * m - 1 by omega)
  have hkm : ((k * m - 1 : ℕ) : ℤ) = (k : ℤ) * m - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_one]
  rw [hkm] at h
  linear_combination h

private lemma six_mul_sum_choose_two (m : ℕ) (hm : 2 ≤ m) :
    2 * (∑ k ∈ Finset.Icc 1 6, (k * m - 1).choose 2) = 91 * m ^ 2 - 63 * m + 12 := by
  rw [sum_Icc_one_six (fun k ↦ (k * m - 1).choose 2)]
  have h1 := two_mul_choose_two_sub_one_z (k := 1) (by omega) hm
  have h2 := two_mul_choose_two_sub_one_z (k := 2) (by omega) hm
  have h3 := two_mul_choose_two_sub_one_z (k := 3) (by omega) hm
  have h4 := two_mul_choose_two_sub_one_z (k := 4) (by omega) hm
  have h5 := two_mul_choose_two_sub_one_z (k := 5) (by omega) hm
  have h6 := two_mul_choose_two_sub_one_z (k := 6) (by omega) hm
  zify [show 63 * m ≤ 91 * m ^ 2 by nlinarith]
  linear_combination h1 + h2 + h3 + h4 + h5 + h6

private lemma six_mul_choose_three_eq (n : ℕ) :
    6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one] at h
  rw [show Nat.factorial 3 = 6 by decide] at h
  nlinarith

private lemma two_mul_choose_three_6m_z (m : ℕ) (hm : 2 ≤ m) :
    2 * (((6 * m).choose 3 : ℕ) : ℤ) = 72 * (m : ℤ) ^ 3 - 36 * m ^ 2 + 4 * m := by
  have h3 := six_mul_choose_three_eq (6 * m)
  have h3_z : 6 * (((6 * m).choose 3 : ℕ) : ℤ) = (6 * m : ℤ) * (6 * m - 1) * (6 * m - 2) := by
    zify [show 1 ≤ 6 * m by omega, show 2 ≤ 6 * m by omega] at h3 ⊢; exact h3
  linarith

/-- **Top-endpoint exact `W(D) - W(D \ v)` polynomial** (`a = 6m - 1`, `r = m`):
`2 * (W(D) - W(D \ v)) = -(7 m^2 - 65 m + 14)` (`< 0` for `m ≥ 10`). -/
theorem two_mul_totalDist_sub_deleteVert_appB_top {m : ℕ} (hm : 2 ≤ m)
    (v : ZMod ((6 * m - 1) * (m + 1) + 1 + m)) :
    2 * ((totalDist (circulantDigraph ((6 * m - 1) * (m + 1) + 1 + m) (Finset.Icc 1 m)) : ℤ) -
        (totalDist (deleteVert (circulantDigraph ((6 * m - 1) * (m + 1) + 1 + m)
          (Finset.Icc 1 m)) v) : ℤ)) =
      -(7 * (m : ℤ) ^ 2 - 65 * m + 14) := by
  rw [totalDist_sub_deleteVert_circulant_Icc hm (by omega) le_rfl v]
  change 2 * (2 * (((m + 1) * (6 * m - 1 + 1).choose 2 + m * (6 * m - 1 + 1) : ℕ) : ℤ) -
    ((diagDetourSum m (6 * m - 1) m + (6 * m - 1).choose 2 : ℕ) : ℤ)) = _
  rw [diagDetourSum_appB_top m hm]
  have h1 := two_mul_choose_two_z (show 1 ≤ 6 * m - 1 + 1 by omega)
  have h2 := two_mul_choose_two_z (show 1 ≤ 6 * m - 1 by omega)
  have h4 := six_mul_sum_choose_two m hm
  have hm_z : ((6 * m - 1 + 1 : ℕ) : ℤ) = 6 * m := by zify [show 1 ≤ 6 * m by omega]; ring
  have hm_z1 : ((6 * m - 1 : ℕ) : ℤ) = 6 * m - 1 := by zify [show 1 ≤ 6 * m by omega]
  rw [hm_z] at h1
  rw [hm_z1] at h2
  have h4_z : 2 * (∑ k ∈ Finset.Icc 1 6, (((k * m - 1).choose 2 : ℕ) : ℤ)) =
      91 * (m : ℤ) ^ 2 - 63 * m + 12 := by
    have h4' : 2 * ((∑ k ∈ Finset.Icc 1 6, (k * m - 1).choose 2 : ℕ) : ℤ) =
        91 * (m : ℤ) ^ 2 - 63 * m + 12 := by
      zify [show 63 * m ≤ 91 * m ^ 2 by nlinarith] at h4
      exact h4
    push_cast at h4'; exact h4'
  have hc3_z := two_mul_choose_three_6m_z m hm
  have hsub : ((6 * m - 1 + 1).choose 2 : ℕ) = (6 * m).choose 2 := by
    rw [show 6 * m - 1 + 1 = 6 * m by omega]
  rw [hsub] at h1 ⊢
  push_cast
  rw [hm_z1]
  linear_combination 2 * ((m : ℤ) + 1) * h1 - hc3_z - h4_z - h2

private lemma diagDetourSum_appB_bot (m : ℕ) (hm : 2 ≤ m) :
    diagDetourSum m (6 * m - 1) 0 + (6 * m - 1).choose 2 =
      diagDetourSum m (6 * m - 1) m := by
  rw [diagDetourSum_appB_top m hm, diagDetourSum_eq_sum_s]
  have hterm : ∀ s ∈ Finset.Icc 2 (6 * m - 1),
      (s - 1) * (((6 * m - 1) * (m + 1) + 1 + 0 - s + m - 1) / m - s) =
        (s - 1) * ((6 * m - 1 - s) + (6 * m - s + m - 1) / m) := by
    intro s hs
    have hs' := Finset.mem_Icc.mp hs
    have hn : (6 * m - 1) * (m + 1) + 1 + 0 = 6 * m * m + 5 * m := by
      zify [show 1 ≤ 6 * m by omega]; ring
    have hmul : (6 * m - 1) * m = 6 * m * m - m := by
      zify [show 1 ≤ 6 * m by omega, show m ≤ 6 * m * m by nlinarith]; ring
    have hle1 : m ≤ 6 * m * m := by nlinarith
    have hle2 : s ≤ 6 * m * m + 5 * m := by nlinarith
    have hsplit : (6 * m - 1) * (m + 1) + 1 + 0 - s + m - 1 =
        (6 * m - s) + (6 * m - 1) * m + m - 1 := by
      rw [hn, hmul]
      zify [show s ≤ 6 * m by omega, hle1, hle2,
        show 1 ≤ 6 * m * m + 5 * m - s + m by nlinarith,
        show 1 ≤ (6 * m - s) + (6 * m * m - m) + m by nlinarith]; ring
    rw [hsplit, ceilDiv_add_mul (by omega)]
    congr 1
    exact Nat.sub_add_comm (show s ≤ 6 * m - 1 by omega)
  rw [Finset.sum_congr rfl hterm]
  have hsplit : (∑ s ∈ Finset.Icc 2 (6 * m - 1),
      (s - 1) * ((6 * m - 1 - s) + (6 * m - s + m - 1) / m)) =
      (∑ s ∈ Finset.Icc 2 (6 * m - 1), (s - 1) * (6 * m - 1 - s)) +
      (∑ s ∈ Finset.Icc 2 (6 * m - 1), (s - 1) * ((6 * m - s + m - 1) / m)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hsplit, sum_Icc_two_sub_mul_succ (6 * m - 1)]
  have hcongr : (∑ s ∈ Finset.Icc 2 (6 * m - 1), (s - 1) * ((6 * m - s + m - 1) / m)) =
      ∑ s ∈ Finset.Icc 2 (6 * m - 1), (s - 1) * ((6 * m - 1 - (s - 1) + m - 1) / m) :=
    Finset.sum_congr rfl fun s hs ↦ by
      have := Finset.mem_Icc.mp hs
      rw [show 6 * m - 1 - (s - 1) = 6 * m - s by omega]
  rw [hcongr, sum_Icc_two_shift (6 * m - 1) (fun t ↦ t * ((6 * m - 1 - t + m - 1) / m)),
    show 6 * m - 1 - 1 = 6 * m - 2 by omega, sum_weighted_ceilDiv_6m m hm]
  have hpas := Nat.choose_succ_succ (6 * m - 1) 2
  rw [show Nat.succ 2 = 3 from rfl, Nat.succ_eq_add_one,
    show 6 * m - 1 + 1 = 6 * m by omega] at hpas
  omega

/-- **Bottom-endpoint detour sum** (`a = 6m - 1`, `r = 0`):
exact identity relating the `r = 0` detour sum to `(6m).choose 3` and the `k m - 1` terms. -/
theorem sum_detours_appB_bot {m : ℕ} (hm : 2 ≤ m) :
    (∑ u : {x : ZMod ((6 * m - 1) * (m + 1) + 1 + 0) // x ≠ 0},
      ∑ w : {x : ZMod ((6 * m - 1) * (m + 1) + 1 + 0) // x ≠ 0},
        ((deleteVert (circulantDigraph ((6 * m - 1) * (m + 1) + 1 + 0) (Finset.Icc 1 m)) 0).dist
            u w -
          (circulantDigraph ((6 * m - 1) * (m + 1) + 1 + 0) (Finset.Icc 1 m)).dist u.1 w.1)) =
      (6 * m).choose 3 + ∑ k ∈ Finset.Icc 1 6, (k * m - 1).choose 2 := by
  rw [sum_detours_circulant_Icc hm (by omega) (Nat.zero_le m)]
  change diagDetourSum m (6 * m - 1) 0 + (6 * m - 1).choose 2 = _
  rw [diagDetourSum_appB_bot m hm, diagDetourSum_appB_top m hm]

/-- **Bottom-endpoint exact `W(D) - W(D \ v)` polynomial** (`a = 6m - 1`, `r = 0`):
`2 * (W(D) - W(D \ v)) = 5 * m ^ 2 + 47 * m - 12` (`> 0` for `m ≥ 2`). -/
theorem two_mul_totalDist_sub_deleteVert_appB_bot {m : ℕ} (hm : 2 ≤ m)
    (v : ZMod ((6 * m - 1) * (m + 1) + 1 + 0)) :
    2 * ((totalDist (circulantDigraph ((6 * m - 1) * (m + 1) + 1 + 0) (Finset.Icc 1 m)) : ℤ) -
        (totalDist (deleteVert (circulantDigraph ((6 * m - 1) * (m + 1) + 1 + 0)
          (Finset.Icc 1 m)) v) : ℤ)) =
      5 * (m : ℤ) ^ 2 + 47 * m - 12 := by
  rw [totalDist_sub_deleteVert_circulant_Icc hm (by omega) (Nat.zero_le m) v]
  change 2 * (2 * (((m + 1) * (6 * m - 1 + 1).choose 2 + 0 * (6 * m - 1 + 1) : ℕ) : ℤ) -
    ((diagDetourSum m (6 * m - 1) 0 + (6 * m - 1).choose 2 : ℕ) : ℤ)) = _
  rw [diagDetourSum_appB_bot m hm, diagDetourSum_appB_top m hm]
  have h1 := two_mul_choose_two_z (show 1 ≤ 6 * m - 1 + 1 by omega)
  have h4 := six_mul_sum_choose_two m hm
  have hm_z : ((6 * m - 1 + 1 : ℕ) : ℤ) = 6 * m := by zify [show 1 ≤ 6 * m by omega]; ring
  rw [hm_z] at h1
  have h4_z : 2 * (∑ k ∈ Finset.Icc 1 6, (((k * m - 1).choose 2 : ℕ) : ℤ)) =
      91 * (m : ℤ) ^ 2 - 63 * m + 12 := by
    have h4' : 2 * ((∑ k ∈ Finset.Icc 1 6, (k * m - 1).choose 2 : ℕ) : ℤ) =
        91 * (m : ℤ) ^ 2 - 63 * m + 12 := by
      zify [show 63 * m ≤ 91 * m ^ 2 by nlinarith] at h4; exact h4
    push_cast at h4'; exact h4'
  have hc3_z := two_mul_choose_three_6m_z m hm
  have hsub : ((6 * m - 1 + 1).choose 2 : ℕ) = (6 * m).choose 2 := by
    rw [show 6 * m - 1 + 1 = 6 * m by omega]
  rw [hsub] at h1 ⊢
  push_cast
  have h0_z : (0 : ℤ) * (↑(6 * m - 1) + 1) = 0 := zero_mul _
  rw [h0_z]
  linear_combination 2 * ((m : ℤ) + 1) * h1 - hc3_z - h4_z

private lemma ceilDiv_step_eq (x m : ℕ) (hm : 1 ≤ m) :
    (x + 1 + m - 1) / m = (x + m - 1) / m + if m ∣ x then 1 else 0 := by
  have hdiv : (x + m - 1) / m * m + (x + m - 1) % m = x + m - 1 := by
    rw [mul_comm]; exact Nat.div_add_mod (x + m - 1) m
  have hmod : (x + m - 1) % m < m := Nat.mod_lt (x + m - 1) hm
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    rcases k with _ | k
    · simp only [mul_zero, zero_add, Nat.div_eq_of_lt (show m - 1 < m by omega)]
      rw [show 1 + m - 1 = m by omega, Nat.div_self hm]
    · have hL : (m * (k + 1) + 1 + m - 1) / m = k + 2 := by
        have hkm : m * (k + 1) + 1 + m - 1 = (k + 2) * m := by
          rw [add_assoc (m * (k + 1)), Nat.add_sub_assoc (by omega),
            show 1 + m - 1 = m by omega]; ring
        rw [hkm]; exact Nat.mul_div_left _ hm
      have hR : (m * (k + 1) + m - 1) / m = k + 1 := by
        have hkm : m * (k + 1) + m - 1 = (m - 1) + (k + 1) * m := by
          rw [Nat.add_sub_assoc hm, Nat.add_comm, mul_comm]
        rw [hkm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt (by omega), zero_add]
      rw [hL, hR]
  · rw [add_zero]
    have hx_pos : 1 ≤ x := Nat.pos_of_ne_zero fun hx0 ↦ hdvd (hx0 ▸ dvd_zero m)
    have hmod_ne : (x + m - 1) % m ≠ m - 1 := by
      intro heq; apply hdvd
      refine ⟨(x + m - 1) / m, ?_⟩
      have h1 : (x + m - 1) / m * m + (m - 1) = x + (m - 1) := by
        calc (x + m - 1) / m * m + (m - 1)
            = (x + m - 1) / m * m + (x + m - 1) % m := by rw [heq]
          _ = x + m - 1 := hdiv
          _ = x + (m - 1) := Nat.add_sub_assoc hm x
      exact (Nat.add_right_cancel h1).symm.trans (mul_comm _ _)
    have hlt : x + 1 + m - 1 < ((x + m - 1) / m + 1) * m := by
      have hmul : ((x + m - 1) / m + 1) * m = (x + m - 1) / m * m + m := by ring
      have hmod_lt : (x + m - 1) % m < m - 1 := lt_of_le_of_ne (by omega) hmod_ne
      omega
    have hge : (x + m - 1) / m * m ≤ x + 1 + m - 1 := by omega
    exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm).mpr hlt))
      ((Nat.le_div_iff_mul_le hm).mpr hge)

private lemma diagDetourSum_appB_step_bound (m r : ℕ) (hm : 2 ≤ m) (hr : r < m) :
    diagDetourSum m (6 * m - 1) (r + 1) ≤ diagDetourSum m (6 * m - 1) r + (21 * m - 12) := by
  rw [diagDetourSum_eq_sum_s, diagDetourSum_eq_sum_s]
  have hle_sum : ∑ s ∈ Finset.Icc 2 (6 * m - 1),
      (s - 1) * (((6 * m - 1) * (m + 1) + 1 + (r + 1) - s + m - 1) / m - s) ≤
      ∑ s ∈ Finset.Icc 2 (6 * m - 1),
        ((s - 1) * (((6 * m - 1) * (m + 1) + 1 + r - s + m - 1) / m - s) +
          if m ∣ ((6 * m - 1) * (m + 1) + 1 + r - s) then s - 1 else 0) := by
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hs' := Finset.mem_Icc.mp hs
    have hs_le : s ≤ (6 * m - 1) * (m + 1) + 1 + r := by nlinarith
    have hsub : (6 * m - 1) * (m + 1) + 1 + (r + 1) - s =
        ((6 * m - 1) * (m + 1) + 1 + r - s) + 1 := by omega
    rw [hsub, ceilDiv_step_eq _ m (by omega)]
    split_ifs with hdvd
    · rcases le_or_gt s (((6 * m - 1) * (m + 1) + 1 + r - s + m - 1) / m) with hle | hgt
      · have : ((6 * m - 1) * (m + 1) + 1 + r - s + m - 1) / m + 1 - s =
            (((6 * m - 1) * (m + 1) + 1 + r - s + m - 1) / m - s) + 1 := by omega
        rw [this, mul_add, mul_one]
      · have : ((6 * m - 1) * (m + 1) + 1 + r - s + m - 1) / m + 1 - s ≤ 1 := by omega
        have hmul : (s - 1) * (((6 * m - 1) * (m + 1) + 1 + r - s + m - 1) / m + 1 - s) ≤
            (s - 1) * 1 := Nat.mul_le_mul_left (s - 1) this
        omega
    · rw [add_zero]; exact le_rfl
  rw [Finset.sum_add_distrib] at hle_sum
  suffices hjump : (∑ s ∈ Finset.Icc 2 (6 * m - 1),
      if m ∣ ((6 * m - 1) * (m + 1) + 1 + r - s) then s - 1 else 0) ≤ 21 * m - 12 by omega
  have hdvd_mod : ∀ s ∈ Finset.Icc 2 (6 * m - 1),
      m ∣ ((6 * m - 1) * (m + 1) + 1 + r - s) → s = (s / m) * m + r := fun s hs hdvd ↦ by
    have hs' := Finset.mem_Icc.mp hs
    obtain ⟨q, hq⟩ := hdvd
    have heq : (6 * m - 1) * (m + 1) + 1 + r = (6 * m + 5) * m + r := by
      zify [show 1 ≤ 6 * m by omega]; ring
    have hs_le : s ≤ (6 * m + 5) * m + r := by nlinarith
    have hqm : m * q + s = (6 * m + 5) * m + r := by
      rw [heq] at hq
      have := congrArg (· + s) hq
      rw [Nat.sub_add_cancel hs_le] at this
      linarith
    have hq_le : q ≤ 6 * m + 5 := by
      by_contra hgt
      have h1 : 6 * m + 6 ≤ q := by omega
      have h2 : (6 * m + 6) * m ≤ q * m := Nat.mul_le_mul_right m h1
      nlinarith
    have hs_eq : s = (6 * m + 5 - q) * m + r := by
      zify [hs_le, hq_le]; linarith
    have hdiv_eq : s / m = 6 * m + 5 - q := by
      rw [hs_eq, add_comm, Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt hr, zero_add]
    rw [hdiv_eq]; exact hs_eq
  let T := (Finset.Icc 2 (6 * m - 1)).filter
    (fun s ↦ m ∣ ((6 * m - 1) * (m + 1) + 1 + r - s))
  have hT_sub : T ⊆ (Finset.range 6).image (fun k ↦ k * m + r) := by
    intro s hs
    have hs' := Finset.mem_filter.mp hs
    have hs_icc := Finset.mem_Icc.mp hs'.1
    have hs_eq := hdvd_mod s hs'.1 hs'.2
    exact Finset.mem_image.mpr
      ⟨s / m, Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by omega)), hs_eq.symm⟩
  have hinj : Function.Injective (fun k ↦ k * m + r) := fun k₁ k₂ h ↦ by
    have hmul : k₁ * m = k₂ * m := Nat.add_right_cancel h
    exact Nat.mul_right_cancel (by omega) hmul
  have hsum_le : (∑ s ∈ Finset.Icc 2 (6 * m - 1),
      if m ∣ ((6 * m - 1) * (m + 1) + 1 + r - s) then s - 1 else 0) ≤
      ∑ k ∈ Finset.range 6, (k * m + r - 1) := by
    rw [show (∑ s ∈ Finset.Icc 2 (6 * m - 1),
        if m ∣ ((6 * m - 1) * (m + 1) + 1 + r - s) then s - 1 else 0) =
        ∑ s ∈ T, (s - 1) by simp [T, Finset.sum_filter]]
    calc ∑ s ∈ T, (s - 1)
        ≤ ∑ s ∈ (Finset.range 6).image (fun k ↦ k * m + r), (s - 1) :=
          Finset.sum_le_sum_of_subset hT_sub
      _ = ∑ k ∈ Finset.range 6, (k * m + r - 1) :=
          Finset.sum_image (fun _ _ _ _ h ↦ hinj h)
  have hsum6 : (∑ k ∈ Finset.range 6, (k * m + r - 1)) ≤ 21 * m - 12 := by
    have h6 : Finset.range 6 = {0, 1, 2, 3, 4, 5} := by decide
    rw [h6, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    omega
  omega

/-- **Single-step `r`-increment bound** (`a = 6m - 1`):
increasing `r` by `1` decreases `W(D) - W(D \ v)` by at most `9 * m - 12`. -/
theorem totalDist_sub_deleteVert_appB_step {m r : ℕ} (hm : 2 ≤ m) (hr : r < m)
    (v₁ : ZMod ((6 * m - 1) * (m + 1) + 1 + r))
    (v₂ : ZMod ((6 * m - 1) * (m + 1) + 1 + (r + 1))) :
    -(9 * (m : ℤ)) + 12 ≤
      ((totalDist (circulantDigraph ((6 * m - 1) * (m + 1) + 1 + (r + 1)) (Finset.Icc 1 m)) : ℤ) -
        (totalDist (deleteVert (circulantDigraph ((6 * m - 1) * (m + 1) + 1 + (r + 1))
          (Finset.Icc 1 m)) v₂) : ℤ)) -
      ((totalDist (circulantDigraph ((6 * m - 1) * (m + 1) + 1 + r) (Finset.Icc 1 m)) : ℤ) -
        (totalDist (deleteVert (circulantDigraph ((6 * m - 1) * (m + 1) + 1 + r)
          (Finset.Icc 1 m)) v₁) : ℤ)) := by
  rw [totalDist_sub_deleteVert_circulant_Icc hm (by omega) (by omega) v₁,
    totalDist_sub_deleteVert_circulant_Icc hm (by omega) (by omega) v₂]
  change -(9 * (m : ℤ)) + 12 ≤
    (2 * (((m + 1) * (6 * m - 1 + 1).choose 2 + (r + 1) * (6 * m - 1 + 1) : ℕ) : ℤ) -
      ((diagDetourSum m (6 * m - 1) (r + 1) + (6 * m - 1).choose 2 : ℕ) : ℤ)) -
    (2 * (((m + 1) * (6 * m - 1 + 1).choose 2 + r * (6 * m - 1 + 1) : ℕ) : ℤ) -
      ((diagDetourSum m (6 * m - 1) r + (6 * m - 1).choose 2 : ℕ) : ℤ))
  have hstep := diagDetourSum_appB_step_bound m r hm hr
  have hstep_z : (diagDetourSum m (6 * m - 1) (r + 1) : ℤ) ≤
      (diagDetourSum m (6 * m - 1) r : ℤ) + (21 * (m : ℤ) - 12) := by
    zify [show 12 ≤ 21 * m by omega] at hstep; exact hstep
  push_cast
  have h1 : (↑(6 * m - 1) : ℤ) + 1 = 6 * m := by zify [show 1 ≤ 6 * m by omega]; ring
  rw [h1]
  linarith

/-- **Rough `[1, m]` circulant approximation**: for any integer `z : ℤ` and any `m ≥ 4` with
`2 * |z| < 5 * m ^ 2 + 47 * m - 6` and `2 * |z| ≤ 7 * m ^ 2 - 65 * m + 8`, there exists
`r ≤ m` such that `n = (6 * m - 1) * (m + 1) + 1 + r` makes `W(D) - W(D \ v)` lie in
`[z - 9 * m, z - 3]` for `D = circulantDigraph n (Finset.Icc 1 m)`. -/
theorem exists_circulant_Icc_near_z {z : ℤ} {m : ℕ} (hm : 4 ≤ m)
    (hmz_bot : 2 * |z| < 5 * (m : ℤ) ^ 2 + 47 * m - 6)
    (hmz_top : 2 * |z| ≤ 7 * (m : ℤ) ^ 2 - 65 * m + 8) :
    ∃ r ≤ m, ∀ v : ZMod ((6 * m - 1) * (m + 1) + 1 + r),
      z - 9 * (m : ℤ) ≤
        (totalDist (circulantDigraph ((6 * m - 1) * (m + 1) + 1 + r) (Finset.Icc 1 m)) : ℤ) -
        (totalDist (deleteVert (circulantDigraph ((6 * m - 1) * (m + 1) + 1 + r)
          (Finset.Icc 1 m)) v) : ℤ) ∧
      (totalDist (circulantDigraph ((6 * m - 1) * (m + 1) + 1 + r) (Finset.Icc 1 m)) : ℤ) -
        (totalDist (deleteVert (circulantDigraph ((6 * m - 1) * (m + 1) + 1 + r)
          (Finset.Icc 1 m)) v) : ℤ) ≤ z - 3 := by
  let g : ℕ → ℤ := fun r ↦
    (totalDist (circulantDigraph ((6 * m - 1) * (m + 1) + 1 + r) (Finset.Icc 1 m)) : ℤ) -
      (totalDist (deleteVert (circulantDigraph ((6 * m - 1) * (m + 1) + 1 + r)
        (Finset.Icc 1 m)) 0) : ℤ)
  have hg_bot : z - 3 < g 0 := by
    have hbot := two_mul_totalDist_sub_deleteVert_appB_bot (m := m) (by omega) 0
    change 2 * g 0 = 5 * (m : ℤ) ^ 2 + 47 * m - 12 at hbot
    have hz_abs : z ≤ |z| := le_abs_self z
    linarith
  have hg_top : g m ≤ z - 3 := by
    have htop := two_mul_totalDist_sub_deleteVert_appB_top (m := m) (by omega) 0
    change 2 * g m = -(7 * (m : ℤ) ^ 2 - 65 * m + 14) at htop
    have hz_abs : -z ≤ |z| := neg_le_abs z
    linarith
  have hdec : ∃ r < m, z - 3 < g r ∧ g (r + 1) ≤ z - 3 := by
    by_contra hnone
    push Not at hnone
    have hgt : ∀ r ≤ m, z - 3 < g r := by
      intro r hr
      induction r with
      | zero => exact hg_bot
      | succ r ih => exact hnone r (by omega) (ih (by omega))
    exact absurd (hgt m le_rfl) (not_lt.mpr hg_top)
  obtain ⟨r, hrm, hgr, hgr1⟩ := hdec
  refine ⟨r + 1, by omega, fun v ↦ ?_⟩
  have hvt := isVertexTransitive_circulantDigraph ((6 * m - 1) * (m + 1) + 1 + (r + 1))
    (Finset.Icc 1 m)
  rw [totalDist_deleteVert_eq_of_isVertexTransitive hvt v 0]
  have hstep := totalDist_sub_deleteVert_appB_step (m := m) (r := r) (by omega) hrm 0 0
  change -(9 * (m : ℤ)) + 12 ≤ g (r + 1) - g r at hstep
  change z - 9 * (m : ℤ) ≤ g (r + 1) ∧ g (r + 1) ≤ z - 3
  exact ⟨by linarith, hgr1⟩

end AppendixBAndRoughApproximation

/-! ### Section 2: Circulant Sandwich Invariance and Odd-Jump Deletion -/

section CirculantSandwichAndOddPruning

/-- **Safe odd-jump pool**: odd jumps bounded by `(m - ℓ - 2) / 2`. Removing any subset
`T ⊆ circulantSafeOddPool m ℓ` from `circulantBaseSet m ℓ` increases both `σ⁺(v)` and `σ⁻(v)` by
`T.card` while keeping all non-trivial vertex-deletion detours unchanged, so
`W(D(n, S)) - W(D(n, S) \ v)` increases by `2 * T.card`. -/
def circulantSafeOddPool (m ℓ : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ((m - ℓ - 2) / 2)).filter Odd

lemma circulantSafeOddPool_def (m ℓ : ℕ) :
    circulantSafeOddPool m ℓ = (Finset.Icc 1 ((m - ℓ - 2) / 2)).filter Odd := rfl

@[simp, grind =] theorem mem_circulantSafeOddPool_iff {m ℓ k : ℕ} :
    k ∈ circulantSafeOddPool m ℓ ↔ 1 ≤ k ∧ k ≤ (m - ℓ - 2) / 2 ∧ Odd k := by
  simp [circulantSafeOddPool_def, and_assoc]

/-- Every jump in the safe odd pool lies in `circulantBaseSet m ℓ`. -/
theorem circulantSafeOddPool_subset_circulantBaseSet (m ℓ : ℕ) :
    circulantSafeOddPool m ℓ ⊆ circulantBaseSet m ℓ := fun k hk ↦ by
  rw [mem_circulantSafeOddPool_iff] at hk
  rw [mem_circulantBaseSet_iff]
  exact .inl ⟨hk.1, by omega⟩

/-- The safe odd pool has cardinality at least `(m - ℓ - 2) / 4`. -/
theorem card_circulantSafeOddPool (m ℓ : ℕ) :
    (m - ℓ - 2) / 4 ≤ (circulantSafeOddPool m ℓ).card := by
  have hsub : (Finset.range ((m - ℓ - 2) / 4)).image (fun j ↦ 2 * j + 1) ⊆
      circulantSafeOddPool m ℓ := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_range] at hj
    rw [mem_circulantSafeOddPool_iff]
    exact ⟨by omega, by omega, ⟨j, rfl⟩⟩
  have hinj : Function.Injective (fun j ↦ 2 * j + 1) := fun a b h ↦ by
    have : 2 * a = 2 * b := Nat.add_right_cancel h
    omega
  calc (m - ℓ - 2) / 4
      = (Finset.range ((m - ℓ - 2) / 4)).card := (Finset.card_range _).symm
    _ = ((Finset.range ((m - ℓ - 2) / 4)).image (fun j ↦ 2 * j + 1)).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (circulantSafeOddPool m ℓ).card := Finset.card_le_card hsub

/-- Every element of `circulantSafeOddPool m ℓ` is bounded by `(m - ℓ - 2) / 2 ≤ m - ℓ - 3`,
so `circulantMinSet m ℓ ⊆ circulantBaseSet m ℓ \ T` for any `T ⊆ circulantSafeOddPool m ℓ`. -/
theorem circulantMinSet_subset_sdiff_safeOddPool {m ℓ : ℕ} {T : Finset ℕ}
    (hT : T ⊆ circulantSafeOddPool m ℓ) :
    circulantMinSet m ℓ ⊆ circulantBaseSet m ℓ \ T := by
  intro k hk
  rw [mem_circulantMinSet_iff] at hk
  refine Finset.mem_sdiff.mpr ⟨hk.1, fun hkT ↦ ?_⟩
  have hpool := mem_circulantSafeOddPool_iff.mp (hT hkT)
  exact hk.2 ⟨hpool.1, by omega, hpool.2.2⟩

/-- Any `S = circulantBaseSet m ℓ \ T` (`T ⊆ circulantSafeOddPool m ℓ`, `2 * ℓ ≤ m - 3`) admits a
2-term decomposition `x₁ + x₂ = m` with `1 ≤ x₁ < x₂` in `S`. -/
lemma half_decomposition_m {m ℓ : ℕ} {T S : Finset ℕ}
    (hm : 6 ≤ m) (hℓ : 2 ≤ ℓ) (hℓm : 2 * ℓ ≤ m - 3)
    (hT : T ⊆ circulantSafeOddPool m ℓ) (hS : S = circulantBaseSet m ℓ \ T) :
    ∃ x₁ ∈ S, ∃ x₂ ∈ S, x₁ + x₂ = m ∧ 1 ≤ x₁ ∧ x₁ < x₂ := by
  subst hS
  have hnotT : ∀ x, (m - ℓ - 2) / 2 < x → x ≤ m - ℓ →
      x ∈ circulantBaseSet m ℓ \ T := fun x hx1 hx2 ↦
    Finset.mem_sdiff.mpr ⟨mem_circulantBaseSet_iff.mpr (.inl ⟨by omega, hx2⟩), fun hxT ↦ by
      have hp := mem_circulantSafeOddPool_iff.mp (hT hxT); omega⟩
  have heven_mem : ∀ x, 2 ≤ x → x ≤ m - ℓ → Even x → x ∈ circulantBaseSet m ℓ \ T :=
    fun x hx1 hx2 hev ↦ Finset.mem_sdiff.mpr
      ⟨mem_circulantBaseSet_iff.mpr (.inl ⟨by omega, hx2⟩), fun hxT ↦
        Nat.not_even_iff_odd.mpr (mem_circulantSafeOddPool_iff.mp (hT hxT)).2.2 hev⟩
  rcases Nat.even_or_odd ℓ with hℓev | hℓodd
  · exact ⟨ℓ, heven_mem ℓ (by omega) (by omega) hℓev,
      m - ℓ, hnotT (m - ℓ) (by omega) le_rfl, by omega, by omega, by omega⟩
  · exact ⟨ℓ + 1, heven_mem (ℓ + 1) (by omega) (by omega) hℓodd.add_one,
      m - ℓ - 1, hnotT (m - ℓ - 1) (by omega) (by omega), by omega, by omega, by omega⟩

private lemma two_step_replace_in_S {m ℓ : ℕ} {T S : Finset ℕ}
    (hm : 6 ≤ m) (hℓ : 2 ≤ ℓ) (hℓm : 2 * ℓ ≤ m - 3)
    (hT : T ⊆ circulantSafeOddPool m ℓ) (hS : S = circulantBaseSet m ℓ \ T)
    {a b : ℕ} (haT : a ∈ T) (hbB : b ∈ circulantBaseSet m ℓ)
    (hgt : m - ℓ < a + b) :
    ∃ a' ∈ S, ∃ b' ∈ S, a' + b' = a + b ∧ a' < b' := by
  have ha := mem_circulantSafeOddPool_iff.mp (hT haT)
  have heven_mem : ∀ x, 2 ≤ x → x ≤ m - ℓ → Even x → x ∈ S := fun x hx1 hx2 hev ↦ by
    subst hS
    exact Finset.mem_sdiff.mpr
      ⟨mem_circulantBaseSet_iff.mpr (.inl ⟨by omega, hx2⟩), fun hxT ↦
        Nat.not_even_iff_odd.mpr (mem_circulantSafeOddPool_iff.mp (hT hxT)).2.2 hev⟩
  have ha1_mem : a + 1 ∈ S :=
    heven_mem (a + 1) (by omega) (by omega) ha.2.2.add_one
  rw [mem_circulantBaseSet_iff] at hbB
  rcases hbB with ⟨hb1, hble⟩ | hbm1 | hbm
  · refine ⟨a + 1, ha1_mem, b - 1, ?_, by omega, by omega⟩
    subst hS
    refine Finset.mem_sdiff.mpr
      ⟨mem_circulantBaseSet_iff.mpr (.inl ⟨by omega, by omega⟩), fun hbT ↦ ?_⟩
    have hbp := mem_circulantSafeOddPool_iff.mp (hT hbT)
    omega
  · rw [hbm1] at hgt ⊢
    rcases eq_or_lt_of_le ha.1 with rfl | ha2
    · obtain ⟨x₁, hx₁, x₂, hx₂, hsum, _, hlt⟩ :=
        half_decomposition_m hm hℓ hℓm hT hS
      exact ⟨x₁, hx₁, x₂, hx₂, by omega, hlt⟩
    · have ha3 : 3 ≤ a := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt ha2) with rfl | ha3
        · exact absurd ha.2.2 (by decide)
        · exact ha3
      obtain ⟨k, hk_eq⟩ := ha.2.2
      have ham1_even : Even (a - 1) := ⟨k, by omega⟩
      refine ⟨a - 1, heven_mem (a - 1) (by omega) (by omega) ham1_even, m, ?_,
        by omega, by omega⟩
      subst hS
      refine Finset.mem_sdiff.mpr ⟨mem_circulantBaseSet_iff.mpr (.inr (.inr rfl)), fun hmT ↦ ?_⟩
      have hmp := mem_circulantSafeOddPool_iff.mp (hT hmT)
      omega
  · rw [hbm]
    refine ⟨a + 1, ha1_mem, m - 1, ?_, by omega, by omega⟩
    subst hS
    refine Finset.mem_sdiff.mpr ⟨mem_circulantBaseSet_iff.mpr (.inr (.inl rfl)), fun hmT ↦ ?_⟩
    have hmp := mem_circulantSafeOddPool_iff.mp (hT hmT)
    omega

/-- For `3 ≤ ℓ`, any `S = circulantBaseSet m ℓ \ T` (`T ⊆ circulantSafeOddPool m ℓ`,
`2 * ℓ ≤ m - 3`) admits a 2-term decomposition `y₁ + y₂ = m - 1` with `1 ≤ y₁ < y₂` in `S`. -/
lemma half_decomposition_m_sub_one {m ℓ : ℕ} {T S : Finset ℕ}
    (hm : 6 ≤ m) (hℓ : 3 ≤ ℓ) (hℓm : 2 * ℓ ≤ m - 3)
    (hT : T ⊆ circulantSafeOddPool m ℓ) (hS : S = circulantBaseSet m ℓ \ T) :
    ∃ y₁ ∈ S, ∃ y₂ ∈ S, y₁ + y₂ = m - 1 ∧ 1 ≤ y₁ ∧ y₁ < y₂ := by
  subst hS
  have hnotT : ∀ x, (m - ℓ - 2) / 2 < x → x ≤ m - ℓ →
      x ∈ circulantBaseSet m ℓ \ T := fun x hx1 hx2 ↦
    Finset.mem_sdiff.mpr ⟨mem_circulantBaseSet_iff.mpr (.inl ⟨by omega, hx2⟩), fun hxT ↦ by
      have hp := mem_circulantSafeOddPool_iff.mp (hT hxT); omega⟩
  have heven_mem : ∀ x, 2 ≤ x → x ≤ m - ℓ → Even x → x ∈ circulantBaseSet m ℓ \ T :=
    fun x hx1 hx2 hev ↦ Finset.mem_sdiff.mpr
      ⟨mem_circulantBaseSet_iff.mpr (.inl ⟨by omega, hx2⟩), fun hxT ↦
        Nat.not_even_iff_odd.mpr (mem_circulantSafeOddPool_iff.mp (hT hxT)).2.2 hev⟩
  rcases Nat.even_or_odd ℓ with hℓev | hℓodd
  · exact ⟨ℓ, heven_mem ℓ (by omega) (by omega) hℓev,
      m - ℓ - 1, hnotT (m - ℓ - 1) (by omega) (by omega), by omega, by omega, by omega⟩
  · by_cases hm4 : 2 * ℓ ≤ m - 4
    · exact ⟨ℓ + 1, heven_mem (ℓ + 1) (by omega) (by omega) hℓodd.add_one,
        m - ℓ - 2, hnotT (m - ℓ - 2) (by omega) (by omega), by omega, by omega, by omega⟩
    · have hmeq : m = 2 * ℓ + 3 := by omega
      have hℓ1_ev : Even (ℓ - 1) := by
        obtain ⟨k, hk⟩ := hℓodd
        exact ⟨k, by omega⟩
      exact ⟨ℓ - 1, heven_mem (ℓ - 1) (by omega) (by omega) hℓ1_ev,
        ℓ + 3, hnotT (ℓ + 3) (by omega) (by omega), by omega, by omega, by omega⟩

private lemma forwardSteps_walk_list_aux {m ℓ : ℕ} (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ)
    (hℓm : ℓ = 2 ∨ 2 * ℓ ≤ m - 1) :
    ∀ k x : ℕ, forwardSteps m ℓ x = k →
      ∃ L : List ℕ, (∀ s ∈ L, s ∈ circulantBaseSet m ℓ) ∧ L.sum = x ∧ L.length = k := by
  have hℓ_le_m : ℓ ≤ m := by omega
  intro k
  induction k with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by
      by_contra hxpos
      have : 0 < forwardSteps m ℓ x :=
        (forwardSteps_pos_iff hm hℓ_le_m).mpr (Nat.pos_of_ne_zero hxpos)
      omega
    subst hx0; exact ⟨[], by simp, rfl, rfl⟩
  | succ k ih =>
    intro x hx
    have hx1 : 1 ≤ x := (forwardSteps_pos_iff hm hℓ_le_m).mp (by omega)
    obtain ⟨s, hs, hsx, hpred⟩ := forwardSteps_pred hm hℓ hℓm hx1
    obtain ⟨L, hLB, hsum, hlen⟩ := ih (x - s) (by omega)
    exact ⟨s :: L, fun t ht ↦ (List.mem_cons.mp ht).elim (fun h ↦ h ▸ hs) (hLB t),
      by simp [hsum, hsx], by simp [hlen]⟩

private lemma forwardSteps_walk_list {m ℓ x : ℕ} (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ)
    (hℓm : ℓ = 2 ∨ 2 * ℓ ≤ m - 1) :
    ∃ L : List ℕ, (∀ s ∈ L, s ∈ circulantBaseSet m ℓ) ∧
      L.sum = x ∧ L.length = forwardSteps m ℓ x :=
  forwardSteps_walk_list_aux hm hℓ hℓm (forwardSteps m ℓ x) x rfl

private lemma forwardSteps_le_sum_list {m ℓ : ℕ} (hm : 2 ≤ m) (hℓm : ℓ ≤ m) :
    ∀ L : List ℕ, (∀ s ∈ L, s ∈ circulantBaseSet m ℓ) →
      forwardSteps m ℓ L.sum ≤ L.length := by
  intro L hLB
  induction L with
  | nil => rw [List.sum_nil, forwardSteps_zero (by omega)]; exact Nat.zero_le _
  | cons s L ih =>
    have hs : s ∈ circulantBaseSet m ℓ := hLB s (by simp)
    have hL : ∀ t ∈ L, t ∈ circulantBaseSet m ℓ := fun t ht ↦ hLB t (by simp [ht])
    have ih' := ih hL
    have hstep := forwardSteps_step_add hm hℓm (x := L.sum) hs
    simp only [List.sum_cons, List.length_cons, Nat.add_comm s L.sum] at hstep ⊢
    omega

private lemma perm_cons_swap_two {α : Type*} (a b c : α) (L : List α) :
    (a :: c :: b :: L).Perm (a :: b :: c :: L) :=
  .cons a (List.Perm.swap b c L)

/-- For `2 ≤ forwardSteps m ℓ x` and `S = circulantBaseSet m ℓ \ T`, replaces every omitted odd
jump in a minimum-length `circulantBaseSet m ℓ`-list summing to `x` by steps in `S` while
preserving `L.length = forwardSteps m ℓ x` and exposing either distinct elements or `{m - 1, m}`. -/
lemma exists_list_in_S_of_base {m ℓ : ℕ} {T S : Finset ℕ}
    (hm : 6 ≤ m) (hℓ : 2 ≤ ℓ) (hℓm : 2 * ℓ ≤ m - 3)
    (hT : T ⊆ circulantSafeOddPool m ℓ) (hS : S = circulantBaseSet m ℓ \ T)
    (x : ℕ) (hx : 2 ≤ forwardSteps m ℓ x) :
    ∃ L : List ℕ, (∀ s ∈ L, s ∈ S) ∧ L.sum = x ∧ L.length = forwardSteps m ℓ x ∧
      ((∃ a ∈ L, ∃ b ∈ L, a < b) ∨ (∀ s ∈ L, s = m ∨ s = m - 1)) := by
  have hℓ_le_m : ℓ ≤ m := by omega
  obtain ⟨L, hLB, hsum, hlen⟩ :=
    forwardSteps_walk_list (m := m) (ℓ := ℓ) (x := x) (by omega) hℓ (.inr (by omega))
  have hL_not_two_T : ∀ L' : List ℕ, L'.Perm L →
      ∀ a b R, L' = a :: b :: R → a ∈ T → b ∈ T → False := by
    intro L' hperm a b R hEq haT hbT
    have ha := mem_circulantSafeOddPool_iff.mp (hT haT)
    have hb := mem_circulantSafeOddPool_iff.mp (hT hbT)
    have habB : a + b ∈ circulantBaseSet m ℓ :=
      mem_circulantBaseSet_iff.mpr (.inl ⟨by omega, by omega⟩)
    have hRB : ∀ t ∈ R, t ∈ circulantBaseSet m ℓ := fun t ht ↦
      hLB t (hperm.mem_iff.mp (by rw [hEq]; simp [ht]))
    have hsum' : ((a + b) :: R).sum = x := by
      have := hperm.sum_eq; rw [hEq] at this; simp only [List.sum_cons] at this ⊢; omega
    have hlen' : R.length + 2 = L.length := by
      have := hperm.length_eq; rw [hEq] at this; simp only [List.length_cons] at this; omega
    have hfs := forwardSteps_le_sum_list (by omega) hℓ_le_m ((a + b) :: R)
      (fun t ht ↦ (List.mem_cons.mp ht).elim (fun h ↦ h ▸ habB) (hRB t))
    rw [hsum'] at hfs
    simp only [List.length_cons] at hfs
    omega
  have hno_small_T : ∀ L' : List ℕ, L'.Perm L →
      ∀ a b R, L' = a :: b :: R → a ∈ T → b ∈ circulantBaseSet m ℓ →
      a + b ≤ m - ℓ → False := by
    intro L' hperm a b R hEq haT hbB hle
    have ha := mem_circulantSafeOddPool_iff.mp (hT haT)
    have habB : a + b ∈ circulantBaseSet m ℓ :=
      mem_circulantBaseSet_iff.mpr (.inl ⟨by omega, hle⟩)
    have hRB : ∀ t ∈ R, t ∈ circulantBaseSet m ℓ := fun t ht ↦
      hLB t (hperm.mem_iff.mp (by rw [hEq]; simp [ht]))
    have hsum' : ((a + b) :: R).sum = x := by
      have := hperm.sum_eq; rw [hEq] at this; simp only [List.sum_cons] at this ⊢; omega
    have hlen' : R.length + 2 = L.length := by
      have := hperm.length_eq; rw [hEq] at this; simp only [List.length_cons] at this; omega
    have hfs := forwardSteps_le_sum_list (by omega) hℓ_le_m ((a + b) :: R)
      (fun t ht ↦ (List.mem_cons.mp ht).elim (fun h ↦ h ▸ habB) (hRB t))
    rw [hsum'] at hfs
    simp only [List.length_cons] at hfs
    omega
  by_cases hT_hit : ∃ a ∈ L, a ∈ T
  · obtain ⟨a, haL, haT⟩ := hT_hit
    have hperm1 : (a :: L.erase a).Perm L := (List.perm_cons_erase haL).symm
    have hR1_len : 1 ≤ (L.erase a).length := by
      have := hperm1.length_eq; simp only [List.length_cons] at this; omega
    cases hRa : L.erase a with
    | nil => simp [hRa] at hR1_len
    | cons b R =>
      have hperm1' : (a :: b :: R).Perm L := hRa ▸ hperm1
      have hbB : b ∈ circulantBaseSet m ℓ :=
        hLB b (hperm1'.mem_iff.mp (by simp))
      have hR_not_T : ∀ t ∈ R, t ∉ T := fun t ht htT ↦
        hL_not_two_T (a :: t :: b :: R.erase t)
          ((List.Perm.cons a ((List.Perm.swap b t (R.erase t)).trans
            (.cons b (List.perm_cons_erase ht).symm))).trans hperm1')
          a t (b :: R.erase t) rfl haT htT
      have hgt : m - ℓ < a + b := by
        by_contra hle; exact hno_small_T (a :: b :: R) hperm1' a b R rfl haT hbB (by omega)
      obtain ⟨a', ha'S, b', hb'S, hab', hlt'⟩ :=
        two_step_replace_in_S hm hℓ hℓm hT hS haT hbB hgt
      refine ⟨a' :: b' :: R, fun t ht ↦ ?_, ?_, ?_, .inl ⟨a', by simp, b', by simp, hlt'⟩⟩
      · simp only [List.mem_cons] at ht
        rcases ht with rfl | rfl | htR
        · exact ha'S
        · exact hb'S
        · have htB := hLB t (hperm1'.mem_iff.mp (by simp [htR]))
          subst hS; exact Finset.mem_sdiff.mpr ⟨htB, hR_not_T t htR⟩
      · have hs := hperm1'.sum_eq
        simp only [List.sum_cons] at hs ⊢; omega
      · have hl := hperm1'.length_eq
        simp only [List.length_cons] at hl ⊢; omega
  · push Not at hT_hit
    have hLS : ∀ s ∈ L, s ∈ S := fun s hs ↦ by
      subst hS; exact Finset.mem_sdiff.mpr ⟨hLB s hs, hT_hit s hs⟩
    by_cases hdist : ∃ a ∈ L, ∃ b ∈ L, a < b
    · exact ⟨L, hLS, hsum, hlen, .inl hdist⟩
    · push Not at hdist
      have hall_eq : ∀ a ∈ L, ∀ b ∈ L, a = b := fun a ha b hb ↦
        le_antisymm (hdist b hb a ha) (hdist a ha b hb)
      cases hL_eq : L with
      | nil => simp [hL_eq] at hlen; omega
      | cons c R =>
        have hcB : c ∈ circulantBaseSet m ℓ := hLB c (by simp [hL_eq])
        rw [mem_circulantBaseSet_iff] at hcB
        rcases hcB with ⟨hc1, hcle⟩ | hc1 | hc2
        · have hR_ne : R ≠ [] := by
            intro hnil; subst hnil; simp [hL_eq] at hlen; omega
          obtain ⟨d, hdR⟩ := List.exists_mem_of_ne_nil R hR_ne
          have hcd : c = d := hall_eq c (by simp [hL_eq]) d (by simp [hL_eq, hdR])
          have hpermR' : (d :: R.erase d).Perm R := (List.perm_cons_erase hdR).symm
          let R' := R.erase d
          have hsum_c : (c :: d :: R').sum = x := by
            have := (List.Perm.cons c hpermR').sum_eq
            rw [← hL_eq, hsum] at this
            exact this
          have hlen_c : (c :: d :: R').length = L.length := by
            have := (List.Perm.cons c hpermR').length_eq
            rw [← hL_eq] at this; exact this
          by_cases h2c : c + d ≤ m - ℓ
          · have hcdB : c + d ∈ circulantBaseSet m ℓ :=
              mem_circulantBaseSet_iff.mpr (.inl ⟨by omega, h2c⟩)
            have hR'B : ∀ t ∈ R', t ∈ circulantBaseSet m ℓ := fun t ht ↦
              hLB t (by
                rw [hL_eq]
                exact List.mem_cons_of_mem c (hpermR'.mem_iff.mp (List.mem_cons_of_mem d ht)))
            have hfs := forwardSteps_le_sum_list (by omega) hℓ_le_m ((c + d) :: R')
              (fun t ht ↦ (List.mem_cons.mp ht).elim (fun h ↦ h ▸ hcdB) (hR'B t))
            have hsum_cd : ((c + d) :: R').sum = x := by
              simp only [List.sum_cons] at hsum_c ⊢; omega
            rw [hsum_cd] at hfs
            simp only [List.length_cons] at hfs hlen_c
            omega
          · have hnotT : ∀ y, (m - ℓ - 2) / 2 < y → y ≤ m - ℓ → y ∈ S := fun y hy1 hy2 ↦ by
              subst hS
              exact Finset.mem_sdiff.mpr ⟨mem_circulantBaseSet_iff.mpr (.inl ⟨by omega, hy2⟩),
                fun hyT ↦ by have hp := mem_circulantSafeOddPool_iff.mp (hT hyT); omega⟩
            have hR'_S : ∀ t ∈ R', t ∈ S := fun t ht ↦
              hLS t (by
                rw [hL_eq]
                exact List.mem_cons_of_mem c (hpermR'.mem_iff.mp (List.mem_cons_of_mem d ht)))
            by_cases hctop : c = m - ℓ
            · have hm_S : m ∈ S := by
                subst hS
                refine Finset.mem_sdiff.mpr
                  ⟨mem_circulantBaseSet_iff.mpr (.inr (.inr rfl)), fun hmT ↦ ?_⟩
                have hp := mem_circulantSafeOddPool_iff.mp (hT hmT); omega
              have hm1_S : m - 1 ∈ S := by
                subst hS
                refine Finset.mem_sdiff.mpr
                  ⟨mem_circulantBaseSet_iff.mpr (.inr (.inl rfl)), fun hmT ↦ ?_⟩
                have hp := mem_circulantSafeOddPool_iff.mp (hT hmT); omega
              by_cases hm2l : m - 2 * ℓ ∈ T
              · have hp := mem_circulantSafeOddPool_iff.mp (hT hm2l)
                have ha'_even : Even (m - 2 * ℓ + 1) := hp.2.2.add_one
                have ha'_S : m - 2 * ℓ + 1 ∈ S := by
                  subst hS
                  exact Finset.mem_sdiff.mpr
                    ⟨mem_circulantBaseSet_iff.mpr (.inl ⟨by omega, by omega⟩), fun hT' ↦
                      Nat.not_even_iff_odd.mpr (mem_circulantSafeOddPool_iff.mp (hT hT')).2.2
                        ha'_even⟩
                refine ⟨(m - 2 * ℓ + 1) :: (m - 1) :: R', fun t ht ↦ ?_, ?_, ?_,
                  .inl ⟨m - 2 * ℓ + 1, by simp, m - 1, by simp, by omega⟩⟩
                · simp only [List.mem_cons] at ht
                  rcases ht with rfl | rfl | htR
                  · exact ha'_S
                  · exact hm1_S
                  · exact hR'_S t htR
                · simp only [List.sum_cons] at hsum_c ⊢; omega
                · simp only [List.length_cons] at hlen_c ⊢; omega
              · have ha'_S : m - 2 * ℓ ∈ S := by
                  subst hS
                  exact Finset.mem_sdiff.mpr
                    ⟨mem_circulantBaseSet_iff.mpr (.inl ⟨by omega, by omega⟩), hm2l⟩
                refine ⟨(m - 2 * ℓ) :: m :: R', fun t ht ↦ ?_, ?_, ?_,
                  .inl ⟨m - 2 * ℓ, by simp, m, by simp, by omega⟩⟩
                · simp only [List.mem_cons] at ht
                  rcases ht with rfl | rfl | htR
                  · exact ha'_S
                  · exact hm_S
                  · exact hR'_S t htR
                · simp only [List.sum_cons] at hsum_c ⊢; omega
                · simp only [List.length_cons] at hlen_c ⊢; omega
            · have ha'_S : c - 1 ∈ S := hnotT (c - 1) (by omega) (by omega)
              have hb'_S : c + 1 ∈ S := hnotT (c + 1) (by omega) (by omega)
              refine ⟨(c - 1) :: (c + 1) :: R', fun t ht ↦ ?_, ?_, ?_,
                .inl ⟨c - 1, by simp, c + 1, by simp, by omega⟩⟩
              · simp only [List.mem_cons] at ht
                rcases ht with rfl | rfl | htR
                · exact ha'_S
                · exact hb'_S
                · exact hR'_S t htR
              · simp only [List.sum_cons] at hsum_c ⊢; omega
              · simp only [List.length_cons] at hlen_c ⊢; omega
        · exact ⟨c :: R, fun s hs ↦ hLS s (hL_eq ▸ hs), by rw [← hL_eq]; exact hsum,
            by rw [← hL_eq]; exact hlen, .inr fun s hs ↦ by
              have := hall_eq s (hL_eq ▸ hs) c (by simp [hL_eq]); omega⟩
        · exact ⟨c :: R, fun s hs ↦ hLS s (hL_eq ▸ hs), by rw [← hL_eq]; exact hsum,
            by rw [← hL_eq]; exact hlen, .inr fun s hs ↦ by
              have := hall_eq s (hL_eq ▸ hs) c (by simp [hL_eq]); omega⟩

private lemma list_take_drop_sum {L : List ℕ} {i : ℕ} (hi : i < L.length) :
    L = L.take i ++ L[i] :: L.drop (i + 1) := by
  have h := List.take_append_drop i L
  have hd : L.drop i = L[i] :: L.drop (i + 1) := List.drop_eq_getElem_cons hi
  rw [hd] at h
  exact h.symm

private lemma list_take_drop_two_sum {L : List ℕ} {j k : ℕ} (hjk : j < k) (hk : k < L.length) :
    L = L.take j ++ L[j] :: (L.drop (j + 1)).take (k - (j + 1)) ++
      L[k] :: L.drop (k + 1) := by
  have h1 := list_take_drop_sum (show j < L.length by omega)
  have hlen_drop : k - (j + 1) < (L.drop (j + 1)).length := by simp; omega
  have h2 : L.drop (j + 1) = (L.drop (j + 1)).take (k - (j + 1)) ++
      (L.drop (j + 1))[k - (j + 1)] :: (L.drop (j + 1)).drop (k - (j + 1) + 1) :=
    list_take_drop_sum hlen_drop
  have hget : (L.drop (j + 1))[k - (j + 1)] = L[k] := by
    rw [List.getElem_drop]; congr 1; omega
  have hdrop2 : (L.drop (j + 1)).drop (k - (j + 1) + 1) = L.drop (k + 1) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hget, hdrop2] at h2
  rw [h2] at h1
  simpa [List.append_assoc] using h1

private lemma perm_swap_take_drop {α : Type*} (A B C : List α) (x y : α) :
    (A ++ y :: B ++ x :: C).Perm (A ++ x :: B ++ y :: C) := by
  simp only [List.append_assoc]
  refine List.Perm.append_left A ?_
  have h1 : (y :: (B ++ x :: C)).Perm (y :: (x :: B ++ C)) :=
    .cons y (List.perm_append_comm_assoc B [x] C)
  have h2 : (x :: (B ++ y :: C)).Perm (x :: (y :: B ++ C)) :=
    .cons x (List.perm_append_comm_assoc B [y] C)
  have h3 : (y :: x :: (B ++ C)).Perm (x :: y :: (B ++ C)) := List.Perm.swap x y (B ++ C)
  exact h1.trans (h3.trans h2.symm)

private lemma sum_take_le_of_le {L : List ℕ} {a b : ℕ} (hab : a ≤ b) :
    (L.take a).sum ≤ (L.take b).sum := by
  have h1 : L.take a = (L.take b).take a := by rw [List.take_take, min_eq_left hab]
  rw [h1]
  have htd := List.take_append_drop a (L.take b)
  have hsum := congrArg List.sum htd
  rw [List.sum_append] at hsum
  omega

private lemma sum_take_of_ge_prefix {A B : List ℕ} {t : ℕ} (ht : A.length ≤ t) :
    A.sum ≤ ((A ++ B).take t).sum := by
  rw [List.take_append, List.take_of_length_le ht, List.sum_append]
  exact Nat.le_add_right _ _

/-- Any list `L` of positive integers containing two distinct elements and summing past `N > 0`
admits a permutation avoiding `N` as a prefix sum. -/
lemma exists_perm_avoid_target {L : List ℕ} {N : ℕ}
    (hpos : ∀ x ∈ L, 1 ≤ x)
    (hdistinct : ∃ x ∈ L, ∃ y ∈ L, x < y)
    (hN_pos : 0 < N) (hN_lt : N < L.sum) :
    ∃ L' : List ℕ, L'.Perm L ∧ ∀ i ≤ L'.length, (L'.take i).sum ≠ N := by
  let L₀ := L.mergeSort (· ≤ ·)
  have hperm0 : L₀.Perm L := List.mergeSort_perm L (· ≤ ·)
  have hsorted : L₀.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) L
  have hpos0 : ∀ x ∈ L₀, 1 ≤ x := fun x hx ↦ hpos x (hperm0.mem_iff.mp hx)
  have hsum0 : L₀.sum = L.sum := hperm0.sum_eq
  obtain ⟨x_lo, hx_lo, y_hi, hy_hi, hxy⟩ := hdistinct
  have hx0 : x_lo ∈ L₀ := hperm0.mem_iff.mpr hx_lo
  have hy0 : y_hi ∈ L₀ := hperm0.mem_iff.mpr hy_hi
  have hlen2 : 2 ≤ L₀.length := by
    rcases L₀ with _ | ⟨a, _ | ⟨b, _⟩⟩
    · simp at hx0
    · simp only [List.mem_singleton] at hx0 hy0; omega
    · simp
  by_cases hhit : ∃ i ≤ L₀.length, (L₀.take i).sum = N
  · obtain ⟨i, hi_le, hi_eq⟩ := hhit
    have hi_lt : i < L₀.length := by
      rcases eq_or_lt_of_le hi_le with rfl | hlt
      · rw [List.take_length, hsum0] at hi_eq; omega
      · exact hlt
    have hi_pos : 1 ≤ i := by
      rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hpi
      · simp at hi_eq; omega
      · exact hpi
    have hsorted_le : ∀ a b (ha : a < L₀.length) (hb : b < L₀.length),
        a ≤ b → L₀[a] ≤ L₀[b] := fun a b ha hb hab ↦ by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hsorted a b ha hb hlt
    have hfirst_last : L₀[0] < L₀[L₀.length - 1] := by
      obtain ⟨ix, hix_lt, hix_eq⟩ := List.mem_iff_getElem.mp hx0
      obtain ⟨iy, hiy_lt, hiy_eq⟩ := List.mem_iff_getElem.mp hy0
      have h1 := hsorted_le 0 ix (by omega) hix_lt (Nat.zero_le _)
      have h2 := hsorted_le iy (L₀.length - 1) hiy_lt (by omega) (by omega)
      omega
    by_cases himax : L₀[i - 1] < L₀[L₀.length - 1]
    · let j₀ := i - 1
      let k₀ := L₀.length - 1
      have hjk : j₀ < k₀ := by
        by_contra hge
        have h_eq : j₀ = k₀ := by omega
        have hj_lt : j₀ < L₀.length := by omega
        have hk_lt : k₀ < L₀.length := by omega
        have hidx : L₀[j₀] = L₀[k₀] := congrArg (fun idx ↦ L₀[idx]'(by omega)) h_eq
        have hlt' : L₀[j₀] < L₀[k₀] := himax
        omega
      have hk_lt : k₀ < L₀.length := by omega
      have hdecomp := list_take_drop_two_sum hjk hk_lt
      let A := L₀.take j₀
      let B := (L₀.drop (j₀ + 1)).take (k₀ - (j₀ + 1))
      let C := L₀.drop (k₀ + 1)
      let x := L₀[j₀]
      let y := L₀[k₀]
      let L' := A ++ y :: B ++ x :: C
      have hperm' : L'.Perm L₀ := by
        have hperm_swap := perm_swap_take_drop A B C x y
        rw [← hdecomp] at hperm_swap
        exact hperm_swap
      have hA_len : A.length = i - 1 := by simp [A, j₀]; omega
      have hA_sum : A.sum + x = N := by
        have htake_eq : L₀.take i = A ++ [x] := by
          have hi_eq' : i = j₀ + 1 := by omega
          have hts := List.take_succ_eq_append_getElem (show j₀ < L₀.length by omega)
          rw [← hi_eq'] at hts
          exact hts
        rw [htake_eq, List.sum_append, List.sum_singleton] at hi_eq
        exact hi_eq
      refine ⟨L', hperm'.trans hperm0, fun t _ ↦ ?_⟩
      by_cases htA : t ≤ A.length
      · have hL'take : L'.take t = A.take t := by
          simp only [L', List.append_assoc]
          exact List.take_append_of_le_length htA
        rw [hL'take]
        have hlt_A : (A.take t).sum ≤ A.sum := by
          have hts := sum_take_le_of_le (L := A) htA
          rwa [List.take_length] at hts
        have hx1 : 1 ≤ x := hpos0 x (List.getElem_mem (by omega))
        omega
      · have hL'eq : L' = (A ++ [y]) ++ (B ++ x :: C) := by simp [L', List.append_assoc]
        rw [hL'eq]
        have hlen_Ay : (A ++ [y]).length ≤ t := by
          simp only [List.length_append, List.length_singleton]; omega
        have hsub := sum_take_of_ge_prefix (A := A ++ [y]) (B := B ++ x :: C) hlen_Ay
        simp only [List.sum_append, List.sum_singleton] at hsub
        have hxy' : x < y := himax
        omega
    · have himax_eq : L₀[i - 1] = L₀[L₀.length - 1] :=
        le_antisymm (hsorted_le (i - 1) (L₀.length - 1) (by omega) (by omega) (by omega))
          (not_lt.mp himax)
      have hi2 : 2 ≤ i := by
        by_contra hlt
        have hi1 : i = 1 := by omega
        have hidx : L₀[i - 1] = L₀[0] := by simp [hi1]
        omega
      have h0i : L₀[0] < L₀[i] := by
        have hle1 := hsorted_le (i - 1) i (by omega) hi_lt (by omega)
        have hle2 := hsorted_le i (L₀.length - 1) hi_lt (by omega) (by omega)
        omega
      have h0k : 0 < i := by omega
      have hdecomp := list_take_drop_two_sum h0k hi_lt
      let B := (L₀.drop 1).take (i - 1)
      let C := L₀.drop (i + 1)
      let x := L₀[0]
      let y := L₀[i]
      let L' := y :: B ++ x :: C
      have hperm' : L'.Perm L₀ := by
        have hperm_swap := perm_swap_take_drop [] B C x y
        simp only [List.nil_append, List.take_zero] at hperm_swap hdecomp
        rw [← hdecomp] at hperm_swap
        exact hperm_swap
      have hL0_take_i : L₀.take i = x :: B := by
        have hcons : L₀ = x :: L₀.drop 1 := by
          have := list_take_drop_sum (show 0 < L₀.length by omega)
          simpa [x] using this
        have htake : L₀.take i = (x :: L₀.drop 1).take i := congrArg (List.take i) hcons
        have hi_sub : i = (i - 1) + 1 := by omega
        have htake2 : (x :: L₀.drop 1).take ((i - 1) + 1) = x :: (L₀.drop 1).take (i - 1) :=
          List.take_succ_cons
        rw [← hi_sub] at htake2
        exact htake.trans htake2
      have hB_len : B.length = i - 1 := by simp [B]; omega
      have hxB_sum : x + B.sum = N := by
        rw [hL0_take_i, List.sum_cons] at hi_eq
        exact hi_eq
      refine ⟨L', hperm'.trans hperm0, fun t _ ↦ ?_⟩
      rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht_pos
      · simp; omega
      · by_cases ht_i : t ≤ i - 1
        · have htake_L' : L'.take t = y :: B.take (t - 1) := by
            have hL'eq : L' = y :: (B ++ x :: C) := rfl
            have ht_sub : t = (t - 1) + 1 := by omega
            have ht1 : (y :: (B ++ x :: C)).take ((t - 1) + 1) =
                y :: (B ++ x :: C).take (t - 1) := List.take_succ_cons
            rw [← ht_sub] at ht1
            rw [hL'eq, ht1, List.take_append_of_le_length (by omega)]
          rw [htake_L', List.sum_cons]
          have hL'pos : L₀[i - 1] = y := le_antisymm
            (hsorted_le (i - 1) i (by omega) hi_lt (by omega))
            (by have := hsorted_le i (L₀.length - 1) hi_lt (by omega) (by omega); omega)
          have hB_last : (B.take (t - 1)).sum + L₀[i - 1] ≤ B.sum := by
            have hBdecomp := list_take_drop_sum (show i - 2 < B.length by omega)
            have hB_last_eq : B[i - 2] = L₀[i - 1] := by
              simp only [B, List.getElem_take, List.getElem_drop]; congr 1; omega
            have hsumB := congrArg List.sum hBdecomp
            simp only [List.sum_append, List.sum_cons] at hsumB
            have htake_mon : (B.take (t - 1)).sum ≤ (B.take (i - 2)).sum :=
              sum_take_le_of_le (by omega)
            omega
          have hx1 : 1 ≤ x := hpos0 x (List.getElem_mem (by omega))
          omega
        · have hL'eq : L' = (y :: B) ++ (x :: C) := rfl
          rw [hL'eq]
          have hlen_yB : (y :: B).length ≤ t := by simp [hB_len]; omega
          have hsub := sum_take_of_ge_prefix (A := y :: B) (B := x :: C) hlen_yB
          simp only [List.sum_cons] at hsub
          omega
  · push Not at hhit
    exact ⟨L₀, hperm0, hhit⟩

end CirculantSandwichAndOddPruning

end Papers.arxiv_2501_00102

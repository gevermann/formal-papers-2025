module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Benjamin Ward, "A note on
   limsup sets of annuli", arXiv:2502.09807, https://arxiv.org/abs/2502.09807v1, DOI:
   https://doi.org/10.1112/mtk.70023. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09807.Defs
public import Papers.arxiv_2502_09807.RationalUbiquity
public import Papers.arxiv_2502_09807.RectangularAnnuliUpper
public import Papers.arxiv_2502_09807.ShiftedRectanglesMTP

/-!
# Hausdorff Dimension of Rectangular and Max-Norm Limsup Sets of Annuli

This module formalizes the Section 4 lower bounds and Section 1 main dimension theorems of
Mumtaz Hussain and Benjamin Ward, *A note on limsup sets of annuli* (`arXiv:2502.09807`,
*Mathematika*, DOI `10.1112/mtk.70023`):

- **Section 4 breakpoint comparison & lower bounds** (`main.tex:630-684`):
  `rectAnnulusDimForCoord_le_wangWuDim_of_le_add`,
  `wangWuDim_strict_lt_rectAnnulusDimForCoord_witness`, `le_dimH_shiftedRectApproxSet_rpow`,
  `le_dimH_rectAnnulusApproxSet_rpow_wangWu`, `rectAnnulusDimForCoord_le_wangWuDim_tilde`, and
  `le_dimH_shiftedRectApproxSet_rpow_tilde`.
- **Theorem 1.3 (`\label{dim >2 generalised}`, `main.tex:183-199`)**:
  `dimH_rectAnnulusApproxSet_rpow` (full unrestricted theorem for all `1 ≤ n`, `0 < τ_ψ i`,
  `0 < τ_φ i`, `1 ≤ ∑ i, τ_ψ i`), together with regime corollaries
  `dimH_rectAnnulusApproxSet_rpow_of_le_add` and `dimH_rectAnnulusApproxSet_rpow_of_inv_dim_le`.
- **Theorem 1.1 (`\label{dim n>1}`, `main.tex:42-48`, Remark 1 `201-203`)**:
  `dimH_annulusApproxSet_rpow`.
- **Section 1 rate-exact inequality (`main.tex:93-96`)**:
  `dimH_rateExactApproxSet_rpow_lt_exactApproxSet`.

## Main declarations

- `Papers.arxiv_2502_09807.wangWuDim_strict_lt_rectAnnulusDimForCoord_witness`
- `Papers.arxiv_2502_09807.le_dimH_shiftedRectApproxSet_rpow`
- `Papers.arxiv_2502_09807.le_dimH_rectAnnulusApproxSet_rpow_wangWu`
- `Papers.arxiv_2502_09807.rectAnnulusDimForCoord_le_wangWuDim_tilde`
- `Papers.arxiv_2502_09807.le_dimH_shiftedRectApproxSet_rpow_tilde`
- `Papers.arxiv_2502_09807.dimH_rectAnnulusApproxSet_rpow`
- `Papers.arxiv_2502_09807.dimH_rectAnnulusApproxSet_rpow_of_le_add`
- `Papers.arxiv_2502_09807.dimH_rectAnnulusApproxSet_rpow_of_inv_dim_le`
- `Papers.arxiv_2502_09807.dimH_annulusApproxSet_rpow`
- `Papers.arxiv_2502_09807.dimH_rateExactApproxSet_rpow_lt_exactApproxSet`
-/

@[expose] public section

open Filter Finset Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2502_09807

/-- **Section 4 breakpoint inequality (`main.tex:656-681`)**: when `D = waterFillThreshold τ_ψ`
satisfies `D ≤ τ_ψ j + τ_φ j`, the Wang--Wu dimension exponent `wangWuDim a t` for the
water-filled weights `b_i = min D τ_{ψ_i}`, `a_i = 1 + b_i`, `t_i = τ'_i - b_i` is at least
`rectAnnulusDimForCoord τ_ψ τ_φ j`. -/
theorem rectAnnulusDimForCoord_le_wangWuDim_of_le_add {n : ℕ} (hn : 1 ≤ n)
    {τ_ψ τ_φ : Fin n → ℝ} (hψ : ∀ i, 0 < τ_ψ i) (hφ : ∀ i, 0 < τ_φ i)
    (hsum : 1 ≤ ∑ i : Fin n, τ_ψ i) (j : Fin n)
    (hDj : waterFillThreshold τ_ψ ≤ τ_ψ j + τ_φ j) :
    let D := waterFillThreshold τ_ψ
    let b : Fin n → ℝ := fun i ↦ min D (τ_ψ i)
    let a : Fin n → ℝ := fun i ↦ 1 + b i
    let t : Fin n → ℝ := fun i ↦ (if i = j then τ_ψ j + τ_φ j else τ_ψ i) - b i
    rectAnnulusDimForCoord τ_ψ τ_φ j ≤ wangWuDim a t := by
  intro D b a t
  have hn0 : n ≠ 0 := by omega
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨hD_pos, hD_le_max, hb_sum⟩ := waterFillThreshold_spec hn hψ hsum
  have hb_pos : ∀ i, 0 < b i := fun i ↦ lt_min hD_pos (hψ i)
  have hb_le_ψ : ∀ i, b i ≤ τ_ψ i := fun i ↦ min_le_right D (τ_ψ i)
  have hb_le_D : ∀ i, b i ≤ D := fun i ↦ min_le_left D (τ_ψ i)
  have ht_nn : ∀ i, 0 ≤ t i := fun i ↦ by
    dsimp only [t]; split_ifs with hij
    · subst hij; linarith [hb_le_ψ i, hφ i]
    · linarith [hb_le_ψ i]
  let g : ℝ → ℝ := fun B ↦
    ((n : ℝ) + 1 +
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≠ j ∧ τ_ψ i < B), (B - τ_ψ i)) +
      max 0 (B - τ_ψ j - τ_φ j)) / (1 + B)
  have hcand_eq_ge_D : ∀ B : ℝ, D ≤ B → wangWuCandidate a t (1 + B) = g B := by
    intro B hDB
    have h1B_pos : 0 < 1 + B := by linarith
    rw [wangWuCandidate_eq_sum_min_max h1B_pos ht_nn]
    have hterm : ∀ i : Fin n, min 1 (max (a i / (1 + B)) (1 - t i / (1 + B))) =
        (1 + b i + (if i = j then max 0 (B - τ_ψ j - τ_φ j)
          else if τ_ψ i < B then B - τ_ψ i else 0)) / (1 + B) := fun i ↦ by
      by_cases hij : i = j
      · subst hij; simp only [ite_true, a, t]
        rcases le_total B (τ_ψ i + τ_φ i) with hle | hlt
        · have hmax0 : max (0 : ℝ) (B - τ_ψ i - τ_φ i) = 0 := max_eq_left (by linarith)
          rw [hmax0, add_zero, max_eq_left (by
              rw [sub_le_iff_le_add, ← add_div, one_le_div h1B_pos]
              have : 1 + b i + (τ_ψ i + τ_φ i - b i) = 1 + (τ_ψ i + τ_φ i) := by ring
              linarith),
            min_eq_right ((div_le_one h1B_pos).mpr (by linarith [hb_le_D i]))]
        · have hmax0 : max (0 : ℝ) (B - τ_ψ i - τ_φ i) = B - τ_ψ i - τ_φ i :=
            max_eq_right (by linarith)
          rw [hmax0, max_eq_right (by
              rw [le_sub_iff_add_le, ← add_div, div_le_one h1B_pos]
              have : 1 + b i + (τ_ψ i + τ_φ i - b i) = 1 + (τ_ψ i + τ_φ i) := by ring
              linarith),
            min_eq_right (sub_le_self 1 (div_nonneg (by linarith [hb_le_ψ i, hφ i]) h1B_pos.le)),
            show 1 - (τ_ψ i + τ_φ i - b i) / (1 + B) =
              (1 + b i + (B - τ_ψ i - τ_φ i)) / (1 + B) by field_simp [h1B_pos.ne']; ring]
      · simp only [hij, ite_false, a, t]
        split_ifs with hlt
        · rw [max_eq_right (by
              rw [le_sub_iff_add_le, ← add_div, div_le_one h1B_pos]
              have : 1 + b i + (τ_ψ i - b i) = 1 + τ_ψ i := by ring
              linarith),
            min_eq_right (sub_le_self 1 (div_nonneg (by linarith [hb_le_ψ i]) h1B_pos.le)),
            show 1 - (τ_ψ i - b i) / (1 + B) = (1 + b i + (B - τ_ψ i)) / (1 + B) by
              field_simp [h1B_pos.ne']; ring]
        · push Not at hlt
          rw [max_eq_left (by
              rw [sub_le_iff_le_add, ← add_div, one_le_div h1B_pos]
              have : 1 + b i + (τ_ψ i - b i) = 1 + τ_ψ i := by ring
              linarith),
            min_eq_right ((div_le_one h1B_pos).mpr (by linarith [hb_le_D i])), add_zero]
    simp_rw [hterm]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hb_sum]
    have hsum_ite : (∑ i : Fin n, if i = j then max 0 (B - τ_ψ j - τ_φ j)
          else if τ_ψ i < B then B - τ_ψ i else 0) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≠ j ∧ τ_ψ i < B), (B - τ_ψ i)) +
          max 0 (B - τ_ψ j - τ_φ j) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), add_comm]
      simp only [ite_true]
      congr 1
      have hsub : ∑ i ∈ Finset.univ.erase j,
          (if i = j then max 0 (B - τ_ψ j - τ_φ j) else if τ_ψ i < B then B - τ_ψ i else 0) =
          ∑ i ∈ Finset.univ.erase j, (if τ_ψ i < B then B - τ_ψ i else 0) :=
        Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
      have hfilt : (Finset.univ.erase j).filter (fun i : Fin n ↦ τ_ψ i < B) =
          Finset.univ.filter (fun i : Fin n ↦ i ≠ j ∧ τ_ψ i < B) := by ext i; simp [and_comm]
      rw [hsub, ← Finset.sum_filter, hfilt]
    dsimp only [g]; rw [hsum_ite, ← add_assoc]
  have hg_le_D : ∀ B : ℝ, D ≤ B → B ≤ τ_ψ j + τ_φ j → g B ≤ g D := by
    intro B hDB hB_sub
    have h1B_pos : 0 < 1 + B := by linarith
    have h1D_pos : 0 < 1 + D := by linarith
    have hwrite : ∀ C : ℝ, D ≤ C → g C =
        (∑ i ∈ Finset.univ.erase j, (1 + b i + max 0 (C - τ_ψ i)) / (1 + C)) +
          (1 + b j + max 0 (C - τ_ψ j - τ_φ j)) / (1 + C) := fun C hDC ↦ by
      have hid : (n : ℝ) + 1 +
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≠ j ∧ τ_ψ i < C), (C - τ_ψ i)) =
          (∑ i ∈ Finset.univ.erase j, (1 + b i + max 0 (C - τ_ψ i))) + (1 + b j) := by
        have hsum_b : (n : ℝ) + 1 = (∑ i ∈ Finset.univ.erase j, (1 + b i)) + (1 + b j) := by
          have : ∑ i : Fin n, (1 + b i) = (n : ℝ) + 1 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one, hb_sum]
          rw [← this, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), add_comm]
        have hfilt : (Finset.univ.erase j).filter (fun i : Fin n ↦ τ_ψ i < C) =
            Finset.univ.filter (fun i : Fin n ↦ i ≠ j ∧ τ_ψ i < C) := by ext i; simp [and_comm]
        rw [hsum_b, add_right_comm, ← hfilt, Finset.sum_filter, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with hlt
        · have hge : 0 ≤ C - τ_ψ i := by linarith
          rw [max_eq_right hge]
        · push Not at hlt
          have hle : C - τ_ψ i ≤ 0 := by linarith
          rw [max_eq_left hle]
      dsimp only [g]; rw [hid, add_assoc, add_div, Finset.sum_div]
    rw [hwrite B hDB, hwrite D le_rfl]
    refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) ?_
    · have hD_one : (1 + b i + max 0 (D - τ_ψ i)) / (1 + D) = 1 := by
        dsimp only [b]
        rcases le_total (τ_ψ i) D with hle | hge
        · rw [min_eq_right hle, max_eq_right (by linarith)]
          have : 1 + τ_ψ i + (D - τ_ψ i) = 1 + D := by ring
          rw [this, div_self h1D_pos.ne']
        · rw [min_eq_left hge, max_eq_left (by linarith), add_zero, div_self h1D_pos.ne']
      rw [hD_one, div_le_one h1B_pos]
      rcases le_total (τ_ψ i) B with hle | hge
      · rw [max_eq_right (by linarith)]; linarith [hb_le_ψ i]
      · rw [max_eq_left (by linarith), add_zero]; linarith [hb_le_D i]
    · have hmaxD : max (0 : ℝ) (D - τ_ψ j - τ_φ j) = 0 := max_eq_left (by linarith)
      have hmaxB : max (0 : ℝ) (B - τ_ψ j - τ_φ j) = 0 := max_eq_left (by linarith)
      rw [hmaxD, hmaxB, add_zero]
      rcases le_total D (τ_ψ j) with hleD | hltD
      · have hbj : b j = D := min_eq_left hleD
        rw [hbj, div_self h1D_pos.ne']
        exact (div_le_one h1B_pos).mpr (by linarith)
      · have hbj : b j = τ_ψ j := min_eq_right hltD
        rw [hbj]
        exact div_le_div_of_nonneg_left (by linarith [hψ j]) h1D_pos (by linarith)
  have hcand_le_D : ∀ B : ℝ, 0 < B → B ≤ D →
      wangWuCandidate a t (1 + D) ≤ wangWuCandidate a t (1 + B) := by
    intro B hB_pos hBD
    have h1B_pos : 0 < 1 + B := by linarith
    have h1D_pos : 0 < 1 + D := by linarith
    rw [wangWuCandidate_eq_sum_min_max h1D_pos ht_nn,
      wangWuCandidate_eq_sum_min_max h1B_pos ht_nn]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp only [ite_true, a, t]
      rcases le_total D (τ_ψ i) with hleD | hltD
      · have hbi : b i = D := min_eq_left hleD
        rw [hbi, div_self h1D_pos.ne', min_eq_left (le_max_left _ _)]
        have h1B : 1 ≤ max ((1 + D) / (1 + B)) (1 - (τ_ψ i + τ_φ i - D) / (1 + B)) :=
          ((one_le_div h1B_pos).mpr (by linarith)).trans (le_max_left _ _)
        exact (min_eq_left h1B).symm.le
      · have hbi : b i = τ_ψ i := min_eq_right hltD
        rw [hbi, max_eq_left (by
            rw [sub_le_iff_le_add, ← add_div, one_le_div h1D_pos]; linarith),
          min_eq_right ((div_le_one h1D_pos).mpr (by linarith))]
        exact le_min ((div_le_one h1D_pos).mpr (by linarith))
          ((div_le_div_of_nonneg_left (by linarith [hψ i]) h1B_pos (by linarith)).trans
            (le_max_left _ _))
    · simp only [hij, ite_false, a, t]
      rcases le_total D (τ_ψ i) with hleD | hltD
      · have hbi : b i = D := min_eq_left hleD
        rw [hbi, div_self h1D_pos.ne', min_eq_left (le_max_left _ _)]
        have h1B : 1 ≤ max ((1 + D) / (1 + B)) (1 - (τ_ψ i - D) / (1 + B)) :=
          ((one_le_div h1B_pos).mpr (by linarith)).trans (le_max_left _ _)
        exact (min_eq_left h1B).symm.le
      · have hbi : b i = τ_ψ i := min_eq_right hltD
        simp only [hbi, sub_self, zero_div, sub_zero]
        have hle1_D : (1 + τ_ψ i) / (1 + D) ≤ 1 := (div_le_one h1D_pos).mpr (by linarith)
        rw [max_eq_right hle1_D, min_self,
          min_eq_left (le_max_right ((1 + τ_ψ i) / (1 + B)) 1)]
  have hdim_le_D : rectAnnulusDimForCoord τ_ψ τ_φ j ≤ wangWuCandidate a t (1 + D) := by
    rw [hcand_eq_ge_D D le_rfl]
    refine (rectAnnulusDimForCoord_le τ_ψ τ_φ j j).trans ?_
    rw [rectAnnulusTau_self]
    exact hg_le_D (τ_ψ j + τ_φ j) hDj le_rfl
  simp only [wangWuDim_def, dite_eq_right hn0, Finset.le_inf'_iff]; intro A hA
  rcases Finset.mem_union.mp hA with h | h <;> rcases Finset.mem_image.mp h with ⟨k, -, rfl⟩
  · exact hdim_le_D.trans (hcand_le_D (b k) (hb_pos k) (hb_le_D k))
  · by_cases hkj : k = j
    · subst hkj
      have h_eq : a k + t k = 1 + rectAnnulusTau τ_ψ τ_φ k k := by
        rw [rectAnnulusTau_self]; dsimp only [a, t]; simp
      rw [h_eq, hcand_eq_ge_D _ (rectAnnulusTau_self τ_ψ τ_φ k ▸ hDj)]
      exact rectAnnulusDimForCoord_le τ_ψ τ_φ k k
    · have h_eq : a k + t k = 1 + rectAnnulusTau τ_ψ τ_φ j k := by
        rw [rectAnnulusTau_of_ne _ _ hkj]; dsimp only [a, t]; simp [hkj]
      rw [h_eq]
      rcases le_total D (rectAnnulusTau τ_ψ τ_φ j k) with hge | hle
      · rw [hcand_eq_ge_D _ hge]; exact rectAnnulusDimForCoord_le τ_ψ τ_φ j k
      · have hτk_pos : 0 < rectAnnulusTau τ_ψ τ_φ j k := by
          rw [rectAnnulusTau_of_ne _ _ hkj]; exact hψ k
        exact hdim_le_D.trans (hcand_le_D _ hτk_pos hle)

/-- **Source erratum witness (`main.tex:678-680`)**: when `τ_ψ j + τ_φ j < waterFillThreshold τ_ψ`
in Case 2 (`∃ k, τ_ψ k < 1 / n`), the water-filled Wang--Wu exponent `wangWuDim a t` is strictly
smaller than `rectAnnulusDimForCoord τ_ψ τ_φ j` (`803 / 403 < 997 / 500` for `n = 2`,
`τ_ψ = ![1/3, 2/3]`, `τ_φ = ![1/100, 100]`, `j = 0`). -/
theorem wangWuDim_strict_lt_rectAnnulusDimForCoord_witness :
    let τ_ψ : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let τ_φ : Fin 2 → ℝ := ![1 / 100, 100]
    let b : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let a : Fin 2 → ℝ := fun i ↦ 1 + b i
    let t : Fin 2 → ℝ := fun i ↦ (if i = 0 then τ_ψ 0 + τ_φ 0 else τ_ψ i) - b i
    wangWuDim a t = 803 / 403 ∧
      rectAnnulusDimForCoord τ_ψ τ_φ 0 = 997 / 500 ∧
      wangWuDim a t < rectAnnulusDimForCoord τ_ψ τ_φ 0 := by
  intro τ_ψ τ_φ b a t
  have ha : ∀ i : Fin 2, 0 < a i := fun i ↦ by fin_cases i <;> norm_num [a, b]
  have ht : ∀ i : Fin 2, 0 ≤ t i := fun i ↦ by fin_cases i <;> norm_num [t, τ_ψ, τ_φ, b]
  have hw_eq : wangWuDim a t = 803 / 403 := by
    refine le_antisymm ?_ ?_
    · refine (wangWuDim_le_candidate ha ht (show (0 : ℝ) < 403 / 300 by norm_num)).trans_eq ?_
      rw [wangWuCandidate_eq_sum_min_max (show (0 : ℝ) < 403 / 300 by norm_num) ht,
        Fin.sum_univ_two]
      norm_num [a, t, τ_ψ, τ_φ, b]
    · simp only [wangWuDim_def, dite_eq_right (by decide : (2 : ℕ) ≠ 0), Finset.le_inf'_iff]
      intro A hA
      rcases Finset.mem_union.mp hA with h | h <;> rcases Finset.mem_image.mp h with ⟨i, -, rfl⟩
      · fin_cases i <;>
          · rw [wangWuCandidate_eq_sum_min_max (by norm_num [a, b]) ht, Fin.sum_univ_two]
            norm_num [a, t, τ_ψ, τ_φ, b]
      · fin_cases i <;>
          · rw [wangWuCandidate_eq_sum_min_max (by norm_num [a, t, τ_ψ, τ_φ, b]) ht,
              Fin.sum_univ_two]
            norm_num [a, t, τ_ψ, τ_φ, b]
  have hr_eq : rectAnnulusDimForCoord τ_ψ τ_φ 0 = 997 / 500 := by
    refine le_antisymm ?_ ?_
    · refine (rectAnnulusDimForCoord_le τ_ψ τ_φ 0 1).trans_eq ?_
      have hfilt : (Finset.univ.filter fun i : Fin 2 ↦
          i ≠ 0 ∧ τ_ψ i < rectAnnulusTau τ_ψ τ_φ 0 1) = ∅ := by
        ext i; fin_cases i <;> norm_num [rectAnnulusTau_def, τ_ψ]
      rw [hfilt]; norm_num [rectAnnulusTau_def, τ_ψ, τ_φ]
    · rw [le_rectAnnulusDimForCoord_iff]; intro k; fin_cases k <;> dsimp only
      · have hfilt : (Finset.univ.filter fun i : Fin 2 ↦
            i ≠ 0 ∧ τ_ψ i < rectAnnulusTau τ_ψ τ_φ 0 ⟨0, by decide⟩) = ∅ := by
          ext i; fin_cases i <;> norm_num [rectAnnulusTau_def, τ_ψ, τ_φ]
        rw [hfilt]; norm_num [rectAnnulusTau_def, τ_ψ, τ_φ]
      · have hfilt : (Finset.univ.filter fun i : Fin 2 ↦
            i ≠ 0 ∧ τ_ψ i < rectAnnulusTau τ_ψ τ_φ 0 ⟨1, by decide⟩) = ∅ := by
          ext i; fin_cases i <;> norm_num [rectAnnulusTau_def, τ_ψ]
        rw [hfilt]; norm_num [rectAnnulusTau_def, τ_ψ, τ_φ]
  refine ⟨hw_eq, hr_eq, ?_⟩
  rw [hw_eq, hr_eq]; norm_num

/-! ### Section 4 Lower Bound and Main Dimension Theorems (Theorems 1.3 and 1.1) -/

/-- **Section 4 shifted hyperrectangle lower bound (`main.tex:630-682`)**: for `1 ≤ n`,
`0 < τ_ψ i`, `0 < τ_φ i`, `1 ≤ ∑ i, τ_ψ i`, and any `j : Fin n`,
`ENNReal.ofReal (wangWuDim a t) ≤ dimH (shiftedRectApproxSet j Ψ Φ)` where `a i = 1 + min D τ_{ψ_i}`
and `t i = τ'_i - min D τ_{ψ_i}` (`D = waterFillThreshold τ_ψ`). -/
theorem le_dimH_shiftedRectApproxSet_rpow {n : ℕ} (hn : 1 ≤ n) {τ_ψ τ_φ : Fin n → ℝ}
    (hψ : ∀ i, 0 < τ_ψ i) (hφ : ∀ i, 0 < τ_φ i) (hsum : 1 ≤ ∑ i : Fin n, τ_ψ i) (j : Fin n) :
    let D := waterFillThreshold τ_ψ
    let b : Fin n → ℝ := fun i ↦ min D (τ_ψ i)
    let a : Fin n → ℝ := fun i ↦ 1 + b i
    let t : Fin n → ℝ := fun i ↦ (if i = j then τ_ψ j + τ_φ j else τ_ψ i) - b i
    ENNReal.ofReal (wangWuDim a t) ≤
      dimH (shiftedRectApproxSet j
        (fun i q ↦ (q : ℝ) ^ (-τ_ψ i)) (fun i q ↦ (q : ℝ) ^ (-τ_φ i))) := by
  intro D b a t
  classical
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨hD_pos, _, hb_sum⟩ := waterFillThreshold_spec hn hψ hsum
  have hb_pos : ∀ i, 0 < b i := fun i ↦ lt_min hD_pos (hψ i)
  have hb_le_ψ : ∀ i, b i ≤ τ_ψ i := fun i ↦ min_le_right D (τ_ψ i)
  have ha_pos : ∀ i, 0 < a i := fun i ↦ by dsimp only [a]; linarith [hb_pos i]
  have ht_nn : ∀ i, 0 ≤ t i := fun i ↦ by
    dsimp only [t]; split_ifs with hij
    · subst hij; linarith [hb_le_ψ i, hφ i]
    · linarith [hb_le_ψ i]
  let Ψ : Fin n → ℕ → ℝ := fun i q ↦ (q : ℝ) ^ (-τ_ψ i)
  let Φ : Fin n → ℕ → ℝ := fun i q ↦ (q : ℝ) ^ (-τ_φ i)
  let r : ℕ → ℝ := fun k ↦ ((k + 2 : ℕ) : ℝ)⁻¹
  have hr_pos : ∀ k, 0 < r k := fun _ ↦ by dsimp only [r]; positivity
  have hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, r, Nat.cast_add, Nat.cast_ofNat] using
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right Filter.atTop (2 : ℝ)
        tendsto_natCast_atTop_atTop)
  let J : ℕ → Set (Fin n → ℝ) := fun k ↦
    {y : Fin n → ℝ | ∃ p : Fin n → ℤ,
      (∀ i : Fin n, i ≠ j → 0 ≤ p i ∧ p i ≤ ((k + 2 : ℕ) : ℤ)) ∧
      (0 ≤ p j ∧ p j ≤ ((k + 2 : ℕ) : ℤ) - 1) ∧
      y = ratPoint p (k + 2)}
  have hJ_fin : ∀ k, (J k).Finite := fun k ↦ by
    let box : Finset (Fin n → ℤ) := Fintype.piFinset fun i : Fin n ↦
      if i = j then Finset.Icc 0 (((k + 2 : ℕ) : ℤ) - 1) else Finset.Icc 0 ((k + 2 : ℕ) : ℤ)
    refine (box.finite_toSet.image fun p ↦ ratPoint p (k + 2)).subset ?_
    rintro y ⟨p, hp_ne, hp_j, rfl⟩
    refine ⟨p, Fintype.mem_piFinset.mpr fun i ↦ ?_, rfl⟩
    split_ifs with hij
    · subst hij; exact Finset.mem_Icc.mpr hp_j
    · exact Finset.mem_Icc.mpr (hp_ne i hij)
  have hJ_ne : ∀ᶠ k in Filter.atTop, (J k).Nonempty := Eventually.of_forall fun k ↦
    ⟨0, fun _ ↦ 0, fun _ _ ↦ ⟨le_rfl, by positivity⟩,
      ⟨le_rfl, by have : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k; push_cast; omega⟩,
      by ext i; simp⟩
  have hy_Icc : ∀ k, ∀ y ∈ J k, y ∈ Set.Icc (0 : Fin n → ℝ) 1 := by
    rintro k _ ⟨p, hp_ne, hp_j, rfl⟩
    have hq_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simp only [Pi.zero_apply, ratPoint_apply]
      by_cases hij : i = j
      · subst hij; exact div_nonneg (Int.cast_nonneg_iff.mpr hp_j.1) hq_pos.le
      · exact div_nonneg (Int.cast_nonneg_iff.mpr (hp_ne i hij).1) hq_pos.le
    · simp only [Pi.one_apply, ratPoint_apply]
      rw [div_le_one hq_pos]
      by_cases hij : i = j
      · subst hij; have : p i ≤ ((k + 2 : ℕ) : ℤ) := by omega
        exact_mod_cast this
      · exact_mod_cast (hp_ne i hij).2
  let γ : ℕ → (Fin n → ℝ) → (Fin n → ℝ) := fun k _ i ↦
    if i = j then (2 - Φ j (k + 2)) * Ψ j (k + 2) / (2 * ((k + 2 : ℕ) : ℝ)) else 0
  have hγ_Icc : ∀ k, ∀ y ∈ J k, y + γ k y ∈ Set.Icc (0 : Fin n → ℝ) 1 := by
    rintro k _ ⟨p, hp_ne, hp_j, rfl⟩
    have hq_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hq1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by norm_cast; omega
    have hΨ_pos : 0 < Ψ j (k + 2) := Real.rpow_pos_of_pos hq_pos _
    have hΨ_le1 : Ψ j (k + 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hq1 (by linarith [hψ j])
    have hΦ_pos : 0 < Φ j (k + 2) := Real.rpow_pos_of_pos hq_pos _
    have hΦ_le1 : Φ j (k + 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hq1 (by linarith [hφ j])
    have hshift_pos : 0 < (2 - Φ j (k + 2)) * Ψ j (k + 2) / (2 * ((k + 2 : ℕ) : ℝ)) :=
      div_pos (mul_pos (by linarith) hΨ_pos) (by positivity)
    have hshift_le : (2 - Φ j (k + 2)) * Ψ j (k + 2) / (2 * ((k + 2 : ℕ) : ℝ)) ≤
        1 / ((k + 2 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hq_pos]
      have hprod2 : (2 - Φ j (k + 2)) * Ψ j (k + 2) ≤ 2 := by nlinarith
      exact (mul_le_mul_of_nonneg_right hprod2 hq_pos.le).trans_eq (by ring)
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simp only [Pi.zero_apply, Pi.add_apply, ratPoint_apply, γ]
      split_ifs with hij
      · subst hij
        have h0 : 0 ≤ (p i : ℝ) / ((k + 2 : ℕ) : ℝ) :=
          div_nonneg (Int.cast_nonneg_iff.mpr hp_j.1) hq_pos.le
        linarith
      · rw [add_zero]; exact div_nonneg (Int.cast_nonneg_iff.mpr (hp_ne i hij).1) hq_pos.le
    · simp only [Pi.one_apply, Pi.add_apply, ratPoint_apply, γ]
      split_ifs with hij
      · subst hij
        have hp_le : (p i : ℝ) ≤ ((k + 2 : ℕ) : ℝ) - 1 := by exact_mod_cast hp_j.2
        have hdiv_le : (p i : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ 1 - 1 / ((k + 2 : ℕ) : ℝ) := by
          rw [div_le_iff₀ hq_pos]
          have : (1 - 1 / ((k + 2 : ℕ) : ℝ)) * ((k + 2 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) - 1 := by
            field_simp [hq_pos.ne']
          linarith
        linarith
      · rw [add_zero, div_le_one hq_pos]; exact_mod_cast (hp_ne i hij).2
  have hγ_shift : ∀ i : Fin n, ∃ C : ℝ, ∀ᶠ k in Filter.atTop,
      ∀ y ∈ J k, |γ k y i| ≤ C * (r k) ^ (a i) := by
    intro i; refine ⟨1, Eventually.of_forall fun k y _ ↦ ?_⟩
    have hq_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hq1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by norm_cast; omega
    dsimp only [γ, r, a]
    split_ifs with hij
    · subst hij
      have hΨ_pos : 0 < Ψ i (k + 2) := Real.rpow_pos_of_pos hq_pos _
      have hΦ_pos : 0 < Φ i (k + 2) := Real.rpow_pos_of_pos hq_pos _
      have hΦ_le1 : Φ i (k + 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hq1 (by linarith [hφ i])
      rw [abs_of_pos (div_pos (mul_pos (by linarith) hΨ_pos) (by positivity)), one_mul,
        Real.inv_rpow hq_pos.le, ← Real.rpow_neg hq_pos.le]
      have hle_b : Ψ i (k + 2) ≤ ((k + 2 : ℕ) : ℝ) ^ (-b i) :=
        Real.rpow_le_rpow_of_exponent_le hq1 (by linarith [hb_le_ψ i])
      have hpow_eq : ((k + 2 : ℕ) : ℝ) ^ (-b i) / ((k + 2 : ℕ) : ℝ) =
          ((k + 2 : ℕ) : ℝ) ^ (-(1 + b i)) := by
        rw [← Real.rpow_sub_one hq_pos.ne']; congr 1; ring
      rw [← hpow_eq, div_mul_eq_div_div]
      have hprod2 : (2 - Φ i (k + 2)) * Ψ i (k + 2) ≤ 2 * ((k + 2 : ℕ) : ℝ) ^ (-b i) := by
        nlinarith
      have hhalf_le : (2 - Φ i (k + 2)) * Ψ i (k + 2) / 2 ≤ ((k + 2 : ℕ) : ℝ) ^ (-b i) :=
        (div_le_iff₀ zero_lt_two).mpr (by linarith)
      exact div_le_div_of_nonneg_right hhalf_le hq_pos.le
    · simp only [abs_zero, one_mul]; exact Real.rpow_nonneg (by positivity) _
  have hfull : volume (Set.Icc (0 : Fin n → ℝ) 1 \
      Filter.limsup (fun k ↦ ⋃ y ∈ J k, openAxisRect y (fun i ↦ (r k) ^ (a i)))
        Filter.atTop) = 0 := by
    rcases Nat.eq_or_lt_of_le hn with rfl | hn2
    · have hb0 : b 0 = 1 := by simpa using hb_sum
      have hsub_null : Set.Icc (0 : Fin 1 → ℝ) 1 \
          Filter.limsup (fun k ↦ ⋃ y ∈ J k, openAxisRect y (fun i ↦ (r k) ^ (a i))) Filter.atTop ⊆
          (Set.Icc (0 : Fin 1 → ℝ) 1 \ weightedRectLimsup b) ∪ {x : Fin 1 → ℝ | x 0 = 1} := by
        intro x ⟨hxIcc, hx_not⟩
        by_cases hx1 : x 0 = 1
        · exact Or.inr hx1
        · refine Or.inl ⟨hxIcc, fun hxW ↦ hx_not ?_⟩
          rw [mem_weightedRectLimsup_iff, Filter.frequently_atTop] at hxW
          rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
          intro N
          have hx0_lt1 : x 0 < 1 := lt_of_le_of_ne (hxIcc.2 0) hx1
          obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp
            ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).eventually
              (gt_mem_nhds (sub_pos.mpr hx0_lt1)))
          obtain ⟨q, hq_ge, p, hp_bounds, hp_approx⟩ := hxW (max (N + 2) (max M₁ 2))
          have hqN : N + 2 ≤ q := (le_max_left _ _).trans hq_ge
          have hqM₁ : M₁ ≤ q := (le_max_left _ _).trans ((le_max_right _ _).trans hq_ge)
          have hq2 : 2 ≤ q := (le_max_right _ _).trans ((le_max_right _ _).trans hq_ge)
          have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
          have hp0_lt_q : p 0 ≤ (q : ℤ) - 1 := by
            by_contra hnot; push Not at hnot
            have hp0_eq : p 0 = (q : ℤ) := le_antisymm (hp_bounds 0).2 (by omega)
            have hdist0 := hp_approx 0
            rw [hp0_eq, Int.cast_natCast, div_self hq_pos.ne', hb0] at hdist0
            have hpow_le : (q : ℝ) ^ (-(1 + (1 : ℝ))) ≤ (q : ℝ)⁻¹ := by
              rw [show -(1 + (1 : ℝ)) = (-2 : ℝ) by norm_num, Real.rpow_neg hq_pos.le,
                show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
              exact inv_anti₀ hq_pos (le_mul_of_one_le_left hq_pos.le (by norm_cast; omega))
            have habs1 : |x 0 - 1| = -(x 0 - 1) := abs_of_neg (sub_neg.mpr hx0_lt1)
            rw [habs1] at hdist0
            have hlt_inv : -(x 0 - 1) < (q : ℝ)⁻¹ := hdist0.trans_le hpow_le
            have hq_inv : (q : ℝ)⁻¹ < 1 - x 0 := hM₁ q hqM₁
            linarith
          refine ⟨q - 2, by omega, ?_⟩
          have hq_sub : q - 2 + 2 = q := Nat.sub_add_cancel hq2
          have hr_q : r (q - 2) = (q : ℝ)⁻¹ := by dsimp [r]; rw [hq_sub]
          refine mem_iUnion₂.mpr ⟨ratPoint p q, ⟨p, fun i hi ↦ absurd (Subsingleton.elim i j) hi,
            ⟨(hp_bounds j).1, by rw [Subsingleton.elim j 0]; omega⟩, by simp [hq_sub]⟩, fun i ↦ ?_⟩
          dsimp only
          rw [Subsingleton.elim i 0, hr_q, Real.inv_rpow hq_pos.le, ← Real.rpow_neg hq_pos.le]
          dsimp [a]; exact hp_approx 0
      refine measure_mono_null hsub_null (measure_union_null
        (volume_Icc_diff_weightedRectLimsup_eq_zero hn hb_pos hb_sum) ?_)
      have hsing : {x : Fin 1 → ℝ | x 0 = 1} = Set.univ.pi fun _ : Fin 1 ↦ ({1} : Set ℝ) := by
        ext x; simp
      rw [hsing, volume_pi_pi]; simp
    · refine measure_mono_null (Set.sdiff_subset_sdiff_right ?_)
        (volume_Icc_diff_shiftedInteriorWeightedRectLimsup_eq_zero hn2 hb_pos hb_sum
          (γ := fun _ _ ↦ 0) (by
            filter_upwards [Filter.eventually_ge_atTop 1] with q hq1
            have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
            simp [hq_pos]))
      intro x hx
      rw [mem_shiftedInteriorWeightedRectLimsup_iff, Filter.frequently_atTop] at hx
      rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
      intro N
      obtain ⟨q, hq_ge, p, hp_int, hp_approx⟩ := hx (N + 2)
      have hq2 : 2 ≤ q := (Nat.le_add_left 2 N).trans hq_ge
      have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
      have hq_sub : q - 2 + 2 = q := Nat.sub_add_cancel hq2
      have hr_q : r (q - 2) = (q : ℝ)⁻¹ := by dsimp [r]; rw [hq_sub]
      refine ⟨q - 2, by omega, mem_iUnion₂.mpr ⟨ratPoint p q,
        ⟨p, fun i _ ↦ ⟨by linarith [(hp_int i).1], by rw [hq_sub]; linarith [(hp_int i).2]⟩,
          ⟨by linarith [(hp_int j).1], by rw [hq_sub]; linarith [(hp_int j).2]⟩,
          by simp [hq_sub]⟩, fun i ↦ ?_⟩⟩
      dsimp only
      rw [hr_q, Real.inv_rpow hq_pos.le, ← Real.rpow_neg hq_pos.le]
      dsimp [a]; simpa using hp_approx i
  let a_min : ℝ := Finset.univ.inf' Finset.univ_nonempty a
  have ha_min_pos : 0 < a_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ ha_pos i
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let δ : ℝ := (ε : ℝ) * a_min
  have hδ_pos : 0 < δ := mul_pos (mod_cast hε) ha_min_pos
  let t_δ : Fin n → ℝ := fun i ↦ if i = j then t j + δ else t i
  have htδ_nn : ∀ i, 0 ≤ t_δ i := fun i ↦ by
    dsimp only [t_δ]; split_ifs
    · linarith [ht_nn j]
    · exact ht_nn i
  have hw_le_δ : wangWuDim a t - (ε : ℝ) ≤ wangWuDim a t_δ := by
    have hn0 : n ≠ 0 := by omega
    have h_rhs : wangWuDim a t_δ =
        (Finset.image a Finset.univ ∪ Finset.image (fun i ↦ a i + t_δ i) Finset.univ).inf'
          (by simp) (wangWuCandidate a t_δ) := by
      simp only [wangWuDim_def, dite_eq_right hn0]
    rw [h_rhs, Finset.le_inf'_iff]; intro A hA
    have hA_ge : a_min ≤ A := by
      rcases Finset.mem_union.mp hA with h | h <;> rcases Finset.mem_image.mp h with ⟨i, -, rfl⟩
      · exact Finset.inf'_le a (Finset.mem_univ i)
      · exact (Finset.inf'_le a (Finset.mem_univ i)).trans (by linarith [htδ_nn i])
    have hA_pos : 0 < A := ha_min_pos.trans_le hA_ge
    have hcand_diff : wangWuCandidate a t A - (ε : ℝ) ≤ wangWuCandidate a t_δ A := by
      rw [wangWuCandidate_eq_sum_min_max hA_pos ht_nn,
        wangWuCandidate_eq_sum_min_max hA_pos htδ_nn,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have herase_eq : (∑ i ∈ Finset.univ.erase j, min 1 (max (a i / A) (1 - t i / A))) =
          ∑ i ∈ Finset.univ.erase j, min 1 (max (a i / A) (1 - t_δ i / A)) :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          simp [t_δ, hij]
      rw [herase_eq]
      have hj_diff : min 1 (max (a j / A) (1 - t j / A)) - (ε : ℝ) ≤
          min 1 (max (a j / A) (1 - t_δ j / A)) := by
        have hδA : δ / A ≤ (ε : ℝ) := by
          rw [div_le_iff₀ hA_pos]; dsimp only [δ]
          exact mul_le_mul_of_nonneg_left hA_ge (mod_cast hε.le)
        have hsub_t : 1 - t_δ j / A = (1 - t j / A) - δ / A := by
          dsimp only [t_δ]; simp only [ite_true]; field_simp [hA_pos.ne']; ring
        rw [hsub_t]
        have hmax_le : max (a j / A) (1 - t j / A) - (ε : ℝ) ≤
            max (a j / A) (1 - t j / A - δ / A) := by
          rcases le_total (a j / A) (1 - t j / A) with hxy | hyx
          · rw [max_eq_right hxy]
            exact (sub_le_sub_left hδA _).trans (le_max_right _ _)
          · rw [max_eq_left hyx]
            exact (sub_le_self _ (mod_cast hε.le)).trans (le_max_left _ _)
        exact le_min (le_trans (sub_le_self _ (mod_cast hε.le)) (min_le_left 1 _))
          ((sub_le_sub_right (min_le_right _ _) _).trans hmax_le)
      linarith
    exact (sub_le_sub_right (wangWuDim_le_candidate ha_pos ht_nn hA_pos) _).trans hcand_diff
  have hlim_sub : Set.Icc (0 : Fin n → ℝ) 1 ∩
      Filter.limsup (fun k ↦ ⋃ y ∈ J k,
        openAxisRect (y + γ k y) (fun i ↦ (r k) ^ (a i + t_δ i))) Filter.atTop ⊆
      shiftedRectApproxSet j Ψ Φ := by
    intro x ⟨hxIcc, hx_lim⟩
    rw [mem_shiftedRectApproxSet, Filter.frequently_atTop]
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop] at hx_lim
    intro N
    obtain ⟨M_δ, hM_δ⟩ := Filter.eventually_atTop.mp
      ((tendsto_rpow_neg_atTop hδ_pos).comp tendsto_natCast_atTop_atTop |>.eventually
        (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
    obtain ⟨k, hk_ge, hxk⟩ := hx_lim (max N M_δ)
    have hkN : N ≤ k := (le_max_left _ _).trans hk_ge
    have hkM : M_δ ≤ k := (le_max_right _ _).trans hk_ge
    rcases mem_iUnion₂.mp hxk with ⟨y, ⟨p, hp_ne, hp_j, rfl⟩, hrect⟩
    let q : ℕ := k + 2
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hqN : N ≤ q := hkN.trans (Nat.le_add_right k 2)
    refine ⟨q, hqN, mem_shiftedRectLevelPos.mpr ⟨p, fun i ↦ ?_, ?_⟩⟩
    · by_cases hij : i = j
      · subst hij; exact ⟨hp_j.1, by omega⟩
      · exact hp_ne i hij
    · rw [mem_shiftedRectPos]
      refine ⟨fun i hij ↦ ?_, ?_⟩
      · have hi := hrect i
        dsimp only [γ, r, a, t_δ, t, q] at hi
        simp only [Pi.add_apply, hij, ite_false, add_zero, ratPoint_apply] at hi
        rw [Real.inv_rpow hq_pos.le, ← Real.rpow_neg hq_pos.le,
          show -(1 + b i + (τ_ψ i - b i)) = -τ_ψ i - 1 by ring,
          Real.rpow_sub hq_pos, Real.rpow_one] at hi
        exact hi
      · have hj := hrect j
        dsimp only [γ, r, a, t_δ, t, q] at hj
        simp only [Pi.add_apply, ite_true, ratPoint_apply] at hj
        have hδ_lt : (q : ℝ) ^ (-(1 + τ_ψ j + τ_φ j + δ)) < Φ j q * Ψ j q / (2 * (q : ℝ)) := by
          have hmul : Φ j q * Ψ j q / (2 * (q : ℝ)) =
              (1 / 2) * (q : ℝ) ^ (-(1 + τ_ψ j + τ_φ j)) := by
            dsimp only [Φ, Ψ]
            rw [← Real.rpow_add hq_pos, div_mul_eq_div_div, div_right_comm,
              ← Real.rpow_sub_one hq_pos.ne']
            field_simp [hq_pos.ne']; congr 1; ring
          have hsplit : (q : ℝ) ^ (-(1 + τ_ψ j + τ_φ j + δ)) =
              (q : ℝ) ^ (-δ) * (q : ℝ) ^ (-(1 + τ_ψ j + τ_φ j)) := by
            rw [← Real.rpow_add hq_pos]; congr 1; ring
          have hq_δ : (q : ℝ) ^ (-δ) < 1 / 2 := by
            have h1 := hM_δ q (hkM.trans (Nat.le_add_right k 2))
            simpa using h1
          rw [hmul, hsplit]
          exact mul_lt_mul_of_pos_right hq_δ (Real.rpow_pos_of_pos hq_pos _)
        have hj_pow : ((q : ℝ)⁻¹) ^ (1 + b j + (τ_ψ j + τ_φ j - b j + δ)) =
            (q : ℝ) ^ (-(1 + τ_ψ j + τ_φ j + δ)) := by
          rw [Real.inv_rpow hq_pos.le, ← Real.rpow_neg hq_pos.le]; congr 1; ring
        rw [hj_pow] at hj
        exact hj.trans hδ_lt
  have hshift_res := le_dimH_shiftedRectLimsup hn ha_pos htδ_nn hJ_fin hJ_ne hy_Icc
    hr_pos hr_tend hfull hγ_Icc hγ_shift
  have hdim_δ : ENNReal.ofReal (wangWuDim a t - (ε : ℝ)) ≤ dimH (shiftedRectApproxSet j Ψ Φ) :=
    (ENNReal.ofReal_le_ofReal hw_le_δ).trans (hshift_res.trans (dimH_mono hlim_sub))
  have hw_nn : 0 ≤ wangWuDim a t := (wangWuDim_pos_and_le_dim hn ha_pos ht_nn).1.le
  rcases le_total (wangWuDim a t) (ε : ℝ) with hle | hlt
  · calc ENNReal.ofReal (wangWuDim a t) ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal hle
      _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
      _ ≤ dimH (shiftedRectApproxSet j Ψ Φ) + (ε : ℝ≥0∞) := le_add_self
  · have hadd : ENNReal.ofReal (wangWuDim a t) ≤
        ENNReal.ofReal (wangWuDim a t - (ε : ℝ)) + ε := by
      rw [← ENNReal.ofReal_coe_nnreal (p := ε),
        ← ENNReal.ofReal_add (sub_nonneg.mpr hlt) ε.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
    exact hadd.trans (add_le_add hdim_δ le_rfl)

/-- **Unconditional Wang--Wu lower bound for rectangular annuli**: for `1 ≤ n`, `0 < τ_ψ i`,
`0 < τ_φ i`, and `1 ≤ ∑ i, τ_ψ i`, the water-filled Wang--Wu dimension exponent `wangWuDim a t`
bounds `dimH (rectAnnulusApproxSet n Ψ Φ)` from below for every coordinate `j : Fin n`. -/
theorem le_dimH_rectAnnulusApproxSet_rpow_wangWu {n : ℕ} (hn : 1 ≤ n) {τ_ψ τ_φ : Fin n → ℝ}
    (hψ : ∀ i, 0 < τ_ψ i) (hφ : ∀ i, 0 < τ_φ i) (hsum : 1 ≤ ∑ i : Fin n, τ_ψ i) (j : Fin n) :
    let D := waterFillThreshold τ_ψ
    let b : Fin n → ℝ := fun i ↦ min D (τ_ψ i)
    let a : Fin n → ℝ := fun i ↦ 1 + b i
    let t : Fin n → ℝ := fun i ↦ (if i = j then τ_ψ j + τ_φ j else τ_ψ i) - b i
    ENNReal.ofReal (wangWuDim a t) ≤
      dimH (rectAnnulusApproxSet n
        (fun i q ↦ (q : ℝ) ^ (-τ_ψ i)) (fun i q ↦ (q : ℝ) ^ (-τ_φ i))) := by
  intro D b a t
  have hΨ_tend : ∀ i : Fin n, Filter.Tendsto (fun q : ℕ ↦ (q : ℝ) ^ (-τ_ψ i)) Filter.atTop (𝓝 0) :=
    fun i ↦ (tendsto_rpow_neg_atTop (hψ i)).comp tendsto_natCast_atTop_atTop
  have hΨΦ : ∀ q : ℕ, 1 ≤ q → ∀ i : Fin n,
      0 < (q : ℝ) ^ (-τ_ψ i) ∧ 0 < (q : ℝ) ^ (-τ_φ i) ∧ (q : ℝ) ^ (-τ_φ i) ≤ 1 := by
    intro q hq i
    have hqR : (0 : ℝ) < (q : ℝ) := by positivity
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    exact ⟨Real.rpow_pos_of_pos hqR _, Real.rpow_pos_of_pos hqR _,
      Real.rpow_le_one_of_one_le_of_nonpos hq1 (by linarith [hφ i])⟩
  exact (le_dimH_shiftedRectApproxSet_rpow hn hψ hφ hsum j).trans
    (dimH_mono (shiftedRectApproxSet_subset_rectAnnulusApproxSet j hΨ_tend hΨΦ))

/-- **Unconditional breakpoint comparison on `τ_tilde = rectAnnulusTau τ_ψ τ_φ j`**:
for `1 ≤ n`, `0 < τ_ψ i`, `0 < τ_φ i`, `1 ≤ ∑ i, τ_ψ i`, and every `j : Fin n`, water-filling
`τ_tilde` satisfies `rectAnnulusDimForCoord τ_ψ τ_φ j ≤ wangWuDim a_tilde t_tilde`. -/
theorem rectAnnulusDimForCoord_le_wangWuDim_tilde {n : ℕ} (hn : 1 ≤ n) {τ_ψ τ_φ : Fin n → ℝ}
    (hψ : ∀ i, 0 < τ_ψ i) (hφ : ∀ i, 0 < τ_φ i) (hsum : 1 ≤ ∑ i : Fin n, τ_ψ i) (j : Fin n) :
    let τ_tilde : Fin n → ℝ := rectAnnulusTau τ_ψ τ_φ j
    let D_tilde := waterFillThreshold τ_tilde
    let b_tilde : Fin n → ℝ := fun i ↦ min D_tilde (τ_tilde i)
    let a_tilde : Fin n → ℝ := fun i ↦ 1 + b_tilde i
    let t_tilde : Fin n → ℝ := fun i ↦ τ_tilde i - b_tilde i
    rectAnnulusDimForCoord τ_ψ τ_φ j ≤ wangWuDim a_tilde t_tilde := by
  intro τ_tilde D_tilde b_tilde a_tilde t_tilde
  have hn0 : n ≠ 0 := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  have : Nonempty (Fin n) := ⟨j⟩
  have hτ_pos : ∀ i, 0 < τ_tilde i := fun i ↦ by
    by_cases hij : i = j <;> simp [τ_tilde, rectAnnulusTau_def, hij, hψ, hφ, add_pos]
  have hτ_sum : 1 ≤ ∑ i : Fin n, τ_tilde i :=
    hsum.trans (Finset.sum_le_sum fun i _ ↦ by
      by_cases hij : i = j <;> simp [τ_tilde, rectAnnulusTau_def, hij, (hφ j).le])
  obtain ⟨hD_pos, _, hb_sum⟩ := waterFillThreshold_spec hn hτ_pos hτ_sum
  have hb_pos : ∀ i, 0 < b_tilde i := fun i ↦ lt_min hD_pos (hτ_pos i)
  have hb_le_τ : ∀ i, b_tilde i ≤ τ_tilde i := fun i ↦ min_le_right _ _
  have hb_le_D : ∀ i, b_tilde i ≤ D_tilde := fun i ↦ min_le_left _ _
  have ht_nn : ∀ i, 0 ≤ t_tilde i := fun i ↦ by dsimp [t_tilde]; linarith [hb_le_τ i]
  have hcoord_le_n : rectAnnulusDimForCoord τ_ψ τ_φ j ≤ (n : ℝ) := by
    obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image Finset.univ τ_tilde Finset.univ_nonempty
    let u₀ : ℝ := τ_tilde k₀
    have hu₀_pos : 0 < u₀ := hτ_pos k₀
    have hmin_ge1 : 1 ≤ ∑ i : Fin n, min u₀ (τ_tilde i) := by
      have hsum_eq : ∑ i : Fin n, min u₀ (τ_tilde i) = ∑ i : Fin n, τ_tilde i :=
        Finset.sum_congr rfl fun i _ ↦ min_eq_right (hk₀ i (Finset.mem_univ i))
      linarith
    have hmax_sum : ∑ i : Fin n, max 0 (u₀ - τ_tilde i) =
        (n : ℝ) * u₀ - ∑ i : Fin n, min u₀ (τ_tilde i) := by
      have hterm : ∀ i : Fin n, max 0 (u₀ - τ_tilde i) = u₀ - min u₀ (τ_tilde i) := fun i ↦ by
        rcases le_total u₀ (τ_tilde i) with hle | hge
        · rw [max_eq_left (sub_nonpos.mpr hle), min_eq_left hle, sub_self]
        · rw [max_eq_right (sub_nonneg.mpr hge), min_eq_right hge]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hsplit_max :
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≠ j ∧ τ_ψ i < u₀), (u₀ - τ_ψ i)) +
          max 0 (u₀ - τ_ψ j - τ_φ j) = ∑ i : Fin n, max 0 (u₀ - τ_tilde i) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), add_comm]
      congr 1
      · simp [τ_tilde, rectAnnulusTau_self, sub_sub]
      · have hfilt : Finset.univ.filter (fun i : Fin n ↦ i ≠ j ∧ τ_ψ i < u₀) =
            (Finset.univ.erase j).filter (fun i : Fin n ↦ τ_ψ i < u₀) := by ext i; simp [and_comm]
        rw [hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        simp only [τ_tilde, rectAnnulusTau_of_ne _ _ hij]
        split_ifs with hlt
        · exact (max_eq_right (sub_nonneg.mpr hlt.le)).symm
        · push Not at hlt; exact (max_eq_left (sub_nonpos.mpr hlt)).symm
    refine (rectAnnulusDimForCoord_le τ_ψ τ_φ j k₀).trans ?_
    change ((n : ℝ) + 1 +
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≠ j ∧ τ_ψ i < u₀), (u₀ - τ_ψ i)) +
      max 0 (u₀ - τ_ψ j - τ_φ j)) / (1 + u₀) ≤ (n : ℝ)
    have hnum_eq : (n : ℝ) + 1 +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≠ j ∧ τ_ψ i < u₀), (u₀ - τ_ψ i)) +
        max 0 (u₀ - τ_ψ j - τ_φ j) = (n : ℝ) + 1 + ∑ i : Fin n, max 0 (u₀ - τ_tilde i) := by
      linarith
    rw [hnum_eq, hmax_sum, div_le_iff₀ (by linarith)]
    linarith
  have hcand_le_D : ∀ B : ℝ, 0 < B → B ≤ D_tilde →
      (n : ℝ) ≤ wangWuCandidate a_tilde t_tilde (1 + B) := by
    intro B hB_pos hBD
    have h1B_pos : 0 < 1 + B := by linarith
    rw [wangWuCandidate_eq_sum_min_max h1B_pos ht_nn]
    have hterm' : ∀ i : Fin n,
        min 1 (max (a_tilde i / (1 + B)) (1 - t_tilde i / (1 + B))) = 1 := fun i ↦ by
      dsimp only [a_tilde, t_tilde, b_tilde]
      rcases le_total (τ_tilde i) B with hle | hge
      · have hmin : min D_tilde (τ_tilde i) = τ_tilde i := min_eq_right (hle.trans hBD)
        rw [hmin, sub_self, zero_div, sub_zero,
          max_eq_right ((div_le_one h1B_pos).mpr (by linarith)), min_self]
      · rcases le_total D_tilde (τ_tilde i) with hD | hτ
        · rw [min_eq_left hD, min_eq_left]
          exact ((one_le_div h1B_pos).mpr (by linarith)).trans (le_max_left _ _)
        · rw [min_eq_right hτ, sub_self, zero_div, sub_zero,
            max_eq_left ((one_le_div h1B_pos).mpr (by linarith)),
            min_eq_left ((one_le_div h1B_pos).mpr (by linarith))]
    simp_rw [hterm', Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, le_rfl]
  simp only [wangWuDim_def, dite_eq_right hn0, Finset.le_inf'_iff]; intro A hA
  rcases Finset.mem_union.mp hA with h | h <;> rcases Finset.mem_image.mp h with ⟨k, -, rfl⟩
  · exact hcoord_le_n.trans (hcand_le_D (b_tilde k) (hb_pos k) (hb_le_D k))
  · have h_eq : a_tilde k + t_tilde k = 1 + rectAnnulusTau τ_ψ τ_φ j k := by
      dsimp only [a_tilde, t_tilde, τ_tilde]; ring
    rw [h_eq]
    rcases le_total D_tilde (rectAnnulusTau τ_ψ τ_φ j k) with hge | hle
    · have h1B_pos : 0 < 1 + rectAnnulusTau τ_ψ τ_φ j k := by linarith [hD_pos]
      rw [wangWuCandidate_eq_sum_min_max h1B_pos ht_nn]
      have hterm_ge : ∀ i : Fin n,
          min 1 (max (a_tilde i / (1 + rectAnnulusTau τ_ψ τ_φ j k))
            (1 - t_tilde i / (1 + rectAnnulusTau τ_ψ τ_φ j k))) =
          (1 + b_tilde i + max 0 (rectAnnulusTau τ_ψ τ_φ j k - τ_tilde i)) /
            (1 + rectAnnulusTau τ_ψ τ_φ j k) := fun i ↦ by
        dsimp only [a_tilde, t_tilde]
        rcases le_total (τ_tilde i) (rectAnnulusTau τ_ψ τ_φ j k) with hle_i | hgt_i
        · rw [max_eq_right (by
              rw [le_sub_iff_add_le, ← add_div, div_le_one h1B_pos]; linarith),
            min_eq_right (sub_le_self 1 (div_nonneg (by linarith [hb_le_τ i]) h1B_pos.le)),
            max_eq_right (sub_nonneg.mpr hle_i),
            show 1 - (τ_tilde i - b_tilde i) / (1 + rectAnnulusTau τ_ψ τ_φ j k) =
              (1 + b_tilde i + (rectAnnulusTau τ_ψ τ_φ j k - τ_tilde i)) /
                (1 + rectAnnulusTau τ_ψ τ_φ j k) by field_simp [h1B_pos.ne']; ring]
        · rw [max_eq_left (by
              rw [sub_le_iff_le_add, ← add_div, one_le_div h1B_pos]; linarith),
            min_eq_right ((div_le_one h1B_pos).mpr (by linarith [hb_le_D i])),
            max_eq_left (sub_nonpos.mpr hgt_i), add_zero]
      simp_rw [hterm_ge]
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hb_sum]
      have hsplit_max : ∑ i : Fin n, max 0 (rectAnnulusTau τ_ψ τ_φ j k - τ_tilde i) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≠ j ∧ τ_ψ i < rectAnnulusTau τ_ψ τ_φ j k),
            (rectAnnulusTau τ_ψ τ_φ j k - τ_ψ i)) +
          max 0 (rectAnnulusTau τ_ψ τ_φ j k - τ_ψ j - τ_φ j) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), add_comm]
        congr 1
        · have hfilt :
              Finset.univ.filter (fun i : Fin n ↦ i ≠ j ∧ τ_ψ i < rectAnnulusTau τ_ψ τ_φ j k) =
                (Finset.univ.erase j).filter
                  (fun i : Fin n ↦ τ_ψ i < rectAnnulusTau τ_ψ τ_φ j k) := by
            ext i; simp [and_comm]
          rw [hfilt, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hij : i ≠ j := Finset.ne_of_mem_erase hi
          simp only [τ_tilde, rectAnnulusTau_of_ne _ _ hij]
          split_ifs with hlt
          · exact max_eq_right (sub_nonneg.mpr hlt.le)
          · push Not at hlt; exact max_eq_left (sub_nonpos.mpr hlt)
        · simp only [τ_tilde, rectAnnulusTau_self]; ring_nf
      rw [hsplit_max, ← add_assoc]
      exact rectAnnulusDimForCoord_le τ_ψ τ_φ j k
    · exact hcoord_le_n.trans (hcand_le_D _ (hτ_pos k) hle)

/-- **Unconditional shifted hyperrectangle lower bound (`2 ≤ n`)**: for `2 ≤ n`, `0 < τ_ψ i`,
`0 < τ_φ i`, `1 ≤ ∑ i, τ_ψ i`, and every `j : Fin n`, applying shifted weighted Minkowski ubiquity
and Wang--Wu MTPRR on shifted rational centers yields
`ENNReal.ofReal (wangWuDim a_tilde t_tilde) ≤ dimH (shiftedRectApproxSet j Ψ Φ)`. -/
theorem le_dimH_shiftedRectApproxSet_rpow_tilde {n : ℕ} (hn2 : 2 ≤ n) {τ_ψ τ_φ : Fin n → ℝ}
    (hψ : ∀ i, 0 < τ_ψ i) (hφ : ∀ i, 0 < τ_φ i) (hsum : 1 ≤ ∑ i : Fin n, τ_ψ i) (j : Fin n) :
    let τ_tilde : Fin n → ℝ := rectAnnulusTau τ_ψ τ_φ j
    let D_tilde := waterFillThreshold τ_tilde
    let b_tilde : Fin n → ℝ := fun i ↦ min D_tilde (τ_tilde i)
    let a_tilde : Fin n → ℝ := fun i ↦ 1 + b_tilde i
    let t_tilde : Fin n → ℝ := fun i ↦ τ_tilde i - b_tilde i
    ENNReal.ofReal (wangWuDim a_tilde t_tilde) ≤
      dimH (shiftedRectApproxSet j
        (fun i q ↦ (q : ℝ) ^ (-τ_ψ i)) (fun i q ↦ (q : ℝ) ^ (-τ_φ i))) := by
  intro τ_tilde D_tilde b_tilde a_tilde t_tilde
  have hn : 1 ≤ n := by omega
  have : Nonempty (Fin n) := ⟨j⟩
  let Ψ : Fin n → ℕ → ℝ := fun i q ↦ (q : ℝ) ^ (-τ_ψ i)
  let Φ : Fin n → ℕ → ℝ := fun i q ↦ (q : ℝ) ^ (-τ_φ i)
  have hτ_pos : ∀ i, 0 < τ_tilde i := fun i ↦ by
    by_cases hij : i = j <;> simp [τ_tilde, rectAnnulusTau_def, hij, hψ, hφ, add_pos]
  have hτ_sum : 1 ≤ ∑ i : Fin n, τ_tilde i :=
    hsum.trans (Finset.sum_le_sum fun i _ ↦ by
      by_cases hij : i = j <;> simp [τ_tilde, rectAnnulusTau_def, hij, (hφ j).le])
  obtain ⟨hD_pos, _, hb_sum⟩ := waterFillThreshold_spec hn hτ_pos hτ_sum
  have hb_pos : ∀ i, 0 < b_tilde i := fun i ↦ lt_min hD_pos (hτ_pos i)
  have hb_le_τ : ∀ i, b_tilde i ≤ τ_tilde i := fun i ↦ min_le_right _ _
  have ha_pos : ∀ i, 0 < a_tilde i := fun i ↦ by dsimp [a_tilde]; linarith [hb_pos i]
  have ht_nn : ∀ i, 0 ≤ t_tilde i := fun i ↦ by dsimp [t_tilde]; linarith [hb_le_τ i]
  let γ_det : ℕ → Fin n → ℝ := fun q i ↦
    if i = j then (2 - Φ j q) * Ψ j q / (2 * (q : ℝ)) else 0
  have hγ_det_half : ∀ᶠ q : ℕ in Filter.atTop, ∀ i, |γ_det q i| < 1 / (2 * (q : ℝ)) := by
    have hΨ_ev : ∀ᶠ q : ℕ in Filter.atTop, Ψ j q < 1 / 2 :=
      ((tendsto_rpow_neg_atTop (hψ j)).comp tendsto_natCast_atTop_atTop).eventually
        (gt_mem_nhds (by norm_num))
    filter_upwards [Filter.eventually_ge_atTop 1, hΨ_ev] with q hq1 hΨ_half i
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    dsimp only [γ_det]
    split_ifs with hij
    · subst hij
      have hΨ_pos : 0 < Ψ i q := Real.rpow_pos_of_pos hq_pos _
      have hΦ_pos : 0 < Φ i q := Real.rpow_pos_of_pos hq_pos _
      have hΦ_le1 : Φ i q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq1R (by linarith [hφ i])
      rw [abs_of_pos (div_pos (mul_pos (by linarith) hΨ_pos) (by positivity))]
      exact div_lt_div_of_pos_right (by nlinarith) (by positivity)
    · simp only [abs_zero]; positivity
  let r : ℕ → ℝ := fun k ↦ ((k + 2 : ℕ) : ℝ)⁻¹
  have hr_pos : ∀ k, 0 < r k := fun k ↦ inv_pos.mpr (by positivity)
  have hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2))
  let J_shift : ℕ → Set (Fin n → ℝ) := fun k ↦
    {y : Fin n → ℝ | ∃ p : Fin n → ℤ,
      (∀ i, 0 ≤ p i ∧ p i ≤ ((k + 2 : ℕ) : ℤ)) ∧
      y = ratPoint p (k + 2) + γ_det (k + 2)}
  have hfull_shift : volume (Set.Icc (0 : Fin n → ℝ) 1 \
      Filter.limsup (fun k ↦ ⋃ y ∈ J_shift k, openAxisRect y (fun i ↦ (r k) ^ (a_tilde i)))
        Filter.atTop) = 0 := by
    refine measure_mono_null (Set.sdiff_subset_sdiff_right ?_)
      (volume_Icc_diff_shiftedWeightedRectLimsup_eq_zero hn2 hb_pos hb_sum hγ_det_half)
    intro x hx
    rw [mem_shiftedWeightedRectLimsup_iff, Filter.frequently_atTop] at hx
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
    intro N
    obtain ⟨q, hq_ge, p, hp_int, hp_approx⟩ := hx (N + 2)
    have hq2 : 2 ≤ q := (Nat.le_add_left 2 N).trans hq_ge
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hq_sub : q - 2 + 2 = q := Nat.sub_add_cancel hq2
    have hr_q : r (q - 2) = (q : ℝ)⁻¹ := by dsimp [r]; rw [hq_sub]
    refine ⟨q - 2, by omega, mem_iUnion₂.mpr ⟨ratPoint p q + γ_det q,
      ⟨p, fun i ↦ ⟨(hp_int i).1, by rw [hq_sub]; exact (hp_int i).2⟩, by simp [hq_sub]⟩,
      fun i ↦ ?_⟩⟩
    simp only [a_tilde, Pi.add_apply, ratPoint_apply]
    rw [hr_q, Real.inv_rpow hq_pos.le, ← Real.rpow_neg hq_pos.le,
      show -(1 + min D_tilde (τ_tilde i)) = -(1 + b_tilde i) by dsimp [b_tilde]]
    exact hp_approx i
  have hball_Icc :
      Metric.ball (fun _ : Fin n ↦ (1 / 2 : ℝ)) (1 / 2) ⊆ Set.Icc (0 : Fin n → ℝ) 1 := by
    intro x hx
    rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num)] at hx
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      · have hi := abs_lt.mp (hx i); simp only [Pi.zero_apply, Pi.one_apply] at *; linarith
  let a_min : ℝ := Finset.univ.inf' Finset.univ_nonempty a_tilde
  have ha_min_pos : 0 < a_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ ha_pos i
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let δ : ℝ := (ε : ℝ) * a_min
  have hδ_pos : 0 < δ := mul_pos (mod_cast hε) ha_min_pos
  let t_δ : Fin n → ℝ := fun i ↦ if i = j then t_tilde j + δ else t_tilde i
  have htδ_nn : ∀ i, 0 ≤ t_δ i := fun i ↦ by
    dsimp only [t_δ]; split_ifs
    · linarith [ht_nn j]
    · exact ht_nn i
  have hw_le_δ : wangWuDim a_tilde t_tilde - (ε : ℝ) ≤ wangWuDim a_tilde t_δ := by
    have hn0 : n ≠ 0 := by omega
    have h_rhs : wangWuDim a_tilde t_δ =
        (Finset.image a_tilde Finset.univ ∪
          Finset.image (fun i ↦ a_tilde i + t_δ i) Finset.univ).inf'
          (by simp) (wangWuCandidate a_tilde t_δ) := by
      simp only [wangWuDim_def, dite_eq_right hn0]
    rw [h_rhs, Finset.le_inf'_iff]; intro A hA
    have hA_ge : a_min ≤ A := by
      rcases Finset.mem_union.mp hA with h | h <;> rcases Finset.mem_image.mp h with ⟨i, -, rfl⟩
      · exact Finset.inf'_le a_tilde (Finset.mem_univ i)
      · exact (Finset.inf'_le a_tilde (Finset.mem_univ i)).trans (by linarith [htδ_nn i])
    have hA_pos : 0 < A := ha_min_pos.trans_le hA_ge
    have hcand_diff :
        wangWuCandidate a_tilde t_tilde A - (ε : ℝ) ≤ wangWuCandidate a_tilde t_δ A := by
      rw [wangWuCandidate_eq_sum_min_max hA_pos ht_nn,
        wangWuCandidate_eq_sum_min_max hA_pos htδ_nn,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have herase_eq :
          (∑ i ∈ Finset.univ.erase j, min 1 (max (a_tilde i / A) (1 - t_tilde i / A))) =
            ∑ i ∈ Finset.univ.erase j, min 1 (max (a_tilde i / A) (1 - t_δ i / A)) :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          simp [t_δ, hij]
      rw [herase_eq]
      have hj_diff : min 1 (max (a_tilde j / A) (1 - t_tilde j / A)) - (ε : ℝ) ≤
          min 1 (max (a_tilde j / A) (1 - t_δ j / A)) := by
        have hδA : δ / A ≤ (ε : ℝ) := by
          rw [div_le_iff₀ hA_pos]; dsimp only [δ]
          exact mul_le_mul_of_nonneg_left hA_ge (mod_cast hε.le)
        have hsub_t : 1 - t_δ j / A = (1 - t_tilde j / A) - δ / A := by
          dsimp only [t_δ]; simp only [ite_true]; field_simp [hA_pos.ne']; ring
        rw [hsub_t]
        have hmax_le : max (a_tilde j / A) (1 - t_tilde j / A) - (ε : ℝ) ≤
            max (a_tilde j / A) (1 - t_tilde j / A - δ / A) := by
          rcases le_total (a_tilde j / A) (1 - t_tilde j / A) with hxy | hyx
          · rw [max_eq_right hxy]
            exact (sub_le_sub_left hδA _).trans (le_max_right _ _)
          · rw [max_eq_left hyx]
            exact (sub_le_self _ (mod_cast hε.le)).trans (le_max_left _ _)
        exact le_min (le_trans (sub_le_self _ (mod_cast hε.le)) (min_le_left 1 _))
          ((sub_le_sub_right (min_le_right _ _) _).trans hmax_le)
      linarith
    exact (sub_le_sub_right (wangWuDim_le_candidate ha_pos ht_nn hA_pos) _).trans hcand_diff
  have hlim_sub : Metric.ball (fun _ : Fin n ↦ (1 / 2 : ℝ)) (1 / 2) ∩
      Filter.limsup (fun k ↦ ⋃ y ∈ J_shift k,
        openAxisRect y (fun i ↦ (r k) ^ (a_tilde i + t_δ i))) Filter.atTop ⊆
      shiftedRectApproxSet j Ψ Φ := by
    intro x ⟨hxB, hx_lim⟩
    have hxIcc : x ∈ Set.Icc (0 : Fin n → ℝ) 1 := hball_Icc hxB
    rw [mem_shiftedRectApproxSet, Filter.frequently_atTop]
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop] at hx_lim
    intro N
    obtain ⟨M_δ, hM_δ⟩ := Filter.eventually_atTop.mp
      ((tendsto_rpow_neg_atTop hδ_pos).comp tendsto_natCast_atTop_atTop |>.eventually
        (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
    obtain ⟨k, hk_ge, hxk⟩ := hx_lim (max N M_δ)
    have hkN : N ≤ k := (le_max_left _ _).trans hk_ge
    have hkM : M_δ ≤ k := (le_max_right _ _).trans hk_ge
    rcases mem_iUnion₂.mp hxk with ⟨y, ⟨p, hp_all, rfl⟩, hrect⟩
    let q : ℕ := k + 2
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hqN : N ≤ q := hkN.trans (Nat.le_add_right k 2)
    refine ⟨q, hqN, mem_shiftedRectLevelPos.mpr ⟨p, hp_all, ?_⟩⟩
    rw [mem_shiftedRectPos]
    refine ⟨fun i hij ↦ ?_, ?_⟩
    · have hi := hrect i
      dsimp only [γ_det, r, a_tilde, t_δ, t_tilde, τ_tilde, q] at hi
      simp only [Pi.add_apply, hij, ite_false, add_zero, ratPoint_apply,
        rectAnnulusTau_of_ne _ _ hij] at hi
      rw [Real.inv_rpow hq_pos.le, ← Real.rpow_neg hq_pos.le,
        show -(1 + b_tilde i + (τ_ψ i - b_tilde i)) = -τ_ψ i - 1 by ring,
        Real.rpow_sub hq_pos, Real.rpow_one] at hi
      exact hi
    · have hj := hrect j
      dsimp only [γ_det, r, a_tilde, t_δ, t_tilde, τ_tilde, q] at hj
      simp only [Pi.add_apply, ite_true, ratPoint_apply, rectAnnulusTau_self] at hj
      have hδ_lt : (q : ℝ) ^ (-(1 + τ_ψ j + τ_φ j + δ)) < Φ j q * Ψ j q / (2 * (q : ℝ)) := by
        have hmul : Φ j q * Ψ j q / (2 * (q : ℝ)) =
            (1 / 2) * (q : ℝ) ^ (-(1 + τ_ψ j + τ_φ j)) := by
          dsimp only [Φ, Ψ]
          rw [← Real.rpow_add hq_pos, div_mul_eq_div_div, div_right_comm,
            ← Real.rpow_sub_one hq_pos.ne']
          field_simp [hq_pos.ne']; congr 1; ring
        have hsplit : (q : ℝ) ^ (-(1 + τ_ψ j + τ_φ j + δ)) =
            (q : ℝ) ^ (-δ) * (q : ℝ) ^ (-(1 + τ_ψ j + τ_φ j)) := by
          rw [← Real.rpow_add hq_pos]; congr 1; ring
        have hq_δ : (q : ℝ) ^ (-δ) < 1 / 2 := by
          have h1 := hM_δ q (hkM.trans (Nat.le_add_right k 2))
          simpa using h1
        rw [hmul, hsplit]
        exact mul_lt_mul_of_pos_right hq_δ (Real.rpow_pos_of_pos hq_pos _)
      have hj_pow : ((q : ℝ)⁻¹) ^ (1 + b_tilde j + (τ_ψ j + τ_φ j - b_tilde j + δ)) =
          (q : ℝ) ^ (-(1 + τ_ψ j + τ_φ j + δ)) := by
        rw [Real.inv_rpow hq_pos.le, ← Real.rpow_neg hq_pos.le]; congr 1; ring
      rw [hj_pow] at hj
      exact hj.trans hδ_lt
  have hshift_res := le_dimH_ball_inter_rectLimsup_of_volume_Icc_diff_eq_zero
    ha_pos htδ_nn hr_pos hr_tend hfull_shift one_half_pos hball_Icc
  have hdim_δ : ENNReal.ofReal (wangWuDim a_tilde t_tilde - (ε : ℝ)) ≤
      dimH (shiftedRectApproxSet j Ψ Φ) :=
    (ENNReal.ofReal_le_ofReal hw_le_δ).trans (hshift_res.trans (dimH_mono hlim_sub))
  have hw_nn : 0 ≤ wangWuDim a_tilde t_tilde := (wangWuDim_pos_and_le_dim hn ha_pos ht_nn).1.le
  rcases le_total (wangWuDim a_tilde t_tilde) (ε : ℝ) with hle | hlt
  · calc ENNReal.ofReal (wangWuDim a_tilde t_tilde)
        ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal hle
      _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
      _ ≤ dimH (shiftedRectApproxSet j Ψ Φ) + (ε : ℝ≥0∞) := le_add_self
  · have hadd : ENNReal.ofReal (wangWuDim a_tilde t_tilde) ≤
        ENNReal.ofReal (wangWuDim a_tilde t_tilde - (ε : ℝ)) + ε := by
      rw [← ENNReal.ofReal_coe_nnreal (p := ε),
        ← ENNReal.ofReal_add (sub_nonneg.mpr hlt) ε.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
    exact hadd.trans (add_le_add hdim_δ le_rfl)

/-- **Theorem 1.3 (`\label{dim >2 generalised}`, `main.tex:183-199`, full unrestricted theorem)**:
for every `1 ≤ n` and all positive exponents `τ_ψ, τ_φ : Fin n → ℝ` (`0 < τ_ψ i`, `0 < τ_φ i`)
satisfying `1 ≤ ∑ i, τ_ψ i`,
`dimH (rectAnnulusApproxSet n (fun i q ↦ q ^ (-τ_ψ i)) (fun i q ↦ q ^ (-τ_φ i))) =
ENNReal.ofReal (rectAnnulusDimFormula n τ_ψ τ_φ)`. -/
theorem dimH_rectAnnulusApproxSet_rpow {n : ℕ} (hn : 1 ≤ n) {τ_ψ τ_φ : Fin n → ℝ}
    (hψ : ∀ i, 0 < τ_ψ i) (hφ : ∀ i, 0 < τ_φ i) (hsum : 1 ≤ ∑ i : Fin n, τ_ψ i) :
    dimH (rectAnnulusApproxSet n
        (fun i q ↦ (q : ℝ) ^ (-τ_ψ i))
        (fun i q ↦ (q : ℝ) ^ (-τ_φ i))) =
      ENNReal.ofReal (rectAnnulusDimFormula n τ_ψ τ_φ) := by
  have hn0 : n ≠ 0 := by omega
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have hψ_const : τ_ψ = fun _ ↦ τ_ψ 0 := by ext i; rw [Subsingleton.elim i 0]
    have hφ_const : τ_φ = fun _ ↦ τ_φ 0 := by ext i; rw [Subsingleton.elim i 0]
    have hψ0 : 1 ≤ τ_ψ 0 := by simpa using hsum
    rw [hψ_const, hφ_const, rectAnnulusApproxSet_const_eq le_rfl,
      rectAnnulusDimFormula_const_eq le_rfl (by linarith) (hφ 0)]
    refine le_antisymm ?_ ?_
    · rw [← rectAnnulusApproxSet_const_eq le_rfl,
        ← rectAnnulusDimFormula_const_eq le_rfl (by linarith) (hφ 0)]
      exact dimH_rectAnnulusApproxSet_rpow_le le_rfl (fun _ ↦ by linarith) (fun _ ↦ hφ 0)
    · rw [← rectAnnulusApproxSet_const_eq le_rfl,
        ← rectAnnulusDimFormula_const_eq le_rfl (by linarith) (hφ 0)]
      have hD1 : waterFillThreshold (fun _ : Fin 1 ↦ τ_ψ 0) ≤ τ_ψ 0 + τ_φ 0 :=
        (waterFillThreshold_le_of_inv_dim_le le_rfl (fun _ ↦ by simpa using hψ0)).trans
          (by linarith [hφ 0])
      rw [rectAnnulusDimFormula_const_eq le_rfl (by linarith) (hφ 0)]
      have hcoord0 : annulusDimFormula 1 (τ_ψ 0) (τ_φ 0) =
          rectAnnulusDimForCoord (fun _ ↦ τ_ψ 0) (fun _ ↦ τ_φ 0) (0 : Fin 1) := by
        rw [← rectAnnulusDimFormula_const_eq le_rfl (by linarith) (hφ 0),
          rectAnnulusDimFormula_def, dite_eq_right one_ne_zero]
        exact le_antisymm
          (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by rw [Subsingleton.elim i 0])
          (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 1)))
      rw [hcoord0]
      exact (ENNReal.ofReal_le_ofReal
        (rectAnnulusDimForCoord_le_wangWuDim_of_le_add le_rfl (fun _ ↦ by linarith) (fun _ ↦ hφ 0)
          (by simpa using hψ0) (0 : Fin 1) hD1)).trans
        (le_dimH_rectAnnulusApproxSet_rpow_wangWu le_rfl (fun _ ↦ by linarith) (fun _ ↦ hφ 0)
          (by simpa using hψ0) (0 : Fin 1))
  · refine le_antisymm (dimH_rectAnnulusApproxSet_rpow_le hn hψ hφ) ?_
    obtain ⟨j, -, hj_max⟩ := Finset.exists_max_image Finset.univ
      (rectAnnulusDimForCoord τ_ψ τ_φ) Finset.univ_nonempty
    have hj_eq : rectAnnulusDimFormula n τ_ψ τ_φ = rectAnnulusDimForCoord τ_ψ τ_φ j := by
      simp only [rectAnnulusDimFormula_def, hn0, ↓reduceDIte]
      exact le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i hi ↦ hj_max i hi)
        (Finset.le_sup' _ (Finset.mem_univ j))
    have hΨ_tend :
        ∀ i : Fin n, Filter.Tendsto (fun q : ℕ ↦ (q : ℝ) ^ (-τ_ψ i)) Filter.atTop (𝓝 0) :=
      fun i ↦ (tendsto_rpow_neg_atTop (hψ i)).comp tendsto_natCast_atTop_atTop
    have hΨΦ : ∀ q : ℕ, 1 ≤ q → ∀ i : Fin n,
        0 < (q : ℝ) ^ (-τ_ψ i) ∧ 0 < (q : ℝ) ^ (-τ_φ i) ∧ (q : ℝ) ^ (-τ_φ i) ≤ 1 := by
      intro q hq i
      have hqR : (0 : ℝ) < (q : ℝ) := by positivity
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      exact ⟨Real.rpow_pos_of_pos hqR _, Real.rpow_pos_of_pos hqR _,
        Real.rpow_le_one_of_one_le_of_nonpos hq1 (by linarith [hφ i])⟩
    rw [hj_eq]
    exact (ENNReal.ofReal_le_ofReal
      (rectAnnulusDimForCoord_le_wangWuDim_tilde hn hψ hφ hsum j)).trans
      ((le_dimH_shiftedRectApproxSet_rpow_tilde hn2 hψ hφ hsum j).trans
        (dimH_mono (shiftedRectApproxSet_subset_rectAnnulusApproxSet j hΨ_tend hΨΦ)))

/-- **Theorem 1.3 (`\label{dim >2 generalised}`, `main.tex:183-199`, coordinate corollary)**:
for `1 ≤ n`, `0 < τ_ψ i`, `0 < τ_φ i`, `1 ≤ ∑ i, τ_ψ i`, if there is a coordinate `j` attaining
`rectAnnulusDimFormula n τ_ψ τ_φ` with `waterFillThreshold τ_ψ ≤ τ_ψ j + τ_φ j`, then
`dimH (rectAnnulusApproxSet n (fun i q ↦ q ^ (-τ_ψ i)) (fun i q ↦ q ^ (-τ_φ i))) =
ENNReal.ofReal (rectAnnulusDimFormula n τ_ψ τ_φ)`. -/
theorem dimH_rectAnnulusApproxSet_rpow_of_le_add {n : ℕ} (hn : 1 ≤ n) {τ_ψ τ_φ : Fin n → ℝ}
    (hψ : ∀ i, 0 < τ_ψ i) (hφ : ∀ i, 0 < τ_φ i) (hsum : 1 ≤ ∑ i : Fin n, τ_ψ i)
    (_hmax : ∃ j : Fin n, rectAnnulusDimFormula n τ_ψ τ_φ = rectAnnulusDimForCoord τ_ψ τ_φ j ∧
      waterFillThreshold τ_ψ ≤ τ_ψ j + τ_φ j) :
    dimH (rectAnnulusApproxSet n
        (fun i q ↦ (q : ℝ) ^ (-τ_ψ i))
        (fun i q ↦ (q : ℝ) ^ (-τ_φ i))) =
      ENNReal.ofReal (rectAnnulusDimFormula n τ_ψ τ_φ) :=
  dimH_rectAnnulusApproxSet_rpow hn hψ hφ hsum

/-- **Theorem 1.3 (`\label{dim >2 generalised}`, `main.tex:183-199`, regime `∀ i, 1 / n ≤ τ_ψ i`)**:
for `1 ≤ n`, `0 < τ_φ i`, and `1 / n ≤ τ_ψ i` for every `i`,
`dimH (rectAnnulusApproxSet n (fun i q ↦ q ^ (-τ_ψ i)) (fun i q ↦ q ^ (-τ_φ i))) =
ENNReal.ofReal (rectAnnulusDimFormula n τ_ψ τ_φ)`. -/
theorem dimH_rectAnnulusApproxSet_rpow_of_inv_dim_le {n : ℕ} (hn : 1 ≤ n) {τ_ψ τ_φ : Fin n → ℝ}
    (hψ : ∀ i, 1 / (n : ℝ) ≤ τ_ψ i) (hφ : ∀ i, 0 < τ_φ i) :
    dimH (rectAnnulusApproxSet n (fun i q ↦ (q : ℝ) ^ (-τ_ψ i)) (fun i q ↦ (q : ℝ) ^ (-τ_φ i))) =
      ENNReal.ofReal (rectAnnulusDimFormula n τ_ψ τ_φ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  have hψ_pos : ∀ i, 0 < τ_ψ i := fun i ↦ (div_pos one_pos hnR).trans_le (hψ i)
  have hsum : 1 ≤ ∑ i : Fin n, τ_ψ i := by
    calc (1 : ℝ) = ∑ _i : Fin n, (1 / (n : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hnR.ne']
      _ ≤ ∑ i : Fin n, τ_ψ i := Finset.sum_le_sum fun i _ ↦ hψ i
  exact dimH_rectAnnulusApproxSet_rpow hn hψ_pos hφ hsum

/-- **Theorem 1.1 (`\label{dim n>1}`, `main.tex:42-48`, Remark 1 `201-203`)**: for `1 ≤ n`,
`0 < τ_ψ`, `0 < τ_φ`, and `1 / n ≤ τ_ψ`,
`dimH (annulusApproxSet n (fun q ↦ q ^ (-τ_ψ)) (fun q ↦ q ^ (-τ_φ))) =
ENNReal.ofReal (annulusDimFormula n τ_ψ τ_φ)`. -/
theorem dimH_annulusApproxSet_rpow {n : ℕ} (hn : 1 ≤ n) {τ_ψ τ_φ : ℝ}
    (hψ : 1 / (n : ℝ) ≤ τ_ψ) (hφ : 0 < τ_φ) :
    dimH (annulusApproxSet n (fun q ↦ (q : ℝ) ^ (-τ_ψ)) (fun q ↦ (q : ℝ) ^ (-τ_φ))) =
      ENNReal.ofReal (annulusDimFormula n τ_ψ τ_φ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  have hψ_pos : 0 < τ_ψ := (div_pos one_pos hnR).trans_le hψ
  rw [← rectAnnulusApproxSet_const_eq hn (fun q ↦ (q : ℝ) ^ (-τ_ψ)) (fun q ↦ (q : ℝ) ^ (-τ_φ)),
    ← rectAnnulusDimFormula_const_eq hn hψ_pos hφ]
  exact dimH_rectAnnulusApproxSet_rpow_of_inv_dim_le hn (fun _ ↦ hψ) (fun _ ↦ hφ)

/-- **Section 1 rate-exact Hausdorff dimension bound (`main.tex:93-96`)**: for `2 ≤ n`,
`1 / n ≤ τ_ψ < 2 / (n - 1)`, and `0 < ε`,
`dimH (rateExactApproxSet n (fun q ↦ 1 - q ^ (-ε)) (fun q ↦ q ^ (-τ_ψ))) ≤
ENNReal.ofReal ((n + 1 + (n - 1) * ε) / (1 + τ_ψ + ε)) < ENNReal.ofReal ((n + 1) / (1 + τ_ψ))`. -/
theorem dimH_rateExactApproxSet_rpow_lt_exactApproxSet {n : ℕ} (hn : 2 ≤ n) {τ_ψ ε : ℝ}
    (hψ_lo : 1 / (n : ℝ) ≤ τ_ψ) (hψ_hi : τ_ψ < 2 / ((n : ℝ) - 1)) (hε : 0 < ε) :
    dimH (rateExactApproxSet n (fun q ↦ 1 - (q : ℝ) ^ (-ε)) (fun q ↦ (q : ℝ) ^ (-τ_ψ))) ≤
      ENNReal.ofReal (((n : ℝ) + 1 + ((n : ℝ) - 1) * ε) / (1 + τ_ψ + ε)) ∧
    ENNReal.ofReal (((n : ℝ) + 1 + ((n : ℝ) - 1) * ε) / (1 + τ_ψ + ε)) <
      ENNReal.ofReal (((n : ℝ) + 1) / (1 + τ_ψ)) := by
  have hn1 : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  have hψ_pos : 0 < τ_ψ := (div_pos one_pos hnR).trans_le hψ_lo
  have hdim_ann := dimH_annulusApproxSet_rpow hn1 hψ_lo hε
  have hregime : ((n : ℝ) + 1 + ((n : ℝ) - 1) * ε) / (1 + τ_ψ + ε) ≤ ((n : ℝ) + 1) / (1 + τ_ψ) :=
    (annulusDim_regime_iff hn hψ_pos hε).mp hψ_hi.le
  have hann_eq : annulusDimFormula n τ_ψ ε =
      ((n : ℝ) + 1 + ((n : ℝ) - 1) * ε) / (1 + τ_ψ + ε) := by
    rw [annulusDimFormula_def, min_eq_right hregime]
  refine ⟨?_, ?_⟩
  · calc dimH (rateExactApproxSet n (fun q ↦ 1 - (q : ℝ) ^ (-ε)) (fun q ↦ (q : ℝ) ^ (-τ_ψ)))
        ≤ dimH (annulusApproxSet n (fun q ↦ (q : ℝ) ^ (-τ_ψ)) (fun q ↦ (q : ℝ) ^ (-ε))) :=
          dimH_mono (rateExactApproxSet_one_sub_subset_annulusApproxSet n _ _)
      _ = ENNReal.ofReal (annulusDimFormula n τ_ψ ε) := hdim_ann
      _ = ENNReal.ofReal (((n : ℝ) + 1 + ((n : ℝ) - 1) * ε) / (1 + τ_ψ + ε)) := by rw [hann_eq]
  · refine ENNReal.ofReal_lt_ofReal_iff (div_pos (by positivity) (by positivity)) |>.mpr ?_
    have hn_sub : 0 < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      linarith
    have hd1 : 0 < 1 + τ_ψ := by linarith
    have hd2 : 0 < 1 + τ_ψ + ε := by linarith
    rw [div_lt_div_iff₀ hd2 hd1]
    have hident : ((n : ℝ) + 1 + ((n : ℝ) - 1) * ε) * (1 + τ_ψ) -
        ((n : ℝ) + 1) * (1 + τ_ψ + ε) = (τ_ψ * ((n : ℝ) - 1) - 2) * ε := by ring
    have hlt_mul : τ_ψ * ((n : ℝ) - 1) < 2 := (lt_div_iff₀ hn_sub).mp hψ_hi
    have hneg : (τ_ψ * ((n : ℝ) - 1) - 2) * ε < 0 := mul_neg_of_neg_of_pos (by linarith) hε
    linarith

end Papers.arxiv_2502_09807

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

public import Papers.arxiv_2502_09807.ShiftedBalls

import Mathlib.Data.Nat.Nth

/-!
# Cassels's Scaling Lemma for Hyperrectangles and Weighted Wang–Wu Dimension Exponents

This module formalizes Lemma 3.2 (`\label{CI_product}`, `main.tex:419-474`) and the weighted
Wang--Wu dimension exponent of Theorems 3.3 and 3.4 (`\label{MTPRR}`, `main.tex:408-413`;
`\label{shifted mtprr}`, `main.tex:490-492`) of Mumtaz Hussain and Benjamin Ward,
*A note on limsup sets of annuli* (`arXiv:2502.09807`, *Mathematika*, DOI `10.1112/mtk.70023`):

- **Closed product hyperrectangles and regularity helpers** (`closedProdRect`).
- **Weighted Wang--Wu dimension exponent** (`weightedWangWuCandidate`, `weightedWangWuDim`) for
  arbitrary Ahlfors factor dimensions `δ : Fin d → ℝ`, together with specialization to unweighted
  `MeasureTheory.wangWuDim` (`weightedWangWuDim_one`), global candidate minimization
  (`weightedWangWuDim_le_candidate`), equality with the `{a_i + t_i}`-breakpoint minimum of
  `main.tex:410, 492` (`weightedWangWuDim_eq_inf_add`), and full-dimension characterization
  (`weightedWangWuDim_eq_sum_iff`).
- **Cassels's scaling lemma for hyperrectangles** (`measure_limsup_prodRect_eq`), proved on
  general product Ahlfors-regular probability spaces via coordinate-by-coordinate conditioning
  (`measurePreserving_piFinSuccAbove`), Tonelli's theorem, and 1-dimensional Cassels's ball
  scaling (`measure_limsup_ball_eq`).

## Main declarations

- `Papers.arxiv_2502_09807.closedProdRect`
- `Papers.arxiv_2502_09807.weightedWangWuCandidate`,
  `Papers.arxiv_2502_09807.weightedWangWuDim`,
  `Papers.arxiv_2502_09807.weightedWangWuDim_one`,
  `Papers.arxiv_2502_09807.weightedWangWuDim_eq_inf_add`
- `Papers.arxiv_2502_09807.measure_limsup_prodRect_eq`

## Source correspondence

- `main.tex` (`arXiv:2502.09807`, Subsection 3.1):
  - Theorem `\label{MTPRR}` (lines 408–413) & Theorem `\label{shifted mtprr}` (lines 490–492):
    `weightedWangWuCandidate`, `weightedWangWuDim`, `weightedWangWuDim_eq_inf_add`.
  - Lemma `\label{CI_product}` (lines 419–474): `measure_limsup_prodRect_eq`.

## Formalization Notes

- In Theorem `\label{MTPRR}` (`main.tex:408`) and Theorem `\label{shifted mtprr}` (`main.tex:490`),
  an unbound parameter `κ` is retained from Theorem 3.4 of Wang and Wu (*Math. Ann.* 381 (2021));
  under the full-measure hypothesis `μ(limsup R(x_i, r_i^a)) = μ(X)`, Proposition 3.1 of Wang and
  Wu sets `κ = 0`, formalized in `weightedWangWuCandidate`. At `κ = 0`, the minimum over
  `{a_i + t_i : 1 ≤ i ≤ n}` (`main.tex:410, 492`) coincides with Wang and Wu's `2n`-breakpoint
  minimum over `{a_i : 1 ≤ i ≤ n} ∪ {a_i + t_i : 1 ≤ i ≤ n}` (`weightedWangWuDim_eq_inf_add`).
-/

@[expose] public section

open Filter Finset Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2502_09807

/-! ### Closed Product Hyperrectangles and Weighted Wang–Wu Dimension Exponents -/

section WeightedWangWu

/-- Closed hyperrectangle `∏_{j=1}^n \overline{B}(x_j, r_j)` in the product space `∀ j, E j`. -/
def closedProdRect {n : ℕ} {E : Fin n → Type*} [∀ j, PseudoMetricSpace (E j)]
    (x : ∀ j, E j) (r : Fin n → ℝ) : Set (∀ j, E j) :=
  Set.univ.pi fun j ↦ Metric.closedBall (x j) (r j)

/-- Definitional unfolding of `Papers.arxiv_2502_09807.closedProdRect`. -/
theorem closedProdRect_def {n : ℕ} {E : Fin n → Type*} [∀ j, PseudoMetricSpace (E j)]
    (x : ∀ j, E j) (r : Fin n → ℝ) :
    closedProdRect x r = Set.univ.pi fun j ↦ Metric.closedBall (x j) (r j) := rfl

@[simp, grind =]
theorem mem_closedProdRect_iff {n : ℕ} {E : Fin n → Type*} [∀ j, PseudoMetricSpace (E j)]
    {x y : ∀ j, E j} {r : Fin n → ℝ} :
    y ∈ closedProdRect x r ↔ ∀ j, dist (y j) (x j) ≤ r j := by
  simp [closedProdRect_def]

/-- Openness of `prodRect x r` in the product topology. -/
theorem isOpen_prodRect {n : ℕ} {E : Fin n → Type*} [∀ j, PseudoMetricSpace (E j)]
    (x : ∀ j, E j) (r : Fin n → ℝ) : IsOpen (prodRect x r) := by
  rw [prodRect_def]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball

/-- Borel measurability of `closedProdRect x r`. -/
theorem measurableSet_closedProdRect {n : ℕ} {E : Fin n → Type*}
    [∀ j, PseudoMetricSpace (E j)] [∀ j, MeasurableSpace (E j)] [∀ j, OpensMeasurableSpace (E j)]
    (x : ∀ j, E j) (r : Fin n → ℝ) : MeasurableSet (closedProdRect x r) := by
  rw [closedProdRect_def]
  exact MeasurableSet.univ_pi fun _ ↦ Metric.isClosed_closedBall.measurableSet

/-- Inclusion `prodRect x r ⊆ closedProdRect x r`. -/
theorem prodRect_subset_closedProdRect {n : ℕ} {E : Fin n → Type*} [∀ j, PseudoMetricSpace (E j)]
    (x : ∀ j, E j) (r : Fin n → ℝ) : prodRect x r ⊆ closedProdRect x r := fun _ hy ↦
  mem_closedProdRect_iff.mpr fun j ↦ (mem_prodRect_iff.mp hy j).le

/-- Candidate exponent in the weighted Wang--Wu rectangle-to-rectangle mass transference principle
(`main.tex:408, 490` with `κ = 0`) for Ahlfors factor exponents `δ : Fin d → ℝ`, side-length
exponents `a : Fin d → ℝ`, shrinking increments `t : Fin d → ℝ`, and scale exponent `A : ℝ`. -/
noncomputable def weightedWangWuCandidate {d : ℕ} (δ a t : Fin d → ℝ) (A : ℝ) : ℝ :=
  (∑ j ∈ Finset.univ.filter fun j ↦ A ≤ a j, δ j) +
    (∑ j ∈ (Finset.univ.filter fun j ↦ a j + t j ≤ A) \
      (Finset.univ.filter fun j ↦ A ≤ a j), δ j) +
    ((∑ j ∈ Finset.univ \ ((Finset.univ.filter fun j ↦ A ≤ a j) ∪
        ((Finset.univ.filter fun j ↦ a j + t j ≤ A) \
          (Finset.univ.filter fun j ↦ A ≤ a j))), a j * δ j) -
      (∑ j ∈ (Finset.univ.filter fun j ↦ a j + t j ≤ A) \
        (Finset.univ.filter fun j ↦ A ≤ a j), t j * δ j)) / A

/-- Definitional unfolding of `Papers.arxiv_2502_09807.weightedWangWuCandidate`. -/
theorem weightedWangWuCandidate_def {d : ℕ} (δ a t : Fin d → ℝ) (A : ℝ) :
    weightedWangWuCandidate δ a t A =
      (∑ j ∈ Finset.univ.filter fun j ↦ A ≤ a j, δ j) +
        (∑ j ∈ (Finset.univ.filter fun j ↦ a j + t j ≤ A) \
          (Finset.univ.filter fun j ↦ A ≤ a j), δ j) +
        ((∑ j ∈ Finset.univ \ ((Finset.univ.filter fun j ↦ A ≤ a j) ∪
            ((Finset.univ.filter fun j ↦ a j + t j ≤ A) \
              (Finset.univ.filter fun j ↦ A ≤ a j))), a j * δ j) -
          (∑ j ∈ (Finset.univ.filter fun j ↦ a j + t j ≤ A) \
            (Finset.univ.filter fun j ↦ A ≤ a j), t j * δ j)) / A := rfl

@[simp, grind =]
theorem weightedWangWuCandidate_zero_dim (δ a t : Fin 0 → ℝ) (A : ℝ) :
    weightedWangWuCandidate δ a t A = 0 := by
  simp [weightedWangWuCandidate_def]

@[simp]
theorem weightedWangWuCandidate_one {d : ℕ} (a t : Fin d → ℝ) (A : ℝ) :
    weightedWangWuCandidate (fun _ ↦ 1) a t A = MeasureTheory.wangWuCandidate a t A := by
  simp [weightedWangWuCandidate_def, MeasureTheory.wangWuCandidate_def]

/-- Exact piecewise-linear formula for `weightedWangWuCandidate`: for `0 < A` and `0 ≤ t j`,
each coordinate `j` contributes `δ j * min 1 (max (a j / A) (1 - t j / A))`. -/
theorem weightedWangWuCandidate_eq_sum_min_max {d : ℕ} {δ a t : Fin d → ℝ} {A : ℝ}
    (hA : 0 < A) (ht : ∀ j, 0 ≤ t j) :
    weightedWangWuCandidate δ a t A =
      ∑ j : Fin d, δ j * min 1 (max (a j / A) (1 - t j / A)) := by
  rw [weightedWangWuCandidate_def]
  set K₁ := Finset.univ.filter fun j ↦ A ≤ a j
  set K₂ := (Finset.univ.filter fun j ↦ a j + t j ≤ A) \ K₁
  set K₃ := Finset.univ \ (K₁ ∪ K₂)
  have ht1 : ∀ j ∈ K₁, δ j * min 1 (max (a j / A) (1 - t j / A)) = δ j := fun j hj ↦ by
    rw [min_eq_left (((one_le_div hA).mpr (Finset.mem_filter.mp hj).2).trans (le_max_left _ _)),
      mul_one]
  have ht2 : ∀ j ∈ K₂,
      δ j * min 1 (max (a j / A) (1 - t j / A)) = δ j - t j * δ j / A := fun j hj ↦ by
    have h := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
    rw [max_eq_right (by rw [le_sub_iff_add_le, ← add_div, div_le_one hA]; exact h),
      min_eq_right (sub_le_self 1 (div_nonneg (ht j) hA.le))]
    ring
  have ht3 : ∀ j ∈ K₃,
      δ j * min 1 (max (a j / A) (1 - t j / A)) = a j * δ j / A := fun j hj ↦ by
    have hnot := (Finset.mem_sdiff.mp hj).2
    have h1 : ¬ A ≤ a j := fun h ↦
      hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
    have h2 : ¬ a j + t j ≤ A := fun h ↦ hnot (Finset.mem_union_right _
      (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩,
        fun h' ↦ h1 (Finset.mem_filter.mp h').2⟩))
    rw [max_eq_left (by
        rw [sub_le_iff_le_add, ← add_div, one_le_div hA]; exact (not_le.mp h2).le),
      min_eq_right ((div_lt_one hA).mpr (not_le.mp h1)).le]
    ring
  rw [← Finset.union_sdiff_of_subset (Finset.subset_univ (K₁ ∪ K₂)),
    Finset.sum_union Finset.disjoint_sdiff, Finset.sum_union Finset.disjoint_sdiff,
    Finset.sum_congr rfl ht1, Finset.sum_congr rfl ht2, Finset.sum_congr rfl ht3]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div]
  ring

/-- The **weighted Wang--Wu rectangle-to-rectangle dimension exponent**
`weightedWangWuDim δ a t`: `0` when `d = 0`, and otherwise the minimum of
`weightedWangWuCandidate δ a t A` over all breakpoint scales `A ∈ {a i | i} ∪ {a i + t i | i}`. -/
noncomputable def weightedWangWuDim {d : ℕ} (δ a t : Fin d → ℝ) : ℝ :=
  if hd : d = 0 then 0
  else
    let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
    ((Finset.univ.image a) ∪ (Finset.univ.image fun i ↦ a i + t i)).inf'
      (Finset.Nonempty.mono Finset.subset_union_left (Finset.univ_nonempty.image a))
      (weightedWangWuCandidate δ a t)

/-- Definitional unfolding of `Papers.arxiv_2502_09807.weightedWangWuDim`. -/
theorem weightedWangWuDim_def {d : ℕ} (δ a t : Fin d → ℝ) :
    weightedWangWuDim δ a t =
      if hd : d = 0 then 0
      else
        let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
        ((Finset.univ.image a) ∪ (Finset.univ.image fun i ↦ a i + t i)).inf'
          (Finset.Nonempty.mono Finset.subset_union_left (Finset.univ_nonempty.image a))
          (weightedWangWuCandidate δ a t) := rfl

@[simp, grind =]
theorem weightedWangWuDim_zero_dim (δ a t : Fin 0 → ℝ) :
    weightedWangWuDim δ a t = 0 := by
  simp [weightedWangWuDim_def]

/-- For unit Ahlfors exponents `δ = 1`, `weightedWangWuDim` coincides with
`MeasureTheory.wangWuDim`. -/
@[simp]
theorem weightedWangWuDim_one {d : ℕ} (a t : Fin d → ℝ) :
    weightedWangWuDim (fun _ ↦ 1) a t = MeasureTheory.wangWuDim a t := by
  by_cases hd : d = 0
  · subst hd; simp
  · simp only [weightedWangWuDim_def, MeasureTheory.wangWuDim_def, hd, ↓reduceDIte]
    congr 1
    funext x
    exact weightedWangWuCandidate_one a t x

/-- Upper bound `weightedWangWuDim δ a t ≤ weightedWangWuCandidate δ a t (a i)`. -/
theorem weightedWangWuDim_le_candidate_apply {d : ℕ} (δ a t : Fin d → ℝ) (i : Fin d) :
    weightedWangWuDim δ a t ≤ weightedWangWuCandidate δ a t (a i) := by
  have hd : d ≠ 0 := (Fin.pos_iff_nonempty.mpr ⟨i⟩).ne'
  simp only [weightedWangWuDim_def, hd, ↓reduceDIte]
  exact Finset.inf'_le _ (Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ i)))

/-- Upper bound `weightedWangWuDim δ a t ≤ weightedWangWuCandidate δ a t (a i + t i)`. -/
theorem weightedWangWuDim_le_candidate_add_apply {d : ℕ} (δ a t : Fin d → ℝ) (i : Fin d) :
    weightedWangWuDim δ a t ≤ weightedWangWuCandidate δ a t (a i + t i) := by
  have hd : d ≠ 0 := (Fin.pos_iff_nonempty.mpr ⟨i⟩).ne'
  simp only [weightedWangWuDim_def, hd, ↓reduceDIte]
  exact Finset.inf'_le _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun j ↦ a j + t j) (Finset.mem_univ i)))

/-- Positivity and ambient-dimension upper bound: for `1 ≤ d`, `0 < δ j`, `0 < a j`, and `0 ≤ t j`,
`0 < weightedWangWuDim δ a t ∧ weightedWangWuDim δ a t ≤ ∑ j : Fin d, δ j`. -/
theorem weightedWangWuDim_pos_and_le_sum {d : ℕ} (hd : 1 ≤ d) {δ a t : Fin d → ℝ}
    (hδ : ∀ j, 0 < δ j) (ha : ∀ j, 0 < a j) (ht : ∀ j, 0 ≤ t j) :
    0 < weightedWangWuDim δ a t ∧ weightedWangWuDim δ a t ≤ ∑ j : Fin d, δ j := by
  have hd0 : d ≠ 0 := by omega
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  refine ⟨?_, ?_⟩
  · simp only [weightedWangWuDim_def, hd0, ↓reduceDIte, Finset.lt_inf'_iff]; intro A hA
    have hA_pos : 0 < A := by
      rcases Finset.mem_union.mp hA with h | h <;> rcases Finset.mem_image.mp h with ⟨j, -, rfl⟩
      · exact ha j
      · linarith [ha j, ht j]
    rw [weightedWangWuCandidate_eq_sum_min_max hA_pos ht]
    exact Finset.sum_pos (fun j _ ↦ mul_pos (hδ j)
      (lt_min one_pos ((div_pos (ha j) hA_pos).trans_le (le_max_left _ _)))) Finset.univ_nonempty
  · obtain ⟨i₀⟩ := ‹Nonempty (Fin d)›
    refine (weightedWangWuDim_le_candidate_apply δ a t i₀).trans ?_
    rw [weightedWangWuCandidate_eq_sum_min_max (ha i₀) ht]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (hδ j).le (min_le_left _ _)

/-- **Equivalence with `{a_i + t_i}` breakpoints (`main.tex:410, 492`)**: for `1 ≤ d`, `0 ≤ δ j`,
`0 < a j`, and `0 ≤ t j`, the minimum of `weightedWangWuCandidate δ a t` over all `2d` breakpoints
`{a_i} ∪ {a_i + t_i}` equals its minimum over the `d` upper breakpoints `{a_i + t_i}`, because in
`u = A⁻¹` each coordinate term `δ_j * min 1 (max (a_j u) (1 - t_j u))` is concave on every
interval free of `{(a_i + t_i)⁻¹}`. -/
theorem weightedWangWuDim_eq_inf_add {d : ℕ} (hd : 1 ≤ d) {δ a t : Fin d → ℝ}
    (hδ : ∀ j, 0 ≤ δ j) (ha : ∀ j, 0 < a j) (ht : ∀ j, 0 ≤ t j) :
    let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    weightedWangWuDim δ a t =
      (Finset.univ.image fun i ↦ a i + t i).inf'
        (Finset.univ_nonempty.image fun i ↦ a i + t i) (weightedWangWuCandidate δ a t) := by
  intro _
  have hd0 : d ≠ 0 := by omega
  let B_up : Finset ℝ := Finset.univ.image fun i ↦ a i + t i
  have hB_up_ne : B_up.Nonempty := Finset.univ_nonempty.image _
  have hB_up_pos : ∀ x ∈ B_up, 0 < x := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨j, -, rfl⟩; linarith [ha j, ht j]
  simp only [weightedWangWuDim_def, hd0, ↓reduceDIte]
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff]
    exact fun x hx ↦ Finset.inf'_le _ (Finset.subset_union_right hx)
  rw [Finset.le_inf'_iff]
  intro A hA_mem
  rcases Finset.mem_union.mp hA_mem with hA_low | hA_up
  · rcases Finset.mem_image.mp hA_low with ⟨k, -, rfl⟩
    let g : ℝ → ℝ := fun u ↦ ∑ j : Fin d, δ j * min 1 (max (a j * u) (1 - t j * u))
    have hg_eq : ∀ x > 0, weightedWangWuCandidate δ a t x = g x⁻¹ := fun x hx ↦ by
      rw [weightedWangWuCandidate_eq_sum_min_max hx ht]; simp only [g, div_eq_mul_inv]
    let U : Finset ℝ := B_up.image Inv.inv
    have hU_ne : U.Nonempty := hB_up_ne.image _
    suffices hgoal : ∃ x ∈ B_up, g x⁻¹ ≤ g (a k)⁻¹ by
      obtain ⟨x, hxB, hle⟩ := hgoal
      exact (Finset.inf'_le _ hxB).trans
        ((hg_eq x (hB_up_pos x hxB)).trans_le (hle.trans_eq (hg_eq (a k) (ha k)).symm))
    set u₀ : ℝ := (a k)⁻¹
    have hu₀_pos : 0 < u₀ := inv_pos.mpr (ha k)
    by_cases hmem : u₀ ∈ U
    · rcases Finset.mem_image.mp hmem with ⟨x, hxB, hx_eq⟩; exact ⟨x, hxB, by rw [hx_eq]⟩
    let U_lo := U.filter (· < u₀)
    let U_hi := U.filter (u₀ < ·)
    by_cases hhi_ne : U_hi.Nonempty
    · let β := U_hi.min' hhi_ne
      have hβU : β ∈ U := (Finset.mem_filter.mp (Finset.min'_mem U_hi hhi_ne)).1
      have hβ_gt : u₀ < β := (Finset.mem_filter.mp (Finset.min'_mem U_hi hhi_ne)).2
      by_cases hlo_ne : U_lo.Nonempty
      · let α := U_lo.max' hlo_ne
        have hαU : α ∈ U := (Finset.mem_filter.mp (Finset.max'_mem U_lo hlo_ne)).1
        have hα_lt : α < u₀ := (Finset.mem_filter.mp (Finset.max'_mem U_lo hlo_ne)).2
        let θ : ℝ := (u₀ - α) / (β - α)
        have hβα : 0 < β - α := by linarith
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hβα.le
        have hθ1 : 0 ≤ 1 - θ := by
          rw [sub_nonneg, div_le_one hβα]; linarith
        have hu₀_comb : u₀ = (1 - θ) * α + θ * β := by
          dsimp only [θ]; field_simp [hβα.ne']; ring
        have hconc : ∀ j : Fin d,
            (1 - θ) * min 1 (max (a j * α) (1 - t j * α)) +
              θ * min 1 (max (a j * β) (1 - t j * β)) ≤
              min 1 (max (a j * u₀) (1 - t j * u₀)) := fun j ↦ by
          have hjU : (a j + t j)⁻¹ ∈ U :=
            Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
          have hat_pos : 0 < a j + t j := by linarith [ha j, ht j]
          rcases lt_or_gt_of_ne (show (a j + t j)⁻¹ ≠ u₀ from fun h ↦ hmem (h ▸ hjU)) with
            hlt | hgt
          · have hle_α : (a j + t j)⁻¹ ≤ α :=
              Finset.le_max' U_lo _ (Finset.mem_filter.mpr ⟨hjU, hlt⟩)
            have h1_α : 1 ≤ (a j + t j) * α := (inv_le_iff_one_le_mul₀' hat_pos).mp hle_α
            have h1_u₀ : 1 ≤ (a j + t j) * u₀ :=
              h1_α.trans (mul_le_mul_of_nonneg_left hα_lt.le hat_pos.le)
            have h1_β : 1 ≤ (a j + t j) * β :=
              h1_u₀.trans (mul_le_mul_of_nonneg_left hβ_gt.le hat_pos.le)
            rw [max_eq_left (by linarith : 1 - t j * α ≤ a j * α),
              max_eq_left (by linarith : 1 - t j * β ≤ a j * β),
              max_eq_left (by linarith : 1 - t j * u₀ ≤ a j * u₀)]
            exact le_min (by nlinarith [min_le_left 1 (a j * α), min_le_left 1 (a j * β)])
              (by rw [hu₀_comb]; nlinarith [min_le_right 1 (a j * α), min_le_right 1 (a j * β)])
          · have hβ_le : β ≤ (a j + t j)⁻¹ :=
              Finset.min'_le U_hi _ (Finset.mem_filter.mpr ⟨hjU, hgt⟩)
            have h1_β : (a j + t j) * β ≤ 1 := by
              simpa [mul_inv_cancel₀ hat_pos.ne'] using
                mul_le_mul_of_nonneg_left hβ_le hat_pos.le
            have h1_u₀ : (a j + t j) * u₀ ≤ 1 :=
              (mul_le_mul_of_nonneg_left hβ_gt.le hat_pos.le).trans h1_β
            have h1_α : (a j + t j) * α ≤ 1 :=
              (mul_le_mul_of_nonneg_left hα_lt.le hat_pos.le).trans h1_u₀
            rw [max_eq_right (by linarith : a j * α ≤ 1 - t j * α),
              max_eq_right (by linarith : a j * β ≤ 1 - t j * β),
              max_eq_right (by linarith : a j * u₀ ≤ 1 - t j * u₀)]
            exact le_min (by nlinarith [min_le_left 1 (1 - t j * α), min_le_left 1 (1 - t j * β)])
              (by rw [hu₀_comb]; nlinarith [min_le_right 1 (1 - t j * α),
                min_le_right 1 (1 - t j * β)])
        have hg_conc : (1 - θ) * g α + θ * g β ≤ g u₀ := by
          simp only [g, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hjc := mul_le_mul_of_nonneg_left (hconc j) (hδ j)
          linarith
        have hmin_end : min (g α) (g β) ≤ g u₀ := by
          rcases le_total (g α) (g β) with hle | hle
          · rw [min_eq_left hle]; nlinarith
          · rw [min_eq_right hle]; nlinarith
        rcases min_cases (g α) (g β) with ⟨hmin, -⟩ | ⟨hmin, -⟩ <;>
          [rcases Finset.mem_image.mp hαU with ⟨x, hxB, hx_eq⟩;
           rcases Finset.mem_image.mp hβU with ⟨x, hxB, hx_eq⟩] <;>
          exact ⟨x, hxB, by rw [hx_eq, ← hmin]; exact hmin_end⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hlo_ne
        rcases Finset.mem_image.mp hβU with ⟨x, hxB, hx_eq⟩
        refine ⟨x, hxB, ?_⟩
        rw [hx_eq]
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hδ j)
        have hjU : (a j + t j)⁻¹ ∈ U :=
          Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        have hat_pos : 0 < a j + t j := by linarith [ha j, ht j]
        have hβ_le : β ≤ (a j + t j)⁻¹ := by
          refine Finset.min'_le U_hi _ (Finset.mem_filter.mpr ⟨hjU, ?_⟩)
          by_contra hnot; push Not at hnot
          have hlt : (a j + t j)⁻¹ < u₀ := lt_of_le_of_ne hnot (fun h ↦ hmem (h ▸ hjU))
          have hm : (a j + t j)⁻¹ ∈ U_lo := Finset.mem_filter.mpr ⟨hjU, hlt⟩
          exact Finset.notMem_empty _ (hlo_ne ▸ hm)
        have h1_β : (a j + t j) * β ≤ 1 := by
          simpa [mul_inv_cancel₀ hat_pos.ne'] using mul_le_mul_of_nonneg_left hβ_le hat_pos.le
        have h1_u₀ : (a j + t j) * u₀ ≤ 1 :=
          (mul_le_mul_of_nonneg_left hβ_gt.le hat_pos.le).trans h1_β
        have hβ_pos : 0 < β := hu₀_pos.trans hβ_gt
        rw [max_eq_right (by linarith : a j * β ≤ 1 - t j * β),
          max_eq_right (by linarith : a j * u₀ ≤ 1 - t j * u₀),
          min_eq_right (by nlinarith [ht j] : 1 - t j * β ≤ 1),
          min_eq_right (by nlinarith [ht j] : 1 - t j * u₀ ≤ 1)]
        nlinarith [ht j]
    · rw [Finset.not_nonempty_iff_eq_empty] at hhi_ne
      let α := U.max' hU_ne
      have hαU : α ∈ U := Finset.max'_mem U hU_ne
      have hα_lt : α < u₀ := by
        by_contra hnot; push Not at hnot
        have hgt : u₀ < α := lt_of_le_of_ne hnot (fun h ↦ hmem (h ▸ hαU))
        have hm : α ∈ U_hi := Finset.mem_filter.mpr ⟨hαU, hgt⟩
        exact Finset.notMem_empty _ (hhi_ne ▸ hm)
      rcases Finset.mem_image.mp hαU with ⟨x, hxB, hx_eq⟩
      refine ⟨x, hxB, ?_⟩
      rw [hx_eq]
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hδ j)
      have hjU : (a j + t j)⁻¹ ∈ U :=
        Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      have hat_pos : 0 < a j + t j := by linarith [ha j, ht j]
      have hle_α : (a j + t j)⁻¹ ≤ α := Finset.le_max' U _ hjU
      have h1_α : 1 ≤ (a j + t j) * α := (inv_le_iff_one_le_mul₀' hat_pos).mp hle_α
      have h1_u₀ : 1 ≤ (a j + t j) * u₀ :=
        h1_α.trans (mul_le_mul_of_nonneg_left hα_lt.le hat_pos.le)
      rw [max_eq_left (by linarith : 1 - t j * α ≤ a j * α),
        max_eq_left (by linarith : 1 - t j * u₀ ≤ a j * u₀)]
      exact min_le_min_left 1 (mul_le_mul_of_nonneg_left hα_lt.le (ha j).le)
  · exact Finset.inf'_le _ hA_up

/-- Global breakpoint minimization: for `0 ≤ δ j`, `0 < a j`, `0 ≤ t j`, and `0 < A`,
`weightedWangWuDim δ a t ≤ weightedWangWuCandidate δ a t A`. -/
theorem weightedWangWuDim_le_candidate {d : ℕ} {δ a t : Fin d → ℝ}
    (hδ : ∀ j, 0 ≤ δ j) (ha : ∀ j, 0 < a j) (ht : ∀ j, 0 ≤ t j) {A : ℝ} (hA : 0 < A) :
    weightedWangWuDim δ a t ≤ weightedWangWuCandidate δ a t A := by
  by_cases hd : d = 0
  · subst hd; simp
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd1
  let B : Finset ℝ := (Finset.univ.image a) ∪ (Finset.univ.image fun i ↦ a i + t i)
  have hB_ne : B.Nonempty :=
    Finset.Nonempty.mono Finset.subset_union_left (Finset.univ_nonempty.image a)
  have hB_pos : ∀ x ∈ B, 0 < x := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with h | h <;> rcases Finset.mem_image.mp h with ⟨j, -, rfl⟩
    · exact ha j
    · linarith [ha j, ht j]
  rw [show weightedWangWuDim δ a t = B.inf' hB_ne (weightedWangWuCandidate δ a t) by
    simp only [weightedWangWuDim_def, hd, ↓reduceDIte]; rfl]
  let g : ℝ → ℝ := fun u ↦ ∑ j : Fin d, δ j * min 1 (max (a j * u) (1 - t j * u))
  have hg_eq : ∀ x > 0, weightedWangWuCandidate δ a t x = g x⁻¹ := fun x hx ↦ by
    rw [weightedWangWuCandidate_eq_sum_min_max hx ht]; simp only [g, div_eq_mul_inv]
  let U : Finset ℝ := B.image Inv.inv
  have hU_pos : ∀ u ∈ U, 0 < u := fun u hu ↦ by
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩; exact inv_pos.mpr (hB_pos x hx)
  suffices hgoal : ∃ x ∈ B, g x⁻¹ ≤ g A⁻¹ by
    obtain ⟨x, hxB, hle⟩ := hgoal
    exact (Finset.inf'_le _ hxB).trans
      ((hg_eq x (hB_pos x hxB)).trans_le (hle.trans_eq (hg_eq A hA).symm))
  by_cases hmem : A⁻¹ ∈ U
  · rcases Finset.mem_image.mp hmem with ⟨x, hxB, hx_eq⟩; exact ⟨x, hxB, by rw [hx_eq]⟩
  set u₀ : ℝ := A⁻¹; have hu₀_pos : 0 < u₀ := inv_pos.mpr hA
  let U_lo := U.filter (· < u₀); let U_hi := U.filter (u₀ < ·)
  by_cases hhi_ne : U_hi.Nonempty
  · let β := U_hi.min' hhi_ne
    have hβU : β ∈ U := (Finset.mem_filter.mp (Finset.min'_mem U_hi hhi_ne)).1
    have hβ_gt : u₀ < β := (Finset.mem_filter.mp (Finset.min'_mem U_hi hhi_ne)).2
    by_cases hlo_ne : U_lo.Nonempty
    · let α := U_lo.max' hlo_ne
      have hαU : α ∈ U := (Finset.mem_filter.mp (Finset.max'_mem U_lo hlo_ne)).1
      have hα_lt : α < u₀ := (Finset.mem_filter.mp (Finset.max'_mem U_lo hlo_ne)).2
      have hα_pos : 0 < α := hU_pos α hαU
      have hsign : ∀ c ∈ B,
          (∀ u ∈ Set.Icc α β, c * u ≤ 1) ∨ (∀ u ∈ Set.Icc α β, 1 ≤ c * u) := fun c hc ↦ by
        have hcU : c⁻¹ ∈ U := Finset.mem_image_of_mem _ hc
        rcases lt_or_gt_of_ne (show c⁻¹ ≠ u₀ from fun h ↦ hmem (h ▸ hcU)) with hlt | hgt
        · right; intro u hu
          have hle := Finset.le_max' U_lo _ (Finset.mem_filter.mpr ⟨hcU, hlt⟩)
          exact (inv_le_iff_one_le_mul₀' (hB_pos c hc)).mp (hle.trans hu.1)
        · left; intro u hu
          have hle := Finset.min'_le U_hi _ (Finset.mem_filter.mpr ⟨hcU, hgt⟩)
          simpa [mul_inv_cancel₀ (hB_pos c hc).ne'] using
            mul_le_mul_of_nonneg_left (hu.2.trans hle) (hB_pos c hc).le
      have haff : ∀ j : Fin d, ∃ m c : ℝ, ∀ u ∈ Set.Icc α β,
          δ j * min 1 (max (a j * u) (1 - t j * u)) = m * u + c := fun j ↦ by
        have hjB : a j ∈ B :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have hjtB : a j + t j ∈ B :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        rcases hsign _ hjB with ha_le | ha_ge
        · rcases hsign _ hjtB with hat_le | hat_ge
          · exact ⟨-(δ j * t j), δ j, fun u hu ↦ by
              rw [max_eq_right (by linarith [hat_le u hu]),
                min_eq_right (by nlinarith [ht j, hα_pos, hu.1])]; ring⟩
          · exact ⟨δ j * a j, 0, fun u hu ↦ by
              rw [max_eq_left (by linarith [hat_ge u hu]), min_eq_right (ha_le u hu)]; ring⟩
        · exact ⟨0, δ j, fun u hu ↦ by
            rw [min_eq_left ((ha_ge u hu).trans (le_max_left _ _))]; ring⟩
      choose m c hmc using haff
      have hg_aff : ∀ u ∈ Set.Icc α β, g u = (∑ j, m j) * u + ∑ j, c j := fun u hu ↦ by
        simp only [g, hmc _ u hu, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hmin_end : min (g α) (g β) ≤ g u₀ := by
        rw [hg_aff α ⟨le_rfl, (hα_lt.trans hβ_gt).le⟩,
          hg_aff β ⟨(hα_lt.trans hβ_gt).le, le_rfl⟩, hg_aff u₀ ⟨hα_lt.le, hβ_gt.le⟩]
        rcases le_total (∑ j, m j) 0 with _ | _ <;>
          [exact (min_le_right _ _).trans (by nlinarith);
           exact (min_le_left _ _).trans (by nlinarith)]
      rcases min_cases (g α) (g β) with ⟨hmin, -⟩ | ⟨hmin, -⟩ <;>
        [rcases Finset.mem_image.mp hαU with ⟨x, hxB, hx_eq⟩;
         rcases Finset.mem_image.mp hβU with ⟨x, hxB, hx_eq⟩] <;>
        exact ⟨x, hxB, by rw [hx_eq, ← hmin]; exact hmin_end⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hlo_ne
      have h_le_all : ∀ x ∈ B, β ≤ x⁻¹ := fun x hx ↦ by
        by_contra h; push Not at h
        rcases eq_or_ne x⁻¹ u₀ with heq | hne
        · exact hmem (heq ▸ Finset.mem_image_of_mem _ hx)
        · exact Finset.notMem_empty x⁻¹ (hlo_ne ▸ Finset.mem_filter.mpr
            ⟨Finset.mem_image_of_mem _ hx, lt_of_le_of_ne (not_lt.mp fun hgt ↦
              h.not_ge (Finset.min'_le U_hi _ (Finset.mem_filter.mpr
                ⟨Finset.mem_image_of_mem _ hx, hgt⟩))) hne⟩)
      have hg_small : ∀ u : ℝ, 0 < u → u ≤ β →
          g u = (∑ j, δ j) - (∑ j, δ j * t j) * u := fun u hu hle ↦ by
        have hterm : ∀ j, δ j * min 1 (max (a j * u) (1 - t j * u)) =
            δ j - (δ j * t j) * u := fun j ↦ by
          have hat_pos : 0 < a j + t j := by linarith [ha j, ht j]
          have hmul := mul_le_mul_of_nonneg_left (hle.trans (h_le_all _
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))) hat_pos.le
          rw [mul_inv_cancel₀ hat_pos.ne'] at hmul
          rw [max_eq_right (by linarith), min_eq_right (by nlinarith [ht j, hu])]; ring
        simp only [g, hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rcases Finset.mem_image.mp hβU with ⟨x, hxB, hx_eq⟩
      refine ⟨x, hxB, ?_⟩
      rw [hx_eq, hg_small β (hU_pos β hβU) le_rfl, hg_small u₀ hu₀_pos hβ_gt.le]
      nlinarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ mul_nonneg (hδ j) (ht j)]
  · rw [Finset.not_nonempty_iff_eq_empty] at hhi_ne
    have h_le_u₀ : ∀ x ∈ B, x⁻¹ ≤ u₀ := fun x hx ↦ by
      by_contra h; push Not at h
      exact Finset.notMem_empty x⁻¹
        (hhi_ne ▸ Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hx, h⟩)
    obtain ⟨j₀⟩ := ‹Nonempty (Fin d)›
    refine ⟨a j₀, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j₀)), ?_⟩
    have hga : g (a j₀)⁻¹ ≤ ∑ j, δ j :=
      Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (hδ j) (min_le_left _ _)
    have hgu₀ : g u₀ = ∑ j, δ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hjB : a j ∈ B :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      rw [min_eq_left
        (((inv_le_iff_one_le_mul₀' (ha j)).mp (h_le_u₀ _ hjB)).trans (le_max_left _ _)), mul_one]
    linarith

/-- Equality `weightedWangWuDim δ a t = ∑ j, δ j` holds (for `0 < δ j`, `0 < a j`, and `0 ≤ t j`)
if and only if `t j = 0` for every coordinate `j`. -/
theorem weightedWangWuDim_eq_sum_iff {d : ℕ} {δ a t : Fin d → ℝ}
    (hδ : ∀ j, 0 < δ j) (ha : ∀ j, 0 < a j) (ht : ∀ j, 0 ≤ t j) :
    weightedWangWuDim δ a t = ∑ j : Fin d, δ j ↔ ∀ j, t j = 0 := by
  by_cases hd : d = 0
  · subst hd; simp
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd1
  constructor
  · intro heq j
    let A_max : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ a i + t i)
    have hA_pos : 0 < A_max :=
      (by linarith [ha j, ht j] : 0 < a j + t j).trans_le
        (Finset.le_sup' (fun i ↦ a i + t i) (Finset.mem_univ j))
    have hcand : weightedWangWuCandidate δ a t A_max =
        (∑ i : Fin d, δ i) - (∑ i : Fin d, δ i * t i) / A_max := by
      rw [weightedWangWuCandidate_eq_sum_min_max hA_pos ht]
      have hterm : ∀ i : Fin d,
          δ i * min 1 (max (a i / A_max) (1 - t i / A_max)) = δ i - δ i * t i / A_max :=
        fun i ↦ by
          rw [max_eq_right (by rw [le_sub_iff_add_le, ← add_div, div_le_one hA_pos]
                               exact Finset.le_sup' (fun k ↦ a k + t k) (Finset.mem_univ i)),
            min_eq_right (sub_le_self 1 (div_nonneg (ht i) hA_pos.le))]
          ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div]
    have hle := weightedWangWuDim_le_candidate (fun i ↦ (hδ i).le) ha ht hA_pos
    rw [heq, hcand] at hle
    have hsum_le : ∑ i : Fin d, δ i * t i ≤ 0 := by
      have hdiv : (∑ i : Fin d, δ i * t i) / A_max ≤ 0 := by linarith
      exact ((div_le_iff₀ hA_pos).mp hdiv).trans_eq (zero_mul A_max)
    have hjt_le : δ j * t j ≤ 0 :=
      (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hδ i).le (ht i)) (Finset.mem_univ j)).trans
        hsum_le
    exact le_antisymm (nonpos_of_mul_nonpos_right hjt_le (hδ j)) (ht j)
  · intro ht0
    refine le_antisymm (weightedWangWuDim_pos_and_le_sum hd1 hδ ha ht).2 ?_
    simp only [weightedWangWuDim_def, hd, ↓reduceDIte, Finset.le_inf'_iff]
    intro A hA
    have hA_pos : 0 < A := by
      rcases Finset.mem_union.mp hA with h | h <;> rcases Finset.mem_image.mp h with ⟨i, -, rfl⟩
      · exact ha i
      · linarith [ha i, ht i]
    rw [weightedWangWuCandidate_eq_sum_min_max hA_pos ht]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [ht0 j, zero_div, sub_zero, min_eq_left (le_max_right _ _), mul_one]

end WeightedWangWu

/-! ### Lemma 3.2: Cassels's Scaling Lemma for Hyperrectangles -/

section CasselsProduct

private lemma prodMeasure_coord_replace_eq {m : ℕ} (k : Fin (m + 1))
    {E : Fin (m + 1) → Type*} [∀ j, MetricSpace (E j)] [∀ j, SeparableSpace (E j)]
    [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} {δ : Fin (m + 1) → ℝ}
    (hX : ∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j))
    {x : ℕ → ∀ j, E j} (hx : ∀ i, x i ∈ prodSet X)
    {r_k : ℕ → ℝ} (hr_k : ∀ i, 0 < r_k i) (hr_k_tend : Filter.Tendsto r_k Filter.atTop (𝓝 0))
    {U_k : ℕ → Set (E k)} (hU_meas : ∀ i, MeasurableSet (U_k i))
    (hU_sub : ∀ i, U_k i ⊆ Metric.ball (x i k) (r_k i))
    {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hU_le : ∀ i, ENNReal.ofReal c₂ * (μ k) (Metric.ball (x i k) (r_k i)) ≤ (μ k) (U_k i))
    {V : ℕ → ∀ j, Set (E j)} (hV_meas : ∀ i j, MeasurableSet (V i j)) :
    (prodMeasure μ) (Filter.limsup
        (fun i ↦ Set.univ.pi (Function.update (V i) k (Metric.ball (x i k) (r_k i))))
        Filter.atTop) =
      (prodMeasure μ) (Filter.limsup
        (fun i ↦ Set.univ.pi (Function.update (V i) k (U_k i))) Filter.atTop) := by
  have : ∀ j, IsProbabilityMeasure (μ j) := fun j ↦ (hX j).isProbabilityMeasure
  let e := MeasurableEquiv.piFinSuccAbove E k
  let μ_rest : Measure (∀ j : Fin m, E (k.succAbove j)) :=
    Measure.pi fun j ↦ μ (k.succAbove j)
  have hmp : MeasurePreserving e (prodMeasure μ) ((μ k).prod μ_rest) := by
    rw [prodMeasure_def]
    exact MeasureTheory.measurePreserving_piFinSuccAbove μ k
  let A_big : ℕ → Set (∀ j, E j) := fun i ↦
    Set.univ.pi (Function.update (V i) k (Metric.ball (x i k) (r_k i)))
  let A_small : ℕ → Set (∀ j, E j) := fun i ↦
    Set.univ.pi (Function.update (V i) k (U_k i))
  have hAbig_meas : MeasurableSet (Filter.limsup A_big Filter.atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    refine MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun _ ↦ MeasurableSet.univ_pi fun j ↦ ?_
    by_cases hjk : j = k
    · subst hjk; simp [Metric.isOpen_ball.measurableSet]
    · simp [hjk, hV_meas]
  have hAsmall_meas : MeasurableSet (Filter.limsup A_small Filter.atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    refine MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun _ ↦ MeasurableSet.univ_pi fun j ↦ ?_
    by_cases hjk : j = k
    · subst hjk; simp [hU_meas]
    · simp [hjk, hV_meas]
  have hpre_big : (prodMeasure μ) (Filter.limsup A_big Filter.atTop) =
      ((μ k).prod μ_rest) (e.symm ⁻¹' Filter.limsup A_big Filter.atTop) :=
    (hmp.symm.measure_preimage hAbig_meas.nullMeasurableSet).symm
  have hpre_small : (prodMeasure μ) (Filter.limsup A_small Filter.atTop) =
      ((μ k).prod μ_rest) (e.symm ⁻¹' Filter.limsup A_small Filter.atTop) :=
    (hmp.symm.measure_preimage hAsmall_meas.nullMeasurableSet).symm
  rw [hpre_big, hpre_small,
    Measure.prod_apply_symm (e.symm.measurable hAbig_meas),
    Measure.prod_apply_symm (e.symm.measurable hAsmall_meas)]
  refine lintegral_congr fun y ↦ ?_
  let P_y : Set ℕ := {i : ℕ | ∀ j : Fin m, y j ∈ V i (k.succAbove j)}
  have hmem_big : ∀ (z : E k) (i : ℕ),
      e.symm (z, y) ∈ A_big i ↔ z ∈ Metric.ball (x i k) (r_k i) ∧ i ∈ P_y := fun z i ↦ by
    simp only [A_big, P_y, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq,
      k.forall_iff_succAbove, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
      Function.update_self, Function.update_of_ne (Fin.succAbove_ne k _)]
  have hmem_small : ∀ (z : E k) (i : ℕ),
      e.symm (z, y) ∈ A_small i ↔ z ∈ U_k i ∧ i ∈ P_y := fun z i ↦ by
    simp only [A_small, P_y, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq,
      k.forall_iff_succAbove, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
      Function.update_self, Function.update_of_ne (Fin.succAbove_ne k _)]
  by_cases hPy_inf : P_y.Infinite
  · have hPy_inf' : Set.Infinite {x : ℕ | x ∈ P_y} := hPy_inf
    let φ : ℕ → ℕ := Nat.nth (· ∈ P_y)
    have hφ_strict : StrictMono φ := Nat.nth_strictMono hPy_inf'
    have hφ_tend : Tendsto φ Filter.atTop Filter.atTop := hφ_strict.tendsto_atTop
    have hφ_mem : ∀ t : ℕ, φ t ∈ P_y := fun t ↦ Nat.nth_mem_of_infinite hPy_inf' t
    have hφ_surj : ∀ i ∈ P_y, ∃ t : ℕ, φ t = i := fun i hi ↦ by
      have hrange : Set.range φ = {x : ℕ | x ∈ P_y} := Nat.range_nth_of_infinite hPy_inf'
      have hi' : i ∈ Set.range φ := by rw [hrange]; exact hi
      rcases hi' with ⟨t, ht⟩
      exact ⟨t, ht⟩
    have hfib_big : {z : E k | (z, y) ∈ e.symm ⁻¹' Filter.limsup A_big Filter.atTop} =
        Filter.limsup (fun t ↦ Metric.ball (x (φ t) k) (r_k (φ t))) Filter.atTop := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Filter.mem_limsup_iff_frequently_mem,
        hmem_big]
      rw [Filter.frequently_atTop, Filter.frequently_atTop]
      constructor
      · intro h N
        obtain ⟨i, hiN, hzi, hiP⟩ := h (φ N)
        obtain ⟨t, rfl⟩ := hφ_surj i hiP
        exact ⟨t, hφ_strict.le_iff_le.mp hiN, hzi⟩
      · intro h N
        obtain ⟨t, htN, hzt⟩ := h N
        exact ⟨φ t, (Nat.le_nth (fun hf ↦ (hPy_inf' hf).elim)).trans (hφ_strict.monotone htN),
          hzt, hφ_mem t⟩
    have hfib_small : {z : E k | (z, y) ∈ e.symm ⁻¹' Filter.limsup A_small Filter.atTop} =
        Filter.limsup (fun t ↦ U_k (φ t)) Filter.atTop := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Filter.mem_limsup_iff_frequently_mem,
        hmem_small]
      rw [Filter.frequently_atTop, Filter.frequently_atTop]
      constructor
      · intro h N
        obtain ⟨i, hiN, hzi, hiP⟩ := h (φ N)
        obtain ⟨t, rfl⟩ := hφ_surj i hiP
        exact ⟨t, hφ_strict.le_iff_le.mp hiN, hzi⟩
      · intro h N
        obtain ⟨t, htN, hzt⟩ := h N
        exact ⟨φ t, (Nat.le_nth (fun hf ↦ (hPy_inf' hf).elim)).trans (hφ_strict.monotone htN),
          hzt, hφ_mem t⟩
    change (μ k) {z : E k | (z, y) ∈ e.symm ⁻¹' Filter.limsup A_big Filter.atTop} =
      (μ k) {z : E k | (z, y) ∈ e.symm ⁻¹' Filter.limsup A_small Filter.atTop}
    rw [hfib_big, hfib_small]
    let e1 : (Fin 1 → E k) ≃ᵐ E k := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ E k)
    have hmp1 : MeasurePreserving e1 (prodMeasure (fun _ : Fin 1 ↦ μ k)) (μ k) := by
      rw [prodMeasure_def]
      exact MeasureTheory.measurePreserving_piUnique (fun _ : Fin 1 ↦ μ k)
    have h1_big : (μ k)
        (Filter.limsup (fun t ↦ Metric.ball (x (φ t) k) (r_k (φ t))) Filter.atTop) =
        prodMeasure (fun _ : Fin 1 ↦ μ k)
          (Filter.limsup (fun t ↦ Metric.ball (fun _ : Fin 1 ↦ x (φ t) k) (r_k (φ t)))
            Filter.atTop) := by
      have hm : MeasurableSet
          (Filter.limsup (fun t ↦ Metric.ball (x (φ t) k) (r_k (φ t))) Filter.atTop) := by
        rw [Filter.limsup_eq_iInf_iSup_of_nat]
        exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
          MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet
      rw [← hmp1.measure_preimage hm.nullMeasurableSet]
      congr 1; ext w
      simp [e1, Filter.mem_limsup_iff_frequently_mem, Metric.mem_ball, dist_pi_lt_iff (hr_k _)]
    have h1_small : (μ k) (Filter.limsup (fun t ↦ U_k (φ t)) Filter.atTop) =
        prodMeasure (fun _ : Fin 1 ↦ μ k)
          (Filter.limsup (fun t ↦ Set.univ.pi (fun _ : Fin 1 ↦ U_k (φ t))) Filter.atTop) := by
      have hm : MeasurableSet (Filter.limsup (fun t ↦ U_k (φ t)) Filter.atTop) := by
        rw [Filter.limsup_eq_iInf_iSup_of_nat]
        exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
          MeasurableSet.iUnion fun _ ↦ hU_meas _
      rw [← hmp1.measure_preimage hm.nullMeasurableSet]
      congr 1; ext w
      simp [e1, Filter.mem_limsup_iff_frequently_mem]
    rw [h1_big, h1_small]
    refine measure_limsup_ball_eq (fun _ ↦ hX k)
      (fun t _ _ ↦ hx (φ t) k trivial)
      (fun t ↦ hr_k (φ t)) (hr_k_tend.comp hφ_tend)
      (fun t ↦ MeasurableSet.univ_pi fun _ ↦ hU_meas (φ t))
      (fun t w hw ↦ by
        rw [Metric.mem_ball, dist_pi_lt_iff (hr_k (φ t))]
        intro j; rw [Subsingleton.elim j 0]; exact hU_sub (φ t) (hw 0 trivial))
      ⟨c₂, hc₂, fun t ↦ ?_⟩
    have hball1 : Metric.ball (fun _ : Fin 1 ↦ x (φ t) k) (r_k (φ t)) =
        Set.univ.pi (fun _ : Fin 1 ↦ Metric.ball (x (φ t) k) (r_k (φ t))) := by
      ext w; simp [Metric.mem_ball, dist_pi_lt_iff (hr_k (φ t))]
    rw [prodMeasure_def, hball1, Measure.pi_pi, Measure.pi_pi]
    simpa using hU_le (φ t)
  · rw [Set.not_infinite] at hPy_inf
    obtain ⟨M, hM⟩ := hPy_inf.bddAbove
    have hfib_big : {z : E k | (z, y) ∈ e.symm ⁻¹' Filter.limsup A_big Filter.atTop} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Filter.mem_limsup_iff_frequently_mem,
        hmem_big, Set.mem_empty_iff_false, iff_false]
      rw [Filter.frequently_atTop]; push Not
      exact ⟨M + 1, fun i hi _ hiP ↦ by have := hM hiP; omega⟩
    have hfib_small : {z : E k | (z, y) ∈ e.symm ⁻¹' Filter.limsup A_small Filter.atTop} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Filter.mem_limsup_iff_frequently_mem,
        hmem_small, Set.mem_empty_iff_false, iff_false]
      rw [Filter.frequently_atTop]; push Not
      exact ⟨M + 1, fun i hi _ hiP ↦ by have := hM hiP; omega⟩
    change (μ k) {z : E k | (z, y) ∈ e.symm ⁻¹' Filter.limsup A_big Filter.atTop} =
      (μ k) {z : E k | (z, y) ∈ e.symm ⁻¹' Filter.limsup A_small Filter.atTop}
    rw [hfib_big, hfib_small]

/-- **Lemma 3.2 (`\label{CI_product}`, `main.tex:419-474`)**: Cassels's scaling lemma for
hyperrectangles on a product of Ahlfors-regular probability spaces. If `U_i = ∏_j U_i^{(j)}`
satisfies `U_i^{(j)} ⊆ B^{(j)}(x_{i,j}, r_{i,j})` and
`μ_j(B^{(j)}(x_{i,j}, r_{i,j})) ≤ c μ_j(U_i^{(j)})` for all `i, j`, and `r_{i,j} → 0` as `i → ∞`,
then `(prodMeasure μ) (limsup R(x_i, r_i)) = (prodMeasure μ) (limsup U_i)`. -/
theorem measure_limsup_prodRect_eq {n : ℕ} {E : Fin n → Type*}
    [∀ j, MetricSpace (E j)] [∀ j, SeparableSpace (E j)]
    [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} {δ : Fin n → ℝ}
    (hX : ∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j))
    {x : ℕ → ∀ j, E j} (hx : ∀ i, x i ∈ prodSet X)
    {r : ℕ → Fin n → ℝ} (hr : ∀ i j, 0 < r i j)
    (hr_tend : ∀ j, Filter.Tendsto (fun i ↦ r i j) Filter.atTop (𝓝 0))
    {U : ℕ → ∀ j, Set (E j)} (hU_meas : ∀ i j, MeasurableSet (U i j))
    (hU_sub : ∀ i j, U i j ⊆ Metric.ball (x i j) (r i j))
    (hU_le : ∃ c : ℝ, 0 < c ∧ ∀ i j,
      (μ j) (Metric.ball (x i j) (r i j)) ≤ ENNReal.ofReal c * (μ j) (U i j)) :
    (prodMeasure μ) (Filter.limsup (fun i ↦ prodRect (x i) (r i)) Filter.atTop) =
      (prodMeasure μ) (Filter.limsup (fun i ↦ Set.univ.pi (U i)) Filter.atTop) := by
  classical
  cases n with
  | zero =>
    have heq1 : (fun i : ℕ ↦ prodRect (x i) (r i)) = fun _ ↦ Set.univ := by
      ext i w; simp [mem_prodRect_iff]
    have heq2 : (fun i : ℕ ↦ Set.univ.pi (U i)) = fun _ ↦ Set.univ := by
      ext i w; simp
    rw [heq1, heq2]
  | succ m =>
    obtain ⟨c, hc, hU_c⟩ := hU_le
    let c₂ : ℝ := c⁻¹
    have hc₂ : 0 < c₂ := inv_pos.mpr hc
    have hU_c₂ : ∀ i j,
        ENNReal.ofReal c₂ * (μ j) (Metric.ball (x i j) (r i j)) ≤ (μ j) (U i j) := fun i j ↦ by
      have h1 := mul_le_mul_of_nonneg_left (hU_c i j) (zero_le (a := ENNReal.ofReal c₂))
      rwa [← mul_assoc, ← ENNReal.ofReal_mul hc₂.le, inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one,
        one_mul] at h1
    suffices hstep : ∀ s : Finset (Fin (m + 1)),
        (prodMeasure μ) (Filter.limsup
            (fun i ↦ Set.univ.pi fun j ↦
              if j ∈ s then U i j else Metric.ball (x i j) (r i j)) Filter.atTop) =
          (prodMeasure μ) (Filter.limsup
            (fun i ↦ Set.univ.pi fun j ↦ Metric.ball (x i j) (r i j)) Filter.atTop) by
      have huniv := hstep Finset.univ
      simp only [Finset.mem_univ, ↓reduceIte] at huniv
      have hrect : (fun i : ℕ ↦ prodRect (x i) (r i)) =
          fun i ↦ Set.univ.pi fun j ↦ Metric.ball (x i j) (r i j) := by
        ext i w; simp [mem_prodRect_iff, Metric.mem_ball]
      rw [hrect, huniv]
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk_not ih =>
      rw [← ih]
      let V : ℕ → ∀ j, Set (E j) := fun i j ↦
        if j ∈ s then U i j else Metric.ball (x i j) (r i j)
      have hV_meas : ∀ i j, MeasurableSet (V i j) := fun i j ↦ by
        dsimp [V]; split_ifs
        · exact hU_meas i j
        · exact Metric.isOpen_ball.measurableSet
      have hupd1 : (fun i : ℕ ↦ Set.univ.pi fun j ↦
          if j ∈ insert k s then U i j else Metric.ball (x i j) (r i j)) =
          fun i ↦ Set.univ.pi (Function.update (V i) k (U i k)) := by
        ext i w; simp only [Set.mem_pi, Set.mem_univ, true_implies]
        refine forall_congr' fun j ↦ ?_
        by_cases hjk : j = k
        · subst hjk; simp [V]
        · simp [hjk, V]
      have hupd2 : (fun i : ℕ ↦ Set.univ.pi fun j ↦
          if j ∈ s then U i j else Metric.ball (x i j) (r i j)) =
          fun i ↦ Set.univ.pi (Function.update (V i) k (Metric.ball (x i k) (r i k))) := by
        ext i w; simp only [Set.mem_pi, Set.mem_univ, true_implies]
        refine forall_congr' fun j ↦ ?_
        by_cases hjk : j = k
        · subst hjk; simp [V, hk_not]
        · simp [hjk, V]
      rw [hupd1, hupd2]
      exact (prodMeasure_coord_replace_eq k hX hx (fun i ↦ hr i k) (hr_tend k)
        (fun i ↦ hU_meas i k) (fun i ↦ hU_sub i k) hc₂ (fun i ↦ hU_c₂ i k) hV_meas).symm

end CasselsProduct

section WeightedWangWuBounds

/-- Single-rectangle mesh weight bound at the `A_max` scale in terms of `weightedWangWuDim`. -/
lemma weightedWangWu_u_le_rpow {d : ℕ} (hd : 1 ≤ d) {δ a t : Fin d → ℝ}
    (hδ : ∀ j, 0 < δ j) (ha : ∀ j, 0 < a j) (ht : ∀ j, 0 ≤ t j)
    {rk : ℝ} (hrk0 : 0 < rk) (hrk1 : rk < 1) :
    let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    let A_max : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ a i + t i)
    let Δ : ℝ := ∑ j : Fin d, δ j
    (4 : ℝ)⁻¹ ^ Δ * (rk ^ A_max) ^ Δ * (∏ j : Fin d, (rk ^ a j) ^ δ j) /
      (∏ j : Fin d, (rk ^ (a j + t j)) ^ δ j) ≤
      (rk ^ A_max / 4) ^ weightedWangWuDim δ a t := by
  intro _ A_max Δ
  have hA_pos : 0 < A_max :=
    (by linarith [ha ⟨0, hd⟩, ht ⟨0, hd⟩] : 0 < a ⟨0, hd⟩ + t ⟨0, hd⟩).trans_le
      (Finset.le_sup' (fun i ↦ a i + t i) (Finset.mem_univ ⟨0, hd⟩))
  let s : ℝ := weightedWangWuDim δ a t
  have h4 : (4 : ℝ)⁻¹ ^ Δ ≤ (4 : ℝ)⁻¹ ^ s :=
    Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num : (4 : ℝ)⁻¹ ≤ 1)
      (weightedWangWuDim_pos_and_le_sum hd hδ ha ht).2
  have hcand : weightedWangWuCandidate δ a t A_max =
      Δ - (∑ j : Fin d, δ j * t j) / A_max := by
    rw [weightedWangWuCandidate_eq_sum_min_max hA_pos ht]
    have hterm : ∀ j : Fin d,
        δ j * min 1 (max (a j / A_max) (1 - t j / A_max)) = δ j - δ j * t j / A_max := fun j ↦ by
      rw [max_eq_right (by rw [le_sub_iff_add_le, ← add_div, div_le_one hA_pos]
                           exact Finset.le_sup' (fun i ↦ a i + t i) (Finset.mem_univ j)),
        min_eq_right (sub_le_self 1 (div_nonneg (ht j) hA_pos.le))]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div]; rfl
  have hexp : s * A_max ≤ Δ * A_max - ∑ j : Fin d, δ j * t j := by
    have h2 := mul_le_mul_of_nonneg_right
      ((weightedWangWuDim_le_candidate (fun j ↦ (hδ j).le) ha ht hA_pos).trans_eq hcand) hA_pos.le
    rwa [sub_mul, div_mul_cancel₀ _ hA_pos.ne'] at h2
  have hprod_a : ∏ j : Fin d, (rk ^ a j) ^ δ j = rk ^ (∑ j : Fin d, a j * δ j) := by
    rw [Real.rpow_sum_of_pos hrk0]
    exact Finset.prod_congr rfl fun j _ ↦ (Real.rpow_mul hrk0.le (a j) (δ j)).symm
  have hprod_at : ∏ j : Fin d, (rk ^ (a j + t j)) ^ δ j =
      rk ^ (∑ j : Fin d, (a j + t j) * δ j) := by
    rw [Real.rpow_sum_of_pos hrk0]
    exact Finset.prod_congr rfl fun j _ ↦ (Real.rpow_mul hrk0.le (a j + t j) (δ j)).symm
  have hpow : (rk ^ A_max) ^ Δ * (∏ j : Fin d, (rk ^ a j) ^ δ j) /
      (∏ j : Fin d, (rk ^ (a j + t j)) ^ δ j) ≤ (rk ^ A_max) ^ s := by
    rw [← Real.rpow_mul hrk0.le A_max Δ, mul_comm A_max Δ, hprod_a, hprod_at,
      ← Real.rpow_add hrk0, ← Real.rpow_sub hrk0,
      show Δ * A_max + ∑ j, a j * δ j - ∑ j, (a j + t j) * δ j =
          Δ * A_max - ∑ j, δ j * t j by
        simp_rw [add_mul, Finset.sum_add_distrib, mul_comm (t _) (δ _)]; ring]
    exact (Real.rpow_le_rpow_of_exponent_ge hrk0 hrk1.le hexp).trans_eq
      (by rw [← Real.rpow_mul hrk0.le, mul_comm])
  rw [mul_assoc (4⁻¹ ^ Δ), mul_div_assoc (4⁻¹ ^ Δ)]
  exact (mul_le_mul h4 hpow (by positivity) (by positivity)).trans_eq
    (by rw [div_eq_mul_inv, mul_comm, Real.mul_rpow (by positivity) (by positivity)])

/-- Sub-unit scale-`ρ` rectangle-intersection product bound in terms of `weightedWangWuDim`. -/
lemma weightedWangWu_rect_meet_bound {d : ℕ} {δ a t : Fin d → ℝ}
    (hδ : ∀ j, 0 < δ j) (ha : ∀ j, 0 < a j) (ht : ∀ j, 0 ≤ t j)
    {rk ρ : ℝ} (hrk0 : 0 < rk) (hrk1 : rk < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (∏ j : Fin d, (min (rk ^ (a j + t j)) ρ / rk ^ (a j + t j) * rk ^ a j) ^ δ j) ≤
      ρ ^ (weightedWangWuDim δ a t - ∑ j : Fin d, δ j) *
        ∏ j : Fin d, (min (rk ^ a j) ρ) ^ δ j := by
  let A : ℝ := Real.log ρ / Real.log rk
  have hlog_rk : Real.log rk < 0 := Real.log_neg hrk0 hrk1
  have hA_pos : 0 < A := div_pos_of_neg_of_neg (Real.log_neg hρ0 hρ1) hlog_rk
  have hrkA : rk ^ A = ρ := by
    rw [Real.rpow_def_of_pos hrk0, show Real.log rk * A = Real.log ρ by
      dsimp only [A]; field_simp [hlog_rk.ne]]
    exact Real.exp_log hρ0
  have hfactor1 : ∀ j : Fin d,
      min (rk ^ (a j + t j)) ρ / rk ^ (a j + t j) * rk ^ a j =
        rk ^ (A * (min 1 (max (a j / A) (1 - t j / A)) - 1)) * min (rk ^ a j) ρ := fun j ↦ by
    have hrka : 0 < rk ^ a j := Real.rpow_pos_of_pos hrk0 _
    have hrkat : 0 < rk ^ (a j + t j) := Real.rpow_pos_of_pos hrk0 _
    by_cases hAa : A ≤ a j
    · have h1 : rk ^ a j ≤ ρ := hrkA ▸ Real.rpow_le_rpow_of_exponent_ge hrk0 hrk1.le hAa
      have h2 : rk ^ (a j + t j) ≤ rk ^ a j :=
        Real.rpow_le_rpow_of_exponent_ge hrk0 hrk1.le (le_add_of_nonneg_right (ht j))
      rw [min_eq_left (h2.trans h1), min_eq_left h1,
        min_eq_left (((one_le_div hA_pos).mpr hAa).trans (le_max_left _ _)),
        sub_self, mul_zero, Real.rpow_zero, one_mul, div_self hrkat.ne', one_mul]
    · push Not at hAa
      have hρ_lt_a : ρ < rk ^ a j := hrkA ▸ Real.rpow_lt_rpow_of_exponent_gt hrk0 hrk1 hAa
      rw [min_eq_right hρ_lt_a.le]
      by_cases hAat : A < a j + t j
      · have h1 : rk ^ (a j + t j) ≤ ρ :=
          (hrkA ▸ Real.rpow_lt_rpow_of_exponent_gt hrk0 hrk1 hAat).le
        rw [min_eq_left h1,
          max_eq_left (by rw [sub_le_iff_le_add, ← add_div, one_le_div hA_pos]; exact hAat.le),
          min_eq_right ((div_lt_one hA_pos).mpr hAa).le,
          show A * (a j / A - 1) = a j - A by field_simp [hA_pos.ne'],
          Real.rpow_sub hrk0, hrkA, div_mul_cancel₀ _ hρ0.ne', div_self hrkat.ne', one_mul]
      · push Not at hAat
        have h1 : ρ ≤ rk ^ (a j + t j) := hrkA ▸ Real.rpow_le_rpow_of_exponent_ge hrk0 hrk1.le hAat
        rw [min_eq_right h1,
          max_eq_right (by rw [le_sub_iff_add_le, ← add_div, div_le_one hA_pos]; exact hAat),
          min_eq_right (sub_le_self 1 (div_nonneg (ht j) hA_pos.le)),
          show A * (1 - t j / A - 1) = -t j by field_simp [hA_pos.ne']; ring,
          Real.rpow_neg hrk0.le, Real.rpow_add hrk0]
        field_simp [hrka.ne', (Real.rpow_pos_of_pos hrk0 (t j)).ne']
  have hfactor : ∀ j : Fin d,
      (min (rk ^ (a j + t j)) ρ / rk ^ (a j + t j) * rk ^ a j) ^ δ j =
        rk ^ (A * (δ j * min 1 (max (a j / A) (1 - t j / A)) - δ j)) *
          (min (rk ^ a j) ρ) ^ δ j := fun j ↦ by
    rw [hfactor1 j, Real.mul_rpow (Real.rpow_pos_of_pos hrk0 _).le
      (le_min (Real.rpow_pos_of_pos hrk0 _).le hρ0.le), ← Real.rpow_mul hrk0.le]
    congr 2; ring
  calc (∏ j : Fin d, (min (rk ^ (a j + t j)) ρ / rk ^ (a j + t j) * rk ^ a j) ^ δ j)
      = ∏ j : Fin d, (rk ^ (A * (δ j * min 1 (max (a j / A) (1 - t j / A)) - δ j)) *
          (min (rk ^ a j) ρ) ^ δ j) := Finset.prod_congr rfl fun j _ ↦ hfactor j
    _ = (∏ j : Fin d, rk ^ (A * (δ j * min 1 (max (a j / A) (1 - t j / A)) - δ j))) *
          ∏ j : Fin d, (min (rk ^ a j) ρ) ^ δ j := Finset.prod_mul_distrib
    _ ≤ ρ ^ (weightedWangWuDim δ a t - ∑ j : Fin d, δ j) *
          ∏ j : Fin d, (min (rk ^ a j) ρ) ^ δ j := by
        refine mul_le_mul_of_nonneg_right ?_
          (Finset.prod_nonneg fun j _ ↦
            Real.rpow_nonneg (le_min (Real.rpow_pos_of_pos hrk0 _).le hρ0.le) _)
        rw [← Real.rpow_sum_of_pos hrk0, ← Finset.mul_sum, Finset.sum_sub_distrib,
          ← weightedWangWuCandidate_eq_sum_min_max hA_pos ht]
        refine (Real.rpow_le_rpow_of_exponent_ge hrk0 hrk1.le
          (mul_le_mul_of_nonneg_left
            (sub_le_sub_right (weightedWangWuDim_le_candidate (fun j ↦ (hδ j).le) ha ht hA_pos) _)
            hA_pos.le)).trans_eq ?_
        rw [Real.rpow_mul hrk0.le, hrkA]

end WeightedWangWuBounds

end Papers.arxiv_2502_09807

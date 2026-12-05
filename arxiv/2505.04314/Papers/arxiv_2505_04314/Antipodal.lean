module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiping Liu, Heng Zhang, "Monotonic
   normalized heat diffusion for distance-regular graphs with classical parameters of diameter
   $3$", arXiv:2505.04314, https://arxiv.org/abs/2505.04314, DOI:
   https://doi.org/10.1007/s00373-025-02969-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Antipodal
public import PaperLib.Combinatorics.SimpleGraph.ClassicalParameters
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2505_04314.FourEigenvalues

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotonic Normalized Heat Diffusion on Antipodal Distance-Regular Graphs of Diameter 3

This module formalizes the intersection-array characterization, vertex count, explicit Laplacian
spectrum, and monotonic normalized heat diffusion property of antipodal distance-regular graphs of
diameter $3$ from the further-discussion section of Liu and Zhang (`arXiv:2505.04314`), under
standard Lean axioms.

## Source correspondence

Corresponds to `main.tex` (`\label{sec7}`, `main.tex:1492-1595`):
- Antipodal diameter-$3$ intersection array characterization and vertex count
  (`main.tex:1494, 1502, 1511`): `isAntipodal_iff_bVal_two_eq_one_and_cVal_three_eq`,
  `exists_antipodal_diam3_params`.
- Nonzero Laplacian eigenvalues $\mu_1 < \mu_2 < \mu_3$ (`main.tex:1502-1510`):
  `antipodalDiscriminant`, `antipodalMu1`, `antipodalMu2`, `antipodalMu3`,
  `charpoly_intersectionTridiag_of_antipodal_diam3`, `lapSpectrumFinset_eq_antipodalMu`.
- Antipodal diameter-$3$ MNHD theorem (`main.tex:1497-1592`): `antipodalMu_sum_sub_nonneg`,
  `antipodal_lapMatrix_sq_sub_mul_nonneg_of_adj`, `antipodal_case_dist_one`,
  `antipodal_case_dist_two`, `antipodal_case_dist_three`,
  `hasMonotonicNormalizedHeatDiffusion_of_isAntipodal_diam_three`,
  `hasMonotonicNormalizedHeatDiffusion_of_isTaylorGraph`,
  `hasMonotonicNormalizedHeatDiffusion_cubeThreeGraph`.

## Formalization Notes

None.
-/

public section

open SimpleGraph Polynomial
open scoped Matrix

namespace Papers.arxiv_2505_04314

/-! ### 1. Antipodal Diameter-3 Intersection Array Characterization and Vertex Count -/

/-- A distance-regular graph of valency `d` and diameter `3` is antipodal if and only if its
intersection array satisfies `b_2 = 1` and `c_3 = d`. -/
theorem isAntipodal_iff_bVal_two_eq_one_and_cVal_three_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} {arr : IntersectionArray 3}
    (hDR : G.IsDistanceRegular d 3 arr) :
    G.IsAntipodal ↔ arr.bVal 2 = 1 ∧ arr.cVal 3 = d := by
  refine ⟨fun hAnt ↦ ⟨(hDR.antipodal_diam3_params hAnt).2.2.1,
    (hDR.antipodal_diam3_params hAnt).2.2.2.1⟩, fun ⟨hb2, hc3⟩ ↦ ?_⟩
  classical
  have ha3 : arr.aVal d 3 = 0 := by
    have hsum := hDR.bVal_add_cVal_add_aVal 3; rw [arr.bVal_self, hc3] at hsum; omega
  have hno_adj_dist3 {v y z : V} (hvy : G.dist v y = 3) (hvz : G.dist v z = 3) : ¬ G.Adj y z :=
    fun hyz ↦ by
      have hpos : 0 < (G.neighborSphereFinset v y 3).card :=
        Finset.card_pos.mpr ⟨z, hDR.connected.mem_neighborSphereFinset_iff.mpr ⟨hyz, hvz⟩⟩
      rw [← G.neighborSphereCount_eq_card_neighborSphereFinset, hDR.aVal_spec hvy, ha3] at hpos
      omega
  rw [G.isAntipodal_iff_transitive]
  refine ⟨hDR.connected, by rw [hDR.diam_eq]; decide, fun {u v w} huv hvw ↦ ?_⟩
  rw [hDR.connected.antipodalRel_iff, hDR.diam_eq] at huv hvw ⊢
  rcases huv with rfl | huv; · exact hvw
  rcases hvw with rfl | hvw; · exact Or.inr huv
  have hvu : G.dist v u = 3 := by rwa [dist_comm]
  have hduw_le : G.dist u w ≤ 3 := by
    simpa [hDR.diam_eq] using hDR.connected.dist_le_diam_of_finite u w
  rcases (by omega : G.dist u w = 0 ∨ G.dist u w = 1 ∨ G.dist u w = 2 ∨ G.dist u w = 3) with
    huw0 | huw1 | huw2 | huw3
  · exact Or.inl (hDR.connected.dist_eq_zero_iff.mp huw0)
  · exact False.elim (hno_adj_dist3 hvu hvw (dist_eq_one_iff_adj.mp huw1))
  · have hcard_pos : 0 < (G.neighborSphereFinset u w 1).card := by
      rw [← G.neighborSphereCount_eq_card_neighborSphereFinset, hDR.cVal_spec (by decide) huw2]
      exact hDR.cVal_pos (by decide) (by decide)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard_pos
    obtain ⟨hwx, hux_dist⟩ := hDR.connected.mem_neighborSphereFinset_iff.mp hx
    have hux : G.Adj u x := dist_eq_one_iff_adj.mp hux_dist
    have hvx_le : G.dist v x ≤ 3 := by
      simpa [hDR.diam_eq] using hDR.connected.dist_le_diam_of_finite v x
    have htri : G.dist v u ≤ G.dist v x + G.dist x u := hDR.connected.dist_triangle
    have hxu_dist : G.dist x u = 1 := dist_eq_one_iff_adj.mpr hux.symm
    have hvx_ne3 : G.dist v x ≠ 3 := fun hvx3 ↦ hno_adj_dist3 hvu hvx3 hux
    have hcard1 : (G.neighborSphereFinset v x 3).card ≤ 1 := by
      rw [← G.neighborSphereCount_eq_card_neighborSphereFinset,
        hDR.bVal_spec (by omega : G.dist v x = 2), hb2]
    exact Or.inl (Finset.card_le_one.mp hcard1 u
      (hDR.connected.mem_neighborSphereFinset_iff.mpr ⟨hux.symm, hvu⟩) w
      (hDR.connected.mem_neighborSphereFinset_iff.mpr ⟨hwx.symm, hvw⟩))
  · exact Or.inr huw3

/-- Every antipodal distance-regular graph of valency `d` and diameter `3` has intersection array
`{d, m * γ, 1; 1, γ, d}` for positive integers `m, γ` satisfying `m * γ + 1 ≤ d`, `γ + 1 ≤ d`,
and `|V| = 1 + d + m + d * m`. -/
theorem exists_antipodal_diam3_params {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    {arr : IntersectionArray 3} (hDR : G.IsDistanceRegular d 3 arr) (hAnt : G.IsAntipodal) :
    ∃ m γ : ℕ, 0 < m ∧ 0 < γ ∧
      arr.bVal 0 = d ∧ arr.bVal 1 = m * γ ∧ arr.bVal 2 = 1 ∧ arr.bVal 3 = 0 ∧
      arr.cVal 0 = 0 ∧ arr.cVal 1 = 1 ∧ arr.cVal 2 = γ ∧ arr.cVal 3 = d ∧
      m * γ + 1 ≤ d ∧ γ + 1 ≤ d ∧ Fintype.card V = 1 + d + m + d * m := by
  obtain ⟨hb0, hc1, hb2, hc3, hb1_fn⟩ := hDR.antipodal_diam3_params hAnt
  obtain ⟨u₀⟩ := hDR.connected.nonempty
  let m : ℕ := (G.distSphereFinset u₀ 3).card; let γ : ℕ := arr.cVal 2
  have hb1 : arr.bVal 1 = m * γ := hb1_fn u₀
  have hb1_pos : 0 < arr.bVal 1 := hDR.bVal_pos (by decide : 1 < 3)
  have hγ_pos : 0 < γ := hDR.cVal_pos (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)
  have hm_pos : 0 < m := by rw [hb1] at hb1_pos; exact Nat.pos_of_mul_pos_right hb1_pos
  have hmg_le : m * γ + 1 ≤ d := by have h := hDR.bVal_add_cVal_le 1; rwa [hb1, hc1] at h
  have hg_le : γ + 1 ≤ d := by
    have h := hDR.bVal_add_cVal_le 2; rw [hb2] at h; change 1 + γ ≤ d at h; omega
  have hk2 : (G.distSphereFinset u₀ 2).card = d * m := by
    have h := hDR.card_distSphereFinset_mul_bVal u₀ 2
    rw [hb2, hc3, mul_one, mul_comm] at h; exact h
  have hcard : Fintype.card V = 1 + d + m + d * m := by
    have hsum := hDR.connected.sum_card_distSphereFinset u₀; rw [hDR.diam_eq] at hsum
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsum
    rw [show (G.distSphereFinset u₀ 0).card = 1 by simp [distSphereFinset_zero],
      hDR.card_distSphereFinset_one u₀, hk2] at hsum; change 1 + d + d * m + m = _ at hsum; omega
  exact ⟨m, γ, hm_pos, hγ_pos, hb0, hb1, hb2, arr.bVal_self, arr.cVal_zero, hc1, rfl, hc3,
    hmg_le, hg_le, hcard⟩

private lemma antipodal_diam3_params_of_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d m γ : ℕ} {arr : IntersectionArray 3} (hDR : G.IsDistanceRegular d 3 arr)
    (hAnt : G.IsAntipodal) (hb1 : arr.bVal 1 = m * γ) (hc2 : arr.cVal 2 = γ) :
    0 < m ∧ 0 < γ ∧ arr.cVal 1 = 1 ∧ m * γ + 1 ≤ d ∧ γ + 1 ≤ d ∧
      Fintype.card V = 1 + d + m + d * m := by
  obtain ⟨m', γ', hm_pos, hγ_pos, _, hb1', _, _, _, hc1, hc2', _, hmg_le, hg_le, hcard⟩ :=
    exists_antipodal_diam3_params hDR hAnt
  have hγ_eq : γ' = γ := hc2'.symm.trans hc2; rw [hγ_eq] at hγ_pos hb1' hmg_le hg_le
  have hm_eq : m' = m := Nat.eq_of_mul_eq_mul_right hγ_pos (hb1'.symm.trans hb1)
  rw [hm_eq] at hm_pos hmg_le hcard; exact ⟨hm_pos, hγ_pos, hc1, hmg_le, hg_le, hcard⟩

private lemma antipodal_aVal_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d m γ : ℕ} {arr : IntersectionArray 3} (hDR : G.IsDistanceRegular d 3 arr)
    (hAnt : G.IsAntipodal) (hb1 : arr.bVal 1 = m * γ) :
    (arr.aVal d 1 : ℝ) = (d : ℝ) - 1 - m * γ := by
  have h : (m : ℝ) * γ + 1 + (arr.aVal d 1 : ℝ) = d := by
    have hnat := hDR.bVal_add_cVal_add_aVal 1
    rw [hb1, (hDR.antipodal_diam3_params hAnt).2.1] at hnat; exact_mod_cast hnat
  linarith

/-! ### 2. Discriminant, Laplacian Eigenvalues, and Tridiagonal Characteristic Polynomial -/

/-- Discriminant $M = \sqrt{4 d + (d - \gamma - m \gamma - 1)^2}$ of an antipodal diameter-`3`
distance-regular graph. -/
noncomputable def antipodalDiscriminant (d m γ : ℝ) : ℝ := √(4 * d + (d - γ - m * γ - 1) ^ 2)

/-- Unapplied definitional expansion of `antipodalDiscriminant`. -/
theorem antipodalDiscriminant_def :
    antipodalDiscriminant = fun d m γ ↦ √(4 * d + (d - γ - m * γ - 1) ^ 2) := by rfl

/-- Pointwise evaluation of `antipodalDiscriminant`. -/
@[simp, grind =] theorem antipodalDiscriminant_apply (d m γ : ℝ) :
    antipodalDiscriminant d m γ = √(4 * d + (d - γ - m * γ - 1) ^ 2) := by rfl

/-- Smallest positive Laplacian eigenvalue
$\mu_1 = d + \frac{1 - d + \gamma + m \gamma - M}{2}$. -/
noncomputable def antipodalMu1 (d m γ : ℝ) : ℝ :=
  d + (1 - d + γ + m * γ - antipodalDiscriminant d m γ) / 2

/-- Unapplied definitional expansion of `antipodalMu1`. -/
theorem antipodalMu1_def : antipodalMu1 = fun d m γ ↦
    d + (1 - d + γ + m * γ - antipodalDiscriminant d m γ) / 2 := by rfl

/-- Pointwise evaluation of `antipodalMu1`. -/
@[simp, grind =] theorem antipodalMu1_apply (d m γ : ℝ) :
    antipodalMu1 d m γ = d + (1 - d + γ + m * γ - antipodalDiscriminant d m γ) / 2 := by rfl

/-- Middle positive Laplacian eigenvalue $\mu_2 = 1 + d$. -/
noncomputable def antipodalMu2 (d : ℝ) : ℝ := 1 + d

/-- Unapplied definitional expansion of `antipodalMu2`. -/
theorem antipodalMu2_def : antipodalMu2 = fun d ↦ 1 + d := by rfl

/-- Pointwise evaluation of `antipodalMu2`. -/
@[simp, grind =] theorem antipodalMu2_apply (d : ℝ) : antipodalMu2 d = 1 + d := by rfl

/-- Largest Laplacian eigenvalue $\mu_3 = d + \frac{1 - d + \gamma + m \gamma + M}{2}$. -/
noncomputable def antipodalMu3 (d m γ : ℝ) : ℝ :=
  d + (1 - d + γ + m * γ + antipodalDiscriminant d m γ) / 2

/-- Unapplied definitional expansion of `antipodalMu3`. -/
theorem antipodalMu3_def : antipodalMu3 = fun d m γ ↦
    d + (1 - d + γ + m * γ + antipodalDiscriminant d m γ) / 2 := by rfl

/-- Pointwise evaluation of `antipodalMu3`. -/
@[simp, grind =] theorem antipodalMu3_apply (d m γ : ℝ) :
    antipodalMu3 d m γ = d + (1 - d + γ + m * γ + antipodalDiscriminant d m γ) / 2 := by rfl

private lemma le_of_sq_sub_eq {a b c : ℝ} (hs : 0 < a + b) (heq : (a - b) * (a + b) = c)
    (hc : 0 ≤ c) : b ≤ a := by nlinarith

private lemma lt_of_sq_sub_eq {a b c : ℝ} (ha : 0 < a) (heq : (a - b) * (a + b) = c)
    (hc : 0 < c) : b < a := by by_cases hb : b ≤ 0 <;> [linarith; nlinarith]

private lemma antipodalDiscriminant_sq {d : ℝ} (hd : 0 ≤ d) (m γ : ℝ) :
    (antipodalDiscriminant d m γ) ^ 2 = 4 * d + (d - γ - m * γ - 1) ^ 2 := by
  rw [antipodalDiscriminant_apply, Real.sq_sqrt (by positivity)]

private lemma antipodalDiscriminant_pos {d : ℝ} (hd : 0 < d) (m γ : ℝ) :
    0 < antipodalDiscriminant d m γ :=
  antipodalDiscriminant_apply d m γ ▸ Real.sqrt_pos.mpr (by positivity)

private lemma antipodalMu_shift_identities {d : ℝ} (hd : 0 ≤ d) (m γ : ℝ) :
    (antipodalMu1 d m γ - d) + (antipodalMu3 d m γ - d) = 1 - d + γ + m * γ ∧
      (antipodalMu1 d m γ - d) * (antipodalMu3 d m γ - d) = -d ∧
      (antipodalMu3 d m γ - d) ^ 2 = (1 - d + γ + m * γ) * (antipodalMu3 d m γ - d) + d := by
  have hM2 := antipodalDiscriminant_sq hd m γ
  exact ⟨by simp only [antipodalMu1_apply, antipodalMu3_apply]; ring,
    by simp only [antipodalMu1_apply, antipodalMu3_apply]; linear_combination -1 / 4 * hM2,
    by simp only [antipodalMu3_apply]; linear_combination 1 / 4 * hM2⟩

/-- Characteristic polynomial of the $4 \times 4$ tridiagonal intersection matrix of an antipodal
distance-regular graph of diameter `3` with array `{d, m * γ, 1; 1, γ, d}`:
$(X - d)(X + 1)\bigl(X^2 - (d - 1 - \gamma - m \gamma) X - d\bigr)$. -/
theorem charpoly_intersectionTridiag_of_antipodal_diam3 {d m γ : ℕ} {arr : IntersectionArray 3}
    (hb0 : arr.bVal 0 = d) (hb1 : arr.bVal 1 = m * γ) (hb2 : arr.bVal 2 = 1)
    (hc1 : arr.cVal 1 = 1) (hc2 : arr.cVal 2 = γ) (hc3 : arr.cVal 3 = d)
    (hmg_le : m * γ + 1 ≤ d) (hg_le : γ + 1 ≤ d) :
    (intersectionTridiag d 3 arr).charpoly =
      (X - C (d : ℝ)) * (X + 1) * (X ^ 2 - C ((d : ℝ) - 1 - γ - m * γ) * X - C (d : ℝ)) := by
  have ha0 : (arr.aVal d 0 : ℝ) = 0 := by rw [arr.aVal_def, hb0, arr.cVal_zero]; simp
  have ha1 : (arr.aVal d 1 : ℝ) = (d : ℝ) - m * γ - 1 := by
    have h : (arr.aVal d 1 : ℝ) + m * γ + 1 = d := by
      exact_mod_cast (show arr.aVal d 1 + m * γ + 1 = d by rw [arr.aVal_def, hb1, hc1]; omega)
    linarith
  have ha2 : (arr.aVal d 2 : ℝ) = (d : ℝ) - 1 - γ := by
    have h : (arr.aVal d 2 : ℝ) + 1 + γ = d := by
      exact_mod_cast (show arr.aVal d 2 + 1 + γ = d by rw [arr.aVal_def, hb2, hc2]; omega)
    linarith
  have ha3 : (arr.aVal d 3 : ℝ) = 0 := by rw [arr.aVal_def, arr.bVal_self, hc3]; simp
  let N : Matrix (Fin 4) (Fin 4) ℝ[X] := (intersectionTridiag d 3 arr).charmatrix
  change N.det = _
  have hentry (i j : Fin 4) :
      N i j = (if i = j then X else 0) - C (intersectionTridiag d 3 arr i j) := by
    by_cases hij : i = j <;> [subst hij; skip] <;> simp [N, *]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have h02 : N 0 2 = 0 := by rw [hentry]; simp [intersectionTridiag_apply]
  have h03 : N 0 3 = 0 := by rw [hentry]; simp [intersectionTridiag_apply]
  rw [h02, h03, mul_zero, zero_mul, mul_zero, zero_mul, add_zero, add_zero,
    Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, hentry, intersectionTridiag_apply]
  simp at hb0 hb1 hb2 hc1 hc2 hc3
  norm_num [Fin.succAbove, hb0, hb1, hb2, hc1, hc2, hc3, ha0, ha1, ha2, ha3]; ring

/-- For antipodal diameter-`3` parameters satisfying `m * γ + 1 ≤ d` and `γ + 1 ≤ d`, the
eigenvalue gap satisfies `0 ≤ μ₁ + μ₂ - μ₃`. -/
theorem antipodalMu_sum_sub_nonneg {d m γ : ℕ} (hmg_le : m * γ + 1 ≤ d) (hg_le : γ + 1 ≤ d) :
    0 ≤ antipodalMu1 d m γ + antipodalMu2 d - antipodalMu3 d m γ := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hmg_r : (m : ℝ) * γ + 1 ≤ d := by exact_mod_cast hmg_le
  have hg_r : (γ : ℝ) + 1 ≤ d := by exact_mod_cast hg_le
  let M := antipodalDiscriminant d m γ
  have hM_pos : 0 < M := antipodalDiscriminant_pos hd_pos m γ
  have hM2 := antipodalDiscriminant_sq hd_pos.le (m : ℝ) (γ : ℝ)
  have hsq : (1 + (d : ℝ) - M) * (1 + (d : ℝ) + M) =
      (γ : ℝ) * (1 + m) * (2 * d - 2 - γ - m * γ) := by linear_combination -hM2
  have hle := le_of_sq_sub_eq (by positivity) hsq (mul_nonneg (by positivity) (by linarith))
  rw [antipodalMu1_apply, antipodalMu2_apply, antipodalMu3_apply]
  change 0 ≤ (d : ℝ) + (1 - d + γ + m * γ - M) / 2 + (1 + d) -
    (d + (1 - d + γ + m * γ + M) / 2); linarith

/-! ### 3. Laplacian Spectrum and Monotonic Normalized Heat Diffusion -/

section SpectralAndMNHD

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Laplacian spectrum of an antipodal diameter-3 distance-regular graph**: for intersection
array `{d, m * γ, 1; 1, γ, d}`, the nonzero eigenvalues satisfy `0 < μ₁ < μ₂ < μ₃` and
`G.lapSpectrumFinset = {0, μ₁, μ₂, μ₃}`. -/
theorem lapSpectrumFinset_eq_antipodalMu {d m γ : ℕ} {arr : IntersectionArray 3}
    (hDR : G.IsDistanceRegular d 3 arr) (hAnt : G.IsAntipodal)
    (hb1 : arr.bVal 1 = m * γ) (hc2 : arr.cVal 2 = γ) :
    0 < antipodalMu1 d m γ ∧ antipodalMu1 d m γ < antipodalMu2 d ∧
      antipodalMu2 d < antipodalMu3 d m γ ∧
      G.lapSpectrumFinset = {0, antipodalMu1 d m γ, antipodalMu2 d, antipodalMu3 d m γ} := by
  obtain ⟨hm_pos, hγ_pos, _, hmg_le, hg_le, _⟩ := antipodal_diam3_params_of_eq hDR hAnt hb1 hc2
  obtain ⟨hb0, hc1, hb2, hc3, _⟩ := hDR.antipodal_diam3_params hAnt
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hγ_r : (0 : ℝ) < γ := Nat.cast_pos.mpr hγ_pos
  let M := antipodalDiscriminant d m γ
  have hM_pos : 0 < M := antipodalDiscriminant_pos hd_pos m γ
  have hM2 := antipodalDiscriminant_sq hd_pos.le (m : ℝ) (γ : ℝ)
  have hgap_pos : 0 < 4 * (γ : ℝ) * (1 + m) := by positivity
  have h01 : 0 < antipodalMu1 d m γ := by
    have hlt := lt_of_sq_sub_eq (by positivity) (show ((d : ℝ) + 1 + γ + m * γ - M) *
      ((d : ℝ) + 1 + γ + m * γ + M) = 4 * (d : ℝ) * γ * (1 + m) by linear_combination -hM2)
      (by positivity)
    rw [antipodalMu1_apply]; change 0 < (d : ℝ) + (1 - d + γ + m * γ - M) / 2; linarith
  have h12 : antipodalMu1 d m γ < antipodalMu2 d := by
    have hlt := lt_of_sq_sub_eq hM_pos (show (M - ((γ : ℝ) + m * γ - 1 - d)) *
      (M + ((γ : ℝ) + m * γ - 1 - d)) = 4 * (γ : ℝ) * (1 + m) by linear_combination hM2) hgap_pos
    rw [antipodalMu1_apply, antipodalMu2_apply]
    change (d : ℝ) + (1 - d + γ + m * γ - M) / 2 < 1 + d; linarith
  have h23 : antipodalMu2 d < antipodalMu3 d m γ := by
    have hlt := lt_of_sq_sub_eq hM_pos (show (M - (1 + (d : ℝ) - γ - m * γ)) *
      (M + (1 + (d : ℝ) - γ - m * γ)) = 4 * (γ : ℝ) * (1 + m) by linear_combination hM2) hgap_pos
    rw [antipodalMu2_apply, antipodalMu3_apply]
    change 1 + (d : ℝ) < d + (1 - d + γ + m * γ + M) / 2; linarith
  refine ⟨h01, h12, h23, ?_⟩
  have hchar := charpoly_intersectionTridiag_of_antipodal_diam3 hb0 hb1 hb2 hc1 hc2 hc3 hmg_le
    hg_le
  obtain ⟨_, hprod13, _⟩ := antipodalMu_shift_identities hd_pos.le (m : ℝ) (γ : ℝ)
  let θ₁ : ℝ := (d : ℝ) - antipodalMu1 d m γ; let θ₂ : ℝ := (d : ℝ) - antipodalMu2 d
  let θ₃ : ℝ := (d : ℝ) - antipodalMu3 d m γ
  have hθ_sum : θ₁ + θ₃ = (d : ℝ) - 1 - γ - m * γ := by
    simp only [θ₁, θ₃, antipodalMu1_apply, antipodalMu3_apply]; ring
  have hθ_prod : θ₁ * θ₃ = -(d : ℝ) := by dsimp [θ₁, θ₃]; linear_combination hprod13
  have hθ2 : X + (1 : ℝ[X]) = X - C θ₂ := by
    rw [show θ₂ = -1 by simp [θ₂, antipodalMu2_apply], C_neg, C_1, sub_neg_eq_add]
  have hquad : (X - C θ₁) * (X - C θ₃) =
      X ^ 2 - C ((d : ℝ) - 1 - γ - m * γ) * X - C (d : ℝ) := by
    rw [sub_eq_add_neg _ (C (d : ℝ)), ← C_neg, ← hθ_sum, ← hθ_prod, C_add, C_mul]; ring
  have hfact : (intersectionTridiag d 3 arr).charpoly =
      (X - C (d : ℝ)) * (X - C θ₂) * ((X - C θ₁) * (X - C θ₃)) := by rw [hchar, hθ2, ← hquad]
  ext μ
  rw [hDR.isRegularOfDegree.mem_lapSpectrumFinset_iff,
    hDR.adjSpectrum_eq_roots_intersectionTridiag, Multiset.mem_toFinset,
    Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot.def, hfact]
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, Finset.mem_insert,
    Finset.mem_singleton]
  dsimp [θ₁, θ₂, θ₃]; constructor
  · rintro ((h | h) | (h | h)) <;>
      [exact Or.inl (by linarith); exact Or.inr (Or.inr (Or.inl (by linarith)));
       exact Or.inr (Or.inl (by linarith)); exact Or.inr (Or.inr (Or.inr (by linarith)))]
  · rintro (h | h | h | h) <;>
      [exact Or.inl (Or.inl (by linarith)); exact Or.inr (Or.inl (by linarith));
       exact Or.inl (Or.inr (by linarith)); exact Or.inr (Or.inr (by linarith))]

/-- For adjacent vertices `u` and `v` in an antipodal distance-regular graph of diameter `3`,
$L^2(u, v) - L(u, v)(\mu_2 + \mu_3) \ge 0$. -/
theorem antipodal_lapMatrix_sq_sub_mul_nonneg_of_adj {d m γ : ℕ} {arr : IntersectionArray 3}
    (hDR : G.IsDistanceRegular d 3 arr) (hAnt : G.IsAntipodal)
    (hb1 : arr.bVal 1 = m * γ) {u v : V} (hadj : G.Adj u v) :
    0 ≤ ((G.lapMatrix ℝ) ^ 2) u v -
      G.lapMatrix ℝ u v * (antipodalMu2 d + antipodalMu3 d m γ) := by
  have hmg_r : (m : ℝ) * γ + 1 ≤ d := by
    have h := hDR.bVal_add_cVal_le 1
    rw [hb1, (hDR.antipodal_diam3_params hAnt).2.1] at h; exact_mod_cast h
  rw [(lapMatrix_sq_of_isDistanceRegular hDR u v).2.1 (dist_eq_one_iff_adj.mpr hadj),
    antipodal_aVal_one hDR hAnt hb1, lapMatrix_of_adj hDR.isRegularOfDegree hadj,
    antipodalMu2_apply, antipodalMu3_apply]
  have hM_nn : 0 ≤ antipodalDiscriminant d m γ := by
    rw [antipodalDiscriminant_apply]; exact Real.sqrt_nonneg _
  linarith

private lemma antipodal_monotoneOn_cases {d m γ : ℕ} {arr : IntersectionArray 3}
    (hDR : G.IsDistanceRegular d 3 arr) (hAnt : G.IsAntipodal)
    (hb1 : arr.bVal 1 = m * γ) (hc2 : arr.cVal 2 = γ) (u v : V) :
    (G.dist u v = 1 → MonotoneOn (fun t : ℝ ↦ G.normalizedHeatKernel t u v) (Set.Ici 0)) ∧
      (G.dist u v = 2 → MonotoneOn (fun t : ℝ ↦ G.normalizedHeatKernel t u v) (Set.Ici 0)) ∧
      (G.dist u v = 3 → MonotoneOn (fun t : ℝ ↦ G.normalizedHeatKernel t u v) (Set.Ici 0)) := by
  obtain ⟨hm_pos, _, _, hmg_le, hg_le, hcard⟩ := antipodal_diam3_params_of_eq hDR hAnt hb1 hc2
  obtain ⟨h01, h12, h23, hspec⟩ := lapSpectrumFinset_eq_antipodalMu hDR hAnt hb1 hc2
  set μ₁ := antipodalMu1 d m γ; set μ₂ := antipodalMu2 d; set μ₃ := antipodalMu3 d m γ
  set M := antipodalDiscriminant d m γ
  have h02 := h01.trans h12; have h03 := h02.trans h23; have h13 := h12.trans h23
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
  have hmg_r : (m : ℝ) * γ + 1 ≤ d := by exact_mod_cast hmg_le
  have hg_r : (γ : ℝ) + 1 ≤ d := by exact_mod_cast hg_le
  have hM_pos : 0 < M := antipodalDiscriminant_pos hd_pos m γ
  have hM2 := antipodalDiscriminant_sq hd_pos.le (m : ℝ) (γ : ℝ)
  obtain ⟨hsum13, hprod13, hquad3⟩ := antipodalMu_shift_identities hd_pos.le (m : ℝ) (γ : ℝ)
  have hperm (a b c : ℝ) (h : ({0, μ₁, μ₂, μ₃} : Finset ℝ) = {0, a, b, c}) :
      G.lapSpectrumFinset = {0, a, b, c} := hspec.trans h
  have hs213 := hperm μ₂ μ₁ μ₃ (by ext x; simp; tauto)
  have hs312 := hperm μ₃ μ₁ μ₂ (by ext x; simp; tauto)
  have hs132 := hperm μ₁ μ₃ μ₂ (by ext x; simp; tauto)
  have hd1 := spectralDelta_of_isDistanceRegular hDR h01.ne' h02.ne' h03.ne' h12.ne h13.ne
    h23.ne hspec u v
  have hd2 := spectralDelta_of_isDistanceRegular hDR h02.ne' h01.ne' h03.ne' h12.ne' h23.ne
    h13.ne hs213 u v
  have hd3 := spectralDelta_of_isDistanceRegular hDR h03.ne' h01.ne' h02.ne' h13.ne' h23.ne'
    h12.ne hs312 u v
  have hw12 := spectralWronskian_scaled_of_isDistanceRegular hDR h01.ne' h02.ne' h03.ne' h12.ne
    h13.ne h23.ne hspec u v
  have hw13 := spectralWronskian_scaled_of_isDistanceRegular hDR h01.ne' h03.ne' h02.ne' h13.ne
    h12.ne h23.ne' hs132 u v
  have hC1 := lagrangeCoeff_pos_of_lt h12 h13; have hC3 := lagrangeCoeff_pos_of_gt h13 h23
  have hC2 : lagrangeCoeff μ₂ μ₁ μ₃ < 0 := by
    rw [lagrangeCoeff_comm]; exact lagrangeCoeff_neg_of_between h12 h23
  have hsc13_pos : 0 < lagrangeCoeff μ₁ μ₃ μ₂ * lagrangeCoeff μ₃ μ₁ μ₂ * (μ₃ - μ₁) := by
    rw [lagrangeCoeff_comm μ₁ μ₃ μ₂]; exact mul_pos (mul_pos hC1 hC3) (sub_pos.mpr h13)
  have hn_val : (Fintype.card V : ℝ) = 1 + (d : ℝ) + m + (d : ℝ) * m := by exact_mod_cast hcard
  have hc2_r : (arr.cVal 2 : ℝ) = γ := by exact_mod_cast hc2
  have hw_le_zero {n W s val : ℝ} (hn : 0 < n) (hs : 0 < s) (hval : val ≤ 0)
      (h : n * W / s = val) : W ≤ 0 :=
    nonpos_of_mul_nonpos_right
      (by rw [(div_eq_iff hs.ne').mp h]; exact mul_nonpos_of_nonpos_of_nonneg hval hs.le) hn
  have finish_nonadj (h2 : 2 ≤ G.dist u v) (hΔ1 : 0 ≤ spectralDelta G μ₁ u v)
      (hΔ2 : 0 ≤ spectralDelta G μ₂ u v) (hΔ3 : 0 ≤ spectralDelta G μ₃ u v)
      (hW13 : spectralWronskian G μ₁ μ₃ u v ≤ 0) :
      MonotoneOn (fun t : ℝ ↦ G.normalizedHeatKernel t u v) (Set.Ici 0) := by
    have huv : u ≠ v := by rintro rfl; simp at h2
    have hnadj : ¬ G.Adj u v := fun ha ↦ by rw [dist_eq_one_iff_adj.mpr ha] at h2; omega
    exact monotoneOn_normalizedHeatKernel_of_four_eigenvalues hDR.connected hDR.isRegularOfDegree
      h01 h12 h23 hspec huv hΔ1 hΔ2 hΔ3
      (Or.inr (Or.inl ⟨lapMatrix_sq_sub_mul_nonneg_of_not_adj hDR.isRegularOfDegree huv hnadj
        (μ₁ + μ₂), hW13, antipodalMu_sum_sub_nonneg hmg_le hg_le⟩))
  refine ⟨fun hdist ↦ ?_, fun hdist ↦ ?_, fun hdist ↦ ?_⟩
  · have ha1 := antipodal_aVal_one hDR hAnt hb1
    have hμ2_sub : μ₂ - (d : ℝ) - 1 = 0 := by simp only [μ₂, antipodalMu2_apply]; ring
    have hadj : G.Adj u v := dist_eq_one_iff_adj.mp hdist
    have hΔ1 : 0 ≤ spectralDelta G μ₁ u v := by
      rw [hd1.1 hdist, hμ2_sub, ha1]; exact mul_nonneg hC1.le (by ring_nf; positivity)
    have hΔ2 : 0 ≤ spectralDelta G μ₂ u v := by
      rw [hd2.1 hdist, ha1, (show (μ₁ - (d : ℝ) - 1) * (μ₃ - d - 1) + d -
          ((d : ℝ) - 1 - m * γ) - 1 = -(γ : ℝ) by linear_combination hprod13 - hsum13)]
      exact mul_nonneg_of_nonpos_of_nonpos hC2.le (neg_nonpos.mpr (Nat.cast_nonneg γ))
    have hΔ3 : 0 ≤ spectralDelta G μ₃ u v := by
      rw [hd3.1 hdist, hμ2_sub, ha1]; exact mul_nonneg hC3.le (by ring_nf; positivity)
    have hW12 : 0 ≤ spectralWronskian G μ₁ μ₂ u v := by
      have hsc_neg : lagrangeCoeff μ₁ μ₂ μ₃ * lagrangeCoeff μ₂ μ₁ μ₃ * (μ₂ - μ₁) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hC1 hC2) (sub_pos.mpr h12)
      have hb1_r : (arr.bVal 1 : ℝ) = (m : ℝ) * γ := by exact_mod_cast hb1
      have hw := hw12.1 hdist; rw [hn_val, hb1_r] at hw
      rw [show -(1 + (d : ℝ) + m + (d : ℝ) * m - 1 - d) * μ₃ * (μ₃ - d - 1) +
          ((1 + (d : ℝ) + m + (d : ℝ) * m - 1) * μ₃ - (1 + (d : ℝ) + m + (d : ℝ) * m) * d) *
            ((m : ℝ) * γ) = -(μ₃ * ((m : ℝ) * γ)) by
        linear_combination -(m : ℝ) * (1 + d) * hquad3] at hw
      exact nonneg_of_mul_nonneg_right (by
        rw [(div_eq_iff hsc_neg.ne).mp hw]
        exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) hsc_neg.le)
        (by positivity)
    exact monotoneOn_normalizedHeatKernel_of_four_eigenvalues hDR.connected hDR.isRegularOfDegree
      h01 h12 h23 hspec (G.ne_of_adj hadj) hΔ1 hΔ2 hΔ3
      (Or.inl ⟨antipodal_lapMatrix_sq_sub_mul_nonneg_of_adj hDR hAnt hb1 hadj, hW12⟩)
  · have hmg_nn : (0 : ℝ) ≤ (m : ℝ) * γ := by positivity
    have hΔ1 : 0 ≤ spectralDelta G μ₁ u v := by
      have hbr : (μ₂ - (d : ℝ)) * (μ₃ - d) + d - γ = (1 + (d : ℝ) - γ + m * γ + M) / 2 := by
        simp only [μ₂, μ₃, M, antipodalMu2_apply, antipodalMu3_apply]; ring
      rw [hd1.2.1 hdist, hc2_r, hbr]; exact mul_nonneg hC1.le (by linarith)
    have hΔ2 : 0 ≤ spectralDelta G μ₂ u v := by
      rw [hd2.2.1 hdist, hc2_r,
        (show (μ₁ - (d : ℝ)) * (μ₃ - d) + d - γ = -(γ : ℝ) by linear_combination hprod13)]
      exact mul_nonneg_of_nonpos_of_nonpos hC2.le (neg_nonpos.mpr (Nat.cast_nonneg γ))
    have hΔ3 : 0 ≤ spectralDelta G μ₃ u v := by
      have hbr : (μ₁ - (d : ℝ)) * (μ₂ - d) + d - γ = (1 + (d : ℝ) - γ + m * γ - M) / 2 := by
        simp only [μ₁, μ₂, M, antipodalMu1_apply, antipodalMu2_apply]; ring
      have hsq : (1 + (d : ℝ) - γ + m * γ - M) * (1 + (d : ℝ) - γ + m * γ + M) =
          4 * (γ : ℝ) * ((m : ℝ) * (d - m * γ - 1) + (m - 1) * (m * γ + 1)) := by
        linear_combination -hM2
      have hle := le_of_sq_sub_eq (by linarith) hsq
        (mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by positivity) (by linarith))
          (mul_nonneg (by linarith) (by positivity))))
      rw [hd3.2.1 hdist, hc2_r, hbr]; exact mul_nonneg hC3.le (by linarith)
    have hW13 : spectralWronskian G μ₁ μ₃ u v ≤ 0 := by
      have hw := hw13.2.1 hdist; rw [hn_val, hc2_r] at hw
      rw [(show (d : ℝ) * μ₂ * (μ₂ - d - 1) - ((1 + (d : ℝ) + m + (d : ℝ) * m - 1) * μ₂ -
          (1 + (d : ℝ) + m + (d : ℝ) * m) * d) * γ = -((1 + (d : ℝ)) * m * γ) by
        simp only [μ₂, antipodalMu2_apply]; ring)] at hw
      exact hw_le_zero (by positivity) hsc13_pos (neg_nonpos.mpr (by positivity)) hw
    exact finish_nonadj hdist.ge hΔ1 hΔ2 hΔ3 hW13
  · have h3_le : 3 ≤ G.dist u v := hdist.ge
    have hΔ1 : 0 ≤ spectralDelta G μ₁ u v := by
      have hbr : (μ₂ - (d : ℝ)) * (μ₃ - d) + d = (1 + (d : ℝ) + γ + m * γ + M) / 2 := by
        simp only [μ₂, μ₃, M, antipodalMu2_apply, antipodalMu3_apply]; ring
      rw [hd1.2.2 h3_le, hbr]; exact mul_nonneg hC1.le (by positivity)
    have hΔ2 : 0 ≤ spectralDelta G μ₂ u v := by
      rw [hd2.2.2 h3_le,
        (show (μ₁ - (d : ℝ)) * (μ₃ - d) + d = 0 by linear_combination hprod13), mul_zero]
    have hΔ3 : 0 ≤ spectralDelta G μ₃ u v := by
      have hbr : (μ₁ - (d : ℝ)) * (μ₂ - d) + d = (1 + (d : ℝ) + γ + m * γ - M) / 2 := by
        simp only [μ₁, μ₂, M, antipodalMu1_apply, antipodalMu2_apply]; ring
      have hle := le_of_sq_sub_eq (by positivity) (show (1 + (d : ℝ) + γ + m * γ - M) *
        (1 + (d : ℝ) + γ + m * γ + M) = 4 * (d : ℝ) * (1 + m) * γ by linear_combination -hM2)
        (by positivity)
      rw [hd3.2.2 h3_le, hbr]; exact mul_nonneg hC3.le (by linarith)
    have hW13 : spectralWronskian G μ₁ μ₃ u v ≤ 0 := by
      have hw := hw13.2.2 h3_le
      rw [(show (d : ℝ) * μ₂ * (μ₂ - d - 1) = 0 by
        simp only [μ₂, antipodalMu2_apply]; ring)] at hw
      exact hw_le_zero (by rw [hn_val]; positivity) hsc13_pos le_rfl hw
    exact finish_nonadj (by omega) hΔ1 hΔ2 hΔ3 hW13

/-- Distance-`1` case: for `G.dist u v = 1`, $t \mapsto r_t(u, v)$ is monotone nondecreasing on
$[0, \infty)$. -/
theorem antipodal_case_dist_one {d m γ : ℕ} {arr : IntersectionArray 3}
    (hDR : G.IsDistanceRegular d 3 arr) (hAnt : G.IsAntipodal)
    (hb1 : arr.bVal 1 = m * γ) (hc2 : arr.cVal 2 = γ) {u v : V} (hdist : G.dist u v = 1) :
    MonotoneOn (fun t : ℝ ↦ G.normalizedHeatKernel t u v) (Set.Ici 0) :=
  (antipodal_monotoneOn_cases hDR hAnt hb1 hc2 u v).1 hdist

/-- Distance-`2` case: for `G.dist u v = 2`, $t \mapsto r_t(u, v)$ is monotone nondecreasing on
$[0, \infty)$. -/
theorem antipodal_case_dist_two {d m γ : ℕ} {arr : IntersectionArray 3}
    (hDR : G.IsDistanceRegular d 3 arr) (hAnt : G.IsAntipodal)
    (hb1 : arr.bVal 1 = m * γ) (hc2 : arr.cVal 2 = γ) {u v : V} (hdist : G.dist u v = 2) :
    MonotoneOn (fun t : ℝ ↦ G.normalizedHeatKernel t u v) (Set.Ici 0) :=
  (antipodal_monotoneOn_cases hDR hAnt hb1 hc2 u v).2.1 hdist

/-- Distance-`3` case: for `G.dist u v = 3`, $t \mapsto r_t(u, v)$ is monotone nondecreasing on
$[0, \infty)$. -/
theorem antipodal_case_dist_three {d m γ : ℕ} {arr : IntersectionArray 3}
    (hDR : G.IsDistanceRegular d 3 arr) (hAnt : G.IsAntipodal)
    (hb1 : arr.bVal 1 = m * γ) (hc2 : arr.cVal 2 = γ) {u v : V} (hdist : G.dist u v = 3) :
    MonotoneOn (fun t : ℝ ↦ G.normalizedHeatKernel t u v) (Set.Ici 0) :=
  (antipodal_monotoneOn_cases hDR hAnt hb1 hc2 u v).2.2 hdist

/-- **Antipodal diameter-3 MNHD theorem**: every antipodal distance-regular graph of diameter `3`
has monotonic normalized heat diffusion. -/
theorem hasMonotonicNormalizedHeatDiffusion_of_isAntipodal_diam_three
    {d : ℕ} {arr : IntersectionArray 3}
    (hDR : G.IsDistanceRegular d 3 arr) (hAnt : G.IsAntipodal) :
    G.HasMonotonicNormalizedHeatDiffusion := by
  obtain ⟨m, γ, _, _, _, hb1, _, _, _, _, hc2, _, _, _, _⟩ :=
    exists_antipodal_diam3_params hDR hAnt
  rw [G.hasMonotonicNormalizedHeatDiffusion_iff]; intro u v huv
  have hne0 : G.dist u v ≠ 0 := mt hDR.connected.dist_eq_zero_iff.mp huv
  have hle3 : G.dist u v ≤ 3 := by
    simpa [hDR.diam_eq] using hDR.connected.dist_le_diam_of_finite u v
  rcases (by omega : G.dist u v = 1 ∨ G.dist u v = 2 ∨ G.dist u v = 3) with h1 | h2 | h3
  · exact antipodal_case_dist_one hDR hAnt hb1 hc2 h1
  · exact antipodal_case_dist_two hDR hAnt hb1 hc2 h2
  · exact antipodal_case_dist_three hDR hAnt hb1 hc2 h3

/-- Every Taylor graph has monotonic normalized heat diffusion. -/
theorem hasMonotonicNormalizedHeatDiffusion_of_isTaylorGraph
    {arr : IntersectionArray 3} {k μ : ℕ} (hT : G.IsTaylorGraph arr k μ) :
    G.HasMonotonicNormalizedHeatDiffusion :=
  hasMonotonicNormalizedHeatDiffusion_of_isAntipodal_diam_three
    (G.isTaylorGraph_def arr k μ |>.mp hT).2.1 hT.isAntipodal

end SpectralAndMNHD

/-- Concrete boundary instance: the `3`-dimensional cube graph $Q_3$ (with `d = 3, m = 1, γ = 2`,
achieving equality in `μ₁ + μ₂ - μ₃ = 0` and `(1 + d - γ + m * γ) ^ 2 - M ^ 2 = 0`) has
monotonic normalized heat diffusion. -/
theorem hasMonotonicNormalizedHeatDiffusion_cubeThreeGraph :
    cubeThreeGraph.HasMonotonicNormalizedHeatDiffusion :=
  hasMonotonicNormalizedHeatDiffusion_of_isTaylorGraph isTaylorGraph_cubeThreeGraph

end Papers.arxiv_2505_04314

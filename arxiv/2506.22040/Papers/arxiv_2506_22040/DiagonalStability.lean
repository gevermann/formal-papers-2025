/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Jakimiuk, Colin Tang, Tomasz Tkocz,
   "Khinchin inequalities for uniforms on spheres with a deficit", arXiv:2506.22040,
   https://arxiv.org/abs/2506.22040, DOI: https://doi.org/10.1007/s00209-026-04016-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2506_22040.DeficitDefs

import PaperLib.Probability.Moments.SphericalKhinchin.KonigKwapien
import PaperLib.Probability.Moments.SphericalKhinchin.LowerKhinchin
import PaperLib.Probability.Moments.SphericalKhinchin.SchurMonotonicity
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2506_22040.DiagonalLocal
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Diagonal Stability of Spherical Khinchin Inequalities (Theorem 2)

This module proves Theorem 2 of Jakimiuk, Tang, and Tkocz (`arXiv:2506.22040`): for independent
random vectors $\xi_1, \dots, \xi_n$ uniformly distributed on the Euclidean unit sphere $S(E)$ of
a real inner product space $E$ with $\dim E = d \ge 2$, every $p \ge 2$, every $n \ge 2$, and
every scalar vector $a \in \mathbb{R}^n$ with $\sum_{j=1}^n a_j^2 = 1$,
$$
  \mathbb{E}\left\|\sum_{j=1}^n a_j \xi_j\right\|^p
  \le \mathbb{E}\left\|\sum_{j=1}^n \frac{1}{\sqrt{n}} \xi_j\right\|^p
    - \tilde{c}_{p,d} \sum_{j=1}^n \left(\frac{1}{n} - a_j^2\right)^2,
$$
where $\tilde{c}_{p,d}$ is `sphericalDiagDeficitConst p d`.

The proof reduces to nonnegative weights on the canonical product space via sign-flip invariance
and proceeds by strong induction on the number of coordinates with $a_j^2 \neq 1/n$. At each
inductive step, a maximal-square and minimal-square coordinate are replaced by a pair summing to
the same $\ell_2$-square with one entry equal to $1/\sqrt{n}$; conditioning on the remaining
coordinates and applying Lemma 6 (`two_sphere_robinHood_deficit_ge`) together with Jensen's
inequality ($2 \le p \le 4$) or the universal spherical lower Khinchin inequality
(`lower_khinchin_sphere`, $p > 4$) yields a telescoping $\ell_4$-deficit lower bound.

## Main declarations

* `khinchin_sphere_diagonal_deficit`: Theorem 2, the fixed-length diagonal stability inequality
  for uniform
  spherical sums.
* `Papers.arxiv_2506_22040.khinchin_sphere_diagonal_deficit_diagDeficit`: difference form of
  Theorem 2 expressed in terms of `diagDeficit`.
* `Papers.arxiv_2506_22040.khinchin_sphere_diagonal_deficit_ambient`: ambient spherical law
  formulation of Theorem 2 for `uniformSphereAmbientMeasure E`.
* `Papers.arxiv_2506_22040.khinchin_sphere_diagonal_deficit_eq_of_two`: equality case of
  Theorem 2 at $p = 2$.
* `Papers.arxiv_2506_22040.theorem2_intended_domain_witness_subquartic`,
  `Papers.arxiv_2506_22040.theorem2_intended_domain_witness_superquartic`: intended-domain
  non-vacuity witnesses on `EuclideanSpace ℝ (Fin 3)` for $n = 3$, $a = (1/\sqrt{2}, 1/2, 1/2)$,
  and $p = 3$ (subquartic) and $p = 5$ (superquartic), verifying all hypotheses jointly with a
  strictly positive deficit term.

## Source correspondence

Corresponds to `khinchin-spheres-stab.tex` (`arXiv:2506.22040`):
* Theorem 2 —
  `Papers.arxiv_2506_22040.khinchin_sphere_diagonal_deficit`,
  `Papers.arxiv_2506_22040.khinchin_sphere_diagonal_deficit_diagDeficit`,
  `Papers.arxiv_2506_22040.khinchin_sphere_diagonal_deficit_ambient`,
  `Papers.arxiv_2506_22040.khinchin_sphere_diagonal_deficit_eq_of_two`.

## Formalization Notes

None.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Module ProbabilityTheory Set
open TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2506_22040

/-! ### 1. Combinatorial Local Diagonal Step on Unit-$\ell_2$ Weights -/

section CombinatorialStep

/-- Splitting a finite sum over `Fin n` at two distinct indices `i ≠ j`. -/
private lemma sum_split_two {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → M)
    {i j : Fin n} (hij : i ≠ j) :
    ∑ k : Fin n, f k = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) f hj_mem, add_assoc]

/-- Congruence for sums over `(Finset.univ.erase i).erase j`. -/
private lemma sum_erase_erase_congr {M : Type*} [AddCommMonoid M] {n : ℕ} {i j : Fin n}
    {f g : Fin n → M} (h : ∀ k, k ≠ i → k ≠ j → f k = g k) :
    ∑ k ∈ (Finset.univ.erase i).erase j, f k = ∑ k ∈ (Finset.univ.erase i).erase j, g k :=
  Finset.sum_congr rfl fun k hk ↦
    h k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1

/-- Nonnegativity of the quartic deficit increment `a₁⁴ + a₂⁴ - b₁⁴ - b₂⁴` for a two-coordinate
Robin Hood transfer `a₁ ≥ b₁ ≥ b₂ ≥ a₂ ≥ 0` preserving `a₁² + a₂² = b₁² + b₂² = σ²`. -/
private lemma nonneg_pow_four_diff_of_robinHood {a₁ a₂ b₁ b₂ σ : ℝ}
    (ha₁ : a₁ ≥ b₁) (hb : b₁ ≥ b₂) (hb₂ : b₂ ≥ a₂) (ha₂ : 0 ≤ a₂)
    (ha_sq : a₁ ^ 2 + a₂ ^ 2 = σ ^ 2) (hb_sq : b₁ ^ 2 + b₂ ^ 2 = σ ^ 2) :
    0 ≤ a₁ ^ 4 + a₂ ^ 4 - b₁ ^ 4 - b₂ ^ 4 := by
  have hb₂_sq : b₂ ^ 2 = a₁ ^ 2 + a₂ ^ 2 - b₁ ^ 2 := by linarith
  have hid : a₁ ^ 4 + a₂ ^ 4 - b₁ ^ 4 - b₂ ^ 4 = 2 * (a₁ ^ 2 - b₁ ^ 2) * (b₁ ^ 2 - a₂ ^ 2) := by
    rw [show b₂ ^ 4 = (b₂ ^ 2) ^ 2 by ring, hb₂_sq]; ring
  rw [hid]
  exact mul_nonneg (mul_nonneg zero_le_two (by nlinarith)) (by nlinarith)

/-- If every coordinate of a nonnegative vector `a : Fin n → ℝ` satisfies `a i ^ 2 = (n : ℝ)⁻¹`,
then `a = fun _ ↦ (Real.sqrt (n : ℝ))⁻¹`. -/
private lemma eq_inv_sqrt_of_filter_empty [DecidableEq ℝ] {n : ℕ} {a : Fin n → ℝ}
    (ha_nn : ∀ i, 0 ≤ a i)
    (hcard : (Finset.univ.filter fun i : Fin n ↦ a i ^ 2 ≠ (n : ℝ)⁻¹).card = 0) :
    a = fun _ ↦ (Real.sqrt (n : ℝ))⁻¹ := by
  have hempty : (Finset.univ.filter fun i : Fin n ↦ a i ^ 2 ≠ (n : ℝ)⁻¹) = ∅ :=
    Finset.card_eq_zero.mp hcard
  ext i
  have hsq : a i ^ 2 = (n : ℝ)⁻¹ := by
    by_contra hne
    have hmem : i ∈ Finset.univ.filter fun j : Fin n ↦ a j ^ 2 ≠ (n : ℝ)⁻¹ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty i hmem
  have hdiag_sq : ((Real.sqrt (n : ℝ))⁻¹) ^ 2 = (n : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hdiag_nn : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  nlinarith [sq_nonneg (a i - (Real.sqrt (n : ℝ))⁻¹), ha_nn i, hdiag_nn, hsq, hdiag_sq]

/-- One local diagonalizing Robin Hood step: given a nonnegative unit-$\ell_2$ vector
`a : Fin n → ℝ` ($n \ge 1$) that is not yet diagonal, choose indices `i_max ≠ i_min` attaining
the maximum and minimum of `a i ^ 2`, and replace `(a i_max, a i_min)` by
`(√(a i_max² + a i_min² - 1/n), 1/√n)`. The sorted replacement pair `(b₁, b₂)` satisfies
`a i_max ≥ b₁ ≥ b₂ ≥ a i_min ≥ 0` with identical $\ell_2$-square `σ² > 0`, preserves the
unit-$\ell_2$ norm, changes `diagDeficit` by `a i_max⁴ + a i_min⁴ - b₁⁴ - b₂⁴`, and strictly
decreases the count of off-diagonal coordinates. -/
private lemma exists_diagonal_step [DecidableEq ℝ] {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ}
    (ha_nn : ∀ i, 0 ≤ a i) (ha_sum : ∑ i, a i ^ 2 = 1)
    (hk : 0 < (Finset.univ.filter fun i : Fin n ↦ a i ^ 2 ≠ (n : ℝ)⁻¹).card) :
    ∃ (i_max i_min : Fin n) (a' : Fin n → ℝ) (b₁ b₂ σ : ℝ),
      i_max ≠ i_min ∧
      a i_max ≥ b₁ ∧ b₁ ≥ b₂ ∧ b₂ ≥ a i_min ∧ 0 ≤ a i_min ∧
      a i_max ^ 2 + a i_min ^ 2 = σ ^ 2 ∧ b₁ ^ 2 + b₂ ^ 2 = σ ^ 2 ∧ 0 < σ ∧
      ((a' i_max = b₁ ∧ a' i_min = b₂) ∨ (a' i_max = b₂ ∧ a' i_min = b₁)) ∧
      (∀ k, k ≠ i_max → k ≠ i_min → a' k = a k) ∧
      (∀ i, 0 ≤ a' i) ∧
      (∑ i, a' i ^ 2 = 1) ∧
      (a i_max ^ 4 + a i_min ^ 4 - b₁ ^ 4 - b₂ ^ 4 = diagDeficit a - diagDeficit a') ∧
      (Finset.univ.filter fun i : Fin n ↦ a' i ^ 2 ≠ (n : ℝ)⁻¹).card <
        (Finset.univ.filter fun i : Fin n ↦ a i ^ 2 ≠ (n : ℝ)⁻¹).card := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsum_inv : ∑ _i : Fin n, (n : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hn_pos.ne']
  obtain ⟨i₀, hi₀_mem⟩ := Finset.card_pos.mp hk
  have hi₀_ne : a i₀ ^ 2 ≠ (n : ℝ)⁻¹ := (Finset.mem_filter.mp hi₀_mem).2
  obtain ⟨i_max, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n ↦ a i ^ 2)
    Finset.univ_nonempty
  obtain ⟨i_min, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun i : Fin n ↦ a i ^ 2)
    Finset.univ_nonempty
  have hmax_gt : (n : ℝ)⁻¹ < a i_max ^ 2 := by
    by_contra hle; push Not at hle
    have hall : ∀ i ∈ (Finset.univ : Finset (Fin n)), a i ^ 2 ≤ (n : ℝ)⁻¹ :=
      fun i hi ↦ (hmax i hi).trans hle
    have hlt := Finset.sum_lt_sum hall
      ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_ne (hall i₀ (Finset.mem_univ i₀)) hi₀_ne⟩
    linarith [ha_sum, hsum_inv]
  have hmin_lt : a i_min ^ 2 < (n : ℝ)⁻¹ := by
    by_contra hge; push Not at hge
    have hall : ∀ i ∈ (Finset.univ : Finset (Fin n)), (n : ℝ)⁻¹ ≤ a i ^ 2 :=
      fun i hi ↦ hge.trans (hmin i hi)
    have hlt := Finset.sum_lt_sum hall
      ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_ne (hall i₀ (Finset.mem_univ i₀)) hi₀_ne.symm⟩
    linarith [ha_sum, hsum_inv]
  have hne : i_max ≠ i_min := fun heq ↦ by rw [heq] at hmax_gt; linarith
  set a₁ : ℝ := a i_max
  set a₂ : ℝ := a i_min
  set σ : ℝ := Real.sqrt (a₁ ^ 2 + a₂ ^ 2)
  have hσ_sq_pos : 0 < a₁ ^ 2 + a₂ ^ 2 := by linarith [inv_pos.mpr hn_pos, sq_nonneg a₂]
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσ_sq_pos
  have ha_sq : a₁ ^ 2 + a₂ ^ 2 = σ ^ 2 := (Real.sq_sqrt hσ_sq_pos.le).symm
  set c₁ : ℝ := Real.sqrt (a₁ ^ 2 + a₂ ^ 2 - (n : ℝ)⁻¹)
  set c₂ : ℝ := (Real.sqrt (n : ℝ))⁻¹
  have hc₁_nn : 0 ≤ c₁ := Real.sqrt_nonneg _
  have hc₂_nn : 0 ≤ c₂ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hc₁_sq : c₁ ^ 2 = a₁ ^ 2 + a₂ ^ 2 - (n : ℝ)⁻¹ := Real.sq_sqrt (by linarith [sq_nonneg a₂])
  have hc₂_sq : c₂ ^ 2 = (n : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hn_pos.le]
  set b₁ : ℝ := max c₁ c₂
  set b₂ : ℝ := min c₁ c₂
  have hb_cases : (c₁ = b₁ ∧ c₂ = b₂) ∨ (c₁ = b₂ ∧ c₂ = b₁) := by
    rcases le_total c₂ c₁ with h | h
    · exact Or.inl ⟨(max_eq_left h).symm, (min_eq_right h).symm⟩
    · exact Or.inr ⟨(min_eq_left h).symm, (max_eq_right h).symm⟩
  have hb_sq : b₁ ^ 2 + b₂ ^ 2 = σ ^ 2 := by
    rcases hb_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      (rw [← h1, ← h2]; linarith [hc₁_sq, hc₂_sq, ha_sq])
  have hb_pow4 : b₁ ^ 4 + b₂ ^ 4 = c₁ ^ 4 + c₂ ^ 4 := by
    rcases hb_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]
    · rw [← h1, ← h2, add_comm]
  have ha₁_ge_b₁ : a₁ ≥ b₁ :=
    max_le (by nlinarith [ha_nn i_max, hc₁_sq, hmin_lt])
      (by nlinarith [ha_nn i_max, hc₂_sq, hmax_gt])
  have hb₂_ge_a₂ : b₂ ≥ a₂ :=
    le_min (by nlinarith [hc₁_nn, hc₁_sq, hmax_gt]) (by nlinarith [hc₂_nn, hc₂_sq, hmin_lt])
  let a' : Fin n → ℝ := Function.update (Function.update a i_max c₁) i_min c₂
  have ha'_max : a' i_max = c₁ := by
    dsimp only [a']; rw [Function.update_of_ne hne, Function.update_self]
  have ha'_min : a' i_min = c₂ := Function.update_self _ _ _
  have ha'_other : ∀ k, k ≠ i_max → k ≠ i_min → a' k = a k := fun k hk1 hk2 ↦ by
    dsimp only [a']; rw [Function.update_of_ne hk2, Function.update_of_ne hk1]
  have ha'_nn : ∀ i, 0 ≤ a' i := fun i ↦ by
    by_cases h1 : i = i_min
    · rw [h1, ha'_min]; exact hc₂_nn
    · by_cases h2 : i = i_max
      · rw [h2, ha'_max]; exact hc₁_nn
      · rw [ha'_other i h2 h1]; exact ha_nn i
  have ha'_sum : ∑ i, a' i ^ 2 = 1 := by
    rw [sum_split_two (fun k ↦ a' k ^ 2) hne, ha'_max, ha'_min,
      sum_erase_erase_congr (fun k hk1 hk2 ↦ by rw [ha'_other k hk1 hk2]),
      ← ha_sum, sum_split_two (fun k ↦ a k ^ 2) hne]
    linarith [hc₁_sq, hc₂_sq]
  have hdef_diff : a₁ ^ 4 + a₂ ^ 4 - b₁ ^ 4 - b₂ ^ 4 = diagDeficit a - diagDeficit a' := by
    rw [diagDeficit_eq_sum_pow_four_sub hn ha_sum, diagDeficit_eq_sum_pow_four_sub hn ha'_sum,
      sum_split_two (fun k ↦ a k ^ 4) hne, sum_split_two (fun k ↦ a' k ^ 4) hne,
      ha'_max, ha'_min,
      sum_erase_erase_congr (f := fun k ↦ a' k ^ 4) fun k hk1 hk2 ↦ by rw [ha'_other k hk1 hk2]]
    linarith [hb_pow4]
  have hcard_lt : (Finset.univ.filter fun i : Fin n ↦ a' i ^ 2 ≠ (n : ℝ)⁻¹).card <
      (Finset.univ.filter fun i : Fin n ↦ a i ^ 2 ≠ (n : ℝ)⁻¹).card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro k hk'
      have hne' : a' k ^ 2 ≠ (n : ℝ)⁻¹ := (Finset.mem_filter.mp hk').2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
      by_cases hkj : k = i_min
      · exact absurd (by rw [hkj, ha'_min, hc₂_sq]) hne'
      · by_cases hki : k = i_max
        · rw [hki]; exact hmax_gt.ne'
        · rwa [ha'_other k hki hkj] at hne'
    · intro heq
      have hmem : i_min ∈ Finset.univ.filter fun i : Fin n ↦ a i ^ 2 ≠ (n : ℝ)⁻¹ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i_min, hmin_lt.ne⟩
      rw [← heq, Finset.mem_filter] at hmem
      exact hmem.2 (by rw [ha'_min, hc₂_sq])
  refine ⟨i_max, i_min, a', b₁, b₂, σ, hne, ha₁_ge_b₁, min_le_max, hb₂_ge_a₂, ha_nn i_min,
    ha_sq, hb_sq, hσ_pos, ?_, ha'_other, ha'_nn, ha'_sum, hdef_diff, hcard_lt⟩
  rcases hb_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨ha'_max.trans h1, ha'_min.trans h2⟩
  · exact Or.inr ⟨ha'_max.trans h1, ha'_min.trans h2⟩

end CombinatorialStep

/-! ### 2. Product-Space Conditioning and One-Step Deficit Bound -/

section ProductSpaceStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Any continuous real-valued function on the compact sphere product space `Fin n → sphere 0 1`
is integrable against the product uniform spherical measure. -/
private lemma integrable_of_continuous_pi {n : ℕ} {f : (Fin n → sphere (0 : E) 1) → ℝ}
    (hf : Continuous f) :
    Integrable f (Measure.pi fun _ : Fin n ↦ uniformSphereMeasure E) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Coordinate projections on the canonical product space `(Fin n → sphere 0 1, Measure.pi μ)`
are independent and each has law `uniformSphereMeasure E`. -/
private lemma pi_coord_indep_and_law [Nontrivial E] (n : ℕ) :
    let π : Measure (Fin n → sphere (0 : E) 1) :=
      Measure.pi (fun _ : Fin n ↦ uniformSphereMeasure E)
    iIndepFun (fun k (z : Fin n → sphere (0 : E) 1) ↦ z k) π ∧
      ∀ k, HasLaw (fun z : Fin n → sphere (0 : E) 1 ↦ z k) (uniformSphereMeasure E) π :=
  ⟨iIndepFun_pi (μ := fun _ : Fin n ↦ uniformSphereMeasure E) (X := fun _ ↦ id)
      (fun _ ↦ aemeasurable_id),
    fun k ↦ (measurePreserving_eval (fun _ : Fin n ↦ uniformSphereMeasure E) k).hasLaw⟩

/-- For `q ≤ 0` and `δ > 0`, the power map `y ↦ y ^ q` is convex on `[δ, ∞)`. -/
private lemma convexOn_rpow_Ici_of_nonpos {q δ : ℝ} (hq : q ≤ 0) (hδ : 0 < δ) :
    ConvexOn ℝ (Ici δ) (fun y : ℝ ↦ y ^ q) := by
  have hconv : ConvexOn ℝ (Ioi (0 : ℝ)) (fun y : ℝ ↦ y ^ q) :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi (0 : ℝ))
      (continuousOn_id.rpow_const fun y hy ↦ Or.inl (mem_Ioi.mp hy).ne')
      (f' := fun y ↦ q * y ^ (q - 1)) (f'' := fun y ↦ q * (q - 1) * y ^ (q - 2))
      (fun y hy ↦ by
        rw [interior_Ioi] at hy
        exact (((hasDerivAt_id y).rpow_const (p := q) (Or.inl hy.ne')).congr_deriv
          (by simp)).hasDerivWithinAt)
      (fun y hy ↦ by
        rw [interior_Ioi] at hy
        exact ((((hasDerivAt_id y).rpow_const (p := q - 1) (Or.inl hy.ne')).const_mul q)
          |>.congr_deriv (by
            have hsub : q - 1 - 1 = q - 2 := by ring
            simp only [id, one_mul, hsub]; ring)).hasDerivWithinAt)
      (fun y hy ↦ by
        rw [interior_Ioi] at hy
        exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hq (by linarith))
          (Real.rpow_nonneg hy.le _))
  exact hconv.subset (Ici_subset_Ioi.mpr hδ) (convex_Ici δ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Evaluating a weighted spherical sum after refreshing two distinct coordinates `i ≠ j`. -/
private lemma sum_update_update_eq {n : ℕ} (c : Fin n → ℝ) (z : Fin n → sphere (0 : E) 1)
    {i j : Fin n} (hij : i ≠ j) (q₁ q₂ : sphere (0 : E) 1) :
    (∑ k, c k • (Function.update (Function.update z i q₁) j q₂ k : E)) =
      c i • (q₁ : E) + c j • (q₂ : E) +
        ∑ k ∈ (Finset.univ.erase i).erase j, c k • (z k : E) := by
  rw [sum_split_two (fun k ↦ c k • (Function.update (Function.update z i q₁) j q₂ k : E)) hij,
    Function.update_of_ne hij, Function.update_self, Function.update_self,
    sum_erase_erase_congr fun k hki hkj ↦ by
      rw [Function.update_of_ne hkj, Function.update_of_ne hki]]

/-- Exchangeability of the two independent uniform spherical vectors in a shifted two-sphere
moment integral. -/
private lemma integral_two_sphere_swap (v : E) {p : ℝ} (hp : 0 ≤ p) (c₁ c₂ : ℝ) :
    (∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
        ‖c₂ • (ξ₁ : E) + c₁ • (ξ₂ : E) + v‖ ^ p
          ∂uniformSphereMeasure E ∂uniformSphereMeasure E) =
      ∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
        ‖c₁ • (ξ₁ : E) + c₂ • (ξ₂ : E) + v‖ ^ p
          ∂uniformSphereMeasure E ∂uniformSphereMeasure E := by
  let μ := uniformSphereMeasure E
  have hc : Continuous (Function.uncurry fun ξ₁ ξ₂ : sphere (0 : E) 1 ↦
      ‖c₂ • (ξ₁ : E) + c₁ • (ξ₂ : E) + v‖ ^ p) := by
    change Continuous fun q : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
      ‖c₂ • (q.1 : E) + c₁ • (q.2 : E) + v‖ ^ p
    fun_prop
  rw [integral_integral_swap
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (ae_of_all _ fun ξ₁ ↦ integral_congr_ae (ae_of_all _ fun ξ₂ ↦ ?_))
  dsimp only
  rw [add_comm (c₂ • (ξ₂ : E)) (c₁ • (ξ₁ : E))]

/-- Fubini conditioning on all coordinates except two distinct indices `i ≠ j` under the product
uniform spherical measure, together with continuity of the inner two-sphere integral in `z`. -/
private lemma integral_pi_eq_integral_two_sphere [Nontrivial E] {n : ℕ} (c : Fin n → ℝ)
    {p : ℝ} (hp : 0 ≤ p) {i j : Fin n} (hij : i ≠ j) :
    let v : (Fin n → sphere (0 : E) 1) → E :=
      fun z ↦ ∑ k ∈ (Finset.univ.erase i).erase j, c k • (z k : E)
    Continuous (fun z : Fin n → sphere (0 : E) 1 ↦
      ∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
        ‖c i • (ξ₁ : E) + c j • (ξ₂ : E) + v z‖ ^ p
          ∂uniformSphereMeasure E ∂uniformSphereMeasure E) ∧
    (∫ z : Fin n → sphere (0 : E) 1, ‖∑ k, c k • (z k : E)‖ ^ p
        ∂Measure.pi (fun _ : Fin n ↦ uniformSphereMeasure E)) =
      ∫ z : Fin n → sphere (0 : E) 1,
        (∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
          ‖c i • (ξ₁ : E) + c j • (ξ₂ : E) + v z‖ ^ p
            ∂uniformSphereMeasure E ∂uniformSphereMeasure E)
        ∂Measure.pi (fun _ : Fin n ↦ uniformSphereMeasure E) := by
  intro v
  let μ := uniformSphereMeasure E
  have hprod_eq : ∀ z : Fin n → sphere (0 : E) 1,
      (∫ q : sphere (0 : E) 1 × sphere (0 : E) 1,
          ‖c i • (q.1 : E) + c j • (q.2 : E) + v z‖ ^ p ∂μ.prod μ) =
        ∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
          ‖c i • (ξ₁ : E) + c j • (ξ₂ : E) + v z‖ ^ p ∂μ ∂μ := fun z ↦
    integral_prod _
      ((by fun_prop : Continuous fun q : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
        ‖c i • (q.1 : E) + c j • (q.2 : E) + v z‖ ^ p).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
  refine ⟨?_, ?_⟩
  · have hrew : (fun z : Fin n → sphere (0 : E) 1 ↦
        ∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
          ‖c i • (ξ₁ : E) + c j • (ξ₂ : E) + v z‖ ^ p ∂μ ∂μ) =
        fun z ↦ ∫ q in Set.univ, ‖c i • (q.1 : E) + c j • (q.2 : E) + v z‖ ^ p ∂μ.prod μ := by
      ext z; rw [setIntegral_univ, hprod_eq z]
    rw [hrew]
    refine continuous_parametric_integral_of_continuous ?_ isCompact_univ
    have hjoint : Continuous fun r : (Fin n → sphere (0 : E) 1) ×
        sphere (0 : E) 1 × sphere (0 : E) 1 ↦
        c i • (r.2.1 : E) + c j • (r.2.2 : E) + v r.1 := by dsimp only [v]; fun_prop
    exact (continuous_norm.rpow_const fun _ ↦ Or.inr hp).comp hjoint
  · have hint_pi : Integrable (fun z : Fin n → sphere (0 : E) 1 ↦ ‖∑ k, c k • (z k : E)‖ ^ p)
        (Measure.pi fun _ : Fin n ↦ μ) :=
      integrable_of_continuous_pi (by fun_prop)
    rw [TauCeti.integral_pi_eq_integral_integral_update (fun _ : Fin n ↦ μ) hij hint_pi]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [← hprod_eq z]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    dsimp only
    rw [sum_update_update_eq c z hij q.1 q.2]

/-- Subquartic ($2 \le p \le 4$) weight averaging via Jensen's inequality: if $\sum_k a_k^2 = 1$
and $a_i^2 + a_j^2 = \sigma^2 > 0$ with $i \neq j$, then
$\mathbb{E}[(\|v(z)\|^2 + \sigma^2)^{(p - 4)/2}] \ge 1$. -/
private lemma one_le_integral_subquartic_weight {n : ℕ} (hd : 2 ≤ finrank ℝ E)
    {p : ℝ} (hp4 : p ≤ 4) {a : Fin n → ℝ} (ha_sum : ∑ k, a k ^ 2 = 1)
    {i j : Fin n} (hij : i ≠ j) {σ : ℝ} (hσ_sq : a i ^ 2 + a j ^ 2 = σ ^ 2) (hσ : 0 < σ) :
    1 ≤ ∫ z : Fin n → sphere (0 : E) 1,
      (‖∑ k ∈ (Finset.univ.erase i).erase j, a k • (z k : E)‖ ^ 2 + σ ^ 2) ^ ((p - 4) / 2)
        ∂Measure.pi (fun _ : Fin n ↦ uniformSphereMeasure E) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let π : Measure (Fin n → sphere (0 : E) 1) := Measure.pi (fun _ : Fin n ↦ uniformSphereMeasure E)
  set q : ℝ := (p - 4) / 2
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  let e : Fin n → ℝ := Function.update (Function.update a i 0) j 0
  have he_i : e i = 0 := by dsimp only [e]; rw [Function.update_of_ne hij, Function.update_self]
  have he_j : e j = 0 := Function.update_self _ _ _
  have he_other : ∀ k, k ≠ i → k ≠ j → e k = a k := fun k hki hkj ↦ by
    dsimp only [e]; rw [Function.update_of_ne hkj, Function.update_of_ne hki]
  have hv_eq : ∀ z : Fin n → sphere (0 : E) 1,
      (∑ k ∈ (Finset.univ.erase i).erase j, a k • (z k : E)) = ∑ k : Fin n, e k • (z k : E) :=
    fun z ↦ by
      rw [sum_split_two (fun k ↦ e k • (z k : E)) hij, he_i, he_j, zero_smul, zero_smul,
        zero_add, zero_add,
        sum_erase_erase_congr (f := fun k ↦ e k • (z k : E)) fun k hki hkj ↦ by
          rw [he_other k hki hkj]]
  have he_sum_sq : ∑ k : Fin n, e k ^ 2 = 1 - σ ^ 2 := by
    rw [sum_split_two (fun k ↦ e k ^ 2) hij, he_i, he_j,
      sum_erase_erase_congr fun k hki hkj ↦ by rw [he_other k hki hkj]]
    have ha_split := sum_split_two (fun k ↦ a k ^ 2) hij
    linarith [ha_sum, ha_split, hσ_sq]
  obtain ⟨hind, hξ⟩ := pi_coord_indep_and_law (E := E) n
  have hnorm_sq_int : ∫ z : Fin n → sphere (0 : E) 1,
      ‖∑ k ∈ (Finset.univ.erase i).erase j, a k • (z k : E)‖ ^ 2 ∂π = 1 - σ ^ 2 := by
    simp_rw [hv_eq]
    rw [integral_norm_sq_sum_smul_sphere (by omega) hind hξ e, he_sum_sq]
  let g : (Fin n → sphere (0 : E) 1) → ℝ :=
    fun z ↦ ‖∑ k ∈ (Finset.univ.erase i).erase j, a k • (z k : E)‖ ^ 2 + σ ^ 2
  have hg_ge : ∀ z, σ ^ 2 ≤ g z := fun z ↦ by
    have hnn : 0 ≤ ‖∑ k ∈ (Finset.univ.erase i).erase j, a k • (z k : E)‖ ^ 2 := sq_nonneg _
    dsimp only [g]; linarith
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hg_pow_cont : Continuous fun z ↦ (g z) ^ q :=
    hg_cont.rpow_const fun z ↦ Or.inl (hσ2.trans_le (hg_ge z)).ne'
  have hg_mean : ∫ z, g z ∂π = 1 := by
    dsimp only [g]
    rw [integral_add (integrable_of_continuous_pi (by fun_prop)) (integrable_const (σ ^ 2)),
      hnorm_sq_int, integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  have hjensen := (convexOn_rpow_Ici_of_nonpos (by dsimp only [q]; linarith) hσ2).map_integral_le
    (continuousOn_id.rpow_const fun y hy ↦ Or.inl (hσ2.trans_le (mem_Ici.mp hy)).ne')
    isClosed_Ici (ae_of_all _ hg_ge) (integrable_of_continuous_pi hg_cont)
    (integrable_of_continuous_pi hg_pow_cont)
  rw [hg_mean, Real.one_rpow] at hjensen
  exact hjensen

/-- Superquartic ($p > 4$) weight averaging via the universal spherical lower Khinchin inequality:
if $\sum_k a_k^2 = 1$ and $a_i^2 + a_j^2 = \sigma^2$ with $i \neq j$, then the inner expectation
$z \mapsto \mathbb{E}_\xi \|v(z) + \sigma \xi\|^{p - 4}$ is continuous and averages to at least
$77 / 100$. -/
private lemma lower_khinchin_integral_superquartic_weight {n : ℕ} (hd : 2 ≤ finrank ℝ E)
    {p : ℝ} (hp4 : 4 < p) {a : Fin n → ℝ} (ha_sum : ∑ k, a k ^ 2 = 1)
    {i j : Fin n} (hij : i ≠ j) {σ : ℝ} (hσ_sq : a i ^ 2 + a j ^ 2 = σ ^ 2) :
    Continuous (fun z : Fin n → sphere (0 : E) 1 ↦
      ∫ ξ : sphere (0 : E) 1,
        ‖(∑ k ∈ (Finset.univ.erase i).erase j, a k • (z k : E)) + σ • (ξ : E)‖ ^ (p - 4)
          ∂uniformSphereMeasure E) ∧
    (77 / 100 : ℝ) ≤ ∫ z : Fin n → sphere (0 : E) 1,
      (∫ ξ : sphere (0 : E) 1,
        ‖(∑ k ∈ (Finset.univ.erase i).erase j, a k • (z k : E)) + σ • (ξ : E)‖ ^ (p - 4)
          ∂uniformSphereMeasure E)
        ∂Measure.pi (fun _ : Fin n ↦ uniformSphereMeasure E) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let μ := uniformSphereMeasure E
  let π : Measure (Fin n → sphere (0 : E) 1) := Measure.pi (fun _ : Fin n ↦ μ)
  have hq_pos : 0 < p - 4 := sub_pos.mpr hp4
  refine ⟨?_, ?_⟩
  · have hrew : (fun z : Fin n → sphere (0 : E) 1 ↦
        ∫ ξ : sphere (0 : E) 1,
          ‖(∑ k ∈ (Finset.univ.erase i).erase j, a k • (z k : E)) + σ • (ξ : E)‖ ^ (p - 4) ∂μ) =
        fun z ↦ ∫ ξ in Set.univ,
          ‖(∑ k ∈ (Finset.univ.erase i).erase j, a k • (z k : E)) + σ • (ξ : E)‖ ^ (p - 4) ∂μ := by
      ext z; rw [setIntegral_univ]
    rw [hrew]
    refine continuous_parametric_integral_of_continuous ?_ isCompact_univ
    have hjoint : Continuous fun r : (Fin n → sphere (0 : E) 1) × sphere (0 : E) 1 ↦
        (∑ k ∈ (Finset.univ.erase i).erase j, a k • (r.1 k : E)) + σ • (r.2 : E) := by fun_prop
    exact (continuous_norm.rpow_const fun _ ↦ Or.inr hq_pos.le).comp hjoint
  · let d : Fin n → ℝ := Function.update (Function.update a i σ) j 0
    have hd_i : d i = σ := by dsimp only [d]; rw [Function.update_of_ne hij, Function.update_self]
    have hd_j : d j = 0 := Function.update_self _ _ _
    have hd_other : ∀ k, k ≠ i → k ≠ j → d k = a k := fun k hki hkj ↦ by
      dsimp only [d]; rw [Function.update_of_ne hkj, Function.update_of_ne hki]
    have hd_sum_sq : ∑ k : Fin n, d k ^ 2 = 1 := by
      rw [sum_split_two (fun k ↦ d k ^ 2) hij, hd_i, hd_j,
        sum_erase_erase_congr fun k hki hkj ↦ by rw [hd_other k hki hkj],
        ← ha_sum, sum_split_two (fun k ↦ a k ^ 2) hij]
      linarith [hσ_sq]
    have hpt : ∀ (z : Fin n → sphere (0 : E) 1) (ξ : sphere (0 : E) 1),
        (∑ k ∈ (Finset.univ.erase i).erase j, a k • (z k : E)) + σ • (ξ : E) =
          ∑ k : Fin n, d k • (Function.update z i ξ k : E) := fun z ξ ↦ by
      rw [sum_split_two (fun k ↦ d k • (Function.update z i ξ k : E)) hij, hd_i, hd_j,
        Function.update_self, zero_smul, add_zero,
        sum_erase_erase_congr (f := fun k ↦ d k • (Function.update z i ξ k : E)) fun k hki hkj ↦ by
          rw [hd_other k hki hkj, Function.update_of_ne hki],
        add_comm]
    have hh_int : Integrable (fun w : Fin n → sphere (0 : E) 1 ↦ ‖∑ k, d k • (w k : E)‖ ^ (p - 4))
        π :=
      integrable_of_continuous_pi ((continuous_norm.rpow_const fun _ ↦ Or.inr hq_pos.le).comp
        (by fun_prop))
    have hcollapse : ∫ z : Fin n → sphere (0 : E) 1,
        (∫ ξ : sphere (0 : E) 1,
          ‖(∑ k ∈ (Finset.univ.erase i).erase j, a k • (z k : E)) + σ • (ξ : E)‖ ^ (p - 4) ∂μ)
          ∂π =
        ∫ w : Fin n → sphere (0 : E) 1, ‖∑ k, d k • (w k : E)‖ ^ (p - 4) ∂π := by
      simp_rw [hpt]
      exact TauCeti.integral_integral_update_pi (fun _ : Fin n ↦ μ) i hh_int
    rw [hcollapse]
    obtain ⟨hind, hξ⟩ := pi_coord_indep_and_law (E := E) n
    simpa only [hd_sum_sq, Real.one_rpow, mul_one] using
      lower_khinchin_sphere hd hind hξ d hq_pos

/-- One-step product-space diagonal stability deficit bound: conditioning on the remaining
coordinates and integrating Lemma 6 (`two_sphere_robinHood_deficit_ge_of_le_four` /
`two_sphere_robinHood_deficit_ge_of_four_lt`) yields
$\tilde{c}_{p,d}(\delta(a) - \delta(a')) \le \mathbb{E}\|\sum_k a'_k \xi_k\|^p -
\mathbb{E}\|\sum_k a_k \xi_k\|^p$. -/
private lemma one_step_diagonal_deficit_pi {n : ℕ} (hd : 2 ≤ finrank ℝ E)
    {p : ℝ} (hp : 2 ≤ p) {a a' : Fin n → ℝ} {i j : Fin n} {b₁ b₂ σ : ℝ}
    (ha_sum : ∑ k, a k ^ 2 = 1) (hij : i ≠ j)
    (ha₁ : a i ≥ b₁) (hb : b₁ ≥ b₂) (hb₂ : b₂ ≥ a j) (ha₂ : 0 ≤ a j)
    (ha_sq : a i ^ 2 + a j ^ 2 = σ ^ 2) (hb_sq : b₁ ^ 2 + b₂ ^ 2 = σ ^ 2) (hσ : 0 < σ)
    (hswap : (a' i = b₁ ∧ a' j = b₂) ∨ (a' i = b₂ ∧ a' j = b₁))
    (hother : ∀ k, k ≠ i → k ≠ j → a' k = a k)
    (hdef : a i ^ 4 + a j ^ 4 - b₁ ^ 4 - b₂ ^ 4 = diagDeficit a - diagDeficit a') :
    sphericalDiagDeficitConst p (finrank ℝ E) * (diagDeficit a - diagDeficit a') ≤
      (∫ z : Fin n → sphere (0 : E) 1, ‖∑ k, a' k • (z k : E)‖ ^ p
          ∂Measure.pi (fun _ : Fin n ↦ uniformSphereMeasure E)) -
        ∫ z : Fin n → sphere (0 : E) 1, ‖∑ k, a k • (z k : E)‖ ^ p
          ∂Measure.pi (fun _ : Fin n ↦ uniformSphereMeasure E) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let μ := uniformSphereMeasure E
  let π : Measure (Fin n → sphere (0 : E) 1) := Measure.pi (fun _ : Fin n ↦ μ)
  have hp0 : 0 ≤ p := by linarith
  have hΔ4_nn : 0 ≤ a i ^ 4 + a j ^ 4 - b₁ ^ 4 - b₂ ^ 4 :=
    nonneg_pow_four_diff_of_robinHood ha₁ hb hb₂ ha₂ ha_sq hb_sq
  have hd_pos : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr (by omega)
  obtain ⟨hcont_a, hpi_a⟩ := integral_pi_eq_integral_two_sphere (E := E) a hp0 hij
  obtain ⟨hcont_a', hpi_a'⟩ := integral_pi_eq_integral_two_sphere (E := E) a' hp0 hij
  let v : (Fin n → sphere (0 : E) 1) → E :=
    fun z ↦ ∑ k ∈ (Finset.univ.erase i).erase j, a k • (z k : E)
  have htwo_a' : ∀ z : Fin n → sphere (0 : E) 1,
      (∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
          ‖a' i • (ξ₁ : E) + a' j • (ξ₂ : E) +
            ∑ k ∈ (Finset.univ.erase i).erase j, a' k • (z k : E)‖ ^ p ∂μ ∂μ) =
        ∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
          ‖b₁ • (ξ₁ : E) + b₂ • (ξ₂ : E) + v z‖ ^ p ∂μ ∂μ := fun z ↦ by
    rw [sum_erase_erase_congr fun k hki hkj ↦ by rw [hother k hki hkj]]
    rcases hswap with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact integral_two_sphere_swap (v z) hp0 b₁ b₂
  let rhs : (Fin n → sphere (0 : E) 1) → ℝ := fun z ↦
    (∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
        ‖a' i • (ξ₁ : E) + a' j • (ξ₂ : E) +
          ∑ k ∈ (Finset.univ.erase i).erase j, a' k • (z k : E)‖ ^ p ∂μ ∂μ) -
      ∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
        ‖a i • (ξ₁ : E) + a j • (ξ₂ : E) + v z‖ ^ p ∂μ ∂μ
  rw [hpi_a', hpi_a, ← integral_sub (integrable_of_continuous_pi hcont_a')
    (integrable_of_continuous_pi hcont_a), ← hdef]
  set Δ₄ : ℝ := a i ^ 4 + a j ^ 4 - b₁ ^ 4 - b₂ ^ 4
  have hint_sub : Integrable rhs π :=
    (integrable_of_continuous_pi hcont_a').sub (integrable_of_continuous_pi hcont_a)
  have hstep_int : ∀ (c m : ℝ) (w : (Fin n → sphere (0 : E) 1) → ℝ),
      0 ≤ c → Continuous w → m ≤ ∫ z, w z ∂π →
      sphericalDiagDeficitConst p (finrank ℝ E) * Δ₄ =
        ((1 / (finrank ℝ E : ℝ)) * Δ₄ * c) * m →
      (∀ z, (1 / (finrank ℝ E : ℝ)) * Δ₄ * (c * w z) ≤
        (∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
            ‖b₁ • (ξ₁ : E) + b₂ • (ξ₂ : E) + v z‖ ^ p ∂μ ∂μ) -
          ∫ ξ₁ : sphere (0 : E) 1, ∫ ξ₂ : sphere (0 : E) 1,
            ‖a i • (ξ₁ : E) + a j • (ξ₂ : E) + v z‖ ^ p ∂μ ∂μ) →
      sphericalDiagDeficitConst p (finrank ℝ E) * Δ₄ ≤ ∫ z, rhs z ∂π :=
    fun c m w hc hw havg hconst hpt ↦ by
      have hC_nn : 0 ≤ (1 / (finrank ℝ E : ℝ)) * Δ₄ * c :=
        mul_nonneg (mul_nonneg (by positivity) hΔ4_nn) hc
      calc sphericalDiagDeficitConst p (finrank ℝ E) * Δ₄
          = ((1 / (finrank ℝ E : ℝ)) * Δ₄ * c) * m := hconst
        _ ≤ ((1 / (finrank ℝ E : ℝ)) * Δ₄ * c) * ∫ z, w z ∂π :=
            mul_le_mul_of_nonneg_left havg hC_nn
        _ = ∫ z, (1 / (finrank ℝ E : ℝ)) * Δ₄ * (c * w z) ∂π := by
            rw [← integral_const_mul]
            exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)
        _ ≤ ∫ z, rhs z ∂π := integral_mono
            (integrable_of_continuous_pi (continuous_const.mul (continuous_const.mul hw)))
            hint_sub fun z ↦ by dsimp only [rhs]; rw [htwo_a' z]; exact hpt z
  rcases le_or_gt p 4 with hp4 | hp4
  · refine hstep_int (sphericalBetaConst p (finrank ℝ E)) 1
      (fun z ↦ (‖v z‖ ^ 2 + σ ^ 2) ^ ((p - 4) / 2)) (sphericalBetaConst_nonneg hd hp)
      (((continuous_norm.comp (by dsimp only [v]; fun_prop) |>.pow 2).add continuous_const)
        |>.rpow_const fun _ ↦
          Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hσ)).ne')
      (one_le_integral_subquartic_weight (E := E) hd hp4 ha_sum hij ha_sq hσ)
      (by rw [sphericalDiagDeficitConst_of_le_four hp4]; ring)
      (fun z ↦ two_sphere_robinHood_deficit_ge_of_le_four hd hp hp4 ha₁ hb hb₂ ha₂ ha_sq hb_sq
        hσ (v z))
  · obtain ⟨hwt_cont, havg⟩ :=
      lower_khinchin_integral_superquartic_weight (E := E) hd hp4 ha_sum hij ha_sq
    refine hstep_int (p * (p - 2) / 8) (77 / 100)
      (fun z ↦ ∫ ξ : sphere (0 : E) 1, ‖v z + σ • (ξ : E)‖ ^ (p - 4) ∂μ)
      (by nlinarith) hwt_cont havg
      (by rw [sphericalDiagDeficitConst_of_four_lt hp4]; ring)
      (fun z ↦ two_sphere_robinHood_deficit_ge_of_four_lt hd hp4 ha₁ hb hb₂ ha₂ ha_sq hb_sq
        hσ (v z))

end ProductSpaceStep

/-! ### 3. Theorem 2: Fixed-Length Diagonal Stability on Spheres -/

section TheoremTwo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Product-space diagonal stability inequality for nonnegative unit-$\ell_2$ weights, proved by
strong induction on the number of off-diagonal coordinates `a i ^ 2 ≠ 1 / n`. -/
private lemma khinchin_sphere_diagonal_deficit_pi {n : ℕ} (hd : 2 ≤ finrank ℝ E) (hn : 1 ≤ n)
    {p : ℝ} (hp : 2 ≤ p) {a : Fin n → ℝ} (ha_nn : ∀ i, 0 ≤ a i) (ha_sum : ∑ i, a i ^ 2 = 1) :
    sphericalDiagDeficitConst p (finrank ℝ E) * diagDeficit a ≤
      (∫ z : Fin n → sphere (0 : E) 1, ‖∑ i, ((Real.sqrt (n : ℝ))⁻¹) • (z i : E)‖ ^ p
          ∂Measure.pi (fun _ : Fin n ↦ uniformSphereMeasure E)) -
        ∫ z : Fin n → sphere (0 : E) 1, ‖∑ i, a i • (z i : E)‖ ^ p
          ∂Measure.pi (fun _ : Fin n ↦ uniformSphereMeasure E) := by
  classical
  let π : Measure (Fin n → sphere (0 : E) 1) := Measure.pi (fun _ : Fin n ↦ uniformSphereMeasure E)
  suffices h : ∀ k : ℕ, ∀ a : Fin n → ℝ,
      (∀ i, 0 ≤ a i) → (∑ i, a i ^ 2 = 1) →
      (Finset.univ.filter fun i : Fin n ↦ a i ^ 2 ≠ (n : ℝ)⁻¹).card = k →
      sphericalDiagDeficitConst p (finrank ℝ E) * diagDeficit a ≤
        (∫ z : Fin n → sphere (0 : E) 1, ‖∑ i, ((Real.sqrt (n : ℝ))⁻¹) • (z i : E)‖ ^ p ∂π) -
          ∫ z : Fin n → sphere (0 : E) 1, ‖∑ i, a i • (z i : E)‖ ^ p ∂π by
    exact h _ a ha_nn ha_sum rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a ha_nn ha_sum hcard
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have ha_eq : a = fun _ ↦ (Real.sqrt (n : ℝ))⁻¹ :=
        eq_inv_sqrt_of_filter_empty ha_nn hcard
      subst ha_eq
      have hdef_zero : diagDeficit (fun _ : Fin n ↦ (Real.sqrt (n : ℝ))⁻¹) = 0 := by
        rw [diagDeficit_def]
        refine Finset.sum_eq_zero fun _ _ ↦ ?_
        rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), one_div, sub_self, zero_pow two_ne_zero]
      rw [hdef_zero, mul_zero, sub_self]
    · rw [← hcard] at hk_pos
      obtain ⟨i_max, i_min, a', b₁, b₂, σ, hne, ha₁, hb, hb₂, ha₂, ha_sq, hb_sq, hσ,
        hswap, hother, ha'_nn, ha'_sum, hdef, hcard_lt⟩ :=
        exists_diagonal_step hn ha_nn ha_sum hk_pos
      have hstep := one_step_diagonal_deficit_pi (E := E) hd hp ha_sum hne ha₁ hb hb₂ ha₂
        ha_sq hb_sq hσ hswap hother hdef
      have htail := ih _ (hcard ▸ hcard_lt) a' ha'_nn ha'_sum rfl
      linarith

/-- **Theorem 2:**
Let $d = \mathrm{finrank}_{\mathbb{R}} E \ge 2$, let $\xi_1, \dots, \xi_n$ ($n \ge 2$) be
independent random vectors uniformly distributed on the unit Euclidean sphere $S(E)$, and let
$p \ge 2$. Then for every $a_1, \dots, a_n \in \mathbb{R}$ with $\sum_{j=1}^n a_j^2 = 1$,
$$
  \mathbb{E}\left\|\sum_{j=1}^n a_j \xi_j\right\|^p
  \le \mathbb{E}\left\|\sum_{j=1}^n \frac{1}{\sqrt{n}} \xi_j\right\|^p
    - \tilde{c}_{p,d} \sum_{j=1}^n \left(\frac{1}{n} - a_j^2\right)^2.
$$ -/
theorem khinchin_sphere_diagonal_deficit
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hd : 2 ≤ finrank ℝ E) (hn : 2 ≤ n) {ξ : Fin n → Ω → sphere (0 : E) 1}
    (hind : iIndepFun ξ P) (hξ : ∀ i, HasLaw (ξ i) (uniformSphereMeasure E) P)
    {p : ℝ} (hp : 2 ≤ p) {a : Fin n → ℝ} (ha : ∑ i, a i ^ 2 = 1) :
    ∫ ω, ‖∑ i, a i • (ξ i ω : E)‖ ^ p ∂P ≤
      (∫ ω, ‖∑ i, ((Real.sqrt (n : ℝ))⁻¹) • (ξ i ω : E)‖ ^ p ∂P) -
        sphericalDiagDeficitConst p (finrank ℝ E) * ∑ i, ((n : ℝ)⁻¹ - a i ^ 2) ^ 2 := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hp0 : 0 ≤ p := by linarith
  have hpi : HasLaw (fun ω i ↦ ξ i ω)
      (Measure.pi fun _ : Fin n ↦ uniformSphereMeasure E) P := hind.hasLaw_pi hξ
  let b : Fin n → ℝ := fun i ↦ |a i|
  have hb_sum : ∑ i, b i ^ 2 = 1 := by simpa only [b, sq_abs] using ha
  have hdef_eq : diagDeficit b = ∑ i, ((n : ℝ)⁻¹ - a i ^ 2) ^ 2 := by
    rw [diagDeficit_def]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [b, one_div, sq_abs]
  have hlaw_int : ∀ c : Fin n → ℝ,
      ∫ ω, ‖∑ i, c i • (ξ i ω : E)‖ ^ p ∂P =
        ∫ z : Fin n → sphere (0 : E) 1, ‖∑ i, c i • (z i : E)‖ ^ p
          ∂Measure.pi (fun _ : Fin n ↦ uniformSphereMeasure E) := fun c ↦
    hpi.integral_comp
      ((by fun_prop : Continuous fun z : Fin n → sphere (0 : E) 1 ↦
        ‖∑ i, c i • (z i : E)‖ ^ p).aestronglyMeasurable)
  have habs_eq : ∫ ω, ‖∑ i, a i • (ξ i ω : E)‖ ^ p ∂P =
      ∫ z : Fin n → sphere (0 : E) 1, ‖∑ i, b i • (z i : E)‖ ^ p
        ∂Measure.pi (fun _ : Fin n ↦ uniformSphereMeasure E) := by
    rw [← integral_rpow_norm_sum_smul_abs_eq hind hξ a p, hlaw_int b]
  have hdiag_eq := hlaw_int (fun _ ↦ (Real.sqrt (n : ℝ))⁻¹)
  have hmain := khinchin_sphere_diagonal_deficit_pi (E := E) hd (by omega : 1 ≤ n) hp
    (fun i ↦ abs_nonneg (a i)) hb_sum
  rw [habs_eq, hdiag_eq, ← hdef_eq]
  linarith

/-- Difference-form corollary of Theorem 2 expressed in terms of `diagDeficit`:
$\tilde{c}_{p,d}\,\delta(a) \le \mathbb{E}\|\sum_i n^{-1/2} \xi_i\|^p -
\mathbb{E}\|\sum_i a_i \xi_i\|^p$. -/
theorem khinchin_sphere_diagonal_deficit_diagDeficit
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hd : 2 ≤ finrank ℝ E) (hn : 2 ≤ n) {ξ : Fin n → Ω → sphere (0 : E) 1}
    (hind : iIndepFun ξ P) (hξ : ∀ i, HasLaw (ξ i) (uniformSphereMeasure E) P)
    {p : ℝ} (hp : 2 ≤ p) {a : Fin n → ℝ} (ha : ∑ i, a i ^ 2 = 1) :
    sphericalDiagDeficitConst p (finrank ℝ E) * diagDeficit a ≤
      (∫ ω, ‖∑ i, ((Real.sqrt (n : ℝ))⁻¹) • (ξ i ω : E)‖ ^ p ∂P) -
        ∫ ω, ‖∑ i, a i • (ξ i ω : E)‖ ^ p ∂P := by
  have h := khinchin_sphere_diagonal_deficit hd hn hind hξ hp ha
  have hdef : diagDeficit a = ∑ i, ((n : ℝ)⁻¹ - a i ^ 2) ^ 2 := by
    simp only [diagDeficit_def, one_div]
  rw [hdef]
  linarith

/-- **Theorem 2 (`\label{thm:main-diag}`, ambient spherical law form):**
for $d = \mathrm{finrank}_{\mathbb{R}} E \ge 2$, $n \ge 2$, independent random vectors
$\xi_1, \dots, \xi_n : \Omega \to E$ distributed according to `uniformSphereAmbientMeasure E`,
$p \ge 2$, and $\sum_{j=1}^n a_j^2 = 1$,
$$
  \mathbb{E}\left\|\sum_{j=1}^n a_j \xi_j\right\|^p
  \le \mathbb{E}\left\|\sum_{j=1}^n \frac{1}{\sqrt{n}} \xi_j\right\|^p
    - \tilde{c}_{p,d} \sum_{j=1}^n \left(\frac{1}{n} - a_j^2\right)^2.
$$ -/
theorem khinchin_sphere_diagonal_deficit_ambient
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hd : 2 ≤ finrank ℝ E) (hn : 2 ≤ n) {ξ : Fin n → Ω → E}
    (hind : iIndepFun ξ P) (hξ : ∀ i, HasLaw (ξ i) (uniformSphereAmbientMeasure E) P)
    {p : ℝ} (hp : 2 ≤ p) {a : Fin n → ℝ} (ha : ∑ i, a i ^ 2 = 1) :
    ∫ ω, ‖∑ i, a i • ξ i ω‖ ^ p ∂P ≤
      (∫ ω, ‖∑ i, ((Real.sqrt (n : ℝ))⁻¹) • ξ i ω‖ ^ p ∂P) -
        sphericalDiagDeficitConst p (finrank ℝ E) * ∑ i, ((n : ℝ)⁻¹ - a i ^ 2) ^ 2 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨u₀, hu₀⟩ := (NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1)).mpr zero_le_one
  have hf_meas : Measurable (fun x : E ↦ if ‖x‖ = 1 then x else u₀) :=
    Measurable.ite (measurableSet_eq_fun measurable_norm measurable_const)
      measurable_id measurable_const
  let proj : E → sphere (0 : E) 1 := fun x ↦ ⟨if ‖x‖ = 1 then x else u₀, by
    split_ifs with hx
    · exact mem_sphere_zero_iff_norm.mpr hx
    · exact hu₀⟩
  have hproj_meas : Measurable proj := hf_meas.subtype_mk
  let ξ' : Fin n → Ω → sphere (0 : E) 1 := fun i ω ↦ proj (ξ i ω)
  have hind' : iIndepFun ξ' P := hind.comp (fun _ ↦ proj) (fun _ ↦ hproj_meas)
  have hξ' : ∀ i, HasLaw (ξ' i) (uniformSphereMeasure E) P := fun i ↦ by
    refine ⟨hproj_meas.comp_aemeasurable (hξ i).aemeasurable, ?_⟩
    change P.map (proj ∘ ξ i) = uniformSphereMeasure E
    rw [← AEMeasurable.map_map_of_aemeasurable hproj_meas.aemeasurable (hξ i).aemeasurable,
      (hξ i).map_eq, uniformSphereAmbientMeasure_def,
      Measure.map_map hproj_meas measurable_subtype_coe]
    have hid : proj ∘ (Subtype.val : sphere (0 : E) 1 → E) = id := by
      funext u
      exact Subtype.ext (by simp only [Function.comp_def, id_eq, proj, norm_eq_of_mem_sphere,
        ↓reduceIte])
    rw [hid, Measure.map_id]
  have hae : ∀ᵐ ω ∂P, ∀ i, (ξ' i ω : E) = ξ i ω := by
    rw [ae_all_iff]
    intro i
    have h1 : ∀ᵐ x ∂P.map (ξ i), ‖x‖ = 1 :=
      (hξ i).map_eq.symm ▸ ae_norm_eq_one_uniformSphereAmbientMeasure
    filter_upwards [ae_of_ae_map (hξ i).aemeasurable h1] with ω hω
    simp only [ξ', proj, hω, ↓reduceIte]
  have hint_eq : ∀ c : Fin n → ℝ,
      ∫ ω, ‖∑ i, c i • (ξ' i ω : E)‖ ^ p ∂P = ∫ ω, ‖∑ i, c i • ξ i ω‖ ^ p ∂P := fun c ↦ by
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    simp only [hω]
  rw [← hint_eq a, ← hint_eq (fun _ ↦ (Real.sqrt (n : ℝ))⁻¹)]
  exact khinchin_sphere_diagonal_deficit hd hn hind' hξ' hp ha

/-- **Theorem 2 ($p = 2$ equality case):** when $p = 2$, $\tilde{c}_{2,d} = 0$ and both sides
equal $\sum_{j=1}^n a_j^2 = 1$, so equality holds in Theorem 2. -/
theorem khinchin_sphere_diagonal_deficit_eq_of_two
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hd : 2 ≤ finrank ℝ E) (hn : 2 ≤ n) {ξ : Fin n → Ω → sphere (0 : E) 1}
    (hind : iIndepFun ξ P) (hξ : ∀ i, HasLaw (ξ i) (uniformSphereMeasure E) P)
    {a : Fin n → ℝ} (ha : ∑ i, a i ^ 2 = 1) :
    ∫ ω, ‖∑ i, a i • (ξ i ω : E)‖ ^ (2 : ℝ) ∂P =
      (∫ ω, ‖∑ i, ((Real.sqrt (n : ℝ))⁻¹) • (ξ i ω : E)‖ ^ (2 : ℝ) ∂P) -
        sphericalDiagDeficitConst 2 (finrank ℝ E) * ∑ i, ((n : ℝ)⁻¹ - a i ^ 2) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  simp_rw [Real.rpow_two]
  have h1 : ∫ ω, ‖∑ i, a i • (ξ i ω : E)‖ ^ 2 ∂P = 1 := by
    rw [integral_norm_sq_sum_smul_sphere (by omega) hind hξ a, ha]
  have h2 : ∫ ω, ‖∑ i, ((Real.sqrt (n : ℝ))⁻¹) • (ξ i ω : E)‖ ^ 2 ∂P = 1 := by
    rw [integral_norm_sq_sum_smul_sphere (by omega) hind hξ (fun _ ↦ (Real.sqrt (n : ℝ))⁻¹)]
    simp only [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
  rw [h1, h2, sphericalDiagDeficitConst_two, zero_mul, sub_zero]

end TheoremTwo

/-! ### 4. Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- Normalization and exact diagonal deficit for the non-diagonal witness vector
$a = (1/\sqrt{2}, 1/2, 1/2) \in \mathbb{R}^3$: $\sum_i a_i^2 = 1$ and $\delta(a) = 1/24$. -/
private lemma witness_weights_norm_and_deficit :
    (∑ i : Fin 3, (![(Real.sqrt 2)⁻¹, (1 / 2 : ℝ), (1 / 2 : ℝ)] i) ^ 2 = 1) ∧
    (∑ i : Fin 3, ((3 : ℝ)⁻¹ - (![(Real.sqrt 2)⁻¹, (1 / 2 : ℝ), (1 / 2 : ℝ)] i) ^ 2) ^ 2 =
      1 / 24) := by
  have hsqrt2 : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt zero_le_two, one_div]
  constructor <;>
    (simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, hsqrt2]; norm_num)

/-- Intended-domain non-vacuity witness for Theorem 2 in the subquartic regime ($d = 3$,
$E = \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;3)$, $n = 3$, $p = 3$,
$a = (1/\sqrt{2}, 1/2, 1/2)$): all hypotheses of `khinchin_sphere_diagonal_deficit` hold jointly,
the diagonal deficit term is strictly positive ($\tilde{c}_{3,3}\delta(a) = 1/180 > 0$), and the
diagonal stability bound holds. -/
theorem theorem2_intended_domain_witness_subquartic :
    let E := EuclideanSpace ℝ (Fin 3)
    let P : Measure (Fin 3 → sphere (0 : E) 1) :=
      Measure.pi (fun _ : Fin 3 ↦ uniformSphereMeasure E)
    let ξ : Fin 3 → (Fin 3 → sphere (0 : E) 1) → sphere (0 : E) 1 := fun i ω ↦ ω i
    let a : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, (1 / 2 : ℝ), (1 / 2 : ℝ)]
    2 ≤ finrank ℝ E ∧
      iIndepFun ξ P ∧
      (∀ i, HasLaw (ξ i) (uniformSphereMeasure E) P) ∧
      (∑ i : Fin 3, a i ^ 2 = 1) ∧
      0 < sphericalDiagDeficitConst 3 (finrank ℝ E) * ∑ i : Fin 3, ((3 : ℝ)⁻¹ - a i ^ 2) ^ 2 ∧
      ∫ ω, ‖∑ i : Fin 3, a i • (ξ i ω : E)‖ ^ (3 : ℝ) ∂P ≤
        (∫ ω, ‖∑ i : Fin 3, ((Real.sqrt (3 : ℝ))⁻¹) • (ξ i ω : E)‖ ^ (3 : ℝ) ∂P) -
          sphericalDiagDeficitConst 3 (finrank ℝ E) * ∑ i : Fin 3, ((3 : ℝ)⁻¹ - a i ^ 2) ^ 2 := by
  intro E P ξ a
  have hd : 2 ≤ finrank ℝ E := by simp [E]
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨hind, hξ⟩ := pi_coord_indep_and_law (E := E) 3
  obtain ⟨ha_sum, ha_def⟩ := witness_weights_norm_and_deficit
  have hpos : 0 < sphericalDiagDeficitConst 3 (finrank ℝ E) *
      ∑ i : Fin 3, ((3 : ℝ)⁻¹ - a i ^ 2) ^ 2 := by
    rw [ha_def]
    exact mul_pos (sphericalDiagDeficitConst_pos hd (by norm_num)) (by norm_num)
  exact ⟨hd, hind, hξ, ha_sum, hpos,
    khinchin_sphere_diagonal_deficit hd (by norm_num : 2 ≤ 3) hind hξ (by norm_num : (2 : ℝ) ≤ 3)
      ha_sum⟩

/-- Intended-domain non-vacuity witness for Theorem 2 in the superquartic regime ($d = 3$,
$E = \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;3)$, $n = 3$, $p = 5$,
$a = (1/\sqrt{2}, 1/2, 1/2)$): all hypotheses of `khinchin_sphere_diagonal_deficit` hold jointly,
the diagonal deficit term is strictly positive ($\tilde{c}_{5,3}\delta(a) = 77/3840 > 0$), and the
diagonal stability bound holds. -/
theorem theorem2_intended_domain_witness_superquartic :
    let E := EuclideanSpace ℝ (Fin 3)
    let P : Measure (Fin 3 → sphere (0 : E) 1) :=
      Measure.pi (fun _ : Fin 3 ↦ uniformSphereMeasure E)
    let ξ : Fin 3 → (Fin 3 → sphere (0 : E) 1) → sphere (0 : E) 1 := fun i ω ↦ ω i
    let a : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, (1 / 2 : ℝ), (1 / 2 : ℝ)]
    2 ≤ finrank ℝ E ∧
      iIndepFun ξ P ∧
      (∀ i, HasLaw (ξ i) (uniformSphereMeasure E) P) ∧
      (∑ i : Fin 3, a i ^ 2 = 1) ∧
      0 < sphericalDiagDeficitConst 5 (finrank ℝ E) * ∑ i : Fin 3, ((3 : ℝ)⁻¹ - a i ^ 2) ^ 2 ∧
      ∫ ω, ‖∑ i : Fin 3, a i • (ξ i ω : E)‖ ^ (5 : ℝ) ∂P ≤
        (∫ ω, ‖∑ i : Fin 3, ((Real.sqrt (3 : ℝ))⁻¹) • (ξ i ω : E)‖ ^ (5 : ℝ) ∂P) -
          sphericalDiagDeficitConst 5 (finrank ℝ E) * ∑ i : Fin 3, ((3 : ℝ)⁻¹ - a i ^ 2) ^ 2 := by
  intro E P ξ a
  have hd : 2 ≤ finrank ℝ E := by simp [E]
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨hind, hξ⟩ := pi_coord_indep_and_law (E := E) 3
  obtain ⟨ha_sum, ha_def⟩ := witness_weights_norm_and_deficit
  have hpos : 0 < sphericalDiagDeficitConst 5 (finrank ℝ E) *
      ∑ i : Fin 3, ((3 : ℝ)⁻¹ - a i ^ 2) ^ 2 := by
    rw [ha_def]
    exact mul_pos (sphericalDiagDeficitConst_pos hd (by norm_num)) (by norm_num)
  exact ⟨hd, hind, hξ, ha_sum, hpos,
    khinchin_sphere_diagonal_deficit hd (by norm_num : 2 ≤ 3) hind hξ (by norm_num : (2 : ℝ) ≤ 5)
      ha_sum⟩

end Witnesses

end Papers.arxiv_2506_22040

end

end

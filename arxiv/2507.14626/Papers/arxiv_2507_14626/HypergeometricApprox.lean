module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder, Archi Roy, "Elephant
   random walks with multiple extractions and general reinforcement functions",
   arXiv:2507.14626, https://arxiv.org/abs/2507.14626, DOI:
   https://doi.org/10.1007/s10959-025-01471-4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14626.WithReplacementGrowingAS
public import Mathlib.Topology.ContinuousMap.Basic

import PaperLib.Probability.Distributions.HypergeometricSampling
import TauCeti.Probability.Distributions.Hypergeometric.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hypergeometric Drift Approximation and Gonska–Tachev Theorem (`HypergeometricApprox`)

Formalizes the least concave majorant `\tilde{ω}(f, ε)` of the modulus of continuity on `[0, 1]`,
the repaired Gonska–Tachev second-order Voronovskaja estimate for positive linear functionals and
operators preserving `1` and `e₁` (Theorem 5.7, `\label{thm:approx_F_{n}_k(n)_grows}`), and the
quantitative approximation bounds comparing the without-replacement transition function `F_n` to
both `H` (`\eqref{without_replacement_function_approximation_error}` and Ehm's total-variation
bound) and the limiting reinforcement `\hat{g}` (`\eqref{F_{n}_approximation_error}`).

## Main declarations

* `Papers.arxiv_2507_14626.leastConcaveMajorant`: least concave majorant `\tilde{ω}(f, ε)` on
  `[0, 1]` (`\eqref{least_concave_majorant}`).
* `Papers.arxiv_2507_14626.abs_posLinearFunctional_sub_taylor_le`,
  `Papers.arxiv_2507_14626.thm_approx_F_n_k_n_grows`: repaired Gonska–Tachev estimate
  (`\label{thm:approx_F_{n}_k(n)_grows}`, `\eqref{general_linear_operator}`).
* `Papers.arxiv_2507_14626.abs_prod_sub_prod_le`: product-difference inequality
  (`\eqref{difference_of_products}`).
* `Papers.arxiv_2507_14626.abs_hypergeomDrift_sub_driftPoly_grid_le`,
  `Papers.arxiv_2507_14626.abs_hypergeomDrift_grid_le_one`: total-variation grid bound
  `|F_n(x) - H_k(x)| ≤ 2 k / n` and `|F_n(x)| ≤ 1`.
* `Papers.arxiv_2507_14626.abs_hypergeomDrift_sub_driftPoly_of_interior_le`: interior error
  bound `\eqref{without_replacement_function_approximation_error}` and endpoint identities.
* `Papers.arxiv_2507_14626.abs_hypergeomDrift_sub_scaledReinforcement_grid_le`: `C^2` grid
  approximation error `\eqref{F_{n}_approximation_error}` and `(3 / 4) |2p - 1| M₂ / k` bound.

## Source correspondence

* `Revision_first_draft.tex`:
  - `\eqref{difference_of_products}`: `abs_prod_sub_prod_le`.
  - `\eqref{without_replacement_function_approximation_error}`:
    `abs_hypergeomDrift_sub_driftPoly_of_interior_le`.
  - `\label{thm:approx_F_{n}_k(n)_grows}`, `\eqref{general_linear_operator}`,
    `\eqref{least_concave_majorant}`: `leastConcaveMajorant`, `thm_approx_F_n_k_n_grows`.
  - `\eqref{F_{n}_approximation_error}`: `abs_hypergeomDrift_sub_scaledReinforcement_grid_le`.

## Formalization notes

* In Theorem 5.7 (`\label{thm:approx_F_{n}_k(n)_grows}`), the source assumes only that `L` is a
  positive linear operator, omitting the required reproduction conditions `L(e₀) = e₀` (`L 1 = 1`)
  and `L(e₁) = e₁`; `thm_approx_F_n_k_n_grows` includes both hypotheses (see
  `thm_approx_F_n_k_n_grows_counterexample`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2507_14626

noncomputable section

/-! ### Least Concave Majorant of the Modulus of Continuity -/

private noncomputable def lcmSecant (f : ℝ → ℝ) (x y ε : ℝ) : ℝ :=
  ((ε - x) * modulusContUnit f y + (y - ε) * modulusContUnit f x) / (y - x)

private def lcmSet (f : ℝ → ℝ) (ε : ℝ) : Set ℝ :=
  {r : ℝ | ∃ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1,
    x ≤ ε ∧ ε ≤ y ∧ x ≠ y ∧ r = lcmSecant f x y ε}

/-- Least concave majorant `\tilde{ω}(f, ε)` of the modulus of continuity `ω(f, ·)` on
`[0, 1]`, defined in `\eqref{least_concave_majorant}`. -/
def leastConcaveMajorant (f : ℝ → ℝ) (ε : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1,
    x ≤ ε ∧ ε ≤ y ∧ x ≠ y ∧
      r = ((ε - x) * modulusContUnit f y + (y - ε) * modulusContUnit f x) / (y - x)}

theorem leastConcaveMajorant_def (f : ℝ → ℝ) (ε : ℝ) :
    leastConcaveMajorant f ε =
      sSup {r : ℝ | ∃ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1,
        x ≤ ε ∧ ε ≤ y ∧ x ≠ y ∧
          r = ((ε - x) * modulusContUnit f y + (y - ε) * modulusContUnit f x) / (y - x)} := by
  unfold leastConcaveMajorant; rfl

private lemma leastConcaveMajorant_eq_sSup_lcmSet (f : ℝ → ℝ) (ε : ℝ) :
    leastConcaveMajorant f ε = sSup (lcmSet f ε) :=
  leastConcaveMajorant_def f ε

private lemma modulusContUnit_of_nonpos (f : ℝ → ℝ) {δ : ℝ} (hδ : δ ≤ 0) :
    modulusContUnit f δ = 0 := by
  rw [modulusContUnit_def]
  have hempty :
      {r : ℝ | ∃ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1, |x - y| < δ ∧ r = |f x - f y|} = ∅ := by
    ext r; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro x _ y _ hlt _; linarith [abs_nonneg (x - y)]
  rw [hempty, Real.sSup_empty]

private lemma modulusContUnit_bddAbove_of_bound {f : ℝ → ℝ} {M : ℝ}
    (hM : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M) (δ : ℝ) :
    BddAbove
      {r : ℝ | ∃ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1, |x - y| < δ ∧ r = |f x - f y|} :=
  ⟨2 * M, fun _ ⟨x, hx, y, hy, _, hr⟩ ↦
    hr ▸ (abs_sub _ _).trans (by linarith [hM x hx, hM y hy])⟩

private lemma modulusContUnit_le_two_mul {f : ℝ → ℝ} {M : ℝ}
    (hM : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M) (δ : ℝ) :
    modulusContUnit f δ ≤ 2 * M := by
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  by_cases hδ : δ ≤ 0
  · rw [modulusContUnit_of_nonpos f hδ]; positivity
  · push Not at hδ; rw [modulusContUnit_def]
    refine csSup_le ⟨0, 0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩,
      by simpa using hδ, by simp⟩ ?_
    rintro r ⟨x, hx, y, hy, _, rfl⟩; exact (abs_sub _ _).trans (by linarith [hM x hx, hM y hy])

private lemma exists_bound_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨max M 0, le_max_right _ _, fun x hx ↦
    (by simpa [Real.norm_eq_abs] using hM x hx : |f x| ≤ M).trans (le_max_left _ _)⟩

private lemma modulusContUnit_nonneg_all {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (δ : ℝ) :
    0 ≤ modulusContUnit f δ := by
  by_cases hδ : δ ≤ 0
  · rw [modulusContUnit_of_nonpos f hδ]
  · push Not at hδ; exact modulusContUnit_nonneg hf hδ

private lemma monotone_modulusContUnit {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    Monotone (modulusContUnit f) := by
  intro δ₁ δ₂ hδ
  by_cases h1 : δ₁ ≤ 0
  · rw [modulusContUnit_of_nonpos f h1]; exact modulusContUnit_nonneg_all hf δ₂
  · push Not at h1; obtain ⟨M, _, hM⟩ := exists_bound_of_continuousOn hf
    rw [modulusContUnit_def, modulusContUnit_def]
    refine csSup_le_csSup (modulusContUnit_bddAbove_of_bound hM δ₂)
      ⟨0, 0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, by simpa using h1, by simp⟩ ?_
    rintro r ⟨x, hx, y, hy, hxy, rfl⟩; exact ⟨x, hx, y, hy, lt_of_lt_of_le hxy hδ, rfl⟩

private lemma lcmSet_nonempty (f : ℝ → ℝ) {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) :
    (lcmSet f ε).Nonempty :=
  ⟨lcmSecant f 0 1 ε, 0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩,
    hε.1, hε.2, zero_ne_one, rfl⟩

private lemma lcmSet_le_of_bound {f : ℝ → ℝ} {B : ℝ}
    (hf : ∀ δ : ℝ, modulusContUnit f δ ≤ B) {ε r : ℝ} (hr : r ∈ lcmSet f ε) : r ≤ B := by
  rcases hr with ⟨x, _, y, _, hxε, hεy, hne, rfl⟩
  rw [lcmSecant, div_le_iff₀ (sub_pos.mpr (lt_of_le_of_ne (hxε.trans hεy) hne))]
  nlinarith [sub_nonneg.mpr hxε, sub_nonneg.mpr hεy, hf y, hf x]

private lemma lcmSet_bddAbove_of_bound {f : ℝ → ℝ} {B : ℝ}
    (hf : ∀ δ : ℝ, modulusContUnit f δ ≤ B) (ε : ℝ) : BddAbove (lcmSet f ε) :=
  ⟨B, fun _ hr ↦ lcmSet_le_of_bound hf hr⟩

@[simp]
theorem leastConcaveMajorant_zero (f : ℝ → ℝ) : leastConcaveMajorant f 0 = 0 := by
  rw [leastConcaveMajorant_eq_sSup_lcmSet]
  have hmem : (0 : ℝ) ∈ lcmSet f 0 := ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩,
    le_rfl, zero_le_one, zero_ne_one, by simp [lcmSecant, modulusContUnit_of_nonpos f le_rfl]⟩
  have hle : ∀ r ∈ lcmSet f 0, r = 0 := by
    rintro r ⟨x, hx, y, _, hx0, _, _, rfl⟩; obtain rfl : x = 0 := le_antisymm hx0 hx.1
    simp [lcmSecant, modulusContUnit_of_nonpos f le_rfl]
  exact le_antisymm (csSup_le ⟨0, hmem⟩ fun r hr ↦ (hle r hr).le)
    (le_csSup ⟨0, fun r hr ↦ (hle r hr).le⟩ hmem)

theorem leastConcaveMajorant_le_two_mul {f : ℝ → ℝ} {M : ℝ}
    (hM : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M) (ε : ℝ) : leastConcaveMajorant f ε ≤ 2 * M := by
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  rw [leastConcaveMajorant_eq_sSup_lcmSet]
  by_cases hε : (lcmSet f ε).Nonempty
  · exact csSup_le hε fun _ hr ↦ lcmSet_le_of_bound (modulusContUnit_le_two_mul hM) hr
  · rw [Set.not_nonempty_iff_eq_empty.mp hε, Real.sSup_empty]; positivity

theorem modulusContUnit_le_leastConcaveMajorant {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) :
    modulusContUnit f ε ≤ leastConcaveMajorant f ε := by
  rcases eq_or_lt_of_le hε.1 with rfl | hε0
  · simp [modulusContUnit_of_nonpos f le_rfl]
  · obtain ⟨M, _, hM⟩ := exists_bound_of_continuousOn hf
    rw [leastConcaveMajorant_eq_sSup_lcmSet]
    exact le_csSup (lcmSet_bddAbove_of_bound (modulusContUnit_le_two_mul hM) ε)
      ⟨0, ⟨le_rfl, zero_le_one⟩, ε, hε, hε.1, le_rfl, hε0.ne, by simp [lcmSecant, hε0.ne']⟩

theorem leastConcaveMajorant_nonneg {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) : 0 ≤ leastConcaveMajorant f ε :=
  (modulusContUnit_nonneg_all hf ε).trans (modulusContUnit_le_leastConcaveMajorant hf hε)

theorem monotoneOn_leastConcaveMajorant {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    MonotoneOn (leastConcaveMajorant f) (Icc 0 1) := by
  intro ε₁ hε₁ ε₂ hε₂ hle; obtain ⟨M, _, hM⟩ := exists_bound_of_continuousOn hf
  rw [leastConcaveMajorant_eq_sSup_lcmSet]; refine csSup_le (lcmSet_nonempty f hε₁) ?_
  rintro r ⟨x, hx, y, hy, hx1, h1y, hne, rfl⟩
  have hxy : 0 < y - x := sub_pos.mpr (lt_of_le_of_ne (hx1.trans h1y) hne)
  have hω_mono := monotone_modulusContUnit hf (hx1.trans h1y)
  rcases le_total ε₂ y with h2y | hy2
  · have hstep : lcmSecant f x y ε₁ ≤ lcmSecant f x y ε₂ := by
      simp only [lcmSecant]; refine div_le_div_of_nonneg_right ?_ hxy.le
      have hdiff : (ε₂ - x) * modulusContUnit f y + (y - ε₂) * modulusContUnit f x -
          ((ε₁ - x) * modulusContUnit f y + (y - ε₁) * modulusContUnit f x) =
          (ε₂ - ε₁) * (modulusContUnit f y - modulusContUnit f x) := by ring
      linarith [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hω_mono)]
    refine hstep.trans ?_
    rw [leastConcaveMajorant_eq_sSup_lcmSet]
    exact le_csSup (lcmSet_bddAbove_of_bound (modulusContUnit_le_two_mul hM) ε₂)
      ⟨x, hx, y, hy, hx1.trans hle, h2y, hne, rfl⟩
  · have hstep : lcmSecant f x y ε₁ ≤ modulusContUnit f y := by
      rw [lcmSecant, div_le_iff₀ hxy]; nlinarith [sub_nonneg.mpr hx1, sub_nonneg.mpr h1y, hω_mono]
    exact hstep.trans ((monotone_modulusContUnit hf hy2).trans
      (modulusContUnit_le_leastConcaveMajorant hf hε₂))

private lemma weighted_sum_modulusContUnit_le_leastConcaveMajorant {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) {ι : Type*} (s : Finset ι)
    (w u : ι → ℝ) (hw0 : ∀ k ∈ s, 0 ≤ w k) (hu : ∀ k ∈ s, u k ∈ Icc (0 : ℝ) 1)
    (hw1 : ∑ k ∈ s, w k = 1) {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1)
    (hmean : ∑ k ∈ s, w k * u k = ε) :
    ∑ k ∈ s, w k * modulusContUnit f (u k) ≤ leastConcaveMajorant f ε := by
  classical
  obtain ⟨M, _, hM⟩ := exists_bound_of_continuousOn hf
  let L := s.filter (fun k ↦ u k < ε)
  let Eq := s.filter (fun k ↦ u k = ε)
  let R := s.filter (fun k ↦ ε < u k)
  have hLE : Disjoint L Eq := Finset.disjoint_filter.mpr fun k _ h1 h2 ↦ h1.ne h2
  have hLER : Disjoint (L ∪ Eq) R := Finset.disjoint_left.mpr fun k hk hR ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, L, Eq, R] at hk hR
    rcases hk with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith [hR.2]
  have hunion : s = L ∪ Eq ∪ R := by
    ext k; simp only [Finset.mem_union, Finset.mem_filter, L, Eq, R]
    refine ⟨fun hk ↦ ?_, by rintro ((⟨hk, _⟩ | ⟨hk, _⟩) | ⟨hk, _⟩) <;> exact hk⟩
    rcases lt_trichotomy (u k) ε with h | h | h
    · exact Or.inl (Or.inl ⟨hk, h⟩)
    · exact Or.inl (Or.inr ⟨hk, h⟩)
    · exact Or.inr ⟨hk, h⟩
  have hsplit (g : ι → ℝ) :
      ∑ k ∈ s, g k = (∑ k ∈ L, g k) + (∑ k ∈ Eq, g k) + ∑ k ∈ R, g k := by
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hLER, Finset.sum_union hLE]
  let A : ℝ := ∑ i ∈ L, w i * (ε - u i)
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i hi ↦
    mul_nonneg (hw0 i (Finset.mem_filter.mp hi).1) (sub_nonneg.mpr (Finset.mem_filter.mp hi).2.le)
  have hbal : A = ∑ j ∈ R, w j * (u j - ε) := by
    have hzero : ∑ k ∈ s, w k * (u k - ε) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmean, hw1, one_mul, sub_self]
    rw [hsplit] at hzero
    have hEq0 : ∑ k ∈ Eq, w k * (u k - ε) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2, sub_self, mul_zero]
    have hL_neg : ∑ i ∈ L, w i * (u i - ε) = -A := by
      dsimp [A]; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  by_cases hA0 : A = 0
  · have hL0 : ∀ i ∈ L, w i = 0 := fun i hi ↦ by
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
        mul_nonneg (hw0 j (Finset.mem_filter.mp hj).1)
          (sub_nonneg.mpr (Finset.mem_filter.mp hj).2.le)).mp hA0 i hi
      exact (mul_eq_zero.mp hterm).resolve_right
        (sub_ne_zero.mpr (Finset.mem_filter.mp hi).2.ne')
    have hR0 : ∀ j ∈ R, w j = 0 := fun j hj ↦ by
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun r hr ↦
        mul_nonneg (hw0 r (Finset.mem_filter.mp hr).1)
          (sub_nonneg.mpr (Finset.mem_filter.mp hr).2.le)).mp (hbal ▸ hA0) j hj
      exact (mul_eq_zero.mp hterm).resolve_right
        (sub_ne_zero.mpr (Finset.mem_filter.mp hj).2.ne')
    have hEq1 : ∑ k ∈ Eq, w k = 1 := by
      have hs := hsplit w
      rw [hw1, Finset.sum_eq_zero hL0, Finset.sum_eq_zero hR0] at hs; linarith
    have hLsum : ∑ i ∈ L, w i * modulusContUnit f (u i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hL0 i hi, zero_mul]
    have hRsum : ∑ j ∈ R, w j * modulusContUnit f (u j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hR0 j hj, zero_mul]
    rw [hsplit, hLsum, hRsum, zero_add, add_zero]
    calc ∑ k ∈ Eq, w k * modulusContUnit f (u k)
        = ∑ k ∈ Eq, w k * modulusContUnit f ε :=
          Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
      _ = modulusContUnit f ε := by rw [← Finset.sum_mul, hEq1, one_mul]
      _ ≤ leastConcaveMajorant f ε := modulusContUnit_le_leastConcaveMajorant hf hε
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hsec : ∀ i ∈ L, ∀ j ∈ R,
        lcmSecant f (u i) (u j) ε ≤ leastConcaveMajorant f ε := fun i hi j hj ↦ by
      have hi' := Finset.mem_filter.mp hi; have hj' := Finset.mem_filter.mp hj
      rw [leastConcaveMajorant_eq_sSup_lcmSet]
      exact le_csSup (lcmSet_bddAbove_of_bound (modulusContUnit_le_two_mul hM) ε)
        ⟨u i, hu i hi'.1, u j, hu j hj'.1, hi'.2.le, hj'.2.le, (hi'.2.trans hj'.2).ne, rfl⟩
    have hpair_eq :
        (∑ i ∈ L, w i * modulusContUnit f (u i)) + (∑ j ∈ R, w j * modulusContUnit f (u j)) =
          ∑ i ∈ L, ∑ j ∈ R, (w i * w j * (u j - u i) / A) * lcmSecant f (u i) (u j) ε := by
      have hterm : ∀ i ∈ L, ∀ j ∈ R,
          (w i * w j * (u j - u i) / A) * lcmSecant f (u i) (u j) ε =
            (w i * (ε - u i) / A) * (w j * modulusContUnit f (u j)) +
            (w j * (u j - ε) / A) * (w i * modulusContUnit f (u i)) := fun i hi j hj ↦ by
        have hne : u j - u i ≠ 0 :=
          sub_ne_zero.mpr ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2).ne'
        simp only [lcmSecant]; field_simp [hA_pos.ne', hne]
      rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hterm i hi j hj]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_comm (s := L) (t := R)]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div,
        show ∑ i ∈ L, w i * (ε - u i) = A from rfl, ← hbal, div_self hA_pos.ne', one_mul,
        add_comm]
    have hwt_sum :
        ∑ i ∈ L, ∑ j ∈ R, w i * w j * (u j - u i) / A = (∑ i ∈ L, w i) + (∑ j ∈ R, w j) := by
      have hterm : ∀ i ∈ L, ∀ j ∈ R, w i * w j * (u j - u i) / A =
          w i * (w j * (u j - ε) / A) + (w i * (ε - u i) / A) * w j := fun i _ j _ ↦ by
        field_simp [hA_pos.ne']; ring
      rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hterm i hi j hj]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div,
        ← hbal, show ∑ i ∈ L, w i * (ε - u i) = A from rfl, div_self hA_pos.ne', mul_one, one_mul]
    have hpair_le :
        (∑ i ∈ L, w i * modulusContUnit f (u i)) + (∑ j ∈ R, w j * modulusContUnit f (u j)) ≤
          ((∑ i ∈ L, w i) + (∑ j ∈ R, w j)) * leastConcaveMajorant f ε := by
      rw [hpair_eq, ← hwt_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hi' := Finset.mem_filter.mp hi; have hj' := Finset.mem_filter.mp hj
      exact mul_le_mul_of_nonneg_left (hsec i hi j hj)
        (div_nonneg (mul_nonneg (mul_nonneg (hw0 i hi'.1) (hw0 j hj'.1))
          (sub_nonneg.mpr (hi'.2.trans hj'.2).le)) hA_pos.le)
    have hEq_le :
        ∑ k ∈ Eq, w k * modulusContUnit f (u k) ≤ (∑ k ∈ Eq, w k) * leastConcaveMajorant f ε := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk' := Finset.mem_filter.mp hk; rw [hk'.2]
      exact mul_le_mul_of_nonneg_left (modulusContUnit_le_leastConcaveMajorant hf hε) (hw0 k hk'.1)
    rw [hsplit]
    calc (∑ i ∈ L, w i * modulusContUnit f (u i)) + (∑ k ∈ Eq, w k * modulusContUnit f (u k)) +
          ∑ j ∈ R, w j * modulusContUnit f (u j)
        ≤ (∑ k ∈ Eq, w k) * leastConcaveMajorant f ε +
            ((∑ i ∈ L, w i) + ∑ j ∈ R, w j) * leastConcaveMajorant f ε := by
          linarith [hEq_le, hpair_le]
      _ = ((∑ i ∈ L, w i) + (∑ k ∈ Eq, w k) + ∑ j ∈ R, w j) * leastConcaveMajorant f ε := by ring
      _ = leastConcaveMajorant f ε := by rw [← hsplit w, hw1, one_mul]

theorem concaveOn_leastConcaveMajorant {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    ConcaveOn ℝ (Icc 0 1) (leastConcaveMajorant f) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro ε₁ hε₁ ε₂ hε₂ a b ha hb hab; simp only [smul_eq_mul]
  have hε : a * ε₁ + b * ε₂ ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hε₁.1, hε₂.1], by nlinarith [hε₁.2, hε₂.2]⟩
  by_cases ha0 : a = 0
  · subst ha0; obtain rfl : b = 1 := (by linarith); simp
  by_cases hb0 : b = 0
  · subst hb0; obtain rfl : a = 1 := (by linarith); simp
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hpair : ∀ r₁ ∈ lcmSet f ε₁, ∀ r₂ ∈ lcmSet f ε₂,
      a * r₁ + b * r₂ ≤ leastConcaveMajorant f (a * ε₁ + b * ε₂) := by
    rintro r₁ ⟨x₁, hx₁, y₁, hy₁, hx₁ε, hεy₁, hne1, rfl⟩
      r₂ ⟨x₂, hx₂, y₂, hy₂, hx₂ε, hεy₂, hne2, rfl⟩
    have hd₁ : 0 < y₁ - x₁ := sub_pos.mpr (lt_of_le_of_ne (hx₁ε.trans hεy₁) hne1)
    have hd₂ : 0 < y₂ - x₂ := sub_pos.mpr (lt_of_le_of_ne (hx₂ε.trans hεy₂) hne2)
    let w : Fin 4 → ℝ := ![a * ((y₁ - ε₁) / (y₁ - x₁)), a * ((ε₁ - x₁) / (y₁ - x₁)),
      b * ((y₂ - ε₂) / (y₂ - x₂)), b * ((ε₂ - x₂) / (y₂ - x₂))]
    let u : Fin 4 → ℝ := ![x₁, y₁, x₂, y₂]
    have hw0 : ∀ k ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w k := fun k _ ↦ by
      fin_cases k <;> dsimp [w]
      · exact mul_nonneg ha (div_nonneg (sub_nonneg.mpr hεy₁) hd₁.le)
      · exact mul_nonneg ha (div_nonneg (sub_nonneg.mpr hx₁ε) hd₁.le)
      · exact mul_nonneg hb (div_nonneg (sub_nonneg.mpr hεy₂) hd₂.le)
      · exact mul_nonneg hb (div_nonneg (sub_nonneg.mpr hx₂ε) hd₂.le)
    have hu : ∀ k ∈ (Finset.univ : Finset (Fin 4)), u k ∈ Icc (0 : ℝ) 1 := fun k _ ↦ by
      fin_cases k <;> simpa [u] using ‹_›
    have hw1 : ∑ k : Fin 4, w k = 1 := by
      simp only [Fin.sum_univ_four, w, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      field_simp [hd₁.ne', hd₂.ne']; linear_combination (y₁ - x₁) * (y₂ - x₂) * hab
    have hmean : ∑ k : Fin 4, w k * u k = a * ε₁ + b * ε₂ := by
      simp only [Fin.sum_univ_four, w, u, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      field_simp [hd₁.ne', hd₂.ne']; ring
    have hweighted := weighted_sum_modulusContUnit_le_leastConcaveMajorant hf Finset.univ w u
      hw0 hu hw1 hε hmean
    have heq_sum : ∑ k : Fin 4, w k * modulusContUnit f (u k) =
        a * lcmSecant f x₁ y₁ ε₁ + b * lcmSecant f x₂ y₂ ε₂ := by
      simp only [Fin.sum_univ_four, w, u, lcmSecant, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      field_simp [hd₁.ne', hd₂.ne']; ring
    linarith [hweighted, heq_sum]
  have h1 : ∀ r₂ ∈ lcmSet f ε₂,
      a * leastConcaveMajorant f ε₁ + b * r₂ ≤ leastConcaveMajorant f (a * ε₁ + b * ε₂) := by
    intro r₂ hr₂
    have hs : sSup (lcmSet f ε₁) ≤ (leastConcaveMajorant f (a * ε₁ + b * ε₂) - b * r₂) / a :=
      csSup_le (lcmSet_nonempty f hε₁) fun r₁ hr₁ ↦
        (le_div_iff₀ ha_pos).mpr (by linarith [hpair r₁ hr₁ r₂ hr₂])
    rw [le_div_iff₀ ha_pos, ← leastConcaveMajorant_eq_sSup_lcmSet] at hs; linarith
  have hs₂ : sSup (lcmSet f ε₂) ≤
      (leastConcaveMajorant f (a * ε₁ + b * ε₂) - a * leastConcaveMajorant f ε₁) / b :=
    csSup_le (lcmSet_nonempty f hε₂) fun r₂ hr₂ ↦
      (le_div_iff₀ hb_pos).mpr (by linarith [h1 r₂ hr₂])
  rw [le_div_iff₀ hb_pos, ← leastConcaveMajorant_eq_sSup_lcmSet] at hs₂; linarith

/-! ### Repaired Gonska–Tachev Estimate (`\label{thm:approx_F_{n}_k(n)_grows}`) -/

/-- The identity coordinate map `e₁(t) = t` in `C([0, 1], ℝ)`. -/
def unitCoord : C(Icc (0 : ℝ) 1, ℝ) :=
  ⟨Subtype.val, continuous_subtype_val⟩

theorem unitCoord_def :
    unitCoord = ⟨Subtype.val, continuous_subtype_val⟩ := by
  unfold unitCoord; rfl

@[simp]
theorem unitCoord_apply (t : Icc (0 : ℝ) 1) : unitCoord t = t := by
  rw [unitCoord_def]; rfl

private lemma posLinearFunctional_mono
    {Λ : C(Icc (0 : ℝ) 1, ℝ) →ₗ[ℝ] ℝ}
    (hpos : ∀ φ : C(Icc (0 : ℝ) 1, ℝ), (∀ t, 0 ≤ φ t) → 0 ≤ Λ φ)
    {φ ψ : C(Icc (0 : ℝ) 1, ℝ)} (hle : ∀ t, φ t ≤ ψ t) :
    Λ φ ≤ Λ ψ := by
  have hsub : 0 ≤ Λ (ψ - φ) := hpos (ψ - φ) fun t ↦ sub_nonneg.mpr (hle t)
  rw [map_sub] at hsub
  linarith

private lemma abs_posLinearFunctional_le
    {Λ : C(Icc (0 : ℝ) 1, ℝ) →ₗ[ℝ] ℝ}
    (hpos : ∀ φ : C(Icc (0 : ℝ) 1, ℝ), (∀ t, 0 ≤ φ t) → 0 ≤ Λ φ)
    {φ ψ : C(Icc (0 : ℝ) 1, ℝ)} (habs : ∀ t, |φ t| ≤ ψ t) :
    |Λ φ| ≤ Λ ψ := by
  rw [abs_le]
  constructor
  · have h1 : Λ (-φ) ≤ Λ ψ := posLinearFunctional_mono hpos fun t ↦ by
      simp only [ContinuousMap.coe_neg, Pi.neg_apply]
      linarith [(abs_le.mp (habs t)).1]
    rw [map_neg] at h1
    linarith
  · exact posLinearFunctional_mono hpos fun t ↦ (abs_le.mp (habs t)).2

private lemma posLinearFunctional_cauchy_schwarz
    {Λ : C(Icc (0 : ℝ) 1, ℝ) →ₗ[ℝ] ℝ}
    (hpos : ∀ φ : C(Icc (0 : ℝ) 1, ℝ), (∀ t, 0 ≤ φ t) → 0 ≤ Λ φ)
    (u v : C(Icc (0 : ℝ) 1, ℝ)) :
    (Λ (u * v)) ^ 2 ≤ Λ (u ^ 2) * Λ (v ^ 2) := by
  let A := Λ (u ^ 2); let B := Λ (u * v); let C := Λ (v ^ 2)
  have hA0 : 0 ≤ A := hpos _ fun t ↦ sq_nonneg (u t)
  have hquad : ∀ r : ℝ, 0 ≤ r ^ 2 * A + 2 * r * B + C := fun r ↦ by
    have hnn : 0 ≤ Λ ((r • u + v) ^ 2) := hpos _ fun t ↦ sq_nonneg _
    have hexp : (r • u + v) ^ 2 = (r ^ 2) • (u ^ 2) + (2 * r) • (u * v) + v ^ 2 := by
      ext t; simp; ring
    simpa only [hexp, map_add, map_smul, smul_eq_mul] using hnn
  by_cases hA : A = 0
  · have hB0 : B = 0 := by
      by_contra hB
      have := hquad (-(C + 1) / (2 * B))
      rw [hA, mul_zero, zero_add] at this
      have hid : 2 * (-(C + 1) / (2 * B)) * B + C = -1 := by field_simp [hB]; ring
      linarith
    simp [A, B, hA, hB0]
  · have hA_pos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
    have hq := hquad (-B / A)
    have hid : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hA_pos.ne']; ring
    rw [hid, div_nonneg_iff] at hq
    rcases hq with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

private lemma exists_supporting_slope_leastConcaveMajorant {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ m : ℝ, 0 ≤ m ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      leastConcaveMajorant f s ≤ leastConcaveMajorant f ε + m * (s - ε) := by
  let ωt := leastConcaveMajorant f
  have hconc := concaveOn_leastConcaveMajorant hf
  let S : Set ℝ := {r : ℝ | ∃ s ∈ Ioc ε 1, r = (ωt s - ωt ε) / (s - ε)}
  have hS_ne : S.Nonempty := ⟨(ωt 1 - ωt ε) / (1 - ε), 1, ⟨hε1, le_rfl⟩, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨ωt ε / ε, ?_⟩; rintro r ⟨s, hs, rfl⟩
    have hs0 : 0 < s := hε0.trans hs.1; have hse : 0 < s - ε := sub_pos.mpr hs.1
    have hc := hconc.2 ⟨le_rfl, zero_le_one⟩ ⟨hs0.le, hs.2⟩
      (div_nonneg hse.le hs0.le) (div_nonneg hε0.le hs0.le) (by field_simp [hs0.ne']; ring)
    have heq : ((s - ε) / s) • (0 : ℝ) + (ε / s) • s = ε := by
      simp only [smul_eq_mul]; field_simp [hs0.ne']; ring
    rw [heq] at hc; simp only [smul_eq_mul, leastConcaveMajorant_zero, mul_zero, zero_add] at hc
    have hmul : ε * ωt s ≤ s * ωt ε := by
      have := mul_le_mul_of_nonneg_right hc hs0.le; field_simp [hs0.ne'] at this; exact this
    rw [div_le_div_iff₀ hse hε0]; nlinarith
  let m : ℝ := sSup S
  have hm0 : 0 ≤ m := by
    have h01 : 0 ≤ (ωt 1 - ωt ε) / (1 - ε) := div_nonneg
      (sub_nonneg.mpr (monotoneOn_leastConcaveMajorant hf ⟨hε0.le, hε1.le⟩
        ⟨zero_le_one, le_rfl⟩ hε1.le)) (sub_nonneg.mpr hε1.le)
    exact h01.trans (le_csSup hS_bdd ⟨1, ⟨hε1, le_rfl⟩, rfl⟩)
  refine ⟨m, hm0, fun s hs ↦ ?_⟩
  rcases lt_trichotomy s ε with hslt | rfl | hsgt
  · have hleft : m ≤ (ωt ε - ωt s) / (ε - s) := by
      refine csSup_le hS_ne ?_; rintro r ⟨s₂, hs₂, rfl⟩
      have h1 : 0 < ε - s := sub_pos.mpr hslt; have h2 : 0 < s₂ - ε := sub_pos.mpr hs₂.1
      have h12 : 0 < s₂ - s := sub_pos.mpr (hslt.trans hs₂.1)
      have hc := hconc.2 hs ⟨(hε0.trans hs₂.1).le, hs₂.2⟩
        (div_nonneg h2.le h12.le) (div_nonneg h1.le h12.le) (by field_simp [h12.ne']; ring)
      simp only [smul_eq_mul] at hc
      rw [show (s₂ - ε) / (s₂ - s) * s + (ε - s) / (s₂ - s) * s₂ = ε by
        field_simp [h12.ne']; ring] at hc
      have hmul : (s₂ - ε) * ωt s + (ε - s) * ωt s₂ ≤ (s₂ - s) * ωt ε := by
        have := mul_le_mul_of_nonneg_right hc h12.le; field_simp [h12.ne'] at this; exact this
      rw [div_le_div_iff₀ h2 h1]; nlinarith
    have hmul := mul_le_mul_of_nonneg_right hleft (sub_nonneg.mpr hslt.le)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hslt.ne')] at hmul; linarith
  · simp
  · have hmul := mul_le_mul_of_nonneg_right
      (le_csSup hS_bdd ⟨s, ⟨hsgt, hs.2⟩, rfl⟩) (sub_nonneg.mpr hsgt.le)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hsgt.ne')] at hmul; linarith

private lemma hasDerivAt_const_sub (c u : ℝ) : HasDerivAt (fun z : ℝ ↦ c - z) (-1) u := by
  convert (hasDerivAt_const u c).sub (hasDerivAt_id u) using 1
  · ext z; simp
  · norm_num

private lemma hasDerivAt_sub_pow (c u : ℝ) (k : ℕ) :
    HasDerivAt (fun z : ℝ ↦ (z - c) ^ k) (k * (u - c) ^ (k - 1)) u := by
  convert ((hasDerivAt_id u).sub_const c).pow k using 1
  · ext z; simp
  · simp

private lemma hasDerivAt_const_sub_pow (c u : ℝ) (k : ℕ) :
    HasDerivAt (fun z : ℝ ↦ (c - z) ^ k) (-(k * (c - u) ^ (k - 1))) u := by
  convert (hasDerivAt_const_sub c u).pow k using 1; ring

private lemma taylor_second_remainder_eq_integral {f f' f'' : ℝ → ℝ}
    (hf_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hf'_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f' (f'' t) (Icc 0 1) t)
    (hf''_cont : ContinuousOn f'' (Icc 0 1))
    {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    f t - f x - f' x * (t - x) - (1 / 2 : ℝ) * f'' x * (t - x) ^ 2 =
      ∫ u in x..t, (t - u) * (f'' u - f'' x) := by
  by_cases hxt : x = t
  · subst hxt; simp
  have hf_cont : ContinuousOn f (Icc 0 1) := fun z hz ↦ (hf_deriv z hz).continuousWithinAt
  have hf'_cont : ContinuousOn f' (Icc 0 1) := fun z hz ↦ (hf'_deriv z hz).continuousWithinAt
  let G : ℝ → ℝ := fun u ↦ f u + (t - u) * f' u + (1 / 2 : ℝ) * f'' x * (t - u) ^ 2
  have hsub : uIcc x t ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc hx ht
  have hG_cont : ContinuousOn G (uIcc x t) :=
    ((hf_cont.mono hsub).add
      ((continuousOn_const.sub continuousOn_id).mul (hf'_cont.mono hsub))).add
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2))
  have hG_deriv : ∀ u ∈ Ioo (min x t) (max x t),
      HasDerivAt G ((t - u) * (f'' u - f'' x)) u := fun u hu ↦ by
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 u := mem_nhds_iff.mpr
      ⟨Ioo (min x t) (max x t), Ioo_subset_Icc_self.trans hsub, isOpen_Ioo, hu⟩
    have hu_mem := hsub (Ioo_subset_Icc_self hu)
    have hdq : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * f'' x * (t - z) ^ 2)
        (-(t - u) * f'' x) u := by
      convert (hasDerivAt_const_sub_pow t u 2).const_mul ((1 / 2 : ℝ) * f'' x) using 1; ring
    convert (((hf_deriv u hu_mem).hasDerivAt hnhds).add
      ((hasDerivAt_const_sub t u).mul ((hf'_deriv u hu_mem).hasDerivAt hnhds))).add hdq using 1
    ring
  have hint : IntervalIntegrable (fun u ↦ (t - u) * (f'' u - f'' x)) volume x t :=
    ((continuousOn_const.sub continuousOn_id).mul
      ((hf''_cont.mono hsub).sub continuousOn_const)).intervalIntegrable
  rw [show f t - f x - f' x * (t - x) - (1 / 2 : ℝ) * f'' x * (t - x) ^ 2 = G t - G x by
    simp [G]; ring]
  rcases le_total x t with hxt_le | htx_le
  · rw [uIcc_of_le hxt_le] at hG_cont
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxt_le hG_cont
      (fun u hu ↦ hG_deriv u (by rwa [min_eq_left hxt_le, max_eq_right hxt_le])) hint).symm
  · rw [uIcc_of_ge htx_le] at hG_cont
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htx_le hG_cont
      (fun u hu ↦ hG_deriv u (by rwa [min_eq_right htx_le, max_eq_left htx_le])) hint.symm
    rw [intervalIntegral.integral_symm, hftc]; ring

private lemma abs_integral_mul_sub_le_of_linear {f'' : ℝ → ℝ}
    (hf''_cont : ContinuousOn f'' (Icc 0 1)) (A B : ℝ)
    {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hpt : ∀ u ∈ Icc (0 : ℝ) 1, |f'' u - f'' x| ≤ A + B * |u - x|) :
    |∫ u in x..t, (t - u) * (f'' u - f'' x)| ≤
      (1 / 2 : ℝ) * A * (t - x) ^ 2 + (B / 6 : ℝ) * (t - x) ^ 2 * |t - x| := by
  have hsub : uIcc x t ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc hx ht
  have hint_abs : ContinuousOn (fun u ↦ |(t - u) * (f'' u - f'' x)|) (uIcc x t) :=
    ((continuousOn_const.sub continuousOn_id).mul
      ((hf''_cont.mono hsub).sub continuousOn_const)).abs
  rcases le_total x t with hxt | htx
  · have hmono : ∫ u in x..t, |(t - u) * (f'' u - f'' x)| ≤
        ∫ u in x..t, (t - u) * (A + B * (u - x)) := by
      refine intervalIntegral.integral_mono_on hxt
        ((hint_abs.mono (uIcc_of_le hxt).symm.subset).intervalIntegrable_of_Icc hxt)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu ↦ ?_
      have htu : 0 ≤ t - u := sub_nonneg.mpr hu.2
      rw [abs_mul, abs_of_nonneg htu]
      exact mul_le_mul_of_nonneg_left (by
        simpa [abs_of_nonneg (sub_nonneg.mpr hu.1)] using hpt u (hsub (uIcc_of_le hxt ▸ hu))) htu
    let H : ℝ → ℝ := fun u ↦
      -A * (t - u) ^ 2 / 2 + B * ((t - x) * (u - x) ^ 2 / 2 - (u - x) ^ 3 / 3)
    have hH_deriv : ∀ u ∈ Ioo x t, HasDerivAt H ((t - u) * (A + B * (u - x))) u := fun u _ ↦ by
      have hd1 : HasDerivAt (fun z : ℝ ↦ -A * (t - z) ^ 2 / 2) (A * (t - u)) u :=
        (((hasDerivAt_const_sub_pow t u 2).const_mul (-A)).div_const 2).congr_deriv
          (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
      have hd2 : HasDerivAt (fun z : ℝ ↦ B * ((t - x) * (z - x) ^ 2 / 2 - (z - x) ^ 3 / 3))
          (B * ((t - x) * (u - x) - (u - x) ^ 2)) u :=
        ((((hasDerivAt_sub_pow x u 2).const_mul (t - x)).div_const 2).sub
          ((hasDerivAt_sub_pow x u 3).div_const 3)).const_mul B |>.congr_deriv
            (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
      exact (hd1.add hd2).congr_deriv (by ring)
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxt
      (Continuous.continuousOn (by dsimp [H]; fun_prop)) hH_deriv
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have heq : H t - H x = (1 / 2 : ℝ) * A * (t - x) ^ 2 + (B / 6 : ℝ) * (t - x) ^ 2 * |t - x| := by
      rw [abs_of_nonneg (sub_nonneg.mpr hxt)]; dsimp [H]; ring
    exact (intervalIntegral.abs_integral_le_integral_abs hxt).trans
      (hmono.trans (hval.trans heq).le)
  · have hmono : ∫ u in t..x, |(t - u) * (f'' u - f'' x)| ≤
        ∫ u in t..x, (u - t) * (A + B * (x - u)) := by
      refine intervalIntegral.integral_mono_on htx
        (((uIcc_comm x t ▸ hint_abs).mono (uIcc_of_le htx).symm.subset).intervalIntegrable_of_Icc
          htx)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu ↦ ?_
      have hut : 0 ≤ u - t := sub_nonneg.mpr hu.1
      rw [abs_mul, abs_sub_comm t u, abs_of_nonneg hut]
      exact mul_le_mul_of_nonneg_left (by
        simpa [abs_sub_comm u x, abs_of_nonneg (sub_nonneg.mpr hu.2)] using
          hpt u (hsub (uIcc_of_ge htx ▸ hu))) hut
    let H : ℝ → ℝ := fun u ↦
      A * (u - t) ^ 2 / 2 - B * ((x - t) * (x - u) ^ 2 / 2 - (x - u) ^ 3 / 3)
    have hH_deriv : ∀ u ∈ Ioo t x, HasDerivAt H ((u - t) * (A + B * (x - u))) u := fun u _ ↦ by
      have hd1 : HasDerivAt (fun z : ℝ ↦ A * (z - t) ^ 2 / 2) (A * (u - t)) u :=
        (((hasDerivAt_sub_pow t u 2).const_mul A).div_const 2).congr_deriv
          (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
      have hd2 : HasDerivAt (fun z : ℝ ↦ B * ((x - t) * (x - z) ^ 2 / 2 - (x - z) ^ 3 / 3))
          (-B * ((x - t) * (x - u) - (x - u) ^ 2)) u :=
        ((((hasDerivAt_const_sub_pow x u 2).const_mul (x - t)).div_const 2).sub
          ((hasDerivAt_const_sub_pow x u 3).div_const 3)).const_mul B |>.congr_deriv
            (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
      exact (hd1.sub hd2).congr_deriv (by ring)
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htx
      (Continuous.continuousOn (by dsimp [H]; fun_prop)) hH_deriv
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have heq : H x - H t = (1 / 2 : ℝ) * A * (t - x) ^ 2 + (B / 6 : ℝ) * (t - x) ^ 2 * |t - x| := by
      rw [abs_of_nonpos (sub_nonpos.mpr htx)]; dsimp [H]; ring
    rw [intervalIntegral.integral_symm, abs_neg]
    exact (intervalIntegral.abs_integral_le_integral_abs htx).trans
      (hmono.trans (hval.trans heq).le)

/-- Pointwise **Gonska–Tachev** estimate for positive linear functionals on `C([0, 1], ℝ)`
preserving `1` and taking `unitCoord` (`e₁`) to `x ∈ [0, 1]`. -/
theorem abs_posLinearFunctional_sub_taylor_le
    (Λ : C(Icc (0 : ℝ) 1, ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ φ : C(Icc (0 : ℝ) 1, ℝ), (∀ t, 0 ≤ φ t) → 0 ≤ Λ φ)
    (h1 : Λ 1 = 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hid : Λ unitCoord = x)
    {f f' f'' : ℝ → ℝ}
    (hf_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hf'_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f' (f'' t) (Icc 0 1) t)
    (hf''_cont : ContinuousOn f'' (Icc 0 1))
    (fC : C(Icc (0 : ℝ) 1, ℝ)) (hfC : ∀ t : Icc (0 : ℝ) 1, fC t = f t) :
    |Λ fC - f x - (1 / 2 : ℝ) * f'' x * Λ ((unitCoord - ContinuousMap.const _ x) ^ 2)| ≤
      (1 / 2 : ℝ) * Λ ((unitCoord - ContinuousMap.const _ x) ^ 2) *
        leastConcaveMajorant f''
          ((1 / 3 : ℝ) * Real.sqrt
            (Λ ((unitCoord - ContinuousMap.const _ x) ^ 4) /
              Λ ((unitCoord - ContinuousMap.const _ x) ^ 2))) := by
  let dC : C(Icc (0 : ℝ) 1, ℝ) := unitCoord - ContinuousMap.const _ x
  let absDC : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ |dC t|, dC.continuous.abs⟩
  let remC : C(Icc (0 : ℝ) 1, ℝ) := fC - f x • 1 - f' x • dC - ((1 / 2 : ℝ) * f'' x) • dC ^ 2
  have hconst : ContinuousMap.const (Icc (0 : ℝ) 1) x = x • (1 : C(Icc (0 : ℝ) 1, ℝ)) := by
    ext t; simp
  have hdC_zero : Λ dC = 0 := by
    dsimp [dC]; rw [map_sub, hconst, map_smul, smul_eq_mul, h1, hid, mul_one, sub_self]
  have hΛ_rem : Λ remC = Λ fC - f x - (1 / 2 : ℝ) * f'' x * Λ (dC ^ 2) := by
    dsimp [remC]; simp only [map_sub, map_smul, smul_eq_mul, h1, hdC_zero, mul_one, mul_zero,
      sub_zero]
  let A : ℝ := Λ (dC ^ 2)
  have hA0 : 0 ≤ A := hpos _ fun t ↦ sq_nonneg (dC t)
  by_cases hA : A = 0
  · obtain ⟨M₂, _, hM₂⟩ := exists_bound_of_continuousOn hf''_cont
    have hrem_le : ∀ t : Icc (0 : ℝ) 1, |remC t| ≤ (M₂ • dC ^ 2) t := fun t ↦ by
      rw [show remC t = f t - f x - f' x * (t - x) - (1 / 2 : ℝ) * f'' x * (t - x) ^ 2 by
          simp [remC, dC, hfC],
        taylor_second_remainder_eq_integral hf_deriv hf'_deriv hf''_cont hx t.2]
      exact (abs_integral_mul_sub_le_of_linear hf''_cont (2 * M₂) 0 hx t.2 fun u hu ↦
        (abs_sub _ _).trans (by linarith [hM₂ u hu, hM₂ x hx])).trans_eq (by simp [dC])
    have hle := abs_posLinearFunctional_le hpos hrem_le
    rw [hΛ_rem, map_smul, smul_eq_mul] at hle
    change |Λ fC - f x - (1 / 2 : ℝ) * f'' x * A| ≤ M₂ * A at hle
    change |Λ fC - f x - (1 / 2 : ℝ) * f'' x * A| ≤
      (1 / 2 : ℝ) * A * leastConcaveMajorant f'' ((1 / 3 : ℝ) * Real.sqrt (Λ (dC ^ 4) / A))
    simpa [hA] using hle
  · have hA_pos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
    have hcs1 := posLinearFunctional_cauchy_schwarz hpos 1 (dC ^ 2)
    have hd4_eq : (dC ^ 2) ^ 2 = dC ^ 4 := by ext t; simp; ring
    rw [one_mul, show (1 : C(Icc (0 : ℝ) 1, ℝ)) ^ 2 = 1 from one_pow 2, h1, one_mul, hd4_eq] at hcs1
    have h4_pos : 0 < Λ (dC ^ 4) := lt_of_lt_of_le (sq_pos_of_pos hA_pos) hcs1
    have h4_le_2 : Λ (dC ^ 4) ≤ A := posLinearFunctional_mono hpos fun t ↦ by
      simp only [ContinuousMap.coe_pow, Pi.pow_apply, dC, ContinuousMap.coe_sub, Pi.sub_apply,
        unitCoord_apply, ContinuousMap.const_apply]
      have hdt : |((t : ℝ) - x)| ≤ 1 :=
        abs_le.mpr ⟨by linarith [t.2.1, hx.2], by linarith [t.2.2, hx.1]⟩
      have hsq : ((t : ℝ) - x) ^ 2 ≤ 1 := by
        calc ((t : ℝ) - x) ^ 2 = |(t : ℝ) - x| ^ 2 := (sq_abs _).symm
          _ ≤ 1 ^ 2 := by gcongr
          _ = 1 := one_pow 2
      nlinarith [sq_nonneg ((t : ℝ) - x)]
    let ε : ℝ := (1 / 3 : ℝ) * Real.sqrt (Λ (dC ^ 4) / A)
    have hε0 : 0 < ε := mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos h4_pos hA_pos))
    have hε1 : ε < 1 := by
      have hsq_le : Real.sqrt (Λ (dC ^ 4) / A) ≤ 1 :=
        Real.sqrt_le_one.mpr ((div_le_one hA_pos).mpr h4_le_2)
      dsimp [ε]; linarith
    obtain ⟨m, hm0, hmaj⟩ := exists_supporting_slope_leastConcaveMajorant hf''_cont hε0 hε1
    let ψ : C(Icc (0 : ℝ) 1, ℝ) :=
      ((1 / 2 : ℝ) * leastConcaveMajorant f'' ε) • dC ^ 2 +
        (m / 6 : ℝ) • (dC ^ 2 * absDC - (3 * ε) • dC ^ 2)
    have hrem_le : ∀ t : Icc (0 : ℝ) 1, |remC t| ≤ ψ t := fun t ↦ by
      rw [show remC t = f t - f x - f' x * (t - x) - (1 / 2 : ℝ) * f'' x * (t - x) ^ 2 by
          simp [remC, dC, hfC],
        taylor_second_remainder_eq_integral hf_deriv hf'_deriv hf''_cont hx t.2]
      have hpt : ∀ u ∈ Icc (0 : ℝ) 1,
          |f'' u - f'' x| ≤ (leastConcaveMajorant f'' ε - m * ε) + m * |u - x| := fun u hu ↦ by
        have hux : |u - x| ∈ Icc (0 : ℝ) 1 :=
          ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hu.1, hx.2], by linarith [hu.2, hx.1]⟩⟩
        have hω : |f'' u - f'' x| ≤ leastConcaveMajorant f'' |u - x| := by
          by_cases hux0 : u = x
          · subst hux0; simp
          · exact (abs_sub_le_modulusContUnit hf''_cont (abs_pos.mpr (sub_ne_zero.mpr hux0))
              hu hx le_rfl).trans (modulusContUnit_le_leastConcaveMajorant hf''_cont hux)
        linarith [hmaj |u - x| hux]
      exact (abs_integral_mul_sub_le_of_linear hf''_cont _ m hx t.2 hpt).trans_eq
        (by simp [ψ, dC, absDC]; ring)
    have hle := abs_posLinearFunctional_le hpos hrem_le
    have hψ_val : Λ ψ = (1 / 2 : ℝ) * A * leastConcaveMajorant f'' ε +
        (m / 6 : ℝ) * (Λ (dC ^ 2 * absDC) - 3 * ε * A) := by
      simp only [ψ, map_add, map_sub, map_smul, smul_eq_mul]
      change (1 / 2 : ℝ) * leastConcaveMajorant f'' ε * A +
        m / 6 * (Λ (dC ^ 2 * absDC) - 3 * ε * A) = _; ring
    have hcs2 := posLinearFunctional_cauchy_schwarz hpos absDC (dC ^ 2)
    have habs2 : absDC ^ 2 = dC ^ 2 := by ext t; simp [absDC, sq_abs]
    rw [habs2, hd4_eq, mul_comm absDC (dC ^ 2)] at hcs2
    have h3_le : Λ (dC ^ 2 * absDC) ≤ 3 * ε * A := by
      have hsqrt := Real.sqrt_le_sqrt hcs2
      rw [Real.sqrt_sq (hpos _ fun t ↦ mul_nonneg (sq_nonneg (dC t)) (abs_nonneg (dC t)))] at hsqrt
      have hmul_eq : Real.sqrt (A * Λ (dC ^ 4)) = 3 * ε * A := by
        dsimp [ε]
        rw [show A * Λ (dC ^ 4) = (Λ (dC ^ 4) / A) * A ^ 2 by field_simp [hA_pos.ne'],
          Real.sqrt_mul (div_nonneg h4_pos.le hA_pos.le), Real.sqrt_sq hA_pos.le]; ring
      exact hsqrt.trans_eq hmul_eq
    have hsecond_nonpos : (m / 6 : ℝ) * (Λ (dC ^ 2 * absDC) - 3 * ε * A) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg hm0 (by norm_num)) (sub_nonpos.mpr h3_le)
    rw [hΛ_rem, hψ_val] at hle; exact hle.trans (by linarith)

/-- Repaired **Gonska–Tachev** theorem (`\label{thm:approx_F_{n}_k(n)_grows}`,
`\eqref{general_linear_operator}`): for any positive linear operator
`L : C([0, 1], ℝ) →ₗ[ℝ] C([0, 1], ℝ)` preserving `1` and `unitCoord` (`e₁`), `L f` satisfies the
second-order modulus estimate at every `x ∈ [0, 1]`. -/
theorem thm_approx_F_n_k_n_grows
    (L : C(Icc (0 : ℝ) 1, ℝ) →ₗ[ℝ] C(Icc (0 : ℝ) 1, ℝ))
    (hpos : ∀ φ : C(Icc (0 : ℝ) 1, ℝ), (∀ t, 0 ≤ φ t) → ∀ t, 0 ≤ L φ t)
    (h1 : L 1 = 1) (hid : L unitCoord = unitCoord)
    {f f' f'' : ℝ → ℝ}
    (hf_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hf'_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f' (f'' t) (Icc 0 1) t)
    (hf''_cont : ContinuousOn f'' (Icc 0 1))
    (fC : C(Icc (0 : ℝ) 1, ℝ)) (hfC : ∀ t : Icc (0 : ℝ) 1, fC t = f t)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |L fC ⟨x, hx⟩ - f x -
        (1 / 2 : ℝ) * f'' x * L ((unitCoord - ContinuousMap.const _ x) ^ 2) ⟨x, hx⟩| ≤
      (1 / 2 : ℝ) * L ((unitCoord - ContinuousMap.const _ x) ^ 2) ⟨x, hx⟩ *
        leastConcaveMajorant f''
          ((1 / 3 : ℝ) * Real.sqrt
            (L ((unitCoord - ContinuousMap.const _ x) ^ 4) ⟨x, hx⟩ /
              L ((unitCoord - ContinuousMap.const _ x) ^ 2) ⟨x, hx⟩)) := by
  let Λ : C(Icc (0 : ℝ) 1, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun φ ↦ L φ ⟨x, hx⟩
      map_add' := fun φ ψ ↦ by simp
      map_smul' := fun r φ ↦ by simp }
  exact abs_posLinearFunctional_sub_taylor_le Λ (fun φ hφ ↦ hpos φ hφ ⟨x, hx⟩)
    (by simp [Λ, h1]) hx (by simp [Λ, hid]) hf_deriv hf'_deriv hf''_cont fC hfC

/-- Counterexample showing `\eqref{general_linear_operator}` fails without `L(e₁) = e₁`, even
when `L` is positive linear and satisfies `L 1 = 1`. -/
theorem thm_approx_F_n_k_n_grows_counterexample :
    ∃ (L : C(Icc (0 : ℝ) 1, ℝ) →ₗ[ℝ] C(Icc (0 : ℝ) 1, ℝ)),
      (∀ φ : C(Icc (0 : ℝ) 1, ℝ), (∀ t, 0 ≤ φ t) → ∀ t, 0 ≤ L φ t) ∧
      L 1 = 1 ∧
      ∃ (f f' f'' : ℝ → ℝ) (fC : C(Icc (0 : ℝ) 1, ℝ)),
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f' (f'' t) (Icc 0 1) t) ∧
        ContinuousOn f'' (Icc 0 1) ∧
        (∀ t : Icc (0 : ℝ) 1, fC t = f t) ∧
        ∃ (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1),
          ¬ |L fC ⟨x, hx⟩ - f x -
              (1 / 2 : ℝ) * f'' x * L ((unitCoord - ContinuousMap.const _ x) ^ 2) ⟨x, hx⟩| ≤
            (1 / 2 : ℝ) * L ((unitCoord - ContinuousMap.const _ x) ^ 2) ⟨x, hx⟩ *
              leastConcaveMajorant f''
                ((1 / 3 : ℝ) * Real.sqrt
                  (L ((unitCoord - ContinuousMap.const _ x) ^ 4) ⟨x, hx⟩ /
                    L ((unitCoord - ContinuousMap.const _ x) ^ 2) ⟨x, hx⟩)) := by
  let L : C(Icc (0 : ℝ) 1, ℝ) →ₗ[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
    { toFun := fun φ ↦ ContinuousMap.const _ (φ ⟨0, ⟨le_rfl, zero_le_one⟩⟩)
      map_add' := fun φ ψ ↦ by ext t; simp
      map_smul' := fun r φ ↦ by ext t; simp }
  refine ⟨L, fun φ hφ t ↦ hφ _, by ext t; simp [L], id, fun _ ↦ 1, fun _ ↦ 0, unitCoord,
    fun t _ ↦ (hasDerivAt_id t).hasDerivWithinAt,
    fun t _ ↦ (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt, continuousOn_const, fun _ ↦ rfl,
    1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  have hL2 : L ((unitCoord - ContinuousMap.const _ 1) ^ 2) ⟨1, ⟨zero_le_one, le_rfl⟩⟩ = 1 := by
    simp [L]
  have hL4 : L ((unitCoord - ContinuousMap.const _ 1) ^ 4) ⟨1, ⟨zero_le_one, le_rfl⟩⟩ = 1 := by
    simp [L]; norm_num
  have hL1 : L unitCoord ⟨1, ⟨zero_le_one, le_rfl⟩⟩ = 0 := by simp [L]
  have hM : leastConcaveMajorant (fun _ : ℝ ↦ (0 : ℝ)) (1 / 3) ≤ 0 :=
    (leastConcaveMajorant_le_two_mul (M := 0) (fun _ _ ↦ by simp) (1 / 3)).trans_eq (mul_zero 2)
  rw [hL1, hL2, hL4]; norm_num; linarith

/-! ### Hypergeometric vs Binomial Approximation -/

/-- Product-difference inequality `\eqref{difference_of_products}`: for `0 ≤ a j, b j ≤ y`
(`j < i`), `|∏_{j<i} a j - ∏_{j<i} b j| ≤ y ^ (i - 1) * ∑_{j<i} |a j - b j|`. -/
theorem abs_prod_sub_prod_le (a b : ℕ → ℝ) (y : ℝ) (i : ℕ)
    (ha0 : ∀ j < i, 0 ≤ a j) (hay : ∀ j < i, a j ≤ y)
    (hb0 : ∀ j < i, 0 ≤ b j) (hby : ∀ j < i, b j ≤ y) :
    |∏ j ∈ Finset.range i, a j - ∏ j ∈ Finset.range i, b j| ≤
      y ^ (i - 1) * ∑ j ∈ Finset.range i, |a j - b j| := by
  induction i with
  | zero => simp
  | succ m ih =>
    have hm_lt : ∀ j < m, j < m + 1 := fun _ hj ↦ Nat.lt_succ_of_lt hj
    have hy : 0 ≤ y := (ha0 0 (Nat.zero_lt_succ m)).trans (hay 0 (Nat.zero_lt_succ m))
    have ih' := ih (fun j hj ↦ ha0 j (hm_lt j hj)) (fun j hj ↦ hay j (hm_lt j hj))
      (fun j hj ↦ hb0 j (hm_lt j hj)) (fun j hj ↦ hby j (hm_lt j hj))
    have hb_nn : 0 ≤ ∏ j ∈ Finset.range m, b j :=
      Finset.prod_nonneg fun j hj ↦ hb0 j (hm_lt j (Finset.mem_range.mp hj))
    have hb_le : ∏ j ∈ Finset.range m, b j ≤ y ^ m := by
      calc ∏ j ∈ Finset.range m, b j
          ≤ ∏ _ ∈ Finset.range m, y := Finset.prod_le_prod₀
            (fun j hj ↦ hb0 j (hm_lt j (Finset.mem_range.mp hj)))
            (fun j hj ↦ hby j (hm_lt j (Finset.mem_range.mp hj)))
        _ = y ^ m := by simp
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ, Nat.succ_sub_one,
      show (∏ j ∈ Finset.range m, a j) * a m - (∏ j ∈ Finset.range m, b j) * b m =
        (∏ j ∈ Finset.range m, a j - ∏ j ∈ Finset.range m, b j) * a m +
          (∏ j ∈ Finset.range m, b j) * (a m - b m) by ring]
    calc |(∏ j ∈ Finset.range m, a j - ∏ j ∈ Finset.range m, b j) * a m +
            (∏ j ∈ Finset.range m, b j) * (a m - b m)|
        ≤ |∏ j ∈ Finset.range m, a j - ∏ j ∈ Finset.range m, b j| * a m +
            (∏ j ∈ Finset.range m, b j) * |a m - b m| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (ha0 m (Nat.lt_succ_self m)), abs_of_nonneg hb_nn]
      _ ≤ (y ^ (m - 1) * ∑ j ∈ Finset.range m, |a j - b j|) * y + y ^ m * |a m - b m| :=
          add_le_add (mul_le_mul ih' (hay m (Nat.lt_succ_self m)) (ha0 m (Nat.lt_succ_self m))
            (mul_nonneg (pow_nonneg hy _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))
            (mul_le_mul_of_nonneg_right hb_le (abs_nonneg _))
      _ = y ^ m * (∑ j ∈ Finset.range m, |a j - b j| + |a m - b m|) := by
          rcases m with _ | m'
          · simp
          · rw [Nat.succ_sub_one, pow_succ']; ring

private lemma abs_scaledReinforcement_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : ℝ → ℝ} (hf : ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : |scaledReinforcement p f t| ≤ 1 := by
  rw [scaledReinforcement_def]
  have hg := reinforcementProb_mem_Icc p (hf t ht).1 (hf t ht).2
  have hmin : 0 ≤ min p (1 - p) := le_min hp0 (by linarith)
  have hmax : max p (1 - p) ≤ 1 := max_le hp1 (by linarith)
  exact abs_le.mpr ⟨by linarith [hg.1], by linarith [hg.2]⟩

private lemma driftPoly_eq_sum_binomProbDist (k : ℕ) (p : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    driftPoly k p f x = ∑ c : Fin (k + 1),
      binomProbDist k ((1 + x) / 2) c * scaledReinforcement p f ((c.1 : ℝ) / k) := by
  rw [driftPoly_eq_bernsteinOperator, Polynomial.eval_bernsteinOperator]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [binomProbDist_apply, scaledReinforcement_def, bernsteinPolynomial]
  simp only [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_sub, Polynomial.eval_one]
  ring

private lemma hypergeomDrift_grid_eq {n k m : ℕ} (hn : 1 ≤ n) (hmn : m ≤ n) (hkn : k ≤ n)
    (p : ℝ) (f : ℝ → ℝ) :
    hypergeomDrift n k p f (2 * (m : ℝ) / n - 1) =
      ∑ c : Fin (k + 1), hypergeomProbDist n m k c * scaledReinforcement p f ((c.1 : ℝ) / k) := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hx1 : (n : ℝ) * (1 + (2 * (m : ℝ) / n - 1)) / 2 = (m : ℝ) := by field_simp [hn_ne]; ring
  have hx2 : (n : ℝ) * (1 - (2 * (m : ℝ) / n - 1)) / 2 = ((n - m : ℕ) : ℝ) := by
    rw [Nat.cast_sub hmn]; field_simp [hn_ne]; ring
  rw [hypergeomDrift_def, hx1, hx2]
  simp_rw [Ring.choose_natCast, scaledReinforcement_def, mul_sub, mul_one, Finset.sum_sub_distrib,
    (isProbDist_hypergeomProbDist hmn hkn).sum_eq_one]
  congr 1
  have hsum : ∑ c : Fin (k + 1), hypergeomProbDist n m k c *
        (2 * reinforcementProb p f ((c.1 : ℝ) / k)) =
      2 * (n.choose k : ℝ)⁻¹ * ∑ i ∈ Finset.range (k + 1),
        reinforcementProb p f ((i : ℝ) / k) * (m.choose i : ℝ) * ((n - m).choose (k - i) : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ reinforcementProb p f ((i : ℝ) / k) *
        (m.choose i : ℝ) * ((n - m).choose (k - i) : ℝ)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hypergeomProbDist_apply, Nat.cast_mul]; ring
  exact hsum.symm

/-- Total-variation grid bound comparing `hypergeomDrift` and `driftPoly` at
`x = 2 * m / n - 1` (`m ≤ n`, `1 ≤ k ≤ n`): `|F_n(x) - H_k(x)| ≤ 2 k / n`. -/
theorem abs_hypergeomDrift_sub_driftPoly_grid_le {n k m : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) (hmn : m ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : ℝ → ℝ} (hf : ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ Icc (0 : ℝ) 1) :
    |hypergeomDrift n k p f (2 * (m : ℝ) / n - 1) -
        driftPoly k p f (2 * (m : ℝ) / n - 1)| ≤ 2 * (k : ℝ) / n := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  rw [hypergeomDrift_grid_eq hn hmn hkn, driftPoly_eq_sum_binomProbDist,
    show (1 + (2 * (m : ℝ) / n - 1)) / 2 = (m : ℝ) / n by field_simp [hn_ne]; ring]
  have hbdd : ∀ c : Fin (k + 1), |scaledReinforcement p f ((c.1 : ℝ) / k)| ≤ 1 := fun c ↦
    abs_scaledReinforcement_le_one hp0 hp1 hf
      ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_iff.mp c.2)⟩
  calc |∑ c : Fin (k + 1), hypergeomProbDist n m k c * scaledReinforcement p f ((c.1 : ℝ) / k) -
          ∑ c : Fin (k + 1), binomProbDist k ((m : ℝ) / n) c *
            scaledReinforcement p f ((c.1 : ℝ) / k)|
      ≤ 2 * finTvDist (hypergeomProbDist n m k) (binomProbDist k ((m : ℝ) / n)) :=
        abs_sum_sub_le_two_mul_finTvDist_of_bounded _ _ hbdd
    _ ≤ 2 * ((k : ℝ) / n) := by
        gcongr; exact finTvDist_hypergeomProbDist_binomProbDist_le hn hmn hkn
    _ = 2 * (k : ℝ) / n := by ring

/-- On the integer grid `x = 2 * m / n - 1` (`m ≤ n`, `1 ≤ k ≤ n`), `|F_n(x)| ≤ 1`. -/
theorem abs_hypergeomDrift_grid_le_one {n k m : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) (hmn : m ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : ℝ → ℝ} (hf : ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ Icc (0 : ℝ) 1) :
    |hypergeomDrift n k p f (2 * (m : ℝ) / n - 1)| ≤ 1 := by
  rw [hypergeomDrift_grid_eq hn hmn hkn]
  have hdist := isProbDist_hypergeomProbDist hmn hkn
  calc |∑ c : Fin (k + 1), hypergeomProbDist n m k c * scaledReinforcement p f ((c.1 : ℝ) / k)|
      ≤ ∑ c : Fin (k + 1), |hypergeomProbDist n m k c * scaledReinforcement p f ((c.1 : ℝ) / k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : Fin (k + 1), hypergeomProbDist n m k c * 1 := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hdist.nonneg c)]
        exact mul_le_mul_of_nonneg_left (abs_scaledReinforcement_le_one hp0 hp1 hf
          ⟨by positivity, (div_le_one (by positivity)).mpr
            (by exact_mod_cast Nat.lt_succ_iff.mp c.2)⟩) (hdist.nonneg c)
    _ = 1 := by simp only [mul_one]; exact hdist.sum_eq_one

private lemma ring_choose_zero_of_pos {j : ℕ} (hj : 0 < j) : Ring.choose (0 : ℝ) j = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [← Nat.cast_zero, Ring.choose_natCast, Nat.choose_zero_succ, Nat.cast_zero]

/-- Endpoint equality `F_n(-1) = H_k(-1)` (so `F_n(-1) - H_k(-1) = 0`) for `k ≤ n`. -/
theorem hypergeomDrift_neg_one {n k : ℕ} (hk : k ≤ n) (p : ℝ) (f : ℝ → ℝ) :
    hypergeomDrift n k p f (-1) = driftPoly k p f (-1) := by
  rw [hypergeomDrift_def, driftPoly_neg_one]
  have h0 : (n : ℝ) * (1 + (-1 : ℝ)) / 2 = 0 := by ring
  have hn1 : (n : ℝ) * (1 - (-1 : ℝ)) / 2 = (n : ℝ) := by ring
  rw [h0, hn1, Finset.sum_range_succ']
  have hzero : ∑ i ∈ Finset.range k,
      reinforcementProb p f (((i + 1 : ℕ) : ℝ) / k) * Ring.choose (0 : ℝ) (i + 1) *
        Ring.choose (n : ℝ) (k - (i + 1)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [ring_choose_zero_of_pos (Nat.succ_pos i), mul_zero, zero_mul]
  rw [hzero, zero_add, Ring.choose_zero_right, Nat.sub_zero, Ring.choose_natCast, Nat.cast_zero,
    zero_div, mul_one]
  have hcho : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  field_simp [hcho]

/-- Endpoint equality `F_n(1) = H_k(1)` (so `F_n(1) - H_k(1) = 0`) for `1 ≤ k ≤ n`. -/
theorem hypergeomDrift_one {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (p : ℝ) (f : ℝ → ℝ) :
    hypergeomDrift n k p f 1 = driftPoly k p f 1 := by
  rw [hypergeomDrift_def, driftPoly_one hk1]
  have hn1 : (n : ℝ) * (1 + (1 : ℝ)) / 2 = (n : ℝ) := by ring
  have h0 : (n : ℝ) * (1 - (1 : ℝ)) / 2 = 0 := by ring
  rw [hn1, h0, Finset.sum_range_succ]
  have hzero : ∑ i ∈ Finset.range k,
      reinforcementProb p f ((i : ℝ) / k) * Ring.choose (n : ℝ) i *
        Ring.choose (0 : ℝ) (k - i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [ring_choose_zero_of_pos (Nat.sub_pos_of_lt (Finset.mem_range.mp hi)), mul_zero]
  rw [hzero, zero_add, Nat.sub_self, Ring.choose_zero_right, Ring.choose_natCast, mul_one,
    div_self (by positivity : (k : ℝ) ≠ 0)]
  have hcho : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  field_simp [hcho]

private lemma descPochhammer_smeval_real (r : ℝ) (i : ℕ) :
    (descPochhammer ℤ i).smeval r = ∏ j ∈ Finset.range i, (r - j) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, Finset.prod_range_succ, ih]; simp

private lemma ring_choose_mul_eq_prod {n : ℕ} (hn : (n : ℝ) ≠ 0) (y : ℝ) (i : ℕ) :
    Ring.choose ((n : ℝ) * y) i =
      ((n : ℝ) ^ i / (i.factorial : ℝ)) * ∏ j ∈ Finset.range i, (y - (j : ℝ) / n) := by
  rw [Ring.choose_eq_smul, smul_eq_mul, descPochhammer_smeval_real]
  have hprod : ∏ j ∈ Finset.range i, ((n : ℝ) * y - j) =
      (n : ℝ) ^ i * ∏ j ∈ Finset.range i, (y - (j : ℝ) / n) := by
    rw [show (n : ℝ) ^ i = ∏ _ ∈ Finset.range i, (n : ℝ) by simp, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by field_simp [hn]
  rw [hprod]; ring

private lemma sum_range_cast_id (i : ℕ) :
    ∑ j ∈ Finset.range i, (j : ℝ) = (i : ℝ) * ((i : ℝ) - 1) / 2 := by
  induction i with
  | zero => simp
  | succ i ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

private lemma binom_falling_second_moment (k : ℕ) (y : ℝ) :
    ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * y ^ i * (1 - y) ^ (k - i) * ((i : ℝ) * ((i : ℝ) - 1)) =
      (k : ℝ) * ((k : ℝ) - 1) * y ^ 2 := by
  rcases k with _ | _ | m
  · simp
  · simp [Finset.sum_range_succ]
  · rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.zero_add, Nat.cast_one, sub_self]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        ((m + 2).choose (j + 2) : ℝ) * y ^ (j + 2) * (1 - y) ^ (m + 2 - (j + 2)) *
          (((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1)) =
        ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * y ^ 2 *
          ((m.choose j : ℝ) * y ^ j * (1 - y) ^ (m - j)) := fun j _ ↦ by
      have h1 := Nat.add_one_mul_choose_eq (m + 1) (j + 1)
      have h2 := Nat.add_one_mul_choose_eq m j
      have hc : ((m + 2).choose (j + 2) : ℝ) * ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) := by
        exact_mod_cast calc (m + 2).choose (j + 2) * (j + 2) * (j + 1)
            = (m + 2) * ((m + 1).choose (j + 1) * (j + 1)) := by rw [← h1]; ring
          _ = (m + 2) * (m + 1) * m.choose j := by rw [← h2]; ring
      rw [show m + 2 - (j + 2) = m - j by omega,
        show (((j + 2 : ℕ) : ℝ) - 1) = ((j + 1 : ℕ) : ℝ) by push_cast; ring, pow_add y j 2]
      calc ((m + 2).choose (j + 2) : ℝ) * (y ^ j * y ^ 2) * (1 - y) ^ (m - j) *
            (((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ))
          = (((m + 2).choose (j + 2) : ℝ) * ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
              y ^ 2 * (y ^ j * (1 - y) ^ (m - j)) := by ring
        _ = _ := by rw [hc]; push_cast; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hbin : ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * y ^ j * (1 - y) ^ (m - j) = 1 := by
      calc ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * y ^ j * (1 - y) ^ (m - j)
          = ∑ j ∈ Finset.range (m + 1), y ^ j * (1 - y) ^ (m - j) * (m.choose j : ℝ) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (y + (1 - y)) ^ m := (add_pow y (1 - y) m).symm
        _ = 1 := by simp
    rw [hbin, mul_one]

private lemma binom_sub_falling_second_moment (k : ℕ) (y : ℝ) :
    ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * y ^ i * (1 - y) ^ (k - i) *
        (((k - i : ℕ) : ℝ) * (((k - i : ℕ) : ℝ) - 1)) =
      (k : ℝ) * ((k : ℝ) - 1) * (1 - y) ^ 2 := by
  rw [← Finset.sum_range_reflect (fun i ↦ (k.choose i : ℝ) * y ^ i * (1 - y) ^ (k - i) *
    (((k - i : ℕ) : ℝ) * (((k - i : ℕ) : ℝ) - 1))) (k + 1)]
  have hcongr : ∀ j ∈ Finset.range (k + 1),
      (k.choose (k + 1 - 1 - j) : ℝ) * y ^ (k + 1 - 1 - j) * (1 - y) ^ (k - (k + 1 - 1 - j)) *
        (((k - (k + 1 - 1 - j) : ℕ) : ℝ) * (((k - (k + 1 - 1 - j) : ℕ) : ℝ) - 1)) =
      (k.choose j : ℝ) * (1 - y) ^ j * (1 - (1 - y)) ^ (k - j) *
        ((j : ℝ) * ((j : ℝ) - 1)) := fun j hj ↦ by
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show k + 1 - 1 - j = k - j by omega, Nat.sub_sub_self hjk, Nat.choose_symm hjk,
      sub_sub_cancel]; ring
  rw [Finset.sum_congr rfl hcongr, binom_falling_second_moment k (1 - y)]

private lemma binom_cross_moment (k : ℕ) (y : ℝ) :
    ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * y ^ i * (1 - y) ^ (k - i) * ((i : ℝ) * ((k - i : ℕ) : ℝ)) =
      (k : ℝ) * ((k : ℝ) - 1) * y * (1 - y) := by
  have h1 : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * y ^ i * (1 - y) ^ (k - i) * (i : ℝ) =
      (k : ℝ) * y := by
    calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * y ^ i * (1 - y) ^ (k - i) * (i : ℝ)
        = ∑ c : Fin (k + 1), (c.1 : ℝ) * binomProbDist k y c := by
          rw [← Fin.sum_univ_eq_sum_range (fun i ↦
            (k.choose i : ℝ) * y ^ i * (1 - y) ^ (k - i) * (i : ℝ))]
          refine Finset.sum_congr rfl fun c _ ↦ by rw [binomProbDist_apply]; ring
      _ = (k : ℝ) * y := sum_mul_binomProbDist k y
  have hsplit : ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * y ^ i * (1 - y) ^ (k - i) * ((i : ℝ) * ((k - i : ℕ) : ℝ)) =
      ((k : ℝ) - 1) * ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * y ^ i * (1 - y) ^ (k - i) * (i : ℝ) -
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * y ^ i * (1 - y) ^ (k - i) * ((i : ℝ) * ((i : ℝ) - 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]; ring
  rw [hsplit, h1, binom_falling_second_moment k y]; ring

/-- Interior without-replacement vs binomial approximation error
(`\eqref{without_replacement_function_approximation_error}`): for `1 ≤ k`, `2 ≤ n`,
`x ∈ (-1, 1)` with `y = (1 + x) / 2`, `(k - 1 : ℝ) ≤ n * y`, and `(k - 1 : ℝ) ≤ n * (1 - y)`,
`|F_n(x) - H_k(x)| ≤ 4 * (∏_{j<k} (1 - j / n))⁻¹ * y * (1 - y) * k * (k - 1) / n`. -/
theorem abs_hypergeomDrift_sub_driftPoly_of_interior_le {n k : ℕ}
    (hn : 2 ≤ n) (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : ℝ → ℝ} (hf : ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ Icc (0 : ℝ) 1)
    {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hy_lo : (k : ℝ) - 1 ≤ (n : ℝ) * ((1 + x) / 2))
    (hy_hi : (k : ℝ) - 1 ≤ (n : ℝ) * (1 - (1 + x) / 2)) :
    |hypergeomDrift n k p f x - driftPoly k p f x| ≤
      4 * (∏ j ∈ Finset.range k, (1 - (j : ℝ) / n))⁻¹ *
        ((1 + x) / 2) * (1 - (1 + x) / 2) * (k : ℝ) * ((k : ℝ) - 1) / n := by
  let y : ℝ := (1 + x) / 2
  have hy0 : 0 < y := by dsimp [y]; linarith [hx.1]
  have hy1 : y < 1 := by dsimp [y]; linarith [hx.2]
  have h1y0 : 0 < 1 - y := by linarith
  have hy_lo' : (k : ℝ) - 1 ≤ (n : ℝ) * y := hy_lo
  have hy_hi' : (k : ℝ) - 1 ≤ (n : ℝ) * (1 - y) := hy_hi
  have hn_pos : (0 : ℝ) < n := by positivity
  have hkn : k ≤ n := by
    by_cases hk1 : k = 1
    · omega
    · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
      exact_mod_cast (by nlinarith [hy_lo', hy_hi'] : (k : ℝ) ≤ n)
  let P : ℝ := ∏ j ∈ Finset.range k, (1 - (j : ℝ) / n)
  have hfac : ∀ j < k, 0 < 1 - (j : ℝ) / n ∧ 1 - (j : ℝ) / n ≤ 1 := fun j hj ↦ by
    have hjn : (j : ℝ) < n := by exact_mod_cast (hj.trans_le hkn)
    exact ⟨sub_pos.mpr ((div_lt_one hn_pos).mpr hjn), sub_le_self _ (by positivity)⟩
  have hP_pos : 0 < P := Finset.prod_pos fun j hj ↦ (hfac j (Finset.mem_range.mp hj)).1
  have hchoose_eq : (n.choose k : ℝ) = ((n : ℝ) ^ k / (k.factorial : ℝ)) * P := by
    have h := ring_choose_mul_eq_prod hn_pos.ne' 1 k
    rwa [mul_one, Ring.choose_natCast] at h
  let wHG : ℕ → ℝ := fun i ↦ (k.choose i : ℝ) * P⁻¹ *
    (∏ j ∈ Finset.range i, (y - (j : ℝ) / n)) * ∏ j ∈ Finset.range (k - i), (1 - y - (j : ℝ) / n)
  let wBin : ℕ → ℝ := fun i ↦ (k.choose i : ℝ) * y ^ i * (1 - y) ^ (k - i)
  have hFn_eq : hypergeomDrift n k p f x =
      2 * ∑ i ∈ Finset.range (k + 1), reinforcementProb p f ((i : ℝ) / k) * wHG i - 1 := by
    rw [hypergeomDrift_def, show (n : ℝ) * (1 + x) / 2 = (n : ℝ) * y by dsimp [y]; ring,
      show (n : ℝ) * (1 - x) / 2 = (n : ℝ) * (1 - y) by dsimp [y]; ring, mul_assoc]
    congr 2; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [ring_choose_mul_eq_prod hn_pos.ne' y i, ring_choose_mul_eq_prod hn_pos.ne' (1 - y) (k - i),
      hchoose_eq]
    have hfac_id : (i.factorial : ℝ) * ((k - i).factorial : ℝ) * (k.choose i : ℝ) =
        (k.factorial : ℝ) := by exact_mod_cast (by
      calc i.factorial * (k - i).factorial * k.choose i
          = k.choose i * i.factorial * (k - i).factorial := by ring
        _ = k.factorial := Nat.choose_mul_factorial_mul_factorial hik)
    have hpow_n : (n : ℝ) ^ i * (n : ℝ) ^ (k - i) = (n : ℝ) ^ k := by
      rw [← pow_add, Nat.add_sub_of_le hik]
    have hif : (i.factorial : ℝ) ≠ 0 := by positivity
    have hkif : ((k - i).factorial : ℝ) ≠ 0 := by positivity
    let Ai := ∏ j ∈ Finset.range i, (y - (j : ℝ) / n)
    let Ci := ∏ j ∈ Finset.range (k - i), (1 - y - (j : ℝ) / n)
    calc ((n : ℝ) ^ k / (k.factorial : ℝ) * P)⁻¹ *
          (reinforcementProb p f ((i : ℝ) / k) * (((n : ℝ) ^ i / (i.factorial : ℝ)) * Ai) *
            (((n : ℝ) ^ (k - i) / ((k - i).factorial : ℝ)) * Ci))
        = reinforcementProb p f ((i : ℝ) / k) *
            (((k.factorial : ℝ) / ((i.factorial : ℝ) * ((k - i).factorial : ℝ))) *
              (((n : ℝ) ^ i * (n : ℝ) ^ (k - i)) / (n : ℝ) ^ k) * P⁻¹ * Ai * Ci) := by
          rw [mul_inv, inv_div]; ring
      _ = reinforcementProb p f ((i : ℝ) / k) * ((k.choose i : ℝ) * P⁻¹ * Ai * Ci) := by
          rw [← hfac_id, hpow_n, div_self (pow_ne_zero k hn_pos.ne'),
            mul_div_cancel_left₀ _ (mul_ne_zero hif hkif)]
          ring
  have hHk_eq : driftPoly k p f x =
      2 * ∑ i ∈ Finset.range (k + 1), reinforcementProb p f ((i : ℝ) / k) * wBin i - 1 := by
    rw [driftPoly_eq_sum_binomProbDist]
    change ∑ c : Fin (k + 1),
        binomProbDist k y c * scaledReinforcement p f ((c.1 : ℝ) / k) = _
    have hsum1 := (isProbDist_binomProbDist k hy0.le hy1.le).sum_eq_one
    simp_rw [scaledReinforcement_def, mul_sub, mul_one, Finset.sum_sub_distrib, hsum1]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ reinforcementProb p f ((i : ℝ) / k) * wBin i),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ by rw [binomProbDist_apply]; dsimp [wBin]; ring
  have hdiff_le : |hypergeomDrift n k p f x - driftPoly k p f x| ≤
      2 * ∑ i ∈ Finset.range (k + 1), |wHG i - wBin i| := by
    have hsub_eq :
        (2 * ∑ i ∈ Finset.range (k + 1), reinforcementProb p f ((i : ℝ) / k) * wHG i - 1) -
          (2 * ∑ i ∈ Finset.range (k + 1), reinforcementProb p f ((i : ℝ) / k) * wBin i - 1) =
          2 * ∑ i ∈ Finset.range (k + 1),
            reinforcementProb p f ((i : ℝ) / k) * (wHG i - wBin i) := by
      rw [sub_sub_sub_cancel_right, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hFn_eq, hHk_eq, hsub_eq, abs_mul, abs_of_pos (by norm_num)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i hi ↦ ?_)) (by norm_num)
    have hik : (i : ℝ) / k ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one (by positivity)).mpr
      (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))⟩
    have hg := reinforcementProb_mem_Icc p (hf _ hik).1 (hf _ hik).2
    have hmin : 0 ≤ min p (1 - p) := le_min hp0 (by linarith)
    have hmax : max p (1 - p) ≤ 1 := max_le hp1 (by linarith)
    rw [abs_mul, abs_of_nonneg (hmin.trans hg.1)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hg.2.trans hmax)
  have hterm_le : ∀ i ∈ Finset.range (k + 1), |wHG i - wBin i| ≤ P⁻¹ * wBin i *
      ((1 - y) / (2 * n * y) * ((i : ℝ) * ((i : ℝ) - 1)) +
        y / (2 * n * (1 - y)) * (((k - i : ℕ) : ℝ) * (((k - i : ℕ) : ℝ) - 1)) +
        (i : ℝ) * ((k - i : ℕ) : ℝ) / n) := fun i hi ↦ by
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    let A := ∏ j ∈ Finset.range i, (y - (j : ℝ) / n)
    let B := ∏ j ∈ Finset.range i, (y * (1 - (j : ℝ) / n))
    let C := ∏ j ∈ Finset.range (k - i), (1 - y - (j : ℝ) / n)
    let D := ∏ r ∈ Finset.range (k - i), ((1 - y) * (1 - ((i + r : ℕ) : ℝ) / n))
    let Pi := ∏ j ∈ Finset.range i, (1 - (j : ℝ) / n)
    let Pr := ∏ r ∈ Finset.range (k - i), (1 - ((i + r : ℕ) : ℝ) / n)
    have hP_split : P = Pi * Pr := by
      dsimp [P, Pi, Pr]; conv_lhs => rw [← Nat.add_sub_of_le hik, Finset.prod_range_add]
    have hB_eq : B = y ^ i * Pi := by
      dsimp [B, Pi]; rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hD_eq : D = (1 - y) ^ (k - i) * Pr := by
      dsimp [D, Pr]; rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hC_sub_nn : ∀ r ∈ Finset.range (k - i), 0 ≤ 1 - y - (r : ℝ) / n := fun r hr ↦ by
      have : (r : ℝ) + 1 ≤ k := by
        exact_mod_cast Nat.succ_le_of_lt (by have := Finset.mem_range.mp hr; omega : r < k)
      rw [sub_nonneg, div_le_iff₀ hn_pos]; linarith [hy_hi']
    have hC_nn : 0 ≤ C := Finset.prod_nonneg hC_sub_nn
    have hC_le : C ≤ (1 - y) ^ (k - i) :=
      (Finset.prod_le_prod₀ hC_sub_nn fun _ _ ↦ sub_le_self _ (by positivity)).trans_eq (by simp)
    have hPi_pos : 0 < Pi := Finset.prod_pos fun j hj ↦
      (hfac j ((Finset.mem_range.mp hj).trans_le hik)).1
    have hPr_pos : 0 < Pr := Finset.prod_pos fun r hr ↦
      (hfac (i + r) (by have := Finset.mem_range.mp hr; omega)).1
    have hPi_le : Pi ≤ 1 := Finset.prod_le_one₀
      (fun j hj ↦ (hfac j ((Finset.mem_range.mp hj).trans_le hik)).1.le)
      (fun j hj ↦ (hfac j ((Finset.mem_range.mp hj).trans_le hik)).2)
    have hAB : |A - B| ≤ y ^ (i - 1) * (((1 - y) / n) * ((i : ℝ) * ((i : ℝ) - 1) / 2)) := by
      have hbd := abs_prod_sub_prod_le (fun j ↦ y - (j : ℝ) / n) (fun j ↦ y * (1 - (j : ℝ) / n)) y i
        (fun j hj ↦ by
          have : (j : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt (hj.trans_le hik)
          rw [sub_nonneg, div_le_iff₀ hn_pos]; linarith [hy_lo'])
        (fun j _ ↦ sub_le_self _ (by positivity))
        (fun j hj ↦ mul_nonneg hy0.le (hfac j (hj.trans_le hik)).1.le)
        (fun j hj ↦ mul_le_of_le_one_right hy0.le (hfac j (hj.trans_le hik)).2)
      refine hbd.trans_eq ?_
      have hsum : ∑ j ∈ Finset.range i, |y - (j : ℝ) / n - y * (1 - (j : ℝ) / n)| =
          ((1 - y) / n) * ((i : ℝ) * ((i : ℝ) - 1) / 2) := by
        have hcongr : ∀ j ∈ Finset.range i,
            |y - (j : ℝ) / n - y * (1 - (j : ℝ) / n)| = ((1 - y) / n) * (j : ℝ) := fun j _ ↦ by
          rw [show y - (j : ℝ) / n - y * (1 - (j : ℝ) / n) = -(((1 - y) / n) * (j : ℝ)) by ring,
            abs_neg, abs_of_nonneg (mul_nonneg (div_nonneg h1y0.le hn_pos.le) (Nat.cast_nonneg j))]
        rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, sum_range_cast_id]
      rw [hsum]
    have hCD : |C - D| ≤ (1 - y) ^ (k - i - 1) *
        ((y / n) * (((k - i : ℕ) : ℝ) * (((k - i : ℕ) : ℝ) - 1) / 2) +
          ((1 - y) / n) * ((i : ℝ) * ((k - i : ℕ) : ℝ))) := by
      have hbd := abs_prod_sub_prod_le (fun r ↦ 1 - y - (r : ℝ) / n)
        (fun r ↦ (1 - y) * (1 - ((i + r : ℕ) : ℝ) / n)) (1 - y) (k - i)
        (fun r hr ↦ hC_sub_nn r (Finset.mem_range.mpr hr))
        (fun r _ ↦ sub_le_self _ (by positivity))
        (fun r hr ↦ mul_nonneg h1y0.le (hfac (i + r) (by omega)).1.le)
        (fun r hr ↦ mul_le_of_le_one_right h1y0.le (hfac (i + r) (by omega)).2)
      refine hbd.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg h1y0.le _))
      calc ∑ r ∈ Finset.range (k - i), |1 - y - (r : ℝ) / n -
              (1 - y) * (1 - ((i + r : ℕ) : ℝ) / n)|
          ≤ ∑ r ∈ Finset.range (k - i), ((y / n) * (r : ℝ) + ((1 - y) / n) * (i : ℝ)) := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            rw [show 1 - y - (r : ℝ) / n - (1 - y) * (1 - ((i + r : ℕ) : ℝ) / n) =
                ((1 - y) / n) * (i : ℝ) - (y / n) * (r : ℝ) by push_cast; ring]
            exact (abs_sub _ _).trans_eq (by
              rw [abs_of_nonneg (mul_nonneg (div_nonneg h1y0.le hn_pos.le) (Nat.cast_nonneg i)),
                abs_of_nonneg (mul_nonneg (div_nonneg hy0.le hn_pos.le) (Nat.cast_nonneg r))]
              ring)
        _ = (y / n) * (((k - i : ℕ) : ℝ) * (((k - i : ℕ) : ℝ) - 1) / 2) +
              ((1 - y) / n) * ((i : ℝ) * ((k - i : ℕ) : ℝ)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_range_cast_id, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]; ring
    have h1_simp : y ^ (i - 1) * (((1 - y) / n) * ((i : ℝ) * ((i : ℝ) - 1) / 2)) *
        (1 - y) ^ (k - i) =
        y ^ i * (1 - y) ^ (k - i) * ((1 - y) / (2 * n * y) * ((i : ℝ) * ((i : ℝ) - 1))) := by
      rcases i with _ | i'
      · simp
      · rw [Nat.succ_sub_one, pow_succ]; field_simp [hy0.ne']
    have h2_simp : y ^ i * ((1 - y) ^ (k - i - 1) *
        ((y / n) * (((k - i : ℕ) : ℝ) * (((k - i : ℕ) : ℝ) - 1) / 2) +
          ((1 - y) / n) * ((i : ℝ) * ((k - i : ℕ) : ℝ)))) =
        y ^ i * (1 - y) ^ (k - i) *
          (y / (2 * n * (1 - y)) * (((k - i : ℕ) : ℝ) * (((k - i : ℕ) : ℝ) - 1)) +
            (i : ℝ) * ((k - i : ℕ) : ℝ) / n) := by
      rcases hki : k - i with _ | d
      · simp
      · rw [Nat.succ_sub_one, pow_succ]; field_simp [h1y0.ne']
    have hdiff_id : wHG i - wBin i = (k.choose i : ℝ) * P⁻¹ *
        ((A - B) * C + Pi * y ^ i * (C - D)) := by
      dsimp [wHG, wBin, A, C]; rw [hP_split, hB_eq, hD_eq]
      field_simp [hPi_pos.ne', hPr_pos.ne']; ring
    rw [hdiff_id, abs_mul,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr hP_pos.le))]
    calc (k.choose i : ℝ) * P⁻¹ * |(A - B) * C + Pi * y ^ i * (C - D)|
        ≤ (k.choose i : ℝ) * P⁻¹ * (|A - B| * C + Pi * y ^ i * |C - D|) := by
          refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans_eq ?_)
            (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr hP_pos.le))
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hC_nn, abs_of_nonneg hPi_pos.le,
            abs_of_nonneg (pow_nonneg hy0.le _)]
      _ ≤ (k.choose i : ℝ) * P⁻¹ *
            ((y ^ (i - 1) * (((1 - y) / n) * ((i : ℝ) * ((i : ℝ) - 1) / 2))) * (1 - y) ^ (k - i) +
              1 * y ^ i * ((1 - y) ^ (k - i - 1) *
                ((y / n) * (((k - i : ℕ) : ℝ) * (((k - i : ℕ) : ℝ) - 1) / 2) +
                  ((1 - y) / n) * ((i : ℝ) * ((k - i : ℕ) : ℝ))))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul hAB hC_le hC_nn (mul_nonneg (pow_nonneg hy0.le _)
              (mul_nonneg (div_nonneg h1y0.le hn_pos.le) (by
                rw [← sum_range_cast_id i]; exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))))
            (mul_le_mul (mul_le_mul_of_nonneg_right hPi_le (pow_nonneg hy0.le _)) hCD
              (abs_nonneg _) (mul_nonneg zero_le_one (pow_nonneg hy0.le _))))
            (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr hP_pos.le))
      _ = _ := by rw [h1_simp, one_mul, h2_simp]; dsimp [wBin]; ring
  have hsum_eq : ∑ i ∈ Finset.range (k + 1), P⁻¹ * wBin i *
        ((1 - y) / (2 * n * y) * ((i : ℝ) * ((i : ℝ) - 1)) +
          y / (2 * n * (1 - y)) * (((k - i : ℕ) : ℝ) * (((k - i : ℕ) : ℝ) - 1)) +
          (i : ℝ) * ((k - i : ℕ) : ℝ) / n) =
      P⁻¹ * ((1 - y) / (2 * n * y) * ∑ i ∈ Finset.range (k + 1),
            wBin i * ((i : ℝ) * ((i : ℝ) - 1)) +
          y / (2 * n * (1 - y)) * ∑ i ∈ Finset.range (k + 1),
            wBin i * (((k - i : ℕ) : ℝ) * (((k - i : ℕ) : ℝ) - 1)) +
          (∑ i ∈ Finset.range (k + 1), wBin i * ((i : ℝ) * ((k - i : ℕ) : ℝ))) / n) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 2
    · rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  calc |hypergeomDrift n k p f x - driftPoly k p f x|
      ≤ 2 * ∑ i ∈ Finset.range (k + 1), |wHG i - wBin i| := hdiff_le
    _ ≤ 2 * ∑ i ∈ Finset.range (k + 1), P⁻¹ * wBin i *
          ((1 - y) / (2 * n * y) * ((i : ℝ) * ((i : ℝ) - 1)) +
            y / (2 * n * (1 - y)) * (((k - i : ℕ) : ℝ) * (((k - i : ℕ) : ℝ) - 1)) +
            (i : ℝ) * ((k - i : ℕ) : ℝ) / n) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by norm_num)
    _ = 2 * P⁻¹ *
          ((1 - y) / (2 * n * y) * ∑ i ∈ Finset.range (k + 1), wBin i * ((i : ℝ) * ((i : ℝ) - 1)) +
            y / (2 * n * (1 - y)) * ∑ i ∈ Finset.range (k + 1),
              wBin i * (((k - i : ℕ) : ℝ) * (((k - i : ℕ) : ℝ) - 1)) +
            (∑ i ∈ Finset.range (k + 1), wBin i * ((i : ℝ) * ((k - i : ℕ) : ℝ))) / n) := by
        rw [hsum_eq]; ring
    _ = 2 * P⁻¹ *
          ((1 - y) / (2 * n * y) * ((k : ℝ) * ((k : ℝ) - 1) * y ^ 2) +
            y / (2 * n * (1 - y)) * ((k : ℝ) * ((k : ℝ) - 1) * (1 - y) ^ 2) +
            ((k : ℝ) * ((k : ℝ) - 1) * y * (1 - y)) / n) := by
        rw [binom_falling_second_moment, binom_sub_falling_second_moment, binom_cross_moment]
    _ = 4 * P⁻¹ * y * (1 - y) * (k : ℝ) * ((k : ℝ) - 1) / n := by
        field_simp [hy0.ne', h1y0.ne', hn_pos.ne']; ring

/-! ### Grid `C^2` Approximation of `F_n` (`\eqref{F_{n}_approximation_error}`) -/

/-- Grid `C^2` approximation error (`\eqref{F_{n}_approximation_error}`): for `2 ≤ n`, `1 ≤ k ≤ n`,
`m ≤ n`, `x = 2 * m / n - 1`, and `f ∈ C^2[0, 1]` with `|f''| ≤ M₂`,
`|F_n(x) - \hat{g}((1 + x) / 2)| ≤ (3 / 4) |2 p - 1| M₂ (1 - x^2) (n - k) / (k (n - 1))`. -/
theorem abs_hypergeomDrift_sub_scaledReinforcement_grid_le {n k m : ℕ}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) (hmn : m ≤ n) (p : ℝ)
    {f f' f'' : ℝ → ℝ} {M₂ : ℝ}
    (hf_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hf'_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f' (f'' t) (Icc 0 1) t)
    (hf''_cont : ContinuousOn f'' (Icc 0 1))
    (hM₂ : ∀ t ∈ Icc (0 : ℝ) 1, |f'' t| ≤ M₂) :
    |hypergeomDrift n k p f (2 * (m : ℝ) / n - 1) -
        scaledReinforcement p f ((1 + (2 * (m : ℝ) / n - 1)) / 2)| ≤
      (3 / 4 : ℝ) * |2 * p - 1| * M₂ * (1 - (2 * (m : ℝ) / n - 1) ^ 2) * ((n : ℝ) - k) /
        ((k : ℝ) * ((n : ℝ) - 1)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hk_pos : (0 : ℝ) < k := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := (by exact_mod_cast hn)
    linarith
  let x : ℝ := 2 * (m : ℝ) / n - 1
  let y : ℝ := (m : ℝ) / n
  have hy_eq : (1 + x) / 2 = y := by dsimp [x, y]; field_simp [hn_pos.ne']; ring
  have hy_mem : y ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast hmn)⟩
  have hnode : ∀ c : Fin (k + 1), ((c.1 : ℝ) / k) ∈ Icc (0 : ℝ) 1 := fun c ↦
    ⟨by positivity, (div_le_one hk_pos).mpr (by exact_mod_cast Nat.lt_succ_iff.mp c.2)⟩
  let Λ : C(Icc (0 : ℝ) 1, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun ψ ↦ ∑ c : Fin (k + 1),
        hypergeomProbDist n m k c * ψ ⟨(c.1 : ℝ) / k, hnode c⟩
      map_add' := fun ψ₁ ψ₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r ψ ↦ by simp [mul_left_comm, Finset.mul_sum] }
  have hdist := isProbDist_hypergeomProbDist hmn hkn
  have hpos : ∀ ψ : C(Icc (0 : ℝ) 1, ℝ), (∀ t, 0 ≤ ψ t) → 0 ≤ Λ ψ := fun ψ hψ ↦ by
    simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk]
    exact Finset.sum_nonneg fun c _ ↦ mul_nonneg (hdist.nonneg c) (hψ _)
  have h1 : Λ 1 = 1 := by
    simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_one, Pi.one_apply, mul_one]
    exact hdist.sum_eq_one
  have hid : Λ unitCoord = y := by
    simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk, unitCoord_apply]
    have h1m := sum_mul_hypergeomProbDist (by omega : 1 ≤ n) hmn hkn
    calc ∑ c : Fin (k + 1), hypergeomProbDist n m k c * ((c.1 : ℝ) / k)
        = (k : ℝ)⁻¹ * ∑ c : Fin (k + 1), (c.1 : ℝ) * hypergeomProbDist n m k c := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by ring
      _ = (k : ℝ)⁻¹ * ((k : ℝ) * y) := by rw [h1m]
      _ = y := by field_simp [hk_pos.ne']
  have hvar : Λ ((unitCoord - ContinuousMap.const _ y) ^ 2) =
      y * (1 - y) * ((n : ℝ) - k) / ((k : ℝ) * ((n : ℝ) - 1)) := by
    have h2 := hypergeom_second_central_moment hn hk y
    have hny1 : (n : ℝ) * y = (m : ℝ) := by dsimp [y]; field_simp [hn_pos.ne']
    have hny2 : (n : ℝ) * (1 - y) = ((n - m : ℕ) : ℝ) := by
      dsimp [y]; rw [Nat.cast_sub hmn]; field_simp [hn_pos.ne']
    rw [hny1, hny2] at h2
    simp_rw [Ring.choose_natCast] at h2
    have hcho : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
    simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_pow, Pi.pow_apply,
      ContinuousMap.coe_sub, Pi.sub_apply, unitCoord_apply, ContinuousMap.const_apply]
    have hlhs : ∑ c : Fin (k + 1), hypergeomProbDist n m k c * ((c.1 : ℝ) / k - y) ^ 2 =
        (n.choose k : ℝ)⁻¹ * ∑ i ∈ Finset.range (k + 1),
          ((i : ℝ) / k - y) ^ 2 * (m.choose i : ℝ) * ((n - m).choose (k - i) : ℝ) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦
        ((i : ℝ) / k - y) ^ 2 * (m.choose i : ℝ) * ((n - m).choose (k - i) : ℝ)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hypergeomProbDist_apply, Nat.cast_mul]; ring
    rw [hlhs, h2]; field_simp [hcho]
  let φ : ℝ → ℝ := scaledReinforcement p f
  let φ' : ℝ → ℝ := fun t ↦ 2 * (2 * p - 1) * f' t
  let φ'' : ℝ → ℝ := fun t ↦ 2 * (2 * p - 1) * f'' t
  have hφ_eq : φ = fun t ↦ 2 * (2 * p - 1) * f t + (1 - 2 * p) := by
    ext t; simp [φ, scaledReinforcement_def]; ring
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Icc 0 1) t := fun t ht ↦ by
    rw [hφ_eq]; exact ((hf_deriv t ht).const_mul (2 * (2 * p - 1))).add_const (1 - 2 * p)
  have hφ'_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ' (φ'' t) (Icc 0 1) t := fun t ht ↦
    (hf'_deriv t ht).const_mul (2 * (2 * p - 1))
  have hφ''_cont : ContinuousOn φ'' (Icc 0 1) := continuousOn_const.mul hf''_cont
  have hφ_cont : ContinuousOn φ (Icc 0 1) := fun t ht ↦ (hφ_deriv t ht).continuousWithinAt
  let φC : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨(Icc (0 : ℝ) 1).domRestrict φ, continuousOn_iff_continuous_domRestrict.mp hφ_cont⟩
  have hgt := abs_posLinearFunctional_sub_taylor_le Λ hpos h1 hy_mem hid hφ_deriv hφ'_deriv
    hφ''_cont φC (fun _ ↦ rfl)
  have hφ''_bdd : ∀ t ∈ Icc (0 : ℝ) 1, |φ'' t| ≤ 2 * |2 * p - 1| * M₂ := fun t ht ↦ by
    calc |φ'' t| = 2 * |2 * p - 1| * |f'' t| := by
          dsimp [φ'']; rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
      _ ≤ 2 * |2 * p - 1| * M₂ := mul_le_mul_of_nonneg_left (hM₂ t ht) (by positivity)
  have hlcm : leastConcaveMajorant φ''
      ((1 / 3 : ℝ) * Real.sqrt
        (Λ ((unitCoord - ContinuousMap.const _ y) ^ 4) /
          Λ ((unitCoord - ContinuousMap.const _ y) ^ 2))) ≤ 4 * |2 * p - 1| * M₂ :=
    (leastConcaveMajorant_le_two_mul hφ''_bdd _).trans_eq (by ring)
  have hvar_nn : 0 ≤ Λ ((unitCoord - ContinuousMap.const _ y) ^ 2) :=
    hpos _ fun t ↦ sq_nonneg _
  have hΛφC : Λ φC = hypergeomDrift n k p f x :=
    (hypergeomDrift_grid_eq (by omega : 1 ≤ n) hmn hkn p f).symm
  have htri : |Λ φC - φ y| ≤
      |Λ φC - φ y - (1 / 2 : ℝ) * φ'' y * Λ ((unitCoord - ContinuousMap.const _ y) ^ 2)| +
        |(1 / 2 : ℝ) * φ'' y * Λ ((unitCoord - ContinuousMap.const _ y) ^ 2)| := by
    have h := abs_add_le
      (Λ φC - φ y - (1 / 2 : ℝ) * φ'' y * Λ ((unitCoord - ContinuousMap.const _ y) ^ 2))
      ((1 / 2 : ℝ) * φ'' y * Λ ((unitCoord - ContinuousMap.const _ y) ^ 2))
    rwa [sub_add_cancel] at h
  have hterm2 : |(1 / 2 : ℝ) * φ'' y * Λ ((unitCoord - ContinuousMap.const _ y) ^ 2)| ≤
      |2 * p - 1| * M₂ * Λ ((unitCoord - ContinuousMap.const _ y) ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_nonneg hvar_nn]
    calc (1 / 2 : ℝ) * |φ'' y| * Λ ((unitCoord - ContinuousMap.const _ y) ^ 2)
        ≤ (1 / 2 : ℝ) * (2 * |2 * p - 1| * M₂) * Λ ((unitCoord - ContinuousMap.const _ y) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hφ''_bdd y hy_mem) (by norm_num))
            hvar_nn
      _ = _ := by ring
  have hterm1 : (1 / 2 : ℝ) * Λ ((unitCoord - ContinuousMap.const _ y) ^ 2) *
      leastConcaveMajorant φ''
        ((1 / 3 : ℝ) * Real.sqrt
          (Λ ((unitCoord - ContinuousMap.const _ y) ^ 4) /
            Λ ((unitCoord - ContinuousMap.const _ y) ^ 2))) ≤
      2 * |2 * p - 1| * M₂ * Λ ((unitCoord - ContinuousMap.const _ y) ^ 2) :=
    (mul_le_mul_of_nonneg_left hlcm (by positivity)).trans_eq (by ring)
  rw [hy_eq, ← hΛφC]
  calc |Λ φC - φ y|
      ≤ 3 * |2 * p - 1| * M₂ * Λ ((unitCoord - ContinuousMap.const _ y) ^ 2) := by
        linarith [htri, hgt, hterm1, hterm2]
    _ = (3 / 4 : ℝ) * |2 * p - 1| * M₂ * (1 - x ^ 2) * ((n : ℝ) - k) /
          ((k : ℝ) * ((n : ℝ) - 1)) := by
        rw [hvar, show (1 - x ^ 2) = 4 * y * (1 - y) by dsimp [x, y]; field_simp [hn_pos.ne']; ring]
        ring

/-- Uniform `O(1 / k)` grid approximation corollary of
`abs_hypergeomDrift_sub_scaledReinforcement_grid_le` (`\eqref{F_{n}_approximation_error}`). -/
theorem abs_hypergeomDrift_sub_scaledReinforcement_grid_le_div {n k m : ℕ}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) (hmn : m ≤ n) (p : ℝ)
    {f f' f'' : ℝ → ℝ} {M₂ : ℝ}
    (hf_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hf'_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f' (f'' t) (Icc 0 1) t)
    (hf''_cont : ContinuousOn f'' (Icc 0 1)) (hM₂ : ∀ t ∈ Icc (0 : ℝ) 1, |f'' t| ≤ M₂) :
    |hypergeomDrift n k p f (2 * (m : ℝ) / n - 1) -
        scaledReinforcement p f ((1 + (2 * (m : ℝ) / n - 1)) / 2)| ≤
      (3 / 4 : ℝ) * |2 * p - 1| * M₂ / k := by
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg (f'' 0)).trans (hM₂ 0 ⟨le_rfl, zero_le_one⟩)
  have hmain := abs_hypergeomDrift_sub_scaledReinforcement_grid_le hn hk hkn hmn p hf_deriv
    hf'_deriv hf''_cont hM₂
  have hn_pos : (0 : ℝ) < n := by positivity
  have hk_pos : (0 : ℝ) < k := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ n from by exact_mod_cast hn]
  let x : ℝ := 2 * (m : ℝ) / n - 1
  have hx_mem : x ∈ Icc (-1 : ℝ) 1 := by
    have hm2 : 2 * (m : ℝ) / n ≤ 2 := by
      rw [mul_div_assoc]; linarith [(div_le_one hn_pos).mpr (by exact_mod_cast hmn : (m : ℝ) ≤ n)]
    exact ⟨by dsimp [x]; linarith [show (0 : ℝ) ≤ 2 * (m : ℝ) / n by positivity],
      by dsimp [x]; linarith⟩
  have hfac_le : (1 - x ^ 2) * ((n : ℝ) - k) / ((k : ℝ) * ((n : ℝ) - 1)) ≤ 1 / k := by
    have hnk_nn : 0 ≤ (n : ℝ) - k := sub_nonneg.mpr (by exact_mod_cast hkn)
    have hnk_le : (n : ℝ) - k ≤ (n : ℝ) - 1 := by
      linarith [show (1 : ℝ) ≤ k from by exact_mod_cast hk]
    have hx2_nn : 0 ≤ 1 - x ^ 2 := by nlinarith [hx_mem.1, hx_mem.2]
    calc (1 - x ^ 2) * ((n : ℝ) - k) / ((k : ℝ) * ((n : ℝ) - 1))
        ≤ 1 * ((n : ℝ) - 1) / ((k : ℝ) * ((n : ℝ) - 1)) := by
          gcongr; nlinarith [sq_nonneg x]
      _ = 1 / k := by field_simp [hk_pos.ne', hn1_pos.ne']
  calc |hypergeomDrift n k p f x - scaledReinforcement p f ((1 + x) / 2)|
      ≤ (3 / 4 : ℝ) * |2 * p - 1| * M₂ *
          ((1 - x ^ 2) * ((n : ℝ) - k) / ((k : ℝ) * ((n : ℝ) - 1))) := by
        linarith [hmain, show (3 / 4 : ℝ) * |2 * p - 1| * M₂ * (1 - x ^ 2) * ((n : ℝ) - k) /
          ((k : ℝ) * ((n : ℝ) - 1)) = (3 / 4 : ℝ) * |2 * p - 1| * M₂ *
          ((1 - x ^ 2) * ((n : ℝ) - k) / ((k : ℝ) * ((n : ℝ) - 1))) by ring]
    _ ≤ (3 / 4 : ℝ) * |2 * p - 1| * M₂ * (1 / k) := by gcongr
    _ = (3 / 4 : ℝ) * |2 * p - 1| * M₂ / k := by ring

end

end Papers.arxiv_2507_14626

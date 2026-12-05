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

public import Papers.arxiv_2512_17399.FamiliesAndAlgebra
public import Papers.arxiv_2512_17399.Spectral

import PaperLib.Analysis.Matrix.Perturbation

/-!
# Spectral Comparison Criteria and Localization Bounds

Formalization of the numerical-radius comparison criteria and Gershgorin/Perron localization
bounds from Section 2 of Simon Marionnet, *Minimizing numerical radius of weighted cyclic
matrices under permutation of the weights* (`arXiv:2512.17399`,
DOI `10.1016/j.laa.2026.02.007`), proved under standard Lean axioms:

* `prop_same_oddIndexSet_le_iff`, `prop_same_oddIndexSet_lt_iff`: exact comparison of numerical
  radii within each odd-position family via `adjSqSum`.
* `prop_min_des_familles`, `prop_min_des_familles_strict`,
  `mem_familyMinimizers_of_mem_minimizingReps`: unique numerical-radius minimizers within each of
  the 10 families of $S_6 / H_6$, restricting $\mathcal{M}_6$ to the 10 family minimizers.
* `discriminantDelta_pos`, `critPointMax_lt_four_mul_sq`, `prop_delta_alpha_zero_beta_pos`,
  `prop_delta_alpha_zero_beta_neg`, `prop_delta_alpha_neg`, `prop_delta_alpha_pos`: critical-point
  comparison criteria for pairs of permutations.
* `prop_loc_rayon_num`, `prop_loc_rayon_num_strict`: non-strict and strict Gershgorin/Perron
  localization $g_\sigma / 2 < w(A_\sigma) < G_\sigma / 2$.
* `prop_gershgo_alpha_neg`, `prop_gershgo_alpha_pos`, `prop_gershgo_alpha_neg_le`,
  `prop_gershgo_alpha_pos_le`: localization-based numerical-radius comparison criteria.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2512_17399

/-! ### Private spectral comparison helpers -/

private lemma numericalRadius_lt_of_four_mul_sq_lt {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    {σ μ : Equiv.Perm (Fin 6)}
    (hlt : (2 * (weightedCyclicMatrixC a σ).numericalRadius) ^ 2 <
      (2 * (weightedCyclicMatrixC a μ).numericalRadius) ^ 2) :
    (weightedCyclicMatrixC a σ).numericalRadius < (weightedCyclicMatrixC a μ).numericalRadius := by
  have hσ := two_mul_numericalRadius_pos ha σ
  have hμ := two_mul_numericalRadius_pos ha μ
  nlinarith

private lemma numericalRadius_eq_of_four_mul_sq_eq {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    {σ μ : Equiv.Perm (Fin 6)}
    (heq : (2 * (weightedCyclicMatrixC a σ).numericalRadius) ^ 2 =
      (2 * (weightedCyclicMatrixC a μ).numericalRadius) ^ 2) :
    (weightedCyclicMatrixC a σ).numericalRadius = (weightedCyclicMatrixC a μ).numericalRadius := by
  have hσ := two_mul_numericalRadius_pos ha σ
  have hμ := two_mul_numericalRadius_pos ha μ
  nlinarith

private lemma numericalRadius_lt_of_reducedPoly_sub_pos {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    {σ μ : Equiv.Perm (Fin 6)}
    (hpos : 0 < (reducedPoly a σ - reducedPoly a μ).eval
      ((2 * (weightedCyclicMatrixC a σ).numericalRadius) ^ 2)) :
    (weightedCyclicMatrixC a σ).numericalRadius < (weightedCyclicMatrixC a μ).numericalRadius :=
  numericalRadius_lt_of_four_mul_sq_lt ha <|
    lemma_trivial_one (reducedPoly_monic a μ)
      (reducedPoly_eval_four_mul_sq_eq_zero ha σ)
      (reducedPoly_eval_four_mul_sq_eq_zero ha μ)
      (fun _ ht ↦ le_four_mul_sq_of_reducedPoly_eval_eq_zero ha μ ht)
      hpos

private lemma numericalRadius_lt_of_reducedPoly_sub_pos_ge {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    {σ μ : Equiv.Perm (Fin 6)}
    (hpos : ∀ t, (2 * (weightedCyclicMatrixC a μ).numericalRadius) ^ 2 ≤ t →
      0 < (reducedPoly a σ - reducedPoly a μ).eval t) :
    (weightedCyclicMatrixC a σ).numericalRadius < (weightedCyclicMatrixC a μ).numericalRadius :=
  numericalRadius_lt_of_four_mul_sq_lt ha <|
    lemma_trivial_two (reducedPoly_monic a μ)
      (reducedPoly_eval_four_mul_sq_eq_zero ha σ)
      (reducedPoly_eval_four_mul_sq_eq_zero ha μ)
      (fun _ ht ↦ le_four_mul_sq_of_reducedPoly_eval_eq_zero ha μ ht)
      hpos

private lemma alphaDiff_swap (a : Fin 6 → ℝ) (σ μ : Equiv.Perm (Fin 6)) :
    alphaDiff a μ σ = -alphaDiff a σ μ := by
  simp only [alphaDiff_def]
  ring

private lemma betaDiff_swap (a : Fin 6 → ℝ) (σ μ : Equiv.Perm (Fin 6)) :
    betaDiff a μ σ = -betaDiff a σ μ := by
  simp only [betaDiff_def]
  ring

private lemma evenOddProdSqSum_eq_prod_add_compl (a : Fin 6 → ℝ) (μ : Equiv.Perm (Fin 6)) :
    evenOddProdSqSum a μ =
      (∏ x ∈ oddIndexSet μ, a x ^ 2) + (∏ x ∈ (oddIndexSet μ)ᶜ, a x ^ 2) := by
  have hne : ∀ i j : Fin 6, i ≠ j → μ i ≠ μ j := fun i j hij h ↦ hij (μ.injective h)
  have hcompl : (oddIndexSet μ)ᶜ = ({μ 1, μ 3, μ 5} : Finset (Fin 6)) := by
    ext x
    simp only [Finset.mem_compl, oddIndexSet_def, Finset.mem_insert, Finset.mem_singleton]
    have hx : x = μ (μ.symm x) := (μ.apply_symm_apply x).symm
    have hcases : μ.symm x = 0 ∨ μ.symm x = 1 ∨ μ.symm x = 2 ∨
        μ.symm x = 3 ∨ μ.symm x = 4 ∨ μ.symm x = 5 := by
      generalize μ.symm x = k
      fin_cases k <;> simp
    constructor
    · intro h
      rcases hcases with h0 | h1 | h2 | h3 | h4 | h5
      · exact absurd (by rw [hx, h0]) (fun hh ↦ h (Or.inl hh))
      · exact Or.inl (by rw [hx, h1])
      · exact absurd (by rw [hx, h2]) (fun hh ↦ h (Or.inr (Or.inl hh)))
      · exact Or.inr (Or.inl (by rw [hx, h3]))
      · exact absurd (by rw [hx, h4]) (fun hh ↦ h (Or.inr (Or.inr hh)))
      · exact Or.inr (Or.inr (by rw [hx, h5]))
    · intro h hor
      rcases h with rfl | rfl | rfl <;> rcases hor with heq | heq | heq <;>
        exact absurd (μ.injective heq) (by decide)
  rw [evenOddProdSqSum_def, hcompl, oddIndexSet_def]
  rw [Finset.prod_insert (by simp [hne 0 2 (by decide), hne 0 4 (by decide)])]
  rw [Finset.prod_insert (by simp [hne 2 4 (by decide)])]
  rw [Finset.prod_singleton]
  rw [Finset.prod_insert (by simp [hne 1 3 (by decide), hne 1 5 (by decide)])]
  rw [Finset.prod_insert (by simp [hne 3 5 (by decide)])]
  rw [Finset.prod_singleton]
  ring

private lemma evenOddProdSqSum_eq_of_oddIndexSet_eq (a : Fin 6 → ℝ) {σ μ : Equiv.Perm (Fin 6)}
    (hodd : oddIndexSet σ = oddIndexSet μ) :
    evenOddProdSqSum a σ = evenOddProdSqSum a μ := by
  rw [evenOddProdSqSum_eq_prod_add_compl, evenOddProdSqSum_eq_prod_add_compl, hodd]

/-! ### 1. Same-family numerical-radius comparison -/

/-- For permutations $\sigma, \mu \in S_6$ in the same odd-position family,
$w(A_\sigma) < w(A_\mu)$ if and only if
$\sum_i a_{\sigma(i)}^2 a_{\sigma(i+1)}^2 < \sum_i a_{\mu(i)}^2 a_{\mu(i+1)}^2$. -/
theorem prop_same_oddIndexSet_lt_iff {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    {σ μ : Equiv.Perm (Fin 6)} (hodd : oddIndexSet σ = oddIndexSet μ) :
    (weightedCyclicMatrixC a σ).numericalRadius < (weightedCyclicMatrixC a μ).numericalRadius ↔
      adjSqSum a σ < adjSqSum a μ := by
  have heven : evenOddProdSqSum a σ = evenOddProdSqSum a μ :=
    evenOddProdSqSum_eq_of_oddIndexSet_eq a hodd
  have hβ : betaDiff a σ μ = 0 := by
    rw [betaDiff_def, heven]
    ring
  have hpos_iff : 0 < alphaDiff a σ μ ↔ adjSqSum a σ < adjSqSum a μ := by
    rw [alphaDiff_def, sub_pos, nonAdjSqSum_lt_iff_adjSqSum_lt]
  rw [← hpos_iff]
  constructor
  · intro hlt
    rcases lt_trichotomy (alphaDiff a σ μ) 0 with hneg | hzero | hpos
    · exfalso
      have hμ_lt_σ :
          (weightedCyclicMatrixC a μ).numericalRadius <
            (weightedCyclicMatrixC a σ).numericalRadius := by
        refine numericalRadius_lt_of_reducedPoly_sub_pos ha ?_
        rw [reducedPoly_sub_eval, alphaDiff_swap, betaDiff_swap, hβ, neg_zero, add_zero]
        exact mul_pos (neg_pos.mpr hneg) (sq_pos_of_pos (two_mul_numericalRadius_pos ha μ))
      linarith
    · exfalso
      have hna : nonAdjSqSum a σ = nonAdjSqSum a μ := by
        rw [alphaDiff_def] at hzero
        linarith
      have hpoly : reducedPoly a σ = reducedPoly a μ := by
        rw [reducedPoly_def, reducedPoly_def, hna, heven]
      have hle1 : (2 * (weightedCyclicMatrixC a σ).numericalRadius) ^ 2 ≤
          (2 * (weightedCyclicMatrixC a μ).numericalRadius) ^ 2 := by
        apply le_four_mul_sq_of_reducedPoly_eval_eq_zero ha μ
        rw [← hpoly]
        exact reducedPoly_eval_four_mul_sq_eq_zero ha σ
      have hle2 : (2 * (weightedCyclicMatrixC a μ).numericalRadius) ^ 2 ≤
          (2 * (weightedCyclicMatrixC a σ).numericalRadius) ^ 2 := by
        apply le_four_mul_sq_of_reducedPoly_eval_eq_zero ha σ
        rw [hpoly]
        exact reducedPoly_eval_four_mul_sq_eq_zero ha μ
      have heq := numericalRadius_eq_of_four_mul_sq_eq ha (le_antisymm hle1 hle2)
      linarith
    · exact hpos
  · intro hpos
    refine numericalRadius_lt_of_reducedPoly_sub_pos ha ?_
    rw [reducedPoly_sub_eval, hβ, add_zero]
    exact mul_pos hpos (sq_pos_of_pos (two_mul_numericalRadius_pos ha σ))

/-- For permutations $\sigma, \mu \in S_6$ in the same odd-position family,
$w(A_\sigma) \le w(A_\mu)$ if and only if
$\sum_i a_{\sigma(i)}^2 a_{\sigma(i+1)}^2 \le \sum_i a_{\mu(i)}^2 a_{\mu(i+1)}^2$. -/
theorem prop_same_oddIndexSet_le_iff {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    {σ μ : Equiv.Perm (Fin 6)} (hodd : oddIndexSet σ = oddIndexSet μ) :
    (weightedCyclicMatrixC a σ).numericalRadius ≤ (weightedCyclicMatrixC a μ).numericalRadius ↔
      adjSqSum a σ ≤ adjSqSum a μ := by
  rw [← not_lt, ← not_lt, prop_same_oddIndexSet_lt_iff ha hodd.symm]

/-! ### 2. Numerical-radius minimizers within the 10 families -/

/-- Each of the 10 permutations in `familyMinimizers` minimizes the numerical radius $w(A_\mu)$
among all canonical representatives $\mu$ in its odd-position family. -/
theorem prop_min_des_familles {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    {σ μ : Equiv.Perm (Fin 6)} (hσ : σ ∈ familyMinimizers) (hμ : IsCanonicalRep μ)
    (hodd : oddIndexSet σ = oddIndexSet μ) :
    (weightedCyclicMatrixC a σ).numericalRadius ≤ (weightedCyclicMatrixC a μ).numericalRadius :=
  (prop_same_oddIndexSet_le_iff ha hodd).mpr (adjSqSum_familyMinimizer_le ha hσ hμ hodd)

/-- Each of the 10 permutations in `familyMinimizers` strictly minimizes the numerical radius
$w(A_\mu)$ over all other canonical representatives $\mu \ne \sigma$ in its odd-position family. -/
theorem prop_min_des_familles_strict {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    {σ μ : Equiv.Perm (Fin 6)} (hσ : σ ∈ familyMinimizers) (hμ : IsCanonicalRep μ)
    (hodd : oddIndexSet σ = oddIndexSet μ) (hne : μ ≠ σ) :
    (weightedCyclicMatrixC a σ).numericalRadius < (weightedCyclicMatrixC a μ).numericalRadius :=
  (prop_same_oddIndexSet_lt_iff ha hodd).mpr (adjSqSum_familyMinimizer_lt ha hσ hμ hodd hne)

/-- Every canonical minimizing permutation in $\mathcal{M}_6$ belongs to `familyMinimizers`. -/
theorem mem_familyMinimizers_of_mem_minimizingReps :
    minimizingReps 6 ⊆ (familyMinimizers : Set (Equiv.Perm (Fin 6))) := by
  intro μ hμ
  rw [mem_minimizingReps_iff] at hμ
  rcases hμ with ⟨hcan, a, ha, hmin⟩
  obtain ⟨σ, hσ, hodd⟩ := exists_familyMinimizer_same_oddIndexSet hcan
  rcases eq_or_ne μ σ with rfl | hne
  · exact hσ
  · exfalso
    have hlt := prop_min_des_familles_strict ha hσ hcan hodd hne
    linarith [hmin σ]

/-! ### 3. Critical-point comparison criteria -/

private lemma reducedPoly_vieta {a : Fin 6 → ℝ} (ha : IsValidWeights a) (σ : Equiv.Perm (Fin 6)) :
    ∃ r₁ r₂ r₃ : ℝ,
      r₁ = (2 * (weightedCyclicMatrixC a σ).numericalRadius) ^ 2 ∧
      0 ≤ r₃ ∧ r₃ ≤ r₂ ∧ r₂ < r₁ ∧
      (∑ i : Fin 6, a i ^ 2) = r₁ + r₂ + r₃ ∧
      nonAdjSqSum a σ = r₁ * r₂ + r₁ * r₃ + r₂ * r₃ := by
  obtain ⟨r₁, r₂, r₃, hr₁, hr₃_nn, hr₃₂, hr₂₁, hfac⟩ := reducedPoly_splits_and_simple_top_root ha σ
  have hrhs :
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
          (Polynomial.X - Polynomial.C r₃) =
        Polynomial.X ^ 3 - Polynomial.C (r₁ + r₂ + r₃) * Polynomial.X ^ 2 +
          Polynomial.C (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * Polynomial.X -
          Polynomial.C (r₁ * r₂ * r₃) := by
    simp only [map_add, map_mul]
    ring
  have heq :
      Polynomial.X ^ 3 - Polynomial.C (∑ i : Fin 6, a i ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (nonAdjSqSum a σ) * Polynomial.X +
          Polynomial.C (-evenOddProdSqSum a σ - 2 * ∏ i : Fin 6, a i) =
        Polynomial.X ^ 3 - Polynomial.C (r₁ + r₂ + r₃) * Polynomial.X ^ 2 +
          Polynomial.C (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * Polynomial.X -
          Polynomial.C (r₁ * r₂ * r₃) := by
    rw [← reducedPoly_def, hfac, hrhs]
  have hc2 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 2) heq
  have hc1 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 1) heq
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at hc2 hc1
  norm_num at hc2 hc1
  exact ⟨r₁, r₂, r₃, hr₁, hr₃_nn, hr₃₂, hr₂₁, by linarith, by linarith⟩

/-- The reduced discriminant $\Delta = (\sum_i a_i^2)^2 - 3 c_2(\sigma)$ is strictly positive for
every valid weight sequence $a \in \mathcal{A}_6$ and $\sigma \in S_6$. -/
theorem discriminantDelta_pos {a : Fin 6 → ℝ} (ha : IsValidWeights a) (σ : Equiv.Perm (Fin 6)) :
    0 < discriminantDelta a σ := by
  obtain ⟨r₁, r₂, r₃, _, _, _, hr₂₁, hsum, hpair⟩ := reducedPoly_vieta ha σ
  rw [discriminantDelta_def, hsum, hpair]
  have hsq : (r₁ + r₂ + r₃) ^ 2 - 3 * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) =
      ((r₁ - r₂) ^ 2 + (r₂ - r₃) ^ 2 + (r₁ - r₃) ^ 2) / 2 := by ring
  rw [hsq]
  nlinarith

/-- The larger critical point $x_M$ of $P_{\sigma,a}$ lies strictly below the largest root
$(2 w(A_\sigma))^2$. -/
theorem critPointMax_lt_four_mul_sq {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    (σ : Equiv.Perm (Fin 6)) :
    critPointMax a σ < (2 * (weightedCyclicMatrixC a σ).numericalRadius) ^ 2 := by
  obtain ⟨r₁, r₂, r₃, hr₁, _, hr₃₂, hr₂₁, hsum, hpair⟩ := reducedPoly_vieta ha σ
  rw [critPointMax_def, ← hr₁]
  have hΔ_eq : discriminantDelta a σ = (r₁ + r₂ + r₃) ^ 2 - 3 * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) := by
    rw [discriminantDelta_def, hsum, hpair]
  have hΔ_nn : 0 ≤ discriminantDelta a σ := (discriminantDelta_pos ha σ).le
  have hsqrt_sq : Real.sqrt (discriminantDelta a σ) ^ 2 = discriminantDelta a σ :=
    Real.sq_sqrt hΔ_nn
  have hsqrt_nn : 0 ≤ Real.sqrt (discriminantDelta a σ) := Real.sqrt_nonneg _
  have hdiff_pos : 0 < 2 * r₁ - r₂ - r₃ := by linarith
  have hgap : (2 * r₁ - r₂ - r₃) ^ 2 - discriminantDelta a σ = 3 * (r₁ - r₂) * (r₁ - r₃) := by
    rw [hΔ_eq]
    ring
  have hsqrt_lt : Real.sqrt (discriminantDelta a σ) < 2 * r₁ - r₂ - r₃ := by
    nlinarith
  rw [hsum]
  linarith

/-- Critical-point criterion ($\alpha = 0$, $\beta > 0$): $w(A_\sigma) < w(A_\mu)$. -/
theorem prop_delta_alpha_zero_beta_pos {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    {σ μ : Equiv.Perm (Fin 6)} (hα : alphaDiff a σ μ = 0) (hβ : 0 < betaDiff a σ μ) :
    (weightedCyclicMatrixC a σ).numericalRadius < (weightedCyclicMatrixC a μ).numericalRadius := by
  refine numericalRadius_lt_of_reducedPoly_sub_pos ha ?_
  rw [reducedPoly_sub_eval, hα, zero_mul, zero_add]
  exact hβ

/-- Critical-point criterion ($\alpha = 0$, $\beta < 0$): $w(A_\mu) < w(A_\sigma)$. -/
theorem prop_delta_alpha_zero_beta_neg {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    {σ μ : Equiv.Perm (Fin 6)} (hα : alphaDiff a σ μ = 0) (hβ : betaDiff a σ μ < 0) :
    (weightedCyclicMatrixC a μ).numericalRadius < (weightedCyclicMatrixC a σ).numericalRadius :=
  prop_delta_alpha_zero_beta_pos ha
    (by rw [alphaDiff_swap, hα, neg_zero])
    (by rw [betaDiff_swap]; linarith)

/-- Critical-point criterion ($\alpha < 0$, $-\beta / \alpha \le x_M$):
$w(A_\mu) < w(A_\sigma)$. -/
theorem prop_delta_alpha_neg {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    {σ μ : Equiv.Perm (Fin 6)} (hα : alphaDiff a σ μ < 0)
    (hγ : -betaDiff a σ μ / alphaDiff a σ μ ≤ critPointMax a σ) :
    (weightedCyclicMatrixC a μ).numericalRadius < (weightedCyclicMatrixC a σ).numericalRadius := by
  refine numericalRadius_lt_of_reducedPoly_sub_pos_ge ha fun t ht ↦ ?_
  rw [reducedPoly_sub_eval, alphaDiff_swap, betaDiff_swap]
  have hlt : -betaDiff a σ μ / alphaDiff a σ μ < t :=
    lt_of_le_of_lt hγ (lt_of_lt_of_le (critPointMax_lt_four_mul_sq ha σ) ht)
  have hmul : alphaDiff a σ μ * t < -betaDiff a σ μ := by
    have h1 := mul_lt_mul_of_neg_left hlt hα
    rwa [mul_div_cancel₀ _ (ne_of_lt hα)] at h1
  linarith

/-- Critical-point criterion ($\alpha > 0$, $-\beta / \alpha \le x_M$):
$w(A_\sigma) < w(A_\mu)$. -/
theorem prop_delta_alpha_pos {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    {σ μ : Equiv.Perm (Fin 6)} (hα : 0 < alphaDiff a σ μ)
    (hγ : -betaDiff a σ μ / alphaDiff a σ μ ≤ critPointMax a σ) :
    (weightedCyclicMatrixC a σ).numericalRadius < (weightedCyclicMatrixC a μ).numericalRadius := by
  refine numericalRadius_lt_of_reducedPoly_sub_pos ha ?_
  rw [reducedPoly_sub_eval]
  have hlt : -betaDiff a σ μ / alphaDiff a σ μ <
      (2 * (weightedCyclicMatrixC a σ).numericalRadius) ^ 2 :=
    lt_of_le_of_lt hγ (critPointMax_lt_four_mul_sq ha σ)
  have hmul : -betaDiff a σ μ <
      alphaDiff a σ μ * (2 * (weightedCyclicMatrixC a σ).numericalRadius) ^ 2 := by
    have h1 := mul_lt_mul_of_pos_left hlt hα
    rwa [mul_div_cancel₀ _ (ne_of_gt hα)] at h1
  linarith

/-! ### 4. Gershgorin and Perron localization bounds -/

private lemma twoReWeightedCyclic_diag (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) (i : Fin 6) :
    twoReWeightedCyclic a σ i i = 0 := by
  fin_cases i <;> simp [twoReWeightedCyclic_apply]

private lemma twoReWeightedCyclic_mulVec_apply (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6))
    (v : Fin 6 → ℝ) (i : Fin 6) :
    (twoReWeightedCyclic a σ *ᵥ v) i = a (σ (i - 1)) * v (i - 1) + a (σ i) * v (i + 1) := by
  have heq : ∀ j : Fin 6, (i = j + 1) ↔ (j = i - 1) :=
    fun j ↦ ⟨fun h ↦ eq_sub_of_add_eq h.symm, fun h ↦ by rw [h, sub_add_cancel]⟩
  simp only [Matrix.mulVec, dotProduct, twoReWeightedCyclic_apply, heq, add_mul,
    Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private lemma offDiagRowSum_twoReWeightedCyclic {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    (σ : Equiv.Perm (Fin 6)) (i : Fin 6) :
    (twoReWeightedCyclic a σ).offDiagRowSum i = a (σ (i - 1)) + a (σ i) := by
  rw [Matrix.offDiagRowSum_def]
  have hsum : ∀ j : Fin 6,
      ∑ k ∈ Finset.univ.erase j, ‖twoReWeightedCyclic a σ j k‖ =
        (∑ k : Fin 6, ‖twoReWeightedCyclic a σ j k‖) - ‖twoReWeightedCyclic a σ j j‖ := fun j ↦
    eq_sub_of_add_eq (Finset.sum_erase_add Finset.univ (fun k ↦ ‖twoReWeightedCyclic a σ j k‖)
      (Finset.mem_univ j))
  rw [hsum i, twoReWeightedCyclic_diag, norm_zero, sub_zero]
  have hnorm : ∀ k : Fin 6, ‖twoReWeightedCyclic a σ i k‖ = twoReWeightedCyclic a σ i k :=
    fun k ↦ Real.norm_of_nonneg (twoReWeightedCyclic_nonneg ha σ i k)
  simp_rw [hnorm]
  have heq : ∀ k : Fin 6, (i = k + 1) ↔ (k = i - 1) :=
    fun k ↦ ⟨fun h ↦ eq_sub_of_add_eq h.symm, fun h ↦ by rw [h, sub_add_cancel]⟩
  simp only [twoReWeightedCyclic_apply, heq, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private lemma adjSum_eq_rowSum (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) (i : Fin 6) :
    a (σ (i - 1)) + a (σ i) = a (σ (i - 1)) + a (σ ((i - 1) + 1)) := by
  rw [sub_add_cancel]

private lemma minAdjSum_le_rowSum (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) (i : Fin 6) :
    minAdjSum a σ ≤ a (σ (i - 1)) + a (σ i) := by
  rw [adjSum_eq_rowSum]
  exact minAdjSum_le a σ (i - 1)

private lemma rowSum_le_maxAdjSum (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) (i : Fin 6) :
    a (σ (i - 1)) + a (σ i) ≤ maxAdjSum a σ := by
  rw [adjSum_eq_rowSum]
  exact le_maxAdjSum a σ (i - 1)

private lemma forall_of_pos_edge_closed {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    (σ : Equiv.Perm (Fin 6)) {P : Fin 6 → Prop} (hne : ∃ i₀ : Fin 6, P i₀)
    (hstep : ∀ i : Fin 6, P i →
      (0 < a (σ (i - 1)) → P (i - 1)) ∧ (0 < a (σ i) → P (i + 1))) :
    ∀ i : Fin 6, P i := by
  let k₀ : Fin 6 := σ⁻¹ 0
  let pos : ℕ → Fin 6 := fun m ↦ (k₀ + 1) + Fin.ofNat 6 m
  have hpos_succ : ∀ m : ℕ, pos (m + 1) = pos m + 1 := fun m ↦ by
    apply Fin.ext
    simp only [pos, Fin.val_add, Fin.val_ofNat, Fin.val_one']
    omega
  have hpos_ne : ∀ m : ℕ, m < 5 → pos m ≠ k₀ := by
    intro m hm heq
    have h0 : Fin.ofNat 6 (m + 1) = 0 := by
      have h1 : k₀ + Fin.ofNat 6 (m + 1) = k₀ + 0 := by
        rw [add_zero]
        have h2 : k₀ + Fin.ofNat 6 (m + 1) = (k₀ + 1) + Fin.ofNat 6 m := by
          apply Fin.ext
          simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one']
          omega
        rw [h2]
        exact heq
      exact add_left_cancel h1
    have hv := congrArg Fin.val h0
    simp only [Fin.val_ofNat, Fin.val_zero] at hv
    omega
  have hpos_a : ∀ m : ℕ, m < 5 → 0 < a (σ (pos m)) := fun m hm ↦
    ha.pos_of_ne_zero fun h0 ↦ hpos_ne m hm (σ.injective (by simpa [k₀] using h0))
  have hiff : ∀ m : ℕ, m < 6 → (P (pos m) ↔ P (pos 0)) := by
    intro m
    induction m with
    | zero => intro _; exact Iff.rfl
    | succ m ih =>
      intro hm
      have hm5 : m < 5 := by omega
      have hstep_iff : P (pos (m + 1)) ↔ P (pos m) := by
        constructor
        · intro h1
          have hsub : pos (m + 1) - 1 = pos m := by
            rw [hpos_succ m, add_sub_cancel_right]
          rw [← hsub]
          exact (hstep (pos (m + 1)) h1).1 (by rw [hsub]; exact hpos_a m hm5)
        · intro h0
          rw [hpos_succ m]
          exact (hstep (pos m) h0).2 (hpos_a m hm5)
      exact hstep_iff.trans (ih (by omega))
  have hrepr : ∀ i : Fin 6, pos (i - (k₀ + 1)).val = i := fun i ↦ by
    simp only [pos, Fin.ofNat_val_eq_self, add_sub_cancel]
  obtain ⟨i₀, hi₀⟩ := hne
  have hP0 : P (pos 0) :=
    (hiff (i₀ - (k₀ + 1)).val (i₀ - (k₀ + 1)).isLt).mp (by rwa [hrepr i₀])
  intro i
  rw [← hrepr i]
  exact (hiff (i - (k₀ + 1)).val (i - (k₀ + 1)).isLt).mpr hP0

private lemma not_all_rowSum_eq {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    (σ : Equiv.Perm (Fin 6)) (c : ℝ)
    (hall : ∀ i : Fin 6, a (σ (i - 1)) + a (σ i) = c) : False := by
  have h1 := hall 1
  have h2 := hall 2
  simp only [Fin.reduceSub] at h1 h2
  have heq : a (σ 0) = a (σ 2) := by linarith
  have h02 : (0 : Fin 6) = 2 := σ.injective ((isValidWeights_iff.mp ha).2.injective heq)
  exact absurd h02 (by decide)

/-- Non-strict Gershgorin/Perron localization for $w(A_\sigma)$:
$g_\sigma / 2 \le w(A_\sigma) \le G_\sigma / 2$. -/
theorem prop_loc_rayon_num {a : Fin 6 → ℝ} (ha : IsValidWeights a) (σ : Equiv.Perm (Fin 6)) :
    minAdjSum a σ / 2 ≤ (weightedCyclicMatrixC a σ).numericalRadius ∧
      (weightedCyclicMatrixC a σ).numericalRadius ≤ maxAdjSum a σ / 2 := by
  let M := twoReWeightedCyclic a σ
  have hIrr : M.IsIrreducible := isIrreducible_twoReWeightedCyclic (by decide) ha σ
  let v := Matrix.perronVec M
  have hv_pos : ∀ i : Fin 6, 0 < v i := Matrix.perronVec_pos hIrr
  have hv_ne : v ≠ 0 := Matrix.perronVec_ne_zero hIrr
  have hMv : M *ᵥ v = Matrix.perronRoot M • v := Matrix.mulVec_perronVec hIrr
  have hρ_eq : 2 * (weightedCyclicMatrixC a σ).numericalRadius = Matrix.perronRoot M :=
    two_mul_numericalRadius_weightedCyclic ha σ
  have hρ_pos : 0 < Matrix.perronRoot M := by
    rw [← hρ_eq]
    exact two_mul_numericalRadius_pos ha σ
  constructor
  · obtain ⟨i₀, _, hi₀_min⟩ :=
      Finset.univ.exists_min_image v (Finset.univ_nonempty (α := Fin 6))
    have hrow := congrFun hMv i₀
    simp only [Pi.smul_apply, smul_eq_mul] at hrow
    rw [twoReWeightedCyclic_mulVec_apply] at hrow
    have hnn : ∀ k : Fin 6, 0 ≤ a k := (isValidWeights_iff.mp ha).1
    have h1 : a (σ (i₀ - 1)) * v i₀ ≤ a (σ (i₀ - 1)) * v (i₀ - 1) :=
      mul_le_mul_of_nonneg_left (hi₀_min (i₀ - 1) (Finset.mem_univ _)) (hnn _)
    have h2 : a (σ i₀) * v i₀ ≤ a (σ i₀) * v (i₀ + 1) :=
      mul_le_mul_of_nonneg_left (hi₀_min (i₀ + 1) (Finset.mem_univ _)) (hnn _)
    have h3 : minAdjSum a σ * v i₀ ≤ (a (σ (i₀ - 1)) + a (σ i₀)) * v i₀ :=
      mul_le_mul_of_nonneg_right (minAdjSum_le_rowSum a σ i₀) (hv_pos i₀).le
    have hle : minAdjSum a σ ≤ Matrix.perronRoot M := by
      nlinarith [hv_pos i₀]
    linarith
  · obtain ⟨i, hi⟩ := Matrix.exists_mem_gershgorinRowDisk_of_mulVec_eq_smul hMv hv_ne
    rw [Matrix.mem_gershgorinRowDisk_iff] at hi
    have hdiag : M i i = 0 := twoReWeightedCyclic_diag a σ i
    have hoff : M.offDiagRowSum i = a (σ (i - 1)) + a (σ i) :=
      offDiagRowSum_twoReWeightedCyclic ha σ i
    rw [hdiag, sub_zero, Real.norm_of_nonneg hρ_pos.le, hoff] at hi
    have hle : Matrix.perronRoot M ≤ maxAdjSum a σ := hi.trans (rowSum_le_maxAdjSum a σ i)
    linarith

/-- Strict Gershgorin/Perron localization for $w(A_\sigma)$:
$g_\sigma / 2 < w(A_\sigma) < G_\sigma / 2$. -/
theorem prop_loc_rayon_num_strict {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    (σ : Equiv.Perm (Fin 6)) :
    minAdjSum a σ / 2 < (weightedCyclicMatrixC a σ).numericalRadius ∧
      (weightedCyclicMatrixC a σ).numericalRadius < maxAdjSum a σ / 2 := by
  have ⟨hlow, hhigh⟩ := prop_loc_rayon_num ha σ
  let M := twoReWeightedCyclic a σ
  have hIrr : M.IsIrreducible := isIrreducible_twoReWeightedCyclic (by decide) ha σ
  let v := Matrix.perronVec M
  have hv_pos : ∀ i : Fin 6, 0 < v i := Matrix.perronVec_pos hIrr
  have hMv : ∀ i : Fin 6,
      a (σ (i - 1)) * v (i - 1) + a (σ i) * v (i + 1) = Matrix.perronRoot M * v i := by
    intro i
    have h := congrFun (Matrix.mulVec_perronVec hIrr) i
    simpa [M, v, twoReWeightedCyclic_mulVec_apply, smul_eq_mul] using h
  have hρ_eq : 2 * (weightedCyclicMatrixC a σ).numericalRadius = Matrix.perronRoot M :=
    two_mul_numericalRadius_weightedCyclic ha σ
  have hnn : ∀ k : Fin 6, 0 ≤ a k := (isValidWeights_iff.mp ha).1
  constructor
  · refine lt_of_le_of_ne hlow fun heq ↦ ?_
    have hρ_min : Matrix.perronRoot M = minAdjSum a σ := by linarith
    let m : ℝ := Finset.univ.inf' Finset.univ_nonempty v
    have hm_le : ∀ i : Fin 6, m ≤ v i := fun i ↦ Finset.inf'_le v (Finset.mem_univ i)
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty v
    have hm_eq : m = v i₀ := hi₀
    have hm_pos : 0 < m := hm_eq ▸ hv_pos i₀
    have hlocal : ∀ i : Fin 6, v i = m →
        a (σ (i - 1)) + a (σ i) = minAdjSum a σ ∧
        (0 < a (σ (i - 1)) → v (i - 1) = m) ∧ (0 < a (σ i) → v (i + 1) = m) := by
      intro i hi
      have ht1 : 0 ≤ a (σ (i - 1)) * (v (i - 1) - m) :=
        mul_nonneg (hnn _) (sub_nonneg.mpr (hm_le (i - 1)))
      have ht2 : 0 ≤ a (σ i) * (v (i + 1) - m) :=
        mul_nonneg (hnn _) (sub_nonneg.mpr (hm_le (i + 1)))
      have ht3 : 0 ≤ (a (σ (i - 1)) + a (σ i) - minAdjSum a σ) * m :=
        mul_nonneg (sub_nonneg.mpr (minAdjSum_le_rowSum a σ i)) hm_pos.le
      have hsum0 :
          a (σ (i - 1)) * (v (i - 1) - m) + a (σ i) * (v (i + 1) - m) +
            (a (σ (i - 1)) + a (σ i) - minAdjSum a σ) * m = 0 := by
        have := hMv i
        rw [hρ_min, hi] at this
        linarith
      refine ⟨by nlinarith, fun ha1 ↦ by nlinarith, fun ha2 ↦ by nlinarith⟩
    have hall_v : ∀ i : Fin 6, v i = m :=
      forall_of_pos_edge_closed ha σ ⟨i₀, hm_eq.symm⟩ fun i hi ↦ (hlocal i hi).2
    exact not_all_rowSum_eq ha σ (minAdjSum a σ) fun i ↦ (hlocal i (hall_v i)).1
  · refine lt_of_le_of_ne hhigh fun heq ↦ ?_
    have hρ_max : Matrix.perronRoot M = maxAdjSum a σ := by linarith
    let m : ℝ := Finset.univ.sup' Finset.univ_nonempty v
    have hle_m : ∀ i : Fin 6, v i ≤ m := fun i ↦ Finset.le_sup' v (Finset.mem_univ i)
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty v
    have hm_eq : m = v i₀ := hi₀
    have hm_pos : 0 < m := hm_eq ▸ hv_pos i₀
    have hlocal : ∀ i : Fin 6, v i = m →
        a (σ (i - 1)) + a (σ i) = maxAdjSum a σ ∧
        (0 < a (σ (i - 1)) → v (i - 1) = m) ∧ (0 < a (σ i) → v (i + 1) = m) := by
      intro i hi
      have ht1 : 0 ≤ a (σ (i - 1)) * (m - v (i - 1)) :=
        mul_nonneg (hnn _) (sub_nonneg.mpr (hle_m (i - 1)))
      have ht2 : 0 ≤ a (σ i) * (m - v (i + 1)) :=
        mul_nonneg (hnn _) (sub_nonneg.mpr (hle_m (i + 1)))
      have ht3 : 0 ≤ (maxAdjSum a σ - (a (σ (i - 1)) + a (σ i))) * m :=
        mul_nonneg (sub_nonneg.mpr (rowSum_le_maxAdjSum a σ i)) hm_pos.le
      have hsum0 :
          a (σ (i - 1)) * (m - v (i - 1)) + a (σ i) * (m - v (i + 1)) +
            (maxAdjSum a σ - (a (σ (i - 1)) + a (σ i))) * m = 0 := by
        have := hMv i
        rw [hρ_max, hi] at this
        linarith
      refine ⟨by nlinarith, fun ha1 ↦ by nlinarith, fun ha2 ↦ by nlinarith⟩
    have hall_v : ∀ i : Fin 6, v i = m :=
      forall_of_pos_edge_closed ha σ ⟨i₀, hm_eq.symm⟩ fun i hi ↦ (hlocal i hi).2
    exact not_all_rowSum_eq ha σ (maxAdjSum a σ) fun i ↦ (hlocal i (hall_v i)).1

/-! ### 5. Localization-based comparison criteria -/

/-- Non-strict refinement of the Gershgorin comparison criterion ($\alpha < 0$,
$G_\sigma^2 \le -\beta / \alpha$): $w(A_\sigma) < w(A_\mu)$. -/
theorem prop_gershgo_alpha_neg_le {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    {σ μ : Equiv.Perm (Fin 6)} (hα : alphaDiff a σ μ < 0)
    (hγ : maxAdjSum a σ ^ 2 ≤ -betaDiff a σ μ / alphaDiff a σ μ) :
    (weightedCyclicMatrixC a σ).numericalRadius < (weightedCyclicMatrixC a μ).numericalRadius := by
  refine numericalRadius_lt_of_reducedPoly_sub_pos ha ?_
  rw [reducedPoly_sub_eval]
  have hpos := two_mul_numericalRadius_pos ha σ
  have hlt_max : 2 * (weightedCyclicMatrixC a σ).numericalRadius < maxAdjSum a σ := by
    linarith [(prop_loc_rayon_num_strict ha σ).2]
  have hsq_lt : (2 * (weightedCyclicMatrixC a σ).numericalRadius) ^ 2 <
      -betaDiff a σ μ / alphaDiff a σ μ :=
    lt_of_lt_of_le (by nlinarith) hγ
  have hmul : -betaDiff a σ μ <
      alphaDiff a σ μ * (2 * (weightedCyclicMatrixC a σ).numericalRadius) ^ 2 := by
    have h1 := mul_lt_mul_of_neg_left hsq_lt hα
    rwa [mul_div_cancel₀ _ (ne_of_lt hα)] at h1
  linarith

/-- Gershgorin comparison criterion ($\alpha < 0$, $G_\sigma^2 < -\beta / \alpha$):
$w(A_\sigma) < w(A_\mu)$. -/
theorem prop_gershgo_alpha_neg {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    {σ μ : Equiv.Perm (Fin 6)} (hα : alphaDiff a σ μ < 0)
    (hγ : maxAdjSum a σ ^ 2 < -betaDiff a σ μ / alphaDiff a σ μ) :
    (weightedCyclicMatrixC a σ).numericalRadius < (weightedCyclicMatrixC a μ).numericalRadius :=
  prop_gershgo_alpha_neg_le ha hα hγ.le

/-- Non-strict refinement of the Gershgorin comparison criterion ($\alpha > 0$,
$-\beta / \alpha \le g_\sigma^2$): $w(A_\sigma) < w(A_\mu)$. -/
theorem prop_gershgo_alpha_pos_le {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    {σ μ : Equiv.Perm (Fin 6)} (hα : 0 < alphaDiff a σ μ)
    (hγ : -betaDiff a σ μ / alphaDiff a σ μ ≤ minAdjSum a σ ^ 2) :
    (weightedCyclicMatrixC a σ).numericalRadius < (weightedCyclicMatrixC a μ).numericalRadius := by
  refine numericalRadius_lt_of_reducedPoly_sub_pos ha ?_
  rw [reducedPoly_sub_eval]
  have hg_nn : 0 ≤ minAdjSum a σ := by
    rw [le_minAdjSum_iff]
    intro i
    have hnn := (isValidWeights_iff.mp ha).1
    exact add_nonneg (hnn _) (hnn _)
  have hmin_lt : minAdjSum a σ < 2 * (weightedCyclicMatrixC a σ).numericalRadius := by
    linarith [(prop_loc_rayon_num_strict ha σ).1]
  have hsq_lt : -betaDiff a σ μ / alphaDiff a σ μ <
      (2 * (weightedCyclicMatrixC a σ).numericalRadius) ^ 2 :=
    lt_of_le_of_lt hγ (by nlinarith)
  have hmul : -betaDiff a σ μ <
      alphaDiff a σ μ * (2 * (weightedCyclicMatrixC a σ).numericalRadius) ^ 2 := by
    have h1 := mul_lt_mul_of_pos_left hsq_lt hα
    rwa [mul_div_cancel₀ _ (ne_of_gt hα)] at h1
  linarith

/-- Gershgorin comparison criterion ($\alpha > 0$, $-\beta / \alpha < g_\sigma^2$):
$w(A_\sigma) < w(A_\mu)$. -/
theorem prop_gershgo_alpha_pos {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    {σ μ : Equiv.Perm (Fin 6)} (hα : 0 < alphaDiff a σ μ)
    (hγ : -betaDiff a σ μ / alphaDiff a σ μ < minAdjSum a σ ^ 2) :
    (weightedCyclicMatrixC a σ).numericalRadius < (weightedCyclicMatrixC a μ).numericalRadius :=
  prop_gershgo_alpha_pos_le ha hα hγ.le

end Papers.arxiv_2512_17399

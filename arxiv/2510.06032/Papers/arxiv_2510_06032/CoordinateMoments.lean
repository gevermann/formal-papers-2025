module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijie Gu, "A Generalisation on Erdős
   Distinct Subset Sums Problem", arXiv:2510.06032, https://arxiv.org/abs/2510.06032. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06032.LatticeMoments

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Coordinatewise Convexity and Monotonicity Moment Upper Bounds

This module formalizes the general $p \ge 1$ upper bound argument used in Theorems
`\ref{thm:first}`, `\ref{thm:third}`, and `\ref{mainthe}` (`main.tex:172-186, 217-220`):

## Main declarations

* `expectation_abs_subset_sign_sum_rpow_le`: Jensen monotonicity of
  $\mathbb{E}[|\sum_{i \in A} \epsilon_i|^p]$ with respect to $A \subseteq B$.
* `expectation_abs_weighted_sign_sum_rpow_le`: coordinatewise convexity on $[0, M]^n$ showing
  $\mathbb{E}[|\sum_{i=1}^n \epsilon_i x_i|^p] \le M^p \mathbb{E}[|\sum_{i=1}^n \epsilon_i|^p]$.
* `expectation_pNormVec_rpow_le`: upper statistical-bridge bound
  $\mathbb{E}[\|X\|_p^p] \le k M^p \mathbb{E}[|\sum_{i=1}^n \epsilon_i|^p]$.

## Source correspondence

* `main.tex:172-185` (Theorem `\ref{thm:first}` upper bound)
* `main.tex:217-220` (Theorem `\ref{thm:third}` upper bound)

## Formalization Notes

None (note that `expectation_pNormVec_rpow_le` proves the coordinatewise upper bound directly by
linearity of expectation without needing coordinate independence).
-/

public section

namespace Papers.arxiv_2510_06032

private lemma convexOn_abs_rpow {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ |t| ^ p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 : |a • x + b • y| ≤ a * |x| + b * |y| := by
    simpa [smul_eq_mul, abs_of_nonneg ha, abs_of_nonneg hb, abs_mul] using
      abs_add_le (a * x) (b * y)
  have h2 : |a • x + b • y| ^ p ≤ (a * |x| + b * |y|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
  have h3 := (convexOn_rpow hp).2 (Set.mem_Ici.mpr (abs_nonneg x))
    (Set.mem_Ici.mpr (abs_nonneg y)) ha hb hab
  simpa [smul_eq_mul] using h2.trans h3

private lemma convexOn_abs_affine_rpow {p a b : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ |a * t + b| ^ p) := by
  refine ⟨convex_univ, fun x _ y _ θ₁ θ₂ h1 h2 h12 ↦ ?_⟩
  have hlin : a * (θ₁ • x + θ₂ • y) + b = θ₁ • (a * x + b) + θ₂ • (a * y + b) := by
    simp only [smul_eq_mul]
    calc a * (θ₁ * x + θ₂ * y) + b
        = θ₁ * (a * x + b) + θ₂ * (a * y + b) - (θ₁ + θ₂ - 1) * b := by ring
      _ = θ₁ * (a * x + b) + θ₂ * (a * y + b) := by rw [h12]; ring
  dsimp only
  rw [hlin]
  exact (convexOn_abs_rpow hp).2 (Set.mem_univ _) (Set.mem_univ _) h1 h2 h12

private lemma convexOn_sum_abs_affine_rpow {n : ℕ} {p M : ℝ} (hp : 1 ≤ p)
    (x : Fin n → ℝ) (j : Fin n) :
    ConvexOn ℝ (Set.Icc 0 M)
      (fun t : ℝ ↦ ∫ ω, |∑ i : Fin n, signWeight (ω i) * Function.update x j t i| ^ p
        ∂(uniformSignMeasure n)) := by
  have heq :
      (fun t : ℝ ↦ ∫ ω, |∑ i : Fin n, signWeight (ω i) * Function.update x j t i| ^ p
        ∂(uniformSignMeasure n)) =
      fun t : ℝ ↦ (2 : ℝ)⁻¹ ^ n * ∑ ω : signSampleSpace n,
        |signWeight (ω j) * t +
          ∑ i ∈ Finset.univ.erase j, signWeight (ω i) * x i| ^ p := by
    ext t
    rw [integral_uniformSignMeasure_real]
    congr 1
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    have h_erase :
        ∑ i ∈ Finset.univ.erase j, signWeight (ω i) * Function.update x j t i =
          ∑ i ∈ Finset.univ.erase j, signWeight (ω i) * x i :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [h_erase]
  rw [heq]
  have hsum :
      ConvexOn ℝ Set.univ (fun t : ℝ ↦ ∑ ω : signSampleSpace n,
        |signWeight (ω j) * t +
          ∑ i ∈ Finset.univ.erase j, signWeight (ω i) * x i| ^ p) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    dsimp only
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    exact (convexOn_abs_affine_rpow hp).2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
  exact (hsum.smul (by positivity)).subset (Set.subset_univ _) (convex_Icc 0 M)

private lemma exists_extremal_sign_sum_rpow {n : ℕ} {p M : ℝ} (hp : 1 ≤ p) (hM : 0 ≤ M) :
    ∀ (S : Finset (Fin n)) (x : Fin n → ℝ),
      (∀ i, x i ∈ Set.Icc 0 M) → (∀ i ∉ S, x i = 0 ∨ x i = M) →
      ∃ y : Fin n → ℝ, (∀ i, y i = 0 ∨ y i = M) ∧
        ∫ ω, |∑ i : Fin n, signWeight (ω i) * x i| ^ p ∂(uniformSignMeasure n) ≤
          ∫ ω, |∑ i : Fin n, signWeight (ω i) * y i| ^ p ∂(uniformSignMeasure n) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro x _ hx_out
    exact ⟨x, fun i ↦ hx_out i (by simp), le_rfl⟩
  | @insert j S hj ih =>
    intro x hx_icc hx_out
    let g : ℝ → ℝ := fun t ↦
      ∫ ω, |∑ i : Fin n, signWeight (ω i) * Function.update x j t i| ^ p
        ∂(uniformSignMeasure n)
    have hconv : ConvexOn ℝ (Set.Icc 0 M) g := convexOn_sum_abs_affine_rpow hp x j
    have hle_max := hconv.le_max_of_mem_Icc (Set.left_mem_Icc.mpr hM)
      (Set.right_mem_Icc.mpr hM) (hx_icc j)
    let t₀ : ℝ := if g 0 ≤ g M then M else 0
    have ht₀_eq : t₀ = 0 ∨ t₀ = M := by
      dsimp only [t₀]
      split_ifs <;> simp
    have ht₀_icc : t₀ ∈ Set.Icc 0 M := by
      rcases ht₀_eq with h0 | hM'
      · rw [h0]; exact Set.left_mem_Icc.mpr hM
      · rw [hM']; exact Set.right_mem_Icc.mpr hM
    have hstep : g (x j) ≤ g t₀ := by
      dsimp only [t₀]
      split_ifs with h
      · exact hle_max.trans (max_le h le_rfl)
      · exact hle_max.trans (max_le le_rfl (le_of_not_ge h))
    let x' : Fin n → ℝ := Function.update x j t₀
    have hx'_icc : ∀ i, x' i ∈ Set.Icc 0 M := fun i ↦ by
      by_cases hi : i = j
      · subst hi; simpa [x'] using ht₀_icc
      · simp [x', hi, hx_icc i]
    have hx'_out : ∀ i ∉ S, x' i = 0 ∨ x' i = M := fun i hi ↦ by
      by_cases hij : i = j
      · subst hij; simpa [x'] using ht₀_eq
      · have hi' : i ∉ insert j S := by simp [hij, hi]
        simpa [x', hij] using hx_out i hi'
    rcases ih x' hx'_icc hx'_out with ⟨y, hy_eq, hy_le⟩
    refine ⟨y, hy_eq, ?_⟩
    have hgx : ∫ ω, |∑ i : Fin n, signWeight (ω i) * x i| ^ p ∂(uniformSignMeasure n) =
        g (x j) := by
      simp [g]
    have hgx' : ∫ ω, |∑ i : Fin n, signWeight (ω i) * x' i| ^ p ∂(uniformSignMeasure n) =
        g t₀ := rfl
    linarith

private lemma expectation_abs_insert_sign_sum_rpow_ge {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {A : Finset (Fin n)} {j : Fin n} (hj : j ∉ A) :
    ∫ ω, |∑ i ∈ A, signWeight (ω i)| ^ p ∂(uniformSignMeasure n) ≤
      ∫ ω, |∑ i ∈ insert j A, signWeight (ω i)| ^ p ∂(uniformSignMeasure n) := by
  classical
  let flip : signSampleSpace n → signSampleSpace n := fun ω ↦ Function.update ω j (!ω j)
  have hflip_inv : Function.Involutive flip := fun ω ↦ by
    ext i
    by_cases hi : i = j
    · subst hi; simp [flip]
    · simp [flip, hi]
  let flipEquiv : signSampleSpace n ≃ signSampleSpace n :=
    ⟨flip, flip, hflip_inv, hflip_inv⟩
  have hpoint : ∀ ω : signSampleSpace n,
      |∑ i ∈ A, signWeight (ω i)| ^ p ≤
        (1 / 2 : ℝ) * |∑ i ∈ insert j A, signWeight (ω i)| ^ p +
          (1 / 2 : ℝ) * |∑ i ∈ insert j A, signWeight (flip ω i)| ^ p := by
    intro ω
    let s : ℝ := ∑ i ∈ A, signWeight (ω i)
    have hs_flip : ∑ i ∈ A, signWeight (flip ω i) = s := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp [flip, hne]
    have hsum_ins1 : ∑ i ∈ insert j A, signWeight (ω i) = signWeight (ω j) + s :=
      Finset.sum_insert hj
    have hsum_ins2 : ∑ i ∈ insert j A, signWeight (flip ω i) = signWeight (!ω j) + s := by
      rw [Finset.sum_insert hj, hs_flip]
      simp [flip]
    have hflip_zero : signWeight (ω j) + signWeight (!ω j) = 0 := by
      cases ω j <;> norm_num
    have hmid : s = (1 / 2 : ℝ) • (signWeight (ω j) + s) +
        (1 / 2 : ℝ) • (signWeight (!ω j) + s) := by
      simp only [smul_eq_mul]
      linarith
    have hconv := (convexOn_abs_rpow hp).2 (Set.mem_univ (signWeight (ω j) + s))
      (Set.mem_univ (signWeight (!ω j) + s)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    rw [← hmid, ← hsum_ins1, ← hsum_ins2] at hconv
    simpa [smul_eq_mul] using hconv
  have hsum_le :
      ∑ ω : signSampleSpace n, |∑ i ∈ A, signWeight (ω i)| ^ p ≤
        ∑ ω : signSampleSpace n, |∑ i ∈ insert j A, signWeight (ω i)| ^ p := by
    have h1 := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) ↦ hpoint ω
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have hflip_sum :
        ∑ ω : signSampleSpace n, |∑ i ∈ insert j A, signWeight (flip ω i)| ^ p =
          ∑ ω : signSampleSpace n, |∑ i ∈ insert j A, signWeight (ω i)| ^ p :=
      Equiv.sum_comp flipEquiv (fun ω ↦ |∑ i ∈ insert j A, signWeight (ω i)| ^ p)
    rw [hflip_sum] at h1
    linarith
  rw [integral_uniformSignMeasure_real, integral_uniformSignMeasure_real]
  exact mul_le_mul_of_nonneg_left hsum_le (by positivity)

/-- Jensen monotonicity of `𝔼[|∑_{i ∈ A} ε_i|^p]` with respect to `A ⊆ B`. -/
theorem expectation_abs_subset_sign_sum_rpow_le {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    ∫ ω, |∑ i ∈ A, signWeight (ω i)| ^ p ∂(uniformSignMeasure n) ≤
      ∫ ω, |∑ i ∈ B, signWeight (ω i)| ^ p ∂(uniformSignMeasure n) := by
  classical
  have hgen : ∀ (D A : Finset (Fin n)), Disjoint A D →
      ∫ ω, |∑ i ∈ A, signWeight (ω i)| ^ p ∂(uniformSignMeasure n) ≤
        ∫ ω, |∑ i ∈ A ∪ D, signWeight (ω i)| ^ p ∂(uniformSignMeasure n) := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro A _; simp
    | @insert j D hj ih =>
      intro A hdisj
      have hdisjD : Disjoint A D := hdisj.mono_right (Finset.subset_insert j D)
      have hjA : j ∉ A := fun h ↦ Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self j D)
      have hjAD : j ∉ A ∪ D := by simp [hjA, hj]
      calc ∫ ω, |∑ i ∈ A, signWeight (ω i)| ^ p ∂(uniformSignMeasure n)
          ≤ ∫ ω, |∑ i ∈ A ∪ D, signWeight (ω i)| ^ p ∂(uniformSignMeasure n) := ih A hdisjD
        _ ≤ ∫ ω, |∑ i ∈ insert j (A ∪ D), signWeight (ω i)| ^ p ∂(uniformSignMeasure n) :=
            expectation_abs_insert_sign_sum_rpow_ge hp hjAD
        _ = ∫ ω, |∑ i ∈ A ∪ insert j D, signWeight (ω i)| ^ p ∂(uniformSignMeasure n) := by
            rw [Finset.union_insert]
  have h1 := hgen (B \ A) A disjoint_sdiff_self_right
  rwa [Finset.union_sdiff_of_subset hAB] at h1

/-- Coordinatewise convexity + Jensen bound: for `p ≥ 1`, `0 ≤ M`, and any `x : Fin n → [0, M]`,
`𝔼[|∑_i ε_i x_i|^p] ≤ M^p * 𝔼[|∑_i ε_i|^p]`. -/
theorem expectation_abs_weighted_sign_sum_rpow_le {n : ℕ} {p M : ℝ} (hp : 1 ≤ p) (hM : 0 ≤ M)
    (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Set.Icc 0 M) :
    ∫ ω, |∑ i : Fin n, signWeight (ω i) * x i| ^ p ∂(uniformSignMeasure n) ≤
      M ^ p * ∫ ω, |∑ i : Fin n, signWeight (ω i)| ^ p ∂(uniformSignMeasure n) := by
  classical
  have hp0 : 0 < p := by linarith
  rcases eq_or_lt_of_le hM with rfl | hMpos
  · have hx0 : ∀ i, x i = 0 := fun i ↦ le_antisymm (hx i).2 (hx i).1
    simp [hx0, Real.zero_rpow hp0.ne']
  · rcases exists_extremal_sign_sum_rpow hp hM Finset.univ x hx
        (fun i hi ↦ False.elim (hi (Finset.mem_univ i))) with ⟨y, hy_eq, hy_le⟩
    let A : Finset (Fin n) := Finset.univ.filter (fun i ↦ y i = M)
    have hfactor :
        ∫ ω, |∑ i : Fin n, signWeight (ω i) * y i| ^ p ∂(uniformSignMeasure n) =
          M ^ p * ∫ ω, |∑ i ∈ A, signWeight (ω i)| ^ p ∂(uniformSignMeasure n) := by
      rw [integral_uniformSignMeasure_real, integral_uniformSignMeasure_real]
      have hsum_eq :
          ∑ ω : signSampleSpace n, |∑ i : Fin n, signWeight (ω i) * y i| ^ p =
            M ^ p * ∑ ω : signSampleSpace n, |∑ i ∈ A, signWeight (ω i)| ^ p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        have hsum_A : ∑ i : Fin n, signWeight (ω i) * y i = M * ∑ i ∈ A, signWeight (ω i) := by
          have h1 : ∀ i : Fin n, signWeight (ω i) * y i =
              if i ∈ A then M * signWeight (ω i) else 0 := by
            intro i
            by_cases hi : y i = M
            · have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
              simp [hiA, hi, mul_comm]
            · have hy0 : y i = 0 := (hy_eq i).resolve_right hi
              have hiA : i ∉ A := by simp [A, hi]
              simp [hiA, hy0]
          simp_rw [h1]
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
        rw [hsum_A, abs_mul, abs_of_nonneg hM, Real.mul_rpow hM (abs_nonneg _)]
      rw [hsum_eq]
      ring
    have hmono := expectation_abs_subset_sign_sum_rpow_le hp (Finset.subset_univ A)
    calc ∫ ω, |∑ i : Fin n, signWeight (ω i) * x i| ^ p ∂(uniformSignMeasure n)
        ≤ ∫ ω, |∑ i : Fin n, signWeight (ω i) * y i| ^ p ∂(uniformSignMeasure n) := hy_le
      _ = M ^ p * ∫ ω, |∑ i ∈ A, signWeight (ω i)| ^ p ∂(uniformSignMeasure n) := hfactor
      _ ≤ M ^ p * ∫ ω, |∑ i : Fin n, signWeight (ω i)| ^ p ∂(uniformSignMeasure n) :=
          mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hM _)

/-- Upper statistical-bridge bound: for any `M`-bounded distinct subset sum sequence `a` in `ℤ^k`
and any `p ≥ 1`, `𝔼[‖X‖_p^p] ≤ k * M^p * 𝔼[|∑_{i=1}^n ε_i|^p]`. -/
theorem expectation_pNormVec_rpow_le {n k M : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {a : Fin n → Fin k → ℤ} (ha : IsBoundedDistinctSubsetSum M a) :
    ∫ ω, ‖pNormVec a p ω‖ ^ p ∂(uniformSignMeasure n) ≤
      (k : ℝ) * (M : ℝ) ^ p *
        ∫ ω, |∑ i : Fin n, signWeight (ω i)| ^ p ∂(uniformSignMeasure n) := by
  have hp0 : 0 < p := by linarith
  have hnorm_sum :
      ∫ ω, ‖pNormVec a p ω‖ ^ p ∂(uniformSignMeasure n) =
        ∑ j : Fin k, ∫ ω, |∑ i : Fin n, signWeight (ω i) * (a i j : ℝ)| ^ p
          ∂(uniformSignMeasure n) := by
    simp only [integral_uniformSignMeasure_real]
    have hpt : ∀ ω : signSampleSpace n,
        ‖pNormVec a p ω‖ ^ p = ∑ j : Fin k, |∑ i : Fin n, signWeight (ω i) * (a i j : ℝ)| ^ p := by
      intro ω
      rw [norm_pNormVec_eq, norm_rpow_pNormSpace_eq hp0]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [subsetSumShiftVec_apply]
    simp_rw [hpt]
    rw [Finset.sum_comm, Finset.mul_sum]
  rw [hnorm_sum]
  calc ∑ j : Fin k, ∫ ω, |∑ i : Fin n, signWeight (ω i) * (a i j : ℝ)| ^ p
          ∂(uniformSignMeasure n)
      ≤ ∑ _ : Fin k, (M : ℝ) ^ p *
          ∫ ω, |∑ i : Fin n, signWeight (ω i)| ^ p ∂(uniformSignMeasure n) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        refine expectation_abs_weighted_sign_sum_rpow_le hp (Nat.cast_nonneg M)
          (fun i ↦ (a i j : ℝ)) fun i ↦ ?_
        exact ⟨by exact_mod_cast (ha.1 i j).1, by exact_mod_cast (ha.1 i j).2⟩
    _ = (k : ℝ) * (M : ℝ) ^ p *
          ∫ ω, |∑ i : Fin n, signWeight (ω i)| ^ p ∂(uniformSignMeasure n) := by
        simp [mul_assoc]

/-- Exact binomial expansion of the `p`-th moment of the uniform centered sign sum:
$$\sum_{\omega} \left|\sum_{i=1}^n \epsilon_i(\omega)\right|^p =
\sum_{j=0}^n \binom{n}{j} \left|\frac{n}{2} - j\right|^p.$$ -/
theorem sum_abs_sign_sum_rpow_eq_binom (n : ℕ) (p : ℝ) :
    ∑ ω : signSampleSpace n, |∑ i : Fin n, signWeight (ω i)| ^ p =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * |(n : ℝ) / 2 - j| ^ p := by
  classical
  let posCount : signSampleSpace n → ℕ := fun ω ↦ ((subsetEquivSign n).symm ω).card
  have hsum_val : ∀ ω : signSampleSpace n,
      ∑ i : Fin n, signWeight (ω i) = (posCount ω : ℝ) - (n : ℝ) / 2 := by
    intro ω
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun i ↦ ω i = true) (fun i ↦ signWeight (ω i))
    have htrue : ∑ i ∈ Finset.univ.filter (fun i ↦ ω i = true), signWeight (ω i) =
        ((posCount ω : ℝ) * (1 / 2)) := by
      have h1 : ∀ i ∈ Finset.univ.filter (fun i ↦ ω i = true), signWeight (ω i) = 1 / 2 := by
        intro i hi
        rw [(Finset.mem_filter.mp hi).2, signWeight_true]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      simp [posCount]
    have hfalse : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ω i = true), signWeight (ω i) =
        (((n : ℝ) - (posCount ω : ℝ)) * (-(1 / 2))) := by
      have h1 : ∀ i ∈ Finset.univ.filter (fun i ↦ ¬ω i = true),
          signWeight (ω i) = -(1 / 2) := by
        intro i hi
        have hbf : ω i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
        rw [hbf, signWeight_false]
      have hcard_f := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (fun i ↦ ω i = true)
      have hc1 : (Finset.univ.filter (fun i ↦ ω i = true)).card = posCount ω := rfl
      have hc2 : (Finset.univ.filter (fun i ↦ ¬ω i = true)).card + posCount ω = n := by
        rw [Nat.add_comm, hc1, Finset.card_univ, Fintype.card_fin] at hcard_f
        exact hcard_f
      have hc2_r : ((Finset.univ.filter (fun i ↦ ¬ω i = true)).card : ℝ) =
          (n : ℝ) - (posCount ω : ℝ) := by
        have : ((Finset.univ.filter (fun i ↦ ¬ω i = true)).card : ℝ) + (posCount ω : ℝ) =
            (n : ℝ) := by exact_mod_cast hc2
        linarith
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, hc2_r]
    rw [htrue, hfalse] at hsplit
    linarith
  have hfib :
      ∑ ω : signSampleSpace n, |∑ i : Fin n, signWeight (ω i)| ^ p =
        ∑ j ∈ Finset.range (n + 1),
          ∑ _ ∈ Finset.univ.filter (fun ω : signSampleSpace n ↦ posCount ω = j),
            |(n : ℝ) / 2 - j| ^ p := by
    have hmaps : ∀ ω ∈ (Finset.univ : Finset (signSampleSpace n)),
        posCount ω ∈ Finset.range (n + 1) := by
      intro ω _
      rw [Finset.mem_range, Nat.lt_succ_iff]
      simpa [posCount] using Finset.card_le_univ ((subsetEquivSign n).symm ω)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun ω hω ↦ ?_
    have hj : posCount ω = j := (Finset.mem_filter.mp hω).2
    rw [hsum_val ω, hj, abs_sub_comm]
  have hcard : ∀ j ∈ Finset.range (n + 1),
      (Finset.univ.filter (fun ω : signSampleSpace n ↦ posCount ω = j)).card = n.choose j := by
    intro j _
    symm
    calc n.choose j = ((Finset.univ : Finset (Fin n)).powersetCard j).card := by
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      _ = (Finset.univ.filter (fun ω : signSampleSpace n ↦ posCount ω = j)).card := by
            refine Finset.card_bij (fun A _ ↦ subsetEquivSign n A) ?_ ?_ ?_
            · intro A hA
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              simpa [posCount] using (Finset.mem_powersetCard.mp hA).2
            · intro A₁ _ A₂ _ h
              exact (subsetEquivSign n).injective h
            · intro ω hω
              refine ⟨(subsetEquivSign n).symm ω, ?_, ?_⟩
              · rw [Finset.mem_powersetCard]
                exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hω).2⟩
              · exact Equiv.apply_symm_apply _ _
  rw [hfib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul, hcard j hj]

end Papers.arxiv_2510_06032

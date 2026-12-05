module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul E. Barbone (arXiv metadata: Paul E
   Parbone), Mark Spivack, Orsola Rath Spivack, "Convergence analysis of Left-Right splitting
   surface scattering method", arXiv:2508.12342 (v1), https://arxiv.org/abs/2508.12342v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2508_12342.ShanksTransformation
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Iterated Shanks Mode Vectors and Dominant Eigenvector Subspaces

This module formalizes the analytical correspondence between iterated higher-order vector Shanks
mode vectors and dominant eigenvector subspaces, together with sharp asymptotic convergence and
parasitic-mode divergence results under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_12342.secondShanksLimVec`: explicit limiting mode vector produced by the
  second application of the vector Shanks transformation on a two-exponential vector sequence, with
  non-vanishing (`secondShanksLimVec_ne_zero`) and non-collinearity with `u₂` when `u₁` and `u₂`
  are non-orthogonal (`secondShanksLimVec_ne_smul_right`).
* `Papers.arxiv_2508_12342.span_secondShanksLimVec_eq`,
  `Papers.arxiv_2508_12342.span_image_lt_eq_of_triangular`: exact two-dimensional plane
  coincidence between `{u₁, secondShanksLimVec μ₁ μ₂ u₁ u₂}` and `{u₁, u₂}`, and general
  `n`-dimensional prefix-subspace coincidence under triangular mode transformations.
* `Papers.arxiv_2508_12342.tendsto_vectorShanksRatio_twoMode`,
  `Papers.arxiv_2508_12342.tendsto_vectorShanksMode_twoMode`,
  `Papers.arxiv_2508_12342.tendsto_vectorShanksMode_vectorShanks_twoMode`,
  `Papers.arxiv_2508_12342.tendsto_vectorShanksRatio_vectorShanks_twoMode`,
  `Papers.arxiv_2508_12342.tendsto_iteratedVectorShanks_two_twoMode`,
  `Papers.arxiv_2508_12342.tendsto_iteratedVectorShanks_two_twoMode_of_norm_le_one`: first-order
  and second-order asymptotic eigenvalue, mode-vector, and iterated limit recovery on two-mode
  vector sequences.
* `Papers.arxiv_2508_12342.exists_twoMode_dilating_iteratedVectorShanks_diverges`,
  `Papers.arxiv_2508_12342.exists_complex_nonorthogonal_twoMode_witness`: concrete analytical
  witnesses demonstrating parasitic-mode divergence of `iteratedVectorShanks 2` vs exact recovery
  by `deflatedSeq` when `1 < ‖μ₂‖ < ‖μ₁‖ < ‖μ₂‖ ^ 2`, and non-vacuous joint instantiation on
  `EuclideanSpace ℂ (Fin 2)` with non-orthogonal complex eigenmodes.

## Source correspondence

* Section 5.3 (lines 799–823): first-order collinearity, `secondShanksLimVec`, non-collinearity
  under non-orthogonality, coplanarity and general `n`-subspace coincidence, asymptotic second-order
  Shanks convergence, and eventual parasitic divergence when `1 < ‖μ₂‖ < ‖μ₁‖ < ‖μ₂‖ ^ 2`.
* Appendix B (lines 975–1018): comparison of iterated vector Shanks with exact exponential deflation
  (`deflatedSeq`) on multi-mode sequences.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2508_12342

/-! ### Analytical correspondence between iterated Shanks vectors and eigenvector subspaces -/

section EigenvectorSubspaces

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Limiting mode vector produced by the second application of the vector Shanks transformation on
a two-exponential sequence `sLim + μ₁ ^ k • u₁ + μ₂ ^ k • u₂` (`0 < ‖μ₂‖ < ‖μ₁‖`). -/
noncomputable def secondShanksLimVec (μ₁ μ₂ : 𝕜) (u₁ u₂ : E) : E :=
  ((μ₁ - μ₂) / (μ₁ - 1)) •
    (u₂ - (((μ₂ - 1) / (μ₁ - 1)) * (inner 𝕜 u₁ u₂ / ((‖u₁‖ : 𝕜) ^ 2))) • u₁)

theorem secondShanksLimVec_def (μ₁ μ₂ : 𝕜) (u₁ u₂ : E) :
    secondShanksLimVec μ₁ μ₂ u₁ u₂ =
      ((μ₁ - μ₂) / (μ₁ - 1)) •
        (u₂ - (((μ₂ - 1) / (μ₁ - 1)) * (inner 𝕜 u₁ u₂ / ((‖u₁‖ : 𝕜) ^ 2))) • u₁) := rfl

private theorem pair_linearIndependent_elim {u₁ u₂ : E} (hli : LinearIndependent 𝕜 ![u₁, u₂])
    {c₁ c₂ : 𝕜} (h : c₁ • u₁ + c₂ • u₂ = 0) : c₁ = 0 ∧ c₂ = 0 := by
  rw [Fintype.linearIndependent_iff] at hli
  have hsum : ∑ i : Fin 2, (![c₁, c₂] i) • (![u₁, u₂] i) = 0 := by
    simpa [Fin.sum_univ_two] using h
  exact ⟨hli ![c₁, c₂] hsum 0, hli ![c₁, c₂] hsum 1⟩

private theorem fst_ne_zero_of_pair_linearIndependent {u₁ u₂ : E}
    (hli : LinearIndependent 𝕜 ![u₁, u₂]) : u₁ ≠ 0 := fun h0 ↦
  one_ne_zero (pair_linearIndependent_elim hli
    (by simp [h0] : (1 : 𝕜) • u₁ + (0 : 𝕜) • u₂ = 0)).1

/-- Non-vanishing of `secondShanksLimVec μ₁ μ₂ u₁ u₂` when `u₁, u₂` are linearly independent,
`μ₁ ≠ μ₂`, and `μ₁ ≠ 1`. -/
theorem secondShanksLimVec_ne_zero {μ₁ μ₂ : 𝕜} {u₁ u₂ : E}
    (hli : LinearIndependent 𝕜 ![u₁, u₂]) (hμ₁₂ : μ₁ ≠ μ₂) (hμ₁1 : μ₁ ≠ 1) :
    secondShanksLimVec μ₁ μ₂ u₁ u₂ ≠ 0 := by
  intro hzero
  set a := (μ₁ - μ₂) / (μ₁ - 1)
  set b := ((μ₂ - 1) / (μ₁ - 1)) * (inner 𝕜 u₁ u₂ / ((‖u₁‖ : 𝕜) ^ 2))
  have ha : a ≠ 0 := div_ne_zero (sub_ne_zero.mpr hμ₁₂) (sub_ne_zero.mpr hμ₁1)
  have h1 : a • u₂ - (a * b) • u₁ = 0 := by
    simpa [secondShanksLimVec_def, a, b, smul_sub, smul_smul] using hzero
  have hlin : (-(a * b)) • u₁ + a • u₂ = 0 := by rw [neg_smul, ← h1]; abel
  exact ha (pair_linearIndependent_elim hli hlin).2

/-- When `u₁` and `u₂` are non-orthogonal (`inner 𝕜 u₁ u₂ ≠ 0`), `secondShanksLimVec μ₁ μ₂ u₁ u₂`
is not collinear with the second eigenvector `u₂`. -/
theorem secondShanksLimVec_ne_smul_right {μ₁ μ₂ : 𝕜} {u₁ u₂ : E}
    (hli : LinearIndependent 𝕜 ![u₁, u₂]) (hμ₁₂ : μ₁ ≠ μ₂) (hμ₁1 : μ₁ ≠ 1) (hμ₂1 : μ₂ ≠ 1)
    (h_inner : inner 𝕜 u₁ u₂ ≠ 0) (c : 𝕜) :
    secondShanksLimVec μ₁ μ₂ u₁ u₂ ≠ c • u₂ := by
  intro heq
  have hu₁ := fst_ne_zero_of_pair_linearIndependent hli
  set a := (μ₁ - μ₂) / (μ₁ - 1)
  set b := ((μ₂ - 1) / (μ₁ - 1)) * (inner 𝕜 u₁ u₂ / ((‖u₁‖ : 𝕜) ^ 2))
  have ha : a ≠ 0 := div_ne_zero (sub_ne_zero.mpr hμ₁₂) (sub_ne_zero.mpr hμ₁1)
  have hu₁_norm : ((‖u₁‖ : 𝕜) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu₁))
  have hb : b ≠ 0 :=
    mul_ne_zero (div_ne_zero (sub_ne_zero.mpr hμ₂1) (sub_ne_zero.mpr hμ₁1))
      (div_ne_zero h_inner hu₁_norm)
  have hsub : a • u₂ - (a * b) • u₁ - c • u₂ = 0 := by
    simpa [secondShanksLimVec_def, a, b, smul_sub, smul_smul] using sub_eq_zero.mpr heq
  have hlin : (-(a * b)) • u₁ + (a - c) • u₂ = 0 := by rw [neg_smul, sub_smul, ← hsub]; abel
  exact neg_ne_zero.mpr (mul_ne_zero ha hb) (pair_linearIndependent_elim hli hlin).1

/-- Exact two-dimensional subspace coincidence: `{u₁, secondShanksLimVec μ₁ μ₂ u₁ u₂}` spans the
same plane as `{u₁, u₂}` whenever `μ₁ ≠ μ₂` and `μ₁ ≠ 1`. -/
theorem span_secondShanksLimVec_eq {μ₁ μ₂ : 𝕜} (u₁ u₂ : E)
    (hμ₁₂ : μ₁ ≠ μ₂) (hμ₁1 : μ₁ ≠ 1) :
    Submodule.span 𝕜 {u₁, secondShanksLimVec μ₁ μ₂ u₁ u₂} = Submodule.span 𝕜 {u₁, u₂} := by
  set v₂ := secondShanksLimVec μ₁ μ₂ u₁ u₂
  set a := (μ₁ - μ₂) / (μ₁ - 1)
  set b := ((μ₂ - 1) / (μ₁ - 1)) * (inner 𝕜 u₁ u₂ / ((‖u₁‖ : 𝕜) ^ 2))
  have ha : a ≠ 0 := div_ne_zero (sub_ne_zero.mpr hμ₁₂) (sub_ne_zero.mpr hμ₁1)
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · exact Submodule.subset_span (by simp)
    · rw [Set.mem_singleton_iff.mp hx']
      exact Submodule.smul_mem _ a
        (sub_mem (Submodule.subset_span (by simp))
          (Submodule.smul_mem _ b (Submodule.subset_span (by simp))))
  · rw [Submodule.span_le]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · exact Submodule.subset_span (by simp)
    · rw [Set.mem_singleton_iff.mp hx']
      have hu₂ : u₂ = a⁻¹ • v₂ + b • u₁ := by
        dsimp only [v₂]; rw [secondShanksLimVec_def, inv_smul_smul₀ ha, sub_add_cancel]
      rw [hu₂]
      exact add_mem
        (Submodule.smul_mem _ a⁻¹ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ b (Submodule.subset_span (by simp)))

/-- General `n`-subspace coincidence: if a family `v : Fin m → F` is triangularly related to
`u : Fin m → F` with nonzero diagonal coefficients `c j ≠ 0`, then for every prefix length `r`,
the subspaces generated by the first `r` vectors of `v` and of `u` coincide. -/
theorem span_image_lt_eq_of_triangular {F : Type*} [AddCommGroup F] [Module 𝕜 F]
    {m : ℕ} {u v : Fin m → F} {c : Fin m → 𝕜} {coeff : Fin m → Fin m → 𝕜}
    (hv : ∀ j : Fin m, v j = c j • u j + ∑ i ∈ Finset.univ.filter (· < j), coeff j i • u i)
    (hc : ∀ j : Fin m, c j ≠ 0) (r : ℕ) :
    Submodule.span 𝕜 (v '' {j : Fin m | (j : ℕ) < r}) =
      Submodule.span 𝕜 (u '' {j : Fin m | (j : ℕ) < r}) := by
  induction r with
  | zero => simp
  | succ r ih =>
    by_cases hrm : r < m
    · let j₀ : Fin m := ⟨r, hrm⟩
      have hset : {j : Fin m | (j : ℕ) < r + 1} = insert j₀ {j : Fin m | (j : ℕ) < r} := by
        ext j; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.ext_iff, j₀]; omega
      rw [hset, Set.image_insert_eq, Set.image_insert_eq, Submodule.span_insert,
        Submodule.span_insert, ih]
      set W := Submodule.span 𝕜 (u '' {j : Fin m | (j : ℕ) < r})
      have hsum_mem : (∑ i ∈ Finset.univ.filter (· < j₀), coeff j₀ i • u i) ∈ W := by
        refine Submodule.sum_mem W fun i hi ↦ Submodule.smul_mem W _ ?_
        rw [Finset.mem_filter] at hi
        exact Submodule.subset_span ⟨i, hi.2, rfl⟩
      apply le_antisymm
      · refine sup_le ?_ le_sup_right
        rw [Submodule.span_singleton_le_iff_mem, hv j₀]
        exact add_mem
          (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
          (Submodule.mem_sup_right hsum_mem)
      · refine sup_le ?_ le_sup_right
        rw [Submodule.span_singleton_le_iff_mem]
        have hu_eq : u j₀ = (c j₀)⁻¹ • v j₀ -
            (c j₀)⁻¹ • (∑ i ∈ Finset.univ.filter (· < j₀), coeff j₀ i • u i) := by
          rw [hv j₀, smul_add, inv_smul_smul₀ (hc j₀), add_sub_cancel_right]
        rw [hu_eq]
        exact sub_mem
          (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
          (Submodule.mem_sup_right (Submodule.smul_mem W _ hsum_mem))
    · have hset : {j : Fin m | (j : ℕ) < r + 1} = {j : Fin m | (j : ℕ) < r} := by
        ext j; simp only [Set.mem_ofPred_eq]; have hj := j.isLt; omega
      rw [hset, ih]

/-! #### First- and second-order Shanks asymptotics on a two-mode vector sequence -/

/-- First-order eigenvalue recovery `vectorShanksRatio S → μ₁` for a two-mode vector sequence
`S k = sLim + μ₁ ^ k • u₁ + μ₂ ^ k • u₂` with `‖μ₂‖ < ‖μ₁‖`, `μ₁ ≠ 1`, and `u₁ ≠ 0`. -/
theorem tendsto_vectorShanksRatio_twoMode {sLim u₁ u₂ : E} {μ₁ μ₂ : 𝕜}
    (hμ₂₁ : ‖μ₂‖ < ‖μ₁‖) (hμ₁1 : μ₁ ≠ 1) (hu₁ : u₁ ≠ 0) :
    Tendsto (vectorShanksRatio (𝕜 := 𝕜) (fun k ↦ sLim + μ₁ ^ k • u₁ + μ₂ ^ k • u₂))
      atTop (𝓝 μ₁) := by
  have hμ₁_pos : 0 < ‖μ₁‖ := lt_of_le_of_lt (norm_nonneg μ₂) hμ₂₁
  have hμ₁0 : μ₁ ≠ 0 := norm_pos_iff.mp hμ₁_pos
  have hr_lim : Tendsto (fun k : ℕ ↦ (μ₂ / μ₁) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (by rw [norm_div]; exact (div_lt_one hμ₁_pos).mpr hμ₂₁)
  let W : ℕ → E := fun k ↦ u₁ + (μ₂ / μ₁) ^ k • u₂
  have hW : Tendsto W atTop (𝓝 u₁) := by simpa [W] using (hr_lim.smul_const u₂).const_add u₁
  have hS : ∀ᶠ k in atTop, sLim + μ₁ ^ k • u₁ + μ₂ ^ k • u₂ = sLim + μ₁ ^ k • W k :=
    Eventually.of_forall fun k ↦ by
      rw [smul_add, smul_smul, div_pow, mul_div_cancel₀ _ (pow_ne_zero k hμ₁0), add_assoc]
  exact (tendsto_rescaled_mode_and_ratio hμ₁0 hμ₁1 hu₁ hS hW).2.2

/-- First-order collinearity: `vectorShanksMode S μ₁ → u₁` for a two-mode vector sequence
`S k = sLim + μ₁ ^ k • u₁ + μ₂ ^ k • u₂` with `‖μ₂‖ < ‖μ₁‖`, `μ₁ ≠ 1`, and `u₁ ≠ 0`. -/
theorem tendsto_vectorShanksMode_twoMode {sLim u₁ u₂ : E} {μ₁ μ₂ : 𝕜}
    (hμ₂₁ : ‖μ₂‖ < ‖μ₁‖) (hμ₁1 : μ₁ ≠ 1) (hu₁ : u₁ ≠ 0) :
    Tendsto (vectorShanksMode (fun k ↦ sLim + μ₁ ^ k • u₁ + μ₂ ^ k • u₂) μ₁)
      atTop (𝓝 u₁) := by
  have hμ₁_pos : 0 < ‖μ₁‖ := lt_of_le_of_lt (norm_nonneg μ₂) hμ₂₁
  have hμ₁0 : μ₁ ≠ 0 := norm_pos_iff.mp hμ₁_pos
  have hr_lim : Tendsto (fun k : ℕ ↦ (μ₂ / μ₁) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (by rw [norm_div]; exact (div_lt_one hμ₁_pos).mpr hμ₂₁)
  let W : ℕ → E := fun k ↦ u₁ + (μ₂ / μ₁) ^ k • u₂
  have hW : Tendsto W atTop (𝓝 u₁) := by simpa [W] using (hr_lim.smul_const u₂).const_add u₁
  have hS : ∀ᶠ k in atTop, sLim + μ₁ ^ k • u₁ + μ₂ ^ k • u₂ = sLim + μ₁ ^ k • W k :=
    Eventually.of_forall fun k ↦ by
      rw [smul_add, smul_smul, div_pow, mul_div_cancel₀ _ (pow_ne_zero k hμ₁0), add_assoc]
  exact (tendsto_rescaled_mode_and_ratio hμ₁0 hμ₁1 hu₁ hS hW).2.1

private theorem inner_add_smul_sub_left (x y : E) (c : 𝕜) :
    inner 𝕜 (x + c • y) y - inner 𝕜 x y = starRingEnd 𝕜 c * inner 𝕜 y y := by
  rw [inner_add_left, inner_smul_left, add_sub_cancel_left]

private theorem norm_sq_add_smul_sub (x y : E) (c : 𝕜) :
    ((‖x + c • y‖ : 𝕜) ^ 2) - ((‖x‖ : 𝕜) ^ 2) =
      c * inner 𝕜 x y + starRingEnd 𝕜 c * inner 𝕜 y x + c * starRingEnd 𝕜 c * inner 𝕜 y y := by
  rw [← inner_self_eq_norm_sq_to_K (𝕜 := 𝕜), ← inner_self_eq_norm_sq_to_K (𝕜 := 𝕜),
    inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right]
  ring

private theorem firstShanks_twoMode_decomposition {sLim u₁ u₂ : E} {μ₁ μ₂ : 𝕜}
    (hμ₂₁ : ‖μ₂‖ < ‖μ₁‖) (hμ₁1 : μ₁ ≠ 1) (hu₁ : u₁ ≠ 0) :
    ∃ W : ℕ → E,
      (∀ᶠ k in atTop,
        vectorShanks (𝕜 := 𝕜) (fun n ↦ sLim + μ₁ ^ n • u₁ + μ₂ ^ n • u₂) k =
          sLim + μ₂ ^ k • W k) ∧
      Tendsto W atTop (𝓝 (secondShanksLimVec μ₁ μ₂ u₁ u₂)) ∧
      (‖μ₂‖ ^ 2 < ‖μ₁‖ →
        Tendsto (fun k ↦ μ₂ ^ k • (W k - secondShanksLimVec μ₁ μ₂ u₁ u₂)) atTop (𝓝 0)) := by
  set S : ℕ → E := fun n ↦ sLim + μ₁ ^ n • u₁ + μ₂ ^ n • u₂
  set r : 𝕜 := μ₂ / μ₁
  set d₁ : E := (μ₁ - 1) • u₁
  set d₂ : E := (μ₂ - 1) • u₂
  let Z₁ : ℕ → E := fun k ↦ d₁ + r ^ k • d₂
  let β : ℕ → 𝕜 := fun k ↦ (μ₂ - μ₁) * (inner 𝕜 (Z₁ k) d₂ / ((‖Z₁ k‖ : 𝕜) ^ 2))
  let lam : ℕ → 𝕜 := vectorShanksRatio (𝕜 := 𝕜) S
  let W : ℕ → E := fun k ↦ (lam k - 1)⁻¹ • (β k • u₁ + (lam k - μ₂) • u₂)
  have hμ₁_pos : 0 < ‖μ₁‖ := lt_of_le_of_lt (norm_nonneg μ₂) hμ₂₁
  have hμ₁0 : μ₁ ≠ 0 := norm_pos_iff.mp hμ₁_pos
  have hd₁_ne : d₁ ≠ 0 := smul_ne_zero (sub_ne_zero.mpr hμ₁1) hu₁
  have hr_lt : ‖r‖ < 1 := by rw [norm_div]; exact (div_lt_one hμ₁_pos).mpr hμ₂₁
  have hr_lim : Tendsto (fun k : ℕ ↦ r ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr_lt
  have hZ₁_lim : Tendsto Z₁ atTop (𝓝 d₁) := by
    simpa [Z₁] using (hr_lim.smul_const d₂).const_add d₁
  have hlam_lim : Tendsto lam atTop (𝓝 μ₁) := tendsto_vectorShanksRatio_twoMode hμ₂₁ hμ₁1 hu₁
  have hfS : ∀ k : ℕ, fwdDiff S k = μ₁ ^ k • Z₁ k := fun k ↦ by
    have h1 : fwdDiff S k = μ₁ ^ k • d₁ + μ₂ ^ k • d₂ := by
      rw [fwdDiff_twoMode, show μ₁ ^ (k + 1) - μ₁ ^ k = μ₁ ^ k * (μ₁ - 1) by ring,
        show μ₂ ^ (k + 1) - μ₂ ^ k = μ₂ ^ k * (μ₂ - 1) by ring, mul_smul, mul_smul]
    have hdiv : μ₁ ^ k • r ^ k • d₂ = μ₂ ^ k • d₂ := by
      rw [smul_smul]; dsimp only [r]; rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero k hμ₁0)]
    change fwdDiff S k = μ₁ ^ k • (d₁ + r ^ k • d₂)
    rw [h1, smul_add, hdiv]
  have hlam_diff : ∀ k : ℕ, Z₁ k ≠ 0 → lam k - μ₁ = r ^ k * β k := fun k hZk ↦ by
    have hZk_norm : ((‖Z₁ k‖ : 𝕜) ^ 2) ≠ 0 :=
      pow_ne_zero 2 (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hZk))
    have hmr : μ₁ * r = μ₂ := mul_div_cancel₀ μ₂ hμ₁0
    have hfS1 : fwdDiff S (k + 1) = μ₁ ^ k • (μ₁ • Z₁ k + ((μ₂ - μ₁) * r ^ k) • d₂) := by
      rw [hfS (k + 1), pow_succ, mul_smul]
      congr 1
      have hcoef : μ₁ * r ^ (k + 1) = μ₁ * r ^ k + (μ₂ - μ₁) * r ^ k := by
        calc
          μ₁ * r ^ (k + 1) = (μ₁ * r) * r ^ k := by rw [pow_succ']; ring
          _ = μ₁ * r ^ k + (μ₂ - μ₁) * r ^ k := by rw [hmr]; ring
      have hsplit : ∀ x y : E,
          μ₁ • (x + r ^ (k + 1) • y) = μ₁ • (x + r ^ k • y) + ((μ₂ - μ₁) * r ^ k) • y :=
        fun x y ↦ by rw [smul_add, smul_add, smul_smul, smul_smul, hcoef, add_smul, add_assoc]
      exact hsplit d₁ d₂
    dsimp only [lam]
    rw [vectorShanksRatio_def, hfS k, hfS1, vectorShanksRatio_scale_cancel (pow_ne_zero k hμ₁0),
      inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_smul_right, add_div,
      mul_div_cancel_right₀ μ₁ hZk_norm, add_sub_cancel_left]
    dsimp only [β]; ring
  have hev_eq : ∀ᶠ k in atTop, vectorShanks (𝕜 := 𝕜) S k = sLim + μ₂ ^ k • W k := by
    filter_upwards [hZ₁_lim.eventually_ne hd₁_ne, hlam_lim.eventually_ne hμ₁1] with k hZk hlamk
    have hlam_sub : lam k - 1 ≠ 0 := sub_ne_zero.mpr hlamk
    have hmr : (lam k - μ₁) * μ₁ ^ k = μ₂ ^ k * β k := by
      rw [hlam_diff k hZk]; dsimp only [r]; rw [div_pow]
      have hμk : μ₁ ^ k ≠ 0 := pow_ne_zero k hμ₁0
      calc
        μ₂ ^ k / μ₁ ^ k * β k * μ₁ ^ k = μ₂ ^ k / μ₁ ^ k * μ₁ ^ k * β k := by ring
        _ = μ₂ ^ k * β k := by rw [div_mul_cancel₀ _ hμk]
    rw [vectorShanks_def]
    change (lam k - 1)⁻¹ • (lam k • S k - S (k + 1)) = sLim + μ₂ ^ k • W k
    have hcomb : lam k • S k - S (k + 1) =
        (lam k - 1) • sLim + μ₂ ^ k • (β k • u₁ + (lam k - μ₂) • u₂) := by
      dsimp only [S]
      calc
        lam k • (sLim + μ₁ ^ k • u₁ + μ₂ ^ k • u₂) -
            (sLim + μ₁ ^ (k + 1) • u₁ + μ₂ ^ (k + 1) • u₂)
            = (lam k - 1) • sLim + ((lam k - μ₁) * μ₁ ^ k) • u₁ +
                ((lam k - μ₂) * μ₂ ^ k) • u₂ := by
              rw [smul_add, smul_add, smul_smul, smul_smul, pow_succ', pow_succ', sub_smul,
                one_smul, sub_mul, sub_mul, sub_smul, sub_smul]; abel
        _ = (lam k - 1) • sLim + μ₂ ^ k • (β k • u₁ + (lam k - μ₂) • u₂) := by
              rw [hmr, mul_comm (lam k - μ₂) (μ₂ ^ k), smul_add, smul_smul, smul_smul, add_assoc]
    rw [hcomb, smul_add, inv_smul_smul₀ hlam_sub, smul_comm (lam k - 1)⁻¹ (μ₂ ^ k)]
  set β_inf : 𝕜 := (μ₂ - μ₁) * (inner 𝕜 d₁ d₂ / ((‖d₁‖ : 𝕜) ^ 2))
  have hd₁_norm : ((‖d₁‖ : 𝕜) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hd₁_ne))
  have hβ_inf_eq : β_inf =
      (μ₂ - μ₁) * (((μ₂ - 1) / (μ₁ - 1)) * (inner 𝕜 u₁ u₂ / ((‖u₁‖ : 𝕜) ^ 2))) := by
    have hc : starRingEnd 𝕜 (μ₁ - 1) ≠ 0 :=
      (map_ne_zero (starRingEnd 𝕜)).mpr (sub_ne_zero.mpr hμ₁1)
    dsimp only [β_inf, d₁, d₂]
    rw [inner_smul_left, inner_smul_right, norm_smul, RCLike.ofReal_mul, mul_pow,
      ← RCLike.conj_mul (μ₁ - 1), mul_assoc (starRingEnd 𝕜 (μ₁ - 1)) (μ₁ - 1),
      mul_div_mul_left _ _ hc, div_mul_div_comm]
  have hv₂_eq : (μ₁ - 1)⁻¹ • (β_inf • u₁ + (μ₁ - μ₂) • u₂) = secondShanksLimVec μ₁ μ₂ u₁ u₂ := by
    rw [secondShanksLimVec_def, hβ_inf_eq, smul_add, smul_sub, smul_smul, smul_smul, smul_smul]
    have h1 : (μ₁ - 1)⁻¹ * ((μ₂ - μ₁) *
        ((μ₂ - 1) / (μ₁ - 1) * (inner 𝕜 u₁ u₂ / (‖u₁‖ : 𝕜) ^ 2))) =
        -((μ₁ - μ₂) / (μ₁ - 1) *
          ((μ₂ - 1) / (μ₁ - 1) * (inner 𝕜 u₁ u₂ / (‖u₁‖ : 𝕜) ^ 2))) := by ring
    rw [h1, show (μ₁ - 1)⁻¹ * (μ₁ - μ₂) = (μ₁ - μ₂) / (μ₁ - 1) by ring, neg_smul]; abel
  have hZ₁_norm_lim : Tendsto (fun k ↦ ((‖Z₁ k‖ : 𝕜) ^ 2)) atTop (𝓝 ((‖d₁‖ : 𝕜) ^ 2)) :=
    ((RCLike.continuous_ofReal (K := 𝕜)).tendsto ‖d₁‖ |>.comp hZ₁_lim.norm).pow 2
  have hβ_lim : Tendsto β atTop (𝓝 β_inf) :=
    ((hZ₁_lim.inner tendsto_const_nhds).div hZ₁_norm_lim hd₁_norm).const_mul (μ₂ - μ₁)
  have hW_lim : Tendsto W atTop (𝓝 (secondShanksLimVec μ₁ μ₂ u₁ u₂)) := by
    rw [← hv₂_eq]
    exact ((hlam_lim.sub_const 1).inv₀ (sub_ne_zero.mpr hμ₁1)).smul
      ((hβ_lim.smul_const u₁).add ((hlam_lim.sub_const μ₂).smul_const u₂))
  refine ⟨W, hev_eq, hW_lim, fun hsq ↦ ?_⟩
  have hq_lt : ‖μ₂ * r‖ < 1 := by
    rw [norm_mul, norm_div, mul_div_assoc', ← sq]
    exact (div_lt_one hμ₁_pos).mpr hsq
  have hq_real_lim : Tendsto (fun k : ℕ ↦ (‖μ₂‖ * ‖r‖) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (by rwa [← norm_mul])
  have hqr_lim : Tendsto (fun k : ℕ ↦ (μ₂ * r) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq_lt
  have hconj_lim : Tendsto (fun k : ℕ ↦ μ₂ ^ k * (starRingEnd 𝕜 r) ^ k) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hq_real_lim
    rw [sub_zero, norm_mul, norm_pow, norm_pow, RCLike.norm_conj, ← mul_pow]
  have hinner_diff : Tendsto (fun k ↦ μ₂ ^ k * (inner 𝕜 (Z₁ k) d₂ - inner 𝕜 d₁ d₂))
      atTop (𝓝 0) := by
    have h := hconj_lim.mul_const (inner 𝕜 d₂ d₂)
    rw [zero_mul] at h
    refine h.congr fun k ↦ ?_
    dsimp only [Z₁]
    rw [inner_add_smul_sub_left, map_pow, mul_assoc]
  have hnorm_diff : Tendsto (fun k ↦ μ₂ ^ k * (((‖Z₁ k‖ : 𝕜) ^ 2) - ((‖d₁‖ : 𝕜) ^ 2)))
      atTop (𝓝 0) := by
    have hsr : Tendsto (fun k : ℕ ↦ (starRingEnd 𝕜 r) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rwa [RCLike.norm_conj])
    have ht1 : Tendsto (fun k ↦ (μ₂ * r) ^ k * inner 𝕜 d₁ d₂) atTop (𝓝 0) := by
      simpa using hqr_lim.mul_const (inner 𝕜 d₁ d₂)
    have ht2 : Tendsto (fun k ↦ (μ₂ ^ k * (starRingEnd 𝕜 r) ^ k) * inner 𝕜 d₂ d₁)
        atTop (𝓝 0) := by simpa using hconj_lim.mul_const (inner 𝕜 d₂ d₁)
    have ht3 : Tendsto (fun k ↦ ((μ₂ * r) ^ k * (starRingEnd 𝕜 r) ^ k) * inner 𝕜 d₂ d₂)
        atTop (𝓝 0) := by simpa using (hqr_lim.mul hsr).mul_const (inner 𝕜 d₂ d₂)
    have hsum := (ht1.add ht2).add ht3
    simp only [add_zero] at hsum
    refine hsum.congr fun k ↦ ?_
    dsimp only [Z₁]
    rw [norm_sq_add_smul_sub, map_pow, mul_pow]
    ring
  have hβ_scaled : Tendsto (fun k ↦ μ₂ ^ k * (β k - β_inf)) atTop (𝓝 0) := by
    have hnum : Tendsto (fun k ↦ (μ₂ - μ₁) *
        ((μ₂ ^ k * (inner 𝕜 (Z₁ k) d₂ - inner 𝕜 d₁ d₂)) * ((‖d₁‖ : 𝕜) ^ 2) -
          inner 𝕜 d₁ d₂ * (μ₂ ^ k * (((‖Z₁ k‖ : 𝕜) ^ 2) - ((‖d₁‖ : 𝕜) ^ 2)))))
        atTop (𝓝 0) := by
      simpa using ((hinner_diff.mul_const ((‖d₁‖ : 𝕜) ^ 2)).sub
        (hnorm_diff.const_mul (inner 𝕜 d₁ d₂))).const_mul (μ₂ - μ₁)
    have hden := hZ₁_norm_lim.mul_const ((‖d₁‖ : 𝕜) ^ 2)
    have hquot := hnum.div hden (mul_ne_zero hd₁_norm hd₁_norm)
    rw [zero_div] at hquot
    refine hquot.congr' ?_
    filter_upwards [hZ₁_norm_lim.eventually_ne hd₁_norm] with k hZk_norm
    dsimp only [Pi.div_apply, β, β_inf]
    rw [← mul_sub, div_sub_div _ _ hZk_norm hd₁_norm]; ring
  have hlam_scaled : Tendsto (fun k ↦ μ₂ ^ k * (lam k - μ₁)) atTop (𝓝 0) := by
    have h := hqr_lim.mul hβ_lim
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hZ₁_lim.eventually_ne hd₁_ne] with k hZk
    rw [hlam_diff k hZk, mul_pow]; ring
  have hinv_scaled : Tendsto (fun k ↦ μ₂ ^ k * ((lam k - 1)⁻¹ - (μ₁ - 1)⁻¹)) atTop (𝓝 0) := by
    have hsub1 : μ₁ - 1 ≠ 0 := sub_ne_zero.mpr hμ₁1
    have hquot := hlam_scaled.neg.div ((hlam_lim.sub_const 1).mul_const (μ₁ - 1))
      (mul_ne_zero hsub1 hsub1)
    simp only [neg_zero, zero_div] at hquot
    refine hquot.congr' ?_
    filter_upwards [hlam_lim.eventually_ne hμ₁1] with k hlamk
    dsimp only [Pi.div_apply]
    rw [inv_sub_inv (sub_ne_zero.mpr hlamk) hsub1]; ring
  have hY_lim : Tendsto (fun k ↦ β k • u₁ + (lam k - μ₂) • u₂)
      atTop (𝓝 (β_inf • u₁ + (μ₁ - μ₂) • u₂)) :=
    (hβ_lim.smul_const u₁).add ((hlam_lim.sub_const μ₂).smul_const u₂)
  have hmain : Tendsto
      (fun k ↦ (μ₂ ^ k * ((lam k - 1)⁻¹ - (μ₁ - 1)⁻¹)) • (β k • u₁ + (lam k - μ₂) • u₂) +
        (μ₁ - 1)⁻¹ • ((μ₂ ^ k * (β k - β_inf)) • u₁ + (μ₂ ^ k * (lam k - μ₁)) • u₂))
      atTop (𝓝 0) := by
    simpa using (hinv_scaled.smul hY_lim).add
      (((hβ_scaled.smul_const u₁).add (hlam_scaled.smul_const u₂)).const_smul (μ₁ - 1)⁻¹)
  have halg : ∀ (Y Y₀ : E) (a a₀ m : 𝕜),
      (m * (a - a₀)) • Y + a₀ • (m • (Y - Y₀)) = m • (a • Y - a₀ • Y₀) := fun Y Y₀ a a₀ m ↦ by
    rw [mul_smul, smul_comm a₀ m, ← smul_add]
    congr 1
    rw [sub_smul, smul_sub]
    abel
  rw [← hv₂_eq]
  refine hmain.congr fun k ↦ ?_
  let Y_k := β k • u₁ + (lam k - μ₂) • u₂
  let Y_inf := β_inf • u₁ + (μ₁ - μ₂) • u₂
  have hY_diff : (μ₂ ^ k * (β k - β_inf)) • u₁ + (μ₂ ^ k * (lam k - μ₁)) • u₂ =
      μ₂ ^ k • (Y_k - Y_inf) := by
    dsimp only [Y_k, Y_inf]
    rw [add_sub_add_comm, ← sub_smul, ← sub_smul, sub_sub_sub_cancel_right, smul_add, smul_smul,
      smul_smul]
  dsimp only [W]
  rw [hY_diff]
  exact halg Y_k Y_inf (lam k - 1)⁻¹ (μ₁ - 1)⁻¹ (μ₂ ^ k)

/-- Asymptotic convergence of the second-order Shanks mode estimator
`vectorShanksMode (vectorShanks S) μ₂` to `secondShanksLimVec μ₁ μ₂ u₁ u₂` on a two-mode vector
sequence `S k = sLim + μ₁ ^ k • u₁ + μ₂ ^ k • u₂` (`0 < ‖μ₂‖ < ‖μ₁‖`). -/
theorem tendsto_vectorShanksMode_vectorShanks_twoMode {sLim u₁ u₂ : E} {μ₁ μ₂ : 𝕜}
    (hμ₂₁ : ‖μ₂‖ < ‖μ₁‖) (hμ₂_pos : 0 < ‖μ₂‖) (hμ₁1 : μ₁ ≠ 1) (hμ₂1 : μ₂ ≠ 1)
    (hli : LinearIndependent 𝕜 ![u₁, u₂]) :
    Tendsto
      (vectorShanksMode
        (vectorShanks (𝕜 := 𝕜) (fun k ↦ sLim + μ₁ ^ k • u₁ + μ₂ ^ k • u₂)) μ₂)
      atTop (𝓝 (secondShanksLimVec μ₁ μ₂ u₁ u₂)) := by
  have hμ₁₂ : μ₁ ≠ μ₂ := fun h ↦ (ne_of_lt hμ₂₁) (by rw [h])
  obtain ⟨W, hev, hW, _⟩ := firstShanks_twoMode_decomposition (sLim := sLim) (u₂ := u₂)
    hμ₂₁ hμ₁1 (fst_ne_zero_of_pair_linearIndependent hli)
  exact (tendsto_rescaled_mode_and_ratio (norm_pos_iff.mp hμ₂_pos) hμ₂1
    (secondShanksLimVec_ne_zero hli hμ₁₂ hμ₁1) hev hW).2.1

/-- Asymptotic convergence of the second-order Shanks eigenvalue ratio
`vectorShanksRatio (vectorShanks S)` to `μ₂` on a two-mode vector sequence
`S k = sLim + μ₁ ^ k • u₁ + μ₂ ^ k • u₂` (`0 < ‖μ₂‖ < ‖μ₁‖`). -/
theorem tendsto_vectorShanksRatio_vectorShanks_twoMode {sLim u₁ u₂ : E} {μ₁ μ₂ : 𝕜}
    (hμ₂₁ : ‖μ₂‖ < ‖μ₁‖) (hμ₂_pos : 0 < ‖μ₂‖) (hμ₁1 : μ₁ ≠ 1) (hμ₂1 : μ₂ ≠ 1)
    (hli : LinearIndependent 𝕜 ![u₁, u₂]) :
    Tendsto
      (vectorShanksRatio (𝕜 := 𝕜)
        (vectorShanks (𝕜 := 𝕜) (fun k ↦ sLim + μ₁ ^ k • u₁ + μ₂ ^ k • u₂)))
      atTop (𝓝 μ₂) := by
  have hμ₁₂ : μ₁ ≠ μ₂ := fun h ↦ (ne_of_lt hμ₂₁) (by rw [h])
  obtain ⟨W, hev, hW, _⟩ := firstShanks_twoMode_decomposition (sLim := sLim) (u₂ := u₂)
    hμ₂₁ hμ₁1 (fst_ne_zero_of_pair_linearIndependent hli)
  exact (tendsto_rescaled_mode_and_ratio (norm_pos_iff.mp hμ₂_pos) hμ₂1
    (secondShanksLimVec_ne_zero hli hμ₁₂ hμ₁1) hev hW).2.2

/-- Asymptotic convergence of the second-order iterated vector Shanks sequence
`iteratedVectorShanks 2 S` to `sLim` on `S k = sLim + μ₁ ^ k • u₁ + μ₂ ^ k • u₂` whenever the
parasitic cross-mode `μ₂ ^ 2 / μ₁` is contractive (`‖μ₂‖ ^ 2 < ‖μ₁‖`). -/
theorem tendsto_iteratedVectorShanks_two_twoMode {sLim u₁ u₂ : E} {μ₁ μ₂ : 𝕜}
    (hμ₂₁ : ‖μ₂‖ < ‖μ₁‖) (hμ₂_pos : 0 < ‖μ₂‖) (hμ₁1 : μ₁ ≠ 1) (hμ₂1 : μ₂ ≠ 1)
    (hli : LinearIndependent 𝕜 ![u₁, u₂]) (hsq : ‖μ₂‖ ^ 2 < ‖μ₁‖) :
    Tendsto
      (iteratedVectorShanks (𝕜 := 𝕜) 2 (fun k ↦ sLim + μ₁ ^ k • u₁ + μ₂ ^ k • u₂))
      atTop (𝓝 sLim) := by
  rw [iteratedVectorShanks_two]
  set S : ℕ → E := fun k ↦ sLim + μ₁ ^ k • u₁ + μ₂ ^ k • u₂
  set G : ℕ → E := vectorShanks (𝕜 := 𝕜) S
  set v₂ : E := secondShanksLimVec μ₁ μ₂ u₁ u₂
  have hμ₁₂ : μ₁ ≠ μ₂ := fun h ↦ (ne_of_lt hμ₂₁) (by rw [h])
  have hv₂_ne : v₂ ≠ 0 := secondShanksLimVec_ne_zero hli hμ₁₂ hμ₁1
  obtain ⟨W, hev, hW, hrem⟩ := firstShanks_twoMode_decomposition (sLim := sLim) (u₂ := u₂)
    hμ₂₁ hμ₁1 (fst_ne_zero_of_pair_linearIndependent hli)
  by_cases hμ₂_lt : ‖μ₂‖ < 1
  · have hμ₂_pow : Tendsto (fun k : ℕ ↦ μ₂ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one hμ₂_lt
    have hG_lim : Tendsto G atTop (𝓝 sLim) := by
      have h := (hμ₂_pow.smul hW).const_add sLim
      rw [zero_smul, add_zero] at h
      exact h.congr' (hev.mono fun k hk ↦ hk.symm)
    have hG1_lim : Tendsto (fun k ↦ G (k + 1)) atTop (𝓝 sLim) :=
      hG_lim.comp (tendsto_add_atTop_nat 1)
    have hratio := tendsto_vectorShanksRatio_vectorShanks_twoMode (sLim := sLim)
      hμ₂₁ hμ₂_pos hμ₁1 hμ₂1 hli
    have hcomb := ((hratio.sub_const 1).inv₀ (sub_ne_zero.mpr hμ₂1)).smul
      ((hratio.smul hG_lim).sub hG1_lim)
    have hval : (μ₂ - 1)⁻¹ • (μ₂ • sLim - sLim) = sLim := by
      rw [show μ₂ • sLim - sLim = (μ₂ - 1) • sLim by rw [sub_smul, one_smul],
        inv_smul_smul₀ (sub_ne_zero.mpr hμ₂1)]
    rw [hval] at hcomb
    exact hcomb.congr fun k ↦ (vectorShanks_def G k).symm
  · push Not at hμ₂_lt
    let CG : ℕ → E := fun k ↦ sLim + μ₂ ^ k • (W k - v₂)
    have hCG : Tendsto CG atTop (𝓝 sLim) := by simpa [CG] using (hrem hsq).const_add sLim
    have hev' : ∀ᶠ k in atTop, G k = CG k + μ₂ ^ k • v₂ :=
      hev.mono fun k hk ↦ by dsimp only [G, S, CG]; rw [hk, smul_sub]; abel
    exact tendsto_vectorShanks_of_eventually_background hev' hCG hv₂_ne hμ₂1 hμ₂_lt

/-- Unconditional second-order Shanks convergence when the subdominant eigenvalue satisfies
`‖μ₂‖ ≤ 1` (`0 < ‖μ₂‖ < ‖μ₁‖`), covering both convergent two-mode series and single-dilating-mode
series with a decaying secondary transient. -/
theorem tendsto_iteratedVectorShanks_two_twoMode_of_norm_le_one {sLim u₁ u₂ : E} {μ₁ μ₂ : 𝕜}
    (hμ₂₁ : ‖μ₂‖ < ‖μ₁‖) (hμ₂_pos : 0 < ‖μ₂‖) (hμ₂_le : ‖μ₂‖ ≤ 1)
    (hμ₁1 : μ₁ ≠ 1) (hμ₂1 : μ₂ ≠ 1) (hli : LinearIndependent 𝕜 ![u₁, u₂]) :
    Tendsto
      (iteratedVectorShanks (𝕜 := 𝕜) 2 (fun k ↦ sLim + μ₁ ^ k • u₁ + μ₂ ^ k • u₂))
      atTop (𝓝 sLim) := by
  have hsq : ‖μ₂‖ ^ 2 < ‖μ₁‖ := by
    calc
      ‖μ₂‖ ^ 2 = ‖μ₂‖ * ‖μ₂‖ := sq ‖μ₂‖
      _ ≤ ‖μ₂‖ * 1 := mul_le_mul_of_nonneg_left hμ₂_le (norm_nonneg μ₂)
      _ < ‖μ₁‖ := by simpa using hμ₂₁
  exact tendsto_iteratedVectorShanks_two_twoMode hμ₂₁ hμ₂_pos hμ₁1 hμ₂1 hli hsq

end EigenvectorSubspaces

/-! ### Sharpness of parasitic bound and joint intended-domain non-vacuity witness -/

section ConcreteWitnesses

/-- Sharpness of `‖μ₂‖ ^ 2 < ‖μ₁‖` and analytical witness for eventual divergence of iterated
vector Shanks on closely spaced dilating modes: for `S k = 3 ^ k • e₀ + 2 ^ k • e₁` in
`EuclideanSpace ℝ (Fin 2)` (`1 < ‖μ₂‖ = 2 < ‖μ₁‖ = 3 < ‖μ₂‖ ^ 2 = 4`), `iteratedVectorShanks 2 S`
does not converge to `0`, whereas `vectorShanks (deflatedSeq S 3 e₀)` equals `0` identically. -/
theorem exists_twoMode_dilating_iteratedVectorShanks_diverges :
    ∃ (u₁ u₂ : EuclideanSpace ℝ (Fin 2)) (μ₁ μ₂ : ℝ),
      LinearIndependent ℝ ![u₁, u₂] ∧
        1 < ‖μ₂‖ ∧ ‖μ₂‖ < ‖μ₁‖ ∧ ‖μ₁‖ < ‖μ₂‖ ^ 2 ∧
        ¬ Tendsto
            (iteratedVectorShanks (𝕜 := ℝ) 2 (fun k ↦ (0 : EuclideanSpace ℝ (Fin 2)) +
              μ₁ ^ k • u₁ + μ₂ ^ k • u₂))
            atTop (𝓝 0) ∧
        ∀ n : ℕ,
          vectorShanks (𝕜 := ℝ)
            (deflatedSeq (fun k ↦ (0 : EuclideanSpace ℝ (Fin 2)) + μ₁ ^ k • u₁ + μ₂ ^ k • u₂)
              μ₁ u₁) n = 0 := by
  let u₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let u₂ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let S : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ 0 + (3 : ℝ) ^ k • u₁ + (2 : ℝ) ^ k • u₂
  have hu₂_ne : u₂ ≠ 0 := fun h ↦ by
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp [u₂] at h1
  have hli : LinearIndependent ℝ ![u₁, u₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
    simp [Fin.sum_univ_two, u₁, u₂] at h0 h1
    fin_cases i <;> assumption
  refine ⟨u₁, u₂, 3, 2, hli, by norm_num, by norm_num, by norm_num, ?_, fun n ↦
    vectorShanks_deflatedSeq_twoMode hu₂_ne (by norm_num) (by norm_num) n⟩
  intro hconv
  let G : ℕ → EuclideanSpace ℝ (Fin 2) := vectorShanks (𝕜 := ℝ) S
  have hlam : ∀ k : ℕ, vectorShanksRatio (𝕜 := ℝ) S k =
      3 - ((2 : ℝ) ^ k) ^ 2 / (4 * ((3 : ℝ) ^ k) ^ 2 + ((2 : ℝ) ^ k) ^ 2) := fun k ↦ by
    have hden_pos : (0 : ℝ) < 4 * ((3 : ℝ) ^ k) ^ 2 + ((2 : ℝ) ^ k) ^ 2 := by positivity
    have hfd0 : fwdDiff S k = !₂[2 * (3 : ℝ) ^ k, (2 : ℝ) ^ k] := by
      ext i; fin_cases i <;> simp [fwdDiff_def, S, u₁, u₂] <;> ring
    have hfd1 : fwdDiff S (k + 1) = !₂[6 * (3 : ℝ) ^ k, 2 * (2 : ℝ) ^ k] := by
      ext i; fin_cases i <;> simp [fwdDiff_def, S, u₁, u₂] <;> ring
    have hnorm : ((‖fwdDiff S k‖ : ℝ) ^ 2) = 4 * ((3 : ℝ) ^ k) ^ 2 + ((2 : ℝ) ^ k) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, hfd0]; ring
    have hinner : inner ℝ (fwdDiff S k) (fwdDiff S (k + 1)) =
        12 * ((3 : ℝ) ^ k) ^ 2 + 2 * ((2 : ℝ) ^ k) ^ 2 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, hfd0, hfd1]
      ring
    rw [vectorShanksRatio_def, hinner]
    simp only [RCLike.ofReal_real_eq_id, id_eq, hnorm]
    field_simp [ne_of_gt hden_pos]; ring
  have hG0 : ∀ k : ℕ, G k 0 = -((4 : ℝ) / 3) ^ k / (8 + (4 / 9) ^ k) := fun k ↦ by
    have h3_ne : (3 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have hden_pos : (0 : ℝ) < 4 * ((3 : ℝ) ^ k) ^ 2 + ((2 : ℝ) ^ k) ^ 2 := by positivity
    have hden2_pos : (0 : ℝ) < 8 * ((3 : ℝ) ^ k) ^ 2 + ((2 : ℝ) ^ k) ^ 2 := by positivity
    have hden3_pos : (0 : ℝ) < 8 + ((2 : ℝ) ^ k) ^ 2 / ((3 : ℝ) ^ k) ^ 2 := by positivity
    have hS0 : S k 0 = (3 : ℝ) ^ k := by simp [S, u₁, u₂]
    have hS1 : S (k + 1) 0 = 3 * (3 : ℝ) ^ k := by simp [S, u₁, u₂]; ring
    have hsub : vectorShanksRatio (𝕜 := ℝ) S k - 1 =
        (8 * ((3 : ℝ) ^ k) ^ 2 + ((2 : ℝ) ^ k) ^ 2) /
          (4 * ((3 : ℝ) ^ k) ^ 2 + ((2 : ℝ) ^ k) ^ 2) := by
      rw [hlam k]; field_simp [ne_of_gt hden_pos]; ring
    have hnum : vectorShanksRatio (𝕜 := ℝ) S k * S k 0 - S (k + 1) 0 =
        -(((2 : ℝ) ^ k) ^ 2 * (3 : ℝ) ^ k) /
          (4 * ((3 : ℝ) ^ k) ^ 2 + ((2 : ℝ) ^ k) ^ 2) := by
      rw [hlam k, hS0, hS1]; field_simp [ne_of_gt hden_pos]; ring
    have hp43 : ((4 : ℝ) / 3) ^ k = ((2 : ℝ) ^ k) ^ 2 / (3 : ℝ) ^ k := by
      rw [div_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 k, pow_mul]
    have hp49 : ((4 : ℝ) / 9) ^ k = ((2 : ℝ) ^ k) ^ 2 / ((3 : ℝ) ^ k) ^ 2 := by
      rw [div_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, show (9 : ℝ) = 3 ^ 2 by norm_num,
        ← pow_mul, ← pow_mul, mul_comm 2 k, pow_mul, pow_mul]
    dsimp only [G]
    rw [vectorShanks_def]
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [hsub, inv_div, hnum, hp43, hp49]
    field_simp [ne_of_gt hden_pos, ne_of_gt hden2_pos, ne_of_gt hden3_pos, h3_ne]
  have hgam_lim : Tendsto (vectorShanksRatio (𝕜 := ℝ) G) atTop (𝓝 2) :=
    tendsto_vectorShanksRatio_vectorShanks_twoMode (sLim := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hli
  have hcoord0 : Tendsto (fun k ↦ iteratedVectorShanks (𝕜 := ℝ) 2 S k 0) atTop (𝓝 0) :=
    ((PiLp.continuous_apply 2 _ 0).tendsto 0).comp hconv
  have hres0 : Tendsto (fun k ↦ ((4 : ℝ) / 3)⁻¹ ^ k * iteratedVectorShanks (𝕜 := ℝ) 2 S k 0)
      atTop (𝓝 0) := by
    have hp : Tendsto (fun k : ℕ ↦ ((4 : ℝ) / 3)⁻¹ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    simpa using hp.mul hcoord0
  have hres_lim : Tendsto (fun k ↦ ((4 : ℝ) / 3)⁻¹ ^ k * iteratedVectorShanks (𝕜 := ℝ) 2 S k 0)
      atTop (𝓝 (-(1 : ℝ) / 12)) := by
    have h49 : Tendsto (fun k : ℕ ↦ ((4 : ℝ) / 9) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    have h49_1 := h49.comp (tendsto_add_atTop_nat 1)
    have hd0 : Tendsto (fun k ↦ -(1 : ℝ) / (8 + (4 / 9) ^ k)) atTop (𝓝 (-(1 : ℝ) / (8 + 0))) :=
      tendsto_const_nhds.div (h49.const_add 8) (by norm_num)
    have hd1 : Tendsto (fun k ↦ -(4 / 3 : ℝ) / (8 + (4 / 9) ^ (k + 1)))
        atTop (𝓝 (-(4 / 3 : ℝ) / (8 + 0))) :=
      tendsto_const_nhds.div (h49_1.const_add 8) (by norm_num)
    have hcomb := ((hgam_lim.sub_const 1).inv₀ (by norm_num : (2 : ℝ) - 1 ≠ 0)).mul
      ((hgam_lim.mul hd0).sub hd1)
    rw [show ((2 : ℝ) - 1)⁻¹ * (2 * (-(1 : ℝ) / (8 + 0)) - -(4 / 3 : ℝ) / (8 + 0)) =
      -(1 : ℝ) / 12 by norm_num] at hcomb
    refine hcomb.congr fun k ↦ ?_
    dsimp only [Pi.div_apply]
    have h2 : iteratedVectorShanks (𝕜 := ℝ) 2 S k 0 =
        (vectorShanksRatio (𝕜 := ℝ) G k - 1)⁻¹ *
          (vectorShanksRatio (𝕜 := ℝ) G k * G k 0 - G (k + 1) 0) := by
      rw [iteratedVectorShanks_two, vectorShanks_def]
      simp only [G, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [h2, hG0 k, hG0 (k + 1), pow_succ]
    have hpow : ((4 : ℝ) / 3)⁻¹ ^ k * ((4 : ℝ) / 3) ^ k = 1 := by rw [← mul_pow]; norm_num
    calc
      (vectorShanksRatio (𝕜 := ℝ) G k - 1)⁻¹ *
          (vectorShanksRatio (𝕜 := ℝ) G k * (-(1 : ℝ) / (8 + (4 / 9) ^ k)) -
            -(4 / 3 : ℝ) / (8 + (4 / 9) ^ (k + 1)))
          = ((4 : ℝ) / 3)⁻¹ ^ k * ((4 : ℝ) / 3) ^ k *
              ((vectorShanksRatio (𝕜 := ℝ) G k - 1)⁻¹ *
                (vectorShanksRatio (𝕜 := ℝ) G k * (-(1 : ℝ) / (8 + (4 / 9) ^ k)) -
                  -(4 / 3 : ℝ) / (8 + (4 / 9) ^ (k + 1)))) := by rw [hpow, one_mul]
      _ = ((4 : ℝ) / 3)⁻¹ ^ k *
            ((vectorShanksRatio (𝕜 := ℝ) G k - 1)⁻¹ *
               (vectorShanksRatio (𝕜 := ℝ) G k *
                 (-((4 : ℝ) / 3) ^ k / (8 + (4 / 9) ^ k)) -
                 -(((4 : ℝ) / 3) ^ k * (4 / 3)) / (8 + (4 / 9) ^ (k + 1)))) := by ring
  have heq : (0 : ℝ) = -(1 : ℝ) / 12 := tendsto_nhds_unique hres0 hres_lim
  norm_num at heq

/-- Non-vacuity witness on `EuclideanSpace ℂ (Fin 2)` simultaneously instantiating non-orthogonal
complex eigenmodes `(u₁, u₂)` with `1 < ‖μ₂‖ < √‖μ₁‖`, non-collinearity of `secondShanksLimVec`
with `u₂`, exact plane coincidence, and convergence of `iteratedVectorShanks 2` to a nonzero limit
`sLim`. -/
theorem exists_complex_nonorthogonal_twoMode_witness :
    ∃ (sLim u₁ u₂ : EuclideanSpace ℂ (Fin 2)) (μ₁ μ₂ : ℂ),
      sLim ≠ 0 ∧
        LinearIndependent ℂ ![u₁, u₂] ∧
        inner ℂ u₁ u₂ ≠ 0 ∧
        1 < ‖μ₂‖ ∧ ‖μ₂‖ ^ 2 < ‖μ₁‖ ∧
        (∀ c : ℂ, secondShanksLimVec μ₁ μ₂ u₁ u₂ ≠ c • u₂) ∧
        Submodule.span ℂ {u₁, secondShanksLimVec μ₁ μ₂ u₁ u₂} = Submodule.span ℂ {u₁, u₂} ∧
        Tendsto
          (iteratedVectorShanks (𝕜 := ℂ) 2 (fun k ↦ sLim + μ₁ ^ k • u₁ + μ₂ ^ k • u₂))
          atTop (𝓝 sLim) := by
  let sLim : EuclideanSpace ℂ (Fin 2) := !₂[1, Complex.I]
  let u₁ : EuclideanSpace ℂ (Fin 2) := !₂[1, 0]
  let u₂ : EuclideanSpace ℂ (Fin 2) := !₂[1, 1]
  let μ₁ : ℂ := 5
  let μ₂ : ℂ := 2
  have hsLim : sLim ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h
    simp [sLim] at h0
  have hli : LinearIndependent ℂ ![u₁, u₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : c 0 + c 1 = 0 := by
      have h := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hc
      simpa [Fin.sum_univ_two, u₁, u₂] using h
    have h1 : c 1 = 0 := by
      have h := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hc
      simpa [Fin.sum_univ_two, u₁, u₂] using h
    have hc0 : c 0 = 0 := by linear_combination h0 - h1
    fin_cases i <;> assumption
  have hinner : inner ℂ u₁ u₂ ≠ 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, u₁, u₂]
  have hμ₁_norm : ‖μ₁‖ = 5 := by simp [μ₁]
  have hμ₂_norm : ‖μ₂‖ = 2 := by simp [μ₂]
  have hμ₂₁ : ‖μ₂‖ < ‖μ₁‖ := by linarith
  have hμ₁₂ : μ₁ ≠ μ₂ := by simp [μ₁, μ₂]
  have hμ₁1 : μ₁ ≠ 1 := by simp [μ₁]
  have hμ₂1 : μ₂ ≠ 1 := by simp [μ₂]
  have hsq : ‖μ₂‖ ^ 2 < ‖μ₁‖ := by rw [hμ₁_norm, hμ₂_norm]; norm_num
  refine ⟨sLim, u₁, u₂, μ₁, μ₂, hsLim, hli, hinner, by linarith, hsq,
    secondShanksLimVec_ne_smul_right hli hμ₁₂ hμ₁1 hμ₂1 hinner,
    span_secondShanksLimVec_eq u₁ u₂ hμ₁₂ hμ₁1,
    tendsto_iteratedVectorShanks_two_twoMode hμ₂₁ (by linarith) hμ₁1 hμ₂1 hli hsq⟩

end ConcreteWitnesses

end Papers.arxiv_2508_12342

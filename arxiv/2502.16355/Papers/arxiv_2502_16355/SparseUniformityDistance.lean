module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deeparnab Chakrabarty, Xi Chen,
   Simeon Ristic, C. Seshadhri, and Erik Waingarten, "Monotonicity Testing of High-Dimensional
   Distributions with Subcube Conditioning", arXiv:2502.16355 (v1),
   https://arxiv.org/abs/2502.16355v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16355.SubcubeModel
public import Papers.arxiv_2502_16355.GaussianIndistinguishability

/-!
# Sparse Monotone Prior and Distance-from-Uniform Bounds

Sparse monotone product distribution prior $\mathcal{D}_{\mathrm{no}}$, active-coordinate
concentration (`farSparseIdxFinset`), and hypercube-string counting / Chebyshev distance bounds
from uniform for Chakrabarty, Chen, Ristic, Seshadhri, and Waingarten (*Monotonicity Testing of
High-Dimensional Distributions with Subcube Conditioning*, `arXiv:2502.16355v1`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_16355.sparseMeanVec_mem_Icc`,
  `Papers.arxiv_2502_16355.sparseMeanVec_mem_Icc_of_le_one`,
  `Papers.arxiv_2502_16355.sparseMonotoneCoordPMF`,
  `Papers.arxiv_2502_16355.sparseMonotoneProdPMF`,
  `Papers.arxiv_2502_16355.sparseMonotonePriorPMF`,
  `Papers.arxiv_2502_16355.isMonotonePMF_sparseMonotoneProdPMF`,
  `Papers.arxiv_2502_16355.isMonotonePMF_of_mem_support_sparseMonotonePriorPMF`: sparse monotone
  product prior $\mathcal{D}_{\mathrm{no}}$ with bias $\varepsilon / n^{1/4}$ on active
  coordinates.
- `Papers.arxiv_2502_16355.farSparseIdxFinset`,
  `Papers.arxiv_2502_16355.one_sub_four_div_sqrt_le_sum_farSparseIdxFinset`,
  `Papers.arxiv_2502_16355.farSparseMinDim`,
  `Papers.arxiv_2502_16355.prob_farSparseIdxFinset_ge_point99`: Chebyshev concentration showing
  `#(boolSupport ξ) ≥ √n / 2` with probability at least `1 - 4 / √n` (and `≥ 0.99` for
  `n ≥ 160000`).
- `Papers.arxiv_2502_16355.toProbDist_rademacherProdPMF_of_const_on_finset`,
  `Papers.arxiv_2502_16355.tvDistPMF_ge_sum_one_sub_pow_of_const_on_finset`,
  `Papers.arxiv_2502_16355.seventy_two_inv_mul_le_tvDistPMF_of_const_on_finset`,
  `Papers.arxiv_2502_16355.one_sub_sixteen_div_le_tvDistPMF_of_ge_on_finset`,
  `Papers.arxiv_2502_16355.isEpsFarFromUniform_sparseMonotoneProdPMF`,
  `Papers.arxiv_2502_16355.prob_isEpsFarFromUniform_sparseMonotonePriorPMF`: hypercube-string
  counting and Chebyshev distance bounds for Lemma `\label{lem:distancelemma}`.

## Source correspondence

- `uniformity-of-mon.tex`:
  `sparseMonotoneCoordPMF`, `sparseMonotoneProdPMF`, `sparseMonotonePriorPMF`,
  `farSparseIdxFinset`, `one_sub_four_div_sqrt_le_sum_farSparseIdxFinset`,
  `tvDistPMF_ge_sum_one_sub_pow_of_const_on_finset`,
  `seventy_two_inv_mul_le_tvDistPMF_of_const_on_finset`,
  `one_sub_sixteen_div_le_tvDistPMF_of_ge_on_finset`,
  `isEpsFarFromUniform_sparseMonotoneProdPMF`,
  `prob_isEpsFarFromUniform_sparseMonotonePriorPMF`.

## Formalization notes

None.
-/

public section

open ProbabilityTheory Real
open scoped BigOperators ENNReal Finset

namespace Papers.arxiv_2502_16355

/-! ### 1. Sparse Monotone Product Prior and Active-Coordinate Concentration -/

/-- Every entry of `sparseMeanVec ε ξ` lies in `[-1, 1]` whenever `0 ≤ ε ≤ √(√n)`. -/
theorem sparseMeanVec_mem_Icc {n : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hεn : ε ≤ Real.sqrt (Real.sqrt n)) (ξ : Fin n → Bool) (j : Fin n) :
    sparseMeanVec ε ξ j ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [sparseMeanVec_apply]
  split_ifs
  · have hnn : 0 ≤ ε / Real.sqrt (Real.sqrt n) := div_nonneg hε0 (Real.sqrt_nonneg _)
    exact ⟨by linarith, div_le_one_of_le₀ hεn (Real.sqrt_nonneg _)⟩
  · exact ⟨by norm_num, by norm_num⟩

/-- Every entry of `sparseMeanVec ε ξ` lies in `[-1, 1]` whenever `1 ≤ n` and `0 ≤ ε ≤ 1`. -/
theorem sparseMeanVec_mem_Icc_of_le_one {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (ξ : Fin n → Bool) (j : Fin n) :
    sparseMeanVec ε ξ j ∈ Set.Icc (-1 : ℝ) 1 :=
  sparseMeanVec_mem_Icc hε0
    (hε1.trans (Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by exact_mod_cast hn)))) ξ j

/-- Single-coordinate Rademacher `PMF Bool` with mean `sparseMeanVec ε ξ j`. -/
noncomputable def sparseMonotoneCoordPMF {n : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hεn : ε ≤ Real.sqrt (Real.sqrt n)) (ξ : Fin n → Bool) (j : Fin n) : PMF Bool :=
  rademacherBitPMF (sparseMeanVec ε ξ j) (sparseMeanVec_mem_Icc hε0 hεn ξ j)

/-- Definitional expansion of `sparseMonotoneCoordPMF`. -/
lemma sparseMonotoneCoordPMF_def {n : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hεn : ε ≤ Real.sqrt (Real.sqrt n)) (ξ : Fin n → Bool) :
    sparseMonotoneCoordPMF hε0 hεn ξ =
      fun j ↦ rademacherBitPMF (sparseMeanVec ε ξ j) (sparseMeanVec_mem_Icc hε0 hεn ξ j) := by
  rfl

/-- Coordinatewise evaluation of `sparseMonotoneCoordPMF`. -/
@[simp, grind =] lemma sparseMonotoneCoordPMF_apply {n : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hεn : ε ≤ Real.sqrt (Real.sqrt n)) (ξ : Fin n → Bool) (j : Fin n) :
    sparseMonotoneCoordPMF hε0 hεn ξ j =
      rademacherBitPMF (sparseMeanVec ε ξ j) (sparseMeanVec_mem_Icc hε0 hεn ξ j) := by
  rfl

/-- Monotone product distribution over `Fin n → Bool` with mean vector `sparseMeanVec ε ξ`. -/
noncomputable def sparseMonotoneProdPMF {n : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hεn : ε ≤ Real.sqrt (Real.sqrt n)) (ξ : Fin n → Bool) : PMF (Fin n → Bool) :=
  prodPMF (sparseMonotoneCoordPMF hε0 hεn ξ)

/-- Definitional expansion of `sparseMonotoneProdPMF`. -/
lemma sparseMonotoneProdPMF_def {n : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hεn : ε ≤ Real.sqrt (Real.sqrt n)) (ξ : Fin n → Bool) :
    sparseMonotoneProdPMF hε0 hεn ξ = prodPMF (sparseMonotoneCoordPMF hε0 hεn ξ) := by rfl

/-- Pointwise evaluation of `sparseMonotoneProdPMF`. -/
@[simp, grind =] lemma sparseMonotoneProdPMF_apply {n : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hεn : ε ≤ Real.sqrt (Real.sqrt n)) (ξ : Fin n → Bool) (x : Fin n → Bool) :
    sparseMonotoneProdPMF hε0 hεn ξ x = ∏ j : Fin n, sparseMonotoneCoordPMF hε0 hεn ξ j (x j) :=
  prodPMF_apply _ x

/-- Identification of `sparseMonotoneProdPMF` with `rademacherProdPMF`. -/
theorem sparseMonotoneProdPMF_eq_rademacherProdPMF {n : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hεn : ε ≤ Real.sqrt (Real.sqrt n)) (ξ : Fin n → Bool) :
    sparseMonotoneProdPMF hε0 hεn ξ =
      rademacherProdPMF (sparseMeanVec ε ξ) (sparseMeanVec_mem_Icc hε0 hεn ξ) := by
  rw [sparseMonotoneProdPMF_def, rademacherProdPMF_def]; rfl

/-- Prior ensemble $\mathcal{D}_{\mathrm{no}}$ over monotone product distributions on
`Fin n → Bool` generated by `sparseCoordPriorPMF n hn`. -/
noncomputable def sparseMonotonePriorPMF (n : ℕ) (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hεn : ε ≤ Real.sqrt (Real.sqrt n)) : PMF (PMF (Fin n → Bool)) :=
  (sparseCoordPriorPMF n hn).map (sparseMonotoneProdPMF hε0 hεn)

/-- Definitional expansion of `sparseMonotonePriorPMF`. -/
lemma sparseMonotonePriorPMF_def (n : ℕ) (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hεn : ε ≤ Real.sqrt (Real.sqrt n)) :
    sparseMonotonePriorPMF n hn hε0 hεn =
      (sparseCoordPriorPMF n hn).map (sparseMonotoneProdPMF hε0 hεn) := by rfl

/-- Every `sparseMonotoneProdPMF hε0 hεn ξ` is a monotone hypercube distribution. -/
theorem isMonotonePMF_sparseMonotoneProdPMF {n : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hεn : ε ≤ Real.sqrt (Real.sqrt n)) (ξ : Fin n → Bool) :
    IsMonotonePMF (sparseMonotoneProdPMF hε0 hεn ξ) := by
  rw [sparseMonotoneProdPMF_eq_rademacherProdPMF]
  refine isMonotonePMF_rademacherProdPMF _ fun j ↦ ?_
  rw [sparseMeanVec_apply]; split_ifs
  · exact div_nonneg hε0 (Real.sqrt_nonneg _)
  · exact le_rfl

/-- Every distribution in the support of `sparseMonotonePriorPMF` is monotone. -/
theorem isMonotonePMF_of_mem_support_sparseMonotonePriorPMF {n : ℕ} {hn : 1 ≤ n} {ε : ℝ}
    {hε0 : 0 ≤ ε} {hεn : ε ≤ Real.sqrt (Real.sqrt n)} {p : PMF (Fin n → Bool)}
    (hp : p ∈ (sparseMonotonePriorPMF n hn hε0 hεn).support) : IsMonotonePMF p := by
  rw [sparseMonotonePriorPMF_def, PMF.support_map] at hp
  rcases hp with ⟨ξ, _, rfl⟩; exact isMonotonePMF_sparseMonotoneProdPMF hε0 hεn ξ

/-- Subset of sparse profiles `ξ : Fin n → Bool` with at least `√n / 2` active coordinates. -/
noncomputable def farSparseIdxFinset (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun ξ ↦ Real.sqrt n / 2 ≤ (#(BooleanFunction.boolSupport ξ) : ℝ))

/-- Definitional expansion of `farSparseIdxFinset`. -/
lemma farSparseIdxFinset_def (n : ℕ) :
    farSparseIdxFinset n =
      Finset.univ.filter (fun ξ ↦ Real.sqrt n / 2 ≤ (#(BooleanFunction.boolSupport ξ) : ℝ)) := by
  rfl

/-- Membership characterization for `farSparseIdxFinset`. -/
@[simp, grind =] lemma mem_farSparseIdxFinset_iff {n : ℕ} {ξ : Fin n → Bool} :
    ξ ∈ farSparseIdxFinset n ↔ Real.sqrt n / 2 ≤ (#(BooleanFunction.boolSupport ξ) : ℝ) := by
  simp [farSparseIdxFinset_def]

private lemma sum_prodPMF_centered_indicator_sq_eq {n : ℕ} (P : Fin n → PMF Bool)
    (S : Finset (Fin n)) :
    (∑ x : Fin n → Bool, (prodPMF P).toProbDist x *
      (∑ i ∈ S, ((if x i then (1 : ℝ) else 0) - (P i).toProbDist true)) ^ 2) =
      ∑ i ∈ S, (P i).toProbDist true * (1 - (P i).toProbDist true) := by
  let g : Fin n → Bool → ℝ := fun i b ↦ (if b then 1 else 0) - (P i).toProbDist true
  have hg_mean (i : Fin n) : ∑ b : Bool, (P i).toProbDist b * g i b = 0 := by
    have h1 := (P i).isProbDist_toProbDist.sum_eq_one
    rw [Fintype.sum_bool] at h1 ⊢; dsimp only [g]
    rw [show (if true then (1 : ℝ) else 0) = 1 from rfl,
      show (if false then (1 : ℝ) else 0) = 0 from rfl]
    rw [show (P i).toProbDist false = 1 - (P i).toProbDist true by linarith]; ring
  have hg_sq (i : Fin n) :
      ∑ b : Bool, (P i).toProbDist b * g i b ^ 2 =
        (P i).toProbDist true * (1 - (P i).toProbDist true) := by
    have h1 := (P i).isProbDist_toProbDist.sum_eq_one
    rw [Fintype.sum_bool] at h1 ⊢; dsimp only [g]
    rw [show (if true then (1 : ℝ) else 0) = 1 from rfl,
      show (if false then (1 : ℝ) else 0) = 0 from rfl]
    rw [show (P i).toProbDist false = 1 - (P i).toProbDist true by linarith]; ring
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    let F : Fin n → Bool → ℝ := fun i b ↦ (P i).toProbDist b
    let Yo : OtherTypes (fun _ : Fin n ↦ Bool) a → ℝ := fun xo ↦
      ∑ j : {j : Fin n // j ≠ a}, if j.1 ∈ S then g j.1 (xo j) else 0
    have hY (b : Bool) (xo : OtherTypes (fun _ : Fin n ↦ Bool) a) :
        (∑ i ∈ S, g i (extendProfile a b xo i)) = Yo xo := by
      rw [← Finset.univ_inter S, ← Finset.sum_ite_mem,
        ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ a), ite_eq_right ha, add_zero,
        Finset.sum_subtype (Finset.univ.erase a) (p := fun j ↦ j ≠ a) (fun _ ↦ by simp)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [extendProfile_ne j.2]
    have hF_eq : (fun i ↦ (P i).toProbDist) = F := rfl
    have hcross : (∑ x : Fin n → Bool, (prodPMF P).toProbDist x *
        (g a (x a) * ∑ i ∈ S, g i (x i))) = 0 := by
      rw [toProbDist_prodPMF, hF_eq, sum_typeProfile_eq_sum_otherTypes a]
      have ht (b : Bool) (xo : OtherTypes (fun _ : Fin n ↦ Bool) a) :
          prodTypeDist F (extendProfile a b xo) *
            (g a (extendProfile a b xo a) * ∑ i ∈ S, g i (extendProfile a b xo i)) =
            (F a b * g a b) * (otherTypeDist F a xo * Yo xo) := by
        rw [prodTypeDist_extendProfile, extendProfile_self, hY b xo]; ring
      have hs1 : (∑ b : Bool, ∑ xo : OtherTypes (fun _ : Fin n ↦ Bool) a,
          prodTypeDist F (extendProfile a b xo) *
            (g a (extendProfile a b xo a) * ∑ i ∈ S, g i (extendProfile a b xo i))) =
          ∑ b : Bool, (F a b * g a b) * ∑ xo, otherTypeDist F a xo * Yo xo :=
        Finset.sum_congr rfl fun b _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun xo _ ↦ ht b xo
      have hfa : (∑ b : Bool, F a b * g a b) = 0 := hg_mean a
      rw [hs1, ← Finset.sum_mul, hfa, zero_mul]
    have hsq_a : (∑ x : Fin n → Bool, (prodPMF P).toProbDist x * g a (x a) ^ 2) =
        (P a).toProbDist true * (1 - (P a).toProbDist true) := by
      rw [toProbDist_prodPMF, hF_eq, sum_typeProfile_eq_sum_otherTypes a]
      have ht (b : Bool) (xo : OtherTypes (fun _ : Fin n ↦ Bool) a) :
          prodTypeDist F (extendProfile a b xo) * g a (extendProfile a b xo a) ^ 2 =
            (F a b * g a b ^ 2) * otherTypeDist F a xo := by
        rw [prodTypeDist_extendProfile, extendProfile_self]; ring
      have hs1 : (∑ b : Bool, ∑ xo : OtherTypes (fun _ : Fin n ↦ Bool) a,
          prodTypeDist F (extendProfile a b xo) * g a (extendProfile a b xo a) ^ 2) =
          ∑ b : Bool, (F a b * g a b ^ 2) * ∑ xo, otherTypeDist F a xo :=
        Finset.sum_congr rfl fun b _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun xo _ ↦ ht b xo
      rw [hs1, ← hF_eq, sum_otherTypeDist (fun i ↦ (P i).isProbDist_toProbDist) a]
      simp_rw [mul_one]; exact hg_sq a
    have hpt (x : Fin n → Bool) :
        (prodPMF P).toProbDist x * (∑ i ∈ insert a S, g i (x i)) ^ 2 =
          (prodPMF P).toProbDist x * g a (x a) ^ 2 +
            2 * ((prodPMF P).toProbDist x * (g a (x a) * ∑ i ∈ S, g i (x i))) +
            (prodPMF P).toProbDist x * (∑ i ∈ S, g i (x i)) ^ 2 := by
      rw [Finset.sum_insert ha]; ring
    rw [Finset.sum_congr rfl fun x _ ↦ hpt x, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsq_a, hcross, ih, Finset.sum_insert ha]; ring

/-- Chebyshev concentration for active coordinates under `sparseCoordPriorPMF n hn`: with
probability at least `1 - 4 / √n`, at least `√n / 2` coordinates are active. -/
theorem one_sub_four_div_sqrt_le_sum_farSparseIdxFinset (n : ℕ) (hn : 1 ≤ n) :
    1 - 4 / Real.sqrt n ≤
      ∑ ξ ∈ farSparseIdxFinset n, (sparseCoordPriorPMF n hn).toProbDist ξ := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hvar := sum_prodPMF_centered_indicator_sq_eq (fun _ : Fin n ↦ sparseBitPMF n hn)
    Finset.univ
  have hvar_le : (∑ ξ : Fin n → Bool, (sparseCoordPriorPMF n hn).toProbDist ξ *
      ((#(BooleanFunction.boolSupport ξ) : ℝ) - Real.sqrt n) ^ 2) ≤ Real.sqrt n := by
    have hs (ξ : Fin n → Bool) :
        (∑ i ∈ Finset.univ, ((if ξ i then (1 : ℝ) else 0) -
          (sparseBitPMF n hn).toProbDist true)) =
          (#(BooleanFunction.boolSupport ξ) : ℝ) - Real.sqrt n := by
      simp_rw [toProbDist_sparseBitPMF_true, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm : (n : ℝ) * (1 / Real.sqrt n) = Real.sqrt n := by
        rw [mul_one_div, div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hn_pos.le]
      rw [hm, BooleanFunction.boolSupport_def, Finset.card_filter, Nat.cast_sum]
      exact congrArg (· - Real.sqrt n) (Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> norm_num)
    simp_rw [hs, ← sparseCoordPriorPMF_def] at hvar; rw [hvar]
    calc
      (∑ _ : Fin n, (sparseBitPMF n hn).toProbDist true *
          (1 - (sparseBitPMF n hn).toProbDist true))
          ≤ ∑ _ : Fin n, (1 / Real.sqrt n) := Finset.sum_le_sum fun _ _ ↦ by
            rw [toProbDist_sparseBitPMF_true]
            have hle1 : 1 / Real.sqrt n ≤ 1 :=
              div_le_one_of_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hn)) hsqrt_pos.le
            nlinarith [show (0 : ℝ) ≤ 1 / Real.sqrt n by positivity]
      _ = Real.sqrt n := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
              div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hn_pos.le]
  have hcheb : (∑ ξ ∈ (farSparseIdxFinset n)ᶜ, (sparseCoordPriorPMF n hn).toProbDist ξ) *
      (Real.sqrt n / 2) ^ 2 ≤ Real.sqrt n := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun ξ hξ ↦ ?_).trans
      ((Finset.sum_le_univ_sum_of_nonneg fun ξ ↦
        mul_nonneg ((sparseCoordPriorPMF n hn).toProbDist_nonneg ξ) (sq_nonneg _)).trans hvar_le)
    simp only [Finset.mem_compl, mem_farSparseIdxFinset_iff, not_le] at hξ
    have hdiff : Real.sqrt n / 2 ≤ Real.sqrt n - #(BooleanFunction.boolSupport ξ) := by linarith
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by positivity) hdiff 2).trans_eq (by ring))
      ((sparseCoordPriorPMF n hn).toProbDist_nonneg ξ)
  have hbad : (∑ ξ ∈ (farSparseIdxFinset n)ᶜ, (sparseCoordPriorPMF n hn).toProbDist ξ) ≤
      4 / Real.sqrt n := by
    rw [le_div_iff₀ hsqrt_pos]
    have hsq : (Real.sqrt n / 2) ^ 2 = (n : ℝ) / 4 := by
      rw [div_pow, Real.sq_sqrt hn_pos.le]; norm_num
    rw [hsq] at hcheb; nlinarith
  have hc := Finset.sum_add_sum_compl (farSparseIdxFinset n) (sparseCoordPriorPMF n hn).toProbDist
  rw [(sparseCoordPriorPMF n hn).isProbDist_toProbDist.sum_eq_one] at hc; linarith

/-- Explicit dimension threshold `160000 = 400^2` above which `farSparseIdxFinset n` holds with
probability at least `0.99`. -/
def farSparseMinDim : ℕ := 160000

/-- Definitional expansion of `farSparseMinDim`. -/
lemma farSparseMinDim_def : farSparseMinDim = 160000 := by rfl

/-- For all `n ≥ 160000`, `farSparseIdxFinset n` has probability at least `0.99`. -/
theorem prob_farSparseIdxFinset_ge_point99 {n : ℕ} (hn : farSparseMinDim ≤ n)
    (hn1 : 1 ≤ n := (by decide : 1 ≤ farSparseMinDim).trans hn) :
    (0.99 : ℝ) ≤ ∑ ξ ∈ farSparseIdxFinset n, (sparseCoordPriorPMF n hn1).toProbDist ξ := by
  have h400 : (400 : ℝ) ≤ Real.sqrt n := by
    refine Real.le_sqrt_of_sq_le ?_
    have hn' : (160000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (farSparseMinDim_def ▸ hn)
    linarith [show (400 : ℝ) ^ 2 = 160000 by norm_num]
  have hdiv : 4 / Real.sqrt n ≤ 0.01 := by rw [div_le_iff₀ (by positivity)]; linarith
  linarith [one_sub_four_div_sqrt_le_sum_farSparseIdxFinset n hn1]

/-! ### 2. Distance Lemma: Hypercube Counting and Chebyshev Bounds -/

private def finsetRadSum {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∑ i ∈ S, SignCube.vertex x i

private lemma finsetRadSum_eq {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    finsetRadSum S x = 2 * (#(S ∩ BooleanFunction.boolSupport x) : ℝ) - (#S : ℝ) := by
  have hpt (i : Fin n) : SignCube.vertex x i = (if x i = true then (2 : ℝ) else 0) - 1 := by
    rw [SignCube.vertex_apply]; cases x i <;> norm_num
  have hfl : S.filter (fun i ↦ x i = true) = S ∩ BooleanFunction.boolSupport x := by
    ext i; simp [BooleanFunction.mem_boolSupport_iff]
  simp_rw [finsetRadSum, hpt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1; rw [← hfl, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> norm_num

private lemma sum_finsetRadSum_moments {n : ℕ} (S : Finset (Fin n)) :
    (∑ x : Fin n → Bool, finsetRadSum S x ^ 2 = (#S : ℝ) * (2 : ℝ) ^ n) ∧
      (∑ x : Fin n → Bool, finsetRadSum S x ^ 4 =
        (3 * (#S : ℝ) ^ 2 - 2 * (#S : ℝ)) * (2 : ℝ) ^ n) := by
  have hcard : (∑ _ : Fin n → Bool, (1 : ℝ)) = (2 : ℝ) ^ n := by
    rw [Finset.sum_const, Finset.card_univ, BooleanFunction.card_boolCube]; simp
  induction S using Finset.induction_on with
  | empty => simp [finsetRadSum]
  | @insert a S ha ih =>
    have hs (x : Fin n → Bool) :
        finsetRadSum (insert a S) x =
          SignCube.vertex x a + finsetRadSum S x := Finset.sum_insert ha
    have hodd (k : ℕ) : (∑ x : Fin n → Bool, SignCube.vertex x a * finsetRadSum S x ^ k) = 0 := by
      have hflip (x : Fin n → Bool) :
          SignCube.vertex (BooleanFunction.flipCoordEquiv a x) a *
            finsetRadSum S (BooleanFunction.flipCoordEquiv a x) ^ k =
            -(SignCube.vertex x a * finsetRadSum S x ^ k) := by
        have hv :
            SignCube.vertex (BooleanFunction.flipCoordEquiv a x) a = -SignCube.vertex x a := by
          rw [SignCube.vertex_apply, SignCube.vertex_apply, BooleanFunction.flipCoordEquiv_apply,
            BooleanFunction.flipCoord_same]; cases x a <;> norm_num
        have hr : finsetRadSum S (BooleanFunction.flipCoordEquiv a x) = finsetRadSum S x :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [SignCube.vertex_apply, SignCube.vertex_apply,
              BooleanFunction.flipCoordEquiv_apply,
              BooleanFunction.flipCoord_of_ne x (fun h : i = a ↦ ha (h ▸ hi))]
        rw [hv, hr]; ring
      have heq := (BooleanFunction.flipCoordEquiv a).sum_comp
        (fun x ↦ SignCube.vertex x a * finsetRadSum S x ^ k)
      simp_rw [hflip, Finset.sum_neg_distrib] at heq; linarith
    refine ⟨?_, ?_⟩
    · have hexp (x : Fin n → Bool) : finsetRadSum (insert a S) x ^ 2 =
          finsetRadSum S x ^ 2 + 2 * (SignCube.vertex x a * finsetRadSum S x ^ 1) + 1 := by
        rw [hs x, SignCube.vertex_apply]; cases x a <;> simp <;> ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hodd 1, ih.1, hcard,
        Finset.card_insert_of_notMem ha]; push_cast; ring
    · have hexp (x : Fin n → Bool) : finsetRadSum (insert a S) x ^ 4 =
          finsetRadSum S x ^ 4 + 4 * (SignCube.vertex x a * finsetRadSum S x ^ 3) +
            6 * finsetRadSum S x ^ 2 + 4 * (SignCube.vertex x a * finsetRadSum S x ^ 1) + 1 := by
        rw [hs x, SignCube.vertex_apply]; cases x a <;> simp <;> ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hodd 1, hodd 3, ih.1, ih.2, hcard,
        Finset.card_insert_of_notMem ha]; push_cast; ring

private lemma one_div_24_le_card_inter_lowerTail {n : ℕ} (S : Finset (Fin n)) (hS : 1 ≤ #S) :
    (2 : ℝ) ^ n / 24 ≤ (#(Finset.univ.filter (fun x : Fin n → Bool ↦
      Real.sqrt ((#S : ℝ) / 2) ≤
        (#S : ℝ) - 2 * (#(S ∩ BooleanFunction.boolSupport x) : ℝ))) : ℝ) := by
  let A := Finset.univ.filter (fun x : Fin n → Bool ↦ (#S : ℝ) / 2 ≤ finsetRadSum S x ^ 2)
  let Apos := Finset.univ.filter (fun x : Fin n → Bool ↦
    Real.sqrt ((#S : ℝ) / 2) ≤ finsetRadSum S x)
  let Aneg := Finset.univ.filter (fun x : Fin n → Bool ↦
    finsetRadSum S x ≤ -Real.sqrt ((#S : ℝ) / 2))
  have hS_pos : (0 : ℝ) < #S := by exact_mod_cast hS
  have hmom := sum_finsetRadSum_moments S
  have hAc : ∑ x ∈ Aᶜ, finsetRadSum S x ^ 2 ≤ ((#S : ℝ) / 2) * (2 : ℝ) ^ n := by
    refine (Finset.sum_le_sum (g := fun _ ↦ (#S : ℝ) / 2) fun x hx ↦ ?_).trans ?_
    · simp only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
      exact hx.le
    · rw [Finset.sum_const, nsmul_eq_mul]
      have hc : (#Aᶜ : ℝ) ≤ (2 : ℝ) ^ n := by
        exact_mod_cast (Finset.card_le_univ Aᶜ).trans_eq (BooleanFunction.card_boolCube n)
      nlinarith [show 0 ≤ (#S : ℝ) / 2 by positivity]
  have hAsum : ((#S : ℝ) / 2) * (2 : ℝ) ^ n ≤ ∑ x ∈ A, finsetRadSum S x ^ 2 := by
    linarith [Finset.sum_add_sum_compl A (fun x ↦ finsetRadSum S x ^ 2), hmom.1]
  have hA4 : ∑ x ∈ A, (finsetRadSum S x ^ 2) ^ 2 ≤ 3 * (#S : ℝ) ^ 2 * (2 : ℝ) ^ n :=
    ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq
      ((Finset.sum_congr rfl fun _ _ ↦ by ring).trans hmom.2)).trans
      (by nlinarith [show 0 < (2 : ℝ) ^ n by positivity])
  have hAcard : (2 : ℝ) ^ n / 12 ≤ (#A : ℝ) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ ↦ (1 : ℝ)) (fun x ↦ finsetRadSum S x ^ 2)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsq := (pow_le_pow_left₀ (by positivity) hAsum 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_left hA4 (Nat.cast_nonneg _)))
    nlinarith [show 0 < (#S : ℝ) ^ 2 * (2 : ℝ) ^ n by positivity]
  have hsub : A ⊆ Apos ∪ Aneg := fun x hx ↦ by
    simp only [A, Apos, Aneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx ⊢
    rcases le_abs.mp ((Real.sqrt_le_sqrt hx).trans_eq (Real.sqrt_sq_eq_abs _)) with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  let negE : (Fin n → Bool) ≃ (Fin n → Bool) :=
    ⟨fun x i ↦ !(x i), fun x i ↦ !(x i),
      fun x ↦ funext fun i ↦ Bool.not_not (x i), fun x ↦ funext fun i ↦ Bool.not_not (x i)⟩
  have hneg_sum (x : Fin n → Bool) : finsetRadSum S (negE x) = -finsetRadSum S x := by
    simp only [finsetRadSum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [SignCube.vertex_apply, SignCube.vertex_apply]; change (if !(x i) then _ else _) = _
    cases x i <;> norm_num
  have himg_neg : Aneg.image negE = Apos := by
    ext x; simp only [Apos, Aneg, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨w, hw, hwx⟩ ↦ by rw [← hwx, hneg_sum]; linarith,
      fun hx ↦ ⟨negE x, by rw [hneg_sum]; linarith, negE.left_inv x⟩⟩
  have hcard_eq : #Apos = #Aneg := by
    rw [← himg_neg, Finset.card_image_of_injective _ negE.injective]
  have hle2 : (#A : ℝ) ≤ 2 * (#Aneg : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  have hAneg_eq : Aneg = Finset.univ.filter (fun x : Fin n → Bool ↦
      Real.sqrt ((#S : ℝ) / 2) ≤ (#S : ℝ) - 2 * (#(S ∩ BooleanFunction.boolSupport x) : ℝ)) := by
    ext x; simp only [Aneg, Finset.mem_filter, Finset.mem_univ, true_and, finsetRadSum_eq]
    constructor <;> intro h <;> linarith
  rw [← hAneg_eq]; linarith

/-- Exact point-mass formula for a Rademacher product distribution with constant bias `β` on `S`
and `0` outside `S`. -/
theorem toProbDist_rademacherProdPMF_of_const_on_finset {n : ℕ} (S : Finset (Fin n)) {β : ℝ}
    {μ : Fin n → ℝ} (hμ : ∀ i, μ i ∈ Set.Icc (-1 : ℝ) 1)
    (hS : ∀ i, μ i = if i ∈ S then β else 0) (x : Fin n → Bool) :
    (rademacherProdPMF μ hμ).toProbDist x =
      (1 / (2 : ℝ) ^ n) *
        ((1 + β) ^ #(S ∩ BooleanFunction.boolSupport x) *
          (1 - β) ^ (#S - #(S ∩ BooleanFunction.boolSupport x))) := by
  classical
  rw [toProbDist_rademacherProdPMF, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
  have hfl : Finset.univ.filter (· ∈ S) = S := by ext i; simp
  have hS_le : #S ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have hcompl : #(Finset.univ.filter (· ∉ S)) = n - #S := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hfl]
  have hout : (∏ i ∈ Finset.univ.filter (· ∉ S), (1 + SignCube.vertex x i * μ i) / 2) =
      (1 / 2 : ℝ) ^ (n - #S) := by
    rw [← hcompl, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [hS i, ite_eq_right hi]; norm_num
  rw [hfl, hout, ← Finset.prod_filter_mul_prod_filter_not S (· ∈ BooleanFunction.boolSupport x)]
  have h1 : S.filter (· ∈ BooleanFunction.boolSupport x) = S ∩ BooleanFunction.boolSupport x := by
    ext i; simp
  have h2 : #(S.filter (· ∉ BooleanFunction.boolSupport x)) =
      #S - #(S ∩ BooleanFunction.boolSupport x) := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), h1]
  have hp1 : (∏ i ∈ S.filter (· ∈ BooleanFunction.boolSupport x),
      (1 + SignCube.vertex x i * μ i) / 2) =
      ((1 + β) / 2) ^ #(S ∩ BooleanFunction.boolSupport x) := by
    rw [h1, ← Finset.prod_const]; refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_inter, BooleanFunction.mem_boolSupport_iff] at hi
    simp [SignCube.vertex_apply, hi.1, hi.2, hS i]
  have hp2 : (∏ i ∈ S.filter (· ∉ BooleanFunction.boolSupport x),
      (1 + SignCube.vertex x i * μ i) / 2) =
      ((1 - β) / 2) ^ (#S - #(S ∩ BooleanFunction.boolSupport x)) := by
    rw [← h2, ← Finset.prod_const]; refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_filter, BooleanFunction.mem_boolSupport_iff, Bool.not_eq_true] at hi
    simp [SignCube.vertex_apply, hi.1, hi.2, hS i]; ring
  rw [hp1, hp2, div_pow, div_pow, one_div_pow]
  have ht_le : #(S ∩ BooleanFunction.boolSupport x) ≤ #S :=
    Finset.card_le_card Finset.inter_subset_left
  have hpow2 : (2 : ℝ) ^ #(S ∩ BooleanFunction.boolSupport x) *
      (2 : ℝ) ^ (#S - #(S ∩ BooleanFunction.boolSupport x)) * (2 : ℝ) ^ (n - #S) =
      (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le ht_le, ← pow_add, Nat.add_sub_of_le hS_le]
  rw [div_mul_div_comm, div_mul_div_comm, hpow2]; ring

/-- Hypercube-string counting inequality lower-bounding total variation distance from uniform
by the sum of `1 - (1 - β) ^ (#S - 2 * t(x))` over bottom-half configurations `2 * t(x) ≤ #S`. -/
theorem tvDistPMF_ge_sum_one_sub_pow_of_const_on_finset {n : ℕ} (S : Finset (Fin n)) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {μ : Fin n → ℝ} (hμ : ∀ i, μ i ∈ Set.Icc (-1 : ℝ) 1)
    (hS : ∀ i, μ i = if i ∈ S then β else 0) :
    (1 / (2 : ℝ) ^ n) *
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦
          2 * #(S ∩ BooleanFunction.boolSupport x) ≤ #S),
          (1 - (1 - β) ^ (#S - 2 * #(S ∩ BooleanFunction.boolSupport x))) ≤
      tvDistPMF (rademacherProdPMF μ hμ) (uniformCubePMF n) := by
  let B := Finset.univ.filter (fun x : Fin n → Bool ↦
    2 * #(S ∩ BooleanFunction.boolSupport x) ≤ #S)
  rw [Finset.mul_sum]
  calc
    ∑ x ∈ B, (1 / (2 : ℝ) ^ n) *
        (1 - (1 - β) ^ (#S - 2 * #(S ∩ BooleanFunction.boolSupport x)))
        ≤ ∑ x ∈ B,
          ((uniformCubePMF n).toProbDist x - (rademacherProdPMF μ hμ).toProbDist x) := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hx_le : 2 * #(S ∩ BooleanFunction.boolSupport x) ≤ #S := (Finset.mem_filter.mp hx).2
      let t := #(S ∩ BooleanFunction.boolSupport x)
      have hsplit_exp : #S - t = t + (#S - 2 * t) := by omega
      have hpow_le : (1 + β) ^ t * (1 - β) ^ (#S - t) ≤ (1 - β) ^ (#S - 2 * t) := by
        rw [hsplit_exp, pow_add, ← mul_assoc, ← mul_pow,
          show (1 + β) * (1 - β) = 1 - β ^ 2 by ring]
        exact mul_le_of_le_one_left (pow_nonneg (by linarith) _)
          (pow_le_one₀ (by nlinarith) (by nlinarith))
      rw [toProbDist_uniformCubePMF, toProbDist_rademacherProdPMF_of_const_on_finset S hμ hS x]
      have hmul := mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ 1 / (2 : ℝ) ^ n)
      linarith
    _ ≤ tvDistPMF (rademacherProdPMF μ hμ) (uniformCubePMF n) := by
      have hv := sum_sub_le_tvDistPMF (uniformCubePMF n) (rademacherProdPMF μ hμ) B
      rwa [tvDistPMF_comm] at hv

private lemma div_one_add_le_one_sub_pow {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (d : ℕ) :
    ((d : ℝ) * s) / (1 + (d : ℝ) * s) ≤ 1 - (1 - s) ^ d := by
  have h1 : (1 - s) ^ d * (1 + (d : ℝ) * s) ≤ 1 := by
    induction d with
    | zero => simp
    | succ d ih =>
      have hstep : (1 - s) * (1 + ((d + 1 : ℕ) : ℝ) * s) ≤ 1 + (d : ℝ) * s := by
        push_cast; nlinarith [sq_nonneg s]
      exact (by ring : (1 - s) ^ (d + 1) * (1 + ((d + 1 : ℕ) : ℝ) * s) =
        (1 - s) ^ d * ((1 - s) * (1 + ((d + 1 : ℕ) : ℝ) * s))).trans_le
        ((mul_le_mul_of_nonneg_left hstep (pow_nonneg (by linarith) d)).trans ih)
  have hpos : 0 < 1 + (d : ℝ) * s := by positivity
  have hle : (1 - s) ^ d ≤ 1 / (1 + (d : ℝ) * s) := (le_div_iff₀ hpos).mpr h1
  have heq : 1 - 1 / (1 + (d : ℝ) * s) = ((d : ℝ) * s) / (1 + (d : ℝ) * s) := by
    field_simp [hpos.ne']; ring
  linarith

/-- Small-bias hypercube counting distance bound: if `#S ≥ √n / 2`, `0 ≤ β ≤ 1`, and
`β * √(√n) ≤ 1`, then
`(1 / 72) * (β * √(√n)) ≤ tvDistPMF (rademacherProdPMF μ hμ) (uniformCubePMF n)`. -/
theorem seventy_two_inv_mul_le_tvDistPMF_of_const_on_finset {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (Fin n)) (hS_card : Real.sqrt n / 2 ≤ (#S : ℝ)) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (hβn : β * Real.sqrt (Real.sqrt n) ≤ 1) {μ : Fin n → ℝ}
    (hμ : ∀ i, μ i ∈ Set.Icc (-1 : ℝ) 1) (hS : ∀ i, μ i = if i ∈ S then β else 0) :
    (1 / 72 : ℝ) * (β * Real.sqrt (Real.sqrt n)) ≤
      tvDistPMF (rademacherProdPMF μ hμ) (uniformCubePMF n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hS1 : 1 ≤ #S := by
    have hSp : 0 < (#S : ℝ) := lt_of_lt_of_le (by positivity) hS_card
    have : #S ≠ 0 := fun h0 ↦ by simp [h0] at hSp
    omega
  let B := Finset.univ.filter (fun x : Fin n → Bool ↦
    2 * #(S ∩ BooleanFunction.boolSupport x) ≤ #S)
  let E := Finset.univ.filter (fun x : Fin n → Bool ↦
    Real.sqrt ((#S : ℝ) / 2) ≤ (#S : ℝ) - 2 * (#(S ∩ BooleanFunction.boolSupport x) : ℝ))
  have hEB : E ⊆ B := fun x hx ↦ by
    simp only [E, B, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact_mod_cast (by linarith [Real.sqrt_nonneg ((#S : ℝ) / 2)] :
      2 * (#(S ∩ BooleanFunction.boolSupport x) : ℝ) ≤ (#S : ℝ))
  have hsqrt4_lb : Real.sqrt (Real.sqrt n) / 2 ≤ Real.sqrt ((#S : ℝ) / 2) :=
    Real.le_sqrt_of_sq_le (by rw [div_pow, Real.sq_sqrt hsqrt_pos.le]; linarith)
  have hE_term : ∀ x ∈ E, (1 / 3 : ℝ) * (β * Real.sqrt (Real.sqrt n)) ≤
      1 - (1 - β) ^ (#S - 2 * #(S ∩ BooleanFunction.boolSupport x)) := fun x hx ↦ by
    have hxB : 2 * #(S ∩ BooleanFunction.boolSupport x) ≤ #S := (Finset.mem_filter.mp (hEB hx)).2
    have hxE := (Finset.mem_filter.mp hx).2
    let d := #S - 2 * #(S ∩ BooleanFunction.boolSupport x)
    have hd_real : (d : ℝ) = (#S : ℝ) - 2 * (#(S ∩ BooleanFunction.boolSupport x) : ℝ) := by
      dsimp [d]; rw [Nat.cast_sub hxB, Nat.cast_mul, Nat.cast_ofNat]
    have hd_ge : Real.sqrt (Real.sqrt n) / 2 ≤ (d : ℝ) := hsqrt4_lb.trans (hd_real ▸ hxE)
    have hprod : (β * Real.sqrt (Real.sqrt n)) / 2 ≤ (d : ℝ) * β := by
      have := mul_le_mul_of_nonneg_right hd_ge hβ0; linarith
    have hfrac : ((β * Real.sqrt (Real.sqrt n)) / 2) / (1 + (β * Real.sqrt (Real.sqrt n)) / 2) ≤
        ((d : ℝ) * β) / (1 + (d : ℝ) * β) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hthird : (1 / 3 : ℝ) * (β * Real.sqrt (Real.sqrt n)) ≤
        ((β * Real.sqrt (Real.sqrt n)) / 2) / (1 + (β * Real.sqrt (Real.sqrt n)) / 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [show 0 ≤ β * Real.sqrt (Real.sqrt n) by positivity]
    exact hthird.trans (hfrac.trans (div_one_add_le_one_sub_pow hβ0 hβ1 d))
  have hsum_E : (1 / 72 : ℝ) * (β * Real.sqrt (Real.sqrt n)) ≤
      (1 / (2 : ℝ) ^ n) * ∑ x ∈ E,
        (1 - (1 - β) ^ (#S - 2 * #(S ∩ BooleanFunction.boolSupport x))) := by
    have h1 := Finset.sum_le_sum hE_term; rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hhm := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right
        (one_div_24_le_card_inter_lowerTail S hS1) (by positivity)).trans h1)
      (by positivity : 0 ≤ 1 / (2 : ℝ) ^ n)
    refine le_trans ?_ hhm
    have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h2ne]; ring_nf; linarith
  exact hsum_E.trans ((mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg hEB fun _ _ _ ↦
      sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith)))
    (by positivity)).trans (tvDistPMF_ge_sum_one_sub_pow_of_const_on_finset S hβ0 hβ1 hμ hS))

/-- Large-bias Chebyshev distance bound: whenever `#S ≥ √n / 2`, `0 < β`, and `β ≤ μ i` on `S`,
`1 - 16 / (β^2 * √n) ≤ tvDistPMF (rademacherProdPMF μ hμ) (uniformCubePMF n)`. -/
theorem one_sub_sixteen_div_le_tvDistPMF_of_ge_on_finset {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (Fin n)) (hS_card : Real.sqrt n / 2 ≤ (#S : ℝ)) {β : ℝ} (hβ : 0 < β)
    {μ : Fin n → ℝ} (hμ : ∀ i, μ i ∈ Set.Icc (-1 : ℝ) 1) (hS : ∀ i ∈ S, β ≤ μ i) :
    1 - 16 / (β ^ 2 * Real.sqrt n) ≤
      tvDistPMF (rademacherProdPMF μ hμ) (uniformCubePMF n) := by
  classical
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hS_pos : 0 < (#S : ℝ) := lt_of_lt_of_le (by positivity) hS_card
  let p := rademacherProdPMF μ hμ
  let t : (Fin n → Bool) → ℝ := fun x ↦ (#(S ∩ BooleanFunction.boolSupport x) : ℝ)
  have ht_sum (x : Fin n → Bool) : t x = ∑ i ∈ S, (if x i then (1 : ℝ) else 0) := by
    dsimp [t]
    have hfl : S.filter (fun i ↦ x i) = S ∩ BooleanFunction.boolSupport x := by
      ext i; simp [BooleanFunction.mem_boolSupport_iff]
    rw [← hfl, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> norm_num
  let U := Finset.univ.filter (fun x : Fin n → Bool ↦ (#S : ℝ) / 2 + (#S : ℝ) * β / 4 ≤ t x)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hvar_u := sum_prodPMF_centered_indicator_sq_eq
    (fun _ : Fin n ↦ rademacherBitPMF 0 h0_mem) S
  have hvar_p := sum_prodPMF_centered_indicator_sq_eq
    (fun i : Fin n ↦ rademacherBitPMF (μ i) (hμ i)) S
  let d := 4 / ((#S : ℝ) * β ^ 2)
  have hunif_U : ∑ x ∈ U, (uniformCubePMF n).toProbDist x ≤ d := by
    have h0_eq : prodPMF (fun _ : Fin n ↦ rademacherBitPMF 0 h0_mem) = uniformCubePMF n := by
      rw [← rademacherProdPMF_def (fun _ : Fin n ↦ (0 : ℝ)) (fun _ ↦ h0_mem),
        rademacherProdPMF_zero]
    have hs (x : Fin n → Bool) :
        (∑ i ∈ S, ((if x i then (1 : ℝ) else 0) -
          (rademacherBitPMF 0 h0_mem).toProbDist true)) = t x - (#S : ℝ) / 2 := by
      simp_rw [toProbDist_rademacherBitPMF_true, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ht_sum x]; ring
    simp_rw [h0_eq, hs, toProbDist_rademacherBitPMF_true] at hvar_u
    have hvar_le : (∑ x : Fin n → Bool, (uniformCubePMF n).toProbDist x *
        (t x - (#S : ℝ) / 2) ^ 2) ≤ (#S : ℝ) / 4 := by
      rw [hvar_u]; simp [Finset.sum_const, nsmul_eq_mul]; ring_nf; linarith
    have hcheb : (∑ x ∈ U, (uniformCubePMF n).toProbDist x) * ((#S : ℝ) * β / 4) ^ 2 ≤
        (#S : ℝ) / 4 := by
      rw [Finset.sum_mul]
      refine (Finset.sum_le_sum fun x hx ↦ ?_).trans
        ((Finset.sum_le_univ_sum_of_nonneg fun x ↦
          mul_nonneg ((uniformCubePMF n).toProbDist_nonneg x) (sq_nonneg _)).trans hvar_le)
      have hdiff : (#S : ℝ) * β / 4 ≤ t x - (#S : ℝ) / 2 := by
        linarith [(Finset.mem_filter.mp hx).2]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiff 2)
        ((uniformCubePMF n).toProbDist_nonneg x)
    dsimp [d]; rw [le_div_iff₀ (by positivity)]
    have hsq : ((#S : ℝ) * β / 4) ^ 2 = (#S : ℝ) * ((#S : ℝ) * β ^ 2) / 16 := by ring
    rw [hsq] at hcheb
    have hmul : (#S : ℝ) * ((∑ x ∈ U, (uniformCubePMF n).toProbDist x) * ((#S : ℝ) * β ^ 2)) ≤
        (#S : ℝ) * 4 := by
      have hring : (#S : ℝ) * ((∑ x ∈ U, (uniformCubePMF n).toProbDist x) * ((#S : ℝ) * β ^ 2)) =
          16 * ((∑ x ∈ U, (uniformCubePMF n).toProbDist x) *
            ((#S : ℝ) * ((#S : ℝ) * β ^ 2) / 16)) := by ring
      linarith
    exact le_of_mul_le_mul_left hmul hS_pos
  have hp_Uc : ∑ x ∈ Uᶜ, p.toProbDist x ≤ d := by
    let mp : ℝ := ∑ i ∈ S, (1 + μ i) / 2
    have hmp_ge : (#S : ℝ) / 2 + (#S : ℝ) * β / 2 ≤ mp := by
      calc
        (#S : ℝ) / 2 + (#S : ℝ) * β / 2 = ∑ _ ∈ S, (1 + β) / 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ i ∈ S, (1 + μ i) / 2 := Finset.sum_le_sum fun i hi ↦ by linarith [hS i hi]
    have hs (x : Fin n → Bool) :
        (∑ i ∈ S, ((if x i then (1 : ℝ) else 0) -
          (rademacherBitPMF (μ i) (hμ i)).toProbDist true)) = t x - mp := by
      simp_rw [toProbDist_rademacherBitPMF_true, Finset.sum_sub_distrib, ht_sum x]; rfl
    simp_rw [← rademacherProdPMF_def, hs, toProbDist_rademacherBitPMF_true] at hvar_p
    have hvar_le : (∑ x : Fin n → Bool, p.toProbDist x * (t x - mp) ^ 2) ≤ (#S : ℝ) / 4 := by
      change (∑ x : Fin n → Bool, (rademacherProdPMF μ hμ).toProbDist x * (t x - mp) ^ 2) ≤ _
      rw [hvar_p]
      calc
        (∑ i ∈ S, (1 + μ i) / 2 * (1 - (1 + μ i) / 2))
            ≤ ∑ _ ∈ S, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (μ i)]
        _ = (#S : ℝ) / 4 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hcheb : (∑ x ∈ Uᶜ, p.toProbDist x) * ((#S : ℝ) * β / 4) ^ 2 ≤ (#S : ℝ) / 4 := by
      rw [Finset.sum_mul]
      refine (Finset.sum_le_sum fun x hx ↦ ?_).trans
        ((Finset.sum_le_univ_sum_of_nonneg fun x ↦
          mul_nonneg (p.toProbDist_nonneg x) (sq_nonneg _)).trans hvar_le)
      simp only [U, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
      have hdiff : (#S : ℝ) * β / 4 ≤ mp - t x := by linarith
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (by positivity) hdiff 2).trans_eq (by ring)) (p.toProbDist_nonneg x)
    dsimp [d]; rw [le_div_iff₀ (by positivity)]
    have hsq : ((#S : ℝ) * β / 4) ^ 2 = (#S : ℝ) * ((#S : ℝ) * β ^ 2) / 16 := by ring
    rw [hsq] at hcheb
    have hmul : (#S : ℝ) * ((∑ x ∈ Uᶜ, p.toProbDist x) * ((#S : ℝ) * β ^ 2)) ≤ (#S : ℝ) * 4 := by
      have hring : (#S : ℝ) * ((∑ x ∈ Uᶜ, p.toProbDist x) * ((#S : ℝ) * β ^ 2)) =
          16 * ((∑ x ∈ Uᶜ, p.toProbDist x) * ((#S : ℝ) * ((#S : ℝ) * β ^ 2) / 16)) := by ring
      linarith
    exact le_of_mul_le_mul_left hmul hS_pos
  have hcompl := Finset.sum_add_sum_compl U p.toProbDist
  rw [p.isProbDist_toProbDist.sum_eq_one] at hcompl
  have hv := sum_sub_le_tvDistPMF p (uniformCubePMF n) U; rw [Finset.sum_sub_distrib] at hv
  have h2d : 2 * d ≤ 16 / (β ^ 2 * Real.sqrt n) := by
    dsimp [d]; rw [show 2 * (4 / ((#S : ℝ) * β ^ 2)) = 8 / ((#S : ℝ) * β ^ 2) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos hβ]
  linarith

/-- Pointwise distance lower bound for `sparseMonotoneProdPMF`: for `1 ≤ n`, `0 < ε ≤ 1`, and
`ξ ∈ farSparseIdxFinset n`, `sparseMonotoneProdPMF hε0 hεn ξ` is `((1 / 72) * ε)`-far from
uniform. -/
theorem isEpsFarFromUniform_sparseMonotoneProdPMF {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hεn : ε ≤ Real.sqrt (Real.sqrt n)) {ξ : Fin n → Bool}
    (hξ : ξ ∈ farSparseIdxFinset n) :
    IsEpsFarFromUniform ((1 / 72 : ℝ) * ε) (sparseMonotoneProdPMF hε0.le hεn ξ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt4_pos : 0 < Real.sqrt (Real.sqrt n) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos)
  rw [isEpsFarFromUniform_iff, sparseMonotoneProdPMF_eq_rademacherProdPMF]
  let β := ε / Real.sqrt (Real.sqrt n)
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β ≤ 1 := (div_le_one hsqrt4_pos).mpr hεn
  have hβn : β * Real.sqrt (Real.sqrt n) = ε := div_mul_cancel₀ ε hsqrt4_pos.ne'
  have hmean (i : Fin n) : sparseMeanVec ε ξ i =
      if i ∈ BooleanFunction.boolSupport ξ then β else 0 := by
    by_cases hi : i ∈ BooleanFunction.boolSupport ξ
    · rw [ite_eq_left hi, sparseMeanVec_apply,
        ite_eq_left (BooleanFunction.mem_boolSupport_iff.mp hi)]
    · rw [ite_eq_right hi, sparseMeanVec_apply,
        ite_eq_right fun h ↦ hi (BooleanFunction.mem_boolSupport_iff.mpr h)]
  have hbound := seventy_two_inv_mul_le_tvDistPMF_of_const_on_finset hn
    (BooleanFunction.boolSupport ξ) (mem_farSparseIdxFinset_iff.mp hξ) hβ0 hβ1
    (hβn.trans_le hε1) (sparseMeanVec_mem_Icc hε0.le hεn ξ) hmean
  rwa [hβn] at hbound

/-- High-probability distance bound for `sparseMonotonePriorPMF`: for `1 ≤ n` and `0 < ε ≤ 1`,
a draw from `sparseMonotonePriorPMF` is `((1 / 72) * ε)`-far from uniform with probability
at least `1 - 4 / √n`. -/
theorem prob_isEpsFarFromUniform_sparseMonotonePriorPMF {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hεn : ε ≤ Real.sqrt (Real.sqrt n)) :
    1 - 4 / Real.sqrt n ≤
      ((sparseMonotonePriorPMF n hn hε0.le hεn).toOuterMeasure
        {p : PMF (Fin n → Bool) | IsEpsFarFromUniform ((1 / 72 : ℝ) * ε) p}).toReal := by
  let Eset : Set (PMF (Fin n → Bool)) := {p | IsEpsFarFromUniform ((1 / 72 : ℝ) * ε) p}
  rw [sparseMonotonePriorPMF_def, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_fintype,
    ENNReal.toReal_sum fun ξ _ ↦ ne_top_of_le_ne_top ((sparseCoordPriorPMF n hn).apply_ne_top ξ)
      (Set.indicator_le_self _ _ ξ)]
  refine (one_sub_four_div_sqrt_le_sum_farSparseIdxFinset n hn).trans
    ((Finset.sum_congr rfl fun ξ hξ ↦ ?_).le.trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg))
  rw [Set.indicator_of_mem (isEpsFarFromUniform_sparseMonotoneProdPMF hn hε0 hε1 hεn hξ),
    PMF.toProbDist_apply]


end Papers.arxiv_2502_16355

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentio Iverson, Gautam Kamath, Argyris
   Mouzakis, "Optimal Differentially Private Sampling of Unbounded Gaussians", arXiv:2503.01766
   (v1), https://arxiv.org/abs/2503.01766v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01766.DivergenceAndPrivacy
public import Papers.arxiv_2503_01766.EstimatorDefs
public import Papers.arxiv_2503_01766.LinearAlgebra

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Stable Covariance Estimator Stability and Score Sensitivity

This module formalizes Lemma 3.1 and the score sensitivity of
`StableCov` from *Optimal Differentially Private Sampling of Unbounded Gaussians*
(`arXiv:2503.01766v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_01766.subsetSecondMoment_posSemidef`,
  `Papers.arxiv_2503_01766.subsetSecondMoment_mono`,
  `Papers.arxiv_2503_01766.largestGoodSubsetStep_fixed`,
  `Papers.arxiv_2503_01766.isGoodSubset_largestGoodSubset`,
  `Papers.arxiv_2503_01766.subset_largestGoodSubset_of_isGoodSubset`,
  `Papers.arxiv_2503_01766.stableCovSubset_mono`,
  `Papers.arxiv_2503_01766.stableCovSubset_erase_subset_succ`,
  `Papers.arxiv_2503_01766.adjacentDatasets_pairedDataset`,
  `Papers.arxiv_2503_01766.stableCovScoreFromPaired_le_add_two`,
  `Papers.arxiv_2503_01766.stableCov_score_sensitivity`,
  `Papers.arxiv_2503_01766.stableCovEst_eq_avg_subsetSecondMoment`,
  `Papers.arxiv_2503_01766.traceNorm_le_trace_add_trace_of_loewner`,
  `Papers.arxiv_2503_01766.stableCov_posDef_of_score_lt`,
  `Papers.arxiv_2503_01766.stable_cov`.

## Source correspondence

- `bhs23_failure.tex`: Lemma 3.1 and
  the `StableCov` component of Lemma 3.5.
- `bhs23_details.tex`: Algorithms 3 and 4.
-/

public section
noncomputable section

open InformationTheory Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2503_01766

/-! ### 1. Properties of `LargestGoodSubset` and `StableCov` (Lemma 3.1) -/

section StableCovStability

/-- Every subset second-moment matrix $A_S = \frac{1}{m}\sum_{j \in S} Y_j Y_j^\top$ is PSD. -/
theorem subsetSecondMoment_posSemidef {m d : ℕ} (Y : Fin m → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin m)) : (subsetSecondMoment Y S).PosSemidef := by
  rw [subsetSecondMoment_def]
  exact (posSemidef_sum S fun j _ ↦ vecOuter_self_posSemidef (Y j)).smul (by positivity)

/-- Subset monotonicity of `subsetSecondMoment` in the Loewner order. -/
theorem subsetSecondMoment_mono {m d : ℕ} (Y : Fin m → EuclideanSpace ℝ (Fin d))
    {S T : Finset (Fin m)} (hST : S ⊆ T) :
    loewnerLE (subsetSecondMoment Y S) (subsetSecondMoment Y T) := by
  rw [loewnerLE_def, subsetSecondMoment_def, subsetSecondMoment_def, ← smul_sub,
    ← Finset.sum_sdiff hST, add_sub_cancel_right]
  exact (posSemidef_sum (T \ S) fun j _ ↦ vecOuter_self_posSemidef (Y j)).smul (by positivity)

/-- If `A` is positive definite and `A ≼ B`, then `B` is positive definite. -/
private lemma posDef_of_loewnerLE {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hAB : loewnerLE A B) : B.PosDef := by
  rw [loewnerLE_def] at hAB
  have hB : B = A + (B - A) := by abel
  rw [hB]
  exact hA.add_posSemidef hAB

/-- If `A ≼ B` for positive-definite `A, B`, then `‖x‖_B^2 ≤ ‖x‖_A^2`. -/
private lemma mahalanobisNormSq_antitone_posDef {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : loewnerLE A B) (x : EuclideanSpace ℝ (Fin d)) :
    mahalanobisNormSq B x ≤ mahalanobisNormSq A x := by
  rw [mahalanobisNormSq_eq_dotProduct_inv_mulVec hA, mahalanobisNormSq_eq_dotProduct_inv_mulVec hB]
  have hinv : loewnerLE B⁻¹ A⁻¹ := (loewnerLE_iff_inv_le_inv hA hB).mp hAB
  have hnn : 0 ≤ x.ofLp ⬝ᵥ ((A⁻¹ - B⁻¹) *ᵥ x.ofLp) := by
    simpa [star_trivial] using hinv.dotProduct_mulVec_nonneg x.ofLp
  rw [sub_mulVec, dotProduct_sub] at hnn
  linarith

/-- One step of `LargestGoodSubset` always returns a subset of its input. -/
theorem largestGoodSubsetStep_subset {m d : ℕ} (Y : Fin m → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (S : Finset (Fin m)) : largestGoodSubsetStep Y lam S ⊆ S := by
  classical
  rw [largestGoodSubsetStep_def]
  split_ifs
  · exact Finset.filter_subset _ S
  · exact Finset.empty_subset S

/-- Every $\lambda$-good subset $T \subseteq S$ survives one step of `LargestGoodSubset`. -/
theorem subset_largestGoodSubsetStep_of_isGoodSubset {m d : ℕ}
    {Y : Fin m → EuclideanSpace ℝ (Fin d)} {lam : ℝ} {S T : Finset (Fin m)}
    (hTS : T ⊆ S) (hT : IsGoodSubset Y lam T) : T ⊆ largestGoodSubsetStep Y lam S := by
  classical
  rw [largestGoodSubsetStep_def]
  rcases hT with rfl | ⟨hTpd, hTmaha⟩
  · exact Finset.empty_subset _
  · have hSpd : (subsetSecondMoment Y S).PosDef :=
      posDef_of_loewnerLE hTpd (subsetSecondMoment_mono Y hTS)
    rw [ite_eq_left hSpd]
    intro i hi
    rw [Finset.mem_filter]
    exact ⟨hTS hi, (mahalanobisNormSq_antitone_posDef hTpd hSpd
      (subsetSecondMoment_mono Y hTS) (Y i)).trans (hTmaha i hi)⟩

/-- Any decreasing iteration on a finite set of cardinality at most $n$ reaches a fixpoint by
iteration $n$. -/
private lemma iterate_fixed_of_subset {α : Type*} (f : Finset α → Finset α)
    (hsub : ∀ S, f S ⊆ S) : ∀ (n : ℕ) (S : Finset α), S.card ≤ n → f (f^[n] S) = f^[n] S
  | 0, S, hcard => by
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst hS
    exact Finset.subset_empty.mp (hsub ∅)
  | n + 1, S, hcard => by
    by_cases hfix : f S = S
    · have hiter : ∀ k, f^[k] S = S := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih, hfix]
      rw [hiter (n + 1), hfix]
    · have hssub : f S ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hsub S, hfix⟩
      have hcard' : (f S).card ≤ n :=
        Nat.lt_succ_iff.mp ((Finset.card_lt_card hssub).trans_le hcard)
      rw [Function.iterate_succ_apply]
      exact iterate_fixed_of_subset f hsub n (f S) hcard'

/-- `largestGoodSubset` is a fixpoint of `largestGoodSubsetStep`. -/
theorem largestGoodSubsetStep_fixed {m d : ℕ} (Y : Fin m → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    largestGoodSubsetStep Y lam (largestGoodSubset Y lam) = largestGoodSubset Y lam := by
  rw [largestGoodSubset_def]
  exact iterate_fixed_of_subset (largestGoodSubsetStep Y lam) (largestGoodSubsetStep_subset Y lam)
    m Finset.univ (by simp)

/-- The output of `largestGoodSubset` is always a $\lambda$-good subset. -/
theorem isGoodSubset_largestGoodSubset {m d : ℕ} (Y : Fin m → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) : IsGoodSubset Y lam (largestGoodSubset Y lam) := by
  classical
  have hfix := largestGoodSubsetStep_fixed Y lam
  rw [largestGoodSubsetStep_def] at hfix
  by_cases hpd : (subsetSecondMoment Y (largestGoodSubset Y lam)).PosDef
  · rw [ite_eq_left hpd] at hfix
    refine Or.inr ⟨hpd, fun i hi ↦ ?_⟩
    rw [← hfix, Finset.mem_filter] at hi
    exact hi.2
  · rw [ite_eq_right hpd] at hfix
    exact Or.inl hfix.symm

/-- Maximality of `largestGoodSubset`: it contains every $\lambda$-good subset $T \subseteq [m]$. -/
theorem subset_largestGoodSubset_of_isGoodSubset {m d : ℕ}
    {Y : Fin m → EuclideanSpace ℝ (Fin d)} {lam : ℝ} {T : Finset (Fin m)}
    (hT : IsGoodSubset Y lam T) : T ⊆ largestGoodSubset Y lam := by
  rw [largestGoodSubset_def]
  suffices ∀ n : ℕ, T ⊆ (largestGoodSubsetStep Y lam)^[n] Finset.univ from this m
  intro n
  induction n with
  | zero => exact Finset.subset_univ T
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact subset_largestGoodSubsetStep_of_isGoodSubset ih hT

/-- `largestGoodSubset` is monotone in the outlier threshold $\lambda$. -/
theorem largestGoodSubset_mono_lam {m d : ℕ} (Y : Fin m → EuclideanSpace ℝ (Fin d))
    {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) :
    largestGoodSubset Y lam₁ ⊆ largestGoodSubset Y lam₂ := by
  refine subset_largestGoodSubset_of_isGoodSubset ?_
  rcases isGoodSubset_largestGoodSubset Y lam₁ with h | ⟨hpd, hm⟩
  · exact Or.inl h
  · exact Or.inr ⟨hpd, fun i hi ↦ (hm i hi).trans hlam⟩

/-- Monotonicity of the nested subsets $S_\ell$ in `StableCov` (Algorithm 3). -/
theorem stableCovSubset_mono {m d : ℕ} (Y : Fin m → EuclideanSpace ℝ (Fin d))
    {lam0 : ℝ} (hlam0 : 0 ≤ lam0) (k : ℕ) {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) :
    stableCovSubset Y lam0 k ℓ₁ ⊆ stableCovSubset Y lam0 k ℓ₂ := by
  rw [stableCovSubset_def, stableCovSubset_def]
  refine largestGoodSubset_mono_lam Y (mul_le_mul_of_nonneg_right ?_ hlam0)
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hℓ) (Nat.cast_nonneg k))

/-- `stableCovScoreFromPaired` is always at most $k$. -/
theorem stableCovScoreFromPaired_le {m d : ℕ} (Y : Fin m → EuclideanSpace ℝ (Fin d))
    (lam0 : ℝ) (k : ℕ) : stableCovScoreFromPaired Y lam0 k ≤ k := by
  rw [stableCovScoreFromPaired_def]
  exact min_le_left _ _

/-- Rank-one domination by Mahalanobis norm: $y y^\top \preceq \|y\|_A^2 A$ for $A \succ 0$. -/
theorem vecOuter_le_mahalanobisNormSq_smul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (y : EuclideanSpace ℝ (Fin d)) :
    loewnerLE (vecOuter y y) (mahalanobisNormSq A y • A) := by
  have hsym1 : (vecOuter y y).IsSymm := isHermitian_iff_isSymm.mp (vecOuter_self_posSemidef y).1
  have hsym2 : (mahalanobisNormSq A y • A).IsSymm :=
    (isHermitian_iff_isSymm.mp hA.1).smul (mahalanobisNormSq A y)
  rw [loewnerLE_iff_dotProduct_mulVec_nonneg hsym1 hsym2]
  intro x
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg]
  let xE : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have hlhs : x ⬝ᵥ (vecOuter y y *ᵥ x) = ⟪xE, y⟫ ^ 2 := by
    have hdot : x ⬝ᵥ (vecOuter y y *ᵥ x) = (x ⬝ᵥ y.ofLp) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, vecOuter_apply, Finset.mul_sum, Finset.sum_mul, sq]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdot, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hinner : ⟪xE, y⟫ = ⟪A.covSqrt.toEuclideanLin xE, A.posDefInvSqrt.toEuclideanLin y⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial, toLpLin_apply, toLpLin_apply]
    change y.ofLp ⬝ᵥ x = (A.posDefInvSqrt *ᵥ y.ofLp) ⬝ᵥ (A.covSqrt *ᵥ x)
    rw [dotProduct_mulVec, ← (isSymm_covSqrt A).eq, ← Matrix.mulVec_transpose,
      transpose_transpose, Matrix.mulVec_mulVec, hA.covSqrt_mul_posDefInvSqrt, Matrix.one_mulVec]
  have hAx : ‖A.covSqrt.toEuclideanLin xE‖ ^ 2 = x ⬝ᵥ (A *ᵥ x) := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      toLpLin_apply]
    change (A.covSqrt *ᵥ x) ⬝ᵥ (A.covSqrt *ᵥ x) = x ⬝ᵥ (A *ᵥ x)
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, (isSymm_covSqrt A).eq,
      hA.posSemidef.covSqrt_mul_self, dotProduct_comm]
  rw [hlhs, hinner, mahalanobisNormSq_def, ← hAx]
  calc ⟪A.covSqrt.toEuclideanLin xE, A.posDefInvSqrt.toEuclideanLin y⟫ ^ 2
    _ ≤ (‖A.covSqrt.toEuclideanLin xE‖ * ‖A.posDefInvSqrt.toEuclideanLin y‖) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact abs_real_inner_le_norm _ _)
    _ = ‖A.posDefInvSqrt.toEuclideanLin y‖ ^ 2 * ‖A.covSqrt.toEuclideanLin xE‖ ^ 2 := by ring

/-- Erasing one point $i_0$ from a $\lambda$-good subset $S$ leaves a $\lambda'$-good subset for
any dataset $Y'$ agreeing with $Y$ on $S \setminus \{i_0\}$, provided
$\lambda / (1 - \lambda / m) \le \lambda'$. -/
theorem isGoodSubset_erase_of_isGoodSubset {m d : ℕ}
    {Y Y' : Fin m → EuclideanSpace ℝ (Fin d)} {lam lam' : ℝ} {S : Finset (Fin m)} {i₀ : Fin m}
    (hm : 0 < m) (hlam_nn : 0 ≤ lam) (hlam_lt : lam / (m : ℝ) < 1)
    (hlam' : lam / (1 - lam / (m : ℝ)) ≤ lam')
    (hagree : ∀ j ∈ S.erase i₀, Y' j = Y j) (hS : IsGoodSubset Y lam S) :
    IsGoodSubset Y' lam' (S.erase i₀) := by
  by_cases hTe : S.erase i₀ = ∅
  · exact Or.inl hTe
  · rcases hS with rfl | ⟨hSpd, hSmaha⟩
    · exact Or.inl (by simp)
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hc_pos : 0 < 1 - lam / (m : ℝ) := sub_pos.mpr hlam_lt
      have hA_eq : subsetSecondMoment Y' (S.erase i₀) = subsetSecondMoment Y (S.erase i₀) := by
        rw [subsetSecondMoment_def, subsetSecondMoment_def]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ by rw [hagree j hj]
      have hloew : loewnerLE ((1 - lam / (m : ℝ)) • subsetSecondMoment Y S)
          (subsetSecondMoment Y (S.erase i₀)) := by
        by_cases hi₀ : i₀ ∈ S
        · have hsub : subsetSecondMoment Y S - subsetSecondMoment Y (S.erase i₀) =
              (m : ℝ)⁻¹ • vecOuter (Y i₀) (Y i₀) := by
            rw [subsetSecondMoment_def, subsetSecondMoment_def, ← smul_sub,
              ← Finset.add_sum_erase S _ hi₀, add_sub_cancel_right]
          have hdom : loewnerLE ((m : ℝ)⁻¹ • vecOuter (Y i₀) (Y i₀))
              ((lam / (m : ℝ)) • subsetSecondMoment Y S) := by
            have h1 := vecOuter_le_mahalanobisNormSq_smul hSpd (Y i₀)
            have h2 : loewnerLE (mahalanobisNormSq (subsetSecondMoment Y S) (Y i₀) •
                subsetSecondMoment Y S) (lam • subsetSecondMoment Y S) := by
              rw [loewnerLE_def, ← sub_smul]
              exact hSpd.posSemidef.smul (sub_nonneg.mpr (hSmaha i₀ hi₀))
            have h3 := loewnerLE_trans h1 h2
            rw [loewnerLE_def] at h3 ⊢
            have hrew : (lam / (m : ℝ)) • subsetSecondMoment Y S -
                (m : ℝ)⁻¹ • vecOuter (Y i₀) (Y i₀) =
                (m : ℝ)⁻¹ • (lam • subsetSecondMoment Y S - vecOuter (Y i₀) (Y i₀)) := by
              rw [smul_sub, smul_smul, div_eq_inv_mul]
            rw [hrew]
            exact h3.smul (inv_nonneg.mpr hm_pos.le)
          rw [loewnerLE_def] at hdom ⊢
          have hrew : subsetSecondMoment Y (S.erase i₀) -
              (1 - lam / (m : ℝ)) • subsetSecondMoment Y S =
              (lam / (m : ℝ)) • subsetSecondMoment Y S -
                (m : ℝ)⁻¹ • vecOuter (Y i₀) (Y i₀) := by
            rw [sub_smul, one_smul, ← hsub]; abel
          rw [hrew]
          exact hdom
        · rw [Finset.erase_eq_of_notMem hi₀, loewnerLE_def, sub_smul, one_smul,
            sub_sub_cancel]
          exact hSpd.posSemidef.smul (div_nonneg hlam_nn hm_pos.le)
      have hTpd : (subsetSecondMoment Y' (S.erase i₀)).PosDef := by
        rw [hA_eq]
        exact posDef_of_loewnerLE (hSpd.smul hc_pos) hloew
      refine Or.inr ⟨hTpd, fun j hj ↦ ?_⟩
      rw [hagree j hj, hA_eq]
      have hTpd' : (subsetSecondMoment Y (S.erase i₀)).PosDef := hA_eq ▸ hTpd
      have hle := mahalanobisNormSq_antitone_posDef (hSpd.smul hc_pos) hTpd' hloew (Y j)
      have hsmul : mahalanobisNormSq ((1 - lam / (m : ℝ)) • subsetSecondMoment Y S) (Y j) =
          (1 - lam / (m : ℝ))⁻¹ * mahalanobisNormSq (subsetSecondMoment Y S) (Y j) := by
        rw [mahalanobisNormSq_eq_dotProduct_inv_mulVec (hSpd.smul hc_pos),
          mahalanobisNormSq_eq_dotProduct_inv_mulVec hSpd,
          inv_smul_of_posDef hSpd hc_pos, smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [hsmul] at hle
      calc mahalanobisNormSq (subsetSecondMoment Y (S.erase i₀)) (Y j)
        _ ≤ (1 - lam / (m : ℝ))⁻¹ * mahalanobisNormSq (subsetSecondMoment Y S) (Y j) := hle
        _ ≤ (1 - lam / (m : ℝ))⁻¹ * lam :=
          mul_le_mul_of_nonneg_left (hSmaha j (Finset.mem_of_mem_erase hj))
            (inv_nonneg.mpr hc_pos.le)
        _ = lam / (1 - lam / (m : ℝ)) := by ring
        _ ≤ lam' := hlam'
where
  inv_smul_of_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
      (hA : A.PosDef) (hc : 0 < c) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
    have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
    have hinv : (c • A) * (c⁻¹ • A⁻¹) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
        Matrix.mul_nonsing_inv A hunit]
    exact Matrix.inv_eq_right_inv hinv

/-- Elementary exponential bound: `(1 - x)⁻¹ ≤ exp (1 / k)` when `0 ≤ x ≤ 1 / (16 k)` and
`1 ≤ k`. -/
private lemma inv_one_sub_le_exp_inv_of_le {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ≤ 1 / (16 * (k : ℝ))) : (1 - x)⁻¹ ≤ Real.exp (1 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hx_lt : x < 1 := by
    have : 1 / (16 * (k : ℝ)) ≤ 1 / 16 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith
  have h1x : 0 < 1 - x := sub_pos.mpr hx_lt
  rw [inv_le_iff_one_le_mul₀ h1x]
  have hexp : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (k : ℝ))]
  have h1x_lb : 1 - 1 / (16 * (k : ℝ)) ≤ 1 - x := by linarith
  have hprod : 1 ≤ (1 - 1 / (16 * (k : ℝ))) * (1 + 1 / (k : ℝ)) := by
    have hrew : (1 - 1 / (16 * (k : ℝ))) * (1 + 1 / (k : ℝ)) - 1 =
        (15 * (k : ℝ) - 1) / (16 * (k : ℝ) ^ 2) := by
      field_simp [hk_pos.ne']; ring
    have hnn : 0 ≤ (15 * (k : ℝ) - 1) / (16 * (k : ℝ) ^ 2) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  have hle : (1 - 1 / (16 * (k : ℝ))) * (1 + 1 / (k : ℝ)) ≤ Real.exp (1 / (k : ℝ)) * (1 - x) := by
    rw [mul_comm (Real.exp (1 / (k : ℝ)))]
    exact mul_le_mul h1x_lb hexp (by positivity) h1x.le
  exact hprod.trans hle

/-- Adjacent-dataset inclusion shift for `StableCov` subsets:
$S_\ell(Y) \setminus \{i_0\} \subseteq S_{\ell + 1}(Y')$ for all $\ell < 2k$. -/
theorem stableCovSubset_erase_subset_succ {n₂ d k ℓ : ℕ}
    {Y Y' : Fin n₂ → EuclideanSpace ℝ (Fin d)} {i₀ : Fin n₂}
    (hagree : ∀ j : Fin n₂, j ≠ i₀ → Y' j = Y j)
    (hk : 1 ≤ k) {lam0 : ℝ} (hlam0 : 1 ≤ lam0)
    (hn₂ : 16 * Real.exp 2 * lam0 * (k : ℝ) ≤ (n₂ : ℝ)) (hℓ : ℓ < 2 * k) :
    (stableCovSubset Y lam0 k ℓ).erase i₀ ⊆ stableCovSubset Y' lam0 k (ℓ + 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hexp2_pos : 0 < Real.exp 2 := Real.exp_pos 2
  have hn₂_pos_real : (0 : ℝ) < (n₂ : ℝ) := by
    have : 0 < 16 * Real.exp 2 * lam0 * (k : ℝ) := by positivity
    linarith
  have hn₂_pos : 0 < n₂ := Nat.cast_pos.mp hn₂_pos_real
  rw [stableCovSubset_def, stableCovSubset_def]
  refine subset_largestGoodSubset_of_isGoodSubset ?_
  set lam : ℝ := Real.exp ((ℓ : ℝ) / (k : ℝ)) * lam0
  have hℓ_le : (ℓ : ℝ) / (k : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hk_pos]
    have : (ℓ : ℝ) ≤ (2 * k : ℕ) := Nat.cast_le.mpr hℓ.le
    push_cast at this; linarith
  have hlam_le : lam ≤ Real.exp 2 * lam0 :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hℓ_le) (by linarith)
  have hlam_div : lam / (n₂ : ℝ) ≤ 1 / (16 * (k : ℝ)) := by
    rw [div_le_div_iff₀ hn₂_pos_real (by positivity)]
    calc lam * (16 * (k : ℝ))
      _ ≤ (Real.exp 2 * lam0) * (16 * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hlam_le (by positivity)
      _ = 16 * Real.exp 2 * lam0 * (k : ℝ) := by ring
      _ ≤ 1 * (n₂ : ℝ) := by linarith
  have hlam_lt : lam / (n₂ : ℝ) < 1 := by
    have : 1 / (16 * (k : ℝ)) ≤ 1 / 16 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num)
        (by have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk; linarith)
    linarith
  have hlam' : lam / (1 - lam / (n₂ : ℝ)) ≤ Real.exp (((ℓ + 1 : ℕ) : ℝ) / (k : ℝ)) * lam0 := by
    have hexp_split : Real.exp (((ℓ + 1 : ℕ) : ℝ) / (k : ℝ)) * lam0 =
        Real.exp (1 / (k : ℝ)) * lam := by
      dsimp [lam]
      rw [Nat.cast_add, Nat.cast_one, add_div, Real.exp_add]
      ring
    rw [hexp_split, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_one_sub_le_exp_inv_of_le hk hlam_div) (by positivity)
  exact isGoodSubset_erase_of_isGoodSubset hn₂_pos (by positivity) hlam_lt hlam'
    (fun j hj ↦ hagree j (Finset.ne_of_mem_erase hj))
    (isGoodSubset_largestGoodSubset Y lam)

/-- Pairing preserves dataset adjacency: if $X, X'$ differ in at most one of $2 m$ entries, then
`pairedDataset X` and `pairedDataset X'` differ in at most one of $m$ entries. -/
theorem adjacentDatasets_pairedDataset {m d : ℕ}
    {X X' : Fin (2 * m) → EuclideanSpace ℝ (Fin d)} (hAdj : AdjacentDatasets X X') :
    AdjacentDatasets (pairedDataset X) (pairedDataset X') := by
  classical
  obtain ⟨i₀, hi₀⟩ := (adjacentDatasets_iff _ _).mp hAdj
  rw [adjacentDatasets_iff]
  by_cases hlt : i₀.1 < m
  · refine ⟨⟨i₀.1, hlt⟩, fun j hj ↦ ?_⟩
    have hj1 : (⟨j.1, by omega⟩ : Fin (2 * m)) ≠ i₀ := fun h ↦ by
      have hval : j.1 = i₀.1 := congrArg Fin.val h
      exact hj (Fin.ext hval)
    have hj2 : (⟨j.1 + m, by omega⟩ : Fin (2 * m)) ≠ i₀ := fun h ↦ by
      have hval : j.1 + m = i₀.1 := congrArg Fin.val h
      omega
    simp only [pairedDataset_apply, hi₀ _ hj1, hi₀ _ hj2]
  · refine ⟨⟨i₀.1 - m, by omega⟩, fun j hj ↦ ?_⟩
    have hj1 : (⟨j.1, by omega⟩ : Fin (2 * m)) ≠ i₀ := fun h ↦ by
      have hval : j.1 = i₀.1 := congrArg Fin.val h
      omega
    have hj2 : (⟨j.1 + m, by omega⟩ : Fin (2 * m)) ≠ i₀ := fun h ↦ by
      have hval : j.1 + m = i₀.1 := congrArg Fin.val h
      exact hj (Fin.ext (show j.1 = i₀.1 - m by omega))
    simp only [pairedDataset_apply, hi₀ _ hj1, hi₀ _ hj2]

/-- Sensitivity-2 bound for `stableCovScoreFromPaired` on adjacent paired datasets. -/
theorem stableCovScoreFromPaired_le_add_two {n₂ d k : ℕ}
    {Y Y' : Fin n₂ → EuclideanSpace ℝ (Fin d)} (hAdj : AdjacentDatasets Y Y')
    (hk : 1 ≤ k) {lam0 : ℝ} (hlam0 : 1 ≤ lam0)
    (hn₂ : 16 * Real.exp 2 * lam0 * (k : ℝ) ≤ (n₂ : ℝ)) :
    stableCovScoreFromPaired Y' lam0 k ≤ stableCovScoreFromPaired Y lam0 k + 2 := by
  obtain ⟨i₀, hi₀⟩ := (adjacentDatasets_iff _ _).mp hAdj
  rw [stableCovScoreFromPaired_def, stableCovScoreFromPaired_def]
  have hmem := Finset.exists_mem_eq_inf' (s := Finset.range (k + 1))
    Finset.nonempty_range_add_one
    (fun ℓ ↦ n₂ - (stableCovSubset Y lam0 k ℓ).card + ℓ)
  rcases hmem with ⟨ℓ, hℓ_mem, hℓ_eq⟩
  rw [Finset.mem_range] at hℓ_mem
  by_cases htop : k ≤ n₂ - (stableCovSubset Y lam0 k ℓ).card + ℓ
  · have hminY : min k ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
        fun j ↦ n₂ - (stableCovSubset Y lam0 k j).card + j) = k := by
      rw [hℓ_eq]; exact min_eq_left htop
    rw [hminY]
    exact (min_le_left _ _).trans (by omega)
  · have hℓ_lt : ℓ < k := by omega
    have hℓ_lt2k : ℓ < 2 * k := by omega
    have hsub := stableCovSubset_erase_subset_succ (fun j hj ↦ (hi₀ j hj).symm) hk hlam0 hn₂ hℓ_lt2k
    have hcard : (stableCovSubset Y lam0 k ℓ).card - 1 ≤
        (stableCovSubset Y' lam0 k (ℓ + 1)).card := by
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.pred_card_le_card_erase (s := stableCovSubset Y lam0 k ℓ) (a := i₀)
      omega
    have hinf_le : (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
        (fun j ↦ n₂ - (stableCovSubset Y' lam0 k j).card + j) ≤
        n₂ - (stableCovSubset Y' lam0 k (ℓ + 1)).card + (ℓ + 1) :=
      Finset.inf'_le _ (Finset.mem_range.mpr (by omega))
    have hstep : n₂ - (stableCovSubset Y' lam0 k (ℓ + 1)).card + (ℓ + 1) ≤
        n₂ - (stableCovSubset Y lam0 k ℓ).card + ℓ + 2 := by
      have hcard_le : (stableCovSubset Y lam0 k ℓ).card ≤ n₂ := by
        simpa using Finset.card_le_univ (stableCovSubset Y lam0 k ℓ)
      omega
    have hminY : min k ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
        fun j ↦ n₂ - (stableCovSubset Y lam0 k j).card + j) =
        n₂ - (stableCovSubset Y lam0 k ℓ).card + ℓ := by
      rw [hℓ_eq]; exact min_eq_right (by omega)
    rw [hminY]
    exact (min_le_right _ _).trans (hinf_le.trans hstep)

/-- Sensitivity-2 bound for the score output by `StableCov` on adjacent datasets of size $2 n_2$. -/
theorem stableCov_score_sensitivity {n₂ d k : ℕ}
    {X X' : Fin (2 * n₂) → EuclideanSpace ℝ (Fin d)} (hAdj : AdjacentDatasets X X')
    (hk : 1 ≤ k) {lam0 : ℝ} (hlam0 : 1 ≤ lam0)
    (hn₂ : 16 * Real.exp 2 * lam0 * (k : ℝ) ≤ (n₂ : ℝ)) :
    (stableCov X' lam0 k).2 ≤ (stableCov X lam0 k).2 + 2 ∧
      (stableCov X lam0 k).2 ≤ (stableCov X' lam0 k).2 + 2 ∧
      |((stableCov X lam0 k).2 : ℝ) - ((stableCov X' lam0 k).2 : ℝ)| ≤ 2 := by
  have hP := adjacentDatasets_pairedDataset hAdj
  have h1 := stableCovScoreFromPaired_le_add_two hP hk hlam0 hn₂
  have h2 := stableCovScoreFromPaired_le_add_two hP.symm hk hlam0 hn₂
  refine ⟨h1, h2, ?_⟩
  rw [abs_le]
  have h1r : ((stableCov X' lam0 k).2 : ℝ) ≤ ((stableCov X lam0 k).2 : ℝ) + 2 := by
    exact_mod_cast h1
  have h2r : ((stableCov X lam0 k).2 : ℝ) ≤ ((stableCov X' lam0 k).2 : ℝ) + 2 := by
    exact_mod_cast h2
  constructor <;> linarith

/-- The covariance estimate $W W^\top$ of `StableCov` is the average of the subset second-moment
matrices $A_{S_\ell}$ for $\ell = k + 1, \dots, 2 k$. -/
theorem stableCovEst_eq_avg_subsetSecondMoment {m d k : ℕ}
    (Y : Fin m → EuclideanSpace ℝ (Fin d)) (lam0 : ℝ) (hk : 1 ≤ k) :
    stableCovEst (stableCovMatrixFromPaired Y lam0 k) =
      (k : ℝ)⁻¹ • ∑ ℓ ∈ Finset.Icc (k + 1) (2 * k),
        subsetSecondMoment Y (stableCovSubset Y lam0 k ℓ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  ext a b
  rw [stableCovEst_def, Matrix.mul_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hnn : ∀ i : Fin m, 0 ≤ stableCovWeightFromPaired Y lam0 k i := fun i ↦ by
    rw [stableCovWeightFromPaired_def]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun ℓ _ ↦ by split_ifs <;> norm_num)
  have hlhs : ∑ i : Fin m, stableCovMatrixFromPaired Y lam0 k a i *
      (stableCovMatrixFromPaired Y lam0 k)ᵀ i b =
      ∑ i : Fin m, stableCovWeightFromPaired Y lam0 k i * ((Y i).ofLp a * (Y i).ofLp b) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.transpose_apply, stableCovMatrixFromPaired_apply]
    have hsq : Real.sqrt (stableCovWeightFromPaired Y lam0 k i) *
        Real.sqrt (stableCovWeightFromPaired Y lam0 k i) =
        stableCovWeightFromPaired Y lam0 k i := Real.mul_self_sqrt (hnn i)
    calc Real.sqrt (stableCovWeightFromPaired Y lam0 k i) * (Y i).ofLp a *
          (Real.sqrt (stableCovWeightFromPaired Y lam0 k i) * (Y i).ofLp b)
      _ = (Real.sqrt (stableCovWeightFromPaired Y lam0 k i) *
            Real.sqrt (stableCovWeightFromPaired Y lam0 k i)) *
            ((Y i).ofLp a * (Y i).ofLp b) := by ring
      _ = stableCovWeightFromPaired Y lam0 k i * ((Y i).ofLp a * (Y i).ofLp b) := by rw [hsq]
  rw [hlhs]
  simp only [stableCovWeightFromPaired_def, subsetSecondMoment_def, Matrix.smul_apply,
    Matrix.sum_apply, vecOuter_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  have hswap : (∑ i : Fin m, ((k : ℝ) * (m : ℝ))⁻¹ *
      (∑ ℓ ∈ Finset.Icc (k + 1) (2 * k),
        if i ∈ stableCovSubset Y lam0 k ℓ then (1 : ℝ) else 0) *
      ((Y i).ofLp a * (Y i).ofLp b)) =
      ∑ ℓ ∈ Finset.Icc (k + 1) (2 * k),
        (k : ℝ)⁻¹ * ((m : ℝ)⁻¹ * ∑ i ∈ stableCovSubset Y lam0 k ℓ,
          (Y i).ofLp a * (Y i).ofLp b) := by
    trans ∑ i : Fin m, ∑ ℓ ∈ Finset.Icc (k + 1) (2 * k),
        (k : ℝ)⁻¹ * ((m : ℝ)⁻¹ *
          (if i ∈ stableCovSubset Y lam0 k ℓ then (Y i).ofLp a * (Y i).ofLp b else 0))
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [mul_inv]
      split_ifs <;> ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
  exact hswap

/-- Trace-norm domination for symmetric matrices bounded on both sides by PSD matrices:
if $-Q \preceq M \preceq P$ with $P, Q \succeq 0$ and $M = M^\top$, then
$\|M\|_{\mathrm{tr}} \le \mathrm{tr}(P) + \mathrm{tr}(Q)$. -/
theorem traceNorm_le_trace_add_trace_of_loewner {d : ℕ} {M P Q : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hMP : loewnerLE M P) (hMQ : loewnerLE (-M) Q) :
    M.traceNorm ≤ P.trace + Q.trace := by
  have hH : M.IsHermitian := isHermitian_iff_isSymm.mpr hM
  let U : Matrix (Fin d) (Fin d) ℝ := hH.eigenvectorUnitary
  have hU_orth : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h
  have hU_orth' : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h
  have hspec : M = U * diagonal hH.eigenvalues * Uᵀ := by
    have h := hH.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id] using h
  have htrNorm : M.traceNorm = ∑ i : Fin d, |hH.eigenvalues i| := by
    have hstar :
        ((star hH.eigenvectorUnitary : unitaryGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) =
        Uᵀ := by simp [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    calc M.traceNorm
      _ = (U * diagonal hH.eigenvalues * Uᵀ).traceNorm := congrArg Matrix.traceNorm hspec
      _ = (U * diagonal hH.eigenvalues *
            ((star hH.eigenvectorUnitary : unitaryGroup (Fin d) ℝ) :
              Matrix (Fin d) (Fin d) ℝ)).traceNorm := by rw [hstar]
      _ = (U * diagonal hH.eigenvalues).traceNorm :=
        traceNorm_mul_unitary _ (star hH.eigenvectorUnitary)
      _ = (diagonal hH.eigenvalues).traceNorm :=
        traceNorm_unitary_mul hH.eigenvectorUnitary (diagonal hH.eigenvalues)
      _ = ∑ i : Fin d, |hH.eigenvalues i| := traceNorm_diagonal hH.eigenvalues
  have hU_M_U : Uᵀ * M * U = diagonal hH.eigenvalues := by
    calc Uᵀ * M * U
      _ = Uᵀ * (U * diagonal hH.eigenvalues * Uᵀ) * U :=
        congrArg (fun X ↦ Uᵀ * X * U) hspec
      _ = (Uᵀ * U) * diagonal hH.eigenvalues * (Uᵀ * U) := by simp [Matrix.mul_assoc]
      _ = diagonal hH.eigenvalues := by rw [hU_orth, Matrix.one_mul, Matrix.mul_one]
  have hdiagP : ∀ i : Fin d, 0 ≤ (Uᵀ * P * U) i i := fun i ↦ by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      (hP.conjTranspose_mul_mul_same U).diag_nonneg (i := i)
  have hdiagQ : ∀ i : Fin d, 0 ≤ (Uᵀ * Q * U) i i := fun i ↦ by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      (hQ.conjTranspose_mul_mul_same U).diag_nonneg (i := i)
  have hleP : ∀ i : Fin d, hH.eigenvalues i ≤ (Uᵀ * P * U) i i := fun i ↦ by
    have h1 := (loewnerLE_conjTranspose_mul_mul hMP U).diag_nonneg (i := i)
    have h2 : (Uᵀ * P * U - Uᵀ * M * U) i i = (Uᵀ * P * U) i i - hH.eigenvalues i := by
      simp [hU_M_U]
    linarith
  have hleQ : ∀ i : Fin d, -hH.eigenvalues i ≤ (Uᵀ * Q * U) i i := fun i ↦ by
    have h1 := (loewnerLE_conjTranspose_mul_mul hMQ U).diag_nonneg (i := i)
    have h2 : (Uᵀ * Q * U - Uᵀ * (-M) * U) i i = (Uᵀ * Q * U) i i + hH.eigenvalues i := by
      simp [hU_M_U]
    linarith
  have htrP : (Uᵀ * P * U).trace = P.trace := by
    rw [Matrix.trace_mul_cycle Uᵀ P U, hU_orth', Matrix.one_mul]
  have htrQ : (Uᵀ * Q * U).trace = Q.trace := by
    rw [Matrix.trace_mul_cycle Uᵀ Q U, hU_orth', Matrix.one_mul]
  rw [htrNorm, ← htrP, ← htrQ, Matrix.trace, Matrix.trace, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : 0 ≤ hH.eigenvalues i
  · rw [abs_of_nonneg hi]; simp only [Matrix.diag_apply]; linarith [hleP i, hdiagQ i]
  · rw [abs_of_neg (lt_of_not_ge hi)]; simp only [Matrix.diag_apply]; linarith [hleQ i, hdiagP i]

/-- If `stableCovScoreFromPaired Y lam0 k < k`, then $|S_k| \ge n_2 - (k - 1)$ and $S_\ell$ is
nonempty for all $\ell \ge k$. -/
private lemma card_stableCovSubset_ge_of_score_lt {n₂ d k : ℕ}
    {Y : Fin n₂ → EuclideanSpace ℝ (Fin d)} {lam0 : ℝ} (hlam0 : 0 ≤ lam0)
    (hscore : stableCovScoreFromPaired Y lam0 k < k) :
    n₂ - (k - 1) ≤ (stableCovSubset Y lam0 k k).card := by
  rw [stableCovScoreFromPaired_def, min_lt_iff] at hscore
  rcases hscore with hlt | hlt
  · exact absurd hlt (lt_irrefl k)
  · rw [Finset.inf'_lt_iff] at hlt
    rcases hlt with ⟨ℓ, hℓ_mem, hℓ_lt⟩
    have hℓ_le : ℓ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ_mem)
    have hsub : (stableCovSubset Y lam0 k ℓ).card ≤ (stableCovSubset Y lam0 k k).card :=
      Finset.card_le_card (stableCovSubset_mono Y hlam0 k hℓ_le)
    omega

/-- When `Score < k` and `n₂ ≥ 16 e^2 λ₀ k`, `S_k` is nonempty, `A_{S_{2k}}` and `S_hat` are
positive definite, and `(15/16) A_{S_{2k}} ≼ S_hat ≼ A_{S_{2k}}`. -/
theorem stableCov_loewner_subsetSecondMoment_twoK {n₂ d k : ℕ}
    {Y : Fin n₂ → EuclideanSpace ℝ (Fin d)} (hk : 1 ≤ k) {lam0 : ℝ} (hlam0 : 1 ≤ lam0)
    (hn₂ : 16 * Real.exp 2 * lam0 * (k : ℝ) ≤ (n₂ : ℝ))
    (hscore : stableCovScoreFromPaired Y lam0 k < k) :
    let S₂k := stableCovSubset Y lam0 k (2 * k)
    let A₂k := subsetSecondMoment Y S₂k
    let S_hat := stableCovEst (stableCovMatrixFromPaired Y lam0 k)
    A₂k.PosDef ∧ S_hat.PosDef ∧
      loewnerLE ((15 / 16 : ℝ) • A₂k) S_hat ∧ loewnerLE S_hat A₂k := by
  intro S₂k A₂k S_hat
  have hexp2_ge1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn₂_gt_k : k < n₂ := by
    have h1 : (k : ℝ) < 16 * Real.exp 2 * lam0 * (k : ℝ) := by
      have h16 : (1 : ℝ) < 16 * Real.exp 2 * lam0 := by nlinarith
      nlinarith
    have h2 : (k : ℝ) < (n₂ : ℝ) := lt_of_lt_of_le h1 hn₂
    exact Nat.cast_lt.mp h2
  have hcard_Sk := card_stableCovSubset_ge_of_score_lt (by linarith) hscore
  have hSk_ne : (stableCovSubset Y lam0 k k).Nonempty := by
    rw [← Finset.card_pos]; omega
  have hS₂k_ne : S₂k.Nonempty :=
    hSk_ne.mono (stableCovSubset_mono Y (by linarith) k (by omega))
  have hgood₂k := isGoodSubset_largestGoodSubset Y (Real.exp (((2 * k : ℕ) : ℝ) / (k : ℝ)) * lam0)
  have hexp_2k : Real.exp (((2 * k : ℕ) : ℝ) / (k : ℝ)) * lam0 = Real.exp 2 * lam0 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hk_pos.ne']
  have hS₂k_eq : S₂k = largestGoodSubset Y (Real.exp 2 * lam0) := by
    change stableCovSubset Y lam0 k (2 * k) = largestGoodSubset Y (Real.exp 2 * lam0)
    rw [stableCovSubset_def, hexp_2k]
  rw [hexp_2k] at hgood₂k
  have hA₂k_pd : A₂k.PosDef := by
    rcases hgood₂k with he | ⟨hpd, _⟩
    · exact absurd (hS₂k_eq.trans he) hS₂k_ne.ne_empty
    · change (subsetSecondMoment Y S₂k).PosDef
      rwa [hS₂k_eq]
  have hA₂k_maha : ∀ j ∈ S₂k, mahalanobisNormSq A₂k (Y j) ≤ Real.exp 2 * lam0 := by
    rcases hgood₂k with he | ⟨_, hm⟩
    · exact absurd (hS₂k_eq.trans he) hS₂k_ne.ne_empty
    · intro j hj
      change mahalanobisNormSq (subsetSecondMoment Y S₂k) (Y j) ≤ Real.exp 2 * lam0
      rw [hS₂k_eq] at hj ⊢
      exact hm j hj
  have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := lt_trans hk_pos (Nat.cast_lt.mpr hn₂_gt_k)
  have hlevel_lb : ∀ ℓ ∈ Finset.Icc (k + 1) (2 * k),
      loewnerLE ((15 / 16 : ℝ) • A₂k) (subsetSecondMoment Y (stableCovSubset Y lam0 k ℓ)) := by
    intro ℓ hℓ
    rw [Finset.mem_Icc] at hℓ
    have hsub_ℓ : stableCovSubset Y lam0 k ℓ ⊆ S₂k :=
      stableCovSubset_mono Y (by linarith) k hℓ.2
    have hdiff_card : (S₂k \ stableCovSubset Y lam0 k ℓ).card ≤ k := by
      have h1 : (stableCovSubset Y lam0 k k).card ≤ (stableCovSubset Y lam0 k ℓ).card :=
        Finset.card_le_card (stableCovSubset_mono Y (by linarith) k (by omega))
      have h2 : S₂k.card ≤ n₂ := by simpa using Finset.card_le_univ S₂k
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_ℓ]; omega
    have hdiff_eq : A₂k - subsetSecondMoment Y (stableCovSubset Y lam0 k ℓ) =
        (n₂ : ℝ)⁻¹ • ∑ j ∈ S₂k \ stableCovSubset Y lam0 k ℓ, vecOuter (Y j) (Y j) := by
      rw [show A₂k = subsetSecondMoment Y S₂k from rfl, subsetSecondMoment_def,
        subsetSecondMoment_def, ← smul_sub, ← Finset.sum_sdiff hsub_ℓ, add_sub_cancel_right]
    have hterm : ∀ j ∈ S₂k \ stableCovSubset Y lam0 k ℓ,
        loewnerLE (vecOuter (Y j) (Y j)) ((Real.exp 2 * lam0) • A₂k) := fun j hj ↦ by
      have hj2k : j ∈ S₂k := (Finset.mem_sdiff.mp hj).1
      refine loewnerLE_trans (vecOuter_le_mahalanobisNormSq_smul hA₂k_pd (Y j)) ?_
      rw [loewnerLE_def, ← sub_smul]
      exact hA₂k_pd.posSemidef.smul (sub_nonneg.mpr (hA₂k_maha j hj2k))
    have hsum_le : loewnerLE (∑ j ∈ S₂k \ stableCovSubset Y lam0 k ℓ, vecOuter (Y j) (Y j))
        (((S₂k \ stableCovSubset Y lam0 k ℓ).card : ℝ) • ((Real.exp 2 * lam0) • A₂k)) := by
      rw [loewnerLE_def]
      have hconst : (((S₂k \ stableCovSubset Y lam0 k ℓ).card : ℝ) •
          ((Real.exp 2 * lam0) • A₂k)) -
          ∑ j ∈ S₂k \ stableCovSubset Y lam0 k ℓ, vecOuter (Y j) (Y j) =
          ∑ j ∈ S₂k \ stableCovSubset Y lam0 k ℓ,
            ((Real.exp 2 * lam0) • A₂k - vecOuter (Y j) (Y j)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
      rw [hconst]
      exact posSemidef_sum _ fun j hj ↦ hterm j hj
    have hratio : ((S₂k \ stableCovSubset Y lam0 k ℓ).card : ℝ) * (Real.exp 2 * lam0) / (n₂ : ℝ) ≤
        1 / 16 := by
      rw [div_le_div_iff₀ hn₂_pos (by norm_num)]
      have hck : ((S₂k \ stableCovSubset Y lam0 k ℓ).card : ℝ) ≤ (k : ℝ) :=
        Nat.cast_le.mpr hdiff_card
      calc ((S₂k \ stableCovSubset Y lam0 k ℓ).card : ℝ) * (Real.exp 2 * lam0) * 16
        _ ≤ (k : ℝ) * (Real.exp 2 * lam0) * 16 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hck (by positivity)) (by norm_num)
        _ = 16 * Real.exp 2 * lam0 * (k : ℝ) := by ring
        _ ≤ 1 * (n₂ : ℝ) := by linarith
    have hdiff_le : loewnerLE (A₂k - subsetSecondMoment Y (stableCovSubset Y lam0 k ℓ))
        ((1 / 16 : ℝ) • A₂k) := by
      rw [hdiff_eq]
      have h1 : loewnerLE
          ((n₂ : ℝ)⁻¹ • ∑ j ∈ S₂k \ stableCovSubset Y lam0 k ℓ, vecOuter (Y j) (Y j))
          ((((S₂k \ stableCovSubset Y lam0 k ℓ).card : ℝ) *
            (Real.exp 2 * lam0) / (n₂ : ℝ)) • A₂k) := by
        rw [loewnerLE_def]
        have hrew : (((S₂k \ stableCovSubset Y lam0 k ℓ).card : ℝ) *
              (Real.exp 2 * lam0) / (n₂ : ℝ)) • A₂k -
            (n₂ : ℝ)⁻¹ • ∑ j ∈ S₂k \ stableCovSubset Y lam0 k ℓ, vecOuter (Y j) (Y j) =
            (n₂ : ℝ)⁻¹ • ((((S₂k \ stableCovSubset Y lam0 k ℓ).card : ℝ) •
              ((Real.exp 2 * lam0) • A₂k)) -
              ∑ j ∈ S₂k \ stableCovSubset Y lam0 k ℓ, vecOuter (Y j) (Y j)) := by
          rw [smul_sub, smul_smul, smul_smul, div_eq_inv_mul]; ring_nf
        rw [hrew]
        exact hsum_le.smul (inv_nonneg.mpr hn₂_pos.le)
      have h2 : loewnerLE ((((S₂k \ stableCovSubset Y lam0 k ℓ).card : ℝ) *
          (Real.exp 2 * lam0) / (n₂ : ℝ)) • A₂k) ((1 / 16 : ℝ) • A₂k) := by
        rw [loewnerLE_def, ← sub_smul]
        exact hA₂k_pd.posSemidef.smul (sub_nonneg.mpr hratio)
      exact loewnerLE_trans h1 h2
    rw [loewnerLE_def] at hdiff_le ⊢
    have hrew : subsetSecondMoment Y (stableCovSubset Y lam0 k ℓ) - (15 / 16 : ℝ) • A₂k =
        (1 / 16 : ℝ) • A₂k - (A₂k - subsetSecondMoment Y (stableCovSubset Y lam0 k ℓ)) := by
      have hsum16 : (15 / 16 : ℝ) • A₂k + (1 / 16 : ℝ) • A₂k = A₂k := by
        rw [← add_smul]; norm_num
      calc subsetSecondMoment Y (stableCovSubset Y lam0 k ℓ) - (15 / 16 : ℝ) • A₂k
        _ = (1 / 16 : ℝ) • A₂k - (((15 / 16 : ℝ) • A₂k + (1 / 16 : ℝ) • A₂k) -
              subsetSecondMoment Y (stableCovSubset Y lam0 k ℓ)) := by abel
        _ = (1 / 16 : ℝ) • A₂k - (A₂k - subsetSecondMoment Y (stableCovSubset Y lam0 k ℓ)) := by
            rw [hsum16]
    rw [hrew]; exact hdiff_le
  have hIcc_card : (Finset.Icc (k + 1) (2 * k)).card = k := by
    rw [Nat.card_Icc]; omega
  have hS_lb : loewnerLE ((15 / 16 : ℝ) • A₂k) S_hat := by
    rw [show S_hat = stableCovEst (stableCovMatrixFromPaired Y lam0 k) from rfl,
      stableCovEst_eq_avg_subsetSecondMoment Y lam0 hk, loewnerLE_def]
    have hrew : (k : ℝ)⁻¹ • ∑ ℓ ∈ Finset.Icc (k + 1) (2 * k),
        subsetSecondMoment Y (stableCovSubset Y lam0 k ℓ) - (15 / 16 : ℝ) • A₂k =
        (k : ℝ)⁻¹ • ∑ ℓ ∈ Finset.Icc (k + 1) (2 * k),
          (subsetSecondMoment Y (stableCovSubset Y lam0 k ℓ) - (15 / 16 : ℝ) • A₂k) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hIcc_card, smul_sub,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hk_pos.ne', one_smul]
    rw [hrew]
    exact (posSemidef_sum _ fun ℓ hℓ ↦ hlevel_lb ℓ hℓ).smul (inv_nonneg.mpr hk_pos.le)
  have hS_ub : loewnerLE S_hat A₂k := by
    rw [show S_hat = stableCovEst (stableCovMatrixFromPaired Y lam0 k) from rfl,
      stableCovEst_eq_avg_subsetSecondMoment Y lam0 hk, loewnerLE_def]
    have hrew : A₂k - (k : ℝ)⁻¹ • ∑ ℓ ∈ Finset.Icc (k + 1) (2 * k),
        subsetSecondMoment Y (stableCovSubset Y lam0 k ℓ) =
        (k : ℝ)⁻¹ • ∑ ℓ ∈ Finset.Icc (k + 1) (2 * k),
          (A₂k - subsetSecondMoment Y (stableCovSubset Y lam0 k ℓ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hIcc_card, smul_sub,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hk_pos.ne', one_smul]
    rw [hrew]
    refine (posSemidef_sum _ fun ℓ hℓ ↦ ?_).smul (inv_nonneg.mpr hk_pos.le)
    rw [Finset.mem_Icc] at hℓ
    exact subsetSecondMoment_mono Y (stableCovSubset_mono Y (by linarith) k hℓ.2)
  exact ⟨hA₂k_pd, posDef_of_loewnerLE (hA₂k_pd.smul (by norm_num)) hS_lb, hS_lb, hS_ub⟩

/-- Positivity of `stableCovEst W` when `Score < k` and `n₂ ≥ 16 e^2 λ₀ k`. -/
theorem stableCov_posDef_of_score_lt {n₂ d k : ℕ}
    {X : Fin (2 * n₂) → EuclideanSpace ℝ (Fin d)} (hk : 1 ≤ k) {lam0 : ℝ} (hlam0 : 1 ≤ lam0)
    (hn₂ : 16 * Real.exp 2 * lam0 * (k : ℝ) ≤ (n₂ : ℝ))
    (hscore : (stableCov X lam0 k).2 < k) :
    (stableCovEst (stableCov X lam0 k).1).PosDef :=
  (stableCov_loewner_subsetSecondMoment_twoK hk hlam0 hn₂ hscore).2.1

/-- One-sided PSD upper bound for $\Sigma_1 - \Sigma_2$ on adjacent paired datasets: constructs a
PSD matrix $P \succeq 0$ with $\Sigma_1 - \Sigma_2 \preceq P$,
$P \preceq \frac{4}{15} \gamma \Sigma_1$, and
$\mathrm{tr}(\Sigma_1^{-1/2} P \Sigma_1^{-1/2}) \le \frac{4}{15} \gamma$. -/
private lemma stableCov_sub_exists_psd_dom {n₂ d k : ℕ}
    {Y Y' : Fin n₂ → EuclideanSpace ℝ (Fin d)} (hAdj : AdjacentDatasets Y Y')
    (hk : 1 ≤ k) {lam0 : ℝ} (hlam0 : 1 ≤ lam0)
    (hn₂ : 16 * Real.exp 2 * lam0 * (k : ℝ) ≤ (n₂ : ℝ))
    (hscore : stableCovScoreFromPaired Y lam0 k < k) :
    let γ : ℝ := 8 * Real.exp 2 * lam0 / (n₂ : ℝ)
    let S₁ := stableCovEst (stableCovMatrixFromPaired Y lam0 k)
    let S₂ := stableCovEst (stableCovMatrixFromPaired Y' lam0 k)
    ∃ P : Matrix (Fin d) (Fin d) ℝ, P.PosSemidef ∧ loewnerLE (S₁ - S₂) P ∧
      loewnerLE P (((4 / 15 : ℝ) * γ) • S₁) ∧
      (S₁.posDefInvSqrt * P * S₁.posDefInvSqrt).trace ≤ (4 / 15 : ℝ) * γ := by
  intro γ S₁ S₂
  obtain ⟨i₀, hi₀⟩ := (adjacentDatasets_iff _ _).mp hAdj
  have hagree : ∀ j : Fin n₂, j ≠ i₀ → Y' j = Y j := fun j hj ↦ (hi₀ j hj).symm
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := by
    have : 0 < 16 * Real.exp 2 * lam0 * (k : ℝ) := by positivity
    linarith
  have hinfo := stableCov_loewner_subsetSecondMoment_twoK hk hlam0 hn₂ hscore
  dsimp only at hinfo
  rcases hinfo with ⟨hA₂k_pd, hS₁_pd, hS₁_lb, _⟩
  set S₂k := stableCovSubset Y lam0 k (2 * k)
  set Sk := stableCovSubset Y lam0 k k
  set A₂k := subsetSecondMoment Y S₂k
  have hexp_2k : Real.exp (((2 * k : ℕ) : ℝ) / (k : ℝ)) * lam0 = Real.exp 2 * lam0 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hk_pos.ne']
  have hS₂k_eq : S₂k = largestGoodSubset Y (Real.exp 2 * lam0) := by
    change stableCovSubset Y lam0 k (2 * k) = largestGoodSubset Y (Real.exp 2 * lam0)
    rw [stableCovSubset_def, hexp_2k]
  have hA₂k_maha : ∀ j ∈ S₂k, mahalanobisNormSq A₂k (Y j) ≤ Real.exp 2 * lam0 := by
    have hg := isGoodSubset_largestGoodSubset Y (Real.exp 2 * lam0)
    rcases hg with he | ⟨_, hm⟩
    · have hcard := card_stableCovSubset_ge_of_score_lt (by linarith) hscore
      have hk_lt : k < n₂ := by
        have h1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
        have h16 : (1 : ℝ) < 16 * Real.exp 2 * lam0 := by nlinarith
        have h2 : (k : ℝ) < (n₂ : ℝ) := by nlinarith
        exact Nat.cast_lt.mp h2
      have hSk_ne : (stableCovSubset Y lam0 k k).Nonempty := Finset.card_pos.mp (by omega)
      have hne : S₂k.Nonempty := hSk_ne.mono (stableCovSubset_mono Y (by linarith) k (by omega))
      exact absurd (hS₂k_eq.trans he) hne.ne_empty
    · intro j hj
      change mahalanobisNormSq (subsetSecondMoment Y S₂k) (Y j) ≤ Real.exp 2 * lam0
      rw [hS₂k_eq] at hj ⊢
      exact hm j hj
  set D_top : Finset (Fin n₂) := S₂k \ (Sk.erase i₀)
  let P_mid : Matrix (Fin d) (Fin d) ℝ :=
    (k : ℝ)⁻¹ • ∑ ℓ ∈ Finset.Icc (k + 1) (2 * k - 1),
      if i₀ ∈ stableCovSubset Y lam0 k ℓ then (n₂ : ℝ)⁻¹ • vecOuter (Y i₀) (Y i₀) else 0
  let P_top : Matrix (Fin d) (Fin d) ℝ :=
    (k : ℝ)⁻¹ • ((n₂ : ℝ)⁻¹ • ∑ j ∈ D_top, vecOuter (Y j) (Y j))
  refine ⟨P_mid + P_top, ?_, ?_, ?_, ?_⟩
  · have hPm : P_mid.PosSemidef := by
      refine (posSemidef_sum _ fun ℓ _ ↦ ?_).smul (by positivity)
      split_ifs
      · exact (vecOuter_self_posSemidef (Y i₀)).smul (by positivity)
      · exact PosSemidef.zero
    have hPt : P_top.PosSemidef :=
      ((posSemidef_sum D_top fun j _ ↦ vecOuter_self_posSemidef (Y j)).smul (by positivity)).smul
        (by positivity)
    exact hPm.add hPt
  · have hS₁_eq := stableCovEst_eq_avg_subsetSecondMoment Y lam0 hk
    have hS₂_eq := stableCovEst_eq_avg_subsetSecondMoment Y' lam0 hk
    change loewnerLE (stableCovEst (stableCovMatrixFromPaired Y lam0 k) -
      stableCovEst (stableCovMatrixFromPaired Y' lam0 k)) (P_mid + P_top)
    rw [hS₁_eq, hS₂_eq]
    have hIcc_split₁ : ∑ ℓ ∈ Finset.Icc (k + 1) (2 * k),
        subsetSecondMoment Y (stableCovSubset Y lam0 k ℓ) =
        (∑ ℓ ∈ Finset.Icc (k + 1) (2 * k - 1),
          subsetSecondMoment Y (stableCovSubset Y lam0 k ℓ)) + A₂k := by
      have hmem : 2 * k ∈ Finset.Icc (k + 1) (2 * k) := Finset.mem_Icc.mpr (by omega)
      rw [← Finset.sum_erase_add _ _ hmem]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext ℓ; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    have hIcc_split₂ : ∑ ℓ ∈ Finset.Icc (k + 1) (2 * k),
        subsetSecondMoment Y' (stableCovSubset Y' lam0 k ℓ) =
        subsetSecondMoment Y' (stableCovSubset Y' lam0 k (k + 1)) +
          ∑ ℓ ∈ Finset.Icc (k + 1) (2 * k - 1),
            subsetSecondMoment Y' (stableCovSubset Y' lam0 k (ℓ + 1)) := by
      have hmem : k + 1 ∈ Finset.Icc (k + 1) (2 * k) := Finset.mem_Icc.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ hmem]
      congr 1
      refine Finset.sum_bij (fun ℓ _ ↦ ℓ - 1) ?_ ?_ ?_ ?_
      · intro ℓ hℓ; simp only [Finset.mem_erase, Finset.mem_Icc] at hℓ ⊢; omega
      · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
        simp only [Finset.mem_erase, Finset.mem_Icc] at hℓ₁ hℓ₂; omega
      · intro ℓ hℓ
        refine ⟨ℓ + 1, ?_, by omega⟩
        simp only [Finset.mem_erase, Finset.mem_Icc] at hℓ ⊢; omega
      · intro ℓ hℓ
        simp only [Finset.mem_erase, Finset.mem_Icc] at hℓ
        have hℓ_eq : ℓ - 1 + 1 = ℓ := by omega
        rw [hℓ_eq]
    have hstep_mid : ∀ ℓ ∈ Finset.Icc (k + 1) (2 * k - 1),
        loewnerLE (subsetSecondMoment Y (stableCovSubset Y lam0 k ℓ) -
            subsetSecondMoment Y' (stableCovSubset Y' lam0 k (ℓ + 1)))
          (if i₀ ∈ stableCovSubset Y lam0 k ℓ then (n₂ : ℝ)⁻¹ • vecOuter (Y i₀) (Y i₀) else 0) := by
      intro ℓ hℓ
      have hℓ_lt : ℓ < 2 * k := by rw [Finset.mem_Icc] at hℓ; omega
      have hsub := stableCovSubset_erase_subset_succ hagree hk hlam0 hn₂ hℓ_lt
      have hmono := subsetSecondMoment_mono Y' hsub
      have heqY : subsetSecondMoment Y' ((stableCovSubset Y lam0 k ℓ).erase i₀) =
          subsetSecondMoment Y ((stableCovSubset Y lam0 k ℓ).erase i₀) := by
        rw [subsetSecondMoment_def, subsetSecondMoment_def]
        congr 1; exact Finset.sum_congr rfl fun j hj ↦ by rw [hagree j (Finset.ne_of_mem_erase hj)]
      rw [heqY] at hmono
      have hdiff : subsetSecondMoment Y (stableCovSubset Y lam0 k ℓ) -
          subsetSecondMoment Y ((stableCovSubset Y lam0 k ℓ).erase i₀) =
          if i₀ ∈ stableCovSubset Y lam0 k ℓ then (n₂ : ℝ)⁻¹ • vecOuter (Y i₀) (Y i₀) else 0 := by
        split_ifs with hi
        · rw [subsetSecondMoment_def, subsetSecondMoment_def, ← smul_sub,
            ← Finset.add_sum_erase _ _ hi, add_sub_cancel_right]
        · rw [Finset.erase_eq_of_notMem hi, sub_self]
      rw [loewnerLE_def] at hmono ⊢
      have hrew : (if i₀ ∈ stableCovSubset Y lam0 k ℓ then (n₂ : ℝ)⁻¹ • vecOuter (Y i₀) (Y i₀)
            else 0) -
          (subsetSecondMoment Y (stableCovSubset Y lam0 k ℓ) -
            subsetSecondMoment Y' (stableCovSubset Y' lam0 k (ℓ + 1))) =
          subsetSecondMoment Y' (stableCovSubset Y' lam0 k (ℓ + 1)) -
            subsetSecondMoment Y ((stableCovSubset Y lam0 k ℓ).erase i₀) := by
        rw [← hdiff]; abel
      rw [hrew]; exact hmono
    have hstep_top : loewnerLE (A₂k - subsetSecondMoment Y' (stableCovSubset Y' lam0 k (k + 1)))
        ((n₂ : ℝ)⁻¹ • ∑ j ∈ D_top, vecOuter (Y j) (Y j)) := by
      have hsub := stableCovSubset_erase_subset_succ hagree hk hlam0 hn₂ (by omega : k < 2 * k)
      have hmono := subsetSecondMoment_mono Y' hsub
      have heqY : subsetSecondMoment Y' (Sk.erase i₀) = subsetSecondMoment Y (Sk.erase i₀) := by
        rw [subsetSecondMoment_def, subsetSecondMoment_def]
        congr 1; exact Finset.sum_congr rfl fun j hj ↦ by rw [hagree j (Finset.ne_of_mem_erase hj)]
      rw [heqY] at hmono
      have hSk_sub : Sk.erase i₀ ⊆ S₂k :=
        (Finset.erase_subset i₀ Sk).trans (stableCovSubset_mono Y (by linarith) k (by omega))
      have hdiff : A₂k - subsetSecondMoment Y (Sk.erase i₀) =
          (n₂ : ℝ)⁻¹ • ∑ j ∈ D_top, vecOuter (Y j) (Y j) := by
        rw [show A₂k = subsetSecondMoment Y S₂k from rfl, subsetSecondMoment_def,
          subsetSecondMoment_def, ← smul_sub, ← Finset.sum_sdiff hSk_sub, add_sub_cancel_right]
      rw [loewnerLE_def] at hmono ⊢
      have hrew : (n₂ : ℝ)⁻¹ • ∑ j ∈ D_top, vecOuter (Y j) (Y j) -
          (A₂k - subsetSecondMoment Y' (stableCovSubset Y' lam0 k (k + 1))) =
          subsetSecondMoment Y' (stableCovSubset Y' lam0 k (k + 1)) -
            subsetSecondMoment Y (Sk.erase i₀) := by
        rw [← hdiff]; abel
      rw [hrew]; exact hmono
    rw [hIcc_split₁, hIcc_split₂, loewnerLE_def]
    have hrew : (P_mid + P_top) -
        ((k : ℝ)⁻¹ • ((∑ ℓ ∈ Finset.Icc (k + 1) (2 * k - 1),
          subsetSecondMoment Y (stableCovSubset Y lam0 k ℓ)) + A₂k) -
        (k : ℝ)⁻¹ • (subsetSecondMoment Y' (stableCovSubset Y' lam0 k (k + 1)) +
          ∑ ℓ ∈ Finset.Icc (k + 1) (2 * k - 1),
            subsetSecondMoment Y' (stableCovSubset Y' lam0 k (ℓ + 1)))) =
        (k : ℝ)⁻¹ • ((∑ ℓ ∈ Finset.Icc (k + 1) (2 * k - 1),
          ((if i₀ ∈ stableCovSubset Y lam0 k ℓ then (n₂ : ℝ)⁻¹ • vecOuter (Y i₀) (Y i₀) else 0) -
            (subsetSecondMoment Y (stableCovSubset Y lam0 k ℓ) -
              subsetSecondMoment Y' (stableCovSubset Y' lam0 k (ℓ + 1))))) +
          (((n₂ : ℝ)⁻¹ • ∑ j ∈ D_top, vecOuter (Y j) (Y j)) -
            (A₂k - subsetSecondMoment Y' (stableCovSubset Y' lam0 k (k + 1))))) := by
      dsimp [P_mid, P_top]
      simp only [Finset.sum_sub_distrib, smul_add, smul_sub]; abel
    rw [hrew]
    exact ((posSemidef_sum _ fun ℓ hℓ ↦ hstep_mid ℓ hℓ).add hstep_top).smul
      (inv_nonneg.mpr hk_pos.le)
  · have hP_le_A₂k : loewnerLE (P_mid + P_top) ((2 * Real.exp 2 * lam0 / (n₂ : ℝ)) • A₂k) := by
      have hPm_le : loewnerLE P_mid (((k : ℝ)⁻¹ * ((k - 1 : ℕ) : ℝ) *
          (Real.exp 2 * lam0 / (n₂ : ℝ))) • A₂k) := by
        have hIcc_card : (Finset.Icc (k + 1) (2 * k - 1)).card = k - 1 := by
          rw [Nat.card_Icc]; omega
        have hterm : ∀ ℓ ∈ Finset.Icc (k + 1) (2 * k - 1),
            loewnerLE (if i₀ ∈ stableCovSubset Y lam0 k ℓ then
                (n₂ : ℝ)⁻¹ • vecOuter (Y i₀) (Y i₀) else 0)
              ((Real.exp 2 * lam0 / (n₂ : ℝ)) • A₂k) := fun ℓ hℓ ↦ by
          split_ifs with hi
          · have hi2k : i₀ ∈ S₂k :=
              stableCovSubset_mono Y (by linarith) k (by rw [Finset.mem_Icc] at hℓ; omega) hi
            have h1 : loewnerLE (vecOuter (Y i₀) (Y i₀)) ((Real.exp 2 * lam0) • A₂k) := by
              refine loewnerLE_trans (vecOuter_le_mahalanobisNormSq_smul hA₂k_pd (Y i₀)) ?_
              rw [loewnerLE_def, ← sub_smul]
              exact hA₂k_pd.posSemidef.smul (sub_nonneg.mpr (hA₂k_maha i₀ hi2k))
            rw [loewnerLE_def] at h1 ⊢
            rw [show (Real.exp 2 * lam0 / (n₂ : ℝ)) • A₂k - (n₂ : ℝ)⁻¹ • vecOuter (Y i₀) (Y i₀) =
                (n₂ : ℝ)⁻¹ • ((Real.exp 2 * lam0) • A₂k - vecOuter (Y i₀) (Y i₀)) by
              rw [smul_sub, smul_smul, div_eq_inv_mul]]
            exact h1.smul (inv_nonneg.mpr hn₂_pos.le)
          · rw [loewnerLE_def, sub_zero]; exact hA₂k_pd.posSemidef.smul (by positivity)
        rw [loewnerLE_def]
        have hrew : ((k : ℝ)⁻¹ * ((k - 1 : ℕ) : ℝ) * (Real.exp 2 * lam0 / (n₂ : ℝ))) • A₂k - P_mid =
            (k : ℝ)⁻¹ • ∑ ℓ ∈ Finset.Icc (k + 1) (2 * k - 1),
              ((Real.exp 2 * lam0 / (n₂ : ℝ)) • A₂k -
                if i₀ ∈ stableCovSubset Y lam0 k ℓ then
                  (n₂ : ℝ)⁻¹ • vecOuter (Y i₀) (Y i₀) else 0) := by
          dsimp [P_mid]
          rw [Finset.sum_sub_distrib, Finset.sum_const, hIcc_card, smul_sub,
            ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
        rw [hrew]
        exact (posSemidef_sum _ fun ℓ hℓ ↦ hterm ℓ hℓ).smul (inv_nonneg.mpr hk_pos.le)
      have hDtop_card : D_top.card ≤ k := by
        have hcard_Sk : n₂ - (k - 1) ≤ Sk.card :=
          card_stableCovSubset_ge_of_score_lt (by linarith) hscore
        have hSk_sub : Sk.erase i₀ ⊆ S₂k :=
          (Finset.erase_subset i₀ Sk).trans (stableCovSubset_mono Y (by linarith) k (by omega))
        have hS₂k_le : S₂k.card ≤ n₂ := by simpa using Finset.card_le_univ S₂k
        have herase := Finset.pred_card_le_card_erase (s := Sk) (a := i₀)
        rw [show D_top = S₂k \ (Sk.erase i₀) from rfl, Finset.card_sdiff,
          Finset.inter_eq_left.mpr hSk_sub]
        omega
      have hPt_le : loewnerLE P_top (((k : ℝ)⁻¹ * (D_top.card : ℝ) *
          (Real.exp 2 * lam0 / (n₂ : ℝ))) • A₂k) := by
        have hterm : ∀ j ∈ D_top,
            loewnerLE (vecOuter (Y j) (Y j)) ((Real.exp 2 * lam0) • A₂k) := fun j hj ↦ by
          have hj2k : j ∈ S₂k := (Finset.mem_sdiff.mp hj).1
          refine loewnerLE_trans (vecOuter_le_mahalanobisNormSq_smul hA₂k_pd (Y j)) ?_
          rw [loewnerLE_def, ← sub_smul]
          exact hA₂k_pd.posSemidef.smul (sub_nonneg.mpr (hA₂k_maha j hj2k))
        rw [loewnerLE_def]
        have hrew : ((k : ℝ)⁻¹ * (D_top.card : ℝ) * (Real.exp 2 * lam0 / (n₂ : ℝ))) • A₂k - P_top =
            (k : ℝ)⁻¹ • ((n₂ : ℝ)⁻¹ • ∑ j ∈ D_top,
              ((Real.exp 2 * lam0) • A₂k - vecOuter (Y j) (Y j))) := by
          dsimp [P_top]
          rw [Finset.sum_sub_distrib, Finset.sum_const, smul_sub, smul_sub,
            ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, smul_smul, smul_smul, div_eq_inv_mul]
          congr 1; congr 1; ring
        rw [hrew]
        exact ((posSemidef_sum D_top fun j hj ↦ hterm j hj).smul (inv_nonneg.mpr hn₂_pos.le)).smul
          (inv_nonneg.mpr hk_pos.le)
      have hsum_coeff : (k : ℝ)⁻¹ * ((k - 1 : ℕ) : ℝ) * (Real.exp 2 * lam0 / (n₂ : ℝ)) +
          (k : ℝ)⁻¹ * (D_top.card : ℝ) * (Real.exp 2 * lam0 / (n₂ : ℝ)) ≤
          2 * Real.exp 2 * lam0 / (n₂ : ℝ) := by
        have hc1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le k 1)
        have hc2 : (D_top.card : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hDtop_card
        have hfac : 0 ≤ Real.exp 2 * lam0 / (n₂ : ℝ) := by positivity
        calc (k : ℝ)⁻¹ * ((k - 1 : ℕ) : ℝ) * (Real.exp 2 * lam0 / (n₂ : ℝ)) +
              (k : ℝ)⁻¹ * (D_top.card : ℝ) * (Real.exp 2 * lam0 / (n₂ : ℝ))
          _ = (k : ℝ)⁻¹ * (((k - 1 : ℕ) : ℝ) + (D_top.card : ℝ)) *
                (Real.exp 2 * lam0 / (n₂ : ℝ)) := by ring
          _ ≤ (k : ℝ)⁻¹ * ((k : ℝ) + (k : ℝ)) * (Real.exp 2 * lam0 / (n₂ : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hk_pos.le)) hfac
          _ = 2 * Real.exp 2 * lam0 / (n₂ : ℝ) := by field_simp [hk_pos.ne']; ring
      have hadd : loewnerLE (P_mid + P_top)
          ((((k : ℝ)⁻¹ * ((k - 1 : ℕ) : ℝ) * (Real.exp 2 * lam0 / (n₂ : ℝ))) +
            ((k : ℝ)⁻¹ * (D_top.card : ℝ) * (Real.exp 2 * lam0 / (n₂ : ℝ)))) • A₂k) := by
        rw [loewnerLE_def, add_smul]
        rw [show ((k : ℝ)⁻¹ * ((k - 1 : ℕ) : ℝ) * (Real.exp 2 * lam0 / (n₂ : ℝ))) • A₂k +
            ((k : ℝ)⁻¹ * (D_top.card : ℝ) * (Real.exp 2 * lam0 / (n₂ : ℝ))) • A₂k -
            (P_mid + P_top) =
            (((k : ℝ)⁻¹ * ((k - 1 : ℕ) : ℝ) * (Real.exp 2 * lam0 / (n₂ : ℝ))) • A₂k - P_mid) +
            (((k : ℝ)⁻¹ * (D_top.card : ℝ) * (Real.exp 2 * lam0 / (n₂ : ℝ))) • A₂k - P_top) by
          abel]
        exact hPm_le.add hPt_le
      refine loewnerLE_trans hadd ?_
      rw [loewnerLE_def, ← sub_smul]
      exact hA₂k_pd.posSemidef.smul (sub_nonneg.mpr hsum_coeff)
    have hA₂k_le_S₁ : loewnerLE A₂k ((16 / 15 : ℝ) • S₁) := by
      rw [loewnerLE_def] at hS₁_lb ⊢
      rw [show (16 / 15 : ℝ) • S₁ - A₂k = (16 / 15 : ℝ) • (S₁ - (15 / 16 : ℝ) • A₂k) by
        rw [smul_sub, smul_smul]; norm_num]
      exact hS₁_lb.smul (by norm_num)
    refine loewnerLE_trans hP_le_A₂k ?_
    rw [loewnerLE_def]
    have hcoeff : (4 / 15 : ℝ) * γ = (2 * Real.exp 2 * lam0 / (n₂ : ℝ)) * (16 / 15 : ℝ) := by
      dsimp [γ]; ring
    rw [hcoeff, mul_smul, ← smul_sub]
    exact hA₂k_le_S₁.smul (by positivity)
  · have htr_vecOuter : ∀ j ∈ S₂k,
        (S₁.posDefInvSqrt * vecOuter (Y j) (Y j) * S₁.posDefInvSqrt).trace ≤
          (16 / 15 : ℝ) * (Real.exp 2 * lam0) := fun j hj ↦ by
      have htr_eq : (S₁.posDefInvSqrt * vecOuter (Y j) (Y j) * S₁.posDefInvSqrt).trace =
          mahalanobisNormSq S₁ (Y j) := by
        rw [mahalanobisNormSq_eq_dotProduct_inv_mulVec hS₁_pd, Matrix.trace_mul_cycle,
          hS₁_pd.posDefInvSqrt_mul_self]
        have hinv_symm : S₁⁻¹.IsSymm := isHermitian_iff_isSymm.mp hS₁_pd.inv.1
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecOuter_apply, dotProduct,
          Matrix.mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [show S₁⁻¹ b a = S₁⁻¹ a b from congrFun (congrFun hinv_symm.eq a) b]; ring
      rw [htr_eq]
      have h1 := mahalanobisNormSq_antitone_posDef (hA₂k_pd.smul (by norm_num : (0 : ℝ) < 15 / 16))
        hS₁_pd hS₁_lb (Y j)
      have hsmul : mahalanobisNormSq ((15 / 16 : ℝ) • A₂k) (Y j) =
          (16 / 15 : ℝ) * mahalanobisNormSq A₂k (Y j) := by
        rw [mahalanobisNormSq_eq_dotProduct_inv_mulVec (hA₂k_pd.smul (by norm_num)),
          mahalanobisNormSq_eq_dotProduct_inv_mulVec hA₂k_pd]
        have hinv : ((15 / 16 : ℝ) • A₂k)⁻¹ = (16 / 15 : ℝ) • A₂k⁻¹ := by
          have hunit : IsUnit A₂k.det := isUnit_iff_ne_zero.mpr hA₂k_pd.det_pos.ne'
          refine Matrix.inv_eq_right_inv ?_
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          norm_num [Matrix.mul_nonsing_inv A₂k hunit]
        rw [hinv, smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [hsmul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hA₂k_maha j hj) (by norm_num))
    have htr_Pm : (S₁.posDefInvSqrt * P_mid * S₁.posDefInvSqrt).trace ≤
        (k : ℝ)⁻¹ * ((k - 1 : ℕ) : ℝ) * ((16 / 15 : ℝ) * (Real.exp 2 * lam0 / (n₂ : ℝ))) := by
      dsimp [P_mid]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
      have hIcc_card : (Finset.Icc (k + 1) (2 * k - 1)).card = k - 1 := by
        rw [Nat.card_Icc]; omega
      calc (k : ℝ)⁻¹ * ∑ ℓ ∈ Finset.Icc (k + 1) (2 * k - 1),
            (S₁.posDefInvSqrt *
              (if i₀ ∈ stableCovSubset Y lam0 k ℓ then (n₂ : ℝ)⁻¹ • vecOuter (Y i₀) (Y i₀) else 0) *
              S₁.posDefInvSqrt).trace
        _ ≤ (k : ℝ)⁻¹ * ∑ _ℓ ∈ Finset.Icc (k + 1) (2 * k - 1),
              ((16 / 15 : ℝ) * (Real.exp 2 * lam0 / (n₂ : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ hℓ ↦ ?_)
            (inv_nonneg.mpr hk_pos.le)
          split_ifs with hi
          · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
            have hi2k : i₀ ∈ S₂k :=
              stableCovSubset_mono Y (by linarith) k (by rw [Finset.mem_Icc] at hℓ; omega) hi
            have hb := htr_vecOuter i₀ hi2k
            calc (n₂ : ℝ)⁻¹ * (S₁.posDefInvSqrt * vecOuter (Y i₀) (Y i₀) * S₁.posDefInvSqrt).trace
              _ ≤ (n₂ : ℝ)⁻¹ * ((16 / 15 : ℝ) * (Real.exp 2 * lam0)) :=
                mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hn₂_pos.le)
              _ = (16 / 15 : ℝ) * (Real.exp 2 * lam0 / (n₂ : ℝ)) := by ring
          · simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero]; positivity
        _ = (k : ℝ)⁻¹ * ((k - 1 : ℕ) : ℝ) * ((16 / 15 : ℝ) * (Real.exp 2 * lam0 / (n₂ : ℝ))) := by
          rw [Finset.sum_const, hIcc_card, nsmul_eq_mul]; ring
    have hDtop_card : D_top.card ≤ k := by
      have hcard_Sk : n₂ - (k - 1) ≤ Sk.card :=
        card_stableCovSubset_ge_of_score_lt (by linarith) hscore
      have hSk_sub : Sk.erase i₀ ⊆ S₂k :=
        (Finset.erase_subset i₀ Sk).trans (stableCovSubset_mono Y (by linarith) k (by omega))
      have hS₂k_le : S₂k.card ≤ n₂ := by simpa using Finset.card_le_univ S₂k
      have herase := Finset.pred_card_le_card_erase (s := Sk) (a := i₀)
      rw [show D_top = S₂k \ (Sk.erase i₀) from rfl, Finset.card_sdiff,
        Finset.inter_eq_left.mpr hSk_sub]
      omega
    have htr_Pt : (S₁.posDefInvSqrt * P_top * S₁.posDefInvSqrt).trace ≤
        (k : ℝ)⁻¹ * (D_top.card : ℝ) * ((16 / 15 : ℝ) * (Real.exp 2 * lam0 / (n₂ : ℝ))) := by
      dsimp [P_top]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
      calc (k : ℝ)⁻¹ * ((n₂ : ℝ)⁻¹ * ∑ j ∈ D_top,
            (S₁.posDefInvSqrt * vecOuter (Y j) (Y j) * S₁.posDefInvSqrt).trace)
        _ ≤ (k : ℝ)⁻¹ * ((n₂ : ℝ)⁻¹ * ∑ _j ∈ D_top, ((16 / 15 : ℝ) * (Real.exp 2 * lam0))) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦
              htr_vecOuter j (Finset.mem_sdiff.mp hj).1) (inv_nonneg.mpr hn₂_pos.le))
            (inv_nonneg.mpr hk_pos.le)
        _ = (k : ℝ)⁻¹ * (D_top.card : ℝ) * ((16 / 15 : ℝ) * (Real.exp 2 * lam0 / (n₂ : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
    have hc1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le k 1)
    have hc2 : (D_top.card : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hDtop_card
    calc (S₁.posDefInvSqrt * P_mid * S₁.posDefInvSqrt).trace +
          (S₁.posDefInvSqrt * P_top * S₁.posDefInvSqrt).trace
      _ ≤ (k : ℝ)⁻¹ * (((k - 1 : ℕ) : ℝ) + (D_top.card : ℝ)) *
            ((16 / 15 : ℝ) * (Real.exp 2 * lam0 / (n₂ : ℝ))) := by linarith
      _ ≤ (k : ℝ)⁻¹ * ((k : ℝ) + (k : ℝ)) * ((16 / 15 : ℝ) * (Real.exp 2 * lam0 / (n₂ : ℝ))) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hk_pos.le)) (by positivity)
      _ = (4 / 15 : ℝ) * γ := by dsimp [γ]; field_simp [hk_pos.ne']; ring

/-- **Lemma 3.1 (`\label{lem:stable_cov}`, Lemma 11 from Brown–Hopkins–Smith 2023)**:
stability of `StableCov` on adjacent $d$-dimensional datasets $X, X'$ of size $2 n_2$ when both
scores are strictly less than $k$ and $n_2 \ge 16 e^2 \lambda_0 k$. -/
theorem stable_cov {n₂ d k : ℕ} (hk : 1 ≤ k) {lam0 : ℝ} (hlam0 : 1 ≤ lam0)
    (hn₂ : 16 * Real.exp 2 * lam0 * (k : ℝ) ≤ (n₂ : ℝ))
    {X X' : Fin (2 * n₂) → EuclideanSpace ℝ (Fin d)} (hAdj : AdjacentDatasets X X')
    (hscore₁ : (stableCov X lam0 k).2 < k) (hscore₂ : (stableCov X' lam0 k).2 < k) :
    let γ : ℝ := 8 * Real.exp 2 * lam0 / (n₂ : ℝ)
    let S₁ := stableCovEst (stableCov X lam0 k).1
    let S₂ := stableCovEst (stableCov X' lam0 k).1
    S₁.PosDef ∧ S₂.PosDef ∧
      loewnerLE ((1 - γ) • S₁) S₂ ∧ loewnerLE S₂ ((1 - γ)⁻¹ • S₁) ∧
      (S₁.posDefInvSqrt * S₂ * S₁.posDefInvSqrt - 1).traceNorm ≤ (1 + 2 * γ) * γ ∧
      (S₂.posDefInvSqrt * S₁ * S₂.posDefInvSqrt - 1).traceNorm ≤ (1 + 2 * γ) * γ := by
  intro γ S₁ S₂
  have hPAdj := adjacentDatasets_pairedDataset hAdj
  have hS₁_pd := stableCov_posDef_of_score_lt hk hlam0 hn₂ hscore₁
  have hS₂_pd := stableCov_posDef_of_score_lt hk hlam0 hn₂ hscore₂
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := by
    have : 0 < 16 * Real.exp 2 * lam0 * (k : ℝ) := by positivity
    linarith
  have hγ_nn : 0 ≤ γ := by dsimp [γ]; positivity
  have hγ_half : γ ≤ 1 / 2 := by
    dsimp [γ]
    rw [div_le_iff₀ hn₂_pos]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    nlinarith [Real.exp_pos 2]
  have h1γ_pos : 0 < 1 - γ := by linarith
  obtain ⟨P, hP_psd, hS₁₂_P, hP_le, htrP⟩ :=
    stableCov_sub_exists_psd_dom hPAdj hk hlam0 hn₂ hscore₁
  obtain ⟨Q, hQ_psd, hS₂₁_Q, hQ_le, htrQ⟩ :=
    stableCov_sub_exists_psd_dom hPAdj.symm hk hlam0 hn₂ hscore₂
  have hloew1 : loewnerLE ((1 - γ) • S₁) S₂ := by
    have hstep : loewnerLE (S₁ - S₂) (γ • S₁) := by
      refine loewnerLE_trans hS₁₂_P (loewnerLE_trans hP_le ?_)
      rw [loewnerLE_def]
      change (γ • S₁ - ((4 / 15 : ℝ) * γ) • S₁).PosSemidef
      rw [← sub_smul]
      exact hS₁_pd.posSemidef.smul (by linarith)
    rw [loewnerLE_def] at hstep ⊢
    have hrew : S₂ - (1 - γ) • S₁ = γ • S₁ - (S₁ - S₂) := by
      rw [sub_smul, one_smul]; abel
    rw [hrew]; exact hstep
  have hloew2' : loewnerLE ((1 - γ) • S₂) S₁ := by
    have hstep : loewnerLE (S₂ - S₁) (γ • S₂) := by
      refine loewnerLE_trans hS₂₁_Q (loewnerLE_trans hQ_le ?_)
      rw [loewnerLE_def]
      change (γ • S₂ - ((4 / 15 : ℝ) * γ) • S₂).PosSemidef
      rw [← sub_smul]
      exact hS₂_pd.posSemidef.smul (by linarith)
    rw [loewnerLE_def] at hstep ⊢
    have hrew : S₁ - (1 - γ) • S₂ = γ • S₂ - (S₂ - S₁) := by
      rw [sub_smul, one_smul]; abel
    rw [hrew]; exact hstep
  have hloew2 : loewnerLE S₂ ((1 - γ)⁻¹ • S₁) := by
    rw [loewnerLE_def] at hloew2' ⊢
    rw [show (1 - γ)⁻¹ • S₁ - S₂ = (1 - γ)⁻¹ • (S₁ - (1 - γ) • S₂) by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ h1γ_pos.ne', one_smul]]
    exact hloew2'.smul (inv_nonneg.mpr h1γ_pos.le)
  have htr_bound : ∀ {A B PA PB : Matrix (Fin d) (Fin d) ℝ},
      A.PosDef → B.PosDef → PA.PosSemidef → PB.PosSemidef →
      loewnerLE ((1 - γ) • B) A →
      loewnerLE (A - B) PA → loewnerLE (B - A) PB →
      (A.posDefInvSqrt * PA * A.posDefInvSqrt).trace ≤ (4 / 15 : ℝ) * γ →
      (B.posDefInvSqrt * PB * B.posDefInvSqrt).trace ≤ (4 / 15 : ℝ) * γ →
      (A.posDefInvSqrt * B * A.posDefInvSqrt - 1).traceNorm ≤ (1 + 2 * γ) * γ := by
    intro A B PA PB hA hB hPA hPB hBA hAB_PA hBA_PB htrPA htrPB
    let M := A.posDefInvSqrt * B * A.posDefInvSqrt - 1
    have hM_eq : M = A.posDefInvSqrt * (B - A) * A.posDefInvSqrt := by
      dsimp [M]
      rw [Matrix.mul_sub, Matrix.sub_mul, posDefInvSqrt_mul_self_mul_posDefInvSqrt hA]
    have hM_symm : M.IsSymm := by
      rw [hM_eq]
      have hS := hA.isSymm_posDefInvSqrt
      have hBA_s : (B - A).IsSymm :=
        (isHermitian_iff_isSymm.mp hB.1).sub (isHermitian_iff_isSymm.mp hA.1)
      simp only [Matrix.IsSymm, Matrix.transpose_mul, hS.eq, hBA_s.eq, Matrix.mul_assoc]
    have hM_le : loewnerLE M (A.posDefInvSqrt * PB * A.posDefInvSqrt) := by
      rw [hM_eq]
      simpa only [hA.isSymm_posDefInvSqrt.eq] using
        loewnerLE_conjTranspose_mul_mul hBA_PB A.posDefInvSqrt
    have hnegM_le : loewnerLE (-M) (A.posDefInvSqrt * PA * A.posDefInvSqrt) := by
      have hneg : -M = A.posDefInvSqrt * (A - B) * A.posDefInvSqrt := by
        rw [hM_eq, ← Matrix.neg_mul, ← Matrix.mul_neg, neg_sub]
      rw [hneg]
      simpa only [hA.isSymm_posDefInvSqrt.eq] using
        loewnerLE_conjTranspose_mul_mul hAB_PA A.posDefInvSqrt
    have hPA_psd' : (A.posDefInvSqrt * PA * A.posDefInvSqrt).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial, hA.isSymm_posDefInvSqrt.eq] using
        hPA.conjTranspose_mul_mul_same A.posDefInvSqrt
    have hPB_psd' : (A.posDefInvSqrt * PB * A.posDefInvSqrt).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial, hA.isSymm_posDefInvSqrt.eq] using
        hPB.conjTranspose_mul_mul_same A.posDefInvSqrt
    have hinv_le : loewnerLE A⁻¹ ((1 - γ)⁻¹ • B⁻¹) := by
      have h1 := (loewnerLE_iff_inv_le_inv (hB.smul h1γ_pos) hA).mp hBA
      have hinvB : ((1 - γ) • B)⁻¹ = (1 - γ)⁻¹ • B⁻¹ := by
        have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB.det_pos.ne'
        refine Matrix.inv_eq_right_inv ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ h1γ_pos.ne', one_smul,
          Matrix.mul_nonsing_inv B hunit]
      rwa [hinvB] at h1
    have htrPB_A : (A.posDefInvSqrt * PB * A.posDefInvSqrt).trace ≤
        (1 - γ)⁻¹ * (B.posDefInvSqrt * PB * B.posDefInvSqrt).trace := by
      have hrewA : (A.posDefInvSqrt * PB * A.posDefInvSqrt).trace =
          (PB.covSqrt * A⁻¹ * PB.covSqrt).trace := by
        calc (A.posDefInvSqrt * PB * A.posDefInvSqrt).trace
          _ = (PB * (A.posDefInvSqrt * A.posDefInvSqrt)).trace := by
            rw [Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
          _ = (PB.covSqrt * PB.covSqrt * A⁻¹).trace := by
            rw [hA.posDefInvSqrt_mul_self, hPB.covSqrt_mul_self]
          _ = (PB.covSqrt * A⁻¹ * PB.covSqrt).trace := by
            rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
      have hrewB : (B.posDefInvSqrt * PB * B.posDefInvSqrt).trace =
          (PB.covSqrt * B⁻¹ * PB.covSqrt).trace := by
        calc (B.posDefInvSqrt * PB * B.posDefInvSqrt).trace
          _ = (PB * (B.posDefInvSqrt * B.posDefInvSqrt)).trace := by
            rw [Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
          _ = (PB.covSqrt * PB.covSqrt * B⁻¹).trace := by
            rw [hB.posDefInvSqrt_mul_self, hPB.covSqrt_mul_self]
          _ = (PB.covSqrt * B⁻¹ * PB.covSqrt).trace := by
            rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
      rw [hrewA, hrewB]
      have hconj := loewnerLE_conjTranspose_mul_mul hinv_le PB.covSqrt
      rw [(isSymm_covSqrt PB).eq, Matrix.mul_smul, Matrix.smul_mul] at hconj
      have hnn : 0 ≤ ((1 - γ)⁻¹ • (PB.covSqrt * B⁻¹ * PB.covSqrt) -
          PB.covSqrt * A⁻¹ * PB.covSqrt).trace := hconj.trace_nonneg
      rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at hnn
      linarith
    have hinv_le2 : (1 - γ)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ h1γ_pos zero_lt_two]; linarith
    calc M.traceNorm
      _ ≤ (A.posDefInvSqrt * PB * A.posDefInvSqrt).trace +
            (A.posDefInvSqrt * PA * A.posDefInvSqrt).trace :=
        traceNorm_le_trace_add_trace_of_loewner hM_symm hPB_psd' hPA_psd' hM_le hnegM_le
      _ ≤ (1 - γ)⁻¹ * (B.posDefInvSqrt * PB * B.posDefInvSqrt).trace + (4 / 15 : ℝ) * γ :=
        add_le_add htrPB_A htrPA
      _ ≤ 2 * ((4 / 15 : ℝ) * γ) + (4 / 15 : ℝ) * γ := by
        have hB_psd : (B.posDefInvSqrt * PB * B.posDefInvSqrt).PosSemidef := by
          simpa only [conjTranspose_eq_transpose_of_trivial, hB.isSymm_posDefInvSqrt.eq] using
            hPB.conjTranspose_mul_mul_same B.posDefInvSqrt
        have h1 : 0 ≤ (B.posDefInvSqrt * PB * B.posDefInvSqrt).trace := hB_psd.trace_nonneg
        nlinarith
      _ ≤ (1 + 2 * γ) * γ := by nlinarith
  exact ⟨hS₁_pd, hS₂_pd, hloew1, hloew2,
    htr_bound hS₁_pd hS₂_pd hP_psd hQ_psd hloew2' hS₁₂_P hS₂₁_Q htrP htrQ,
    htr_bound hS₂_pd hS₁_pd hQ_psd hP_psd hloew1 hS₂₁_Q hS₁₂_P htrQ htrP⟩

end StableCovStability


end Papers.arxiv_2503_01766
end

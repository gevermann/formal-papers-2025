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

public import Papers.arxiv_2503_01766.ConcentrationFacts
public import Papers.arxiv_2503_01766.DivergenceAndPrivacy
public import Papers.arxiv_2503_01766.EstimatorDefs
public import Papers.arxiv_2503_01766.LinearAlgebra

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Stable Mean Estimator Stability, Score Sensitivity, and Degree Representativeness

This module formalizes the stability and score-sensitivity guarantees of `StableMean` (Lemma 3.3
`\label{lem:stable_mean}`, together with the `StableMean` score sensitivity used in Lemma 3.5
`\label{lem:stable_conditions_ptr}`) and the high-probability degree-representativeness bound for a
uniformly sampled reference set $R \subseteq [n_1]$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_01766.stableMeanSubset_mono`,
  `Papers.arxiv_2503_01766.stableMeanScore_le`,
  `Papers.arxiv_2503_01766.stableMeanCount_le`,
  `Papers.arxiv_2503_01766.stableMeanWeight_nonneg`,
  `Papers.arxiv_2503_01766.sum_stableMeanWeight`,
  `Papers.arxiv_2503_01766.card_stableMeanSubset_ge_of_score_lt`,
  `Papers.arxiv_2503_01766.stableMeanNormConst_ge_of_score_lt`.
- `Papers.arxiv_2503_01766.mahalanobisNormSq_le_of_loewnerLE`,
  `Papers.arxiv_2503_01766.inv_one_sub_le_exp_inv`,
  `Papers.arxiv_2503_01766.stableMeanSubset_erase_subset_succ_of_eq_cov`,
  `Papers.arxiv_2503_01766.stableMeanSubset_erase_subset_succ_of_loewner`,
  `Papers.arxiv_2503_01766.stableMeanScore_sensitivity_of_eq_cov`,
  `Papers.arxiv_2503_01766.stableMeanScore_sensitivity_of_loewner`.
- `Papers.arxiv_2503_01766.stable_mean` (Lemma 3.3).
- `Papers.arxiv_2503_01766.isProbabilityMeasure_uniformRefSetMeasure`,
  `Papers.arxiv_2503_01766.prob_not_isDegreeRepresentative_le`.

## Source correspondence

- `bhs23_failure.tex`: Definition 3.2 (lines 95–108),
  Lemma 3.3 (lines 112–132), and the `StableMean` sensitivity component of Lemma 3.5
  (lines 151–169).
- `bhs23_details.tex`: Algorithms 5 and 6 (lines 67–105).
- `sampling_algo.tex`: degree-representativeness probability bound
  in the proof of Theorem 4.23 (line 1030).

## Formalization Notes

None. Note that `stable_mean` proves the conclusion of Lemma 3.3 using only `6 * k < R.card` (the
degree-representativeness hypotheses are not required once $|R| > 6 k$), strictly generalizing the
source statement.
-/

@[expose] public section
noncomputable section

open InformationTheory Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2503_01766

/-! ### 1. Monotonicity, Weights, and Score Bounds for `StableMean` -/

section StableMeanMonotonicity

/-- Monotonicity of the nested cores $S_\ell$ in `StableMean` (Algorithm 5). -/
theorem stableMeanSubset_mono {n₁ d k : ℕ} (X : Fin n₁ → EuclideanSpace ℝ (Fin d))
    (S_cov : Matrix (Fin d) (Fin d) ℝ) {lam0 : ℝ} (hlam0 : 0 ≤ lam0) (R : Finset (Fin n₁))
    {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) :
    stableMeanSubset X S_cov lam0 k R ℓ₁ ⊆ stableMeanSubset X S_cov lam0 k R ℓ₂ := by
  intro i hi
  rw [stableMeanSubset_def, mem_largestCore] at hi ⊢
  have hrad : Real.exp ((ℓ₁ : ℝ) / (k : ℝ)) * lam0 ≤ Real.exp ((ℓ₂ : ℝ) / (k : ℝ)) * lam0 :=
    mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hℓ) (Nat.cast_nonneg k)))
      hlam0
  have hnb : mahalanobisRefNeighbors X S_cov (Real.exp ((ℓ₁ : ℝ) / (k : ℝ)) * lam0) R i ⊆
      mahalanobisRefNeighbors X S_cov (Real.exp ((ℓ₂ : ℝ) / (k : ℝ)) * lam0) R i := by
    intro j hj
    rw [mem_mahalanobisRefNeighbors] at hj ⊢
    exact ⟨hj.1, hj.2.trans hrad⟩
  have hcard : (mahalanobisRefNeighbors X S_cov (Real.exp ((ℓ₁ : ℝ) / (k : ℝ)) * lam0) R i).card ≤
      (mahalanobisRefNeighbors X S_cov (Real.exp ((ℓ₂ : ℝ) / (k : ℝ)) * lam0) R i).card :=
    Finset.card_le_card hnb
  have htau : R.card - ℓ₂ ≤ R.card - ℓ₁ := Nat.sub_le_sub_left hℓ R.card
  exact htau.trans (hi.trans hcard)

/-- `stableMeanScore` is always at most $k$. -/
theorem stableMeanScore_le {n₁ d : ℕ} (X : Fin n₁ → EuclideanSpace ℝ (Fin d))
    (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam0 : ℝ) (k : ℕ) (R : Finset (Fin n₁)) :
    stableMeanScore X S_cov lam0 k R ≤ k := by
  rw [stableMeanScore_def]
  exact min_le_left _ _

/-- Every unnormalized count $c_i$ in `StableMean` is at most $k$. -/
theorem stableMeanCount_le {n₁ d : ℕ} (X : Fin n₁ → EuclideanSpace ℝ (Fin d))
    (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam0 : ℝ) (k : ℕ) (R : Finset (Fin n₁)) (i : Fin n₁) :
    stableMeanCount X S_cov lam0 k R i ≤ k := by
  rw [stableMeanCount_def]
  calc ∑ ℓ ∈ Finset.Icc (k + 1) (2 * k),
        if i ∈ stableMeanSubset X S_cov lam0 k R ℓ then 1 else 0
    _ ≤ ∑ _ℓ ∈ Finset.Icc (k + 1) (2 * k), 1 := Finset.sum_le_sum fun ℓ _ ↦ by split_ifs <;> omega
    _ = (Finset.Icc (k + 1) (2 * k)).card := by simp
    _ ≤ k := by rw [Nat.card_Icc]; omega

/-- Normalized weights $v_i$ of `StableMean` are nonnegative. -/
theorem stableMeanWeight_nonneg {n₁ d : ℕ} (X : Fin n₁ → EuclideanSpace ℝ (Fin d))
    (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam0 : ℝ) (k : ℕ) (R : Finset (Fin n₁)) (i : Fin n₁) :
    0 ≤ stableMeanWeight X S_cov lam0 k R i := by
  rw [stableMeanWeight_def]
  split_ifs
  · exact le_rfl
  · positivity

/-- Whenever the normalizing constant $Z$ is positive, the weights $v_i$ sum to $1$. -/
theorem sum_stableMeanWeight {n₁ d : ℕ} (X : Fin n₁ → EuclideanSpace ℝ (Fin d))
    (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam0 : ℝ) (k : ℕ) (R : Finset (Fin n₁))
    (hZ : 0 < stableMeanNormConst X S_cov lam0 k R) :
    ∑ i : Fin n₁, stableMeanWeight X S_cov lam0 k R i = 1 := by
  have hZ0 : stableMeanNormConst X S_cov lam0 k R ≠ 0 := hZ.ne'
  have hZr : (stableMeanNormConst X S_cov lam0 k R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hZ0
  simp only [stableMeanWeight_def, ite_eq_right hZ0, ← Finset.sum_div]
  rw [div_eq_one_iff_eq hZr, stableMeanNormConst_def, Nat.cast_sum]

/-- If `stableMeanScore < k`, then $|S_k| \ge n_1 - (k - 1)$. -/
theorem card_stableMeanSubset_ge_of_score_lt {n₁ d k : ℕ}
    {X : Fin n₁ → EuclideanSpace ℝ (Fin d)} {S_cov : Matrix (Fin d) (Fin d) ℝ}
    {lam0 : ℝ} (hlam0 : 0 ≤ lam0) {R : Finset (Fin n₁)}
    (hscore : stableMeanScore X S_cov lam0 k R < k) :
    n₁ - (k - 1) ≤ (stableMeanSubset X S_cov lam0 k R k).card := by
  rw [stableMeanScore_def, min_lt_iff] at hscore
  rcases hscore with hlt | hlt
  · exact absurd hlt (lt_irrefl k)
  · rw [Finset.inf'_lt_iff] at hlt
    rcases hlt with ⟨ℓ, hℓ_mem, hℓ_lt⟩
    have hℓ_le : ℓ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ_mem)
    have hsub : (stableMeanSubset X S_cov lam0 k R ℓ).card ≤
        (stableMeanSubset X S_cov lam0 k R k).card :=
      Finset.card_le_card (stableMeanSubset_mono X S_cov hlam0 R hℓ_le)
    omega

/-- If `stableMeanScore < k`, then the normalizing constant satisfies
$Z \ge k (n_1 - (k - 1))$. -/
theorem stableMeanNormConst_ge_of_score_lt {n₁ d k : ℕ}
    {X : Fin n₁ → EuclideanSpace ℝ (Fin d)} {S_cov : Matrix (Fin d) (Fin d) ℝ}
    {lam0 : ℝ} (hlam0 : 0 ≤ lam0) {R : Finset (Fin n₁)}
    (hscore : stableMeanScore X S_cov lam0 k R < k) :
    k * (n₁ - (k - 1)) ≤ stableMeanNormConst X S_cov lam0 k R := by
  have hk_pos : 1 ≤ k := by omega
  have hcard_Sk := card_stableMeanSubset_ge_of_score_lt hlam0 hscore
  have hcount : ∀ i ∈ stableMeanSubset X S_cov lam0 k R k,
      stableMeanCount X S_cov lam0 k R i = k := fun i hi ↦ by
    rw [stableMeanCount_def]
    have hall : ∀ ℓ ∈ Finset.Icc (k + 1) (2 * k),
        (if i ∈ stableMeanSubset X S_cov lam0 k R ℓ then 1 else 0) = 1 := fun ℓ hℓ ↦ by
      rw [Finset.mem_Icc] at hℓ
      exact ite_eq_left (stableMeanSubset_mono X S_cov hlam0 R (by omega) hi)
    rw [Finset.sum_congr rfl hall, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc]; omega
  rw [stableMeanNormConst_def]
  calc k * (n₁ - (k - 1))
    _ ≤ (stableMeanSubset X S_cov lam0 k R k).card * k := by
      rw [mul_comm]; exact Nat.mul_le_mul_right k hcard_Sk
    _ = ∑ i ∈ stableMeanSubset X S_cov lam0 k R k, stableMeanCount X S_cov lam0 k R i := by
      rw [Finset.sum_congr rfl hcount, Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ i : Fin n₁, stableMeanCount X S_cov lam0 k R i :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

end StableMeanMonotonicity

/-! ### 2. Shift Lemmas and Score Sensitivity for `StableMean` -/

section StableMeanSensitivity

/-- Loewner comparison transfers Mahalanobis norms: if $c \Sigma_1 \preceq \Sigma_2$ for positive
definite $\Sigma_1, \Sigma_2$ and $c > 0$, then $\|x\|_{\Sigma_2}^2 \le c^{-1}
\|x\|_{\Sigma_1}^2$. -/
theorem mahalanobisNormSq_le_of_loewnerLE {d : ℕ} {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (hc : 0 < c) (hloew : loewnerLE (c • S₁) S₂)
    (x : EuclideanSpace ℝ (Fin d)) :
    mahalanobisNormSq S₂ x ≤ c⁻¹ * mahalanobisNormSq S₁ x := by
  rw [mahalanobisNormSq_eq_dotProduct_inv_mulVec hS₁,
    mahalanobisNormSq_eq_dotProduct_inv_mulVec hS₂]
  have hinv := (loewnerLE_iff_inv_le_inv (hS₁.smul hc) hS₂).mp hloew
  have hinv_smul : (c • S₁)⁻¹ = c⁻¹ • S₁⁻¹ := by
    have hunit : IsUnit S₁.det := isUnit_iff_ne_zero.mpr hS₁.det_pos.ne'
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
      Matrix.mul_nonsing_inv S₁ hunit]
  rw [hinv_smul, loewnerLE_def] at hinv
  have hnn : 0 ≤ x.ofLp ⬝ᵥ ((c⁻¹ • S₁⁻¹ - S₂⁻¹) *ᵥ x.ofLp) := by
    simpa [star_trivial] using hinv.dotProduct_mulVec_nonneg x.ofLp
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul] at hnn
  linarith

/-- For $1 \le k$ and $0 \le \gamma \le 1 / (2 k)$, $(1 - \gamma)^{-1} \le e^{1/k}$. -/
theorem inv_one_sub_le_exp_inv {k : ℕ} (hk : 1 ≤ k) {γ : ℝ}
    (hγ : γ ≤ 1 / (2 * (k : ℝ))) : (1 - γ)⁻¹ ≤ Real.exp (1 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hγ_half : γ ≤ 1 / 2 :=
    hγ.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
  have h1γ : 0 < 1 - γ := by linarith
  rw [inv_le_iff_one_le_mul₀ h1γ]
  have hexp : 1 + 1 / (k : ℝ) + (1 / (k : ℝ)) ^ 2 / 2 ≤ Real.exp (1 / (k : ℝ)) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := 1 / (k : ℝ)) (by positivity) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, div_one, zero_add] at hsum
    linarith
  have hprod : 1 ≤ (1 - 1 / (2 * (k : ℝ))) * (1 + 1 / (k : ℝ) + (1 / (k : ℝ)) ^ 2 / 2) := by
    have hrew : (1 - 1 / (2 * (k : ℝ))) * (1 + 1 / (k : ℝ) + (1 / (k : ℝ)) ^ 2 / 2) - 1 =
        (2 * (k : ℝ) ^ 2 - 1) / (4 * (k : ℝ) ^ 3) := by
      field_simp [hk_pos.ne']; ring
    have hnn : 0 ≤ (2 * (k : ℝ) ^ 2 - 1) / (4 * (k : ℝ) ^ 3) :=
      div_nonneg (by nlinarith) (by positivity)
    linarith
  have hle : (1 - 1 / (2 * (k : ℝ))) * (1 + 1 / (k : ℝ) + (1 / (k : ℝ)) ^ 2 / 2) ≤
      Real.exp (1 / (k : ℝ)) * (1 - γ) := by
    rw [mul_comm (Real.exp (1 / (k : ℝ)))]
    exact mul_le_mul (by linarith) hexp (by positivity) h1γ.le
  exact hprod.trans hle

/-- Adjacent-dataset core shift when the covariance matrix is unchanged. -/
theorem stableMeanSubset_erase_subset_succ_of_eq_cov {n₁ d k ℓ : ℕ}
    {X X' : Fin n₁ → EuclideanSpace ℝ (Fin d)} {i₀ : Fin n₁}
    (hagree : ∀ j : Fin n₁, j ≠ i₀ → X' j = X j)
    (S_cov : Matrix (Fin d) (Fin d) ℝ) {lam0 : ℝ} (hlam0 : 0 ≤ lam0) (R : Finset (Fin n₁)) :
    (stableMeanSubset X S_cov lam0 k R ℓ).erase i₀ ⊆
      stableMeanSubset X' S_cov lam0 k R (ℓ + 1) := by
  intro i hi
  have hi_ne : i ≠ i₀ := Finset.ne_of_mem_erase hi
  have hi_mem : i ∈ stableMeanSubset X S_cov lam0 k R ℓ := Finset.mem_of_mem_erase hi
  rw [stableMeanSubset_def, mem_largestCore] at hi_mem ⊢
  have hrad : Real.exp ((ℓ : ℝ) / (k : ℝ)) * lam0 ≤
      Real.exp (((ℓ + 1 : ℕ) : ℝ) / (k : ℝ)) * lam0 :=
    mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Nat.le_succ ℓ)) (Nat.cast_nonneg k))) hlam0
  have hsub : (mahalanobisRefNeighbors X S_cov (Real.exp ((ℓ : ℝ) / (k : ℝ)) * lam0) R i).erase i₀ ⊆
      mahalanobisRefNeighbors X' S_cov (Real.exp (((ℓ + 1 : ℕ) : ℝ) / (k : ℝ)) * lam0) R i := by
    intro j hj
    have hj_ne : j ≠ i₀ := Finset.ne_of_mem_erase hj
    have hj_mem := (mem_mahalanobisRefNeighbors _ _ _ _ _ _).mp (Finset.mem_of_mem_erase hj)
    rw [mem_mahalanobisRefNeighbors, hagree i hi_ne, hagree j hj_ne]
    exact ⟨hj_mem.1, hj_mem.2.trans hrad⟩
  have hcard1 := Finset.pred_card_le_card_erase
    (s := mahalanobisRefNeighbors X S_cov (Real.exp ((ℓ : ℝ) / (k : ℝ)) * lam0) R i) (a := i₀)
  have hcard2 := Finset.card_le_card hsub
  omega

/-- Adjacent-dataset core shift under a Loewner covariance perturbation
$(1 - \gamma) \Sigma_1 \preceq \Sigma_2$ with $\gamma \le 1 / (2 k)$. -/
theorem stableMeanSubset_erase_subset_succ_of_loewner {n₁ d k ℓ : ℕ}
    {X X' : Fin n₁ → EuclideanSpace ℝ (Fin d)} {i₀ : Fin n₁}
    (hagree : ∀ j : Fin n₁, j ≠ i₀ → X' j = X j)
    {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hk : 1 ≤ k) {lam0 γ : ℝ} (hlam0 : 0 ≤ lam0) (hγ : γ ≤ 1 / (2 * (k : ℝ)))
    (hloew : loewnerLE ((1 - γ) • S₁) S₂) (R : Finset (Fin n₁)) :
    (stableMeanSubset X S₁ lam0 k R ℓ).erase i₀ ⊆
      stableMeanSubset X' S₂ lam0 k R (ℓ + 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1γ : 0 < 1 - γ := by
    have : 1 / (2 * (k : ℝ)) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num)
        (by have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk; linarith)
    linarith
  have hinv_exp := inv_one_sub_le_exp_inv hk hγ
  intro i hi
  have hi_ne : i ≠ i₀ := Finset.ne_of_mem_erase hi
  have hi_mem : i ∈ stableMeanSubset X S₁ lam0 k R ℓ := Finset.mem_of_mem_erase hi
  rw [stableMeanSubset_def, mem_largestCore] at hi_mem ⊢
  have hsub : (mahalanobisRefNeighbors X S₁ (Real.exp ((ℓ : ℝ) / (k : ℝ)) * lam0) R i).erase i₀ ⊆
      mahalanobisRefNeighbors X' S₂ (Real.exp (((ℓ + 1 : ℕ) : ℝ) / (k : ℝ)) * lam0) R i := by
    intro j hj
    have hj_ne : j ≠ i₀ := Finset.ne_of_mem_erase hj
    have hj_mem := (mem_mahalanobisRefNeighbors _ _ _ _ _ _).mp (Finset.mem_of_mem_erase hj)
    rw [mem_mahalanobisRefNeighbors, hagree i hi_ne, hagree j hj_ne]
    refine ⟨hj_mem.1, ?_⟩
    have hm := mahalanobisNormSq_le_of_loewnerLE hS₁ hS₂ h1γ hloew (X i - X j)
    have hexp_split : Real.exp (((ℓ + 1 : ℕ) : ℝ) / (k : ℝ)) * lam0 =
        Real.exp (1 / (k : ℝ)) * (Real.exp ((ℓ : ℝ) / (k : ℝ)) * lam0) := by
      rw [Nat.cast_add, Nat.cast_one, add_div, Real.exp_add]; ring
    rw [hexp_split]
    calc mahalanobisNormSq S₂ (X i - X j)
      _ ≤ (1 - γ)⁻¹ * mahalanobisNormSq S₁ (X i - X j) := hm
      _ ≤ (1 - γ)⁻¹ * (Real.exp ((ℓ : ℝ) / (k : ℝ)) * lam0) :=
        mul_le_mul_of_nonneg_left hj_mem.2 (inv_nonneg.mpr h1γ.le)
      _ ≤ Real.exp (1 / (k : ℝ)) * (Real.exp ((ℓ : ℝ) / (k : ℝ)) * lam0) :=
        mul_le_mul_of_nonneg_right hinv_exp (by positivity)
  have hcard1 := Finset.pred_card_le_card_erase
    (s := mahalanobisRefNeighbors X S₁ (Real.exp ((ℓ : ℝ) / (k : ℝ)) * lam0) R i) (a := i₀)
  have hcard2 := Finset.card_le_card hsub
  omega

/-- Generic sensitivity-2 score deduction from a one-step subset shift
`S_ℓ(X) \ {i₀} ⊆ S_{ℓ+1}(X')`. -/
private lemma stableMeanScore_le_add_two_of_shift {n₁ d k : ℕ}
    {X X' : Fin n₁ → EuclideanSpace ℝ (Fin d)} {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    {lam0 : ℝ} {R : Finset (Fin n₁)} {i₀ : Fin n₁}
    (hshift : ∀ ℓ < k, (stableMeanSubset X S₁ lam0 k R ℓ).erase i₀ ⊆
      stableMeanSubset X' S₂ lam0 k R (ℓ + 1)) :
    stableMeanScore X' S₂ lam0 k R ≤ stableMeanScore X S₁ lam0 k R + 2 := by
  rw [stableMeanScore_def, stableMeanScore_def]
  have hmem := Finset.exists_mem_eq_inf' (s := Finset.range (k + 1))
    Finset.nonempty_range_add_one
    (fun ℓ ↦ n₁ - (stableMeanSubset X S₁ lam0 k R ℓ).card + ℓ)
  rcases hmem with ⟨ℓ, hℓ_mem, hℓ_eq⟩
  rw [Finset.mem_range] at hℓ_mem
  by_cases htop : k ≤ n₁ - (stableMeanSubset X S₁ lam0 k R ℓ).card + ℓ
  · have hminX : min k ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
        fun j ↦ n₁ - (stableMeanSubset X S₁ lam0 k R j).card + j) = k := by
      rw [hℓ_eq]; exact min_eq_left htop
    rw [hminX]
    exact (min_le_left _ _).trans (by omega)
  · have hℓ_lt : ℓ < k := by omega
    have hcard : (stableMeanSubset X S₁ lam0 k R ℓ).card - 1 ≤
        (stableMeanSubset X' S₂ lam0 k R (ℓ + 1)).card := by
      have h1 := Finset.card_le_card (hshift ℓ hℓ_lt)
      have h2 := Finset.pred_card_le_card_erase (s := stableMeanSubset X S₁ lam0 k R ℓ) (a := i₀)
      omega
    have hinf_le : (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
        (fun j ↦ n₁ - (stableMeanSubset X' S₂ lam0 k R j).card + j) ≤
        n₁ - (stableMeanSubset X' S₂ lam0 k R (ℓ + 1)).card + (ℓ + 1) :=
      Finset.inf'_le _ (Finset.mem_range.mpr (by omega))
    have hcard_le : (stableMeanSubset X S₁ lam0 k R ℓ).card ≤ n₁ := by
      simpa using Finset.card_le_univ (stableMeanSubset X S₁ lam0 k R ℓ)
    have hstep : n₁ - (stableMeanSubset X' S₂ lam0 k R (ℓ + 1)).card + (ℓ + 1) ≤
        n₁ - (stableMeanSubset X S₁ lam0 k R ℓ).card + ℓ + 2 := by omega
    have hminX : min k ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
        fun j ↦ n₁ - (stableMeanSubset X S₁ lam0 k R j).card + j) =
        n₁ - (stableMeanSubset X S₁ lam0 k R ℓ).card + ℓ := by
      rw [hℓ_eq]; exact min_eq_right (by omega)
    rw [hminX]
    exact (min_le_right _ _).trans (hinf_le.trans hstep)

/-- Sensitivity-2 bound for `stableMeanScore` on adjacent datasets with the same covariance matrix
(does not require positive definiteness). -/
theorem stableMeanScore_sensitivity_of_eq_cov {n₁ d k : ℕ}
    {X X' : Fin n₁ → EuclideanSpace ℝ (Fin d)} (hAdj : AdjacentDatasets X X')
    (S_cov : Matrix (Fin d) (Fin d) ℝ) {lam0 : ℝ} (hlam0 : 0 ≤ lam0) (R : Finset (Fin n₁)) :
    stableMeanScore X' S_cov lam0 k R ≤ stableMeanScore X S_cov lam0 k R + 2 ∧
      stableMeanScore X S_cov lam0 k R ≤ stableMeanScore X' S_cov lam0 k R + 2 ∧
      |(stableMeanScore X S_cov lam0 k R : ℝ) - (stableMeanScore X' S_cov lam0 k R : ℝ)| ≤ 2 := by
  obtain ⟨i₀, hi₀⟩ := (adjacentDatasets_iff _ _).mp hAdj
  have h1 := stableMeanScore_le_add_two_of_shift (k := k) (i₀ := i₀)
    fun ℓ _ ↦ stableMeanSubset_erase_subset_succ_of_eq_cov (fun j hj ↦ (hi₀ j hj).symm)
      S_cov hlam0 R
  have h2 := stableMeanScore_le_add_two_of_shift (k := k) (i₀ := i₀)
    fun ℓ _ ↦ stableMeanSubset_erase_subset_succ_of_eq_cov (fun j hj ↦ hi₀ j hj) S_cov hlam0 R
  refine ⟨h1, h2, ?_⟩
  rw [abs_le]
  have h1r : (stableMeanScore X' S_cov lam0 k R : ℝ) ≤ (stableMeanScore X S_cov lam0 k R : ℝ) + 2 :=
    by exact_mod_cast h1
  have h2r : (stableMeanScore X S_cov lam0 k R : ℝ) ≤ (stableMeanScore X' S_cov lam0 k R : ℝ) + 2 :=
    by exact_mod_cast h2
  constructor <;> linarith

/-- Sensitivity-2 bound for `stableMeanScore` on adjacent datasets with Loewner-close positive
definite covariances $(1 - \gamma) \Sigma_1 \preceq \Sigma_2 \preceq (1 - \gamma)^{-1} \Sigma_1$. -/
theorem stableMeanScore_sensitivity_of_loewner {n₁ d k : ℕ}
    {X X' : Fin n₁ → EuclideanSpace ℝ (Fin d)} (hAdj : AdjacentDatasets X X')
    {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hk : 1 ≤ k) {lam0 γ : ℝ} (hlam0 : 0 ≤ lam0) (hγ : γ ≤ 1 / (2 * (k : ℝ)))
    (hloew1 : loewnerLE ((1 - γ) • S₁) S₂) (hloew2 : loewnerLE ((1 - γ) • S₂) S₁)
    (R : Finset (Fin n₁)) :
    stableMeanScore X' S₂ lam0 k R ≤ stableMeanScore X S₁ lam0 k R + 2 ∧
      stableMeanScore X S₁ lam0 k R ≤ stableMeanScore X' S₂ lam0 k R + 2 ∧
      |(stableMeanScore X S₁ lam0 k R : ℝ) - (stableMeanScore X' S₂ lam0 k R : ℝ)| ≤ 2 := by
  obtain ⟨i₀, hi₀⟩ := (adjacentDatasets_iff _ _).mp hAdj
  have h1 := stableMeanScore_le_add_two_of_shift (i₀ := i₀)
    fun ℓ _ ↦ stableMeanSubset_erase_subset_succ_of_loewner (fun j hj ↦ (hi₀ j hj).symm)
      hS₁ hS₂ hk hlam0 hγ hloew1 R
  have h2 := stableMeanScore_le_add_two_of_shift (i₀ := i₀)
    fun ℓ _ ↦ stableMeanSubset_erase_subset_succ_of_loewner (fun j hj ↦ hi₀ j hj)
      hS₂ hS₁ hk hlam0 hγ hloew2 R
  refine ⟨h1, h2, ?_⟩
  rw [abs_le]
  have h1r : (stableMeanScore X' S₂ lam0 k R : ℝ) ≤ (stableMeanScore X S₁ lam0 k R : ℝ) + 2 := by
    exact_mod_cast h1
  have h2r : (stableMeanScore X S₁ lam0 k R : ℝ) ≤ (stableMeanScore X' S₂ lam0 k R : ℝ) + 2 := by
    exact_mod_cast h2
  constructor <;> linarith

end StableMeanSensitivity

/-! ### 3. Main Stability Guarantee for `StableMean` (Lemma 3.3) -/

section StableMeanStability

private lemma stableMeanCount_le_add_ite_of_loewner {n₁ d k : ℕ} (hk : 1 ≤ k) {lam0 γ : ℝ}
    (hlam0 : 0 ≤ lam0) (hγ_le : γ ≤ 1 / (2 * (k : ℝ))) {i₀ : Fin n₁}
    {Y₁ Y₂ : Fin n₁ → EuclideanSpace ℝ (Fin d)} (hagr : ∀ j, j ≠ i₀ → Y₂ j = Y₁ j)
    {A₁ A₂ : Matrix (Fin d) (Fin d) ℝ} (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef)
    (hlw : loewnerLE ((1 - γ) • A₁) A₂) (R : Finset (Fin n₁)) (i : Fin n₁) (hi_ne : i ≠ i₀) :
    stableMeanCount Y₁ A₁ lam0 k R i ≤ stableMeanCount Y₂ A₂ lam0 k R i +
      (if i ∈ stableMeanSubset Y₁ A₁ lam0 k R k then 0 else 1) := by
  by_cases hik : i ∈ stableMeanSubset Y₁ A₁ lam0 k R k
  · rw [ite_eq_left hik, add_zero]
    have hshift := stableMeanSubset_erase_subset_succ_of_loewner (ℓ := k) hagr hA₁ hA₂ hk
      hlam0 hγ_le hlw R
    have hik' : i ∈ stableMeanSubset Y₂ A₂ lam0 k R (k + 1) :=
      hshift (Finset.mem_erase.mpr ⟨hi_ne, hik⟩)
    have hfull : stableMeanCount Y₂ A₂ lam0 k R i = k := by
      rw [stableMeanCount_def]
      have hall : ∀ ℓ ∈ Finset.Icc (k + 1) (2 * k),
          (if i ∈ stableMeanSubset Y₂ A₂ lam0 k R ℓ then 1 else 0) = 1 := fun ℓ hℓ ↦ by
        rw [Finset.mem_Icc] at hℓ
        exact ite_eq_left (stableMeanSubset_mono Y₂ A₂ hlam0 R hℓ.1 hik')
      rw [Finset.sum_congr rfl hall, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc]
      omega
    rw [hfull]; exact stableMeanCount_le Y₁ A₁ lam0 k R i
  · rw [ite_eq_right hik, stableMeanCount_def, stableMeanCount_def]
    have hsplit₁ : ∑ ℓ ∈ Finset.Icc (k + 1) (2 * k),
        (if i ∈ stableMeanSubset Y₁ A₁ lam0 k R ℓ then 1 else 0) =
        (∑ ℓ ∈ Finset.Icc (k + 1) (2 * k - 1),
          if i ∈ stableMeanSubset Y₁ A₁ lam0 k R ℓ then 1 else 0) +
        (if i ∈ stableMeanSubset Y₁ A₁ lam0 k R (2 * k) then 1 else 0) := by
      have hmem : 2 * k ∈ Finset.Icc (k + 1) (2 * k) := Finset.mem_Icc.mpr (by omega)
      rw [← Finset.sum_erase_add _ _ hmem]
      congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext ℓ; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    have hsplit₂ : ∑ ℓ ∈ Finset.Icc (k + 1) (2 * k),
        (if i ∈ stableMeanSubset Y₂ A₂ lam0 k R ℓ then 1 else 0) =
        (if i ∈ stableMeanSubset Y₂ A₂ lam0 k R (k + 1) then 1 else 0) +
        ∑ ℓ ∈ Finset.Icc (k + 1) (2 * k - 1),
          if i ∈ stableMeanSubset Y₂ A₂ lam0 k R (ℓ + 1) then 1 else 0 := by
      have hmem : k + 1 ∈ Finset.Icc (k + 1) (2 * k) := Finset.mem_Icc.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ hmem]
      congr 1
      refine Finset.sum_bij (fun ℓ _ ↦ ℓ - 1) ?_ ?_ ?_ ?_
      · intro ℓ hℓ; simp only [Finset.mem_erase, Finset.mem_Icc] at hℓ ⊢; omega
      · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq; simp only [Finset.mem_erase, Finset.mem_Icc] at hℓ₁ hℓ₂; omega
      · intro ℓ hℓ; refine ⟨ℓ + 1, ?_, by omega⟩
        simp only [Finset.mem_erase, Finset.mem_Icc] at hℓ ⊢; omega
      · intro ℓ hℓ; simp only [Finset.mem_erase, Finset.mem_Icc] at hℓ
        have hℓ_eq : ℓ - 1 + 1 = ℓ := by omega
        rw [hℓ_eq]
    rw [hsplit₁, hsplit₂]
    have hmid : ∑ ℓ ∈ Finset.Icc (k + 1) (2 * k - 1),
        (if i ∈ stableMeanSubset Y₁ A₁ lam0 k R ℓ then 1 else 0) ≤
        ∑ ℓ ∈ Finset.Icc (k + 1) (2 * k - 1),
          if i ∈ stableMeanSubset Y₂ A₂ lam0 k R (ℓ + 1) then 1 else 0 := by
      refine Finset.sum_le_sum fun ℓ _ ↦ ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        exact h2 (stableMeanSubset_erase_subset_succ_of_loewner (ℓ := ℓ) hagr hA₁ hA₂ hk
          hlam0 hγ_le hlw R (Finset.mem_erase.mpr ⟨hi_ne, h1⟩))
      · exact Nat.zero_le 1
      · exact le_rfl
    have hlast : (if i ∈ stableMeanSubset Y₁ A₁ lam0 k R (2 * k) then 1 else 0) ≤ 1 := by
      split_ifs <;> omega
    omega

private lemma mem_stableMeanSubset_twoK_of_weight_pos {n₁ d k : ℕ}
    {X : Fin n₁ → EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin d) (Fin d) ℝ} {lam0 : ℝ}
    (hlam0 : 0 ≤ lam0) {R : Finset (Fin n₁)} {i : Fin n₁}
    (hvi : 0 < stableMeanWeight X S lam0 k R i) :
    i ∈ stableMeanSubset X S lam0 k R (2 * k) := by
  have hci : 0 < stableMeanCount X S lam0 k R i := by
    by_contra hc0; push Not at hc0
    have hcz : stableMeanCount X S lam0 k R i = 0 := Nat.le_zero.mp hc0
    have hv0 : stableMeanWeight X S lam0 k R i = 0 := by
      rw [stableMeanWeight_def]
      split_ifs with h0
      · rfl
      · rw [hcz, Nat.cast_zero, zero_div]
    linarith
  rw [stableMeanCount_def] at hci
  obtain ⟨ℓ, hℓ_mem, hℓ_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hci.ne'
  rw [Finset.mem_Icc] at hℓ_mem
  have hiℓ : i ∈ stableMeanSubset X S lam0 k R ℓ := by
    by_contra hnot; exact hℓ_pos (ite_eq_right hnot)
  exact stableMeanSubset_mono X S hlam0 R hℓ_mem.2 hiℓ

private lemma transport_coupling_norm_le {n₁ d : ℕ} {D : ℝ}
    {L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    {X X' : Fin n₁ → EuclideanSpace ℝ (Fin d)} {v v' : Fin n₁ → ℝ}
    {S₁ S₂ : Finset (Fin n₁)} (i₀ : Fin n₁) (hagree : ∀ j, j ≠ i₀ → X' j = X j)
    (hv_nn : ∀ i, 0 ≤ v i) (hv'_nn : ∀ i, 0 ≤ v' i)
    (hsum_v : ∑ i : Fin n₁, v i = 1) (hsum_v' : ∑ i : Fin n₁, v' i = 1)
    (hsupp1 : ∀ i, 0 < v i → i ∈ S₁) (hsupp2 : ∀ j, 0 < v' j → j ∈ S₂)
    (hdiam : ∀ i ∈ S₁, ∀ j ∈ S₂, ‖L (X i - X' j)‖ ≤ D) :
    ‖L (weightedMean v X - weightedMean v' X')‖ ≤
      (∑ i : Fin n₁, (v i - if i = i₀ then 0 else min (v i) (v' i))) * D := by
  let w : Fin n₁ → ℝ := fun i ↦ if i = i₀ then 0 else min (v i) (v' i)
  let p : Fin n₁ → ℝ := fun i ↦ v i - w i
  let q : Fin n₁ → ℝ := fun i ↦ v' i - w i
  let M : ℝ := ∑ i : Fin n₁, p i
  have hp_nn : ∀ i, 0 ≤ p i := fun i ↦ by
    dsimp [p, w]; split_ifs
    · simpa using hv_nn i
    · exact sub_nonneg.mpr (min_le_left _ _)
  have hq_nn : ∀ i, 0 ≤ q i := fun i ↦ by
    dsimp [q, w]; split_ifs
    · simpa using hv'_nn i
    · exact sub_nonneg.mpr (min_le_right _ _)
  have hsum_q : ∑ i : Fin n₁, q i = M := by
    dsimp [M, p, q]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum_v, hsum_v']
  have hdiff_eq : weightedMean v X - weightedMean v' X' =
      ∑ i : Fin n₁, p i • X i - ∑ j : Fin n₁, q j • X' j := by
    rw [weightedMean_def, weightedMean_def]
    have h1 : ∑ i : Fin n₁, v i • X i = ∑ i : Fin n₁, p i • X i + ∑ i : Fin n₁, w i • X i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← add_smul]; dsimp [p]; ring_nf
    have h2 : ∑ i : Fin n₁, v' i • X' i =
        ∑ i : Fin n₁, q i • X' i + ∑ i : Fin n₁, w i • X' i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← add_smul]; dsimp [q]; ring_nf
    have hw_eq : ∑ i : Fin n₁, w i • X i = ∑ i : Fin n₁, w i • X' i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i = i₀
      · simp [w, hi]
      · rw [hagree i hi]
    rw [h1, h2, hw_eq]; abel
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ hp_nn i
  change ‖L (weightedMean v X - weightedMean v' X')‖ ≤ M * D
  by_cases hM0 : M = 0
  · have hp0 : ∀ i, p i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hp_nn j).mp hM0 i (Finset.mem_univ i)
    have hq0 : ∀ i, q i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hq_nn j).mp (hsum_q.trans hM0) i
        (Finset.mem_univ i)
    have hzero : weightedMean v X - weightedMean v' X' = 0 := by rw [hdiff_eq]; simp [hp0, hq0]
    rw [hzero, map_zero, norm_zero, hM0, zero_mul]
  · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
    have hprod_id : M • (weightedMean v X - weightedMean v' X') =
        ∑ i : Fin n₁, ∑ j : Fin n₁, (p i * q j) • (X i - X' j) := by
      rw [hdiff_eq, smul_sub]
      have hl : ∑ i : Fin n₁, ∑ j : Fin n₁, (p i * q j) • (X i - X' j) =
          (∑ i : Fin n₁, ∑ j : Fin n₁, (p i * q j) • X i) -
          (∑ i : Fin n₁, ∑ j : Fin n₁, (p i * q j) • X' j) := by
        simp only [smul_sub, Finset.sum_sub_distrib]
      rw [hl]
      congr 1
      · rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← hsum_q, Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_comm]
      · rw [Finset.sum_comm, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show M = ∑ i : Fin n₁, p i from rfl, Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]
    have hsupp_p : ∀ i, 0 < p i → i ∈ S₁ := fun i hpi ↦ by
      apply hsupp1 i
      dsimp [p, w] at hpi
      split_ifs at hpi
      · linarith
      · have : 0 ≤ min (v i) (v' i) := le_min (hv_nn i) (hv'_nn i); linarith
    have hsupp_q : ∀ j, 0 < q j → j ∈ S₂ := fun j hqj ↦ by
      apply hsupp2 j
      dsimp [q, w] at hqj
      split_ifs at hqj
      · linarith
      · have : 0 ≤ min (v j) (v' j) := le_min (hv_nn j) (hv'_nn j); linarith
    have hM_mul : M * ‖L (weightedMean v X - weightedMean v' X')‖ ≤ M * (M * D) := by
      have hlhs : M * ‖L (weightedMean v X - weightedMean v' X')‖ =
          ‖L (M • (weightedMean v X - weightedMean v' X'))‖ := by
        rw [map_smul, norm_smul, Real.norm_of_nonneg hM_nn]
      rw [hlhs, hprod_id, map_sum]
      calc ‖∑ i : Fin n₁, L (∑ j : Fin n₁, (p i * q j) • (X i - X' j))‖
        _ ≤ ∑ i : Fin n₁, ‖∑ j : Fin n₁, (p i * q j) • L (X i - X' j)‖ := by
          refine (norm_sum_le _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_sum]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
        _ ≤ ∑ i : Fin n₁, ∑ j : Fin n₁, (p i * q j) * D := by
          refine Finset.sum_le_sum fun i _ ↦
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hp_nn i) (hq_nn j))]
          by_cases hpi : p i = 0
          · simp [hpi]
          · by_cases hqj : q j = 0
            · simp [hqj]
            · exact mul_le_mul_of_nonneg_left
                (hdiam i (hsupp_p i (lt_of_le_of_ne (hp_nn i) (Ne.symm hpi)))
                  j (hsupp_q j (lt_of_le_of_ne (hq_nn j) (Ne.symm hqj))))
                (mul_nonneg (hp_nn i) (hq_nn j))
        _ = M * (M * D) := by
          simp only [← Finset.sum_mul, ← Finset.mul_sum, hsum_q]
          ring
    exact le_of_mul_le_mul_left hM_mul hM_pos

private lemma sum_sub_min_le_two_div_sub {n₁ k : ℕ} (hk : 1 ≤ k) (hk_lt : k < n₁)
    (i₀ : Fin n₁) (f g : Fin n₁ → ℝ) (cf cg : Fin n₁ → ℕ) (Zf Zg : ℕ)
    (S : Finset (Fin n₁))
    (hZf : 0 < Zf) (hZg : 0 < Zg) (hZgZf : Zg ≤ Zf)
    (hZf_ge : (k : ℝ) * ((n₁ : ℝ) - (k : ℝ)) ≤ (Zf : ℝ))
    (hSc : Sᶜ.card ≤ k - 1)
    (hf_eq : ∀ i, f i = (cf i : ℝ) / (Zf : ℝ))
    (hg_eq : ∀ i, g i = (cg i : ℝ) / (Zg : ℝ))
    (hcf_le : ∀ i, cf i ≤ k)
    (hcdiff : ∀ i, i ≠ i₀ → cf i ≤ cg i + if i ∈ S then 0 else 1) :
    (∑ i : Fin n₁, (f i - if i = i₀ then 0 else min (f i) (g i))) ≤
      2 / ((n₁ : ℝ) - (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hnk_pos : (0 : ℝ) < (n₁ : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n₁ : ℝ) := Nat.cast_lt.mpr hk_lt
    linarith
  have hZf_pos : (0 : ℝ) < (Zf : ℝ) := Nat.cast_pos.mpr hZf
  have hZg_pos : (0 : ℝ) < (Zg : ℝ) := Nat.cast_pos.mpr hZg
  have hZgZf_r : (Zg : ℝ) ≤ (Zf : ℝ) := Nat.cast_le.mpr hZgZf
  have hsum_ind_le :
      (∑ i : Fin n₁, if i = i₀ then (k : ℝ) else if i ∈ S then 0 else 1) ≤
        (k : ℝ) + (Sᶜ.card : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ite_eq_left rfl]
    refine add_le_add_right ?_ (k : ℝ)
    have hcard_eq : (Sᶜ.card : ℝ) = ∑ i : Fin n₁, if i ∈ S then (0 : ℝ) else 1 := by
      have h1 : Sᶜ.card = (Finset.univ.filter (fun i : Fin n₁ ↦ i ∉ S)).card := by
        congr 1; ext i; simp
      rw [h1, ← Finset.sum_boole (R := ℝ)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hmem : i ∈ S <;> simp [hmem]
    rw [hcard_eq]
    calc ∑ i ∈ Finset.univ.erase i₀, (if i = i₀ then (k : ℝ) else if i ∈ S then 0 else 1)
      _ = ∑ i ∈ Finset.univ.erase i₀, if i ∈ S then (0 : ℝ) else 1 :=
          Finset.sum_congr rfl fun i hi ↦ ite_eq_right (Finset.ne_of_mem_erase hi)
      _ ≤ ∑ i : Fin n₁, if i ∈ S then (0 : ℝ) else 1 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun i _ _ ↦ by by_cases hmem : i ∈ S <;> simp [hmem]
  have hterm : ∀ i : Fin n₁,
      f i - (if i = i₀ then 0 else min (f i) (g i)) ≤
        (if i = i₀ then (k : ℝ) else if i ∈ S then 0 else 1) / (Zf : ℝ) := fun i ↦ by
    by_cases hi : i = i₀
    · rw [ite_eq_left hi, ite_eq_left hi, sub_zero, hf_eq i]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hcf_le i)) hZf_pos.le
    · rw [ite_eq_right hi, ite_eq_right hi]
      by_cases hmin : f i ≤ g i
      · rw [min_eq_left hmin, sub_self]
        refine div_nonneg ?_ hZf_pos.le
        by_cases hmem : i ∈ S <;> simp [hmem]
      · rw [min_eq_right (le_of_not_ge hmin), hf_eq i, hg_eq i]
        have hle : (cg i : ℝ) / (Zf : ℝ) ≤ (cg i : ℝ) / (Zg : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hZg_pos hZgZf_r
        have hcd : (cf i : ℝ) - (cg i : ℝ) ≤ if i ∈ S then (0 : ℝ) else 1 := by
          have h := hcdiff i hi
          by_cases hP : i ∈ S
          · simp only [hP, ↓reduceIte, add_zero] at h ⊢
            have : (cf i : ℝ) ≤ (cg i : ℝ) := Nat.cast_le.mpr h
            linarith
          · simp only [hP, ↓reduceIte] at h ⊢
            have : (cf i : ℝ) ≤ (cg i : ℝ) + 1 := by exact_mod_cast h
            linarith
        have hsub : (cf i : ℝ) / (Zf : ℝ) - (cg i : ℝ) / (Zg : ℝ) ≤
            ((cf i : ℝ) - (cg i : ℝ)) / (Zf : ℝ) := by
          rw [sub_div]; linarith
        exact hsub.trans (div_le_div_of_nonneg_right hcd hZf_pos.le)
  have hsum_le : (∑ i : Fin n₁, (f i - if i = i₀ then 0 else min (f i) (g i))) ≤
      (2 * (k : ℝ)) / (Zf : ℝ) := by
    calc (∑ i : Fin n₁, (f i - if i = i₀ then 0 else min (f i) (g i)))
      _ ≤ ∑ i : Fin n₁, (if i = i₀ then (k : ℝ) else if i ∈ S then 0 else 1) / (Zf : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i : Fin n₁, if i = i₀ then (k : ℝ) else if i ∈ S then 0 else 1) / (Zf : ℝ) := by
          rw [Finset.sum_div]
      _ ≤ ((k : ℝ) + (Sᶜ.card : ℝ)) / (Zf : ℝ) :=
          div_le_div_of_nonneg_right hsum_ind_le hZf_pos.le
      _ ≤ (2 * (k : ℝ)) / (Zf : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hZf_pos.le
          have hc : (Sᶜ.card : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (hSc.trans (Nat.sub_le k 1))
          linarith
  calc (∑ i : Fin n₁, (f i - if i = i₀ then 0 else min (f i) (g i)))
    _ ≤ (2 * (k : ℝ)) / (Zf : ℝ) := hsum_le
    _ ≤ (2 * (k : ℝ)) / ((k : ℝ) * ((n₁ : ℝ) - (k : ℝ))) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hk_pos hnk_pos) hZf_ge
    _ = 2 / ((n₁ : ℝ) - (k : ℝ)) := by
        rw [mul_comm (2 : ℝ) (k : ℝ), mul_div_mul_left _ _ hk_pos.ne']

/-- **Lemma 3.3 (`\label{lem:stable_mean}`, Lemma 13 from Brown–Hopkins–Smith 2023)**:
stability of `StableMean` on adjacent $d$-dimensional datasets $X, X'$ of size $n_1$ under
$(1 - \gamma)\Sigma_1 \preceq \Sigma_2 \preceq (1 - \gamma)^{-1}\Sigma_1$, $|R| > 6 k$,
$n_1 \ge 32 e^2 k$, $n_2 \ge 16 e^2 \lambda_0 k$, and $\mathrm{Score}, \mathrm{Score}' < k$.
Note that $|R| > 6 k$ alone ensures pairwise overlap of size $> 2 k \ge 2$ inside $R$, so the
result holds without assuming degree-representativeness (strictly generalizing the paper's
statement). -/
theorem stable_mean {n₁ n₂ d k : ℕ} (hk : 1 ≤ k) {lam0 : ℝ} (hlam0 : 1 ≤ lam0)
    {R : Finset (Fin n₁)} (hR : 6 * k < R.card)
    {X X' : Fin n₁ → EuclideanSpace ℝ (Fin d)} (hAdj : AdjacentDatasets X X')
    {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hn₁ : 32 * Real.exp 2 * (k : ℝ) ≤ (n₁ : ℝ))
    (hn₂ : 16 * Real.exp 2 * lam0 * (k : ℝ) ≤ (n₂ : ℝ))
    (hloew1 : loewnerLE ((1 - 8 * Real.exp 2 * lam0 / (n₂ : ℝ)) • S₁) S₂)
    (hloew2 : loewnerLE S₂ ((1 - 8 * Real.exp 2 * lam0 / (n₂ : ℝ))⁻¹ • S₁))
    (hscore : (stableMean X S₁ lam0 k R).2 < k)
    (hscore' : (stableMean X' S₂ lam0 k R).2 < k) :
    let γ : ℝ := 8 * Real.exp 2 * lam0 / (n₂ : ℝ)
    let μ_hat := weightedMean (stableMean X S₁ lam0 k R).1 X
    let μ_hat' := weightedMean (stableMean X' S₂ lam0 k R).1 X'
    mahalanobisNormSq S₁ (μ_hat - μ_hat') ≤
      (1 + 2 * γ) * 38 * Real.exp 2 * lam0 / (n₁ : ℝ) ^ 2 := by
  intro γ μ_hat μ_hat'
  obtain ⟨i₀, hi₀⟩ := (adjacentDatasets_iff _ _).mp hAdj
  have hagree : ∀ j : Fin n₁, j ≠ i₀ → X' j = X j := fun j hj ↦ (hi₀ j hj).symm
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hexp2_ge3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hexp2_pos : 0 < Real.exp 2 := by linarith
  have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := by
    have : 0 < 16 * Real.exp 2 * lam0 * (k : ℝ) := by positivity
    linarith
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by
    have : 0 < 32 * Real.exp 2 * (k : ℝ) := by positivity
    linarith
  have hγ_nn : 0 ≤ γ := by dsimp [γ]; positivity
  have hγ_le_inv2k : γ ≤ 1 / (2 * (k : ℝ)) := by
    dsimp [γ]
    rw [div_le_div_iff₀ hn₂_pos (by positivity)]
    linarith
  have hγ_half : γ ≤ 1 / 2 :=
    hγ_le_inv2k.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num)
      (by have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk; linarith))
  have h1γ_pos : 0 < 1 - γ := by linarith
  have hloew2' : loewnerLE ((1 - γ) • S₂) S₁ := by
    rw [loewnerLE_def] at hloew2 ⊢
    rw [show S₁ - (1 - γ) • S₂ = (1 - γ) • ((1 - γ)⁻¹ • S₁ - S₂) by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ h1γ_pos.ne', one_smul]]
    exact hloew2.smul h1γ_pos.le
  set v := stableMeanWeight X S₁ lam0 k R
  set v' := stableMeanWeight X' S₂ lam0 k R
  set c := stableMeanCount X S₁ lam0 k R
  set c' := stableMeanCount X' S₂ lam0 k R
  set Z := stableMeanNormConst X S₁ lam0 k R
  set Z' := stableMeanNormConst X' S₂ lam0 k R
  have hk_lt_n₁ : k < n₁ := by
    have h1 : (k : ℝ) < (n₁ : ℝ) := by nlinarith
    exact Nat.cast_lt.mp h1
  have hZ_ge : k * (n₁ - (k - 1)) ≤ Z := stableMeanNormConst_ge_of_score_lt (by linarith) hscore
  have hZ'_ge : k * (n₁ - (k - 1)) ≤ Z' := stableMeanNormConst_ge_of_score_lt (by linarith) hscore'
  have hZ_pos : 0 < Z := lt_of_lt_of_le (Nat.mul_pos hk (by omega)) hZ_ge
  have hZ'_pos : 0 < Z' := lt_of_lt_of_le (Nat.mul_pos hk (by omega)) hZ'_ge
  have hsum_v : ∑ i : Fin n₁, v i = 1 := sum_stableMeanWeight X S₁ lam0 k R hZ_pos
  have hsum_v' : ∑ i : Fin n₁, v' i = 1 := sum_stableMeanWeight X' S₂ lam0 k R hZ'_pos
  -- Step 1: Pairwise Mahalanobis diameter between S_{2k}(X, S₁) and S_{2k}(X', S₂).
  have hexp_2k : Real.exp (((2 * k : ℕ) : ℝ) / (k : ℝ)) * lam0 = Real.exp 2 * lam0 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hk_pos.ne']
  have hdiam : ∀ i₁ ∈ stableMeanSubset X S₁ lam0 k R (2 * k),
      ∀ i₂ ∈ stableMeanSubset X' S₂ lam0 k R (2 * k),
      ‖S₁.posDefInvSqrt.toEuclideanLin (X i₁ - X' i₂)‖ ≤
        (1 + (Real.sqrt (1 - γ))⁻¹) * Real.exp 1 * Real.sqrt lam0 := by
    intro i₁ hi₁ i₂ hi₂
    rw [stableMeanSubset_def, mem_largestCore, hexp_2k] at hi₁ hi₂
    set N₁ := mahalanobisRefNeighbors X S₁ (Real.exp 2 * lam0) R i₁
    set N₂ := mahalanobisRefNeighbors X' S₂ (Real.exp 2 * lam0) R i₂
    have hN₁_sub : N₁ ⊆ R := fun j hj ↦ ((mem_mahalanobisRefNeighbors _ _ _ _ _ _).mp hj).1
    have hN₂_sub : N₂ ⊆ R := fun j hj ↦ ((mem_mahalanobisRefNeighbors _ _ _ _ _ _).mp hj).1
    have hunion_le : (N₁ ∪ N₂).card ≤ R.card :=
      Finset.card_le_card (Finset.union_subset hN₁_sub hN₂_sub)
    have hinter_card : 2 ≤ (N₁ ∩ N₂).card := by
      have hinc := Finset.card_union_add_card_inter N₁ N₂
      omega
    have herase_ne : ((N₁ ∩ N₂).erase i₀).Nonempty := by
      rw [← Finset.card_pos]
      have h1 := Finset.pred_card_le_card_erase (s := N₁ ∩ N₂) (a := i₀)
      omega
    rcases herase_ne with ⟨j, hj⟩
    have hj_ne : j ≠ i₀ := Finset.ne_of_mem_erase hj
    have hj_inter := Finset.mem_inter.mp (Finset.mem_of_mem_erase hj)
    have hj₁ := ((mem_mahalanobisRefNeighbors _ _ _ _ _ _).mp hj_inter.1).2
    have hj₂ := ((mem_mahalanobisRefNeighbors _ _ _ _ _ _).mp hj_inter.2).2
    have hnorm1 : ‖S₁.posDefInvSqrt.toEuclideanLin (X i₁ - X j)‖ ≤
        Real.exp 1 * Real.sqrt lam0 := by
      have hsq : ‖S₁.posDefInvSqrt.toEuclideanLin (X i₁ - X j)‖ ^ 2 ≤
          (Real.exp 1 * Real.sqrt lam0) ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul, Real.sq_sqrt (by linarith)]
        simpa [mahalanobisNormSq_def] using hj₁
      exact le_of_sq_le_sq hsq (by positivity)
    have hnorm2 : ‖S₁.posDefInvSqrt.toEuclideanLin (X' i₂ - X j)‖ ≤
        (Real.sqrt (1 - γ))⁻¹ * (Real.exp 1 * Real.sqrt lam0) := by
      have hsq1 : mahalanobisNormSq S₁ (X' i₂ - X j) ≤ (1 - γ)⁻¹ * (Real.exp 2 * lam0) := by
        have hm := mahalanobisNormSq_le_of_loewnerLE hS₂ hS₁ h1γ_pos hloew2' (X' i₂ - X' j)
        rw [hagree j hj_ne] at hm
        exact hm.trans (mul_le_mul_of_nonneg_left (by simpa [hagree j hj_ne] using hj₂)
          (inv_nonneg.mpr h1γ_pos.le))
      have hsq : ‖S₁.posDefInvSqrt.toEuclideanLin (X' i₂ - X j)‖ ^ 2 ≤
          ((Real.sqrt (1 - γ))⁻¹ * (Real.exp 1 * Real.sqrt lam0)) ^ 2 := by
        rw [mul_pow, inv_pow, Real.sq_sqrt h1γ_pos.le, mul_pow, ← Real.exp_nat_mul,
          Real.sq_sqrt (by linarith)]
        simpa [mahalanobisNormSq_def] using hsq1
      exact le_of_sq_le_sq hsq (by positivity)
    have hsplit : X i₁ - X' i₂ = (X i₁ - X j) - (X' i₂ - X j) := by abel
    rw [hsplit, map_sub]
    calc ‖S₁.posDefInvSqrt.toEuclideanLin (X i₁ - X j) -
          S₁.posDefInvSqrt.toEuclideanLin (X' i₂ - X j)‖
      _ ≤ ‖S₁.posDefInvSqrt.toEuclideanLin (X i₁ - X j)‖ +
          ‖S₁.posDefInvSqrt.toEuclideanLin (X' i₂ - X j)‖ := norm_sub_le _ _
      _ ≤ Real.exp 1 * Real.sqrt lam0 +
          (Real.sqrt (1 - γ))⁻¹ * (Real.exp 1 * Real.sqrt lam0) := add_le_add hnorm1 hnorm2
      _ = (1 + (Real.sqrt (1 - γ))⁻¹) * Real.exp 1 * Real.sqrt lam0 := by ring
  -- Step 2: Count differences for i ≠ i₀.
  have hcount_diff : ∀ i : Fin n₁, i ≠ i₀ →
      c i ≤ c' i + (if i ∈ stableMeanSubset X S₁ lam0 k R k then 0 else 1) ∧
      c' i ≤ c i + (if i ∈ stableMeanSubset X' S₂ lam0 k R k then 0 else 1) := fun i hi ↦
    ⟨stableMeanCount_le_add_ite_of_loewner hk (by linarith) hγ_le_inv2k hagree
        hS₁ hS₂ hloew1 R i hi,
      stableMeanCount_le_add_ite_of_loewner hk (by linarith) hγ_le_inv2k hi₀
        hS₂ hS₁ hloew2' R i hi⟩
  -- Step 3: Transport coupling between (v, X) and (v', X').
  let w : Fin n₁ → ℝ := fun i ↦ if i = i₀ then 0 else min (v i) (v' i)
  let p : Fin n₁ → ℝ := fun i ↦ v i - w i
  let q : Fin n₁ → ℝ := fun i ↦ v' i - w i
  let M : ℝ := ∑ i : Fin n₁, p i
  have hsum_q : ∑ i : Fin n₁, q i = M := by
    dsimp [M, p, q]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum_v, hsum_v']
  have hnorm_le_M : ‖S₁.posDefInvSqrt.toEuclideanLin (μ_hat - μ_hat')‖ ≤
      M * ((1 + (Real.sqrt (1 - γ))⁻¹) * Real.exp 1 * Real.sqrt lam0) :=
    transport_coupling_norm_le (D := (1 + (Real.sqrt (1 - γ))⁻¹) * Real.exp 1 * Real.sqrt lam0)
      i₀ hagree (stableMeanWeight_nonneg X S₁ lam0 k R) (stableMeanWeight_nonneg X' S₂ lam0 k R)
      hsum_v hsum_v'
      (fun i hvi ↦ mem_stableMeanSubset_twoK_of_weight_pos (by linarith) hvi)
      (fun j hvj ↦ mem_stableMeanSubset_twoK_of_weight_pos (by linarith) hvj)
      hdiam
  -- Step 4: Bound M ≤ 2 / (n₁ - k).
  have hv_eq : ∀ i : Fin n₁, v i = (c i : ℝ) / (Z : ℝ) := fun i ↦ by
    change stableMeanWeight X S₁ lam0 k R i = (c i : ℝ) / (Z : ℝ)
    rw [stableMeanWeight_def,
      ite_eq_right (show stableMeanNormConst X S₁ lam0 k R ≠ 0 from hZ_pos.ne')]
  have hv'_eq : ∀ i : Fin n₁, v' i = (c' i : ℝ) / (Z' : ℝ) := fun i ↦ by
    change stableMeanWeight X' S₂ lam0 k R i = (c' i : ℝ) / (Z' : ℝ)
    rw [stableMeanWeight_def,
      ite_eq_right (show stableMeanNormConst X' S₂ lam0 k R ≠ 0 from hZ'_pos.ne')]
  have hM_bound : M ≤ 2 / ((n₁ : ℝ) - (k : ℝ)) := by
    have hZ_real_ge : (k : ℝ) * ((n₁ : ℝ) - (k : ℝ)) ≤ (Z : ℝ) := by
      have h1 : k * (n₁ - k) ≤ Z := (Nat.mul_le_mul_left k (by omega)).trans hZ_ge
      have h2 : ((k * (n₁ - k) : ℕ) : ℝ) ≤ (Z : ℝ) := Nat.cast_le.mpr h1
      rw [Nat.cast_mul, Nat.cast_sub hk_lt_n₁.le] at h2; exact h2
    have hZ'_real_ge : (k : ℝ) * ((n₁ : ℝ) - (k : ℝ)) ≤ (Z' : ℝ) := by
      have h1 : k * (n₁ - k) ≤ Z' := (Nat.mul_le_mul_left k (by omega)).trans hZ'_ge
      have h2 : ((k * (n₁ - k) : ℕ) : ℝ) ≤ (Z' : ℝ) := Nat.cast_le.mpr h1
      rw [Nat.cast_mul, Nat.cast_sub hk_lt_n₁.le] at h2; exact h2
    have hcompl_card : (stableMeanSubset X S₁ lam0 k R k)ᶜ.card ≤ k - 1 := by
      have hcard_Sk := card_stableMeanSubset_ge_of_score_lt (by linarith) hscore
      rw [Finset.card_compl, Fintype.card_fin]; omega
    have hcompl'_card : (stableMeanSubset X' S₂ lam0 k R k)ᶜ.card ≤ k - 1 := by
      have hcard_Sk := card_stableMeanSubset_ge_of_score_lt (by linarith) hscore'
      rw [Finset.card_compl, Fintype.card_fin]; omega
    by_cases hZZ : Z' ≤ Z
    · exact sum_sub_min_le_two_div_sub hk hk_lt_n₁ i₀ v v' c c' Z Z'
        (stableMeanSubset X S₁ lam0 k R k) hZ_pos hZ'_pos hZZ hZ_real_ge hcompl_card
        hv_eq hv'_eq (stableMeanCount_le X S₁ lam0 k R) (fun i hi ↦ (hcount_diff i hi).1)
    · have hM_q : M = ∑ i : Fin n₁, (v' i - if i = i₀ then 0 else min (v' i) (v i)) := by
        rw [← hsum_q]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [q, w]; split_ifs <;> simp [min_comm]
      rw [hM_q]
      exact sum_sub_min_le_two_div_sub hk hk_lt_n₁ i₀ v' v c' c Z' Z
        (stableMeanSubset X' S₂ lam0 k R k) hZ'_pos hZ_pos (le_of_not_ge hZZ) hZ'_real_ge
        hcompl'_card hv'_eq hv_eq (stableMeanCount_le X' S₂ lam0 k R)
        (fun i hi ↦ (hcount_diff i hi).2)
  -- Step 5: Combine norm bound with M bound and elementary arithmetic.
  have hnk_lb : (15 / 16 : ℝ) * (n₁ : ℝ) ≤ (n₁ : ℝ) - (k : ℝ) := by nlinarith
  have hnk_pos : 0 < (n₁ : ℝ) - (k : ℝ) := by linarith
  have hM_le_n₁ : M ≤ (32 / 15 : ℝ) / (n₁ : ℝ) := by
    calc M ≤ 2 / ((n₁ : ℝ) - (k : ℝ)) := hM_bound
      _ ≤ 2 / ((15 / 16 : ℝ) * (n₁ : ℝ)) :=
        div_le_div_of_nonneg_left zero_le_two (by positivity) hnk_lb
      _ = (32 / 15 : ℝ) / (n₁ : ℝ) := by field_simp [hn₁_pos.ne']; ring
  have hsqrt_le : 1 + (Real.sqrt (1 - γ))⁻¹ ≤ 2 / Real.sqrt (1 - γ) := by
    have hsq_le1 : Real.sqrt (1 - γ) ≤ 1 := by
      rw [Real.sqrt_le_one]; linarith
    have hsq_pos : 0 < Real.sqrt (1 - γ) := Real.sqrt_pos.mpr h1γ_pos
    have h1 : 1 ≤ (Real.sqrt (1 - γ))⁻¹ := (one_le_inv₀ hsq_pos).mpr hsq_le1
    rw [div_eq_mul_inv]; linarith
  have hnorm_total : ‖S₁.posDefInvSqrt.toEuclideanLin (μ_hat - μ_hat')‖ ≤
      ((64 / 15 : ℝ) / (n₁ : ℝ)) * (Real.sqrt (1 - γ))⁻¹ * Real.exp 1 * Real.sqrt lam0 := by
    calc ‖S₁.posDefInvSqrt.toEuclideanLin (μ_hat - μ_hat')‖
      _ ≤ M * ((1 + (Real.sqrt (1 - γ))⁻¹) * Real.exp 1 * Real.sqrt lam0) := hnorm_le_M
      _ ≤ ((32 / 15 : ℝ) / (n₁ : ℝ)) * ((2 / Real.sqrt (1 - γ)) * Real.exp 1 * Real.sqrt lam0) :=
        mul_le_mul hM_le_n₁
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt_le (Real.exp_pos 1).le)
            (Real.sqrt_nonneg lam0))
          (by positivity) (by positivity)
      _ = ((64 / 15 : ℝ) / (n₁ : ℝ)) * (Real.sqrt (1 - γ))⁻¹ * Real.exp 1 * Real.sqrt lam0 := by
        rw [div_eq_mul_inv]; ring
  have hinv_1γ : (1 - γ)⁻¹ ≤ 1 + 2 * γ := by
    rw [inv_le_iff_one_le_mul₀ h1γ_pos]
    nlinarith
  rw [mahalanobisNormSq_def]
  calc ‖S₁.posDefInvSqrt.toEuclideanLin (μ_hat - μ_hat')‖ ^ 2
    _ ≤ (((64 / 15 : ℝ) / (n₁ : ℝ)) * (Real.sqrt (1 - γ))⁻¹ * Real.exp 1 * Real.sqrt lam0) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_total 2
    _ = ((64 / 15 : ℝ) ^ 2 * (1 - γ)⁻¹) * Real.exp 2 * lam0 / (n₁ : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, div_pow, inv_pow, Real.sq_sqrt h1γ_pos.le,
        ← Real.exp_nat_mul, Real.sq_sqrt (by linarith)]
      norm_num; ring
    _ ≤ ((1 + 2 * γ) * 38) * Real.exp 2 * lam0 / (n₁ : ℝ) ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hexp2_pos.le) (by linarith)
      have hnum : (64 / 15 : ℝ) ^ 2 ≤ 38 := by norm_num
      calc (64 / 15 : ℝ) ^ 2 * (1 - γ)⁻¹
        _ ≤ 38 * (1 + 2 * γ) := mul_le_mul hnum hinv_1γ (inv_nonneg.mpr h1γ_pos.le) (by norm_num)
        _ = (1 + 2 * γ) * 38 := by ring
    _ = (1 + 2 * γ) * 38 * Real.exp 2 * lam0 / (n₁ : ℝ) ^ 2 := by ring

end StableMeanStability

/-! ### 4. High-Probability Degree-Representativeness of Uniform Reference Sets -/

section DegreeRepresentativeness

/-- `uniformRefSetMeasure n₁ M` equals `ProbabilityTheory.uniformOn` on the family of subsets of
size `min M n₁`. -/
theorem uniformRefSetMeasure_eq_uniformOn (n₁ M : ℕ) :
    uniformRefSetMeasure n₁ M =
      uniformOn (((Finset.univ : Finset (Fin n₁)).powersetCard (min M n₁) :
        Set (Finset (Fin n₁)))) := by
  classical
  set S := (Finset.univ : Finset (Fin n₁)).powersetCard (min M n₁)
  ext E _
  rw [uniformRefSetMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    uniformOn, cond_apply (Set.Finite.measurableSet S.finite_toSet),
    Measure.count_apply_finset' MeasurableSet.of_discrete]
  have hsum_apply : (∑ R ∈ S, Measure.dirac R) E = ∑ R ∈ S, Measure.dirac R E := by
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, FunLike.coe_add, Pi.add_apply, ih]
  have hsum : (∑ R ∈ S, Measure.dirac R) E = ((S.filter (fun R ↦ R ∈ E)).card : ℝ≥0∞) := by
    rw [hsum_apply]
    have h1 : ∀ R ∈ S, Measure.dirac R E = if R ∈ E then (1 : ℝ≥0∞) else 0 := fun R _ ↦ by
      rw [Measure.dirac_apply' _ (MeasurableSet.of_discrete)]; simp [Set.indicator_apply]
    rw [Finset.sum_congr rfl h1, Finset.sum_boole]
  have hcap : ((S : Set (Finset (Fin n₁))) ∩ E) =
      ((S.filter (fun R ↦ R ∈ E) : Finset (Finset (Fin n₁))) : Set (Finset (Fin n₁))) := by
    ext R; simp
  rw [hsum, hcap, Measure.count_apply_finset' MeasurableSet.of_discrete]

/-- `uniformRefSetMeasure n₁ M` is a probability measure for all `n₁ M : ℕ`. -/
theorem isProbabilityMeasure_uniformRefSetMeasure (n₁ M : ℕ) :
    IsProbabilityMeasure (uniformRefSetMeasure n₁ M) := by
  rw [uniformRefSetMeasure_eq_uniformOn]
  set S := (Finset.univ : Finset (Fin n₁)).powersetCard (min M n₁)
  have hne : (S : Set (Finset (Fin n₁))).Nonempty := by
    rw [Finset.coe_nonempty, ← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
    exact Nat.choose_pos (min_le_right M n₁)
  exact isProbabilityMeasure_uniformOn S.finite_toSet hne

/-- High-probability degree-representativeness of $R \sim \mathcal{U}(\{R' \subseteq [n_1] :
|R'| = M\})$ via hypergeometric concentration (Fact B.1 / proof of Theorem 4.23). -/
theorem prob_not_isDegreeRepresentative_le {n₁ d M : ℕ} (hM1 : 1 ≤ M) (hMn : M ≤ n₁)
    (X : Fin n₁ → EuclideanSpace ℝ (Fin d)) (S_cov : Matrix (Fin d) (Fin d) ℝ)
    (lam0 : ℝ) {δ : ℝ} (hδ : 0 < δ) (hM_log : 18 * Real.log (12 * (n₁ : ℝ) / δ) ≤ (M : ℝ)) :
    (uniformRefSetMeasure n₁ M).real
        {R : Finset (Fin n₁) | ¬ IsDegreeRepresentative X S_cov lam0 R} ≤ δ / 6 := by
  classical
  have : IsProbabilityMeasure (uniformRefSetMeasure n₁ M) :=
    isProbabilityMeasure_uniformRefSetMeasure n₁ M
  have hn₁_pos : 0 < n₁ := lt_of_lt_of_le hM1 hMn
  have hn₁_rpos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁_pos
  have hmin : min M n₁ = M := min_eq_left hMn
  have hmeas_eq : uniformRefSetMeasure n₁ M =
      uniformOn (((Finset.univ : Finset (Fin n₁)).powersetCard M : Set (Finset (Fin n₁)))) := by
    rw [uniformRefSetMeasure_eq_uniformOn, hmin]
  let bad : Fin n₁ → Set (Finset (Fin n₁)) := fun i ↦
    {R : Finset (Fin n₁) | 1 / 6 <
      |((mahalanobisRefNeighbors X S_cov (Real.exp 2 * lam0) R i).card : ℝ) / (R.card : ℝ) -
        ((mahalanobisRefNeighbors X S_cov (Real.exp 2 * lam0) Finset.univ i).card : ℝ) /
          (n₁ : ℝ)|}
  have hunion : {R : Finset (Fin n₁) | ¬ IsDegreeRepresentative X S_cov lam0 R} =
      ⋃ i : Fin n₁, bad i := by
    ext R; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, isDegreeRepresentative_def, not_forall,
      not_le, bad]
  have hbad_i : ∀ i : Fin n₁, (uniformRefSetMeasure n₁ M).real (bad i) ≤ δ / (6 * (n₁ : ℝ)) := by
    intro i
    rw [hmeas_eq]
    set B := mahalanobisRefNeighbors X S_cov (Real.exp 2 * lam0) Finset.univ i
    let E_B : Set (Finset (Fin n₁)) := {R : Finset (Fin n₁) |
      (1 / 6 : ℝ) < |((R ∩ B).card : ℝ) / (M : ℝ) - ((Finset.univ ∩ B).card : ℝ) /
        ((Finset.univ : Finset (Fin n₁)).card : ℝ)|}
    have hset_eq : (uniformOn (((Finset.univ : Finset (Fin n₁)).powersetCard M :
        Set (Finset (Fin n₁))))).real (bad i) =
        (uniformOn (((Finset.univ : Finset (Fin n₁)).powersetCard M :
          Set (Finset (Fin n₁))))).real E_B := by
      rw [Measure.real, Measure.real]
      congr 1
      have hS_meas : MeasurableSet (((Finset.univ : Finset (Fin n₁)).powersetCard M :
          Set (Finset (Fin n₁)))) := Set.Finite.measurableSet (Finset.finite_toSet _)
      rw [uniformOn, cond_apply hS_meas, cond_apply hS_meas]
      congr 2
      ext R
      simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ,
        true_and]
      refine and_congr_right fun hR_card ↦ ?_
      have hR_inter : mahalanobisRefNeighbors X S_cov (Real.exp 2 * lam0) R i = R ∩ B := by
        ext j; simp [B, mem_mahalanobisRefNeighbors]
      simp [bad, E_B, hR_card, hR_inter, B]
    rw [hset_eq]
    have hconc := powersetCard_inter_concentration_gt (Finset.univ : Finset (Fin n₁)) B
      hM1 (by simpa using hMn) (t := 1 / 6) (by norm_num)
    have hexp : 2 * Real.exp (-2 * (1 / 6 : ℝ) ^ 2 * (M : ℝ)) ≤ δ / (6 * (n₁ : ℝ)) := by
      have hrew : -2 * (1 / 6 : ℝ) ^ 2 * (M : ℝ) = -(M : ℝ) / 18 := by ring
      rw [hrew]
      calc 2 * Real.exp (-(M : ℝ) / 18)
        _ ≤ 2 * Real.exp (-Real.log (12 * (n₁ : ℝ) / δ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two
        _ = 2 * (12 * (n₁ : ℝ) / δ)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = δ / (6 * (n₁ : ℝ)) := by field_simp [hδ.ne', hn₁_rpos.ne']; ring
    exact hconc.trans hexp
  rw [hunion]
  calc (uniformRefSetMeasure n₁ M).real (⋃ i : Fin n₁, bad i)
    _ ≤ ∑ i : Fin n₁, (uniformRefSetMeasure n₁ M).real (bad i) :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin n₁, δ / (6 * (n₁ : ℝ)) := Finset.sum_le_sum fun i _ ↦ hbad_i i
    _ = (n₁ : ℝ) * (δ / (6 * (n₁ : ℝ))) := by simp
    _ = δ / 6 := by field_simp [hn₁_rpos.ne']

end DegreeRepresentativeness

end Papers.arxiv_2503_01766
end

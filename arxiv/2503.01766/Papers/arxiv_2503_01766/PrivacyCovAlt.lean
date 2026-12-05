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

public import Papers.arxiv_2503_01766.PrivacyCov
public import Papers.arxiv_2503_01766.PrivacyCovBase

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic

/-!
# Appendix D: Alternative Dyadic-Bucket Proof of Multivariate Covariance Privacy

This module formalizes Appendix D of *Optimal Differentially Private Sampling of Unbounded
Gaussians* (`arXiv:2503.01766v1`) under standard Lean axioms:

1. **Dyadic eigenvalue-bucket sufficient condition (Lemma D.1)**:
   `dyadicEigBucket`, `mem_dyadicEigBucket`, `dyadicEigBucketZero`,
   `pairwiseDisjoint_dyadicEigBucket`, `le_of_mem_dyadicEigBucketZero`,
   `priv_anal_multi1_suff_cond_alt`, and `priv_anal_multi1_suff_cond_alt_log_ratio`.
2. **Alternative covariance-shift privacy theorem (Proposition D.2)**:
   `C₂_alt`, `C₂_alt_def`, `C₂_alt_pos`, `one_le_C₂_alt`, `priv_anal_multi1_alt`,
   `priv_anal_multi1_alt_ptr`, `priv_anal_multi1_alt_of_three_le`, and the compiling
   counterexample `priv_anal_multi1_alt_counterexample` to the literal `λ₀ = 1` bound in
   Proposition D.2.

## Main declarations

- `Papers.arxiv_2503_01766.dyadicEigBucket`,
  `Papers.arxiv_2503_01766.mem_dyadicEigBucket`,
  `Papers.arxiv_2503_01766.dyadicEigBucketZero`,
  `Papers.arxiv_2503_01766.pairwiseDisjoint_dyadicEigBucket`,
  `Papers.arxiv_2503_01766.le_of_mem_dyadicEigBucketZero`,
  `Papers.arxiv_2503_01766.priv_anal_multi1_suff_cond_alt`,
  `Papers.arxiv_2503_01766.priv_anal_multi1_suff_cond_alt_log_ratio`.
- `Papers.arxiv_2503_01766.C₂_alt`, `Papers.arxiv_2503_01766.C₂_alt_def`,
  `Papers.arxiv_2503_01766.C₂_alt_pos`, `Papers.arxiv_2503_01766.one_le_C₂_alt`,
  `Papers.arxiv_2503_01766.priv_anal_multi1_alt`,
  `Papers.arxiv_2503_01766.priv_anal_multi1_alt_ptr`,
  `Papers.arxiv_2503_01766.priv_anal_multi1_alt_of_three_le`,
  `Papers.arxiv_2503_01766.priv_anal_multi1_alt_counterexample`.

## Source correspondence

- `priv_proof_alt.tex`:
  Lemma D.1 and Proposition D.2.

## Formalization Notes

- In Proposition D.2 (`priv_proof_alt.tex`, lines 116–129,
  `arXiv:2503.01766v1`), the literal sample complexity formula
  $n_2 \ge C_2 \lambda_0 \log(\lambda_0)(\log\log(\lambda_0) + \log(1/\delta)) / \varepsilon$
  has $\log\log\lambda_0$ undefined for $\lambda_0 \le 1$, negative on $(1, e)$, and $0$ at
  $\lambda_0 = e$. At $d = 1, \varepsilon = 1, \lambda_0 = e^{\delta/2} > 1$ (where every
  logarithm is evaluated at a strictly positive argument), the RHS is strictly negative for all
  $C_2 \ge 1$, allowing privacy loss $D_{e^{\varepsilon/2}} > \delta$ at $n_2 = 10$
  (`priv_anal_multi1_alt_counterexample`). Moreover, Appendix D's dyadic-bucket argument uses
  $\ell_{\max} = \lceil \log_2(64 e^2 \lambda_0 (1 + 2\gamma) / \varepsilon) \rceil$, giving
  `priv_anal_multi1_alt` / `priv_anal_multi1_alt_ptr` with $\log(\max(2, \lambda_0 / \varepsilon))$
  and $\log\log(\max(3, \lambda_0 / \varepsilon))$. For $\lambda_0 \ge 3$, the original literal
  formula holds via Proposition 4.18 (`priv_anal_multi1_alt_of_three_le`).
-/

@[expose] public section
noncomputable section

open InformationTheory Matrix MeasureTheory ProbabilityTheory Real Set Metric TauCeti.Probability
open scoped BigOperators ENNReal NNReal MatrixOrder RealInnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2503_01766

/-! ### 1. Dyadic Eigenvalue-Bucket Sufficient Condition (Lemma D.1) -/

section DyadicBuckets

/-- The `ℓ`-th dyadic eigenvalue bucket `B_ℓ` for `ℓ = l.1 + 1`. -/
def dyadicEigBucket {d l_max : ℕ} (lam : Fin d → ℝ) (γ : ℝ) (l : Fin l_max) : Finset (Fin d) :=
  Finset.univ.filter fun i : Fin d ↦
    γ * (1 + 2 * γ) / (2 : ℝ) ^ (l.1 + 1) < lam i - 1 ∧
      lam i - 1 ≤ γ * (1 + 2 * γ) / (2 : ℝ) ^ l.1

theorem mem_dyadicEigBucket {d l_max : ℕ} (lam : Fin d → ℝ) (γ : ℝ) (l : Fin l_max) (i : Fin d) :
    i ∈ dyadicEigBucket lam γ l ↔
      γ * (1 + 2 * γ) / (2 : ℝ) ^ (l.1 + 1) < lam i - 1 ∧
        lam i - 1 ≤ γ * (1 + 2 * γ) / (2 : ℝ) ^ l.1 := by
  simp [dyadicEigBucket]

/-- The residual eigenvalue bucket `B₀ = [d] \ ⋃_{ℓ=1}^{ℓ_max} B_ℓ`. -/
def dyadicEigBucketZero {d l_max : ℕ} (lam : Fin d → ℝ) (γ : ℝ) : Finset (Fin d) :=
  Finset.univ \ Finset.biUnion Finset.univ (dyadicEigBucket (l_max := l_max) lam γ)

/-- Pairwise disjointness of the dyadic eigenvalue buckets `dyadicEigBucket lam γ l`. -/
theorem pairwiseDisjoint_dyadicEigBucket {d l_max : ℕ} (lam : Fin d → ℝ) (γ : ℝ) (hγ : 0 ≤ γ) :
    ((Finset.univ : Finset (Fin l_max)) : Set (Fin l_max)).PairwiseDisjoint
      (dyadicEigBucket lam γ) := by
  intro l₁ _ l₂ _ hne; change Disjoint (dyadicEigBucket lam γ l₁) (dyadicEigBucket lam γ l₂)
  rw [Finset.disjoint_left]; intro i hi₁ hi₂; rw [mem_dyadicEigBucket] at hi₁ hi₂
  have hlt_or_gt : l₁.1 < l₂.1 ∨ l₂.1 < l₁.1 := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
  have hnum_nn : 0 ≤ γ * (1 + 2 * γ) := by positivity
  rcases hlt_or_gt with hlt | hlt
  · have hpow : (2 : ℝ) ^ (l₁.1 + 1) ≤ (2 : ℝ) ^ l₂.1 := pow_le_pow_right₀ (by norm_num) hlt
    have hdiv := div_le_div_of_nonneg_left hnum_nn (by positivity) hpow; linarith
  · have hpow : (2 : ℝ) ^ (l₂.1 + 1) ≤ (2 : ℝ) ^ l₁.1 := pow_le_pow_right₀ (by norm_num) hlt
    have hdiv := div_le_div_of_nonneg_left hnum_nn (by positivity) hpow; linarith

/-- If `λᵢ - 1 ≤ γ(1 + 2γ)` and `i ∈ B₀`, then `λᵢ - 1 ≤ γ(1 + 2γ) / 2^ℓ_max`. -/
theorem le_of_mem_dyadicEigBucketZero {d l_max : ℕ} {lam : Fin d → ℝ} {γ : ℝ}
    {i : Fin d} (hi_top : lam i - 1 ≤ γ * (1 + 2 * γ))
    (hi0 : i ∈ dyadicEigBucketZero (l_max := l_max) lam γ) :
    lam i - 1 ≤ γ * (1 + 2 * γ) / (2 : ℝ) ^ l_max := by
  simp only [dyadicEigBucketZero, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_biUnion, not_exists] at hi0
  have hstep : ∀ k : ℕ, k ≤ l_max → lam i - 1 ≤ γ * (1 + 2 * γ) / (2 : ℝ) ^ k := by
    intro k; induction k with
    | zero => intro _; simpa using hi_top
    | succ k ih =>
      intro hk; have hk_le := ih (Nat.le_of_succ_le hk)
      have hnot := hi0 ⟨k, hk⟩; rw [mem_dyadicEigBucket] at hnot
      by_contra! hgt; exact hnot ⟨hgt, hk_le⟩
  exact hstep l_max le_rfl

/-- **Lemma D.1**: under the dyadic eigenvalue bucket
projection bounds, $s^\top (M - I_d) s \le \varepsilon / (4 n_2)$. -/
theorem priv_anal_multi1_suff_cond_alt {d n₂ l_max : ℕ} (hn₂ : 0 < n₂)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) {ε lam0 : ℝ} (hε : 0 ≤ ε) (hlam0 : 0 < lam0)
    (hγ_le : 8 * Real.exp 2 * lam0 / (n₂ : ℝ) ≤ 1 / 4)
    (heig_top : ∀ i : Fin d, (isHermitian_iff_isSymm.mpr hM).eigenvalues i - 1 ≤
        (8 * Real.exp 2 * lam0 / (n₂ : ℝ)) * (1 + 2 * (8 * Real.exp 2 * lam0 / (n₂ : ℝ))))
    (hl_max : (8 * Real.exp 2 * lam0 / (n₂ : ℝ)) *
        (1 + 2 * (8 * Real.exp 2 * lam0 / (n₂ : ℝ))) / (2 : ℝ) ^ l_max ≤ ε / (8 * (n₂ : ℝ)))
    {s : EuclideanSpace ℝ (Fin d)} (hs : ‖s‖ ≤ 1) (hbucket : ∀ l : Fin l_max,
      ∑ i ∈ dyadicEigBucket ((isHermitian_iff_isSymm.mpr hM).eigenvalues)
          (8 * Real.exp 2 * lam0 / (n₂ : ℝ)) l,
        ⟪(isHermitian_iff_isSymm.mpr hM).eigenvectorBasis i, s⟫ ^ 2 ≤
        (2 : ℝ) ^ l.1 * ε / (96 * Real.exp 2 * lam0 * (l_max : ℝ))) :
    s.ofLp ⬝ᵥ ((M - 1) *ᵥ s.ofLp) ≤ ε / (4 * (n₂ : ℝ)) := by
  have hn₂0 : (n₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₂.ne'
  set hH : M.IsHermitian := isHermitian_iff_isSymm.mpr hM
  set lam : Fin d → ℝ := hH.eigenvalues
  set v := hH.eigenvectorBasis
  set γ : ℝ := 8 * Real.exp 2 * lam0 / (n₂ : ℝ)
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  rw [dotProduct_mulVec_sub_one_eq_sum_of_isSymm hM s]
  change ∑ i : Fin d, (lam i - 1) * ⟪v i, s⟫ ^ 2 ≤ ε / (4 * (n₂ : ℝ))
  set U : Finset (Fin d) := Finset.biUnion Finset.univ (dyadicEigBucket (l_max := l_max) lam γ)
  set B₀ : Finset (Fin d) := dyadicEigBucketZero (l_max := l_max) lam γ
  have hsplit : ∑ i : Fin d, (lam i - 1) * ⟪v i, s⟫ ^ 2 =
      (∑ i ∈ U, (lam i - 1) * ⟪v i, s⟫ ^ 2) + ∑ i ∈ B₀, (lam i - 1) * ⟪v i, s⟫ ^ 2 := by
    have hdisj : Disjoint U B₀ := Finset.disjoint_sdiff
    have hunion : U ∪ B₀ = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ U)
    rw [← Finset.sum_union hdisj, hunion]
  rw [hsplit]
  have hB₀_le : ∑ i ∈ B₀, (lam i - 1) * ⟪v i, s⟫ ^ 2 ≤ ε / (8 * (n₂ : ℝ)) := by
    calc ∑ i ∈ B₀, (lam i - 1) * ⟪v i, s⟫ ^ 2
      _ ≤ ∑ i ∈ B₀, (ε / (8 * (n₂ : ℝ))) * ⟪v i, s⟫ ^ 2 :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
          ((le_of_mem_dyadicEigBucketZero (heig_top i) hi).trans hl_max) (sq_nonneg _)
      _ = (ε / (8 * (n₂ : ℝ))) * ∑ i ∈ B₀, ⟪v i, s⟫ ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ (ε / (8 * (n₂ : ℝ))) * ∑ i : Fin d, ⟪v i, s⟫ ^ 2 := mul_le_mul_of_nonneg_left
          (Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg _) (by positivity)
      _ = (ε / (8 * (n₂ : ℝ))) * ‖s‖ ^ 2 := by
        congr 1; rw [← v.sum_sq_norm_inner_right s]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      _ ≤ (ε / (8 * (n₂ : ℝ))) * 1 := mul_le_mul_of_nonneg_left
          (by simpa using pow_le_pow_left₀ (norm_nonneg s) hs 2) (by positivity)
      _ = ε / (8 * (n₂ : ℝ)) := mul_one _
  have hU_le : ∑ i ∈ U, (lam i - 1) * ⟪v i, s⟫ ^ 2 ≤ ε / (8 * (n₂ : ℝ)) := by
    rw [Finset.sum_biUnion (pairwiseDisjoint_dyadicEigBucket lam γ hγ_pos.le)]
    by_cases hl0 : l_max = 0
    · subst hl0; simp only [Finset.univ_eq_empty, Finset.sum_empty]; positivity
    · have hl_pos : 0 < (l_max : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hl0)
      calc ∑ l : Fin l_max, ∑ i ∈ dyadicEigBucket lam γ l, (lam i - 1) * ⟪v i, s⟫ ^ 2
        _ ≤ ∑ l : Fin l_max, ∑ i ∈ dyadicEigBucket lam γ l,
                (γ * (1 + 2 * γ) / (2 : ℝ) ^ l.1) * ⟪v i, s⟫ ^ 2 :=
          Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_right ((mem_dyadicEigBucket lam γ l i).mp hi).2 (sq_nonneg _)
        _ = ∑ l : Fin l_max, (γ * (1 + 2 * γ) / (2 : ℝ) ^ l.1) *
                ∑ i ∈ dyadicEigBucket lam γ l, ⟪v i, s⟫ ^ 2 :=
          Finset.sum_congr rfl fun l _ ↦ by rw [← Finset.mul_sum]
        _ ≤ ∑ l : Fin l_max, (γ * (1 + 2 * γ) / (2 : ℝ) ^ l.1) *
                ((2 : ℝ) ^ l.1 * ε / (96 * Real.exp 2 * lam0 * (l_max : ℝ))) :=
          Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hbucket l) (by positivity)
        _ = γ * (1 + 2 * γ) * ε / (96 * Real.exp 2 * lam0) := by
          have hterm (l : Fin l_max) : (γ * (1 + 2 * γ) / (2 : ℝ) ^ l.1) *
              ((2 : ℝ) ^ l.1 * ε / (96 * Real.exp 2 * lam0 * (l_max : ℝ))) =
              γ * (1 + 2 * γ) * ε / (96 * Real.exp 2 * lam0 * (l_max : ℝ)) := by
            have hpow_ne : (2 : ℝ) ^ l.1 ≠ 0 := pow_ne_zero _ (by norm_num)
            field_simp [hpow_ne]
          simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hexp_ne : Real.exp 2 ≠ 0 := (Real.exp_pos 2).ne'
          field_simp [hl_pos.ne', hexp_ne, hlam0.ne']
        _ ≤ ε / (8 * (n₂ : ℝ)) := by
          have h1 : 1 + 2 * γ ≤ 3 / 2 := by linarith
          have h2 : γ * (1 + 2 * γ) ≤ 12 * Real.exp 2 * lam0 / (n₂ : ℝ) := by
            calc γ * (1 + 2 * γ)
              _ ≤ γ * (3 / 2) := mul_le_mul_of_nonneg_left h1 hγ_pos.le
              _ = 12 * Real.exp 2 * lam0 / (n₂ : ℝ) := by dsimp [γ]; ring
          have h3 : (12 * Real.exp 2 * lam0 / (n₂ : ℝ)) * ε / (96 * Real.exp 2 * lam0) =
              ε / (8 * (n₂ : ℝ)) := by
            have hexp_ne : Real.exp 2 ≠ 0 := (Real.exp_pos 2).ne'
            field_simp [hn₂0, hexp_ne, hlam0.ne']; ring
          rw [← h3]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hε) (by positivity)
  have hhalf : ε / (8 * (n₂ : ℝ)) + ε / (8 * (n₂ : ℝ)) = ε / (4 * (n₂ : ℝ)) := by ring
  linarith

/-- Combined dyadic-bucket sufficient condition and log-density ratio bound. -/
theorem priv_anal_multi1_suff_cond_alt_log_ratio {d n₂ l_max : ℕ} (hdn : d + 2 ≤ n₂)
    {M M' : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) (hM' : M'.PosDef)
    {ε lam0 : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hlam0 : 0 < lam0)
    (hγε : 8 * Real.exp 2 * lam0 / (n₂ : ℝ) ≤ ε / 4) (htrM' : (M' - 1).traceNorm ≤
      (1 + 2 * (8 * Real.exp 2 * lam0 / (n₂ : ℝ))) * (8 * Real.exp 2 * lam0 / (n₂ : ℝ)))
    (heig_top : ∀ i : Fin d, (isHermitian_iff_isSymm.mpr hM).eigenvalues i - 1 ≤
        (8 * Real.exp 2 * lam0 / (n₂ : ℝ)) * (1 + 2 * (8 * Real.exp 2 * lam0 / (n₂ : ℝ))))
    (hl_max : (8 * Real.exp 2 * lam0 / (n₂ : ℝ)) *
        (1 + 2 * (8 * Real.exp 2 * lam0 / (n₂ : ℝ))) / (2 : ℝ) ^ l_max ≤ ε / (8 * (n₂ : ℝ)))
    {s : EuclideanSpace ℝ (Fin d)} (hs_norm : ‖s‖ ^ 2 < 1)
    (hsM_half : s.ofLp ⬝ᵥ (M *ᵥ s.ofLp) ≤ 1 / 2) (hbucket : ∀ l : Fin l_max,
      ∑ i ∈ dyadicEigBucket ((isHermitian_iff_isSymm.mpr hM).eigenvalues)
          (8 * Real.exp 2 * lam0 / (n₂ : ℝ)) l,
        ⟪(isHermitian_iff_isSymm.mpr hM).eigenvectorBasis i, s⟫ ^ 2 ≤
        (2 : ℝ) ^ l.1 * ε / (96 * Real.exp 2 * lam0 * (l_max : ℝ))) :
    (1 / 2 : ℝ) * Real.log M'.det + ((n₂ : ℝ) - (d : ℝ) - 2) / 2 *
        Real.log ((1 - ‖s‖ ^ 2) / (1 - s.ofLp ⬝ᵥ (M *ᵥ s.ofLp))) ≤ ε / 2 := by
  have hn₂ : 0 < n₂ := by omega
  have hγ_le : 8 * Real.exp 2 * lam0 / (n₂ : ℝ) ≤ 1 / 4 := by linarith
  have hs_le1 : ‖s‖ ≤ 1 := by nlinarith [norm_nonneg s]
  have hsM_diff := priv_anal_multi1_suff_cond_alt hn₂ hM hε0 hlam0 hγ_le heig_top hl_max
    hs_le1 hbucket
  exact (priv_anal_multi1_suff_cond_log_ratio hdn hM' (by positivity) hγε hε1 htrM'
    hs_norm hsM_half hsM_diff).2.2

end DyadicBuckets

/-! ### 2. Alternative Multivariate Covariance Privacy Theorem (Proposition D.2) -/

section AltMultivariateCovPrivacy

/-- Explicit absolute sample-complexity constant $C_{2,\mathrm{alt}} = 360000 e^2$ for
Proposition D.2 (`priv_anal_multi1_alt`). -/
def C₂_alt : ℝ := 360000 * Real.exp 2

/-- Unfolding identity for `C₂_alt`. -/
theorem C₂_alt_def : C₂_alt = 360000 * Real.exp 2 := rfl

/-- Strict positivity of `C₂_alt`. -/
theorem C₂_alt_pos : 0 < C₂_alt := by rw [C₂_alt_def]; positivity

/-- `1 ≤ C₂_alt`. -/
theorem one_le_C₂_alt : 1 ≤ C₂_alt := by
  rw [C₂_alt_def]
  have h : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  linarith

/-- Cardinality bound $|B_\ell| < 2^{\ell + 1}$ for each dyadic eigenvalue bucket $B_\ell$ when
$\sum_i (\lambda_i - 1) \le (1 + 2\gamma)\gamma$ and $\lambda_i \ge 1$. -/
private lemma card_dyadicEigBucket_le {d l_max : ℕ} {lam : Fin d → ℝ} {γ : ℝ} (hγ0 : 0 < γ)
    (htr : ∑ i : Fin d, (lam i - 1) ≤ (1 + 2 * γ) * γ)
    (hge1 : ∀ i : Fin d, 1 ≤ lam i) (l : Fin l_max) :
    (dyadicEigBucket lam γ l).card < 2 ^ (l.1 + 1) := by
  set B := dyadicEigBucket lam γ l
  have hnum_pos : 0 < γ * (1 + 2 * γ) := by positivity
  by_cases hB : B = ∅
  · simp [hB]
  · have hlt : (B.card : ℝ) * (γ * (1 + 2 * γ) / (2 : ℝ) ^ (l.1 + 1)) < γ * (1 + 2 * γ) := by
      have h1 := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hB)
        fun i hi ↦ ((mem_dyadicEigBucket lam γ l i).mp hi).1
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have h2 := (Finset.sum_le_univ_sum_of_nonneg (s := B) fun i ↦
        sub_nonneg.mpr (hge1 i)).trans (by linarith : ∑ i : Fin d, (lam i - 1) ≤ γ * (1 + 2 * γ))
      exact h1.trans_le h2
    rw [mul_div_assoc', ← div_mul_eq_mul_div] at hlt
    have hreal : (B.card : ℝ) < (2 : ℝ) ^ (l.1 + 1) :=
      (div_lt_one (by positivity)).mp (lt_of_mul_lt_mul_right (by linarith) hnum_pos.le)
    exact_mod_cast hreal

/-- For any orthonormal basis $v$ of $\mathbb{R}^d$ and nonempty subset $B \subseteq [d]$
with $d < n_2$, the projection energy $\sum_{i \in B} \langle v_i, s \rangle^2$ for
$s \sim \text{firstCoordsLaw } n_2 d$ has law $\mathrm{Beta}(|B|/2, (n_2 - |B|)/2)$. -/
private lemma firstCoordsLaw_sum_sq_inner_eq_beta {n₂ d : ℕ} (hdn : d < n₂)
    (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {B : Finset (Fin d)} (hB : B.Nonempty) :
    (firstCoordsLaw n₂ d).map (fun s ↦ ∑ i ∈ B, ⟪v i, s⟫ ^ 2) =
      betaMeasure ((B.card : ℝ) / 2) (((n₂ : ℝ) - (B.card : ℝ)) / 2) := by
  let m : ℕ := B.card
  let eB : B ≃ Fin m := B.equivFin
  have hm_pos : 0 < m := Finset.card_pos.mpr hB
  have hm_le : m ≤ d := by simpa [m] using B.card_le_univ
  have hBc_card : Bᶜ.card = d - m := by rw [Finset.card_compl, Fintype.card_fin]
  let eBc : {x : Fin d // x ∈ Bᶜ} ≃ Fin (d - m) := Bᶜ.equivFin.trans (finCongr hBc_card)
  let fσ : Fin m ⊕ Fin (d - m) → Fin d := fun
    | Sum.inl j => (eB.symm j).1
    | Sum.inr k => (eBc.symm k).1
  have hfσ_inj : Function.Injective fσ := by
    rintro (j₁ | k₁) (j₂ | k₂) h
    · exact congrArg Sum.inl (eB.symm.injective (Subtype.ext h))
    · exfalso; have h2 := (eBc.symm k₂).2
      rw [Finset.mem_compl, show (eBc.symm k₂).1 = (eB.symm j₁).1 from h.symm] at h2
      exact h2 (eB.symm j₁).2
    · exfalso; have h1 := (eBc.symm k₁).2
      rw [Finset.mem_compl, show (eBc.symm k₁).1 = (eB.symm j₂).1 from h] at h1
      exact h1 (eB.symm j₂).2
    · exact congrArg Sum.inr (eBc.symm.injective (Subtype.ext h))
  have hfσ_card : Fintype.card (Fin m ⊕ Fin (d - m)) = Fintype.card (Fin d) := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  let eSum : Fin d ≃ Fin m ⊕ Fin (d - m) :=
    ((Fin.castOrderIso (by omega : m + (d - m) = d)).toEquiv.symm).trans finSumFinEquiv.symm
  let g_idx : Fin d ≃ Fin d :=
    eSum.trans (Equiv.ofBijective fσ ((Fintype.bijective_iff_injective_and_card fσ).mpr
      ⟨hfσ_inj, hfσ_card⟩))
  let w := v.reindex g_idx.symm
  have hw_cast : ∀ j : Fin m, w (j.castLE hm_le) = v (eB.symm j).1 := fun j ↦ by
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm]
    congr 1; change fσ (eSum (j.castLE hm_le)) = (eB.symm j).1
    have hcast :
        ((Fin.castOrderIso (by omega : m + (d - m) = d)).toEquiv.symm (j.castLE hm_le)) =
          finSumFinEquiv (Sum.inl j) := by
      apply Fin.ext; simp [finSumFinEquiv_apply_left]
    change fσ (finSumFinEquiv.symm ((Fin.castOrderIso _).toEquiv.symm (j.castLE hm_le))) = _
    rw [hcast, Equiv.symm_apply_apply]
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let Q₀ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    w.equiv e (Equiv.refl (Fin d))
  let Qmat : Matrix (Fin d) (Fin d) ℝ := Q₀.toMatrix e.toBasis e.toBasis
  let Q : Matrix.orthogonalGroup (Fin d) ℝ := ⟨Qmat, Q₀.toMatrix_mem_unitaryGroup e e⟩
  have hQ_apply : ∀ s : EuclideanSpace ℝ (Fin d), Q.1.toEuclideanLin s = Q₀ s := fun s ↦ by
    dsimp [Q, Qmat]; rw [toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]; rfl
  have hcoord : ∀ (s : EuclideanSpace ℝ (Fin d)) (j : Fin m),
      (Q.1.toEuclideanLin s) (j.castLE hm_le) = ⟪v (eB.symm j).1, s⟫ := fun s j ↦ by
    rw [hQ_apply, ← hw_cast j]
    have hinner : ∀ x : EuclideanSpace ℝ (Fin d),
        (Q₀ x) (j.castLE hm_le) = ⟪w (j.castLE hm_le), x⟫ := fun x ↦ by
      rw [← EuclideanSpace.basisFun_inner (x := Q₀ x) (i := j.castLE hm_le)]
      have hpre : Q₀ (w (j.castLE hm_le)) = e (j.castLE hm_le) := by
        dsimp [Q₀]
        have hrepr : w.repr (w (j.castLE hm_le)) = EuclideanSpace.single (j.castLE hm_le) 1 :=
          w.repr_self (j.castLE hm_le)
        rw [OrthonormalBasis.equiv_apply, hrepr]
        simp [EuclideanSpace.single]
      rw [← hpre, Q₀.inner_map_map]
    exact hinner s
  have hsum_eq : (fun s : EuclideanSpace ℝ (Fin d) ↦ ∑ i ∈ B, ⟪v i, s⟫ ^ 2) =
      ((fun u : EuclideanSpace ℝ (Fin m) ↦ ‖u‖ ^ 2) ∘ firstCoords hm_le) ∘
        Q.1.toEuclideanLin := by
    funext s; simp only [Function.comp_apply, norm_sq_firstCoords]
    have hB_sum : ∑ i ∈ B, ⟪v i, s⟫ ^ 2 = ∑ x : B, ⟪v x.1, s⟫ ^ 2 :=
      (Finset.sum_coe_sort B _).symm
    rw [hB_sum, ← Equiv.sum_comp eB.symm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← hcoord s j]
  have hQ_meas : Measurable (Q.1.toEuclideanLin : EuclideanSpace ℝ (Fin d) → _) :=
    (LinearMap.toContinuousLinearMap Q.1.toEuclideanLin).continuous.measurable
  have hfc_meas :
      Measurable ((fun u : EuclideanSpace ℝ (Fin m) ↦ ‖u‖ ^ 2) ∘ firstCoords hm_le) :=
    (continuous_norm.pow 2).measurable.comp (by fun_prop)
  rw [hsum_eq, ← Measure.map_map hfc_meas hQ_meas,
    map_orthogonal_firstCoordsLaw n₂ d Q, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_firstCoords_firstCoordsLaw hdn.le hm_le,
    firstCoordsLaw_of_le (hm_le.trans hdn.le), Measure.map_map (by fun_prop) (by fun_prop)]
  simpa [Function.comp_def, m, Nat.cast_sub (hm_le.trans hdn.le)] using
    map_norm_sq_firstCoords_uniformSphereMeasure hm_pos (lt_of_le_of_lt hm_le hdn)

/-- First-term norm-tail bound in Appendix D (`priv_anal_multi1_alt`) via
`betaMeasure_gt_le_of_mul_ge`. -/
private lemma alt_norm_tail_le {n₂ d : ℕ} (hd0 : 0 < d) (hdn : d < n₂)
    {ε δ lam0 : ℝ} (hδ0 : 0 < δ) (hlam1 : 1 ≤ lam0) (hd_lam : (d : ℝ) ≤ lam0)
    (hlog2 : 2 ≤ Real.log (1 / δ)) (hC₂_base : 360000 * Real.exp 2 * lam0 ≤ (n₂ : ℝ))
    (hn₂_ge_prod : 240000 * Real.exp 2 * lam0 *
      (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ)) ≤ (n₂ : ℝ))
    (hlog_sum_ge2 : 2 ≤ Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ)) :
    let τ_norm := (4 * lam0 + 64 * Real.log (8 / δ)) / (n₂ : ℝ)
    τ_norm ≤ 3 / 8 ∧
      (firstCoordsLaw n₂ d).real {t : EuclideanSpace ℝ (Fin d) | τ_norm < ‖t‖ ^ 2} ≤ δ / 2 := by
  intro τ_norm
  have hn₂_cov_pos : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp2_ge3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
  have hlog8 : Real.log (8 / δ) ≤ 3 * Real.log (1 / δ) := by
    have h1 : Real.log (8 / δ) = Real.log 8 + Real.log (1 / δ) := by
      rw [show 8 / δ = 8 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]
    have h8 : Real.log 8 ≤ 4 := by
      have hle : (8 : ℝ) ≤ Real.exp 4 := by
        have he1 : 2.71 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hpow : (2.71 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) he1 4
        have h8_le : (8 : ℝ) ≤ (2.71 : ℝ) ^ 4 := by norm_num
        rw [show Real.exp 4 = Real.exp 1 ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
        exact h8_le.trans hpow
      exact (Real.log_le_log (by norm_num) hle).trans (by rw [Real.log_exp])
    linarith
  have hτ_le_38 : τ_norm ≤ 3 / 8 := by
    have hnum : 4 * lam0 + 64 * Real.log (8 / δ) ≤
        200 * lam0 * (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ)) := by
      have hlam_sum_mul : lam0 * 2 ≤
          lam0 * (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ)) :=
        mul_le_mul_of_nonneg_left hlog_sum_ge2 (by positivity)
      have hlog_mul : Real.log (1 / δ) ≤
          lam0 * (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ)) := by
        have h1 : 1 * Real.log (1 / δ) ≤ lam0 * Real.log (1 / δ) :=
          mul_le_mul_of_nonneg_right hlam1 (by linarith)
        have h2 : lam0 * Real.log (1 / δ) ≤
            lam0 * (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ)) := by
          have hlog3_nn : 0 ≤ Real.log (Real.log (max 3 (lam0 / ε))) := by
            have h13 : (1 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
            exact Real.log_nonneg (h13.le.trans (Real.log_le_log (by norm_num) (le_max_left _ _)))
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hlog3_nn) (by positivity)
        linarith
      linarith
    dsimp [τ_norm]; rw [div_le_iff₀ hn₂_cov_pos]
    have h120 : (200 : ℝ) * lam0 *
          (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ)) ≤
        (3 / 8 : ℝ) * (240000 * Real.exp 2 * lam0 *
          (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ))) := by
      have h200_le : (200 : ℝ) ≤ (3 / 8 : ℝ) * (240000 * Real.exp 2) := by linarith
      have hprod_nn :
          0 ≤ lam0 * (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ)) := by
        positivity
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h200_le hprod_nn
    linarith
  refine ⟨hτ_le_38, ?_⟩
  have hbeta : (firstCoordsLaw n₂ d).map (fun t : EuclideanSpace ℝ (Fin d) ↦ ‖t‖ ^ 2) =
      betaMeasure ((d : ℝ) / 2) (((n₂ : ℝ) - (d : ℝ)) / 2) := by
    rw [firstCoordsLaw_of_le hdn.le, Measure.map_map (by fun_prop) (by fun_prop)]
    simpa [Function.comp_def] using map_norm_sq_firstCoords_uniformSphereMeasure hd0 hdn
  have hmeas_eq : (firstCoordsLaw n₂ d).real {t : EuclideanSpace ℝ (Fin d) | τ_norm < ‖t‖ ^ 2} =
      (betaMeasure ((d : ℝ) / 2) (((n₂ : ℝ) - (d : ℝ)) / 2)).real {x : ℝ | τ_norm < x} := by
    rw [← hbeta, Measure.real_def, Measure.real_def,
      show ({x : ℝ | τ_norm < x} : Set ℝ) = Ioi τ_norm from rfl,
      Measure.map_apply (by fun_prop : Measurable fun t : EuclideanSpace ℝ (Fin d) ↦ ‖t‖ ^ 2)
        measurableSet_Ioi]
    rfl
  rw [hmeas_eq]
  have h2d : 2 * d ≤ n₂ := by
    have h2d_le : (2 : ℝ) * (d : ℝ) ≤ 360000 * Real.exp 2 * lam0 := by
      have h1 : (2 : ℝ) * (d : ℝ) ≤ 2 * lam0 := by linarith
      have h2 : (2 : ℝ) * lam0 ≤ 360000 * Real.exp 2 * lam0 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact h1.trans h2
    exact_mod_cast (h2d_le.trans hC₂_base)
  have hlog8_pos : 0 < Real.log (8 / δ) := by
    have : 2 ≤ Real.log (8 / δ) :=
      hlog2.trans (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num)
        hδ0.le))
    linarith
  refine betaMeasure_gt_le_of_mul_ge hd0 h2d (half_pos hδ0) ?_ ?_ ?_
  · rw [div_le_iff₀ hn₂_cov_pos]; dsimp [τ_norm]
    have hmul : ((4 * lam0 + 64 * Real.log (8 / δ)) / (n₂ : ℝ)) / 2 * (n₂ : ℝ) =
        2 * lam0 + 32 * Real.log (8 / δ) := by
      field_simp [hn₂_cov_pos.ne']; ring
    rw [hmul]
    have h4l : (d : ℝ) ≤ 2 * lam0 := by linarith
    have hlog8_nn : 0 ≤ Real.log (8 / δ) := by linarith
    linarith
  · dsimp [τ_norm]
    rw [show ((n₂ : ℝ) / 4) * (((4 * lam0 + 64 * Real.log (8 / δ)) / (n₂ : ℝ)) / 2) =
        (lam0 / 2) + 8 * Real.log (8 / δ) by field_simp [hn₂_cov_pos.ne']; ring]
    linarith
  · dsimp [τ_norm]
    rw [show (1 / 4 : ℝ) * (((n₂ : ℝ) / 4) *
          (((4 * lam0 + 64 * Real.log (8 / δ)) / (n₂ : ℝ)) / 2)) =
        lam0 / 8 + 2 * Real.log (8 / δ) by field_simp [hn₂_cov_pos.ne']; ring,
      show (2 : ℝ) / (δ / 2) = 4 / δ by ring]
    have h48 : Real.log (4 / δ) ≤ Real.log (8 / δ) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hδ0.le)
    linarith [show (0 : ℝ) ≤ lam0 / 8 by positivity]

private lemma two_point_seven_pow_le_exp (n : ℕ) : (2.71 : ℝ) ^ n ≤ Real.exp n := by
  rw [show Real.exp (n : ℝ) = Real.exp 1 ^ n by rw [← Real.exp_nat_mul, mul_one]]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) n

/-- Single-bucket Beta tail bound in Appendix D (`priv_anal_multi1_alt`). -/
private lemma alt_bucket_tail_le {n₂ d l_max : ℕ} (hdn : d < n₂) (hl_max_pos : 0 < l_max)
    (U : Matrix.orthogonalGroup (Fin d) ℝ)
    (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {lam : Fin d → ℝ} {γ ε δ lam0 N_raw : ℝ}
    (hγ0 : 0 < γ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hlam1 : 1 ≤ lam0)
    (hlam_ge1 : ∀ i : Fin d, 1 ≤ lam i) (hsum_lam : ∑ i : Fin d, (lam i - 1) ≤ (1 + 2 * γ) * γ)
    (hN_raw_def : N_raw = 96 * Real.exp 2 * lam0 / ε)
    (hl_max_ub : (l_max : ℝ) ≤ 25 * Real.log (max 2 (lam0 / ε)))
    (h2lmax_lt : (2 : ℝ) ^ l_max < 2 * N_raw + 2)
    (hlog_max2_lb : (2 / 3 : ℝ) ≤ Real.log (max 2 (lam0 / ε)))
    (hlog_sum_ge2 : 2 ≤ Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ))
    (hlog_prod_ge1 : (1 : ℝ) ≤ Real.log (max 2 (lam0 / ε)) *
      (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ)))
    (hn₂_mul : C₂_alt * lam0 * Real.log (max 2 (lam0 / ε)) *
      (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ)) ≤ (n₂ : ℝ) * ε)
    (hlog3_gt1 : 1 < Real.log (max 3 (lam0 / ε)))
    (hloglog_nn : 0 ≤ Real.log (Real.log (max 3 (lam0 / ε))))
    (hlog2 : 2 ≤ Real.log (1 / δ))
    (l : Fin l_max) :
    (firstCoordsLaw n₂ d).real
        {t : EuclideanSpace ℝ (Fin d) |
          (2 : ℝ) ^ l.1 * ε / (96 * Real.exp 2 * lam0 * (l_max : ℝ)) <
            ∑ i ∈ dyadicEigBucket lam γ l, ⟪v i, U.1.toEuclideanLin t⟫ ^ 2} ≤
      δ / (2 * (l_max : ℝ)) := by
  have hn₂_cov_pos : (0 : ℝ) < (n₂ : ℝ) := by
    have h0 : 0 < C₂_alt * lam0 * Real.log (max 2 (lam0 / ε)) *
        (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ)) := by
      have := C₂_alt_pos; positivity
    exact (mul_pos_iff_of_pos_right hε0).mp (h0.trans_le hn₂_mul)
  have hl_max_real_pos : (0 : ℝ) < (l_max : ℝ) := Nat.cast_pos.mpr hl_max_pos
  have hU_cont : Continuous (U.1.toEuclideanLin : EuclideanSpace ℝ (Fin d) → _) :=
    (LinearMap.toContinuousLinearMap U.1.toEuclideanLin).continuous
  set B := dyadicEigBucket lam γ l
  by_cases hB : B.Nonempty
  · have hB_pos : 0 < B.card := Finset.card_pos.mpr hB
    have hB_le_pow : (B.card : ℝ) ≤ 2 * (2 : ℝ) ^ l.1 := by
      have hlt : (B.card : ℝ) ≤ (2 : ℝ) ^ (l.1 + 1) := by
        exact_mod_cast (card_dyadicEigBucket_le hγ0 hsum_lam hlam_ge1 l).le
      rwa [pow_succ'] at hlt
    have hB_le_N : (B.card : ℝ) ≤ 2 * (2 : ℝ) ^ l_max :=
      hB_le_pow.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) l.2.le)
        zero_le_two)
    have hB_le_n2_half : (2 : ℝ) * (B.card : ℝ) ≤ (n₂ : ℝ) := by
      have h1_le : (1 : ℝ) ≤ Real.exp 2 * lam0 / ε := by
        rw [le_div_iff₀ hε0]
        have h1exp := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2))
          hlam1
        linarith
      have h2l : (2 : ℝ) ^ l_max ≤ 200 * Real.exp 2 * lam0 / ε := by
        rw [hN_raw_def] at h2lmax_lt
        have heq1 : 2 * (96 * Real.exp 2 * lam0 / ε) + 2 =
            192 * (Real.exp 2 * lam0 / ε) + 2 := by ring
        have heq2 : 200 * Real.exp 2 * lam0 / ε = 200 * (Real.exp 2 * lam0 / ε) := by ring
        linarith
      have h800_le : 800 * Real.exp 2 * lam0 ≤ 360000 * Real.exp 2 *
          (lam0 * Real.log (max 2 (lam0 / ε)) *
            (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ))) := by
        have hmul := mul_le_mul_of_nonneg_left hlog_prod_ge1
          (by positivity : 0 ≤ 800 * Real.exp 2 * lam0)
        have hnn : 0 ≤ Real.exp 2 * (lam0 * (Real.log (max 2 (lam0 / ε)) *
            (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ)))) := by positivity
        linarith [mul_le_mul_of_nonneg_right (by norm_num : (800 : ℝ) ≤ 360000) hnn]
      have h800 : 800 * Real.exp 2 * lam0 / ε ≤ (n₂ : ℝ) := by
        rw [div_le_iff₀ hε0]; rw [C₂_alt_def] at hn₂_mul; linarith
      calc (2 : ℝ) * (B.card : ℝ)
        _ ≤ 4 * (2 : ℝ) ^ l_max := by linarith [hB_le_N]
        _ ≤ 4 * (200 * Real.exp 2 * lam0 / ε) := by linarith [h2l]
        _ = 800 * Real.exp 2 * lam0 / ε := by ring
        _ ≤ (n₂ : ℝ) := h800
    have h2B : 2 * B.card ≤ n₂ := by exact_mod_cast hB_le_n2_half
    set τ_l : ℝ := (2 : ℝ) ^ l.1 * ε / (96 * Real.exp 2 * lam0 * (l_max : ℝ))
    have hτl_pos : 0 < τ_l := by dsimp [τ_l]; positivity
    have hproj_law : (firstCoordsLaw n₂ d).map
        (fun t ↦ ∑ i ∈ B, ⟪v i, U.1.toEuclideanLin t⟫ ^ 2) =
        betaMeasure ((B.card : ℝ) / 2) (((n₂ : ℝ) - (B.card : ℝ)) / 2) := by
      have hm1 : Measurable (fun s : EuclideanSpace ℝ (Fin d) ↦ ∑ i ∈ B, ⟪v i, s⟫ ^ 2) :=
        Finset.measurable_sum _ fun i _ ↦ ((continuous_const.inner continuous_id).pow 2).measurable
      change (firstCoordsLaw n₂ d).map
        ((fun s ↦ ∑ i ∈ B, ⟪v i, s⟫ ^ 2) ∘ U.1.toEuclideanLin) = _
      rw [← Measure.map_map hm1 hU_cont.measurable, map_orthogonal_firstCoordsLaw n₂ d U]
      exact firstCoordsLaw_sum_sq_inner_eq_beta hdn v hB
    have hmeas_eq : (firstCoordsLaw n₂ d).real
        {t : EuclideanSpace ℝ (Fin d) | τ_l < ∑ i ∈ B, ⟪v i, U.1.toEuclideanLin t⟫ ^ 2} =
        (betaMeasure ((B.card : ℝ) / 2) (((n₂ : ℝ) - (B.card : ℝ)) / 2)).real
          {x : ℝ | τ_l < x} := by
      have hmB : Measurable (fun t : EuclideanSpace ℝ (Fin d) ↦
          ∑ i ∈ B, ⟪v i, U.1.toEuclideanLin t⟫ ^ 2) :=
        Finset.measurable_sum _ fun i _ ↦ ((continuous_const.inner hU_cont).pow 2).measurable
      rw [← hproj_law, Measure.real_def, Measure.real_def,
        show ({x : ℝ | τ_l < x} : Set ℝ) = Ioi τ_l from rfl,
        Measure.map_apply hmB measurableSet_Ioi]
      rfl
    rw [hmeas_eq]
    have hprod_lb : (n₂ : ℝ) * τ_l ≥ 150 * (2 : ℝ) ^ l.1 *
        (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ)) := by
      have h1 : 360000 * Real.exp 2 * lam0 * Real.log (max 2 (lam0 / ε)) *
          (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ)) ≤ (n₂ : ℝ) * ε := by
        rw [← C₂_alt_def]; exact hn₂_mul
      have h2 : 96 * Real.exp 2 * lam0 * (l_max : ℝ) ≤
          2400 * Real.exp 2 * lam0 * Real.log (max 2 (lam0 / ε)) := by
        have := mul_le_mul_of_nonneg_left hl_max_ub (by positivity : 0 ≤ 96 * Real.exp 2 * lam0)
        linarith
      have h3 := div_le_div_of_nonneg_left (by positivity : 0 ≤ (n₂ : ℝ) * ε)
        (by positivity : 0 < 96 * Real.exp 2 * lam0 * (l_max : ℝ)) h2
      have h4 := div_le_div_of_nonneg_right h1
        (by positivity : 0 ≤ 2400 * Real.exp 2 * lam0 * Real.log (max 2 (lam0 / ε)))
      have h5 : (360000 * Real.exp 2 * lam0 * Real.log (max 2 (lam0 / ε)) *
          (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ))) /
          (2400 * Real.exp 2 * lam0 * Real.log (max 2 (lam0 / ε))) =
          150 * (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ)) := by
        have hexp_ne : Real.exp 2 ≠ 0 := (Real.exp_pos 2).ne'
        have hlam_ne : lam0 ≠ 0 := by linarith
        have hlm2_ne : Real.log (max 2 (lam0 / ε)) ≠ 0 := by linarith
        field_simp [hexp_ne, hlam_ne, hlm2_ne]; norm_num
      calc (n₂ : ℝ) * τ_l
        _ = (2 : ℝ) ^ l.1 * ((n₂ : ℝ) * ε / (96 * Real.exp 2 * lam0 * (l_max : ℝ))) := by
          dsimp [τ_l]; ring
        _ ≥ (2 : ℝ) ^ l.1 *
            (150 * (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 150 * (2 : ℝ) ^ l.1 *
            (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ)) := by ring
    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ l.1 := one_le_pow₀ (by norm_num)
    have hexp_term : Real.log (2 / (δ / (2 * (l_max : ℝ)))) ≤
        (1 / 4 : ℝ) * (((n₂ : ℝ) / 4) * (τ_l / 2)) := by
      have hrew : 2 / (δ / (2 * (l_max : ℝ))) = 4 * (l_max : ℝ) * (1 / δ) := by
        field_simp [hδ0.ne', hl_max_real_pos.ne']; ring
      rw [hrew, Real.log_mul (by positivity) (by positivity)]
      have hlog_lm : Real.log (max 2 (lam0 / ε)) ≤ Real.log (max 3 (lam0 / ε)) :=
        Real.log_le_log (by positivity) (max_le_max (by norm_num) le_rfl)
      have h4l_ub : Real.log (4 * (l_max : ℝ)) ≤
          Real.log 100 + Real.log (Real.log (max 3 (lam0 / ε))) := by
        have hle1 : 4 * (l_max : ℝ) ≤ 100 * Real.log (max 3 (lam0 / ε)) := by linarith
        exact (Real.log_le_log (by positivity) hle1).trans_eq
          (Real.log_mul (by norm_num) (by positivity))
      have hlog100_lt : Real.log 100 ≤ 5 :=
        (Real.log_le_log (by norm_num)
          ((by norm_num : (100 : ℝ) ≤ (2.71 : ℝ) ^ 5).trans
            (two_point_seven_pow_le_exp 5))).trans_eq (Real.log_exp 5)
      have hlog_tot : Real.log (4 * (l_max : ℝ)) + Real.log (1 / δ) ≤
          (7 / 2 : ℝ) * (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ)) := by
        linarith
      have h1 : 150 * (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ)) ≤
          (n₂ : ℝ) * τ_l := by
        have hmul := mul_le_mul_of_nonneg_left hpow_ge1
          (by positivity : 0 ≤ 150 * (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ)))
        linarith
      rw [show (1 / 4 : ℝ) * (((n₂ : ℝ) / 4) * (τ_l / 2)) = ((n₂ : ℝ) * τ_l) / 32 by ring]
      linarith
    refine betaMeasure_gt_le_of_mul_ge hB_pos h2B (by positivity) ?_ ?_ hexp_term
    · rw [div_le_iff₀ hn₂_cov_pos]
      have h4_le : (4 : ℝ) ≤ 150 * (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ)) := by
        linarith
      have hmul_sum : 4 * (2 : ℝ) ^ l.1 ≤ 150 * (2 : ℝ) ^ l.1 *
          (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ)) := by
        calc 4 * (2 : ℝ) ^ l.1
          _ ≤ 150 * (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ)) *
              (2 : ℝ) ^ l.1 := mul_le_mul_of_nonneg_right h4_le (by positivity)
          _ = _ := by ring
      linarith
    · have h8_le : (8 : ℝ) ≤ 150 * (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ)) := by
        linarith
      have hmul_sum : 8 * (2 : ℝ) ^ l.1 ≤ 150 * (2 : ℝ) ^ l.1 *
          (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ)) := by
        calc 8 * (2 : ℝ) ^ l.1
          _ ≤ 150 * (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ)) *
              (2 : ℝ) ^ l.1 := mul_le_mul_of_nonneg_right h8_le (by positivity)
          _ = _ := by ring
      rw [show ((n₂ : ℝ) / 4) * (τ_l / 2) = ((n₂ : ℝ) * τ_l) / 8 by ring]; linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    have hemp : {t : EuclideanSpace ℝ (Fin d) |
        (2 : ℝ) ^ l.1 * ε / (96 * Real.exp 2 * lam0 * (l_max : ℝ)) <
          ∑ i ∈ B, ⟪v i, U.1.toEuclideanLin t⟫ ^ 2} = ∅ := by
      ext t; simp only [hB, Finset.sum_empty, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact not_lt_of_ge (by positivity)
    rw [hemp, measureReal_empty]; positivity

private lemma l_max_ub_of_eq {y : ℝ} (hy1 : 1 ≤ y) :
    let N_raw : ℝ := 96 * Real.exp 2 * y
    let N : ℕ := max 2 (Nat.ceil N_raw)
    let l_max : ℕ := Nat.clog 2 N
    0 < l_max ∧ N_raw ≤ (2 : ℝ) ^ l_max ∧ (2 : ℝ) ^ l_max < 2 * N_raw + 2 ∧
      (l_max : ℝ) ≤ 25 * Real.log (max 2 y) := by
  intro N_raw N l_max
  have hexp2_ge3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
  have hN_raw_ge : 96 * Real.exp 2 ≤ N_raw := by
    have hle := mul_le_mul_of_nonneg_left hy1 (by positivity : 0 ≤ 96 * Real.exp 2)
    simpa [N_raw] using hle
  have hN_eq_ceil : N = Nat.ceil N_raw := max_eq_right <| by
    rw [← Nat.cast_le (α := ℝ)]; exact (by linarith : (2 : ℝ) ≤ N_raw).trans (Nat.le_ceil N_raw)
  have hN_gt1 : 1 < N := by
    rw [hN_eq_ceil]; exact Nat.lt_ceil.mpr (by rw [Nat.cast_one]; linarith)
  have hl_max_pos : 0 < l_max := Nat.clog_pos (by norm_num) hN_gt1
  have hN_raw_le_pow : N_raw ≤ (2 : ℝ) ^ l_max :=
    ((Nat.le_ceil N_raw).trans (Nat.cast_le.mpr (le_max_right 2 _))).trans
      (by exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) N)
  have h2lmax_lt : (2 : ℝ) ^ l_max < 2 * N_raw + 2 := by
    have hpred : (2 : ℝ) ^ (l_max - 1) < (N : ℝ) := by
      exact_mod_cast Nat.pow_pred_clog_lt_self 2 hN_gt1
    have hpow : (2 : ℝ) ^ l_max = 2 * (2 : ℝ) ^ (l_max - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hl_max_pos]
    have hceil : (N : ℝ) < N_raw + 1 := by
      rw [hN_eq_ceil]; exact Nat.ceil_lt_add_one (by positivity)
    linarith
  have hN_ub : (N : ℝ) ≤ (192 * Real.exp 2) * max 2 y := by
    have hceil : (Nat.ceil N_raw : ℝ) < N_raw + 1 := Nat.ceil_lt_add_one (by positivity)
    have hN1 : (N : ℝ) ≤ (192 * Real.exp 2) * y := by
      rw [hN_eq_ceil]; linarith [show N_raw = 96 * Real.exp 2 * y from rfl]
    exact hN1.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
  have hl_le : (l_max : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 + 1 := by
    by_cases hl1 : l_max = 1
    · rw [hl1, Nat.cast_one]
      linarith [div_nonneg hlogN_nn hlog2_pos.le]
    · have hpred : (2 : ℝ) ^ (l_max - 1) < (N : ℝ) := by
        exact_mod_cast Nat.pow_pred_clog_lt_self 2 hN_gt1
      have hlog_pow : ((l_max - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (N : ℝ) := by
        rwa [← Real.log_pow,
          Real.log_lt_log_iff (by positivity) (by exact_mod_cast (by omega : 0 < N))]
      have hl_sub : (l_max : ℝ) - 1 < Real.log (N : ℝ) / Real.log 2 := by
        rw [← Nat.cast_pred hl_max_pos, lt_div_iff₀ hlog2_pos]; exact hlog_pow
      linarith
  have hlogN : Real.log (N : ℝ) ≤ Real.log (192 * Real.exp 2) + Real.log (max 2 y) := by
    have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) hN_ub
    rwa [Real.log_mul (by positivity) (by positivity)] at h1
  have h192 : Real.log (192 * Real.exp 2) ≤ 8 := by
    have h192_le : (192 : ℝ) ≤ Real.exp 6 :=
      (by norm_num : (192 : ℝ) ≤ (2.71 : ℝ) ^ 6).trans (two_point_seven_pow_le_exp 6)
    have hexp8 : Real.exp 6 * Real.exp 2 = Real.exp 8 := by rw [← Real.exp_add]; norm_num
    exact (Real.log_le_log (by positivity)
      (hexp8 ▸ mul_le_mul_of_nonneg_right h192_le (by positivity))).trans_eq (Real.log_exp 8)
  have hdiv2 : 1 / Real.log 2 ≤ 1.5 := by
    rw [div_le_iff₀ hlog2_pos]; linarith [Real.log_two_gt_d9]
  have hlogN_div : Real.log (N : ℝ) / Real.log 2 ≤ 1.5 * Real.log (N : ℝ) := by
    rw [div_eq_mul_one_div, mul_comm]; exact mul_le_mul_of_nonneg_right hdiv2 hlogN_nn
  have hlogx : (2 / 3 : ℝ) ≤ Real.log (max 2 y) :=
    (by linarith [Real.log_two_gt_d9] : (2 / 3 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (le_max_left _ _))
  exact ⟨hl_max_pos, hN_raw_le_pow, h2lmax_lt,
    by linarith only [hl_le, hlogN_div, hlogN, h192, hlogx]⟩

/-- **Proposition D.2**: alternative dyadic eigenvalue-bucket
proof of multivariate covariance-perturbation privacy with sample complexity
$n_2 \ge C_{2,\mathrm{alt}} \frac{\lambda_0 \log(\max(2, \lambda_0 / \varepsilon))
(\log\log(\max(3, \lambda_0 / \varepsilon)) + \log(1/\delta))}{\varepsilon}$. -/
theorem priv_anal_multi1_alt {n₁ n₂ d k : ℕ} (hn₁ : 2 ≤ n₁) (hk : 1 ≤ k)
    {ε δ lam0 : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδε : δ ≤ ε / 10)
    (hlam0 : max 1 (d : ℝ) ≤ lam0) (hn₂_cov : 16 * Real.exp 2 * lam0 * (k : ℝ) ≤ (n₂ : ℝ))
    (hn₂_priv : C₂_alt * lam0 * Real.log (max 2 (lam0 / ε)) *
      (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ)) / ε ≤ (n₂ : ℝ))
    {X X' : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)} (hAdj : AdjacentDatasets X X')
    (hscore₁ : (stableCov (covSlice X) lam0 k).2 < k)
    (hscore₁' : (stableCov (covSlice X') lam0 k).2 < k)
    (μ' : EuclideanSpace ℝ (Fin d)) :
    let W := (stableCov (covSlice X) lam0 k).1
    let W' := (stableCov (covSlice X') lam0 k).1
    hockeyStickDiv (Real.exp (ε / 2))
      (sphericalReleaseMeasure n₁ n₂ d μ' W)
      (sphericalReleaseMeasure n₁ n₂ d μ' W') ≤ δ := by
  intro W W'
  have hlam1 : 1 ≤ lam0 := (le_max_left 1 (d : ℝ)).trans hlam0
  have hd_lam : (d : ℝ) ≤ lam0 := (le_max_right 1 (d : ℝ)).trans hlam0
  have hn₂_cov_pos : (0 : ℝ) < (n₂ : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    nlinarith [show 0 < 16 * Real.exp 2 * lam0 by positivity]
  have hn₂_nat_pos : 0 < n₂ := by exact_mod_cast hn₂_cov_pos
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · have _ : Nonempty (Fin n₂) := ⟨⟨0, hn₂_nat_pos⟩⟩
    have _ : IsProbabilityMeasure (sphericalReleaseMeasure n₁ n₂ 0 μ' W') := by
      rw [sphericalReleaseMeasure_def]; infer_instance
    rw [Subsingleton.elim W W', hockeyStickDiv_self_of_ge_one (Real.one_le_exp (by positivity))]
    exact hδ0.le
  obtain ⟨hlog2, -, hlog_4δ⟩ := log_one_div_bounds_of_le_tenth hδ0 (by linarith)
  have hexp2_ge3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
  have hlog2_lb : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_max2_lb : (2 / 3 : ℝ) ≤ Real.log (max 2 (lam0 / ε)) :=
    hlog2_lb.trans (Real.log_le_log (by norm_num) (le_max_left _ _))
  have hlog3_gt1 : (1 : ℝ) < Real.log (max 3 (lam0 / ε)) :=
    (by linarith [Real.log_three_gt_d9] : (1 : ℝ) < Real.log 3).trans_le
      (Real.log_le_log (by norm_num) (le_max_left _ _))
  have hloglog_nn : 0 ≤ Real.log (Real.log (max 3 (lam0 / ε))) := Real.log_nonneg hlog3_gt1.le
  have hlog_sum_ge2 : 2 ≤ Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ) := by linarith
  have hlog_prod_ge1 : (1 : ℝ) ≤ Real.log (max 2 (lam0 / ε)) *
      (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ)) := by
    nlinarith [mul_le_mul hlog_max2_lb hlog_sum_ge2 (by positivity) (by positivity)]
  have hn₂_mul : C₂_alt * lam0 * Real.log (max 2 (lam0 / ε)) *
      (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ)) ≤ (n₂ : ℝ) * ε :=
    (div_le_iff₀ hε0).mp (by simpa only [mul_div_assoc] using hn₂_priv)
  have hn₂_ge_mul : C₂_alt * lam0 * Real.log (max 2 (lam0 / ε)) *
      (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ)) ≤ (n₂ : ℝ) :=
    hn₂_mul.trans (by nlinarith [mul_le_mul_of_nonneg_left hε1 (Nat.cast_nonneg n₂)])
  have hC₂_base : 360000 * Real.exp 2 * lam0 ≤ (n₂ : ℝ) := by
    rw [C₂_alt_def] at hn₂_ge_mul
    have hmul := mul_le_mul_of_nonneg_left hlog_prod_ge1
      (by positivity : 0 ≤ 360000 * Real.exp 2 * lam0)
    linarith
  have hd2 : d + 2 < n₂ := by
    have hexp2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have : (d : ℝ) ≤ Real.exp 2 * lam0 := hd_lam.trans (le_mul_of_one_le_left (by positivity) hexp2)
    have hlam_exp : 1 ≤ Real.exp 2 * lam0 := one_le_mul_of_one_le_of_one_le hexp2 hlam1
    have h1 : (d : ℝ) + 3 ≤ 360000 * Real.exp 2 * lam0 := by linarith
    exact_mod_cast (by linarith : (d : ℝ) + 2 < (n₂ : ℝ))
  have hdn : d ≤ n₂ := by omega
  set γ : ℝ := 8 * Real.exp 2 * lam0 / (n₂ : ℝ)
  have hγ0 : 0 < γ := by dsimp [γ]; positivity
  have hγε : γ ≤ ε / 4 := by
    rw [C₂_alt_def] at hn₂_mul; dsimp [γ]; rw [div_le_iff₀ hn₂_cov_pos]
    have hmul := mul_le_mul_of_nonneg_left hlog_prod_ge1
      (by positivity : 0 ≤ 360000 * Real.exp 2 * lam0)
    have : 0 ≤ Real.exp 2 * lam0 := by positivity
    linarith
  have hγ_quarter : γ ≤ 1 / 4 := by linarith
  obtain ⟨U, U', Λ, Λ', hΛ_pd, hΛ'_pd, _, _, hS_eq, hS'_eq, hdpi⟩ :=
    priv_anal_multi1_dpi hn₁ hk hlam1 hn₂_cov hdn hAdj hscore₁ hscore₁' ε μ'
  rw [hdpi]
  set S_hat := U.1 * Λ * U.1ᵀ; set S_hat' := U'.1 * Λ' * U'.1ᵀ
  set T_mat := Λ.posDefInvSqrt * U.1ᵀ * U'.1 * Λ'.covSqrt
  set M := S_hat.covSqrt * S_hat'⁻¹ * S_hat.covSqrt
  obtain ⟨-, -, hloew1, hloew2, htr1, htr2⟩ :=
    stable_cov hk hlam1 hn₂_cov (adjacentDatasets_covSlice (by omega : 0 < 2 * n₂) hAdj)
      hscore₁ hscore₁'
  rw [hS_eq, hS'_eq] at hloew1 hloew2 htr1 htr2
  have hS_pd : S_hat.PosDef := (covSqrt_and_inv_of_conj U hΛ_pd).1
  have hS'_pd : S_hat'.PosDef := (covSqrt_and_inv_of_conj U' hΛ'_pd).1
  have hM_pd : M.PosDef :=
    posDef_conj_of_posDef hS'_pd.inv (isSymm_covSqrt S_hat) hS_pd.covSqrt_mul_posDefInvSqrt
  have hM_symm : M.IsSymm := isHermitian_iff_isSymm.mp hM_pd.1
  have h1γ_pos : 0 < 1 - γ := by linarith
  have hM_ub : loewnerLE M ((1 - γ)⁻¹ • 1) :=
    ((loewnerLE_sandwich_iff_covSqrt_inv_conj hS_pd hS'_pd h1γ_pos h1γ_pos).mp ⟨hloew1, hloew2⟩).2
  have htr_M : (M - 1).traceNorm ≤ (1 + 2 * γ) * γ := by
    rw [show M - 1 = S_hat.covSqrt * S_hat'⁻¹ * S_hat.covSqrt - 1 from rfl,
      traceNorm_covSqrt_inv_conj_sub_one_eq hS_pd hS'_pd]
    exact htr2
  obtain ⟨Mpos, _, hMpos_symm, h1_le_Mpos, hM_le_Mpos, htr_Mpos_exact, _⟩ :=
    exists_clamped_ge_one hM_pd hγ0.le hγ_quarter htr_M
  set hH : Mpos.IsHermitian := isHermitian_iff_isSymm.mpr hMpos_symm
  let lam : Fin d → ℝ := hH.eigenvalues
  let v := hH.eigenvectorBasis
  have hlam_ge1 : ∀ i : Fin d, 1 ≤ lam i := fun i ↦ by
    have hnn := (loewnerLE_def 1 Mpos).mp h1_le_Mpos |>.dotProduct_mulVec_nonneg (v i).ofLp
    have hnorm1 : (v i).ofLp ⬝ᵥ (v i).ofLp = 1 := by
      have hself : ⟪v i, v i⟫ = 1 := by simp [v.norm_eq_one i]
      rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hself
    have hev : (v i).ofLp ⬝ᵥ (Mpos *ᵥ (v i).ofLp) = lam i := by
      have h1 : Mpos *ᵥ (v i).ofLp = lam i • (v i).ofLp := by
        ext j; simpa using congrFun (hH.mulVec_eigenvectorBasis i) j
      rw [h1, dotProduct_smul, smul_eq_mul, hnorm1, mul_one]
    rw [sub_mulVec, dotProduct_sub, one_mulVec, star_trivial, hev, hnorm1] at hnn; linarith
  have hsum_lam : ∑ i : Fin d, (lam i - 1) ≤ (1 + 2 * γ) * γ := by
    have htr_sub : ∑ i : Fin d, (lam i - 1) = (Mpos - 1).trace := by
      rw [trace_sub, trace_one, Fintype.card_fin, hH.trace_eq_sum_eigenvalues]
      simp [lam, Finset.sum_sub_distrib]
    rw [htr_sub, ← (h1_le_Mpos : (Mpos - 1).PosSemidef).traceNorm_eq_trace_real]
    exact htr_Mpos_exact
  let N_raw : ℝ := 96 * Real.exp 2 * (lam0 / ε)
  let N : ℕ := max 2 (Nat.ceil N_raw)
  let l_max : ℕ := Nat.clog 2 N
  have h1_le_lam_div : 1 ≤ lam0 / ε := (one_le_div hε0).mpr (by linarith)
  have hl_facts := l_max_ub_of_eq h1_le_lam_div
  have hl_max_pos : 0 < l_max := hl_facts.1
  have hl_max_real_pos : (0 : ℝ) < (l_max : ℝ) := Nat.cast_pos.mpr hl_max_pos
  have hl_max_ub : (l_max : ℝ) ≤ 25 * Real.log (max 2 (lam0 / ε)) := hl_facts.2.2.2
  have hN_raw_def : N_raw = 96 * Real.exp 2 * lam0 / ε := by dsimp [N_raw]; ring
  have heig_top : ∀ i : Fin d, lam i - 1 ≤ γ * (1 + 2 * γ) := fun i ↦ by
    have h1 := Finset.single_le_sum (fun j _ ↦ sub_nonneg.mpr (hlam_ge1 j)) (Finset.mem_univ i)
    linarith
  have hN_raw_le_pow : N_raw ≤ (2 : ℝ) ^ l_max := hl_facts.2.1
  have hl_max_cond : γ * (1 + 2 * γ) / (2 : ℝ) ^ l_max ≤ ε / (8 * (n₂ : ℝ)) := by
    have h12 : γ * (1 + 2 * γ) ≤ 12 * Real.exp 2 * lam0 / (n₂ : ℝ) := by
      have : γ * (3 / 2) = 12 * Real.exp 2 * lam0 / (n₂ : ℝ) := by dsimp [γ]; ring
      nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 + 2 * γ ≤ 3 / 2) hγ0.le]
    have hdiv_le : (12 * Real.exp 2 * lam0 / (n₂ : ℝ)) / (2 : ℝ) ^ l_max ≤
        (12 * Real.exp 2 * lam0 / (n₂ : ℝ)) / N_raw :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hN_raw_le_pow
    have hEq : (12 * Real.exp 2 * lam0 / (n₂ : ℝ)) / N_raw = ε / (8 * (n₂ : ℝ)) := by
      rw [hN_raw_def]
      field_simp [hn₂_cov_pos.ne', hε0.ne', (Real.exp_pos 2).ne', (by linarith : lam0 ≠ 0)]
      ring
    exact (div_le_div_of_nonneg_right h12 (by positivity)).trans (hdiv_le.trans_eq hEq)
  have hn₂_ge_prod : 240000 * Real.exp 2 * lam0 *
      (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ)) ≤ (n₂ : ℝ) := by
    rw [C₂_alt_def] at hn₂_ge_mul
    have hmul := mul_le_mul_of_nonneg_right hlog_max2_lb (by positivity :
      0 ≤ 360000 * Real.exp 2 * lam0 * (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ)))
    linarith
  obtain ⟨hτ_norm_le_38, hnorm_tail⟩ :=
    alt_norm_tail_le hd0 (by omega) hδ0 hlam1 hd_lam hlog2 hC₂_base hn₂_ge_prod hlog_sum_ge2
  set τ_norm : ℝ := (4 * lam0 + 64 * Real.log (8 / δ)) / (n₂ : ℝ)
  let goodNorm : Set (EuclideanSpace ℝ (Fin d)) := {t | ‖t‖ ^ 2 ≤ τ_norm}
  let goodBucket : Fin l_max → Set (EuclideanSpace ℝ (Fin d)) := fun l ↦
    {t | ∑ i ∈ dyadicEigBucket lam γ l, ⟪v i, U.1.toEuclideanLin t⟫ ^ 2 ≤
      (2 : ℝ) ^ l.1 * ε / (96 * Real.exp 2 * lam0 * (l_max : ℝ))}
  let G_good : Set (EuclideanSpace ℝ (Fin d)) := goodNorm ∩ ⋂ l : Fin l_max, goodBucket l
  have hU_cont : Continuous (U.1.toEuclideanLin : EuclideanSpace ℝ (Fin d) → _) :=
    (LinearMap.toContinuousLinearMap U.1.toEuclideanLin).continuous
  have hG_meas : MeasurableSet G_good :=
    (measurableSet_le (continuous_norm.pow 2).measurable measurable_const).inter
      (MeasurableSet.iInter fun l ↦ measurableSet_le
        (Finset.measurable_sum _ fun i _ ↦ ((continuous_const.inner hU_cont).pow 2).measurable)
        measurable_const)
  have _ : IsProbabilityMeasure (firstCoordsLaw n₂ d) :=
    isProbabilityMeasure_firstCoordsLaw hn₂_nat_pos hdn
  have _ : IsFiniteMeasure ((firstCoordsLaw n₂ d).map T_mat.toEuclideanLin) :=
    Measure.isFiniteMeasure_map _ _
  have hM_43 : loewnerLE M ((4 / 3 : ℝ) • 1) := by
    refine loewnerLE_trans hM_ub ?_
    rw [loewnerLE_def, ← sub_smul]
    exact PosSemidef.one.smul (by rw [sub_nonneg, inv_le_comm₀ h1γ_pos (by positivity)]; linarith)
  have hM_43_dot := (loewnerLE_iff_dotProduct_mulVec_nonneg hM_symm
    (isSymm_one.smul (4 / 3 : ℝ))).mp hM_43
  have hM_Mpos_dot := (loewnerLE_iff_dotProduct_mulVec_nonneg hM_symm hMpos_symm).mp hM_le_Mpos
  have hle_Gc : hockeyStickDiv (Real.exp (ε / 2)) (firstCoordsLaw n₂ d)
      ((firstCoordsLaw n₂ d).map T_mat.toEuclideanLin) ≤ (firstCoordsLaw n₂ d).real G_goodᶜ := by
    refine hockeyStickDiv_le_of_withDensity_ratio (Real.exp_nonneg _)
      (firstCoordsLaw_eq_withDensity (by omega)) (t_density (by omega) hΛ_pd hΛ'_pd)
      hG_meas fun t ht ↦ ?_
    obtain ⟨ht_norm, ht_buckets⟩ := ht
    simp only [goodNorm, mem_ofPred_eq] at ht_norm
    simp only [mem_iInter, goodBucket, mem_ofPred_eq] at ht_buckets
    set s := U.1.toEuclideanLin t
    have hs_norm_sq : ‖s‖ ^ 2 = ‖t‖ ^ 2 := by rw [norm_toEuclideanLin_unitary U t]
    have ht_lt1 : ‖t‖ ^ 2 < 1 := lt_of_le_of_lt (ht_norm.trans hτ_norm_le_38) (by norm_num)
    have hs_le1 : ‖s‖ ≤ 1 :=
      le_of_pow_le_pow_left₀ two_ne_zero zero_le_one (by rw [hs_norm_sq, one_pow]; exact ht_lt1.le)
    have hsM_half : s.ofLp ⬝ᵥ (M *ᵥ s.ofLp) ≤ 1 / 2 := by
      have h43 := hM_43_dot s.ofLp
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h43
      have hinner : s.ofLp ⬝ᵥ s.ofLp = ‖s‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      linarith [ht_norm.trans hτ_norm_le_38]
    have hsMpos_diff : s.ofLp ⬝ᵥ ((Mpos - 1) *ᵥ s.ofLp) ≤ ε / (4 * (n₂ : ℝ)) :=
      priv_anal_multi1_suff_cond_alt hn₂_nat_pos hMpos_symm hε0.le (by positivity) hγ_quarter
        heig_top hl_max_cond hs_le1 ht_buckets
    have hsM_diff : s.ofLp ⬝ᵥ ((M - 1) *ᵥ s.ofLp) ≤ ε / (4 * (n₂ : ℝ)) := by
      have hnn := hM_Mpos_dot s.ofLp
      rw [sub_mulVec, dotProduct_sub] at hnn
      rw [sub_mulVec, dotProduct_sub, one_mulVec] at hsMpos_diff ⊢
      linarith
    exact (priv_anal_multi1_suff_cond hd2 hΛ_pd hΛ'_pd hγ0.le hγε hε1 htr1
      hsM_half hsM_diff ht_lt1).2.2.2
  have h2lmax_lt : (2 : ℝ) ^ l_max < 2 * N_raw + 2 := hl_facts.2.2.1
  have hbucket_tail : ∀ l : Fin l_max,
      (firstCoordsLaw n₂ d).real (goodBucket l)ᶜ ≤ δ / (2 * (l_max : ℝ)) := fun l ↦ by
    have h1 := alt_bucket_tail_le (by omega : d < n₂) hl_max_pos U v hγ0 hε0 hε1 hδ0 hlam1
      hlam_ge1 hsum_lam hN_raw_def hl_max_ub h2lmax_lt hlog_max2_lb hlog_sum_ge2 hlog_prod_ge1
      hn₂_mul hlog3_gt1 hloglog_nn hlog2 l
    have hcompl_eq : (goodBucket l)ᶜ = {t : EuclideanSpace ℝ (Fin d) |
        (2 : ℝ) ^ l.1 * ε / (96 * Real.exp 2 * lam0 * (l_max : ℝ)) <
          ∑ i ∈ dyadicEigBucket lam γ l, ⟪v i, U.1.toEuclideanLin t⟫ ^ 2} := by
      ext t; simp [goodBucket]
    rw [hcompl_eq]; exact h1
  have hunion_sum : (firstCoordsLaw n₂ d).real G_goodᶜ ≤ δ / 2 + δ / 2 := by
    rw [show G_goodᶜ = goodNormᶜ ∪ ⋃ l : Fin l_max, (goodBucket l)ᶜ by
      simp only [G_good, compl_inter, compl_iInter]]
    have hnorm' : (firstCoordsLaw n₂ d).real goodNormᶜ ≤ δ / 2 := by
      rwa [show goodNormᶜ = {t : EuclideanSpace ℝ (Fin d) | τ_norm < ‖t‖ ^ 2} by
        ext t; simp [goodNorm]]
    refine (measureReal_union_le _ _).trans (add_le_add hnorm' ?_)
    rw [show (⋃ l : Fin l_max, (goodBucket l)ᶜ) =
      ⋃ l ∈ (Finset.univ : Finset (Fin l_max)), (goodBucket l)ᶜ by simp]
    refine (measureReal_biUnion_finset_le Finset.univ fun l ↦ (goodBucket l)ᶜ).trans ?_
    calc ∑ l : Fin l_max, (firstCoordsLaw n₂ d).real (goodBucket l)ᶜ
      _ ≤ ∑ _ : Fin l_max, δ / (2 * (l_max : ℝ)) := Finset.sum_le_sum fun l _ ↦ hbucket_tail l
      _ = (l_max : ℝ) * (δ / (2 * (l_max : ℝ))) := by simp
      _ = δ / 2 := by field_simp [hl_max_real_pos.ne']
  linarith

private lemma ptrDiscretizationK_ge_one (ε δ : ℝ) : 1 ≤ ptrDiscretizationK ε δ := by
  rw [ptrDiscretizationK_def]; omega

private lemma ptrDiscretizationK_le_mul_log_div {ε δ : ℝ}
    (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδε : δ ≤ ε / 10) (hε1 : ε ≤ 1) :
    (ptrDiscretizationK ε δ : ℝ) ≤ 27 * Real.log (1 / δ) / ε := by
  obtain ⟨hlog2, -, -⟩ := log_one_div_bounds_of_le_tenth hδ0 (by linarith)
  have hlog6_lt : Real.log 6 ≤ Real.log (1 / δ) :=
    ((Real.log_le_log (by norm_num)
      ((by norm_num : (6 : ℝ) ≤ (2.71 : ℝ) ^ 2).trans
        (two_point_seven_pow_le_exp 2))).trans_eq (Real.log_exp 2)).trans hlog2
  have hlog6δ : Real.log (6 / δ) ≤ 2 * Real.log (1 / δ) := by
    rw [show 6 / δ = 6 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]; linarith
  have hnn : 0 ≤ 12 * Real.log (6 / δ) / ε := by
    have : 0 ≤ Real.log (6 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
    positivity
  have hceil : (Nat.ceil (12 * Real.log (6 / δ) / ε) : ℝ) < 12 * Real.log (6 / δ) / ε + 1 :=
    Nat.ceil_lt_add_one hnn
  have hk_eq : (ptrDiscretizationK ε δ : ℝ) =
      (Nat.ceil (12 * Real.log (6 / δ) / ε) : ℝ) + 4 := by
    rw [ptrDiscretizationK_def]; push_cast; rfl
  have h5_le : (5 : ℝ) ≤ 3 * Real.log (1 / δ) / ε := by rw [le_div_iff₀ hε0]; nlinarith
  have h12_le : 12 * Real.log (6 / δ) / ε ≤ 24 * Real.log (1 / δ) / ε :=
    div_le_div_of_nonneg_right (by linarith) hε0.le
  linarith [show 24 * Real.log (1 / δ) / ε + 3 * Real.log (1 / δ) / ε =
    27 * Real.log (1 / δ) / ε by ring]

/-- **Proposition D.2 (PTR-parameterized form)**: instantiates `k = ptrDiscretizationK ε δ` and
discharges the PTR sample requirement `16 e² λ₀ k ≤ n₂` directly from the dyadic-bucket
complexity hypothesis. -/
theorem priv_anal_multi1_alt_ptr {n₁ n₂ d : ℕ} (hn₁ : 2 ≤ n₁)
    {ε δ lam0 : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδε : δ ≤ ε / 10)
    (hlam0 : max 1 (d : ℝ) ≤ lam0)
    (hn₂_priv : C₂_alt * lam0 * Real.log (max 2 (lam0 / ε)) *
      (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ)) / ε ≤ (n₂ : ℝ))
    {X X' : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)} (hAdj : AdjacentDatasets X X')
    (hscore₁ : (stableCov (covSlice X) lam0 (ptrDiscretizationK ε δ)).2 <
      ptrDiscretizationK ε δ)
    (hscore₁' : (stableCov (covSlice X') lam0 (ptrDiscretizationK ε δ)).2 <
      ptrDiscretizationK ε δ)
    (μ' : EuclideanSpace ℝ (Fin d)) :
    let k := ptrDiscretizationK ε δ
    let W := (stableCov (covSlice X) lam0 k).1
    let W' := (stableCov (covSlice X') lam0 k).1
    hockeyStickDiv (Real.exp (ε / 2))
      (sphericalReleaseMeasure n₁ n₂ d μ' W)
      (sphericalReleaseMeasure n₁ n₂ d μ' W') ≤ δ := by
  intro k W W'
  have hk : 1 ≤ k := ptrDiscretizationK_ge_one ε δ
  have hlam1 : 1 ≤ lam0 := (le_max_left 1 (d : ℝ)).trans hlam0
  have hlog2_lb : (2 / 3 : ℝ) ≤ Real.log (max 2 (lam0 / ε)) :=
    (by linarith [Real.log_two_gt_d9] : (2 / 3 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (le_max_left _ _))
  have hlog3_gt1 : (1 : ℝ) < Real.log (max 3 (lam0 / ε)) :=
    (by linarith [Real.log_three_gt_d9] : (1 : ℝ) < Real.log 3).trans_le
      (Real.log_le_log (by norm_num) (le_max_left _ _))
  have hloglog_nn : 0 ≤ Real.log (Real.log (max 3 (lam0 / ε))) := Real.log_nonneg hlog3_gt1.le
  obtain ⟨hlog2, -, -⟩ := log_one_div_bounds_of_le_tenth hδ0 (by linarith)
  have hk_ub := ptrDiscretizationK_le_mul_log_div hε0 hδ0 hδε hε1
  have hn₂_cov : 16 * Real.exp 2 * lam0 * (k : ℝ) ≤ (n₂ : ℝ) := by
    have h1 : 16 * Real.exp 2 * lam0 * (k : ℝ) ≤
        432 * Real.exp 2 * lam0 * Real.log (1 / δ) / ε := by
      have hmul := mul_le_mul_of_nonneg_left hk_ub (by positivity : 0 ≤ 16 * Real.exp 2 * lam0)
      linarith [show 16 * Real.exp 2 * lam0 * (27 * Real.log (1 / δ) / ε) =
        432 * Real.exp 2 * lam0 * Real.log (1 / δ) / ε by ring]
    have h2 : 432 * Real.exp 2 * lam0 * Real.log (1 / δ) / ε ≤
        240000 * Real.exp 2 * lam0 * Real.log (1 / δ) / ε :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by linarith [Real.exp_pos 2]) (by positivity)) (by linarith)) hε0.le
    have h3 : 240000 * Real.exp 2 * lam0 * Real.log (1 / δ) / ε ≤
        C₂_alt * lam0 * Real.log (max 2 (lam0 / ε)) *
          (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ)) / ε := by
      refine div_le_div_of_nonneg_right ?_ hε0.le
      rw [C₂_alt_def]
      have hprod : (2 / 3 : ℝ) * Real.log (1 / δ) ≤
          Real.log (max 2 (lam0 / ε)) *
            (Real.log (Real.log (max 3 (lam0 / ε))) + Real.log (1 / δ)) :=
        mul_le_mul hlog2_lb (by linarith) (by positivity) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 360000 * Real.exp 2 * lam0)
      linarith
    exact h1.trans (h2.trans (h3.trans hn₂_priv))
  exact priv_anal_multi1_alt hn₁ hk hε0 hε1 hδ0 hδε hlam0 hn₂_cov hn₂_priv hAdj
    hscore₁ hscore₁' μ'

/-- **Proposition D.2 (literal bound for `λ₀ ≥ 3`)**: for $\lambda_0 \ge 3$ and $k =
\mathrm{ptrDiscretizationK}(\varepsilon, \delta)$, the original literal complexity bound
$C_{2,\mathrm{multi}} \frac{\lambda_0 \log(\lambda_0)(\log\log(\lambda_0) + \log(1/\delta))}
{\varepsilon} \le n_2$ holds without extra `/ ε` inside the logarithm or separate `hn₂_cov`
via `priv_anal_multi1`. -/
theorem priv_anal_multi1_alt_of_three_le {n₁ n₂ d : ℕ} (hn₁ : 2 ≤ n₁)
    {ε δ lam0 : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδε : δ ≤ ε / 10)
    (hlam3 : 3 ≤ lam0) (hd_lam : (d : ℝ) ≤ lam0)
    (hn₂_priv : C₂_multi * (lam0 * Real.log lam0 *
      (Real.log (Real.log lam0) + Real.log (1 / δ)) / ε) ≤ (n₂ : ℝ))
    {X X' : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)} (hAdj : AdjacentDatasets X X')
    (hscore₁ : (stableCov (covSlice X) lam0 (ptrDiscretizationK ε δ)).2 <
      ptrDiscretizationK ε δ)
    (hscore₁' : (stableCov (covSlice X') lam0 (ptrDiscretizationK ε δ)).2 <
      ptrDiscretizationK ε δ)
    (μ' : EuclideanSpace ℝ (Fin d)) :
    let k := ptrDiscretizationK ε δ
    let W := (stableCov (covSlice X) lam0 k).1
    let W' := (stableCov (covSlice X') lam0 k).1
    hockeyStickDiv (Real.exp (ε / 2))
      (sphericalReleaseMeasure n₁ n₂ d μ' W)
      (sphericalReleaseMeasure n₁ n₂ d μ' W') ≤ δ := by
  intro k W W'
  have hk : 1 ≤ k := ptrDiscretizationK_ge_one ε δ
  have hlam0 : max 1 (d : ℝ) ≤ lam0 := max_le (by linarith) hd_lam
  have hloglam_gt1 : 1 < Real.log lam0 :=
    (by linarith [Real.log_three_gt_d9] : 1 < Real.log 3).trans_le
      (Real.log_le_log (by norm_num) hlam3)
  have hloglog_nn : 0 ≤ Real.log (Real.log lam0) := Real.log_nonneg hloglam_gt1.le
  obtain ⟨hlog2, -, -⟩ := log_one_div_bounds_of_le_tenth hδ0 (by linarith)
  have hpriv_multi : C₂_multi * (lam0 * Real.log (1 / δ) / ε) ≤ (n₂ : ℝ) := by
    have hlog_le : Real.log (1 / δ) ≤
        Real.log lam0 * (Real.log (Real.log lam0) + Real.log (1 / δ)) :=
      calc Real.log (1 / δ) = 1 * Real.log (1 / δ) := (one_mul _).symm
        _ ≤ Real.log lam0 * (Real.log (Real.log lam0) + Real.log (1 / δ)) :=
          mul_le_mul hloglam_gt1.le (by linarith) (by positivity) (by positivity)
    have hdiv_le : lam0 * Real.log (1 / δ) / ε ≤
        lam0 * Real.log lam0 * (Real.log (Real.log lam0) + Real.log (1 / δ)) / ε := by
      refine div_le_div_of_nonneg_right ?_ hε0.le
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hlog_le (by linarith)
    exact (mul_le_mul_of_nonneg_left hdiv_le C₂_multi_pos.le).trans hn₂_priv
  have hk_ub := ptrDiscretizationK_le_mul_log_div hε0 hδ0 hδε hε1
  have hn₂_cov : 16 * Real.exp 2 * lam0 * (k : ℝ) ≤ (n₂ : ℝ) := by
    have hexp2_sq : Real.exp 2 ^ 2 = Real.exp 4 := by rw [sq, ← Real.exp_add]; norm_num
    have hexp2_ge3 : 3 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
    have h1 : 16 * Real.exp 2 * lam0 * (k : ℝ) ≤
        432 * Real.exp 2 * (lam0 * Real.log (1 / δ) / ε) := by
      have hmul := mul_le_mul_of_nonneg_left hk_ub (by positivity : 0 ≤ 16 * Real.exp 2 * lam0)
      linarith [show 16 * Real.exp 2 * lam0 * (27 * Real.log (1 / δ) / ε) =
        432 * Real.exp 2 * (lam0 * Real.log (1 / δ) / ε) by ring]
    have h432 : 432 * Real.exp 2 ≤ C₂_multi := by
      rw [C₂_multi_def, ← hexp2_sq]; nlinarith [Real.exp_pos 2]
    exact h1.trans ((mul_le_mul_of_nonneg_right h432 (by positivity)).trans hpriv_multi)
  exact priv_anal_multi1 hn₁ hk hε0 hε1 hδ0 hδε hlam0 hn₂_cov hpriv_multi hAdj
    hscore₁ hscore₁' μ'

private lemma iterate_subset_self {α : Type*} (f : Finset α → Finset α)
    (hf : ∀ S, f S ⊆ S) (n : ℕ) (S : Finset α) : f^[n] S ⊆ S := by
  induction n with
  | zero => exact Finset.Subset.rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact (hf _).trans ih
private lemma mahalanobisNormSq_smul_one {d : ℕ} {c : ℝ} (hc : 0 < c)
    (x : EuclideanSpace ℝ (Fin d)) :
    mahalanobisNormSq (c • (1 : Matrix (Fin d) (Fin d) ℝ)) x = c⁻¹ * ‖x‖ ^ 2 := by
  have hc1 : (c • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
    rw [show c • (1 : Matrix (Fin d) (Fin d) ℝ) = diagonal fun _ ↦ c by
      ext i j; simp [Matrix.diagonal, Matrix.one_apply]]
    exact posDef_diagonal_iff.mpr fun _ ↦ hc
  have hinv : (c • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = c⁻¹ • 1 := Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
      Matrix.mul_one]
  rw [mahalanobisNormSq_eq_dotProduct_inv_mulVec hc1, hinv, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
private lemma firstCoordsLaw_E0_pos :
    0 < (firstCoordsLaw 10 1).real {t : EuclideanSpace ℝ (Fin 1) | (9 / 10 : ℝ) < ‖t‖ ^ 2} := by
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {t | (19 / 20 : ℝ) < ‖t‖ ^ 2 ∧ ‖t‖ ^ 2 < 1}
  have hU_open : IsOpen U := (isOpen_lt continuous_const (continuous_norm.pow 2)).inter
    (isOpen_lt (continuous_norm.pow 2) continuous_const)
  have hU_ne : U.Nonempty := ⟨WithLp.toLp 2 fun _ ↦ (39 / 40 : ℝ), by
    simp only [U, mem_ofPred_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    constructor <;> norm_num⟩
  have hlint_pos : 0 < ∫⁻ t in U, ENNReal.ofReal (unitSphereProjPDFReal 10 1 t) ∂volume :=
    (setLIntegral_pos_iff (by fun_prop)).mpr
      ((hU_open.measure_pos volume hU_ne).trans_le (measure_mono fun t ht ↦
        ⟨Function.mem_support.mpr (ENNReal.ofReal_pos.mpr
          (unitSphereProjPDFReal_pos (by omega) ht.2)).ne', ht⟩))
  have hmeasU : 0 < firstCoordsLaw 10 1 U := by
    rwa [firstCoordsLaw_eq_withDensity (by omega : 1 < 10),
      withDensity_apply _ hU_open.measurableSet]
  exact ENNReal.toReal_pos (hmeasU.trans_le (measure_mono fun t ht ↦ by
    simp only [mem_ofPred_eq]; linarith [ht.1])).ne' (measure_ne_top _ _)
private lemma counterexample_meas_sphere (n₁ : ℕ) (μ' : EuclideanSpace ℝ (Fin 1))
    (A : Matrix (Fin 1) (Fin 10) ℝ) :
    Measurable (fun z : sphere (0 : EuclideanSpace ℝ (Fin 10)) 1 ↦
      μ' + Real.sqrt ((1 - 1 / (n₁ : ℝ)) * ((10 : ℕ) : ℝ)) • A.toEuclideanLin z.1) := by fun_prop
private lemma counterexample_meas_aff (n₁ : ℕ) (μ' : EuclideanSpace ℝ (Fin 1)) :
    Measurable (fun t : EuclideanSpace ℝ (Fin 1) ↦
      μ' + Real.sqrt ((1 - 1 / (n₁ : ℝ)) * 10) • t) := by fun_prop
private lemma counterexample_prob_sphere (n₁ : ℕ) (μ' : EuclideanSpace ℝ (Fin 1))
    (A : Matrix (Fin 1) (Fin 10) ℝ) :
    IsProbabilityMeasure (sphericalReleaseMeasure n₁ 10 1 μ' A) := by
  rw [sphericalReleaseMeasure_def]; infer_instance
private lemma counterexample_hockeyStick_gt {n₁ k : ℕ} (hn₁ : 2 ≤ n₁) (hk : 40 ≤ k)
    {p₀ δ lam0 : ℝ} (hp₀_pos : 0 < p₀) (hδp : δ ≤ p₀ / 2) (hlam1 : 1 ≤ lam0)
    (hlam_ub : lam0 ≤ 11 / 10)
    (hp₀_def : p₀ = (firstCoordsLaw 10 1).real
      {t : EuclideanSpace ℝ (Fin 1) | (9 / 10 : ℝ) < ‖t‖ ^ 2})
    (μ' : EuclideanSpace ℝ (Fin 1)) :
    ∃ X X' : Fin (n₁ + 2 * 10) → EuclideanSpace ℝ (Fin 1),
      AdjacentDatasets X X' ∧ SamplerCondition lam0 k Finset.univ X ∧
      SamplerCondition lam0 k Finset.univ X' ∧
      δ < hockeyStickDiv (Real.exp ((1 : ℝ) / 2))
        (sphericalReleaseMeasure n₁ 10 1 μ' (stableCov (covSlice X) lam0 k).1)
        (sphericalReleaseMeasure n₁ 10 1 μ' (stableCov (covSlice X') lam0 k).1) := by
  let E₀ : Set (EuclideanSpace ℝ (Fin 1)) := {t | (9 / 10 : ℝ) < ‖t‖ ^ 2}
  let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have he_norm : ‖e‖ ^ 2 = 1 := by rw [EuclideanSpace.real_norm_sq_eq]; simp [e]
  have he_outer : vecOuter e e = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [vecOuter_apply, e]
  let X : Fin (n₁ + 2 * 10) → EuclideanSpace ℝ (Fin 1) := fun m ↦
    if m.1 < n₁ then 0 else if m.1 < n₁ + 10 then Real.sqrt 2 • e else 0
  let i_diff : Fin (n₁ + 2 * 10) := ⟨n₁, by omega⟩
  let X' : Fin (n₁ + 2 * 10) → EuclideanSpace ℝ (Fin 1) := fun m ↦
    if m = i_diff then (100 * Real.sqrt 2) • e else X m
  let Y : Fin 10 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e
  let Y' : Fin 10 → EuclideanSpace ℝ (Fin 1) := Function.update (fun _ ↦ e) 0 ((100 : ℝ) • e)
  let S₀ : Finset (Fin 10) := Finset.univ.erase 0
  have hS₀_card : S₀.card = 9 := by decide
  have hpos_diag : ∀ c : ℝ, 0 < c → (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := fun c hc ↦ by
    rw [show c • (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal fun _ ↦ c by
      ext a b; simp [Matrix.diagonal, Matrix.one_apply]]
    exact posDef_diagonal_iff.mpr fun _ ↦ hc
  have hY_eq : pairedDataset (covSlice X) = Y := by
    funext i; rw [pairedDataset_apply, covSlice_apply, covSlice_apply]; dsimp [X, Y]
    simp only [show ¬ n₁ + i.1 < n₁ by omega, ite_false, show n₁ + i.1 < n₁ + 10 by omega,
      ite_true, show ¬ n₁ + (i.1 + 10) < n₁ by omega, show ¬ n₁ + (i.1 + 10) < n₁ + 10 by omega,
      sub_zero, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne', one_smul]
  have hY'_eq : pairedDataset (covSlice X') = Y' := by
    funext i; rw [pairedDataset_apply, covSlice_apply, covSlice_apply]; dsimp [X', X, Y', i_diff]
    have h3 : (⟨n₁ + (i.1 + 10), by omega⟩ : Fin (n₁ + 2 * 10)) ≠ ⟨n₁, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    simp only [h3, ite_false, show ¬ n₁ + (i.1 + 10) < n₁ by omega,
      show ¬ n₁ + (i.1 + 10) < n₁ + 10 by omega, sub_zero]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [Function.update_self, ite_true, Fin.val_zero, add_zero, lt_self_iff_false,
        ite_false, show n₁ < n₁ + 10 by omega, smul_smul]
      rw [show (Real.sqrt 2)⁻¹ * (100 * Real.sqrt 2) =
          100 * ((Real.sqrt 2)⁻¹ * Real.sqrt 2) by ring,
        inv_mul_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne', mul_one]
    · have h1 : (⟨n₁ + i.1, by omega⟩ : Fin (n₁ + 2 * 10)) ≠ ⟨n₁, by omega⟩ :=
        Fin.ne_of_val_ne (by dsimp; intro h; exact hi0 (Fin.ext (by omega)))
      simp [Function.update, hi0, h1, show ¬ n₁ + i.1 < n₁ by omega,
        show n₁ + i.1 < n₁ + 10 by omega, smul_smul]
  have hA_Y_univ : subsetSecondMoment Y Finset.univ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [subsetSecondMoment_def]
    have : ∑ j : Fin 10, vecOuter (Y j) (Y j) = (10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      simp [Y, he_outer, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [this, smul_smul]; norm_num
  have hA_S₀ : subsetSecondMoment Y' S₀ = (9 / 10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [subsetSecondMoment_def]
    have hcongr : ∑ j ∈ S₀, vecOuter (Y' j) (Y' j) = ∑ _j ∈ S₀, (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [Y', Finset.ne_of_mem_erase hj, he_outer]
    rw [hcongr, Finset.sum_const, hS₀_card, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
  have hgood_Y_univ : ∀ lam : ℝ, 1 ≤ lam → IsGoodSubset Y lam Finset.univ := fun lam hlam ↦ by
    refine Or.inr ⟨hA_Y_univ ▸ PosDef.one, fun j _ ↦ ?_⟩
    rw [hA_Y_univ, ← one_smul ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ),
      mahalanobisNormSq_smul_one zero_lt_one, show Y j = e from rfl, he_norm]; linarith
  have hgood_S₀ : ∀ lam : ℝ, 10 / 9 ≤ lam → IsGoodSubset Y' lam S₀ := fun lam hlam ↦ by
    refine Or.inr ⟨hA_S₀ ▸ hpos_diag _ (by norm_num), fun j hj ↦ ?_⟩
    rw [show Y' j = e by simp [Y', Finset.ne_of_mem_erase hj], hA_S₀,
      mahalanobisNormSq_smul_one (by norm_num), he_norm]; linarith
  have hsc2_of_mean0 : ∀ f : Fin (n₁ + 2 * 10) → EuclideanSpace ℝ (Fin 1),
      meanSlice f = 0 →
      (stableMean (meanSlice f) (stableCovEst (stableCov (covSlice f) lam0 k).1)
        lam0 k Finset.univ).2 < k := fun f hf ↦ by
    rw [stableMean_def, stableMeanScore_def, min_lt_iff]
    right; rw [Finset.inf'_lt_iff]
    refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    have hsub : stableMeanSubset (meanSlice f) (stableCovEst (stableCov (covSlice f) lam0 k).1)
        lam0 k Finset.univ 0 = Finset.univ := by
      ext i
      simp only [stableMeanSubset_def, mem_largestCore, Finset.mem_univ, iff_true,
        Finset.card_univ, Fintype.card_fin, Nat.sub_zero, Nat.cast_zero, zero_div, Real.exp_zero,
        one_mul]
      have hnbr : mahalanobisRefNeighbors (meanSlice f)
          (stableCovEst (stableCov (covSlice f) lam0 k).1) lam0 Finset.univ i = Finset.univ := by
        ext j
        simp only [mem_mahalanobisRefNeighbors, Finset.mem_univ, true_and, iff_true, hf,
          Pi.zero_apply, sub_self, mahalanobisNormSq_def, map_zero, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        linarith
      rw [hnbr, Finset.card_univ, Fintype.card_fin]
    rw [hsub, Finset.card_univ, Fintype.card_fin]; omega
  refine ⟨X, X', ?_, ?_, ?_, ?_⟩
  · rw [adjacentDatasets_iff]; exact ⟨i_diff, fun j hj ↦ (ite_eq_right hj).symm⟩
  · have hmean0 : meanSlice X = 0 := by ext i _; rw [meanSlice_apply]; dsimp [X]; simp [i.2]
    have hS0 : stableCovSubset Y lam0 k 0 = Finset.univ := by
      rw [stableCovSubset_def]; apply Finset.eq_univ_iff_forall.mpr
      exact fun i ↦ subset_largestGoodSubset_of_isGoodSubset
        (hgood_Y_univ _ (by simpa using hlam1)) (Finset.mem_univ i)
    have hsc1 : (stableCov (covSlice X) lam0 k).2 < k := by
      rw [stableCov_def, stableCovScoreFromPaired_def, hY_eq, min_lt_iff]
      right; rw [Finset.inf'_lt_iff]
      refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      rw [hS0, Finset.card_univ, Fintype.card_fin]; omega
    exact ⟨hsc1, hsc2_of_mean0 X hmean0, fun i ↦ by simp [Finset.card_univ]⟩
  · have hmean0' : meanSlice X' = 0 := by
      ext i _; rw [meanSlice_apply]; dsimp [X', X, i_diff]
      have hne : (⟨i.1, by omega⟩ : Fin (n₁ + 2 * 10)) ≠ ⟨n₁, by omega⟩ :=
        Fin.ne_of_val_ne (by dsimp; omega)
      simp [hne, i.2]
    let ℓ₀ : ℕ := k / 5 + 1
    have hlam₀_ge : 10 / 9 ≤ Real.exp ((ℓ₀ : ℝ) / (k : ℝ)) * lam0 := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hdiv : (1 / 5 : ℝ) ≤ (ℓ₀ : ℝ) / (k : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hk_pos]; exact_mod_cast (by omega : 1 * k ≤ ℓ₀ * 5)
      have hexp : (6 / 5 : ℝ) ≤ Real.exp ((ℓ₀ : ℝ) / (k : ℝ)) := by
        linarith [Real.add_one_le_exp ((ℓ₀ : ℝ) / (k : ℝ))]
      nlinarith
    have hSℓ₀_card : 9 ≤ (stableCovSubset Y' lam0 k ℓ₀).card := by
      have hsub : S₀ ⊆ stableCovSubset Y' lam0 k ℓ₀ := by
        rw [stableCovSubset_def]
        exact subset_largestGoodSubset_of_isGoodSubset (hgood_S₀ _ hlam₀_ge)
      have := Finset.card_le_card hsub; omega
    have hsc1' : (stableCov (covSlice X') lam0 k).2 < k := by
      rw [stableCov_def, stableCovScoreFromPaired_def, hY'_eq, min_lt_iff]
      right; rw [Finset.inf'_lt_iff]
      refine ⟨ℓ₀, Finset.mem_range.mpr (by omega), ?_⟩
      change 10 - (stableCovSubset Y' lam0 k ℓ₀).card + ℓ₀ < k; omega
    exact ⟨hsc1', hsc2_of_mean0 X' hmean0', fun i ↦ by simp [Finset.card_univ]⟩
  · have hS_Y : ∀ ℓ ∈ Finset.Icc (k + 1) (2 * k), stableCovSubset Y lam0 k ℓ = Finset.univ :=
        fun ℓ _ ↦ by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hlam_ge1 : 1 ≤ Real.exp ((ℓ : ℝ) / (k : ℝ)) * lam0 := by
        have h1 : 1 ≤ Real.exp ((ℓ : ℝ) / (k : ℝ)) :=
          Real.one_le_exp (div_nonneg (Nat.cast_nonneg ℓ) hk_pos.le)
        nlinarith
      rw [stableCovSubset_def]; apply Finset.eq_univ_iff_forall.mpr
      exact fun i ↦ subset_largestGoodSubset_of_isGoodSubset
        (hgood_Y_univ _ hlam_ge1) (Finset.mem_univ i)
    have hA_Y'_univ : subsetSecondMoment Y' Finset.univ =
        (10009 / 10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [subsetSecondMoment_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 10))]
      have h0 : vecOuter (Y' 0) (Y' 0) = (10000 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext i j; fin_cases i; fin_cases j; simp [vecOuter_apply, Y', e]; norm_num
      have hrest : ∑ j ∈ S₀, vecOuter (Y' j) (Y' j) =
          (9 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        have hcongr : ∑ j ∈ S₀, vecOuter (Y' j) (Y' j) =
            ∑ _j ∈ S₀, (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
          Finset.sum_congr rfl fun j hj ↦ by simp [Y', Finset.ne_of_mem_erase hj, he_outer]
        rw [hcongr, Finset.sum_const, hS₀_card, ← Nat.cast_smul_eq_nsmul ℝ]; norm_num
      rw [h0, hrest, ← add_smul, smul_smul]; norm_num
    have hS_Y' : ∀ ℓ ∈ Finset.Icc (k + 1) (2 * k), stableCovSubset Y' lam0 k ℓ = S₀ := by
      intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hlam_lb : 10 / 9 ≤ Real.exp ((ℓ : ℝ) / (k : ℝ)) * lam0 := by
        have h1 : (1 : ℝ) ≤ (ℓ : ℝ) / (k : ℝ) :=
          (one_le_div hk_pos).mpr (Nat.cast_le.mpr (by omega : k ≤ ℓ))
        have hexp : (2 : ℝ) ≤ Real.exp ((ℓ : ℝ) / (k : ℝ)) := by
          linarith [Real.exp_le_exp.mpr h1, Real.exp_one_gt_d9]
        nlinarith
      have hlam_ub' : Real.exp ((ℓ : ℝ) / (k : ℝ)) * lam0 < 9 := by
        have h1 : (ℓ : ℝ) / (k : ℝ) ≤ 2 := (div_le_iff₀ hk_pos).mpr (by exact_mod_cast hℓ.2)
        have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        have hpow : Real.exp 1 ^ 2 < (2.72 : ℝ) ^ 2 :=
          pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by norm_num)
        have hexp_ub : Real.exp ((ℓ : ℝ) / (k : ℝ)) < (2.72 : ℝ) ^ 2 := by
          linarith [Real.exp_le_exp.mpr h1]
        nlinarith [Real.exp_pos ((ℓ : ℝ) / (k : ℝ))]
      apply le_antisymm
      · rw [stableCovSubset_def, largestGoodSubset_def]
        change (largestGoodSubsetStep Y' (Real.exp ((ℓ : ℝ) / (k : ℝ)) * lam0))^[9 + 1]
          Finset.univ ⊆ S₀
        rw [Function.iterate_succ_apply]
        refine (iterate_subset_self _ (largestGoodSubsetStep_subset _ _) 9 _).trans ?_
        rw [largestGoodSubsetStep_def, ite_eq_left (hA_Y'_univ ▸ hpos_diag _ (by norm_num))]
        intro j hj; rw [Finset.mem_filter] at hj; rw [Finset.mem_erase]
        refine ⟨fun hj0 ↦ ?_, Finset.mem_univ j⟩; subst hj0
        have hm0 : mahalanobisNormSq (subsetSecondMoment Y' Finset.univ) (Y' 0) =
            100000 / 10009 := by
          rw [hA_Y'_univ, mahalanobisNormSq_smul_one (by norm_num)]
          have hnorm0 : ‖Y' 0‖ ^ 2 = 10000 := by
            rw [show Y' 0 = (100 : ℝ) • e by dsimp [Y']; rw [Function.update_self], norm_smul,
              Real.norm_eq_abs, mul_pow, sq_abs, he_norm]; norm_num
          rw [hnorm0]; norm_num
        linarith [hj.2]
      · rw [stableCovSubset_def]
        exact subset_largestGoodSubset_of_isGoodSubset (hgood_S₀ _ hlam_lb)
    set W := (stableCov (covSlice X) lam0 k).1
    set W' := (stableCov (covSlice X') lam0 k).1
    have hIcc_card : (Finset.Icc (k + 1) (2 * k)).card = k := by rw [Nat.card_Icc]; omega
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hw_val : ∀ j : Fin 10, stableCovWeightFromPaired Y lam0 k j = 1 / 10 := fun j ↦ by
      rw [stableCovWeightFromPaired_def]
      have hcongr : ∑ ℓ ∈ Finset.Icc (k + 1) (2 * k),
          (if j ∈ stableCovSubset Y lam0 k ℓ then (1 : ℝ) else 0) =
          ∑ _ℓ ∈ Finset.Icc (k + 1) (2 * k), (1 : ℝ) :=
        Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [hS_Y ℓ hℓ]; simp
      rw [hcongr, Finset.sum_const, hIcc_card, nsmul_eq_mul]; field_simp [hk0]; norm_num
    have hw'_val : ∀ j : Fin 10,
        stableCovWeightFromPaired Y' lam0 k j = if j = 0 then 0 else 1 / 10 := fun j ↦ by
      rw [stableCovWeightFromPaired_def]
      by_cases hj0 : j = 0
      · subst hj0
        have hcongr : ∑ ℓ ∈ Finset.Icc (k + 1) (2 * k),
            (if (0 : Fin 10) ∈ stableCovSubset Y' lam0 k ℓ then (1 : ℝ) else 0) =
            ∑ _ℓ ∈ Finset.Icc (k + 1) (2 * k), (0 : ℝ) :=
          Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [hS_Y' ℓ hℓ]; simp [S₀]
        simp [hcongr]
      · have hcongr : ∑ ℓ ∈ Finset.Icc (k + 1) (2 * k),
            (if j ∈ stableCovSubset Y' lam0 k ℓ then (1 : ℝ) else 0) =
            ∑ _ℓ ∈ Finset.Icc (k + 1) (2 * k), (1 : ℝ) :=
          Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [hS_Y' ℓ hℓ]; simp [S₀, hj0]
        rw [ite_eq_right hj0, hcongr, Finset.sum_const, hIcc_card, nsmul_eq_mul]
        field_simp [hk0]; norm_num
    have hWWt : W * Wᵀ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      dsimp [W]; rw [stableCov_def, hY_eq]
      ext a b; fin_cases a; fin_cases b
      suffices (10 : ℝ) * ((Real.sqrt 10)⁻¹ * (Real.sqrt 10)⁻¹) = 1 by
        simpa [Matrix.mul_apply, stableCovMatrixFromPaired_apply, hw_val, Y, e]
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    let E : Set (EuclideanSpace ℝ (Fin 1)) := {y | (1 - 1 / (n₁ : ℝ)) * 9 < ‖y - μ'‖ ^ 2}
    have hE_meas : MeasurableSet E :=
      measurableSet_lt measurable_const ((continuous_id.sub continuous_const).norm.pow 2).measurable
    have hn₁_pos : 0 < 1 - 1 / (n₁ : ℝ) := by
      have : (2 : ℝ) ≤ (n₁ : ℝ) := Nat.ofNat_le_cast.mpr hn₁
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    have hW_meas : (sphericalReleaseMeasure n₁ 10 1 μ' W).real E = p₀ := by
      let U₁ : Matrix.orthogonalGroup (Fin 1) ℝ := 1
      have h1_cov : (1 : Matrix (Fin 1) (Fin 1) ℝ).covSqrt = 1 :=
        ((PosSemidef.one.eq_covSqrt_iff PosSemidef.one).mpr (Matrix.mul_one 1)).symm
      have hrel : sphericalReleaseMeasure n₁ 10 1 μ' W =
          (firstCoordsLaw 10 1).map fun t ↦ μ' + Real.sqrt ((1 - 1 / (n₁ : ℝ)) * 10) • t := by
        have h := sphericalReleaseMeasure_eq_map_firstCoords (n₁ := n₁) (n₂ := 10) (d := 1)
          (by omega) μ' (by rw [hWWt]; exact PosDef.one) U₁ PosSemidef.one
          (by rw [hWWt]; simp [U₁])
        simpa [U₁, h1_cov] using h
      have hpre : (fun t : EuclideanSpace ℝ (Fin 1) ↦
          μ' + Real.sqrt ((1 - 1 / (n₁ : ℝ)) * 10) • t) ⁻¹' E = E₀ := by
        ext t
        simp only [E, E₀, mem_preimage, mem_ofPred_eq, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (by positivity :
            0 ≤ (1 - 1 / (n₁ : ℝ)) * 10)]
        rw [show (1 - 1 / (n₁ : ℝ)) * 10 * ‖t‖ ^ 2 = (1 - 1 / (n₁ : ℝ)) * (10 * ‖t‖ ^ 2) by ring,
          mul_lt_mul_iff_right₀ hn₁_pos]
        constructor <;> intro h <;> linarith
      rw [hrel, Measure.real_def, Measure.map_apply (counterexample_meas_aff n₁ μ') hE_meas,
        hpre, hp₀_def]; rfl
    have hW'_meas : (sphericalReleaseMeasure n₁ 10 1 μ' W').real E = 0 := by
      rw [sphericalReleaseMeasure_def, Measure.real_def,
        Measure.map_apply (counterexample_meas_sphere n₁ μ' W') hE_meas]
      have hemp : (fun z : sphere (0 : EuclideanSpace ℝ (Fin 10)) 1 ↦
          μ' + Real.sqrt ((1 - 1 / (n₁ : ℝ)) * ((10 : ℕ) : ℝ)) •
            W'.toEuclideanLin z.1) ⁻¹' E = ∅ := by
        ext z; simp only [E, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt,
          Nat.cast_ofNat, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          Real.sq_sqrt (by positivity : 0 ≤ (1 - 1 / (n₁ : ℝ)) * 10)]
        have hW'z_sq : ‖W'.toEuclideanLin z.1‖ ^ 2 ≤ 9 / 10 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
          have hcoord : (W'.toEuclideanLin z.1) 0 =
              ∑ j ∈ S₀, Real.sqrt (1 / 10) * z.1 j := by
            dsimp [W']; rw [stableCov_def, hY'_eq]
            change (∑ j : Fin 10, stableCovMatrixFromPaired Y' lam0 k 0 j * z.1.ofLp j) = _
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 10))]
            have h0 : stableCovMatrixFromPaired Y' lam0 k 0 0 * z.1.ofLp 0 = 0 := by
              simp [stableCovMatrixFromPaired_apply, hw'_val]
            rw [h0, zero_add]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp [stableCovMatrixFromPaired_apply, hw'_val, Finset.ne_of_mem_erase hj, Y', e]
          rw [hcoord]
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq S₀
            (fun _ ↦ Real.sqrt (1 / 10)) (fun j ↦ z.1 j)
          have hsq_coeff : ∑ _j ∈ S₀, Real.sqrt (1 / 10) ^ 2 = 9 / 10 := by
            rw [Finset.sum_const, hS₀_card, nsmul_eq_mul, Real.sq_sqrt (by norm_num)]; norm_num
          have hsq_z : ∑ j ∈ S₀, (z.1 j) ^ 2 ≤ 1 :=
            (Finset.sum_le_univ_sum_of_nonneg (s := S₀) fun _ ↦ sq_nonneg _).trans_eq <| by
              rw [← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.mp z.2, one_pow]
          exact hcs.trans ((mul_le_mul_of_nonneg_left hsq_z
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (by rw [hsq_coeff, mul_one]))
        calc (1 - 1 / (n₁ : ℝ)) * 10 * ‖W'.toEuclideanLin z.1‖ ^ 2
          _ ≤ (1 - 1 / (n₁ : ℝ)) * 10 * (9 / 10) :=
            mul_le_mul_of_nonneg_left hW'z_sq (by positivity)
          _ = (1 - 1 / (n₁ : ℝ)) * 9 := by ring
      rw [hemp, measure_empty, ENNReal.toReal_zero]
    have _ := counterexample_prob_sphere n₁ μ' W
    have _ := counterexample_prob_sphere n₁ μ' W'
    have hhs := measureReal_sub_mul_le_hockeyStickDiv (Real.exp ((1 : ℝ) / 2))
      (sphericalReleaseMeasure n₁ 10 1 μ' W) (sphericalReleaseMeasure n₁ 10 1 μ' W') hE_meas
    rw [hW_meas, hW'_meas, mul_zero, sub_zero] at hhs
    exact (lt_of_le_of_lt hδp (half_lt_self hp₀_pos)).trans_le hhs

/-- **Counterexample to the literal statement of Proposition D.2 (`prop:priv_anal_multi1_alt`)**:
at `d = 1`, `ε = 1`, `n₂ = 10`, and `λ₀ = exp(δ / 2) > 1` (strictly inside the positive domain of
`Real.log ∘ Real.log`, avoiding totalized `Real.log 0 = 0`), for every `C₂ ≥ 1`, `n₁ ≥ 2`, and
`μ' ∈ ℝ¹` there exist `δ ∈ (0, ε / 10]`, `R ⊆ [n₁]`, and adjacent `X, X'` satisfying
`SamplerCondition` and the literal sample-complexity bound with `δ < D_{exp(ε / 2)}`. -/
theorem priv_anal_multi1_alt_counterexample {n₁ : ℕ} (hn₁ : 2 ≤ n₁) {C₂ : ℝ} (hC₂ : 1 ≤ C₂)
    (μ' : EuclideanSpace ℝ (Fin 1)) :
    let d : ℕ := 1; let n₂ : ℕ := 10; let ε : ℝ := 1
    ∃ (δ lam0 : ℝ) (R : Finset (Fin n₁))
      (X X' : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)),
      let k := ptrDiscretizationK ε δ
      0 < δ ∧ δ ≤ ε / 10 ∧ (d : ℝ) < lam0 ∧ 0 < Real.log lam0 ∧
        C₂ * (lam0 * Real.log lam0 * (Real.log (Real.log lam0) + Real.log (1 / δ)) / ε) ≤
          (n₂ : ℝ) ∧
        AdjacentDatasets X X' ∧ SamplerCondition lam0 k R X ∧ SamplerCondition lam0 k R X' ∧
        δ < hockeyStickDiv (Real.exp (ε / 2))
          (sphericalReleaseMeasure n₁ n₂ d μ' (stableCov (covSlice X) lam0 k).1)
          (sphericalReleaseMeasure n₁ n₂ d μ' (stableCov (covSlice X') lam0 k).1) := by
  intro d n₂ ε
  set p₀ : ℝ := (firstCoordsLaw 10 1).real {t : EuclideanSpace ℝ (Fin 1) | (9 / 10 : ℝ) < ‖t‖ ^ 2}
  have hp₀_pos : 0 < p₀ := firstCoordsLaw_E0_pos
  set δ : ℝ := min (1 / 10) (p₀ / 2)
  have hδ0 : 0 < δ := lt_min (by norm_num) (half_pos hp₀_pos)
  have hδ10 : δ ≤ 1 / 10 := min_le_left _ _; have hδp : δ ≤ p₀ / 2 := min_le_right _ _
  set lam0 : ℝ := Real.exp (δ / 2)
  have hlam_gt1 : (1 : ℝ) < lam0 := Real.one_lt_exp_iff.mpr (half_pos hδ0)
  have hlam_ub : lam0 ≤ 11 / 10 := by
    have h1 : Real.exp (δ / 2) ≤ Real.exp (1 / 20) := Real.exp_le_exp.mpr (by linarith)
    have hneg := Real.add_one_le_exp (-(1 / 20 : ℝ))
    rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)] at hneg
    linarith
  have hlog_lam : Real.log lam0 = δ / 2 := Real.log_exp (δ / 2)
  have hlog_sum : Real.log (Real.log lam0) + Real.log (1 / δ) < 0 := by
    rw [hlog_lam, ← Real.log_mul (half_pos hδ0).ne' (one_div_pos.mpr hδ0).ne',
      show (δ / 2) * (1 / δ) = (2 : ℝ)⁻¹ by field_simp [hδ0.ne'], Real.log_inv]
    linarith [Real.log_pos one_lt_two]
  have hrhs_neg : C₂ * (lam0 * Real.log lam0 *
      (Real.log (Real.log lam0) + Real.log (1 / δ)) / ε) ≤ (n₂ : ℝ) := by
    have hmul_pos : 0 < C₂ * (lam0 * Real.log lam0 / ε) := by rw [hlog_lam]; dsimp [ε]; positivity
    rw [show C₂ * (lam0 * Real.log lam0 * (Real.log (Real.log lam0) + Real.log (1 / δ)) / ε) =
        C₂ * (lam0 * Real.log lam0 / ε) * (Real.log (Real.log lam0) + Real.log (1 / δ)) by ring]
    exact (mul_neg_of_pos_of_neg hmul_pos hlog_sum).le.trans (Nat.cast_nonneg n₂)
  set k : ℕ := ptrDiscretizationK ε δ
  have hk_ge40 : 40 ≤ k := by
    have h60 : Real.exp 3 < 6 / δ := by
      have hpow : Real.exp 3 < (2.72 : ℝ) ^ 3 :=
        (show Real.exp 3 = Real.exp 1 ^ 3 by rw [← Real.exp_nat_mul]; norm_num) ▸
          pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by norm_num)
      have h60_le : (60 : ℝ) ≤ 6 / δ := by rw [le_div_iff₀ hδ0]; linarith
      linarith [show (2.72 : ℝ) ^ 3 < 60 by norm_num]
    have hlog3 : 3 < Real.log (6 / δ) := (Real.lt_log_iff_exp_lt (by positivity)).mpr h60
    have hceil36 : (36 : ℕ) ≤ Nat.ceil (12 * Real.log (6 / δ) / 1) := by
      rw [← Nat.cast_le (α := ℝ)]
      exact (by linarith : (36 : ℝ) ≤ 12 * Real.log (6 / δ) / 1).trans (Nat.le_ceil _)
    dsimp [k]; rw [ptrDiscretizationK_def]; dsimp [ε]; omega
  obtain ⟨X, X', hAdj, hsc, hsc', hhs⟩ :=
    counterexample_hockeyStick_gt hn₁ hk_ge40 hp₀_pos hδp hlam_gt1.le hlam_ub rfl μ'
  exact ⟨δ, lam0, Finset.univ, X, X', hδ0, by dsimp [ε]; linarith, by simpa [d] using hlam_gt1,
    by rw [hlog_lam]; exact half_pos hδ0, hrhs_neg, hAdj, hsc, hsc', hhs⟩
end AltMultivariateCovPrivacy
end Papers.arxiv_2503_01766
end

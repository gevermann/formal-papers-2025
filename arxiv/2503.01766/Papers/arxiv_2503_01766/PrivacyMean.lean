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
public import Papers.arxiv_2503_01766.GaussianStability
public import Papers.arxiv_2503_01766.LinearAlgebra
public import Papers.arxiv_2503_01766.PrivacyCov
public import Papers.arxiv_2503_01766.SphereProjections
public import Papers.arxiv_2503_01766.StableCov
public import Papers.arxiv_2503_01766.StableMeanAndSensitivity

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Joint PTR Score Sensitivity, Mean-Shift Privacy, and Full Release Bound

This module formalizes the joint Propose-Test-Release score sensitivity (Lemma 3.5), the
mean-shift Hockey-Stick divergence analysis of Section 4.3.3 (Lemmas 4.19–4.20 and
Proposition 4.21), and the combined mean-and-covariance weak-triangle-inequality bound of
Section 4.3.4 (Corollary 4.22) from *Optimal Differentially Private Sampling of Unbounded
Gaussians* (`arXiv:2503.01766v1`) under standard Lean axioms:

1. **Joint PTR score sensitivity (Lemma 3.5)**: `SamplerCondition.score₂_lt`,
   `SamplerCondition.isDegreeRepresentative`, `stable_conditions_ptr_nat`, and
   `stable_conditions_ptr`.
2. **Mean-shift data-processing reduction (Lemma 4.19)**: `priv_anal2_dpi`, reducing the
   mean-perturbation Hockey-Stick divergence to a translation of `firstCoordsLaw n₂ d` by a
   vector $\ell$ of Euclidean norm at most $\frac{\sqrt{114 \lambda_0}\, e}{n_1 \sqrt{n_2}}$.
3. **Translated sphere-projection density and log-ratio bound (Lemma 4.20)**:
   `map_add_firstCoordsLaw_eq_withDensity` and `priv_anal2_suff_cond`.
4. **Mean-shift Hockey-Stick bound (Proposition 4.21)**: `firstCoordsLaw_inner_sq_eq_beta`,
   `C₁_mean`, `C₂_mean`, `priv_anal2_of_score_lt`, and `priv_anal2`.
5. **Combined release Hockey-Stick bound (Corollary 4.22)**: `C₁_full`, `C₂_full`,
   `weak_triangle_ineq_full_ub_of_score_lt`, and `weak_triangle_ineq_full_ub`.

## Main declarations

- `Papers.arxiv_2503_01766.SamplerCondition.score₂_lt`,
  `Papers.arxiv_2503_01766.SamplerCondition.isDegreeRepresentative`,
  `Papers.arxiv_2503_01766.stable_conditions_ptr_nat`,
  `Papers.arxiv_2503_01766.stable_conditions_ptr`.
- `Papers.arxiv_2503_01766.priv_anal2_dpi`,
  `Papers.arxiv_2503_01766.map_add_firstCoordsLaw_eq_withDensity`,
  `Papers.arxiv_2503_01766.priv_anal2_suff_cond`.
- `Papers.arxiv_2503_01766.firstCoordsLaw_inner_sq_eq_beta`,
  `Papers.arxiv_2503_01766.C₁_mean`, `Papers.arxiv_2503_01766.C₁_mean_def`,
  `Papers.arxiv_2503_01766.C₁_mean_pos`, `Papers.arxiv_2503_01766.one_le_C₁_mean`,
  `Papers.arxiv_2503_01766.C₂_mean`, `Papers.arxiv_2503_01766.C₂_mean_def`,
  `Papers.arxiv_2503_01766.C₂_mean_pos`, `Papers.arxiv_2503_01766.one_le_C₂_mean`,
  `Papers.arxiv_2503_01766.samplerMeanEst`, `Papers.arxiv_2503_01766.samplerMeanEst_def`,
  `Papers.arxiv_2503_01766.priv_anal2_of_score_lt`, `Papers.arxiv_2503_01766.priv_anal2`.
- `Papers.arxiv_2503_01766.C₁_full`, `Papers.arxiv_2503_01766.C₁_full_def`,
  `Papers.arxiv_2503_01766.C₁_full_pos`, `Papers.arxiv_2503_01766.one_le_C₁_full`,
  `Papers.arxiv_2503_01766.C₂_full`, `Papers.arxiv_2503_01766.C₂_full_def`,
  `Papers.arxiv_2503_01766.C₂_full_pos`, `Papers.arxiv_2503_01766.one_le_C₂_full`,
  `Papers.arxiv_2503_01766.weak_triangle_ineq_full_ub_of_score_lt`,
  `Papers.arxiv_2503_01766.weak_triangle_ineq_full_ub`.

## Source correspondence

- `bhs23_failure.tex`: Lemma 3.5
  (`\label{lem:stable_conditions_ptr}`, lines 151–169).
- `sampling_algo.tex`: Lemma 4.19 (`\label{lem:priv_anal2_dpi}`,
  lines 861–895), Lemma 4.20 (`\label{lem:priv_anal2_suff_cond}`, lines 904–938),
  Proposition 4.21 (`\label{prop:priv_anal2}`, lines 942–993), and Corollary 4.22
  (`\label{cor:weak_triangle_ineq_full_ub}`, lines 1001–1015).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open InformationTheory Matrix MeasureTheory ProbabilityTheory Real Set Metric TauCeti.Probability
open scoped BigOperators ENNReal NNReal MatrixOrder RealInnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2503_01766

/-! ### 1. Condition Projections and Joint PTR Score Sensitivity (Lemma 3.5) -/

section JointScoreSensitivity

/-- Second projection of `SamplerCondition`: `StableMean` score is strictly below $k$. -/
theorem SamplerCondition.score₂_lt {n₁ n₂ d : ℕ} {lam0 : ℝ} {k : ℕ} {R : Finset (Fin n₁)}
    {X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)} (h : SamplerCondition lam0 k R X) :
    (stableMean (meanSlice X) (stableCovEst (stableCov (covSlice X) lam0 k).1) lam0 k R).2 < k :=
  h.2.1

/-- Third projection of `SamplerCondition`: $R$ is degree-representative for
$(X_{\le n_1}, \widehat{\Sigma}, \lambda_0)$. -/
theorem SamplerCondition.isDegreeRepresentative {n₁ n₂ d : ℕ} {lam0 : ℝ} {k : ℕ}
    {R : Finset (Fin n₁)} {X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)}
    (h : SamplerCondition lam0 k R X) :
    IsDegreeRepresentative (meanSlice X)
      (stableCovEst (stableCov (covSlice X) lam0 k).1) lam0 R :=
  h.2.2

/-- Natural-number form of Lemma 3.5: on adjacent datasets $X, X' \in (\mathbb{R}^d)^{n_1 + 2 n_2}$,
the combined score $\max\{\mathrm{Score}_1, \mathrm{Score}_2\}$ changes by at most $2$. -/
theorem stable_conditions_ptr_nat {n₁ n₂ d k : ℕ} (hk : 1 ≤ k) {lam0 : ℝ} (hlam0 : 1 ≤ lam0)
    (hn₁ : 32 * Real.exp 2 * (k : ℝ) ≤ (n₁ : ℝ))
    (hn₂ : 16 * Real.exp 2 * lam0 * (k : ℝ) ≤ (n₂ : ℝ))
    (R : Finset (Fin n₁)) {X X' : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)}
    (hAdj : AdjacentDatasets X X') :
    let (W, score₁) := stableCov (covSlice X) lam0 k
    let (W', score₁') := stableCov (covSlice X') lam0 k
    let (_, score₂) := stableMean (meanSlice X) (stableCovEst W) lam0 k R
    let (_, score₂') := stableMean (meanSlice X') (stableCovEst W') lam0 k R
    max score₁' score₂' ≤ max score₁ score₂ + 2 ∧
      max score₁ score₂ ≤ max score₁' score₂' + 2 := by
  dsimp only
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn₁_rpos : (0 : ℝ) < (n₁ : ℝ) := by
    have : 0 < 32 * Real.exp 2 * (k : ℝ) := by positivity
    linarith
  have hn₂_rpos : (0 : ℝ) < (n₂ : ℝ) := by
    have : 0 < 16 * Real.exp 2 * lam0 * (k : ℝ) := by positivity
    linarith
  have hn₁_pos : 0 < n₁ := Nat.cast_pos.mp hn₁_rpos
  have hn₂_pos : 0 < n₂ := Nat.cast_pos.mp hn₂_rpos
  have hAdj_mean : AdjacentDatasets (meanSlice X) (meanSlice X') :=
    adjacentDatasets_meanSlice hn₁_pos hAdj
  have hAdj_cov : AdjacentDatasets (covSlice X) (covSlice X') :=
    adjacentDatasets_covSlice (by omega : 0 < 2 * n₂) hAdj
  have hcov_sens := stableCov_score_sensitivity hAdj_cov hk hlam0 hn₂
  set s₁ := (stableCov (covSlice X) lam0 k).2
  set s₁' := (stableCov (covSlice X') lam0 k).2
  set W := (stableCov (covSlice X) lam0 k).1
  set W' := (stableCov (covSlice X') lam0 k).1
  set s₂ := (stableMean (meanSlice X) (stableCovEst W) lam0 k R).2
  set s₂' := (stableMean (meanSlice X') (stableCovEst W') lam0 k R).2
  have hs₁_le : s₁ ≤ k := by
    change stableCovScoreFromPaired (pairedDataset (covSlice X)) lam0 k ≤ k
    exact stableCovScoreFromPaired_le _ _ _
  have hs₁'_le : s₁' ≤ k := by
    change stableCovScoreFromPaired (pairedDataset (covSlice X')) lam0 k ≤ k
    exact stableCovScoreFromPaired_le _ _ _
  have hs₂_le : s₂ ≤ k := by
    change stableMeanScore (meanSlice X) (stableCovEst W) lam0 k R ≤ k
    exact stableMeanScore_le _ _ _ _ _
  have hs₂'_le : s₂' ≤ k := by
    change stableMeanScore (meanSlice X') (stableCovEst W') lam0 k R ≤ k
    exact stableMeanScore_le _ _ _ _ _
  change max s₁' s₂' ≤ max s₁ s₂ + 2 ∧ max s₁ s₂ ≤ max s₁' s₂' + 2
  by_cases hboth : s₁ < k ∧ s₁' < k
  · obtain ⟨hS_pd, hS'_pd, hloew1, _, _, _⟩ :=
      stable_cov hk hlam0 hn₂ hAdj_cov hboth.1 hboth.2
    obtain ⟨_, _, hloew2, _, _, _⟩ :=
      stable_cov hk hlam0 hn₂ hAdj_cov.symm hboth.2 hboth.1
    have hγ : 8 * Real.exp 2 * lam0 / (n₂ : ℝ) ≤ 1 / (2 * (k : ℝ)) := by
      rw [div_le_div_iff₀ hn₂_rpos (by positivity)]
      linarith
    have hmean_sens := stableMeanScore_sensitivity_of_loewner hAdj_mean hS_pd hS'_pd hk
      (lam0 := lam0) (by linarith) hγ hloew1 hloew2 R
    have hs₂_sens1 : s₂' ≤ s₂ + 2 := by simpa only [s₂, s₂', stableMean_def] using hmean_sens.1
    have hs₂_sens2 : s₂ ≤ s₂' + 2 := by simpa only [s₂, s₂', stableMean_def] using hmean_sens.2.1
    omega
  · have htop : s₁ = k ∨ s₁' = k := by omega
    rcases htop with hs₁_eq | hs₁'_eq <;> omega

/-- **Lemma 3.5 (`\label{lem:stable_conditions_ptr}`, Lemma 9 from Brown–Hopkins–Smith 2023)**:
for $1 \le k$, $1 \le \lambda_0$, $n_1 \ge 32 e^2 k$, $n_2 \ge 16 e^2 \lambda_0 k$, any reference
set $R \subseteq [n_1]$, and adjacent datasets $X, X' \in (\mathbb{R}^d)^{n_1 + 2 n_2}$, the
combined score $\max\{\mathrm{Score}_1, \mathrm{Score}_2\}$ has sensitivity at most $2$:
$|\max\{\mathrm{Score}_1, \mathrm{Score}_2\} - \max\{\mathrm{Score}_1', \mathrm{Score}_2'\}|
\le 2$. -/
theorem stable_conditions_ptr {n₁ n₂ d k : ℕ} (hk : 1 ≤ k) {lam0 : ℝ} (hlam0 : 1 ≤ lam0)
    (hn₁ : 32 * Real.exp 2 * (k : ℝ) ≤ (n₁ : ℝ))
    (hn₂ : 16 * Real.exp 2 * lam0 * (k : ℝ) ≤ (n₂ : ℝ))
    (R : Finset (Fin n₁)) {X X' : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)}
    (hAdj : AdjacentDatasets X X') :
    let (W, score₁) := stableCov (covSlice X) lam0 k
    let (W', score₁') := stableCov (covSlice X') lam0 k
    let (_, score₂) := stableMean (meanSlice X) (stableCovEst W) lam0 k R
    let (_, score₂') := stableMean (meanSlice X') (stableCovEst W') lam0 k R
    |((max score₁ score₂ : ℕ) : ℝ) - ((max score₁' score₂' : ℕ) : ℝ)| ≤ 2 := by
  have hnat := stable_conditions_ptr_nat hk hlam0 hn₁ hn₂ R hAdj
  dsimp only at hnat ⊢
  have h1 : ((max (stableCov (covSlice X') lam0 k).2
      (stableMean (meanSlice X') (stableCovEst (stableCov (covSlice X') lam0 k).1)
        lam0 k R).2 : ℕ) : ℝ) ≤
      ((max (stableCov (covSlice X) lam0 k).2
        (stableMean (meanSlice X) (stableCovEst (stableCov (covSlice X) lam0 k).1)
          lam0 k R).2 : ℕ) : ℝ) + 2 := by
    exact_mod_cast hnat.1
  have h2 : ((max (stableCov (covSlice X) lam0 k).2
      (stableMean (meanSlice X) (stableCovEst (stableCov (covSlice X) lam0 k).1)
        lam0 k R).2 : ℕ) : ℝ) ≤
      ((max (stableCov (covSlice X') lam0 k).2
        (stableMean (meanSlice X') (stableCovEst (stableCov (covSlice X') lam0 k).1)
          lam0 k R).2 : ℕ) : ℝ) + 2 := by
    exact_mod_cast hnat.2
  rw [abs_le]
  constructor <;> linarith

end JointScoreSensitivity

/-! ### 2. Section 4.3.3 (Step 1): Mean-Shift DPI Reduction (Lemma 4.19) -/

section MeanShiftDPI

/-- Squared Euclidean norm of $(\Lambda^{-1/2} U^\top) v$ equals the Mahalanobis squared norm
$\|v\|_{U \Lambda U^\top}^2$ for any orthogonal $U \in O(d)$ and positive-definite $\Lambda$. -/
private lemma norm_sq_posDefInvSqrt_mul_transpose_eq_mahalanobisNormSq {d : ℕ}
    (U : Matrix.orthogonalGroup (Fin d) ℝ) {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖(Λ.posDefInvSqrt * U.1ᵀ).toEuclideanLin v‖ ^ 2 =
      mahalanobisNormSq (U.1 * Λ * U.1ᵀ) v := by
  obtain ⟨hS_pd, _, hS_inv⟩ := covSqrt_and_inv_of_conj U hΛ
  rw [mahalanobisNormSq_eq_dotProduct_inv_mulVec hS_pd, hS_inv,
    ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change ((Λ.posDefInvSqrt * U.1ᵀ) *ᵥ v.ofLp) ⬝ᵥ ((Λ.posDefInvSqrt * U.1ᵀ) *ᵥ v.ofLp) =
    v.ofLp ⬝ᵥ ((U.1 * Λ⁻¹ * U.1ᵀ) *ᵥ v.ofLp)
  have hBtB : (Λ.posDefInvSqrt * U.1ᵀ)ᵀ * (Λ.posDefInvSqrt * U.1ᵀ) = U.1 * Λ⁻¹ * U.1ᵀ := by
    calc (Λ.posDefInvSqrt * U.1ᵀ)ᵀ * (Λ.posDefInvSqrt * U.1ᵀ)
      _ = U.1 * (Λ.posDefInvSqrt * Λ.posDefInvSqrt) * U.1ᵀ := by
        rw [transpose_mul, transpose_transpose, hΛ.isSymm_posDefInvSqrt.eq]
        simp only [Matrix.mul_assoc]
      _ = U.1 * Λ⁻¹ * U.1ᵀ := by rw [hΛ.posDefInvSqrt_mul_self]
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hBtB, dotProduct_comm]

/-- **Lemma 4.19**: data-processing reduction of the mean-shift
Hockey-Stick divergence term
$D_{e^{\varepsilon/2}}(\widehat{\mu} + \sqrt{(1 - 1/n_1) n_2}\, W z \,\Vert\,
\widehat{\mu}' + \sqrt{(1 - 1/n_1) n_2}\, W z)$ to
$D_{e^{\varepsilon/2}}(z_{\le d} \,\Vert\, z_{\le d} + \ell)$, where $\widehat{\Sigma} = U \Lambda
U^\top$, $\ell = \sqrt{\frac{n_1}{n_1 - 1} \cdot \frac{1}{n_2}} \Lambda^{-1/2} U^\top
(\widehat{\mu}' - \widehat{\mu})$, and $\|\ell\|_2 \le \frac{\sqrt{114 \lambda_0}\, e}{n_1
\sqrt{n_2}}$. -/
theorem priv_anal2_dpi {n₁ n₂ d k : ℕ} (hn₁_2 : 2 ≤ n₁) (hk : 1 ≤ k)
    {lam0 : ℝ} (hlam0 : 1 ≤ lam0) (hdn : d ≤ n₂) {R : Finset (Fin n₁)} (hR : 6 * k < R.card)
    (hn₁ : 32 * Real.exp 2 * (k : ℝ) ≤ (n₁ : ℝ))
    (hn₂ : 16 * Real.exp 2 * lam0 * (k : ℝ) ≤ (n₂ : ℝ))
    (hγ_quarter : 8 * Real.exp 2 * lam0 / (n₂ : ℝ) ≤ 1 / 4)
    {X X' : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)} (hAdj : AdjacentDatasets X X')
    (hscore₁ : (stableCov (covSlice X) lam0 k).2 < k)
    (hscore₁' : (stableCov (covSlice X') lam0 k).2 < k)
    (hscore₂ :
      (stableMean (meanSlice X) (stableCovEst (stableCov (covSlice X) lam0 k).1) lam0 k R).2 < k)
    (hscore₂' :
      (stableMean (meanSlice X') (stableCovEst (stableCov (covSlice X') lam0 k).1) lam0 k R).2 < k)
    (ε : ℝ) :
    let W := (stableCov (covSlice X) lam0 k).1
    let W' := (stableCov (covSlice X') lam0 k).1
    let S_hat := stableCovEst W
    let S_hat' := stableCovEst W'
    let μ_hat := weightedMean (stableMean (meanSlice X) S_hat lam0 k R).1 (meanSlice X)
    let μ_hat' := weightedMean (stableMean (meanSlice X') S_hat' lam0 k R).1 (meanSlice X')
    ∃ (U : Matrix.orthogonalGroup (Fin d) ℝ) (Λ : Matrix (Fin d) (Fin d) ℝ),
      Λ.PosDef ∧
      (∃ eig : Fin d → ℝ, (∀ i, 0 < eig i) ∧ Λ = diagonal eig) ∧
      S_hat = U.1 * Λ * U.1ᵀ ∧
      let ℓ : EuclideanSpace ℝ (Fin d) :=
        Real.sqrt (((n₁ : ℝ) / ((n₁ : ℝ) - 1)) * (1 / (n₂ : ℝ))) •
          (Λ.posDefInvSqrt * U.1ᵀ).toEuclideanLin (μ_hat' - μ_hat)
      hockeyStickDiv (Real.exp (ε / 2))
          (sphericalReleaseMeasure n₁ n₂ d μ_hat W)
          (sphericalReleaseMeasure n₁ n₂ d μ_hat' W) =
        hockeyStickDiv (Real.exp (ε / 2)) (firstCoordsLaw n₂ d)
          ((firstCoordsLaw n₂ d).map (fun t ↦ t + ℓ)) ∧
      ‖ℓ‖ ≤ Real.sqrt (114 * lam0) * Real.exp 1 / ((n₁ : ℝ) * Real.sqrt (n₂ : ℝ)) := by
  intro W W' S_hat S_hat' μ_hat μ_hat'
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn₁_2r : (2 : ℝ) ≤ (n₁ : ℝ) := Nat.ofNat_le_cast.mpr hn₁_2
  have hn₁_rpos : (0 : ℝ) < (n₁ : ℝ) := by linarith
  have hn₁_sub_pos : (0 : ℝ) < (n₁ : ℝ) - 1 := by linarith
  have hn₂_rpos : (0 : ℝ) < (n₂ : ℝ) := by
    have : 0 < 16 * Real.exp 2 * lam0 * (k : ℝ) := by positivity
    linarith
  have hn₁_pos : 0 < n₁ := by omega
  have hn₂_pos : 0 < n₂ := Nat.cast_pos.mp hn₂_rpos
  obtain ⟨hS_pd, hS'_pd, hloew1, hloew2, _, _⟩ :=
    stable_cov hk hlam0 hn₂ (adjacentDatasets_covSlice (by omega : 0 < 2 * n₂) hAdj)
      hscore₁ hscore₁'
  obtain ⟨U, Λ, hΛ_pd, heig, hS_eq⟩ := exists_orthogonal_posDef_diagonal_of_posDef hS_pd
  refine ⟨U, Λ, hΛ_pd, heig, hS_eq, ?_⟩
  let A : Matrix (Fin d) (Fin d) ℝ := U.1 * Λ.covSqrt
  let B : Matrix (Fin d) (Fin d) ℝ := Λ.posDefInvSqrt * U.1ᵀ
  let c : ℝ := Real.sqrt ((1 - 1 / (n₁ : ℝ)) * (n₂ : ℝ))
  let c_inv : ℝ := Real.sqrt (((n₁ : ℝ) / ((n₁ : ℝ) - 1)) * (1 / (n₂ : ℝ)))
  let ℓ : EuclideanSpace ℝ (Fin d) := c_inv • B.toEuclideanLin (μ_hat' - μ_hat)
  have hUtU : U.1ᵀ * U.1 = 1 := Unitary.star_mul_self_of_mem U.2
  have hUUt : U.1 * U.1ᵀ = 1 := Unitary.mul_star_self_of_mem U.2
  have hBA : B * A = 1 := by
    calc (Λ.posDefInvSqrt * U.1ᵀ) * (U.1 * Λ.covSqrt)
      _ = Λ.posDefInvSqrt * (U.1ᵀ * U.1) * Λ.covSqrt := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUtU, Matrix.mul_one, hΛ_pd.posDefInvSqrt_mul_covSqrt]
  have hAB : A * B = 1 := by
    calc (U.1 * Λ.covSqrt) * (Λ.posDefInvSqrt * U.1ᵀ)
      _ = U.1 * (Λ.covSqrt * Λ.posDefInvSqrt) * U.1ᵀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hΛ_pd.covSqrt_mul_posDefInvSqrt, Matrix.mul_one, hUUt]
  have h1_sub_pos : 0 < 1 - 1 / (n₁ : ℝ) := by
    rw [sub_pos, div_lt_one hn₁_rpos]; linarith
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (mul_pos h1_sub_pos hn₂_rpos)
  have hcc_inv : c * c_inv = 1 := by
    dsimp [c, c_inv]
    rw [← Real.sqrt_mul (mul_nonneg h1_sub_pos.le hn₂_rpos.le)]
    have hprod : ((1 - 1 / (n₁ : ℝ)) * (n₂ : ℝ)) *
        (((n₁ : ℝ) / ((n₁ : ℝ) - 1)) * (1 / (n₂ : ℝ))) = 1 := by
      field_simp [hn₁_rpos.ne', hn₁_sub_pos.ne', hn₂_rpos.ne']
    rw [hprod, Real.sqrt_one]
  have hrel1 := sphericalReleaseMeasure_eq_map_firstCoords (n₁ := n₁) hdn μ_hat
    (by simpa [stableCovEst_def] using hS_pd) U hΛ_pd.posSemidef
    (by simpa [stableCovEst_def] using hS_eq)
  have hrel2 := sphericalReleaseMeasure_eq_map_firstCoords (n₁ := n₁) hdn μ_hat'
    (by simpa [stableCovEst_def] using hS_pd) U hΛ_pd.posSemidef
    (by simpa [stableCovEst_def] using hS_eq)
  have hA_cont : Continuous (A.toEuclideanLin : EuclideanSpace ℝ (Fin d) → _) :=
    (LinearMap.toContinuousLinearMap A.toEuclideanLin).continuous
  have hm_aff : Measurable (fun s ↦ μ_hat + c • A.toEuclideanLin s) :=
    (by fun_prop : Continuous fun s ↦ μ_hat + c • A.toEuclideanLin s).measurable
  have hm_add : Measurable (fun t : EuclideanSpace ℝ (Fin d) ↦ t + ℓ) := by fun_prop
  have hrel2_shift : sphericalReleaseMeasure n₁ n₂ d μ_hat' W =
      ((firstCoordsLaw n₂ d).map (fun t ↦ t + ℓ)).map
        (fun s ↦ μ_hat + c • A.toEuclideanLin s) := by
    rw [hrel2]
    conv_rhs => rw [Measure.map_map hm_aff hm_add]
    refine congrArg (fun f ↦ (firstCoordsLaw n₂ d).map f) (funext fun t ↦ ?_)
    simp only [Function.comp_apply, map_add]
    have hcAℓ : c • A.toEuclideanLin ℓ = μ_hat' - μ_hat := by
      dsimp [ℓ]
      rw [LinearMap.map_smul, smul_smul, hcc_inv, one_smul]
      ext i; change (A *ᵥ (B *ᵥ (μ_hat' - μ_hat).ofLp)) i = (μ_hat' - μ_hat) i
      rw [mulVec_mulVec, hAB, one_mulVec]
    rw [smul_add, hcAℓ]; abel
  have hdpi_eq : hockeyStickDiv (Real.exp (ε / 2))
      (sphericalReleaseMeasure n₁ n₂ d μ_hat W)
      (sphericalReleaseMeasure n₁ n₂ d μ_hat' W) =
      hockeyStickDiv (Real.exp (ε / 2)) (firstCoordsLaw n₂ d)
        ((firstCoordsLaw n₂ d).map (fun t ↦ t + ℓ)) := by
    rw [hrel1, hrel2_shift]
    exact hockeyStickDiv_affine_map_eq (Real.exp (ε / 2)) (firstCoordsLaw n₂ d)
      ((firstCoordsLaw n₂ d).map (fun t ↦ t + ℓ)) μ_hat hc_pos.ne' hBA
  -- Step 2: Euclidean norm bound on ℓ via Lemma 3.3 (`stable_mean`).
  have hmaha := stable_mean hk hlam0 hR (adjacentDatasets_meanSlice hn₁_pos hAdj)
    hS_pd hS'_pd hn₁ hn₂ hloew1 hloew2 hscore₂ hscore₂'
  dsimp only at hmaha
  have hmaha_symm : mahalanobisNormSq S_hat (μ_hat' - μ_hat) =
      mahalanobisNormSq S_hat (μ_hat - μ_hat') := by
    rw [mahalanobisNormSq_def, mahalanobisNormSq_def,
      show μ_hat' - μ_hat = -(μ_hat - μ_hat') by abel, map_neg, norm_neg]
  have hnorm_B_sq : ‖B.toEuclideanLin (μ_hat' - μ_hat)‖ ^ 2 =
      mahalanobisNormSq S_hat (μ_hat - μ_hat') := by
    dsimp [B]
    rw [norm_sq_posDefInvSqrt_mul_transpose_eq_mahalanobisNormSq U hΛ_pd, ← hS_eq, hmaha_symm]
  have hn₁_ratio : (n₁ : ℝ) / ((n₁ : ℝ) - 1) ≤ 2 := by
    rw [div_le_iff₀ hn₁_sub_pos]; linarith
  have h1_two_γ : (1 + 2 * (8 * Real.exp 2 * lam0 / (n₂ : ℝ))) * 38 ≤ 57 := by linarith
  have hℓ_sq : ‖ℓ‖ ^ 2 ≤
      (Real.sqrt (114 * lam0) * Real.exp 1 / ((n₁ : ℝ) * Real.sqrt (n₂ : ℝ))) ^ 2 := by
    have hc_inv_nn : 0 ≤ ((n₁ : ℝ) / ((n₁ : ℝ) - 1)) * (1 / (n₂ : ℝ)) := by positivity
    have hlhs : ‖ℓ‖ ^ 2 = (((n₁ : ℝ) / ((n₁ : ℝ) - 1)) * (1 / (n₂ : ℝ))) *
        mahalanobisNormSq S_hat (μ_hat - μ_hat') := by
      dsimp [ℓ, c_inv]
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt hc_inv_nn, hnorm_B_sq]
    have hrhs : (Real.sqrt (114 * lam0) * Real.exp 1 / ((n₁ : ℝ) * Real.sqrt (n₂ : ℝ))) ^ 2 =
        2 * (1 / (n₂ : ℝ)) * (57 * Real.exp 2 * lam0 / (n₁ : ℝ) ^ 2) := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        show Real.exp 1 ^ 2 = Real.exp 2 by rw [sq, ← Real.exp_add]; norm_num,
        Real.sq_sqrt hn₂_rpos.le]
      field_simp [hn₁_rpos.ne', hn₂_rpos.ne']; ring
    rw [hlhs, hrhs]
    have hfac1 : ((n₁ : ℝ) / ((n₁ : ℝ) - 1)) * (1 / (n₂ : ℝ)) ≤ 2 * (1 / (n₂ : ℝ)) :=
      mul_le_mul_of_nonneg_right hn₁_ratio (by positivity)
    have hfac2 : mahalanobisNormSq S_hat (μ_hat - μ_hat') ≤
        57 * Real.exp 2 * lam0 / (n₁ : ℝ) ^ 2 := by
      refine hmaha.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1_two_γ (Real.exp_pos 2).le) (by linarith)
    exact mul_le_mul hfac1 hfac2 (mahalanobisNormSq_nonneg _ _) (by positivity)
  exact ⟨hdpi_eq, le_of_sq_le_sq hℓ_sq (by positivity)⟩

end MeanShiftDPI

/-! ### 3. Section 4.3.3 (Step 2): Translated Density & Log-Ratio Condition (Lemma 4.20) -/

section MeanShiftDensityAndSuffCond

/-- Exact Lebesgue `withDensity` representation of the translated sphere projection
$z_{\le d} + \ell$ for $d < n_2$. -/
theorem map_add_firstCoordsLaw_eq_withDensity {n₂ d : ℕ} (hdn : d < n₂)
    (ℓ : EuclideanSpace ℝ (Fin d)) :
    (firstCoordsLaw n₂ d).map (fun x ↦ x + ℓ) =
      volume.withDensity fun t ↦ ENNReal.ofReal (unitSphereProjPDFReal n₂ d (t - ℓ)) := by
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ x + ℓ
  let h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ y - ℓ
  let Jh : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  have hleft : Function.LeftInverse g h := fun y ↦ sub_add_cancel y ℓ
  have hright : Function.RightInverse g h := fun x ↦ add_sub_cancel_right x ℓ
  have hderiv : ∀ y, HasFDerivAt h (Jh y) y := fun y ↦ (hasFDerivAt_id y).sub_const ℓ
  have hdet : ∀ y, |(Jh y).det| = 1 := fun _ ↦ by
    change |LinearMap.det (LinearMap.id :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| = 1
    rw [LinearMap.det_id, abs_one]
  rw [firstCoordsLaw_eq_withDensity hdn,
    map_withDensity_of_inverse_fderiv (by dsimp [g]; fun_prop) hleft hright hderiv]
  refine withDensity_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only [h]; rw [hdet t, mul_one]

/-- **Lemma 4.20**: sufficient conditions on $t \in
\mathbb{R}^d$ ($\|t\|_2 \le 0.9$ and $|\langle t, \ell \rangle| \le \frac{1}{50}\frac{\varepsilon}
{n_2} \le 0.01$, with $\|\ell\|_2 \le \frac{1}{5}\frac{\varepsilon}{\sqrt{n_2}}$ and
$\|\ell\|_2 \le 0.1$) ensuring $\|t - \ell\|_2^2 < 0.9$, positivity of both densities, and
$\ln(f_{z_{\le d}}(t) / f_{z_{\le d} + \ell}(t)) \le \varepsilon / 2$. -/
theorem priv_anal2_suff_cond {n₂ d : ℕ} (hdn : d + 2 < n₂) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) {ℓ t : EuclideanSpace ℝ (Fin d)}
    (hℓ_eps : ‖ℓ‖ ≤ (1 / 5 : ℝ) * (ε / Real.sqrt (n₂ : ℝ)))
    (hℓ_tenth : ‖ℓ‖ ≤ 1 / 10)
    (ht : ‖t‖ ≤ 9 / 10)
    (h_inner : |⟪t, ℓ⟫| ≤ (1 / 50 : ℝ) * (ε / (n₂ : ℝ)))
    (h_inner_cent : (1 / 50 : ℝ) * (ε / (n₂ : ℝ)) ≤ 1 / 100) :
    ‖t - ℓ‖ ^ 2 < 9 / 10 ∧
      0 < unitSphereProjPDFReal n₂ d t ∧
      0 < unitSphereProjPDFReal n₂ d (t - ℓ) ∧
      Real.log (unitSphereProjPDFReal n₂ d t / unitSphereProjPDFReal n₂ d (t - ℓ)) ≤ ε / 2 ∧
      unitSphereProjPDFReal n₂ d t ≤
        Real.exp (ε / 2) * unitSphereProjPDFReal n₂ d (t - ℓ) := by
  have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_sq : ‖t‖ ^ 2 ≤ 81 / 100 := by
    have h := pow_le_pow_left₀ (norm_nonneg t) ht 2
    norm_num at h; exact h
  have hℓ_sq_cent : ‖ℓ‖ ^ 2 ≤ 1 / 100 := by
    have h := pow_le_pow_left₀ (norm_nonneg ℓ) hℓ_tenth 2
    norm_num at h; exact h
  have h_inner_abs_cent : |⟪t, ℓ⟫| ≤ 1 / 100 := h_inner.trans h_inner_cent
  have h_neg_inner : -⟪t, ℓ⟫ ≤ |⟪t, ℓ⟫| := neg_le_abs _
  have hsub_sq_eq : ‖t - ℓ‖ ^ 2 = ‖t‖ ^ 2 - 2 * ⟪t, ℓ⟫ + ‖ℓ‖ ^ 2 := norm_sub_sq_real t ℓ
  have hsub_sq_lt9 : ‖t - ℓ‖ ^ 2 < 9 / 10 := by linarith
  have ht_sq_lt1 : ‖t‖ ^ 2 < 1 := by linarith
  have hsub_sq_lt1 : ‖t - ℓ‖ ^ 2 < 1 := by linarith
  have hpdf_t_pos := unitSphereProjPDFReal_pos (by omega : d < n₂) ht_sq_lt1
  have hpdf_sub_pos := unitSphereProjPDFReal_pos (by omega : d < n₂) hsub_sq_lt1
  have h1_sub_gt : (1 / 10 : ℝ) < 1 - ‖t - ℓ‖ ^ 2 := by linarith
  have h1_sub_pos : 0 < 1 - ‖t - ℓ‖ ^ 2 := by linarith
  have h1_t_pos : 0 < 1 - ‖t‖ ^ 2 := by linarith
  set Cnorm : ℝ := Real.Gamma ((n₂ : ℝ) / 2) /
    (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (((n₂ : ℝ) - (d : ℝ)) / 2))
  have hC_pos : 0 < Cnorm := by
    have h1 := Real.Gamma_pos_of_pos (div_pos hn₂_pos two_pos)
    have h2 := Real.Gamma_pos_of_pos
      (div_pos (sub_pos.mpr (Nat.cast_lt.mpr (by omega : d < n₂)) : (0 : ℝ) < (n₂ : ℝ) - d)
        two_pos)
    have h3 := Real.rpow_pos_of_pos Real.pi_pos ((d : ℝ) / 2)
    dsimp [Cnorm]; positivity
  set p : ℝ := ((n₂ : ℝ) - (d : ℝ)) / 2 - 1
  have hp_pos : 0 < p := by
    dsimp [p]
    have : (d : ℝ) + 2 < (n₂ : ℝ) := by exact_mod_cast hdn
    linarith
  have hp_le : p ≤ (n₂ : ℝ) / 2 := by
    dsimp [p]
    have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  have hratio_eq : unitSphereProjPDFReal n₂ d t / unitSphereProjPDFReal n₂ d (t - ℓ) =
      ((1 - ‖t‖ ^ 2) / (1 - ‖t - ℓ‖ ^ 2)) ^ p := by
    rw [unitSphereProjPDFReal_of_lt n₂ d ht_sq_lt1,
      unitSphereProjPDFReal_of_lt n₂ d hsub_sq_lt1,
      mul_div_mul_left _ _ hC_pos.ne', Real.div_rpow h1_t_pos.le h1_sub_pos.le]
  have hfrac_pos : 0 < (1 - ‖t‖ ^ 2) / (1 - ‖t - ℓ‖ ^ 2) := div_pos h1_t_pos h1_sub_pos
  have hℓ_sq_eps : ‖ℓ‖ ^ 2 ≤ (1 / 25 : ℝ) * (ε ^ 2 / (n₂ : ℝ)) := by
    have h := pow_le_pow_left₀ (norm_nonneg ℓ) hℓ_eps 2
    have hrhs : ((1 / 5 : ℝ) * (ε / Real.sqrt (n₂ : ℝ))) ^ 2 =
        (1 / 25 : ℝ) * (ε ^ 2 / (n₂ : ℝ)) := by
      rw [mul_pow, div_pow (a := ε), Real.sq_sqrt hn₂_pos.le]; ring
    rwa [hrhs] at h
  have hε_sq : ε ^ 2 ≤ ε := by nlinarith
  have hnum_le : (1 - ‖t‖ ^ 2) / (1 - ‖t - ℓ‖ ^ 2) - 1 ≤ (4 / 5 : ℝ) * (ε / (n₂ : ℝ)) := by
    have hrew : (1 - ‖t‖ ^ 2) / (1 - ‖t - ℓ‖ ^ 2) - 1 =
        (‖ℓ‖ ^ 2 - 2 * ⟪t, ℓ⟫) / (1 - ‖t - ℓ‖ ^ 2) := by
      rw [div_sub_one h1_sub_pos.ne', hsub_sq_eq]; ring
    rw [hrew]
    have htop_le : ‖ℓ‖ ^ 2 - 2 * ⟪t, ℓ⟫ ≤ (2 / 25 : ℝ) * (ε / (n₂ : ℝ)) := by
      have h1 : ‖ℓ‖ ^ 2 + 2 * |⟪t, ℓ⟫| ≤
          (1 / 25 : ℝ) * (ε ^ 2 / (n₂ : ℝ)) + (1 / 25 : ℝ) * (ε / (n₂ : ℝ)) := by
        linarith
      have h2 : (1 / 25 : ℝ) * (ε ^ 2 / (n₂ : ℝ)) ≤ (1 / 25 : ℝ) * (ε / (n₂ : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hε_sq hn₂_pos.le) (by norm_num)
      linarith
    have htop_nn : 0 ≤ (2 / 25 : ℝ) * (ε / (n₂ : ℝ)) := by positivity
    calc (‖ℓ‖ ^ 2 - 2 * ⟪t, ℓ⟫) / (1 - ‖t - ℓ‖ ^ 2)
      _ ≤ ((2 / 25 : ℝ) * (ε / (n₂ : ℝ))) / (1 - ‖t - ℓ‖ ^ 2) :=
        div_le_div_of_nonneg_right htop_le h1_sub_pos.le
      _ ≤ ((2 / 25 : ℝ) * (ε / (n₂ : ℝ))) / (1 / 10 : ℝ) :=
        div_le_div_of_nonneg_left htop_nn (by norm_num) h1_sub_gt.le
      _ = (4 / 5 : ℝ) * (ε / (n₂ : ℝ)) := by ring
  have hlog_le :
      Real.log (unitSphereProjPDFReal n₂ d t / unitSphereProjPDFReal n₂ d (t - ℓ)) ≤ ε / 2 := by
    rw [hratio_eq, Real.log_rpow hfrac_pos]
    have h1 := Real.log_le_sub_one_of_pos hfrac_pos
    calc p * Real.log ((1 - ‖t‖ ^ 2) / (1 - ‖t - ℓ‖ ^ 2))
      _ ≤ p * ((4 / 5 : ℝ) * (ε / (n₂ : ℝ))) :=
        mul_le_mul_of_nonneg_left (h1.trans hnum_le) hp_pos.le
      _ ≤ ((n₂ : ℝ) / 2) * ((4 / 5 : ℝ) * (ε / (n₂ : ℝ))) :=
        mul_le_mul_of_nonneg_right hp_le (by positivity)
      _ = (2 / 5 : ℝ) * ε := by field_simp [hn₂_pos.ne']; ring
      _ ≤ ε / 2 := by linarith
  have hle_exp := (div_le_iff₀ hpdf_sub_pos).mp
    ((Real.log_le_iff_le_exp (div_pos hpdf_t_pos hpdf_sub_pos)).mp hlog_le)
  exact ⟨hsub_sq_lt9, hpdf_t_pos, hpdf_sub_pos, hlog_le, hle_exp⟩

end MeanShiftDensityAndSuffCond

/-! ### 4. Section 4.3.3 (Step 3): Mean-Shift Hockey-Stick Bound (Proposition 4.21) -/

section MeanShiftPrivacy

/-- Householder orthogonal matrix in $O(d)$ mapping the first coordinate of $Q t$ to
$\langle u, t \rangle$ for any unit vector $u \in \mathbb{R}^d$ ($d \ge 1$). -/
private lemma exists_orthogonal_coord_zero_eq_inner {d : ℕ} (hd0 : 0 < d)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    ∃ Q : Matrix.orthogonalGroup (Fin d) ℝ,
      ∀ t : EuclideanSpace ℝ (Fin d), (Q.1.toEuclideanLin t) ⟨0, hd0⟩ = ⟪u, t⟫ := by
  let f₀ : Fin d → ℝ := Pi.single ⟨0, hd0⟩ 1
  let e₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 f₀
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      change ∑ i : Fin d, (f₀ i) ^ 2 = 1
      rw [Finset.sum_eq_single ⟨0, hd0⟩]
      · simp [f₀]
      · intro b _ hb; simp [f₀, Pi.single_eq_of_ne hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    nlinarith [norm_nonneg e₀]
  have he₀_inner : ∀ x : EuclideanSpace ℝ (Fin d), ⟪e₀, x⟫ = x ⟨0, hd0⟩ := fun x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change ∑ i : Fin d, x.ofLp i * f₀ i = x.ofLp ⟨0, hd0⟩
    rw [Finset.sum_eq_single ⟨0, hd0⟩]
    · simp [f₀]
    · intro b _ hb; simp [f₀, Pi.single_eq_of_ne hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  by_cases hue : u = e₀
  · refine ⟨1, fun t ↦ ?_⟩
    subst hue
    rw [he₀_inner]
    change ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ t.ofLp) ⟨0, hd0⟩ = t.ofLp ⟨0, hd0⟩
    rw [one_mulVec]
  · let w : EuclideanSpace ℝ (Fin d) := u - e₀
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hue
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos hw_pos
    let c : ℝ := 2 / ‖w‖ ^ 2
    let V : Matrix (Fin d) (Fin d) ℝ := vecOuter w w
    let Hmat : Matrix (Fin d) (Fin d) ℝ := 1 - c • V
    have hVV : V * V = (‖w‖ ^ 2) • V := by
      ext i j
      simp only [V, Matrix.mul_apply, Matrix.smul_apply, vecOuter_apply, smul_eq_mul]
      have hnorm : ‖w‖ ^ 2 = ∑ l : Fin d, (w.ofLp l) ^ 2 := EuclideanSpace.real_norm_sq_eq w
      rw [hnorm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    have hHt : Hmatᵀ = Hmat := by
      ext i j
      by_cases hij : i = j <;> simp [Hmat, V, vecOuter_apply, hij, eq_comm, mul_comm]
    have hHH : Hmat * Hmat = 1 := by
      calc (1 - c • V) * (1 - c • V)
        _ = 1 - (2 * c) • V + (c ^ 2) • (V * V) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_smul]
          ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          ring
        _ = 1 - (2 * c) • V + (c ^ 2 * ‖w‖ ^ 2) • V := by rw [hVV, smul_smul]
        _ = 1 := by
          have hc2 : c ^ 2 * ‖w‖ ^ 2 = 2 * c := by
            dsimp [c]; field_simp [hw_sq_pos.ne']
          rw [hc2, sub_add_cancel]
    have hHtH : Hmatᵀ * Hmat = 1 := by rw [hHt, hHH]
    have hHHt : Hmat * Hmatᵀ = 1 := by rw [hHt, hHH]
    let Q : Matrix.orthogonalGroup (Fin d) ℝ := ⟨Hmat, ⟨hHtH, hHHt⟩⟩
    have hV_lin : ∀ x : EuclideanSpace ℝ (Fin d), V.toEuclideanLin x = ⟪w, x⟫ • w := fun x ↦ by
      ext i
      rw [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change (V *ᵥ x.ofLp) i = (x.ofLp ⬝ᵥ w.ofLp) * w.ofLp i
      simp only [V, mulVec, dotProduct, vecOuter_apply]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hQ_lin : ∀ x : EuclideanSpace ℝ (Fin d),
        Q.1.toEuclideanLin x = x - (c * ⟪w, x⟫) • w := fun x ↦ by
      change (1 - c • V).toEuclideanLin x = x - (c * ⟪w, x⟫) • w
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hV_lin, smul_smul]
      have h1x : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x = x := by
        ext i; change ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ x.ofLp) i = x.ofLp i; rw [one_mulVec]
      rw [h1x]
    have hwe₀ : ⟪w, e₀⟫ = -(‖w‖ ^ 2 / 2) := by
      have hnsq : ‖w‖ ^ 2 = 2 - 2 * ⟪u, e₀⟫ := by
        have h := norm_sub_sq_real u e₀
        rw [hu, he₀_norm] at h
        dsimp [w]; linarith
      have hin : ⟪w, e₀⟫ = ⟪u, e₀⟫ - 1 := by
        dsimp [w]; rw [inner_sub_left, real_inner_self_eq_norm_sq, he₀_norm, one_pow]
      linarith
    have hQe₀ : Q.1.toEuclideanLin e₀ = u := by
      rw [hQ_lin, hwe₀]
      have hcw : c * -(‖w‖ ^ 2 / 2) = -1 := by
        dsimp [c]; field_simp [hw_sq_pos.ne']
      rw [hcw, neg_one_smul, sub_neg_eq_add]
      dsimp [w]; abel
    refine ⟨Q, fun t ↦ ?_⟩
    rw [← he₀_inner (Q.1.toEuclideanLin t)]
    have hadj : ⟪e₀, Q.1.toEuclideanLin t⟫ = ⟪Q.1.toEuclideanLin e₀, t⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, star_trivial, toLpLin_apply, toLpLin_apply]
      change (Q.1 *ᵥ t.ofLp) ⬝ᵥ e₀.ofLp = t.ofLp ⬝ᵥ (Q.1 *ᵥ e₀.ofLp)
      rw [dotProduct_comm (Q.1 *ᵥ t.ofLp) e₀.ofLp, dotProduct_mulVec, ← mulVec_transpose,
        show Q.1ᵀ = Q.1 from hHt, dotProduct_comm (Q.1 *ᵥ e₀.ofLp) t.ofLp]
    rw [hadj, hQe₀]

/-- **Rotational invariance of 1D inner products under `firstCoordsLaw`**: for any unit vector
$u \in \mathbb{R}^d$ ($0 < d < n_2$), $\langle u, t \rangle^2$ under $t \sim z_{\le d}$ has law
$\mathrm{Beta}(\frac{1}{2}, \frac{n_2 - 1}{2})$. -/
theorem firstCoordsLaw_inner_sq_eq_beta {n₂ d : ℕ} (hd0 : 0 < d) (hdn : d < n₂)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    (firstCoordsLaw n₂ d).map (fun t ↦ ⟪u, t⟫ ^ 2) =
      betaMeasure (1 / 2) (((n₂ : ℝ) - 1) / 2) := by
  obtain ⟨Q, hQ⟩ := exists_orthogonal_coord_zero_eq_inner hd0 hu
  have hd1 : 1 ≤ d := hd0
  have hfun : (fun t : EuclideanSpace ℝ (Fin d) ↦ ⟪u, t⟫ ^ 2) =
      ((fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2) ∘ firstCoords hd1) ∘
        Q.1.toEuclideanLin := by
    funext t
    simp only [Function.comp_apply, norm_sq_firstCoords, Fin.sum_univ_one]
    have h0 : ((0 : Fin 1).castLE hd1) = ⟨0, hd0⟩ := rfl
    rw [h0, hQ t]
  have hQ_meas : Measurable (Q.1.toEuclideanLin : EuclideanSpace ℝ (Fin d) → _) :=
    (LinearMap.toContinuousLinearMap Q.1.toEuclideanLin).continuous.measurable
  rw [hfun, ← Measure.map_map (by fun_prop) hQ_meas, map_orthogonal_firstCoordsLaw,
    ← Measure.map_map (by fun_prop) (by fun_prop), map_firstCoords_firstCoordsLaw hdn.le hd1,
    firstCoordsLaw_of_le (by omega : 1 ≤ n₂), Measure.map_map (by fun_prop) (by fun_prop)]
  simpa [Function.comp_def] using
    map_norm_sq_firstCoords_uniformSphereMeasure zero_lt_one (by omega : 1 < n₂)

/-- Explicit absolute sample-complexity constant $C_{1,\mathrm{mean}} = 16500$ for
Proposition 4.21 (`priv_anal2`). -/
def C₁_mean : ℝ := 16500

/-- Unfolding identity for `C₁_mean`. -/
theorem C₁_mean_def : C₁_mean = 16500 := rfl

/-- Strict positivity of `C₁_mean`. -/
theorem C₁_mean_pos : 0 < C₁_mean := by rw [C₁_mean_def]; norm_num

/-- `1 ≤ C₁_mean`. -/
theorem one_le_C₁_mean : 1 ≤ C₁_mean := by rw [C₁_mean_def]; norm_num

/-- Explicit absolute sample-complexity constant $C_{2,\mathrm{mean}} = 200$ for
Proposition 4.21 (`priv_anal2`). -/
def C₂_mean : ℝ := 200

/-- Unfolding identity for `C₂_mean`. -/
theorem C₂_mean_def : C₂_mean = 200 := rfl

/-- Strict positivity of `C₂_mean`. -/
theorem C₂_mean_pos : 0 < C₂_mean := by rw [C₂_mean_def]; norm_num

/-- `1 ≤ C₂_mean`. -/
theorem one_le_C₂_mean : 1 ≤ C₂_mean := by rw [C₂_mean_def]; norm_num

/-- Empirical stable weighted mean $\widehat{\mu}$ produced by `StableMean` paired with
`StableCov` on dataset $X$ and reference set $R$. -/
def samplerMeanEst {n₁ n₂ d : ℕ} (X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d))
    (lam0 : ℝ) (k : ℕ) (R : Finset (Fin n₁)) : EuclideanSpace ℝ (Fin d) :=
  weightedMean
    (stableMean (meanSlice X) (stableCovEst (stableCov (covSlice X) lam0 k).1) lam0 k R).1
    (meanSlice X)

/-- Unfolding identity for `samplerMeanEst`. -/
theorem samplerMeanEst_def {n₁ n₂ d : ℕ} (X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d))
    (lam0 : ℝ) (k : ℕ) (R : Finset (Fin n₁)) :
    samplerMeanEst X lam0 k R =
      weightedMean
        (stableMean (meanSlice X) (stableCovEst (stableCov (covSlice X) lam0 k).1) lam0 k R).1
        (meanSlice X) := rfl

private lemma priv_anal2_norm_tail_le {n₂ d : ℕ} (hd0 : 0 < d) (hd2 : d + 2 < n₂)
    {δ lam0 : ℝ} (hδ0 : 0 < δ) (hlam1 : 1 ≤ lam0) (hd_lam : (d : ℝ) ≤ lam0)
    (hlog2 : 2 ≤ Real.log (1 / δ)) (hlog4 : Real.log (4 / δ) ≤ 2 * Real.log (1 / δ))
    (hn₂_ge_C2 : 200 * (lam0 * Real.log (1 / δ)) ≤ (n₂ : ℝ)) :
    (firstCoordsLaw n₂ d).real {t | (81 / 100 : ℝ) < ‖t‖ ^ 2} ≤ δ / 2 := by
  have hdn : d ≤ n₂ := by omega
  have hn₂_rpos : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbeta : (firstCoordsLaw n₂ d).map (fun s : EuclideanSpace ℝ (Fin d) ↦ ‖s‖ ^ 2) =
      betaMeasure ((d : ℝ) / 2) (((n₂ : ℝ) - (d : ℝ)) / 2) := by
    rw [firstCoordsLaw_of_le hdn, Measure.map_map (by fun_prop) (by fun_prop)]
    simpa [Function.comp_def] using
      map_norm_sq_firstCoords_uniformSphereMeasure hd0 (by omega : d < n₂)
  have hmeas_eq : (firstCoordsLaw n₂ d).real {t | (81 / 100 : ℝ) < ‖t‖ ^ 2} =
      (betaMeasure ((d : ℝ) / 2) (((n₂ : ℝ) - (d : ℝ)) / 2)).real
        {x : ℝ | (81 / 100 : ℝ) < x} := by
    rw [← hbeta, Measure.real_def, Measure.real_def,
      show ({t : EuclideanSpace ℝ (Fin d) | (81 / 100 : ℝ) < ‖t‖ ^ 2} : Set _) =
        (fun s : EuclideanSpace ℝ (Fin d) ↦ ‖s‖ ^ 2) ⁻¹' Ioi (81 / 100 : ℝ) from rfl,
      show ({x : ℝ | (81 / 100 : ℝ) < x} : Set ℝ) = Ioi (81 / 100 : ℝ) from rfl,
      Measure.map_apply (by fun_prop) measurableSet_Ioi]
  rw [hmeas_eq]
  have h5d : 5 * (d : ℝ) ≤ (n₂ : ℝ) := by nlinarith only [hd_lam, hlog2, hn₂_ge_C2]
  have h2d : 2 * d ≤ n₂ := by exact_mod_cast (by linarith : (2 : ℝ) * (d : ℝ) ≤ (n₂ : ℝ))
  refine betaMeasure_gt_le_of_mul_ge hd0 h2d (half_pos hδ0) ?_ (by linarith) ?_
  · rw [div_le_iff₀ hn₂_rpos]; linarith
  · rw [show (2 : ℝ) / (δ / 2) = 4 / δ by ring]
    have h80 : 80 * Real.log (1 / δ) ≤ (n₂ : ℝ) := by nlinarith only [hlam1, hn₂_ge_C2]
    linarith

private lemma priv_anal2_inner_tail_le {n₁ n₂ d : ℕ} (hd0 : 0 < d) (hd2 : d + 2 < n₂)
    {ε δ lam0 : ℝ} (hδ0 : 0 < δ) (hlog2 : 2 ≤ Real.log (1 / δ))
    (hlog4 : Real.log (4 / δ) ≤ 2 * Real.log (1 / δ))
    (hn₁_rpos : 0 < (n₁ : ℝ)) (hn₂_rpos : 0 < (n₂ : ℝ))
    {ℓ : EuclideanSpace ℝ (Fin d)} (hℓ_pos : 0 < ‖ℓ‖)
    (hℓ_33 : ‖ℓ‖ ≤ 33 * Real.sqrt lam0 / ((n₁ : ℝ) * Real.sqrt (n₂ : ℝ)))
    (hn₁_mul : 16500 * (Real.sqrt lam0 * Real.log (1 / δ)) ≤ (n₁ : ℝ) * ε) :
    (firstCoordsLaw n₂ d).real {t | (1 / 50 : ℝ) * (ε / (n₂ : ℝ)) < |⟪t, ℓ⟫|} ≤ δ / 2 := by
  let u : EuclideanSpace ℝ (Fin d) := ‖ℓ‖⁻¹ • ℓ
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hℓ_pos.le),
      inv_mul_cancel₀ hℓ_pos.ne']
  let τ : ℝ := 100 * (Real.log (1 / δ)) ^ 2 / (n₂ : ℝ)
  have hsub_u : {t : EuclideanSpace ℝ (Fin d) | (1 / 50 : ℝ) * (ε / (n₂ : ℝ)) < |⟪t, ℓ⟫|} ⊆
      (fun t : EuclideanSpace ℝ (Fin d) ↦ ⟪u, t⟫ ^ 2) ⁻¹' Ioi τ := by
    intro t ht
    simp only [mem_ofPred_eq, mem_preimage, mem_Ioi] at ht ⊢
    have hℓu : ℓ = ‖ℓ‖ • u := by
      dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hℓ_pos.ne', one_smul]
    have hinner_eq : |⟪t, ℓ⟫| = ‖ℓ‖ * |⟪u, t⟫| := by
      conv_lhs => rw [hℓu]
      rw [real_inner_smul_right, abs_mul, abs_of_pos hℓ_pos, real_inner_comm]
    rw [hinner_eq] at ht
    have hprod_le : ‖ℓ‖ * (10 * Real.log (1 / δ) / Real.sqrt (n₂ : ℝ)) ≤
        (1 / 50 : ℝ) * (ε / (n₂ : ℝ)) := by
      calc ‖ℓ‖ * (10 * Real.log (1 / δ) / Real.sqrt (n₂ : ℝ))
        _ ≤ (33 * Real.sqrt lam0 / ((n₁ : ℝ) * Real.sqrt (n₂ : ℝ))) *
              (10 * Real.log (1 / δ) / Real.sqrt (n₂ : ℝ)) :=
          mul_le_mul_of_nonneg_right hℓ_33 (by positivity)
        _ = (330 * Real.sqrt lam0 * Real.log (1 / δ)) / ((n₁ : ℝ) * (n₂ : ℝ)) := by
          rw [div_mul_div_comm, mul_assoc (n₁ : ℝ), Real.mul_self_sqrt hn₂_rpos.le]; ring
        _ ≤ ((1 / 50 : ℝ) * ((n₁ : ℝ) * ε)) / ((n₁ : ℝ) * (n₂ : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = (1 / 50 : ℝ) * (ε / (n₂ : ℝ)) := by
          field_simp [hn₁_rpos.ne', hn₂_rpos.ne']
    have hut_gt : 10 * Real.log (1 / δ) / Real.sqrt (n₂ : ℝ) < |⟪u, t⟫| :=
      lt_of_mul_lt_mul_left (hprod_le.trans_lt ht) hℓ_pos.le
    have hsq_lt : (10 * Real.log (1 / δ) / Real.sqrt (n₂ : ℝ)) ^ 2 < |⟪u, t⟫| ^ 2 :=
      pow_lt_pow_left₀ hut_gt (by positivity) (by norm_num)
    rw [sq_abs, div_pow, mul_pow, Real.sq_sqrt hn₂_rpos.le,
      show (10 : ℝ) ^ 2 = 100 by norm_num] at hsq_lt
    exact hsq_lt
  have hbeta1 := firstCoordsLaw_inner_sq_eq_beta hd0 (by omega : d < n₂) hu_norm
  have hmeas_eq : (firstCoordsLaw n₂ d).real
      ((fun t : EuclideanSpace ℝ (Fin d) ↦ ⟪u, t⟫ ^ 2) ⁻¹' Ioi τ) =
      (betaMeasure ((1 : ℕ) / 2) (((n₂ : ℝ) - (1 : ℕ)) / 2)).real {x : ℝ | τ < x} := by
    rw [Nat.cast_one, ← hbeta1, Measure.real_def, Measure.real_def,
      show ({x : ℝ | τ < x} : Set ℝ) = Ioi τ from rfl,
      Measure.map_apply
        (by fun_prop : Measurable fun t : EuclideanSpace ℝ (Fin d) ↦ ⟪u, t⟫ ^ 2)
        measurableSet_Ioi]
  refine (measureReal_mono hsub_u).trans (hmeas_eq ▸ ?_)
  refine betaMeasure_gt_le_of_mul_ge (m := 1) zero_lt_one (by omega) (half_pos hδ0) ?_ ?_ ?_
  · rw [Nat.cast_one]; dsimp only [τ]
    rw [show 100 * Real.log (1 / δ) ^ 2 / (n₂ : ℝ) / 2 =
        (50 * Real.log (1 / δ) ^ 2) / (n₂ : ℝ) by ring]
    refine div_le_div_of_nonneg_right ?_ hn₂_rpos.le
    nlinarith only [hlog2]
  · rw [Nat.cast_one]; dsimp only [τ]
    have hsimpl : ((n₂ : ℝ) / 4) * (100 * Real.log (1 / δ) ^ 2 / (n₂ : ℝ) / 2) =
        (25 / 2 : ℝ) * Real.log (1 / δ) ^ 2 := by
      field_simp [hn₂_rpos.ne']; ring
    rw [hsimpl]; nlinarith only [hlog2]
  · rw [show (2 : ℝ) / (δ / 2) = 4 / δ by ring]
    dsimp only [τ]
    have hsimpl : (1 / 4 : ℝ) * (((n₂ : ℝ) / 4) *
        (100 * Real.log (1 / δ) ^ 2 / (n₂ : ℝ) / 2)) =
        (25 / 8 : ℝ) * Real.log (1 / δ) ^ 2 := by
      field_simp [hn₂_rpos.ne']; ring
    rw [hsimpl]; nlinarith only [hlog2, hlog4]

/-- **Proposition 4.21 (`\label{prop:priv_anal2}`, score-threshold form)**: mean-perturbation
Hockey-Stick divergence bound
$D_{e^{\varepsilon/2}}(\widehat{\mu} + \sqrt{(1 - 1/n_1) n_2}\, W z \,\Vert\,
\widehat{\mu}' + \sqrt{(1 - 1/n_1) n_2}\, W z) \le \delta$ under $\mathrm{Score}_1,
\mathrm{Score}_1', \mathrm{Score}_2, \mathrm{Score}_2' < k$ and $|R| > 6 k$. -/
theorem priv_anal2_of_score_lt {n₁ n₂ d k : ℕ} (hk : 1 ≤ k) {R : Finset (Fin n₁)}
    (hR : 6 * k < R.card) {ε δ lam0 : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδε : δ ≤ ε / 10)
    (hlam0 : max 1 (d : ℝ) ≤ lam0)
    (hn₁_ptr : 32 * Real.exp 2 * (k : ℝ) ≤ (n₁ : ℝ))
    (hn₂_ptr : 16 * Real.exp 2 * lam0 * (k : ℝ) ≤ (n₂ : ℝ))
    (hn₁_priv : C₁_mean * (Real.sqrt lam0 * Real.log (1 / δ) / ε) ≤ (n₁ : ℝ))
    (hn₂_priv : C₂_mean * (lam0 * Real.log (1 / δ) / ε) ≤ (n₂ : ℝ))
    {X X' : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)} (hAdj : AdjacentDatasets X X')
    (hscore₁ : (stableCov (covSlice X) lam0 k).2 < k)
    (hscore₁' : (stableCov (covSlice X') lam0 k).2 < k)
    (hscore₂ :
      (stableMean (meanSlice X) (stableCovEst (stableCov (covSlice X) lam0 k).1) lam0 k R).2 < k)
    (hscore₂' :
      (stableMean (meanSlice X') (stableCovEst (stableCov (covSlice X') lam0 k).1) lam0 k R).2 <
        k) :
    hockeyStickDiv (Real.exp (ε / 2))
      (sphericalReleaseMeasure n₁ n₂ d (samplerMeanEst X lam0 k R)
        (stableCov (covSlice X) lam0 k).1)
      (sphericalReleaseMeasure n₁ n₂ d (samplerMeanEst X' lam0 k R)
        (stableCov (covSlice X) lam0 k).1) ≤ δ := by
  rw [samplerMeanEst_def, samplerMeanEst_def]
  set W := (stableCov (covSlice X) lam0 k).1
  set W' := (stableCov (covSlice X') lam0 k).1
  set μ_hat := weightedMean (stableMean (meanSlice X) (stableCovEst W) lam0 k R).1 (meanSlice X)
  set μ_hat' :=
    weightedMean (stableMean (meanSlice X') (stableCovEst W') lam0 k R).1 (meanSlice X')
  have hlam1 : 1 ≤ lam0 := (le_max_left 1 (d : ℝ)).trans hlam0
  have hd_lam : (d : ℝ) ≤ lam0 := (le_max_right 1 (d : ℝ)).trans hlam0
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have he1_le3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hexp2_ge3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hexp2_le9 : Real.exp 2 ≤ 9 := by
    rw [show Real.exp 2 = Real.exp 1 ^ 2 by rw [sq, ← Real.exp_add]; norm_num]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le he1_le3 2).trans (by norm_num)
  have hn₁_2 : 2 ≤ n₁ := by
    have h32 : (96 : ℝ) ≤ 32 * Real.exp 2 * (k : ℝ) := by
      calc (96 : ℝ) = 32 * 3 * 1 := by norm_num
        _ ≤ 32 * Real.exp 2 * (k : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp2_ge3 (by norm_num)) hk1 zero_le_one
            (by positivity)
    exact_mod_cast (by linarith : (2 : ℝ) ≤ (n₁ : ℝ))
  have hn₂_rpos : (0 : ℝ) < (n₂ : ℝ) := by
    have : 0 < 16 * Real.exp 2 * lam0 * (k : ℝ) := by positivity
    linarith
  have hn₂_pos : 0 < n₂ := Nat.cast_pos.mp hn₂_rpos
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · have _ : Nonempty (Fin n₂) := ⟨⟨0, hn₂_pos⟩⟩
    have _ : IsProbabilityMeasure (sphericalReleaseMeasure n₁ n₂ 0 μ_hat' W) := by
      rw [sphericalReleaseMeasure_def]; infer_instance
    rw [Subsingleton.elim μ_hat μ_hat',
      hockeyStickDiv_self_of_ge_one (Real.one_le_exp (by positivity))]
    exact hδ0.le
  have hlog_bounds := log_one_div_bounds_of_le_tenth hδ0 (by linarith)
  have hlog2 : 2 ≤ Real.log (1 / δ) := hlog_bounds.1
  have hn₂_mul : C₂_mean * (lam0 * Real.log (1 / δ)) ≤ (n₂ : ℝ) * ε :=
    (div_le_iff₀ hε0).mp (by simpa only [mul_div_assoc] using hn₂_priv)
  have hn₂_ge_C2 : C₂_mean * (lam0 * Real.log (1 / δ)) ≤ (n₂ : ℝ) := by
    calc C₂_mean * (lam0 * Real.log (1 / δ))
      _ ≤ (n₂ : ℝ) * ε := hn₂_mul
      _ ≤ (n₂ : ℝ) * 1 := mul_le_mul_of_nonneg_left hε1 (Nat.cast_nonneg n₂)
      _ = (n₂ : ℝ) := mul_one _
  have hd2 : d + 2 < n₂ := by
    have h200 : 200 * (lam0 * Real.log (1 / δ)) ≤ (n₂ : ℝ) := by
      rwa [C₂_mean_def] at hn₂_ge_C2
    have h400 : 400 * lam0 ≤ 200 * (lam0 * Real.log (1 / δ)) := by
      calc 400 * lam0 = 200 * (lam0 * 2) := by ring
        _ ≤ 200 * (lam0 * Real.log (1 / δ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog2 (by linarith)) (by norm_num)
    exact_mod_cast (by linarith : (d : ℝ) + 2 < (n₂ : ℝ))
  have hdn : d ≤ n₂ := by omega
  have hn₂_ge4 : (4 : ℝ) ≤ (n₂ : ℝ) := by
    have : 4 ≤ n₂ := by omega
    exact_mod_cast this
  have hγ_quarter : 8 * Real.exp 2 * lam0 / (n₂ : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hn₂_rpos]
    have h200 : 200 * (lam0 * Real.log (1 / δ)) ≤ (n₂ : ℝ) := by
      rwa [C₂_mean_def] at hn₂_ge_C2
    have h400 : 400 * lam0 ≤ (n₂ : ℝ) := by
      calc 400 * lam0 = 200 * (lam0 * 2) := by ring
        _ ≤ 200 * (lam0 * Real.log (1 / δ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog2 (by linarith)) (by norm_num)
        _ ≤ (n₂ : ℝ) := h200
    have h72 : 8 * Real.exp 2 * lam0 ≤ 72 * lam0 := by
      calc 8 * Real.exp 2 * lam0 ≤ 8 * 9 * lam0 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp2_le9 (by norm_num))
            (by linarith)
        _ = 72 * lam0 := by ring
    linarith
  obtain ⟨U, Λ, hΛ1, hΛ2, hΛ3, hdpi, hℓ_ub⟩ :=
    priv_anal2_dpi hn₁_2 hk hlam1 hdn hR hn₁_ptr hn₂_ptr hγ_quarter hAdj
      hscore₁ hscore₁' hscore₂ hscore₂' ε
  set ℓ : EuclideanSpace ℝ (Fin d) :=
    Real.sqrt (((n₁ : ℝ) / ((n₁ : ℝ) - 1)) * (1 / (n₂ : ℝ))) •
      (Λ.posDefInvSqrt * U.1ᵀ).toEuclideanLin (μ_hat' - μ_hat)
  rw [hdpi]
  clear_value ℓ
  clear hdpi hΛ1 hΛ2 hΛ3 U Λ μ_hat μ_hat' W W' hscore₁ hscore₁' hscore₂ hscore₂' hAdj R hR X X'
  have _ : IsProbabilityMeasure (firstCoordsLaw n₂ d) :=
    isProbabilityMeasure_firstCoordsLaw hn₂_pos hdn
  by_cases hℓ0 : ℓ = 0
  · rw [hℓ0, show (fun t : EuclideanSpace ℝ (Fin d) ↦ t + 0) = id by funext t; simp,
      Measure.map_id, hockeyStickDiv_self_of_ge_one (Real.one_le_exp (by positivity))]
    exact hδ0.le
  have hℓ_pos : 0 < ‖ℓ‖ := norm_pos_iff.mpr hℓ0
  have hn₁_rpos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt114 : Real.sqrt (114 * lam0) * Real.exp 1 ≤ 33 * Real.sqrt lam0 := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 114)]
    have hs114 : Real.sqrt 114 ≤ 11 := by
      rw [Real.sqrt_le_iff]; norm_num
    calc Real.sqrt 114 * Real.sqrt lam0 * Real.exp 1
      _ = (Real.sqrt 114 * Real.exp 1) * Real.sqrt lam0 := by ring
      _ ≤ (11 * 3) * Real.sqrt lam0 :=
        mul_le_mul (mul_le_mul hs114 he1_le3 (Real.exp_pos 1).le (by norm_num))
          le_rfl (Real.sqrt_nonneg _) (by norm_num)
      _ = 33 * Real.sqrt lam0 := by ring
  have hℓ_33 : ‖ℓ‖ ≤ 33 * Real.sqrt lam0 / ((n₁ : ℝ) * Real.sqrt (n₂ : ℝ)) :=
    hℓ_ub.trans (div_le_div_of_nonneg_right hsqrt114 (by positivity))
  have hn₁_mul : C₁_mean * (Real.sqrt lam0 * Real.log (1 / δ)) ≤ (n₁ : ℝ) * ε :=
    (div_le_iff₀ hε0).mp (by simpa only [mul_div_assoc] using hn₁_priv)
  have hsqrt_lam_pos : 0 < Real.sqrt lam0 := Real.sqrt_pos.mpr (by linarith)
  have hℓ_eps : ‖ℓ‖ ≤ (1 / 5 : ℝ) * (ε / Real.sqrt (n₂ : ℝ)) := by
    refine hℓ_33.trans ?_
    rw [show (1 / 5 : ℝ) * (ε / Real.sqrt (n₂ : ℝ)) = ε / (5 * Real.sqrt (n₂ : ℝ)) by ring,
      div_le_div_iff₀ (mul_pos hn₁_rpos (Real.sqrt_pos.mpr hn₂_rpos))
        (mul_pos (by norm_num) (Real.sqrt_pos.mpr hn₂_rpos))]
    rw [C₁_mean_def] at hn₁_mul
    have h165 : 165 * Real.sqrt lam0 ≤ (n₁ : ℝ) * ε := by nlinarith
    calc 33 * Real.sqrt lam0 * (5 * Real.sqrt (n₂ : ℝ))
      _ = (165 * Real.sqrt lam0) * Real.sqrt (n₂ : ℝ) := by ring
      _ ≤ ((n₁ : ℝ) * ε) * Real.sqrt (n₂ : ℝ) :=
        mul_le_mul_of_nonneg_right h165 (Real.sqrt_nonneg _)
      _ = ε * ((n₁ : ℝ) * Real.sqrt (n₂ : ℝ)) := by ring
  have hsqrt_n₂_ge2 : (2 : ℝ) ≤ Real.sqrt (n₂ : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hn₂_rpos.le]; linarith
  have hℓ_tenth : ‖ℓ‖ ≤ 1 / 10 := by
    refine hℓ_eps.trans ?_
    have hdiv : ε / Real.sqrt (n₂ : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hn₂_rpos) two_pos]; linarith
    linarith
  have h_inner_cent : (1 / 50 : ℝ) * (ε / (n₂ : ℝ)) ≤ 1 / 100 := by
    have hdiv : ε / (n₂ : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hn₂_rpos (by norm_num)]; linarith
    linarith
  let G_good : Set (EuclideanSpace ℝ (Fin d)) :=
    {t | ‖t‖ ≤ 9 / 10 ∧ |⟪t, ℓ⟫| ≤ (1 / 50 : ℝ) * (ε / (n₂ : ℝ))}
  have hG_meas : MeasurableSet G_good := by
    change MeasurableSet
      ({t | ‖t‖ ≤ 9 / 10} ∩ {t | |⟪t, ℓ⟫| ≤ (1 / 50 : ℝ) * (ε / (n₂ : ℝ))})
    exact (measurableSet_le continuous_norm.measurable measurable_const).inter
      (measurableSet_le (continuous_abs.comp (continuous_id.inner continuous_const)).measurable
        measurable_const)
  have _ : IsFiniteMeasure ((firstCoordsLaw n₂ d).map (fun t ↦ t + ℓ)) :=
    Measure.isFiniteMeasure_map _ _
  have hhs_le : hockeyStickDiv (Real.exp (ε / 2)) (firstCoordsLaw n₂ d)
      ((firstCoordsLaw n₂ d).map (fun t ↦ t + ℓ)) ≤ (firstCoordsLaw n₂ d).real G_goodᶜ :=
    hockeyStickDiv_le_of_withDensity_ratio (Real.exp_nonneg _)
      (firstCoordsLaw_eq_withDensity (by omega))
      (map_add_firstCoordsLaw_eq_withDensity (by omega) ℓ) hG_meas
      fun t ht ↦ (priv_anal2_suff_cond hd2 hε0 hε1 hℓ_eps hℓ_tenth ht.1 ht.2
        h_inner_cent).2.2.2.2
  have hGc_sub : G_goodᶜ ⊆
      {t | (81 / 100 : ℝ) < ‖t‖ ^ 2} ∪ {t | (1 / 50 : ℝ) * (ε / (n₂ : ℝ)) < |⟪t, ℓ⟫|} := by
    intro t ht
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
    have hnorm9 : ‖t‖ ≤ 9 / 10 := by
      have hsq : ‖t‖ ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := by linarith [hnot.1]
      exact le_of_sq_le_sq hsq (by norm_num)
    exact ht ⟨hnorm9, hnot.2⟩
  have hprob_Gc : (firstCoordsLaw n₂ d).real G_goodᶜ ≤
      (firstCoordsLaw n₂ d).real {t | (81 / 100 : ℝ) < ‖t‖ ^ 2} +
      (firstCoordsLaw n₂ d).real {t | (1 / 50 : ℝ) * (ε / (n₂ : ℝ)) < |⟪t, ℓ⟫|} :=
    (measureReal_mono hGc_sub).trans (measureReal_union_le _ _)
  have hterm1 : (firstCoordsLaw n₂ d).real {t | (81 / 100 : ℝ) < ‖t‖ ^ 2} ≤ δ / 2 :=
    priv_anal2_norm_tail_le hd0 hd2 hδ0 hlam1 hd_lam hlog2 hlog_bounds.2.2
      (by rwa [C₂_mean_def] at hn₂_ge_C2)
  have hterm2 :
      (firstCoordsLaw n₂ d).real {t | (1 / 50 : ℝ) * (ε / (n₂ : ℝ)) < |⟪t, ℓ⟫|} ≤ δ / 2 :=
    priv_anal2_inner_tail_le hd0 hd2 hδ0 hlog2 hlog_bounds.2.2 hn₁_rpos hn₂_rpos
      hℓ_pos hℓ_33 (by rwa [C₁_mean_def] at hn₁_mul)
  exact hhs_le.trans (hprob_Gc.trans (add_halves δ ▸ add_le_add hterm1 hterm2))

/-- **Proposition 4.21**: mean-perturbation Hockey-Stick divergence
bound $D_{e^{\varepsilon/2}}(\widehat{\mu} + \sqrt{(1 - 1/n_1) n_2}\, W z \,\Vert\,
\widehat{\mu}' + \sqrt{(1 - 1/n_1) n_2}\, W z) \le \delta$ under `SamplerCondition lam0 k R X`,
`SamplerCondition lam0 k R X'`, and $|R| > 6 k$. -/
theorem priv_anal2 {n₁ n₂ d k : ℕ} (hk : 1 ≤ k) {R : Finset (Fin n₁)}
    (hR : 6 * k < R.card) {ε δ lam0 : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδε : δ ≤ ε / 10)
    (hlam0 : max 1 (d : ℝ) ≤ lam0)
    (hn₁_ptr : 32 * Real.exp 2 * (k : ℝ) ≤ (n₁ : ℝ))
    (hn₂_ptr : 16 * Real.exp 2 * lam0 * (k : ℝ) ≤ (n₂ : ℝ))
    (hn₁_priv : C₁_mean * (Real.sqrt lam0 * Real.log (1 / δ) / ε) ≤ (n₁ : ℝ))
    (hn₂_priv : C₂_mean * (lam0 * Real.log (1 / δ) / ε) ≤ (n₂ : ℝ))
    {X X' : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)} (hAdj : AdjacentDatasets X X')
    (hΨ : SamplerCondition lam0 k R X) (hΨ' : SamplerCondition lam0 k R X') :
    hockeyStickDiv (Real.exp (ε / 2))
      (sphericalReleaseMeasure n₁ n₂ d (samplerMeanEst X lam0 k R)
        (stableCov (covSlice X) lam0 k).1)
      (sphericalReleaseMeasure n₁ n₂ d (samplerMeanEst X' lam0 k R)
        (stableCov (covSlice X) lam0 k).1) ≤ δ :=
  priv_anal2_of_score_lt hk hR hε0 hε1 hδ0 hδε hlam0 hn₁_ptr hn₂_ptr hn₁_priv hn₂_priv hAdj
    hΨ.score₁_lt hΨ'.score₁_lt hΨ.score₂_lt hΨ'.score₂_lt

end MeanShiftPrivacy

/-! ### 5. Section 4.3.4 (Part 1): Combined Release Hockey-Stick Bound (Corollary 4.22) -/

section CombinedReleaseBound

/-- Explicit absolute sample-complexity constant $C_{1,\mathrm{full}} = 2 C_{1,\mathrm{mean}}$ for
Corollary 4.22 (`weak_triangle_ineq_full_ub`). -/
def C₁_full : ℝ := 2 * C₁_mean

/-- Unfolding identity for `C₁_full`. -/
theorem C₁_full_def : C₁_full = 2 * C₁_mean := rfl

/-- Strict positivity of `C₁_full`. -/
theorem C₁_full_pos : 0 < C₁_full := by rw [C₁_full_def]; linarith [C₁_mean_pos]

/-- `1 ≤ C₁_full`. -/
theorem one_le_C₁_full : 1 ≤ C₁_full := by rw [C₁_full_def]; linarith [one_le_C₁_mean]

/-- Explicit absolute sample-complexity constant
$C_{2,\mathrm{full}} = 2 \max(C_{2,\mathrm{mean}}, C_{2,\mathrm{multi}})$ for Corollary 4.22
(`weak_triangle_ineq_full_ub`). -/
def C₂_full : ℝ := 2 * max C₂_mean C₂_multi

/-- Unfolding identity for `C₂_full`. -/
theorem C₂_full_def : C₂_full = 2 * max C₂_mean C₂_multi := rfl

/-- Strict positivity of `C₂_full`. -/
theorem C₂_full_pos : 0 < C₂_full := by
  rw [C₂_full_def]
  exact mul_pos two_pos (C₂_mean_pos.trans_le (le_max_left _ _))

/-- `1 ≤ C₂_full`. -/
theorem one_le_C₂_full : 1 ≤ C₂_full := by
  rw [C₂_full_def]
  have h : 1 ≤ max C₂_mean C₂_multi := one_le_C₂_mean.trans (le_max_left _ _)
  linarith

/-- **Corollary 4.22 (`\label{cor:weak_triangle_ineq_full_ub}`, score-threshold form)**: combined
mean-and-covariance Hockey-Stick divergence bound
$D_{e^\varepsilon}(\widehat{\mu} + \sqrt{(1 - 1/n_1) n_2}\, W z \,\Vert\,
\widehat{\mu}' + \sqrt{(1 - 1/n_1) n_2}\, W' z) \le \delta$ under
$\mathrm{Score}_1, \mathrm{Score}_1', \mathrm{Score}_2, \mathrm{Score}_2' < k$ and $|R| > 6 k$. -/
theorem weak_triangle_ineq_full_ub_of_score_lt {n₁ n₂ d k : ℕ} (hk : 1 ≤ k)
    {R : Finset (Fin n₁)} (hR : 6 * k < R.card) {ε δ lam0 : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδε : δ ≤ ε / 10)
    (hlam0 : max 1 (d : ℝ) ≤ lam0)
    (hn₁_ptr : 32 * Real.exp 2 * (k : ℝ) ≤ (n₁ : ℝ))
    (hn₂_ptr : 16 * Real.exp 2 * lam0 * (k : ℝ) ≤ (n₂ : ℝ))
    (hn₁_priv : C₁_full * (Real.sqrt lam0 * Real.log (1 / δ) / ε) ≤ (n₁ : ℝ))
    (hn₂_priv : C₂_full * (lam0 * Real.log (1 / δ) / ε) ≤ (n₂ : ℝ))
    {X X' : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)} (hAdj : AdjacentDatasets X X')
    (hscore₁ : (stableCov (covSlice X) lam0 k).2 < k)
    (hscore₁' : (stableCov (covSlice X') lam0 k).2 < k)
    (hscore₂ :
      (stableMean (meanSlice X) (stableCovEst (stableCov (covSlice X) lam0 k).1) lam0 k R).2 < k)
    (hscore₂' :
      (stableMean (meanSlice X') (stableCovEst (stableCov (covSlice X') lam0 k).1) lam0 k R).2 <
        k) :
    hockeyStickDiv (Real.exp ε)
      (sphericalReleaseMeasure n₁ n₂ d (samplerMeanEst X lam0 k R)
        (stableCov (covSlice X) lam0 k).1)
      (sphericalReleaseMeasure n₁ n₂ d (samplerMeanEst X' lam0 k R)
        (stableCov (covSlice X') lam0 k).1) ≤ δ := by
  let W := (stableCov (covSlice X) lam0 k).1
  let W' := (stableCov (covSlice X') lam0 k).1
  have hlam1 : 1 ≤ lam0 := (le_max_left 1 (d : ℝ)).trans hlam0
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hexp2_ge3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hn₁_2 : 2 ≤ n₁ := by
    have h32 : (96 : ℝ) ≤ 32 * Real.exp 2 * (k : ℝ) := by
      calc (96 : ℝ) = 32 * 3 * 1 := by norm_num
        _ ≤ 32 * Real.exp 2 * (k : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp2_ge3 (by norm_num)) hk1 zero_le_one
            (by positivity)
    exact_mod_cast (by linarith : (2 : ℝ) ≤ (n₁ : ℝ))
  obtain ⟨_, _, hlog_4δ⟩ := log_one_div_bounds_of_le_tenth hδ0 (by linarith)
  have hlog_q : Real.log (1 / (δ / 4)) ≤ 2 * Real.log (1 / δ) := by
    rwa [show 1 / (δ / 4) = 4 / δ by ring]
  have hn₁_q : C₁_mean * (Real.sqrt lam0 * Real.log (1 / (δ / 4)) / ε) ≤ (n₁ : ℝ) := by
    calc C₁_mean * (Real.sqrt lam0 * Real.log (1 / (δ / 4)) / ε)
      _ ≤ C₁_mean * (Real.sqrt lam0 * (2 * Real.log (1 / δ)) / ε) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog_q (Real.sqrt_nonneg _)) hε0.le)
          C₁_mean_pos.le
      _ = C₁_full * (Real.sqrt lam0 * Real.log (1 / δ) / ε) := by rw [C₁_full_def]; ring
      _ ≤ (n₁ : ℝ) := hn₁_priv
  have hn₂_mean_q : C₂_mean * (lam0 * Real.log (1 / (δ / 4)) / ε) ≤ (n₂ : ℝ) := by
    have hc : 2 * C₂_mean ≤ C₂_full := by
      rw [C₂_full_def]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two
    calc C₂_mean * (lam0 * Real.log (1 / (δ / 4)) / ε)
      _ ≤ C₂_mean * (lam0 * (2 * Real.log (1 / δ)) / ε) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog_q (by linarith)) hε0.le)
          C₂_mean_pos.le
      _ = (2 * C₂_mean) * (lam0 * Real.log (1 / δ) / ε) := by ring
      _ ≤ C₂_full * (lam0 * Real.log (1 / δ) / ε) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ (n₂ : ℝ) := hn₂_priv
  have hn₂_multi_q : C₂_multi * (lam0 * Real.log (1 / (δ / 4)) / ε) ≤ (n₂ : ℝ) := by
    have hc : 2 * C₂_multi ≤ C₂_full := by
      rw [C₂_full_def]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two
    calc C₂_multi * (lam0 * Real.log (1 / (δ / 4)) / ε)
      _ ≤ C₂_multi * (lam0 * (2 * Real.log (1 / δ)) / ε) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog_q (by linarith)) hε0.le)
          C₂_multi_pos.le
      _ = (2 * C₂_multi) * (lam0 * Real.log (1 / δ) / ε) := by ring
      _ ≤ C₂_full * (lam0 * Real.log (1 / δ) / ε) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ (n₂ : ℝ) := hn₂_priv
  let P := sphericalReleaseMeasure n₁ n₂ d (samplerMeanEst X lam0 k R) W
  let R_mid := sphericalReleaseMeasure n₁ n₂ d (samplerMeanEst X' lam0 k R) W
  let Q := sphericalReleaseMeasure n₁ n₂ d (samplerMeanEst X' lam0 k R) W'
  have _ : IsFiniteMeasure P := by dsimp [P]; rw [sphericalReleaseMeasure_def]; infer_instance
  have _ : IsFiniteMeasure R_mid := by
    dsimp [R_mid]; rw [sphericalReleaseMeasure_def]; infer_instance
  have _ : IsFiniteMeasure Q := by dsimp [Q]; rw [sphericalReleaseMeasure_def]; infer_instance
  have htri := hockeyStickDiv_exp_le_two_mul_add hε1 P R_mid Q
  have h1 := priv_anal2_of_score_lt hk hR hε0 hε1 (by linarith : 0 < δ / 4) (by linarith)
    hlam0 hn₁_ptr hn₂_ptr hn₁_q hn₂_mean_q hAdj hscore₁ hscore₁' hscore₂ hscore₂'
  have h2 := priv_anal_multi1 hn₁_2 hk hε0 hε1 (by linarith : 0 < δ / 4) (by linarith)
    hlam0 hn₂_ptr hn₂_multi_q hAdj hscore₁ hscore₁' (samplerMeanEst X' lam0 k R)
  dsimp only [P, R_mid, Q, W, W'] at htri h1 h2 ⊢
  linarith

/-- **Corollary 4.22**: combined mean-and-covariance
Hockey-Stick divergence bound
$D_{e^\varepsilon}(\widehat{\mu} + \sqrt{(1 - 1/n_1) n_2}\, W z \,\Vert\,
\widehat{\mu}' + \sqrt{(1 - 1/n_1) n_2}\, W' z) \le \delta$ under
`SamplerCondition lam0 k R X`, `SamplerCondition lam0 k R X'`, and $|R| > 6 k$. -/
theorem weak_triangle_ineq_full_ub {n₁ n₂ d k : ℕ} (hk : 1 ≤ k)
    {R : Finset (Fin n₁)} (hR : 6 * k < R.card) {ε δ lam0 : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδε : δ ≤ ε / 10)
    (hlam0 : max 1 (d : ℝ) ≤ lam0)
    (hn₁_ptr : 32 * Real.exp 2 * (k : ℝ) ≤ (n₁ : ℝ))
    (hn₂_ptr : 16 * Real.exp 2 * lam0 * (k : ℝ) ≤ (n₂ : ℝ))
    (hn₁_priv : C₁_full * (Real.sqrt lam0 * Real.log (1 / δ) / ε) ≤ (n₁ : ℝ))
    (hn₂_priv : C₂_full * (lam0 * Real.log (1 / δ) / ε) ≤ (n₂ : ℝ))
    {X X' : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)} (hAdj : AdjacentDatasets X X')
    (hΨ : SamplerCondition lam0 k R X) (hΨ' : SamplerCondition lam0 k R X') :
    hockeyStickDiv (Real.exp ε)
      (sphericalReleaseMeasure n₁ n₂ d (samplerMeanEst X lam0 k R)
        (stableCov (covSlice X) lam0 k).1)
      (sphericalReleaseMeasure n₁ n₂ d (samplerMeanEst X' lam0 k R)
        (stableCov (covSlice X') lam0 k).1) ≤ δ :=
  weak_triangle_ineq_full_ub_of_score_lt hk hR hε0 hε1 hδ0 hδε hlam0 hn₁_ptr hn₂_ptr
    hn₁_priv hn₂_priv hAdj hΨ.score₁_lt hΨ'.score₁_lt hΨ.score₂_lt hΨ'.score₂_lt

end CombinedReleaseBound

end Papers.arxiv_2503_01766
end

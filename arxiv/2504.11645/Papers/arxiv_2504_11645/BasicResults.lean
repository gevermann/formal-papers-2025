module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Zhu, Aritra Mitra, Robert W. Heath,
   "Achieving Tighter Finite-Time Rates for Heterogeneous Federated Stochastic Approximation
   under Markovian Sampling", arXiv:2504.11645 (v1), https://arxiv.org/abs/2504.11645v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_11645.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Basic Euclidean Bounds, Operator Smoothness, Client-Drift Control, and Initial-Phase Growth

Appendix A preliminary inequalities, Lipschitz and linear-growth transfer to the local and average
true operators, Corollary 2, deterministic client-drift Lemma 1, and deterministic initial-phase
iterate growth for Feng Zhu, Robert W. Heath Jr., and Aritra Mitra, *"Achieving Tighter
Finite-Time Rates for Heterogeneous Federated Stochastic Approximation under Markovian Sampling"*,
`arXiv:2504.11645v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_11645`:
  * `norm_sum_sq_le_card_mul_sum_norm_sq`, `norm_sum_le_sum_norm`, `inner_le_young`,
    `norm_add_sq_le_two_mul_add_sq`, `norm_add_three_sq_le`: Appendix A vector inequalities.
  * `norm_localTrueOp_sub_le`, `norm_localTrueOp_le`, `norm_avgTrueOp_sub_le`: smoothness and
    linear growth of $\bar G_i$ and $\bar G$.
  * `norm_noisy_le`, `norm_localTrueOp_le_of_root`, `norm_noisy_sub_localTrueOp_le`, `corr_diff`,
    `norm_noisyGlobalOp_le`: Corollary 2.
  * `driftLinearConst`, `driftConst`, `norm_fedhsaLocal_sub_fedhsaGlobal_le`, `lem_drift`,
    `exists_universal_lem_drift`: Lemma 1.
  * `norm_fedhsaGlobal_succ_sub_root_le`, `norm_fedhsaGlobal_le_of_step_bound`,
    `fedhsaMSE_le_of_step_bound`: initial-phase deterministic growth bounds.

## Source correspondence

`arxiv_v1.tex`:
* Appendix A basic inequalities, `\label{eqn::cs}` (L766–780):
  `norm_sum_sq_le_card_mul_sum_norm_sq`, `norm_sum_le_sum_norm`, `inner_le_young`.
* Corollary 2, `\label{corr:diff}` (L850–870): `corr_diff`, `norm_noisy_sub_localTrueOp_le`,
  `norm_noisy_le`, `norm_localTrueOp_le_of_root`.
* Lemma 1, `\label{eqn::drift_last}` (L873–902): `lem_drift`,
  `norm_fedhsaLocal_sub_fedhsaGlobal_le`, `exists_universal_lem_drift`.
* Initial-phase growth, `\label{eqn::thm4_last}` (L1490–1508):
  `norm_fedhsaGlobal_succ_sub_root_le`, `norm_fedhsaGlobal_le_of_step_bound`,
  `fedhsaMSE_le_of_step_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_11645

open scoped BigOperators Matrix NNReal ENNReal Topology InnerProductSpace
open Filter Finset MeasureTheory ProbabilityTheory

/-! ### 1. Appendix A Euclidean vector inequalities (L766–780) -/

section VectorInequalities

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, a i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hbs ih =>
    rw [sum_insert hbs, sum_insert hbs, card_insert_of_notMem hbs, Nat.cast_add, Nat.cast_one]
    have h0 : 0 ≤ ∑ i ∈ s, (a b - a i) ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
    have hexp :
        ∑ i ∈ s, (a b - a i) ^ 2 =
          (s.card : ℝ) * a b ^ 2 - 2 * a b * (∑ i ∈ s, a i) + ∑ i ∈ s, a i ^ 2 := by
      calc ∑ i ∈ s, (a b - a i) ^ 2
          = ∑ i ∈ s, ((a b ^ 2 - (2 * a b) * a i) + a i ^ 2) :=
            sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i ∈ s, (a b ^ 2 - (2 * a b) * a i) + ∑ i ∈ s, a i ^ 2 := sum_add_distrib
        _ = (∑ _i ∈ s, a b ^ 2) - (∑ i ∈ s, (2 * a b) * a i) + ∑ i ∈ s, a i ^ 2 := by
            rw [sum_sub_distrib]
        _ = (s.card : ℝ) * a b ^ 2 - 2 * a b * (∑ i ∈ s, a i) + ∑ i ∈ s, a i ^ 2 := by
            rw [sum_const, nsmul_eq_mul, ← mul_sum]
    nlinarith

private lemma mul_geom_sum_add_one (r : ℝ) (k : ℕ) :
    r * (∑ j ∈ range k, r ^ j) + 1 = ∑ j ∈ range (k + 1), r ^ j := by
  rw [mul_sum, sum_range_succ' (fun j ↦ r ^ j) k, pow_zero]
  congr 1
  exact sum_congr rfl fun j _ ↦ (pow_succ' r j).symm

/-- Jensen squared-norm inequality for a finite sum of vectors in $\mathbb{R}^d$ (L766–769):
$\|\sum_{i \in s} x_i\|_2^2 \le |s| \sum_{i \in s} \|x_i\|_2^2$. -/
theorem norm_sum_sq_le_card_mul_sum_norm_sq {d : ℕ} {ι : Type*} (s : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    ‖∑ i ∈ s, x i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖x i‖ ^ 2 := by
  have htri : ‖∑ i ∈ s, x i‖ ≤ ∑ i ∈ s, ‖x i‖ := norm_sum_le s x
  have hsq : ‖∑ i ∈ s, x i‖ ^ 2 ≤ (∑ i ∈ s, ‖x i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  exact hsq.trans (sq_sum_le_card_mul_sum_sq s fun i ↦ ‖x i‖)

/-- Generalized triangle inequality for a finite sum of vectors in $\mathbb{R}^d$ (L770–773):
$\|\sum_{i \in s} x_i\|_2 \le \sum_{i \in s} \|x_i\|_2$. -/
theorem norm_sum_le_sum_norm {d : ℕ} {ι : Type*} (s : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    ‖∑ i ∈ s, x i‖ ≤ ∑ i ∈ s, ‖x i‖ :=
  norm_sum_le s x

/-- Weighted Cauchy–Schwarz / Young inner-product inequality (`\label{eqn::cs}`, L774–779):
for all $x, y \in \mathbb{R}^d$ and $\xi > 0$,
$\langle x, y \rangle \le \frac{\xi}{2} \|x\|_2^2 + \frac{1}{2\xi} \|y\|_2^2$. -/
theorem inner_le_young {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) {ξ : ℝ} (hξ : 0 < ξ) :
    ⟪x, y⟫_ℝ ≤ (ξ / 2) * ‖x‖ ^ 2 + (1 / (2 * ξ)) * ‖y‖ ^ 2 := by
  have hcs : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  have hsq : 0 ≤ (1 / (2 * ξ)) * (ξ * ‖x‖ - ‖y‖) ^ 2 := by positivity
  have hid : (ξ / 2) * ‖x‖ ^ 2 + (1 / (2 * ξ)) * ‖y‖ ^ 2 - ‖x‖ * ‖y‖ =
      (1 / (2 * ξ)) * (ξ * ‖x‖ - ‖y‖) ^ 2 := by
    field_simp [hξ.ne']
    ring
  linarith

/-- Binary squared-norm inequality $\|x + y\|_2^2 \le 2 \|x\|_2^2 + 2 \|y\|_2^2$. -/
theorem norm_add_sq_le_two_mul_add_sq {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have htri : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
  have hsq : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : 0 ≤ (‖x‖ - ‖y‖) ^ 2 := sq_nonneg _
  nlinarith

/-- Ternary squared-norm inequality
$\|x + y + z\|_2^2 \le 3 \|x\|_2^2 + 3 \|y\|_2^2 + 3 \|z\|_2^2$. -/
theorem norm_add_three_sq_le {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    ‖x + y + z‖ ^ 2 ≤ 3 * ‖x‖ ^ 2 + 3 * ‖y‖ ^ 2 + 3 * ‖z‖ ^ 2 := by
  have htri : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by
    linarith [norm_add_le (x + y) z, norm_add_le x y]
  have hsq : ‖x + y + z‖ ^ 2 ≤ (‖x‖ + ‖y‖ + ‖z‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hd1 : 0 ≤ (‖x‖ - ‖y‖) ^ 2 := sq_nonneg _
  have hd2 : 0 ≤ (‖y‖ - ‖z‖) ^ 2 := sq_nonneg _
  have hd3 : 0 ≤ (‖z‖ - ‖x‖) ^ 2 := sq_nonneg _
  nlinarith

end VectorInequalities

/-! ### 2. Smoothness and linear growth of $\bar G_i$, $\bar G$, and Corollary 2 (L850–870) -/

section SmoothnessAndCorollary2

variable {d M : ℕ} {S : Type*} [Fintype S]

/-- Under Assumption 1 and a stationary probability distribution $\mu_i$, $\bar G_i$ is
$L$-Lipschitz: $\|\bar G_i(\theta_1) - \bar G_i(\theta_2)\|_2 \le L \|\theta_1 - \theta_2\|_2$. -/
theorem norm_localTrueOp_sub_le
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    {μ_dist : Fin M → S → ℝ} {i : Fin M} (hμ : IsProbDist (μ_dist i))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    ‖localTrueOp G μ_dist i θ₁ - localTrueOp G μ_dist i θ₂‖ ≤ L * ‖θ₁ - θ₂‖ := by
  rw [localTrueOp_apply, localTrueOp_apply, ← sum_sub_distrib]
  calc ‖∑ s : S, (μ_dist i s • G i θ₁ s - μ_dist i s • G i θ₂ s)‖
      ≤ ∑ s : S, ‖μ_dist i s • (G i θ₁ s - G i θ₂ s)‖ := by
        simpa [smul_sub] using norm_sum_le univ fun s ↦ μ_dist i s • (G i θ₁ s - G i θ₂ s)
    _ = ∑ s : S, μ_dist i s * ‖G i θ₁ s - G i θ₂ s‖ := by
        refine sum_congr rfl fun s _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hμ.nonneg s)]
    _ ≤ ∑ s : S, μ_dist i s * (L * ‖θ₁ - θ₂‖) :=
        sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hG.lipschitz i s θ₁ θ₂) (hμ.nonneg s)
    _ = (∑ s : S, μ_dist i s) * (L * ‖θ₁ - θ₂‖) := (sum_mul _ _ _).symm
    _ = L * ‖θ₁ - θ₂‖ := by rw [hμ.sum_eq_one, one_mul]

/-- Under Assumption 1 and a stationary probability distribution $\mu_i$, $\bar G_i$ satisfies the
linear growth bound $\|\bar G_i(\theta)\|_2 \le L(\|\theta\|_2 + \sigma_i)$. -/
theorem norm_localTrueOp_le
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    {μ_dist : Fin M → S → ℝ} {i : Fin M} (hμ : IsProbDist (μ_dist i))
    (θ : EuclideanSpace ℝ (Fin d)) :
    ‖localTrueOp G μ_dist i θ‖ ≤ L * (‖θ‖ + σ_vec i) := by
  rw [localTrueOp_apply]
  calc ‖∑ s : S, μ_dist i s • G i θ s‖
      ≤ ∑ s : S, ‖μ_dist i s • G i θ s‖ := norm_sum_le univ _
    _ = ∑ s : S, μ_dist i s * ‖G i θ s‖ := by
        refine sum_congr rfl fun s _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hμ.nonneg s)]
    _ ≤ ∑ s : S, μ_dist i s * (L * (‖θ‖ + σ_vec i)) :=
        sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hG.growth i s θ) (hμ.nonneg s)
    _ = (∑ s : S, μ_dist i s) * (L * (‖θ‖ + σ_vec i)) := (sum_mul _ _ _).symm
    _ = L * (‖θ‖ + σ_vec i) := by rw [hμ.sum_eq_one, one_mul]

/-- Under Assumption 1 and stationary distributions $\{\mu_i\}_{i \in [M]}$, the global average
operator $\bar G$ is $L$-Lipschitz:
$\|\bar G(\theta_1) - \bar G(\theta_2)\|_2 \le L \|\theta_1 - \theta_2\|_2$. -/
theorem norm_avgTrueOp_sub_le (hM : 0 < M)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    {μ_dist : Fin M → S → ℝ} (hμ : ∀ i : Fin M, IsProbDist (μ_dist i))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    ‖avgTrueOp G μ_dist θ₁ - avgTrueOp G μ_dist θ₂‖ ≤ L * ‖θ₁ - θ₂‖ := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [avgTrueOp_apply, avgTrueOp_apply, ← smul_sub, ← sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  calc (1 / (M : ℝ)) * ‖∑ i : Fin M, (localTrueOp G μ_dist i θ₁ - localTrueOp G μ_dist i θ₂)‖
      ≤ (1 / (M : ℝ)) *
          ∑ i : Fin M, ‖localTrueOp G μ_dist i θ₁ - localTrueOp G μ_dist i θ₂‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le univ _) (by positivity)
    _ ≤ (1 / (M : ℝ)) * ∑ _i : Fin M, (L * ‖θ₁ - θ₂‖) :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum fun i _ ↦ norm_localTrueOp_sub_le hG (hμ i) θ₁ θ₂) (by positivity)
    _ = L * ‖θ₁ - θ₂‖ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hM_pos.ne']

omit [Fintype S] in
/-- Second bound of Corollary 2 (`\label{corr:diff}`, L855):
$\|G_i(\theta, o)\|_2 \le 2 L (\|\theta - \theta^\star\|_2 + \sigma)$. -/
theorem norm_noisy_le (hM : 0 < M)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    (θ_star θ : EuclideanSpace ℝ (Fin d)) (i : Fin M) (o : S) :
    ‖G i θ o‖ ≤ 2 * L * (‖θ - θ_star‖ + noiseParam hM σ_vec θ_star) := by
  have hL : 0 ≤ L := by linarith [hG.one_le_L]
  have htri : ‖θ‖ ≤ ‖θ - θ_star‖ + ‖θ_star‖ := by
    simpa [sub_add_cancel] using norm_add_le (θ - θ_star) θ_star
  have hσi : σ_vec i ≤ noiseParam hM σ_vec θ_star := sigma_le_noiseParam hM σ_vec θ_star i
  have hθstar : ‖θ_star‖ ≤ noiseParam hM σ_vec θ_star := norm_root_le_noiseParam hM σ_vec θ_star
  have hnn : 0 ≤ ‖θ - θ_star‖ := norm_nonneg _
  calc ‖G i θ o‖
      ≤ L * (‖θ‖ + σ_vec i) := hG.growth i o θ
    _ ≤ L * (‖θ - θ_star‖ + 2 * noiseParam hM σ_vec θ_star) := by nlinarith
    _ ≤ 2 * L * (‖θ - θ_star‖ + noiseParam hM σ_vec θ_star) := by nlinarith

/-- Third bound of Corollary 2 (`\label{corr:diff}`, L856):
$\|\bar G_i(\theta)\|_2 \le 2 L (\|\theta - \theta^\star\|_2 + \sigma)$. -/
theorem norm_localTrueOp_le_of_root (hM : 0 < M)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    {μ_dist : Fin M → S → ℝ} {i : Fin M} (hμ : IsProbDist (μ_dist i))
    (θ_star θ : EuclideanSpace ℝ (Fin d)) :
    ‖localTrueOp G μ_dist i θ‖ ≤ 2 * L * (‖θ - θ_star‖ + noiseParam hM σ_vec θ_star) := by
  have hL : 0 ≤ L := by linarith [hG.one_le_L]
  have htri : ‖θ‖ ≤ ‖θ - θ_star‖ + ‖θ_star‖ := by
    simpa [sub_add_cancel] using norm_add_le (θ - θ_star) θ_star
  have hσi : σ_vec i ≤ noiseParam hM σ_vec θ_star := sigma_le_noiseParam hM σ_vec θ_star i
  have hθstar : ‖θ_star‖ ≤ noiseParam hM σ_vec θ_star := norm_root_le_noiseParam hM σ_vec θ_star
  have hnn : 0 ≤ ‖θ - θ_star‖ := norm_nonneg _
  calc ‖localTrueOp G μ_dist i θ‖
      ≤ L * (‖θ‖ + σ_vec i) := norm_localTrueOp_le hG hμ θ
    _ ≤ L * (‖θ - θ_star‖ + 2 * noiseParam hM σ_vec θ_star) := by nlinarith
    _ ≤ 2 * L * (‖θ - θ_star‖ + noiseParam hM σ_vec θ_star) := by nlinarith

/-- First bound of Corollary 2 (`\label{corr:diff}`, L854, L861–868):
$\|G_i(\theta, o) - \bar G_i(\theta)\|_2 \le 4 L (\|\theta - \theta^\star\|_2 + \sigma)$. -/
theorem norm_noisy_sub_localTrueOp_le (hM : 0 < M)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    {μ_dist : Fin M → S → ℝ} {i : Fin M} (hμ : IsProbDist (μ_dist i))
    (θ_star θ : EuclideanSpace ℝ (Fin d)) (o : S) :
    ‖G i θ o - localTrueOp G μ_dist i θ‖ ≤
      4 * L * (‖θ - θ_star‖ + noiseParam hM σ_vec θ_star) := by
  have h1 := norm_noisy_le hM hG θ_star θ i o
  have h2 := norm_localTrueOp_le_of_root hM hG hμ θ_star θ
  have htri : ‖G i θ o - localTrueOp G μ_dist i θ‖ ≤ ‖G i θ o‖ + ‖localTrueOp G μ_dist i θ‖ :=
    norm_sub_le _ _
  linarith

/-- Corollary 2 (`\label{corr:diff}`, L850–859): under Assumption 1, for every agent $i \in [M]$,
parameter $\theta \in \mathbb{R}^d$, and observation $o \in \mathcal{S}$,
$\|G_i(\theta, o) - \bar G_i(\theta)\|_2 \le 4 L (\|\theta - \theta^\star\|_2 + \sigma)$,
$\|G_i(\theta, o)\|_2 \le 2 L (\|\theta - \theta^\star\|_2 + \sigma)$, and
$\|\bar G_i(\theta)\|_2 \le 2 L (\|\theta - \theta^\star\|_2 + \sigma)$. -/
theorem corr_diff (hM : 0 < M)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    {μ_dist : Fin M → S → ℝ} (hμ : ∀ i : Fin M, IsProbDist (μ_dist i))
    (θ_star θ : EuclideanSpace ℝ (Fin d)) (o : S) (i : Fin M) :
    ‖G i θ o - localTrueOp G μ_dist i θ‖ ≤
        4 * L * (‖θ - θ_star‖ + noiseParam hM σ_vec θ_star) ∧
      ‖G i θ o‖ ≤ 2 * L * (‖θ - θ_star‖ + noiseParam hM σ_vec θ_star) ∧
      ‖localTrueOp G μ_dist i θ‖ ≤ 2 * L * (‖θ - θ_star‖ + noiseParam hM σ_vec θ_star) :=
  ⟨norm_noisy_sub_localTrueOp_le hM hG (hμ i) θ_star θ o,
    norm_noisy_le hM hG θ_star θ i o,
    norm_localTrueOp_le_of_root hM hG (hμ i) θ_star θ⟩

omit [Fintype S] in
/-- Linear growth bound on the broadcast noisy global operator $G(\bar\theta^{(t)})$ around
$\theta^\star$: $\|G(\theta)\|_2 \le 2 L (\|\theta - \theta^\star\|_2 + \sigma)$. -/
theorem norm_noisyGlobalOp_le {Ω : Type*} (hM : 0 < M)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    (o : Fin M → ℕ → Ω → S) (H : ℕ) (θ_star θ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    ‖noisyGlobalOp G o H θ t ω‖ ≤ 2 * L * (‖θ - θ_star‖ + noiseParam hM σ_vec θ_star) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [noisyGlobalOp_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (1 / (M : ℝ)) * ‖∑ i : Fin M, G i θ (o i (t * H) ω)‖
      ≤ (1 / (M : ℝ)) * ∑ i : Fin M, ‖G i θ (o i (t * H) ω)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le univ _) (by positivity)
    _ ≤ (1 / (M : ℝ)) * ∑ _i : Fin M, (2 * L * (‖θ - θ_star‖ + noiseParam hM σ_vec θ_star)) :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum fun i _ ↦ norm_noisy_le hM hG θ_star θ i (o i (t * H) ω)) (by positivity)
    _ = 2 * L * (‖θ - θ_star‖ + noiseParam hM σ_vec θ_star) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hM_pos.ne']

end SmoothnessAndCorollary2

/-! ### 3. Deterministic client-drift bound (Lemma 1, L873–902) -/

section ClientDrift

/-- Universal linear client-drift constant $6 e$ in Eq. (16) (`\label{eqn::drift_last}`, L898). -/
noncomputable def driftLinearConst : ℝ := 6 * Real.exp 1

/-- Universal squared client-drift constant $72 e^2$ in Lemma 1 (`\label{lem::drift}`, L876). -/
noncomputable def driftConst : ℝ := 2 * driftLinearConst ^ 2

theorem one_le_driftLinearConst : 1 ≤ driftLinearConst := by
  rw [driftLinearConst]
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  linarith

theorem one_le_driftConst : 1 ≤ driftConst := by
  rw [driftConst]
  nlinarith [one_le_driftLinearConst]

/-- Linear-norm client-drift bound (`\label{eqn::drift_last}`, L884–898): if
$0 \le \eta \le \frac{1}{L H}$, then for every $\ell \le H$,
$\|\theta_{i, \ell}^{(t)} - \bar\theta^{(t)}\|_2 \le
6 e \, \eta L H (\|\bar\theta^{(t)} - \theta^\star\|_2 + \sigma)$. -/
theorem norm_fedhsaLocal_sub_fedhsaGlobal_le {d M H : ℕ} {S Ω : Type*}
    (hM : 0 < M) (hH : 0 < H)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    (o : Fin M → ℕ → Ω → S) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / (L * (H : ℝ)))
    (α_g : ℝ) (θ₀ θ_star : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin M) {ℓ : ℕ} (hℓ : ℓ ≤ H) (ω : Ω) :
    ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω - fedhsaGlobal G o H η α_g θ₀ t ω‖ ≤
      driftLinearConst * (η * L * (H : ℝ)) *
        (‖fedhsaGlobal G o H η α_g θ₀ t ω - θ_star‖ + noiseParam hM σ_vec θ_star) := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hG.one_le_L
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  set θ_t := fedhsaGlobal G o H η α_g θ₀ t ω
  set σ := noiseParam hM σ_vec θ_star
  set B := 6 * η * L * (‖θ_t - θ_star‖ + σ)
  have hB_nn : 0 ≤ B := by
    have hσ : 0 ≤ σ := zero_le_one.trans (one_le_noiseParam hM σ_vec θ_star)
    have hnorm : 0 ≤ ‖θ_t - θ_star‖ := norm_nonneg _
    positivity
  have hstep : ∀ k : ℕ,
      ‖fedhsaLocal G o H η α_g θ₀ t i k ω - θ_t‖ ≤
        (∑ j ∈ range k, (1 + η * L) ^ j) * B := by
    intro k
    induction k with
    | zero => simp [θ_t]
    | succ k ih =>
      set θ_k := fedhsaLocal G o H η α_g θ₀ t i k ω
      have hdecomp :
          fedhsaLocal G o H η α_g θ₀ t i (k + 1) ω - θ_t =
            (θ_k - θ_t) +
              η • (G i θ_k (o i (t * H + k) ω) - G i θ_t (o i (t * H + k) ω)) +
              (η • noisyGlobalOp G o H θ_t t ω +
                η • G i θ_t (o i (t * H + k) ω) -
                η • G i θ_t (o i (t * H) ω)) := by
        rw [fedhsaLocal_succ]
        module
      have htri1 :
          ‖fedhsaLocal G o H η α_g θ₀ t i (k + 1) ω - θ_t‖ ≤
            ‖θ_k - θ_t‖ +
              ‖η • (G i θ_k (o i (t * H + k) ω) - G i θ_t (o i (t * H + k) ω))‖ +
              (‖η • noisyGlobalOp G o H θ_t t ω‖ +
                ‖η • G i θ_t (o i (t * H + k) ω)‖ +
                ‖η • G i θ_t (o i (t * H) ω)‖) := by
        rw [hdecomp]
        have ha := norm_add_le
          ((θ_k - θ_t) + η • (G i θ_k (o i (t * H + k) ω) - G i θ_t (o i (t * H + k) ω)))
          (η • noisyGlobalOp G o H θ_t t ω + η • G i θ_t (o i (t * H + k) ω) -
            η • G i θ_t (o i (t * H) ω))
        have hb := norm_add_le (θ_k - θ_t)
          (η • (G i θ_k (o i (t * H + k) ω) - G i θ_t (o i (t * H + k) ω)))
        have hc := norm_sub_le
          (η • noisyGlobalOp G o H θ_t t ω + η • G i θ_t (o i (t * H + k) ω))
          (η • G i θ_t (o i (t * H) ω))
        have hd := norm_add_le (η • noisyGlobalOp G o H θ_t t ω)
          (η • G i θ_t (o i (t * H + k) ω))
        linarith
      have hlip :
          ‖η • (G i θ_k (o i (t * H + k) ω) - G i θ_t (o i (t * H + k) ω))‖ ≤
            (η * L) * ‖θ_k - θ_t‖ := by
        rw [norm_smul, Real.norm_of_nonneg hη0, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hG.lipschitz i _ θ_k θ_t) hη0
      have hg1 : ‖η • noisyGlobalOp G o H θ_t t ω‖ ≤ 2 * η * L * (‖θ_t - θ_star‖ + σ) := by
        rw [norm_smul, Real.norm_of_nonneg hη0]
        have := norm_noisyGlobalOp_le hM hG o H θ_star θ_t t ω
        nlinarith
      have hg2 : ‖η • G i θ_t (o i (t * H + k) ω)‖ ≤ 2 * η * L * (‖θ_t - θ_star‖ + σ) := by
        rw [norm_smul, Real.norm_of_nonneg hη0]
        have := norm_noisy_le hM hG θ_star θ_t i (o i (t * H + k) ω)
        nlinarith
      have hg3 : ‖η • G i θ_t (o i (t * H) ω)‖ ≤ 2 * η * L * (‖θ_t - θ_star‖ + σ) := by
        rw [norm_smul, Real.norm_of_nonneg hη0]
        have := norm_noisy_le hM hG θ_star θ_t i (o i (t * H) ω)
        nlinarith
      have hrec :
          ‖fedhsaLocal G o H η α_g θ₀ t i (k + 1) ω - θ_t‖ ≤
            (1 + η * L) * ‖θ_k - θ_t‖ + B := by
        dsimp only [B]
        linarith
      have hmul_ih :
          (1 + η * L) * ‖θ_k - θ_t‖ ≤
            (1 + η * L) * ((∑ j ∈ range k, (1 + η * L) ^ j) * B) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      calc ‖fedhsaLocal G o H η α_g θ₀ t i (k + 1) ω - θ_t‖
          ≤ (1 + η * L) * ((∑ j ∈ range k, (1 + η * L) ^ j) * B) + B := by linarith
        _ = ((1 + η * L) * (∑ j ∈ range k, (1 + η * L) ^ j) + 1) * B := by ring
        _ = (∑ j ∈ range (k + 1), (1 + η * L) ^ j) * B := by
            rw [mul_geom_sum_add_one (1 + η * L) k]
  have hηLH : (H : ℝ) * (η * L) ≤ 1 := by
    have hpos : 0 < L * (H : ℝ) := mul_pos hL0 hH_pos
    have := (le_div_iff₀ hpos).mp hη
    linarith
  have hpow_le : ∀ j ∈ range ℓ, (1 + η * L) ^ j ≤ Real.exp 1 := by
    intro j hj
    have hjH : j ≤ H := (mem_range.mp hj).le.trans hℓ
    have h1 : 1 + η * L ≤ Real.exp (η * L) := by
      linarith [Real.add_one_le_exp (η * L)]
    calc (1 + η * L) ^ j
        ≤ (1 + η * L) ^ H :=
          pow_le_pow_right₀ (by linarith [mul_nonneg hη0 hL0.le]) hjH
      _ ≤ (Real.exp (η * L)) ^ H :=
          pow_le_pow_left₀ (by positivity) h1 H
      _ = Real.exp ((H : ℝ) * (η * L)) := (Real.exp_nat_mul (η * L) H).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hηLH
  have hsum_le : ∑ j ∈ range ℓ, (1 + η * L) ^ j ≤ (H : ℝ) * Real.exp 1 := by
    calc ∑ j ∈ range ℓ, (1 + η * L) ^ j
        ≤ ∑ _j ∈ range ℓ, Real.exp 1 := sum_le_sum hpow_le
      _ = (ℓ : ℝ) * Real.exp 1 := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ (H : ℝ) * Real.exp 1 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hℓ) (Real.exp_pos 1).le
  calc ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω - θ_t‖
      ≤ (∑ j ∈ range ℓ, (1 + η * L) ^ j) * B := hstep ℓ
    _ ≤ ((H : ℝ) * Real.exp 1) * B := mul_le_mul_of_nonneg_right hsum_le hB_nn
    _ = driftLinearConst * (η * L * (H : ℝ)) * (‖θ_t - θ_star‖ + σ) := by
        dsimp only [driftLinearConst, B]
        ring

/-- Lemma 1 (`\label{lem::drift}`, L873–878): under Assumption 1, if $0 \le \eta \le \frac{1}{L H}$,
then deterministically for every round $t$, agent $i \in [M]$, local step $\ell \le H$, and sample
path $\omega$,
$\|\theta_{i, \ell}^{(t)} - \bar\theta^{(t)}\|_2^2 \le C_{\mathrm{drift}} \eta^2 L^2 H^2
(\|\bar\theta^{(t)} - \theta^\star\|_2^2 + \sigma^2)$. -/
theorem lem_drift {d M H : ℕ} {S Ω : Type*}
    (hM : 0 < M) (hH : 0 < H)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    (o : Fin M → ℕ → Ω → S) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / (L * (H : ℝ)))
    (α_g : ℝ) (θ₀ θ_star : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin M) {ℓ : ℕ} (hℓ : ℓ ≤ H) (ω : Ω) :
    ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω - fedhsaGlobal G o H η α_g θ₀ t ω‖ ^ 2 ≤
      driftConst * (η ^ 2 * L ^ 2 * (H : ℝ) ^ 2) *
        (‖fedhsaGlobal G o H η α_g θ₀ t ω - θ_star‖ ^ 2 +
          noiseParam hM σ_vec θ_star ^ 2) := by
  have hlin :=
    norm_fedhsaLocal_sub_fedhsaGlobal_le hM hH hG o hη0 hη α_g θ₀ θ_star t i hℓ ω
  have hsq :
      ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω - fedhsaGlobal G o H η α_g θ₀ t ω‖ ^ 2 ≤
        (driftLinearConst * (η * L * (H : ℝ)) *
          (‖fedhsaGlobal G o H η α_g θ₀ t ω - θ_star‖ + noiseParam hM σ_vec θ_star)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hlin 2
  set a := ‖fedhsaGlobal G o H η α_g θ₀ t ω - θ_star‖
  set b := noiseParam hM σ_vec θ_star
  have hab : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    have : 0 ≤ (a - b) ^ 2 := sq_nonneg _
    nlinarith
  have hcoef : 0 ≤ (driftLinearConst * (η * L * (H : ℝ))) ^ 2 := sq_nonneg _
  calc ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω - fedhsaGlobal G o H η α_g θ₀ t ω‖ ^ 2
      ≤ (driftLinearConst * (η * L * (H : ℝ))) ^ 2 * (a + b) ^ 2 := by
        refine hsq.trans_eq ?_
        ring
    _ ≤ (driftLinearConst * (η * L * (H : ℝ))) ^ 2 * (2 * (a ^ 2 + b ^ 2)) :=
        mul_le_mul_of_nonneg_left hab hcoef
    _ = driftConst * (η ^ 2 * L ^ 2 * (H : ℝ) ^ 2) * (a ^ 2 + b ^ 2) := by
        rw [driftConst]
        ring

/-- Outer-existential universal-constant formulation of Lemma 1. -/
theorem exists_universal_lem_drift :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {d M H : ℕ} {S Ω : Type*} (hM : 0 < M) (_hH : 0 < H)
        {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
        {L : ℝ} {σ_vec : Fin M → ℝ} (_hG : IsSmoothNoisyOp G L σ_vec)
        (o : Fin M → ℕ → Ω → S) {η : ℝ} (_hη0 : 0 ≤ η) (_hη : η ≤ 1 / (L * (H : ℝ)))
        (α_g : ℝ) (θ₀ θ_star : EuclideanSpace ℝ (Fin d))
        (t : ℕ) (i : Fin M) {ℓ : ℕ} (_hℓ : ℓ ≤ H) (ω : Ω),
        ‖fedhsaLocal G o H η α_g θ₀ t i ℓ ω - fedhsaGlobal G o H η α_g θ₀ t ω‖ ^ 2 ≤
          C * (η ^ 2 * L ^ 2 * (H : ℝ) ^ 2) *
            (‖fedhsaGlobal G o H η α_g θ₀ t ω - θ_star‖ ^ 2 +
              noiseParam hM σ_vec θ_star ^ 2) := by
  refine ⟨driftConst, one_le_driftConst, ?_⟩
  intro d M H S Ω hM hH G L σ_vec hG o η hη0 hη α_g θ₀ θ_star t i ℓ hℓ ω
  exact lem_drift hM hH hG o hη0 hη α_g θ₀ θ_star t i hℓ ω

end ClientDrift

/-! ### 4. Deterministic initial-phase growth bounds (`\label{eqn::initial}`, L1490–1508) -/

section InitialPhaseGrowth

/-- One-round deterministic growth bound (`\label{eqn::initial}`, L1490–1498): when $\alpha_g = 1$
and $6 e \, \alpha L \le 1$, for every communication round $t$,
$\|\bar\theta^{(t+1)} - \theta^\star\|_2 \le (1 + 2 \alpha L) \|\bar\theta^{(t)} - \theta^\star\|_2
+ 3 \alpha L \sigma$. -/
theorem norm_fedhsaGlobal_succ_sub_root_le {d M H : ℕ} {S Ω : Type*}
    (hM : 0 < M) (hH : 0 < H)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    (o : Fin M → ℕ → Ω → S) {η : ℝ} (hη0 : 0 ≤ η)
    (hα : driftLinearConst * (effectiveStepSize H η 1 * L) ≤ 1)
    (θ₀ θ_star : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    ‖fedhsaGlobal G o H η 1 θ₀ (t + 1) ω - θ_star‖ ≤
      (1 + 2 * effectiveStepSize H η 1 * L) * ‖fedhsaGlobal G o H η 1 θ₀ t ω - θ_star‖ +
        3 * effectiveStepSize H η 1 * L * noiseParam hM σ_vec θ_star := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hG.one_le_L
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  set α := effectiveStepSize H η 1
  have hα_eq : α = (H : ℝ) * η := by simp [α]
  have hα0 : 0 ≤ α := by rw [hα_eq]; positivity
  have hη_le : η ≤ 1 / (L * (H : ℝ)) := by
    have hpos : 0 < L * (H : ℝ) := mul_pos hL0 hH_pos
    rw [le_div_iff₀ hpos]
    have h1 := one_le_driftLinearConst
    have h2 : 0 ≤ α * L := mul_nonneg hα0 hL0.le
    have h3 : α * L ≤ 1 := by nlinarith
    calc η * (L * (H : ℝ)) = α * L := by rw [hα_eq]; ring
      _ ≤ 1 := h3
  set θ_t := fedhsaGlobal G o H η 1 θ₀ t ω
  set σ := noiseParam hM σ_vec θ_star
  have hσ0 : 0 ≤ σ := zero_le_one.trans (one_le_noiseParam hM σ_vec θ_star)
  have hθstar : ‖θ_star‖ ≤ σ := norm_root_le_noiseParam hM σ_vec θ_star
  have hupd :
      fedhsaGlobal G o H η 1 θ₀ (t + 1) ω - θ_star =
        (θ_t - θ_star) +
          (α / ((M : ℝ) * (H : ℝ))) •
            ∑ i : Fin M, ∑ ℓ ∈ range H,
              G i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) := by
    have := fedhsaGlobal_succ_sub_effective hM hH G o η 1 θ₀ t ω
    calc fedhsaGlobal G o H η 1 θ₀ (t + 1) ω - θ_star
        = (θ_t - θ_star) + (fedhsaGlobal G o H η 1 θ₀ (t + 1) ω - θ_t) := by abel
      _ = _ := by rw [this]
  have hterm : ∀ (i : Fin M) {ℓ : ℕ}, ℓ ∈ range H →
      ‖G i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω) (o i (t * H + ℓ) ω)‖ ≤
        L * (2 * ‖θ_t - θ_star‖ + 3 * σ) := by
    intro i ℓ hℓ
    set θ_loc := fedhsaLocal G o H η 1 θ₀ t i ℓ ω
    have hgrow : ‖G i θ_loc (o i (t * H + ℓ) ω)‖ ≤ L * (‖θ_loc‖ + σ_vec i) :=
      hG.growth i _ θ_loc
    have hσi : σ_vec i ≤ σ := sigma_le_noiseParam hM σ_vec θ_star i
    have htri : ‖θ_loc‖ ≤ ‖θ_loc - θ_t‖ + ‖θ_t - θ_star‖ + ‖θ_star‖ := by
      have h1 : θ_loc = (θ_loc - θ_t) + (θ_t - θ_star) + θ_star := by abel
      calc ‖θ_loc‖ = ‖(θ_loc - θ_t) + (θ_t - θ_star) + θ_star‖ := by rw [← h1]
        _ ≤ ‖(θ_loc - θ_t) + (θ_t - θ_star)‖ + ‖θ_star‖ := norm_add_le _ _
        _ ≤ ‖θ_loc - θ_t‖ + ‖θ_t - θ_star‖ + ‖θ_star‖ := by
            linarith [norm_add_le (θ_loc - θ_t) (θ_t - θ_star)]
    have hdrift :=
      norm_fedhsaLocal_sub_fedhsaGlobal_le hM hH hG o hη0 hη_le 1 θ₀ θ_star t i
        (mem_range.mp hℓ).le ω
    have hdrift' : ‖θ_loc - θ_t‖ ≤ ‖θ_t - θ_star‖ + σ := by
      have heq : driftLinearConst * (η * L * (H : ℝ)) = driftLinearConst * (α * L) := by
        rw [hα_eq]; ring
      rw [heq] at hdrift
      have hsum_nn : 0 ≤ ‖θ_t - θ_star‖ + σ := add_nonneg (norm_nonneg _) hσ0
      calc ‖θ_loc - θ_t‖
          ≤ (driftLinearConst * (α * L)) * (‖θ_t - θ_star‖ + σ) := hdrift
        _ ≤ 1 * (‖θ_t - θ_star‖ + σ) := mul_le_mul_of_nonneg_right hα hsum_nn
        _ = ‖θ_t - θ_star‖ + σ := one_mul _
    nlinarith
  have hsum_bound :
      ‖∑ i : Fin M, ∑ ℓ ∈ range H,
          G i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω) (o i (t * H + ℓ) ω)‖ ≤
        ((M : ℝ) * (H : ℝ)) * (L * (2 * ‖θ_t - θ_star‖ + 3 * σ)) := by
    calc ‖∑ i : Fin M, ∑ ℓ ∈ range H,
            G i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω) (o i (t * H + ℓ) ω)‖
        ≤ ∑ i : Fin M, ‖∑ ℓ ∈ range H,
            G i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω) (o i (t * H + ℓ) ω)‖ :=
          norm_sum_le univ _
      _ ≤ ∑ i : Fin M, ∑ ℓ ∈ range H,
            ‖G i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω) (o i (t * H + ℓ) ω)‖ :=
          sum_le_sum fun i _ ↦ norm_sum_le (range H) _
      _ ≤ ∑ _i : Fin M, ∑ _ℓ ∈ range H, (L * (2 * ‖θ_t - θ_star‖ + 3 * σ)) :=
          sum_le_sum fun i _ ↦ sum_le_sum fun ℓ hℓ ↦ hterm i hℓ
      _ = ((M : ℝ) * (H : ℝ)) * (L * (2 * ‖θ_t - θ_star‖ + 3 * σ)) := by
          simp [mul_assoc]
  rw [hupd]
  calc ‖(θ_t - θ_star) +
          (α / ((M : ℝ) * (H : ℝ))) •
            ∑ i : Fin M, ∑ ℓ ∈ range H,
              G i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω) (o i (t * H + ℓ) ω)‖
      ≤ ‖θ_t - θ_star‖ +
          ‖(α / ((M : ℝ) * (H : ℝ))) •
            ∑ i : Fin M, ∑ ℓ ∈ range H,
              G i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω) (o i (t * H + ℓ) ω)‖ :=
        norm_add_le _ _
    _ = ‖θ_t - θ_star‖ +
          (α / ((M : ℝ) * (H : ℝ))) *
            ‖∑ i : Fin M, ∑ ℓ ∈ range H,
              G i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω) (o i (t * H + ℓ) ω)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    _ ≤ ‖θ_t - θ_star‖ +
          (α / ((M : ℝ) * (H : ℝ))) *
            (((M : ℝ) * (H : ℝ)) * (L * (2 * ‖θ_t - θ_star‖ + 3 * σ))) := by
        gcongr
    _ = (1 + 2 * α * L) * ‖θ_t - θ_star‖ + 3 * α * L * σ := by
        have hMH_ne : (M : ℝ) * (H : ℝ) ≠ 0 := mul_ne_zero hM_pos.ne' hH_pos.ne'
        field_simp [hMH_ne]
        ring

/-- Multi-round deterministic initial-phase bound (`\label{eqn::thm4_last}`, L1503–1508): if
$6 e \, \alpha L \le 1$ and $2 K \alpha L \le 1$, then for every $t \le K$,
$\|\bar\theta^{(t)} - \theta^\star\|_2 \le e \|\bar\theta^{(0)} - \theta^\star\|_2 + 2 e \sigma$. -/
theorem norm_fedhsaGlobal_le_of_step_bound {d M H K : ℕ} {S Ω : Type*}
    (hM : 0 < M) (hH : 0 < H)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    (o : Fin M → ℕ → Ω → S) {η : ℝ} (hη0 : 0 ≤ η)
    (hα_drift : driftLinearConst * (effectiveStepSize H η 1 * L) ≤ 1)
    (hα_K : 2 * (K : ℝ) * (effectiveStepSize H η 1 * L) ≤ 1)
    (θ₀ θ_star : EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : t ≤ K) (ω : Ω) :
    ‖fedhsaGlobal G o H η 1 θ₀ t ω - θ_star‖ ≤
      Real.exp 1 * ‖θ₀ - θ_star‖ + 2 * Real.exp 1 * noiseParam hM σ_vec θ_star := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hG.one_le_L
  set α := effectiveStepSize H η 1
  have hα0 : 0 ≤ α := by
    have : α = (H : ℝ) * η := by simp [α]
    rw [this]; positivity
  set σ := noiseParam hM σ_vec θ_star
  have hσ0 : 0 ≤ σ := zero_le_one.trans (one_le_noiseParam hM σ_vec θ_star)
  have hrec : ∀ m : ℕ,
      ‖fedhsaGlobal G o H η 1 θ₀ m ω - θ_star‖ ≤
        (1 + 2 * α * L) ^ m * ‖θ₀ - θ_star‖ +
          (∑ j ∈ range m, (1 + 2 * α * L) ^ j) * (3 * α * L * σ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := norm_fedhsaGlobal_succ_sub_root_le hM hH hG o hη0 hα_drift θ₀ θ_star m ω
      have hmul :
          (1 + 2 * α * L) * ‖fedhsaGlobal G o H η 1 θ₀ m ω - θ_star‖ ≤
            (1 + 2 * α * L) *
              ((1 + 2 * α * L) ^ m * ‖θ₀ - θ_star‖ +
                (∑ j ∈ range m, (1 + 2 * α * L) ^ j) * (3 * α * L * σ)) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      calc ‖fedhsaGlobal G o H η 1 θ₀ (m + 1) ω - θ_star‖
          ≤ (1 + 2 * α * L) *
              ((1 + 2 * α * L) ^ m * ‖θ₀ - θ_star‖ +
                (∑ j ∈ range m, (1 + 2 * α * L) ^ j) * (3 * α * L * σ)) +
              3 * α * L * σ := by linarith
        _ = (1 + 2 * α * L) ^ (m + 1) * ‖θ₀ - θ_star‖ +
              ((1 + 2 * α * L) * (∑ j ∈ range m, (1 + 2 * α * L) ^ j) + 1) *
                (3 * α * L * σ) := by ring
        _ = (1 + 2 * α * L) ^ (m + 1) * ‖θ₀ - θ_star‖ +
              (∑ j ∈ range (m + 1), (1 + 2 * α * L) ^ j) * (3 * α * L * σ) := by
            rw [mul_geom_sum_add_one (1 + 2 * α * L) m]
  have hpow_le : ∀ j ≤ K, (1 + 2 * α * L) ^ j ≤ Real.exp 1 := by
    intro j hj
    have h1 : 1 + 2 * α * L ≤ Real.exp (2 * α * L) := by
      linarith [Real.add_one_le_exp (2 * α * L)]
    calc (1 + 2 * α * L) ^ j
        ≤ (1 + 2 * α * L) ^ K := pow_le_pow_right₀ (by linarith [mul_nonneg hα0 hL0.le]) hj
      _ ≤ (Real.exp (2 * α * L)) ^ K := pow_le_pow_left₀ (by positivity) h1 K
      _ = Real.exp ((K : ℝ) * (2 * α * L)) := (Real.exp_nat_mul (2 * α * L) K).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have hsum_le : ∑ j ∈ range t, (1 + 2 * α * L) ^ j ≤ (K : ℝ) * Real.exp 1 := by
    calc ∑ j ∈ range t, (1 + 2 * α * L) ^ j
        ≤ ∑ _j ∈ range t, Real.exp 1 :=
          sum_le_sum fun j hj ↦ hpow_le j ((mem_range.mp hj).le.trans ht)
      _ = (t : ℝ) * Real.exp 1 := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ (K : ℝ) * Real.exp 1 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (Real.exp_pos 1).le
  have hterm1 : (1 + 2 * α * L) ^ t * ‖θ₀ - θ_star‖ ≤ Real.exp 1 * ‖θ₀ - θ_star‖ :=
    mul_le_mul_of_nonneg_right (hpow_le t ht) (norm_nonneg _)
  have hterm2 :
      (∑ j ∈ range t, (1 + 2 * α * L) ^ j) * (3 * α * L * σ) ≤ 2 * Real.exp 1 * σ := by
    have hKα : (K : ℝ) * (α * L) ≤ 1 / 2 := by linarith
    have he_pos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    calc (∑ j ∈ range t, (1 + 2 * α * L) ^ j) * (3 * α * L * σ)
        ≤ ((K : ℝ) * Real.exp 1) * (3 * α * L * σ) :=
          mul_le_mul_of_nonneg_right hsum_le (by positivity)
      _ = 3 * ((K : ℝ) * (α * L)) * (Real.exp 1 * σ) := by ring
      _ ≤ 3 * (1 / 2) * (Real.exp 1 * σ) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg he_pos hσ0)
      _ ≤ 2 * Real.exp 1 * σ := by nlinarith
  exact (hrec t).trans (add_le_add hterm1 hterm2)

/-- Mean-squared-error version of the initial-phase bound:
$d_t \le 8 e^2 (\|\bar\theta^{(0)} - \theta^\star\|_2^2 + \sigma^2)$ for all $t \le K$. -/
theorem fedhsaMSE_le_of_step_bound {d M H K : ℕ} {S Ω : Type*}
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    (hM : 0 < M) (hH : 0 < H)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    {o : Fin M → ℕ → Ω → S} (ho : ∀ i n, Measurable (o i n))
    (P_meas : Measure Ω) [IsProbabilityMeasure P_meas]
    {η : ℝ} (hη0 : 0 ≤ η)
    (hα_drift : driftLinearConst * (effectiveStepSize H η 1 * L) ≤ 1)
    (hα_K : 2 * (K : ℝ) * (effectiveStepSize H η 1 * L) ≤ 1)
    (θ₀ θ_star : EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : t ≤ K) :
    fedhsaMSE G o H η 1 θ₀ θ_star P_meas t ≤
      8 * Real.exp 2 * (‖θ₀ - θ_star‖ ^ 2 + noiseParam hM σ_vec θ_star ^ 2) := by
  obtain ⟨Ft, hFt⟩ := exists_fedhsaGlobal_eq_comp_historyTuple G o H η 1 θ₀ t
  have hint : Integrable (fun ω ↦ ‖fedhsaGlobal G o H η 1 θ₀ t ω - θ_star‖ ^ 2) P_meas := by
    have heq : (fun ω ↦ ‖fedhsaGlobal G o H η 1 θ₀ t ω - θ_star‖ ^ 2) =
        fun ω ↦ ‖Ft (historyTuple o (t * H) ω) - θ_star‖ ^ 2 := by
      ext ω; rw [hFt ω]
    rw [heq]
    exact integrable_comp_historyTuple ho P_meas (t * H) (fun w ↦ ‖Ft w - θ_star‖ ^ 2)
  have hpt : ∀ ω : Ω,
      ‖fedhsaGlobal G o H η 1 θ₀ t ω - θ_star‖ ^ 2 ≤
        8 * Real.exp 2 * (‖θ₀ - θ_star‖ ^ 2 + noiseParam hM σ_vec θ_star ^ 2) := by
    intro ω
    have h1 := norm_fedhsaGlobal_le_of_step_bound hM hH hG o hη0 hα_drift hα_K θ₀ θ_star ht ω
    have hsq :
        ‖fedhsaGlobal G o H η 1 θ₀ t ω - θ_star‖ ^ 2 ≤
          (Real.exp 1 * ‖θ₀ - θ_star‖ + 2 * Real.exp 1 * noiseParam hM σ_vec θ_star) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    set a := ‖θ₀ - θ_star‖
    set b := noiseParam hM σ_vec θ_star
    have he2 : Real.exp 1 ^ 2 = Real.exp 2 := by
      rw [sq, ← Real.exp_add]
      norm_num
    have h0 : 0 ≤ a := norm_nonneg _
    have h0b : 0 ≤ b := zero_le_one.trans (one_le_noiseParam hM σ_vec θ_star)
    have hdiff : 0 ≤ (a - b) ^ 2 := sq_nonneg _
    have hbound :
        (Real.exp 1 * a + 2 * Real.exp 1 * b) ^ 2 ≤
          8 * (Real.exp 1 ^ 2) * (a ^ 2 + b ^ 2) := by
      nlinarith
    rw [he2] at hbound
    exact hsq.trans hbound
  rw [fedhsaMSE_def]
  calc ∫ ω : Ω, ‖fedhsaGlobal G o H η 1 θ₀ t ω - θ_star‖ ^ 2 ∂P_meas
      ≤ ∫ _ω : Ω, (8 * Real.exp 2 * (‖θ₀ - θ_star‖ ^ 2 + noiseParam hM σ_vec θ_star ^ 2))
          ∂P_meas :=
        integral_mono hint (integrable_const _) hpt
    _ = 8 * Real.exp 2 * (‖θ₀ - θ_star‖ ^ 2 + noiseParam hM σ_vec θ_star ^ 2) := by simp

end InitialPhaseGrowth

end Papers.arxiv_2504_11645

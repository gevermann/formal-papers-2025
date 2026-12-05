module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Nixon Raj, "Stress-Aware Learning
   under KL Drift via Trust-Decayed Mirror Descent", arXiv:2510.15222 (v1),
   https://arxiv.org/abs/2510.15222v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Papers.arxiv_2510_15222.MirrorDescentAndDuality

/-!
# Distributed Gossip Trust-Decayed Mirror Descent

Formalizes the distributed gossip extension of Gabriel Nixon Raj, *"Stress-Aware Learning under
KL Drift via Trust-Decayed Mirror Descent"* (`arXiv:2510.15222v1`):
- Canonical Mathlib doubly-stochastic network mixing matrices `W ∈ doublyStochastic ℝ (Fin n)`
  (`doublyStochastic_nonneg`, `doublyStochastic_row_sum`, `doublyStochastic_col_sum`) and spectral
  gap contraction `HasSpectralGap W γ`.
- Gossip-averaged simplex beliefs `gossipAverageSimplex hW x i` and Bregman Jensen contraction
  `sum_discreteKLDiv_gossipAverageSimplex_le`.
- Network consensus dispersion (`agentMean`, `consensusDispersionSq`, `consensusDispersion`),
  mean preservation (`agentMean_gossipAverageSimplex`), spectral-gap dispersion contraction
  (`consensusDispersionSq_gossipAverageSimplex_le`), `ℓ₂` one-step TD-MD stability
  (`l2_sub_tdmdStep_le`), one-step consensus contraction (`consensusDispersion_gossipTdmd_succ_le`),
  and accumulated consensus discrepancy bound (`consensus_inner_sum_le`).
- Distributed gossip TD-MD update `gossipTdmdStep`, unconditional static-comparator regret bound
  `distributed_tdmd_regret`, sublinear-drift corollary
  `distributed_tdmd_regret_of_sublinear_drift`, and dynamic-regret counterexample
  `distributed_tdmd_dynamic_regret_counterexample`.

## Main declarations

- `doublyStochastic_nonneg`, `doublyStochastic_row_sum`, `doublyStochastic_col_sum`,
  `HasSpectralGap`: doubly-stochastic network mixing and spectral gap.
- `gossipAverageSimplex`, `gossipAverageSimplex_weights_apply`,
  `sum_discreteKLDiv_gossipAverageSimplex_le`, `gossipTdmdStep`: simplex gossip averaging,
  KL Jensen contraction, and distributed TD-MD step.
- `agentMean`, `consensusDispersionSq`, `consensusDispersion`, `consensusDispersion_const`,
  `agentMean_gossipAverageSimplex`, `consensusDispersionSq_gossipAverageSimplex_le`,
  `consensusDispersionSq_le_sq_of_const`, `l2_sub_tdmdStep_le`,
  `consensusDispersion_gossipTdmd_succ_le`, `sum_consensusDispersion_le`,
  `consensus_inner_sum_le`: consensus dispersion contraction and accumulated consensus error bound.
- `distributed_tdmd_regret`, `distributed_tdmd_regret_of_sublinear_drift`,
  `distributed_tdmd_dynamic_regret_counterexample`: `\label{thm:distributed}`, and the `n = 2`
  dynamic-regret counterexample.

## Source correspondence

- `\label{thm:distributed}`: `main.tex:586-594`.
- `\label{app:distributed}`: `main.tex:1124-1144`.

## Formalization Notes

- `distributed_tdmd_regret` states the unconditional per-agent regret bound against a fixed
  comparator `xStar : StdSimplex ℝ (Fin d)` (keeping the quadratic drift sum explicit and bounding
  the consensus discrepancy internally from `HasSpectralGap W γ`), consistent with the
  refutation of `\label{thm:tdmd-regret}` (`tdmd_dynamic_regret_counterexample` in
  `MirrorDescentAndDuality.lean`): without additional structure beyond `G`-Lipschitz convexity, a
  moving comparator `xStar t` can incur `Ω(T)` regret even when `S_T ≤ 1` (specialized directly
  to the `n = 2` connected network `W = !![1 / 2, 1 / 2; 1 / 2, 1 / 2]`, `γ = 1` in
  `distributed_tdmd_dynamic_regret_counterexample`). The sublinear-drift corollary
  `distributed_tdmd_regret_of_sublinear_drift` collapses the drift terms under
  `klDriftPathLength D T ≤ C_drift √T`.
- At `main.tex:1128`, the prose briefly describes agents averaging
  logits with neighbors, whereas the decentralized mirror-descent regret step relies on Bregman
  Jensen contraction (`sum_discreteKLDiv_gossipAverageSimplex_le`); accordingly,
  `gossipAverageSimplex` formalizes weight-space gossip averaging `∑_j W_{i, j} x_j` on
  `StdSimplex ℝ (Fin d)`.
-/

public section

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_15222

/-! ### Doubly-stochastic mixing matrices and spectral gap -/

/-- Entrywise nonnegativity of a doubly-stochastic matrix `W ∈ doublyStochastic ℝ (Fin n)`. -/
theorem doublyStochastic_nonneg {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) (i j : Fin n) : 0 ≤ W i j :=
  (mem_doublyStochastic.mp hW).1 i j

/-- Each row of a doubly-stochastic matrix `W ∈ doublyStochastic ℝ (Fin n)` sums to `1`. -/
theorem doublyStochastic_row_sum {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) (i : Fin n) : ∑ j : Fin n, W i j = 1 := by
  simpa [Matrix.mulVec, dotProduct] using congr_fun (mem_doublyStochastic.mp hW).2.1 i

/-- Each column of a doubly-stochastic matrix `W ∈ doublyStochastic ℝ (Fin n)` sums to `1`. -/
theorem doublyStochastic_col_sum {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) (j : Fin n) : ∑ i : Fin n, W i j = 1 := by
  simpa [Matrix.vecMul, dotProduct] using congr_fun (mem_doublyStochastic.mp hW).2.2 j

/-- Spectral gap `γ ∈ (0, 1]` of a doubly-stochastic mixing matrix `W`: zero-mean vectors
contract in `ℓ₂` by `1 - γ` under `W` (`1 - λ₂(W) ≥ γ`). -/
@[expose] def HasSpectralGap {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) : Prop :=
  0 < γ ∧ γ ≤ 1 ∧
  ∀ v : Fin n → ℝ, (∑ i : Fin n, v i = 0) →
    ∑ i : Fin n, (∑ j : Fin n, W i j * v j) ^ 2 ≤
      (1 - γ) ^ 2 * ∑ i : Fin n, v i ^ 2

/-! ### Simplex gossip averaging and KL Jensen contraction -/

/-- Gossip-averaged simplex belief `xBar_i = ∑_j W_{i, j} x_j` on `StdSimplex ℝ (Fin d)`
for a doubly-stochastic mixing matrix `W ∈ doublyStochastic ℝ (Fin n)`. -/
@[expose] noncomputable def gossipAverageSimplex {n d : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) (x : Fin n → StdSimplex ℝ (Fin d))
    (i : Fin n) : StdSimplex ℝ (Fin d) where
  weights := Finsupp.equivFunOnFinite.symm
    (fun k ↦ ∑ j : Fin n, W i j * (x j).weights k)
  nonneg k := by
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (doublyStochastic_nonneg hW i j) ((x j).weights_nonneg k)
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, fun j ↦ (x j).total_of_fintype, mul_one]
    exact doublyStochastic_row_sum hW i

/-- Coordinate formula for `gossipAverageSimplex`. -/
@[simp]
theorem gossipAverageSimplex_weights_apply {n d : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) (x : Fin n → StdSimplex ℝ (Fin d))
    (i : Fin n) (k : Fin d) :
    (gossipAverageSimplex hW x i).weights k = ∑ j : Fin n, W i j * (x j).weights k :=
  Finsupp.equivFunOnFinite_symm_apply_apply _ k

private lemma gossipAverageSimplex_weights_pos {n d : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) {x : Fin n → StdSimplex ℝ (Fin d)}
    (hx_pos : ∀ j k, 0 < (x j).weights k) (i : Fin n) (k : Fin d) :
    0 < (gossipAverageSimplex hW x i).weights k := by
  rw [gossipAverageSimplex_weights_apply]
  obtain ⟨j₀, _, hj₀⟩ :=
    (Finset.sum_pos_iff_of_nonneg fun j _ ↦ doublyStochastic_nonneg hW i j).mp
      (by rw [doublyStochastic_row_sum hW i]; exact zero_lt_one)
  exact Finset.sum_pos'
    (fun j _ ↦ mul_nonneg (doublyStochastic_nonneg hW i j) ((x j).weights_nonneg k))
    ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (hx_pos j₀ k)⟩

/-- Bregman Jensen contraction for `gossipAverageSimplex` under a doubly-stochastic matrix `W`:
`∑_{i : Fin n} discreteKLDiv u (gossipAverageSimplex hW x i) ≤
  ∑_{j : Fin n} discreteKLDiv u (x j)`. -/
theorem sum_discreteKLDiv_gossipAverageSimplex_le {n d : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) (x : Fin n → StdSimplex ℝ (Fin d))
    (hx_pos : ∀ j k, 0 < (x j).weights k) (u : StdSimplex ℝ (Fin d)) :
    (∑ i : Fin n, discreteKLDiv u.weights (gossipAverageSimplex hW x i).weights) ≤
      ∑ j : Fin n, discreteKLDiv u.weights (x j).weights := by
  have hbar_pos : ∀ i k, 0 < (gossipAverageSimplex hW x i).weights k :=
    gossipAverageSimplex_weights_pos hW hx_pos
  simp_rw [discreteKLDiv_eq_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases huk : u.weights k = 0
  · simp [huk]
  · have huk_pos : 0 < u.weights k := lt_of_le_of_ne (u.weights_nonneg k) (Ne.symm huk)
    have hlog_step : ∀ i : Fin n,
        Real.log (u.weights k / (gossipAverageSimplex hW x i).weights k) ≤
          ∑ j : Fin n, W i j * Real.log (u.weights k / (x j).weights k) := by
      intro i
      let ybar := (gossipAverageSimplex hW x i).weights k
      have hybar_pos : 0 < ybar := hbar_pos i k
      have hterm_j : ∀ j : Fin n,
          W i j * Real.log ((x j).weights k / ybar) ≤
            W i j * ((x j).weights k / ybar - 1) := by
        intro j
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos (hx_pos j k) hybar_pos))
          (doublyStochastic_nonneg hW i j)
      have hsum_j :
          (∑ j : Fin n, W i j * Real.log ((x j).weights k / ybar)) ≤ 0 := by
        calc
          ∑ j : Fin n, W i j * Real.log ((x j).weights k / ybar)
            ≤ ∑ j : Fin n, W i j * ((x j).weights k / ybar - 1) :=
              Finset.sum_le_sum fun j _ ↦ hterm_j j
          _ = (∑ j : Fin n, W i j * (x j).weights k) / ybar - ∑ j : Fin n, W i j := by
              simp only [mul_sub, Finset.sum_sub_distrib, mul_one, ← mul_div_assoc,
                ← Finset.sum_div]
          _ = ybar / ybar - 1 := by
              rw [← gossipAverageSimplex_weights_apply hW x i k,
                doublyStochastic_row_sum hW i]
          _ = 0 := by rw [div_self hybar_pos.ne', sub_self]
      have hdecomp :
          (∑ j : Fin n, W i j * Real.log (u.weights k / (x j).weights k)) =
            Real.log (u.weights k / ybar) -
              ∑ j : Fin n, W i j * Real.log ((x j).weights k / ybar) := by
        have hpt : ∀ j : Fin n,
            W i j * Real.log (u.weights k / (x j).weights k) =
              W i j * Real.log (u.weights k / ybar) -
                W i j * Real.log ((x j).weights k / ybar) := by
          intro j
          have hdiv_eq :
              u.weights k / (x j).weights k =
                (u.weights k / ybar) / ((x j).weights k / ybar) := by
            field_simp [hybar_pos.ne', (hx_pos j k).ne']
          rw [hdiv_eq, Real.log_div (div_pos huk_pos hybar_pos).ne'
            (div_pos (hx_pos j k) hybar_pos).ne']
          ring
        simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_mul,
          doublyStochastic_row_sum hW i, one_mul]
      linarith
    calc
      ∑ i : Fin n, u.weights k * Real.log (u.weights k / (gossipAverageSimplex hW x i).weights k)
        ≤ ∑ i : Fin n, u.weights k *
            (∑ j : Fin n, W i j * Real.log (u.weights k / (x j).weights k)) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hlog_step i) huk_pos.le
      _ = ∑ j : Fin n, u.weights k * Real.log (u.weights k / (x j).weights k) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hpull :
              (∑ i : Fin n, u.weights k * (W i j * Real.log (u.weights k / (x j).weights k))) =
                (∑ i : Fin n, W i j) *
                  (u.weights k * Real.log (u.weights k / (x j).weights k)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hpull, doublyStochastic_col_sum hW j, one_mul]

/-- Gossip-averaged distributed TD-MD update: each agent `i` averages
neighbor beliefs via `gossipAverageSimplex hW x` and applies `tdmdStep` with its local gradient
`g i` and stress `σ i`. -/
@[expose] noncomputable def gossipTdmdStep {n d : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) (x : Fin n → StdSimplex ℝ (Fin d))
    (g σ : Fin n → Fin d → ℝ) (η lam : ℝ) (i : Fin n) : StdSimplex ℝ (Fin d) :=
  tdmdStep (gossipAverageSimplex hW x i) (g i) (σ i) η lam

/-! ### Consensus dispersion contraction and accumulated consensus error -/

/-- Network-wide average belief coordinate `(1 / n) ∑_{j : Fin n} (x j).weights k`. -/
@[expose] noncomputable def agentMean {n d : ℕ} (x : Fin n → StdSimplex ℝ (Fin d))
    (k : Fin d) : ℝ :=
  (∑ j : Fin n, (x j).weights k) / (n : ℝ)

/-- Definitional unfolding of `agentMean`. -/
theorem agentMean_def {n d : ℕ} (x : Fin n → StdSimplex ℝ (Fin d)) (k : Fin d) :
    agentMean x k = (∑ j : Fin n, (x j).weights k) / (n : ℝ) := rfl

/-- Squared network consensus dispersion `∑_{i : Fin n} ‖x_i - \bar x‖_2^2`. -/
@[expose] noncomputable def consensusDispersionSq {n d : ℕ}
    (x : Fin n → StdSimplex ℝ (Fin d)) : ℝ :=
  ∑ i : Fin n, ∑ k : Fin d, ((x i).weights k - agentMean x k) ^ 2

/-- Definitional unfolding of `consensusDispersionSq`. -/
theorem consensusDispersionSq_def {n d : ℕ} (x : Fin n → StdSimplex ℝ (Fin d)) :
    consensusDispersionSq x =
      ∑ i : Fin n, ∑ k : Fin d, ((x i).weights k - agentMean x k) ^ 2 := rfl

/-- Nonnegativity of `consensusDispersionSq`. -/
theorem consensusDispersionSq_nonneg {n d : ℕ} (x : Fin n → StdSimplex ℝ (Fin d)) :
    0 ≤ consensusDispersionSq x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Euclidean network consensus dispersion `√(∑_{i : Fin n} ‖x_i - \bar x‖_2^2)`. -/
@[expose] noncomputable def consensusDispersion {n d : ℕ}
    (x : Fin n → StdSimplex ℝ (Fin d)) : ℝ :=
  Real.sqrt (consensusDispersionSq x)

/-- Definitional unfolding of `consensusDispersion`. -/
theorem consensusDispersion_def {n d : ℕ} (x : Fin n → StdSimplex ℝ (Fin d)) :
    consensusDispersion x = Real.sqrt (consensusDispersionSq x) := rfl

/-- Constant agent beliefs have zero consensus dispersion. -/
theorem consensusDispersion_const {n d : ℕ} (x₀ : StdSimplex ℝ (Fin d)) :
    consensusDispersion (fun _ : Fin n ↦ x₀) = 0 := by
  rw [consensusDispersion_def]
  suffices h : consensusDispersionSq (fun _ : Fin n ↦ x₀) = 0 by rw [h, Real.sqrt_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [consensusDispersionSq_def]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp [consensusDispersionSq_def, agentMean_def, hn_ne]

/-- Doubly-stochastic gossip preserves the network-wide mean belief coordinate. -/
theorem agentMean_gossipAverageSimplex {n d : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) (x : Fin n → StdSimplex ℝ (Fin d)) (k : Fin d) :
    agentMean (gossipAverageSimplex hW x) k = agentMean x k := by
  rw [agentMean_def, agentMean_def]
  congr 1
  simp only [gossipAverageSimplex_weights_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, doublyStochastic_col_sum hW j, one_mul]

/-- Spectral gap `γ` contracts `consensusDispersionSq` by `(1 - γ) ^ 2` per gossip step. -/
theorem consensusDispersionSq_gossipAverageSimplex_le {n d : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n))
    {γ : ℝ} (hgap : HasSpectralGap W γ) (x : Fin n → StdSimplex ℝ (Fin d)) :
    consensusDispersionSq (gossipAverageSimplex hW x) ≤
      (1 - γ) ^ 2 * consensusDispersionSq x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [consensusDispersionSq_def]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [consensusDispersionSq_def, consensusDispersionSq_def, Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    let v : Fin n → ℝ := fun i ↦ (x i).weights k - agentMean x k
    have hv_sum : ∑ i : Fin n, v i = 0 := by
      simp only [v, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, agentMean_def, mul_div_cancel₀ _ hn_ne, sub_self]
    have hcoord : ∀ i : Fin n,
        (gossipAverageSimplex hW x i).weights k - agentMean (gossipAverageSimplex hW x) k =
          ∑ j : Fin n, W i j * v j := fun i ↦ by
      rw [agentMean_gossipAverageSimplex, gossipAverageSimplex_weights_apply]
      simp only [v, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        doublyStochastic_row_sum hW i, one_mul]
    simp_rw [hcoord]
    exact hgap.2.2 v hv_sum

/-- The network mean minimizes squared deviations across agents. -/
theorem consensusDispersionSq_le_sq_of_const {n d : ℕ}
    (y : Fin n → StdSimplex ℝ (Fin d)) (m : Fin d → ℝ) :
    consensusDispersionSq y ≤ ∑ i : Fin n, ∑ k : Fin d, ((y i).weights k - m k) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [consensusDispersionSq_def]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [consensusDispersionSq_def, Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hzero : ∑ i : Fin n, ((y i).weights k - agentMean y k) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, agentMean_def, mul_div_cancel₀ _ hn_ne, sub_self]
    have hid : ∑ i : Fin n, ((y i).weights k - m k) ^ 2 =
        (∑ i : Fin n, ((y i).weights k - agentMean y k) ^ 2) +
          2 * (agentMean y k - m k) * (∑ i : Fin n, ((y i).weights k - agentMean y k)) +
          (n : ℝ) * (agentMean y k - m k) ^ 2 := by
      have hpt : ∀ i : Fin n, ((y i).weights k - m k) ^ 2 =
          ((y i).weights k - agentMean y k) ^ 2 +
            2 * (agentMean y k - m k) * ((y i).weights k - agentMean y k) +
            (agentMean y k - m k) ^ 2 := fun i ↦ by ring
      simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hid, hzero, mul_zero, add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _))

/-- One-step `ℓ₂` squared stability of `tdmdStep`: for `η > 0` and `∀ k, |g k + lam * σ k| ≤ M`,
`∑ k : Fin d, ((tdmdStep p g σ η lam).weights k - p.weights k) ^ 2 ≤ (η * M) ^ 2`. -/
theorem l2_sub_tdmdStep_le {d : ℕ} (p : StdSimplex ℝ (Fin d))
    (g σ : Fin d → ℝ) {η : ℝ} (hη : 0 < η) (lam : ℝ)
    {M : ℝ} (hM : ∀ k : Fin d, |g k + lam * σ k| ≤ M) :
    ∑ k : Fin d, ((tdmdStep p g σ η lam).weights k - p.weights k) ^ 2 ≤ (η * M) ^ 2 := by
  have hl1 := l1_sub_tdmdStep_le p g σ hη lam hM
  have hsq : ∑ k : Fin d, ((tdmdStep p g σ η lam).weights k - p.weights k) ^ 2 ≤
      (∑ k : Fin d, |p.weights k - (tdmdStep p g σ η lam).weights k|) ^ 2 := by
    have h_abs : ∑ k : Fin d, ((tdmdStep p g σ η lam).weights k - p.weights k) ^ 2 =
        ∑ k : Fin d, |p.weights k - (tdmdStep p g σ η lam).weights k| ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [← sq_abs, abs_sub_comm]
    rw [h_abs]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ abs_nonneg _
  exact hsq.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hl1 2)

private lemma sum_fin_le_sqrt_card_mul_sqrt_sum_sq {m : ℕ} (u : Fin m → ℝ) :
    ∑ i : Fin m, u i ≤ Real.sqrt m * Real.sqrt (∑ i : Fin m, u i ^ 2) := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin m)) (fun _ ↦ (1 : ℝ)) u
  have hlhs : ∑ i : Fin m, (1 : ℝ) * u i = ∑ i : Fin m, u i := by simp
  have hone : Real.sqrt (∑ _i : Fin m, (1 : ℝ) ^ 2) = Real.sqrt m := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rwa [hlhs, hone] at hcs

private lemma sqrt_sum_sq_add_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  have ha : 0 ≤ ∑ i ∈ s, a i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb : 0 ≤ ∑ i ∈ s, b i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s a b
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have hpt : ∀ i ∈ s, (a i + b i) ^ 2 = a i ^ 2 + 2 * (a i * b i) + b i ^ 2 := fun _ _ ↦ by ring
  have hexp : ∑ i ∈ s, (a i + b i) ^ 2 =
      (∑ i ∈ s, a i ^ 2) + 2 * (∑ i ∈ s, a i * b i) + ∑ i ∈ s, b i ^ 2 := by
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith

/-- One-step consensus contraction for `gossipTdmdStep` under spectral gap `γ`. -/
theorem consensusDispersion_gossipTdmd_succ_le {n d : ℕ} [NeZero d] (hn : 1 ≤ n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n))
    {γ : ℝ} (hgap : HasSpectralGap W γ) (x : Fin n → StdSimplex ℝ (Fin d))
    (g σ : Fin n → Fin d → ℝ) {η : ℝ} (hη : 0 < η) (lam : ℝ) (hlam : 0 ≤ lam)
    {G B : ℝ} (hg_bound : ∀ i k, |g i k| ≤ G) (hσ_bound : ∀ i k, |σ i k| ≤ B) :
    consensusDispersion (gossipTdmdStep hW x g σ η lam) ≤
      (1 - γ) * consensusDispersion x + Real.sqrt (n : ℝ) * η * (G + lam * B) := by
  let xBar := gossipAverageSimplex hW x
  let y := gossipTdmdStep hW x g σ η lam
  have hM : ∀ i k, |g i k + lam * σ i k| ≤ G + lam * B := fun i k ↦ by
    calc
      |g i k + lam * σ i k| ≤ |g i k| + |lam * σ i k| := abs_add_le _ _
      _ = |g i k| + lam * |σ i k| := by rw [abs_mul, abs_of_nonneg hlam]
      _ ≤ G + lam * B := add_le_add (hg_bound i k)
          (mul_le_mul_of_nonneg_left (hσ_bound i k) hlam)
  have hM_nn : 0 ≤ G + lam * B :=
    (abs_nonneg _).trans (hM ⟨0, hn⟩ ⟨0, NeZero.pos d⟩)
  let a : Fin n × Fin d → ℝ := fun p ↦ (xBar p.1).weights p.2 - agentMean xBar p.2
  let b : Fin n × Fin d → ℝ := fun p ↦ (y p.1).weights p.2 - (xBar p.1).weights p.2
  have ha_sq : ∑ p : Fin n × Fin d, a p ^ 2 = consensusDispersionSq xBar := by
    rw [Fintype.sum_prod_type]
    rfl
  have hb_sq : ∑ p : Fin n × Fin d, b p ^ 2 ≤ (n : ℝ) * (η * (G + lam * B)) ^ 2 := by
    rw [Fintype.sum_prod_type]
    calc
      ∑ i : Fin n, ∑ k : Fin d, ((y i).weights k - (xBar i).weights k) ^ 2
        ≤ ∑ _i : Fin n, (η * (G + lam * B)) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ l2_sub_tdmdStep_le (xBar i) (g i) (σ i) hη lam (hM i)
      _ = (n : ℝ) * (η * (G + lam * B)) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hdisp_le : consensusDispersionSq y ≤ ∑ p : Fin n × Fin d, (a p + b p) ^ 2 := by
    have hconst := consensusDispersionSq_le_sq_of_const y (agentMean xBar)
    have hprod : ∑ i : Fin n, ∑ k : Fin d, ((y i).weights k - agentMean xBar k) ^ 2 =
        ∑ p : Fin n × Fin d, (a p + b p) ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [a, b]
      ring
    exact hconst.trans_eq hprod
  have hsqrt_a : Real.sqrt (∑ p : Fin n × Fin d, a p ^ 2) ≤
      (1 - γ) * consensusDispersion x := by
    rw [ha_sq]
    have h1g : 0 ≤ 1 - γ := sub_nonneg.mpr hgap.2.1
    calc
      Real.sqrt (consensusDispersionSq xBar)
        ≤ Real.sqrt ((1 - γ) ^ 2 * consensusDispersionSq x) :=
          Real.sqrt_le_sqrt (consensusDispersionSq_gossipAverageSimplex_le hW hgap x)
      _ = (1 - γ) * consensusDispersion x := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1g, consensusDispersion_def]
  have hsqrt_b : Real.sqrt (∑ p : Fin n × Fin d, b p ^ 2) ≤
      Real.sqrt (n : ℝ) * η * (G + lam * B) := by
    calc
      Real.sqrt (∑ p : Fin n × Fin d, b p ^ 2)
        ≤ Real.sqrt ((n : ℝ) * (η * (G + lam * B)) ^ 2) := Real.sqrt_le_sqrt hb_sq
      _ = Real.sqrt (n : ℝ) * (η * (G + lam * B)) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (mul_nonneg hη.le hM_nn)]
      _ = Real.sqrt (n : ℝ) * η * (G + lam * B) := by ring
  calc
    consensusDispersion y = Real.sqrt (consensusDispersionSq y) := rfl
    _ ≤ Real.sqrt (∑ p : Fin n × Fin d, (a p + b p) ^ 2) := Real.sqrt_le_sqrt hdisp_le
    _ ≤ Real.sqrt (∑ p : Fin n × Fin d, a p ^ 2) +
          Real.sqrt (∑ p : Fin n × Fin d, b p ^ 2) := sqrt_sum_sq_add_le Finset.univ a b
    _ ≤ (1 - γ) * consensusDispersion x + Real.sqrt (n : ℝ) * η * (G + lam * B) :=
        add_le_add hsqrt_a hsqrt_b

/-- Telescoped consensus dispersion bound over `t ∈ Finset.range T` from constant
initialization (`hx_init`). -/
theorem sum_consensusDispersion_le {n d : ℕ} [NeZero d] (hn : 1 ≤ n) (T : ℕ)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n))
    {γ : ℝ} (hgap : HasSpectralGap W γ)
    (g σ : Fin n → ℕ → Fin d → ℝ) (x : Fin n → ℕ → StdSimplex ℝ (Fin d))
    (x₀ : StdSimplex ℝ (Fin d)) (hx_init : ∀ i : Fin n, x i 0 = x₀)
    {η : ℝ} (hη : 0 < η) (lam : ℕ → ℝ) (hlam : ∀ t, 0 ≤ lam t)
    (hx_gossip : ∀ i t,
      x i (t + 1) =
        gossipTdmdStep hW (fun j ↦ x j t) (fun j ↦ g j t) (fun j ↦ σ j t) η (lam t) i)
    {G B : ℝ} (hg_bound : ∀ i t k, |g i t k| ≤ G) (hσ_bound : ∀ i t k, |σ i t k| ≤ B) :
    γ * (∑ t ∈ Finset.range T, consensusDispersion (fun i ↦ x i t)) ≤
      Real.sqrt (n : ℝ) * η * ∑ t ∈ Finset.range T, (G + lam t * B) := by
  let D : ℕ → ℝ := fun t ↦ consensusDispersion (fun i ↦ x i t)
  have hD0 : D 0 = 0 := by
    have hfun : (fun i : Fin n ↦ x i 0) = fun _ ↦ x₀ := funext hx_init
    dsimp [D]
    rw [hfun, consensusDispersion_const]
  have hstep : ∀ t : ℕ, γ * D t ≤ (D t - D (t + 1)) + Real.sqrt (n : ℝ) * η * (G + lam t * B) :=
    fun t ↦ by
      have hsucc : (fun i : Fin n ↦ x i (t + 1)) =
          gossipTdmdStep hW (fun j ↦ x j t) (fun j ↦ g j t) (fun j ↦ σ j t) η (lam t) :=
        funext fun i ↦ hx_gossip i t
      have hcontr := consensusDispersion_gossipTdmd_succ_le hn hW hgap (fun j ↦ x j t)
        (fun j ↦ g j t) (fun j ↦ σ j t) hη (lam t) (hlam t)
        (fun i k ↦ hg_bound i t k) (fun i k ↦ hσ_bound i t k)
      dsimp [D]
      rw [hsucc]
      linarith
  have htele : ∑ t ∈ Finset.range T, (D t - D (t + 1)) = D 0 - D T := by
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hDT : 0 ≤ D T := Real.sqrt_nonneg _
  calc
    γ * (∑ t ∈ Finset.range T, D t) = ∑ t ∈ Finset.range T, γ * D t := Finset.mul_sum _ _ _
    _ ≤ ∑ t ∈ Finset.range T, ((D t - D (t + 1)) + Real.sqrt (n : ℝ) * η * (G + lam t * B)) :=
        Finset.sum_le_sum fun t _ ↦ hstep t
    _ = (D 0 - D T) + Real.sqrt (n : ℝ) * η * ∑ t ∈ Finset.range T, (G + lam t * B) := by
        rw [Finset.sum_add_distrib, htele, ← Finset.mul_sum]
    _ ≤ Real.sqrt (n : ℝ) * η * ∑ t ∈ Finset.range T, (G + lam t * B) := by linarith

/-- Accumulated network consensus discrepancy bound for gossip-averaged TD-MD proved from the
spectral gap `γ` and one-step stability `l1_sub_tdmdStep_le`. -/
theorem consensus_inner_sum_le {n d : ℕ} [NeZero d] (hn : 1 ≤ n) (T : ℕ)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n))
    {γ : ℝ} (hgap : HasSpectralGap W γ)
    (g σ : Fin n → ℕ → Fin d → ℝ) (x : Fin n → ℕ → StdSimplex ℝ (Fin d))
    (x₀ : StdSimplex ℝ (Fin d)) (hx_init : ∀ i : Fin n, x i 0 = x₀)
    {η : ℝ} (hη : 0 < η) (lam : ℕ → ℝ) (hlam : ∀ t, 0 ≤ lam t)
    (hx_gossip : ∀ i t,
      x i (t + 1) =
        gossipTdmdStep hW (fun j ↦ x j t) (fun j ↦ g j t) (fun j ↦ σ j t) η (lam t) i)
    {G B : ℝ} (hg_bound : ∀ i t k, |g i t k| ≤ G) (hσ_bound : ∀ i t k, |σ i t k| ≤ B) :
    (∑ t ∈ Finset.range T, ∑ i : Fin n, ∑ k : Fin d,
      g i t k * ((x i t).weights k - (gossipAverageSimplex hW (fun j ↦ x j t) i).weights k)) ≤
      (2 * (n : ℝ) * Real.sqrt d * G * η / γ) * ∑ t ∈ Finset.range T, (G + lam t * B) := by
  have hG_nn : 0 ≤ G := (abs_nonneg _).trans (hg_bound ⟨0, hn⟩ 0 ⟨0, NeZero.pos d⟩)
  have hγ0 : 0 < γ := hgap.1
  have hγ1 : γ ≤ 1 := hgap.2.1
  have hround : ∀ t : ℕ,
      (∑ i : Fin n, ∑ k : Fin d,
        g i t k * ((x i t).weights k - (gossipAverageSimplex hW (fun j ↦ x j t) i).weights k)) ≤
        (2 * Real.sqrt (n : ℝ) * Real.sqrt d * G) * consensusDispersion (fun i ↦ x i t) := by
    intro t
    let xt := fun i : Fin n ↦ x i t
    let xBar := gossipAverageSimplex hW xt
    let m : Fin d → ℝ := agentMean xt
    have hm_bar : ∀ k : Fin d, agentMean xBar k = m k :=
      fun k ↦ agentMean_gossipAverageSimplex hW xt k
    let u₁ : Fin n → ℝ := fun i ↦ Real.sqrt (∑ k : Fin d, ((xt i).weights k - m k) ^ 2)
    let u₂ : Fin n → ℝ := fun i ↦ Real.sqrt (∑ k : Fin d, ((xBar i).weights k - m k) ^ 2)
    have hi_le : ∀ i : Fin n,
        (∑ k : Fin d, g i t k * ((xt i).weights k - (xBar i).weights k)) ≤
          G * Real.sqrt d * (u₁ i + u₂ i) := by
      intro i
      have hgk :
          (∑ k : Fin d, g i t k * ((xt i).weights k - (xBar i).weights k)) ≤
            G * ∑ k : Fin d, |(xt i).weights k - (xBar i).weights k| := by
        calc
          ∑ k : Fin d, g i t k * ((xt i).weights k - (xBar i).weights k)
            ≤ ∑ k : Fin d, |g i t k| * |(xt i).weights k - (xBar i).weights k| :=
              Finset.sum_le_sum fun k _ ↦ (le_abs_self _).trans_eq (abs_mul _ _)
          _ ≤ ∑ k : Fin d, G * |(xt i).weights k - (xBar i).weights k| :=
              Finset.sum_le_sum fun k _ ↦
                mul_le_mul_of_nonneg_right (hg_bound i t k) (abs_nonneg _)
          _ = G * ∑ k : Fin d, |(xt i).weights k - (xBar i).weights k| :=
              (Finset.mul_sum _ _ _).symm
      have hcs_d :
          ∑ k : Fin d, |(xt i).weights k - (xBar i).weights k| ≤
            Real.sqrt d * Real.sqrt (∑ k : Fin d, ((xt i).weights k - (xBar i).weights k) ^ 2) := by
        have hcs := sum_fin_le_sqrt_card_mul_sqrt_sum_sq
          (fun k ↦ |(xt i).weights k - (xBar i).weights k|)
        have hsq : ∑ k : Fin d, |(xt i).weights k - (xBar i).weights k| ^ 2 =
            ∑ k : Fin d, ((xt i).weights k - (xBar i).weights k) ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ sq_abs _
        rwa [hsq] at hcs
      have hmink :
          Real.sqrt (∑ k : Fin d, ((xt i).weights k - (xBar i).weights k) ^ 2) ≤ u₁ i + u₂ i := by
        have hadd :
            ∑ k : Fin d, ((xt i).weights k - (xBar i).weights k) ^ 2 =
              ∑ k : Fin d, (((xt i).weights k - m k) + (m k - (xBar i).weights k)) ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ by ring
        have hu2 : Real.sqrt (∑ k : Fin d, (m k - (xBar i).weights k) ^ 2) = u₂ i := by
          dsimp [u₂]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hadd, ← hu2]
        exact sqrt_sum_sq_add_le Finset.univ
          (fun k ↦ (xt i).weights k - m k) (fun k ↦ m k - (xBar i).weights k)
      calc
        ∑ k : Fin d, g i t k * ((xt i).weights k - (xBar i).weights k)
          ≤ G * ∑ k : Fin d, |(xt i).weights k - (xBar i).weights k| := hgk
        _ ≤ G * (Real.sqrt d *
              Real.sqrt (∑ k : Fin d, ((xt i).weights k - (xBar i).weights k) ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs_d hG_nn
        _ ≤ G * (Real.sqrt d * (u₁ i + u₂ i)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hmink (Real.sqrt_nonneg _)) hG_nn
        _ = G * Real.sqrt d * (u₁ i + u₂ i) := by ring
    have hu1_sum : ∑ i : Fin n, u₁ i ≤ Real.sqrt (n : ℝ) * consensusDispersion xt := by
      have hcs := sum_fin_le_sqrt_card_mul_sqrt_sum_sq u₁
      have hsq : ∑ i : Fin n, u₁ i ^ 2 = consensusDispersionSq xt :=
        Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rwa [hsq] at hcs
    have hu2_sum : ∑ i : Fin n, u₂ i ≤ Real.sqrt (n : ℝ) * consensusDispersion xt := by
      have hcs := sum_fin_le_sqrt_card_mul_sqrt_sum_sq u₂
      have hsq : ∑ i : Fin n, u₂ i ^ 2 = consensusDispersionSq xBar := by
        rw [consensusDispersionSq_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hm_bar k]
      rw [hsq] at hcs
      have hcontr : Real.sqrt (consensusDispersionSq xBar) ≤ consensusDispersion xt := by
        have h1g : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
        calc
          Real.sqrt (consensusDispersionSq xBar)
            ≤ Real.sqrt ((1 - γ) ^ 2 * consensusDispersionSq xt) :=
              Real.sqrt_le_sqrt (consensusDispersionSq_gossipAverageSimplex_le hW hgap xt)
          _ = (1 - γ) * consensusDispersion xt := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1g, consensusDispersion_def]
          _ ≤ 1 * consensusDispersion xt :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
          _ = consensusDispersion xt := one_mul _
      exact hcs.trans (mul_le_mul_of_nonneg_left hcontr (Real.sqrt_nonneg _))
    calc
      ∑ i : Fin n, ∑ k : Fin d, g i t k * ((xt i).weights k - (xBar i).weights k)
        ≤ ∑ i : Fin n, G * Real.sqrt d * (u₁ i + u₂ i) :=
          Finset.sum_le_sum fun i _ ↦ hi_le i
      _ = G * Real.sqrt d * (∑ i : Fin n, u₁ i + ∑ i : Fin n, u₂ i) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ G * Real.sqrt d *
            (Real.sqrt (n : ℝ) * consensusDispersion xt +
              Real.sqrt (n : ℝ) * consensusDispersion xt) :=
          mul_le_mul_of_nonneg_left (add_le_add hu1_sum hu2_sum) (by positivity)
      _ = (2 * Real.sqrt (n : ℝ) * Real.sqrt d * G) * consensusDispersion xt := by ring
  have hdisp_tot :
      (∑ t ∈ Finset.range T, consensusDispersion (fun i ↦ x i t)) ≤
        (Real.sqrt (n : ℝ) * η / γ) * ∑ t ∈ Finset.range T, (G + lam t * B) := by
    have htele := sum_consensusDispersion_le hn T hW hgap g σ x x₀ hx_init hη lam hlam
      hx_gossip hg_bound hσ_bound
    rw [← le_div_iff₀' hγ0] at htele
    exact htele.trans_eq (by ring)
  calc
    (∑ t ∈ Finset.range T, ∑ i : Fin n, ∑ k : Fin d,
      g i t k * ((x i t).weights k - (gossipAverageSimplex hW (fun j ↦ x j t) i).weights k))
      ≤ ∑ t ∈ Finset.range T,
          (2 * Real.sqrt (n : ℝ) * Real.sqrt d * G) * consensusDispersion (fun i ↦ x i t) :=
        Finset.sum_le_sum fun t _ ↦ hround t
    _ = (2 * Real.sqrt (n : ℝ) * Real.sqrt d * G) *
          ∑ t ∈ Finset.range T, consensusDispersion (fun i ↦ x i t) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * Real.sqrt (n : ℝ) * Real.sqrt d * G) *
          ((Real.sqrt (n : ℝ) * η / γ) * ∑ t ∈ Finset.range T, (G + lam t * B)) :=
        mul_le_mul_of_nonneg_left hdisp_tot (by positivity)
    _ = (2 * (Real.sqrt (n : ℝ) ^ 2) * Real.sqrt d * G * η / γ) *
          ∑ t ∈ Finset.range T, (G + lam t * B) := by ring
    _ = (2 * (n : ℝ) * Real.sqrt d * G * η / γ) * ∑ t ∈ Finset.range T, (G + lam t * B) := by
        rw [Real.sq_sqrt (Nat.cast_nonneg n)]

/-! ### Distributed gossip TD-MD regret bound -/

private lemma sum_sqrt_klDrift_eq {𝓩 : Type*} [MeasurableSpace 𝓩]
    (D : ℕ → Measure 𝓩) (T : ℕ) :
    ∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t) =
      Real.sqrt 2 * klDriftPathLength D T := by
  rw [klDriftPathLength_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1; ring

/-- Distributed gossip TD-MD static-comparator regret bound: on an `n`-agent network (`n ≥ 1`)
with doubly-stochastic mixing matrix
`W ∈ doublyStochastic ℝ (Fin n)` and spectral gap `γ` (`HasSpectralGap W γ`), when each agent `i`
runs gossip-averaged TD-MD (`x i (t + 1) = gossipTdmdStep hW ... i`) from `uniformSimplex d`
(`d ≥ 2`) with `η = c_η √(log d / T)` and `λ_t = κ √ε_t`, the per-agent average static-comparator
regret satisfies
`(1 / n) ∑_{i : Fin n} Reg_T^{(i)} ≤ (C₀ / γ) √T + c_η √(log d / T) κ^2 B^2 ∑_{t < T - 1} ε_t`
`+ 2 √2 (1 + c_η √(d log d) G / γ) κ B S_T`,
where the accumulated consensus discrepancy is bounded internally from `HasSpectralGap W γ`. -/
theorem distributed_tdmd_regret {n d : ℕ} [NeZero d] (hn : 1 ≤ n) (hd : 2 ≤ d)
    {T : ℕ} (hT : 1 ≤ T)
    {𝓩 : Type*} [MeasurableSpace 𝓩]
    (D : ℕ → Measure 𝓩)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n))
    {γ : ℝ} (hgap : HasSpectralGap W γ)
    (f : Fin n → ℕ → StdSimplex ℝ (Fin d) → ℝ)
    (g σ : Fin n → ℕ → Fin d → ℝ)
    (x : Fin n → ℕ → StdSimplex ℝ (Fin d))
    (xStar : StdSimplex ℝ (Fin d))
    {G B κ c_η : ℝ}
    (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hc_η : 0 < c_η)
    (hg_bound : ∀ i t k, |g i t k| ≤ G) (hσ_bound : ∀ i t k, |σ i t k| ≤ B)
    (hx_init : ∀ i : Fin n, x i 0 = uniformSimplex d)
    (hx_gossip : ∀ i t,
      x i (t + 1) =
        gossipTdmdStep hW (fun j ↦ x j t) (fun j ↦ g j t) (fun j ↦ σ j t)
          (c_η * Real.sqrt (Real.log d / (T : ℝ)))
          (if t = 0 then 0 else κ * Real.sqrt (klDrift D (t - 1))) i)
    (hsubgrad : ∀ i t,
      f i t (x i t) - f i t xStar ≤
        ∑ k : Fin d, g i t k * ((x i t).weights k - xStar.weights k)) :
    (1 / (n : ℝ)) * (∑ i : Fin n, Optimization.dynamicRegret (f i) (x i) (fun _ ↦ xStar) T) ≤
      (((1 / c_η + c_η * G ^ 2) * Real.sqrt (Real.log d) +
          2 * c_η * Real.sqrt ((d : ℝ) * Real.log d) * G ^ 2) / γ) * Real.sqrt (T : ℝ) +
        c_η * Real.sqrt (Real.log d / (T : ℝ)) * κ ^ 2 * B ^ 2 *
          (∑ t ∈ Finset.range (T - 1), klDrift D t) +
        (2 * Real.sqrt 2 * (1 + c_η * Real.sqrt ((d : ℝ) * Real.log d) * G / γ) * κ * B) *
          klDriftPathLength D T := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hsqrtT_ge1 : (1 : ℝ) ≤ Real.sqrt (T : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hT)
  have hG_nn : 0 ≤ G := (abs_nonneg _).trans (hg_bound ⟨0, hn⟩ 0 ⟨0, NeZero.pos d⟩)
  have hγ0 : 0 < γ := hgap.1
  have hγ1 : γ ≤ 1 := hgap.2.1
  let η : ℝ := c_η * Real.sqrt (Real.log d / (T : ℝ))
  have hη : 0 < η := mul_pos hc_η (Real.sqrt_pos.mpr (div_pos hlog_pos hT_pos))
  let lam : ℕ → ℝ := fun s ↦ if s = 0 then 0 else κ * Real.sqrt (klDrift D (s - 1))
  have hlam : ∀ t, 0 ≤ lam t := fun t ↦ by
    dsimp [lam]; split_ifs <;> [exact le_rfl; exact mul_nonneg hκ (Real.sqrt_nonneg _)]
  have hx_pos : ∀ i t k, 0 < (x i t).weights k := fun i t ↦ by
    induction t generalizing i with
    | zero => rw [hx_init i]; exact uniformSimplex_weights_pos d
    | succ t ih =>
      rw [hx_gossip i t]
      exact tdmdStep_weights_pos (gossipAverageSimplex_weights_pos hW ih i) _ _ _ _
  have hbar_pos : ∀ i t k, 0 < (gossipAverageSimplex hW (fun j ↦ x j t) i).weights k :=
    fun i t k ↦ gossipAverageSimplex_weights_pos hW (fun j k ↦ hx_pos j t k) i k
  have hagent_step : ∀ i t,
      f i t (x i t) - f i t xStar ≤
        (∑ k : Fin d, g i t k *
          ((x i t).weights k - (gossipAverageSimplex hW (fun j ↦ x j t) i).weights k)) +
        (discreteKLDiv xStar.weights (gossipAverageSimplex hW (fun j ↦ x j t) i).weights -
          discreteKLDiv xStar.weights (x i (t + 1)).weights) / η +
        η * (G ^ 2 + (lam t) ^ 2 * B ^ 2) + 2 * B * lam t := fun i t ↦ by
    have hM_bound : ∀ k : Fin d, |g i t k + lam t * σ i t k| ≤ G + lam t * B := fun k ↦
      (abs_add_le _ _).trans (add_le_add (hg_bound i t k) (by
        rw [abs_mul, abs_of_nonneg (hlam t)]
        exact mul_le_mul_of_nonneg_left (hσ_bound i t k) (hlam t)))
    have hstep :=
      tdmdStep_one_step_ineq (hbar_pos i t) (g i t) (σ i t) hη (lam t) hM_bound xStar
    have hx_next : x i (t + 1) =
        tdmdStep (gossipAverageSimplex hW (fun j ↦ x j t) i) (g i t) (σ i t) η (lam t) :=
      hx_gossip i t
    rw [← hx_next] at hstep
    have hsq : ((G + lam t * B) ^ 2) / 2 ≤ G ^ 2 + (lam t) ^ 2 * B ^ 2 := by
      nlinarith [sq_nonneg (G - lam t * B)]
    have hquad : (η / 2) * (G + lam t * B) ^ 2 ≤ η * (G ^ 2 + (lam t) ^ 2 * B ^ 2) := by
      rw [show (η / 2) * (G + lam t * B) ^ 2 = η * (((G + lam t * B) ^ 2) / 2) by ring]
      exact mul_le_mul_of_nonneg_left hsq hη.le
    have hs_inner :
        lam t * (∑ k : Fin d, σ i t k * (xStar.weights k -
          (gossipAverageSimplex hW (fun j ↦ x j t) i).weights k)) ≤ 2 * B * lam t := by
      have h_l1 :
          ∑ k : Fin d, |xStar.weights k -
            (gossipAverageSimplex hW (fun j ↦ x j t) i).weights k| ≤ 2 := calc
        ∑ k : Fin d, |xStar.weights k - (gossipAverageSimplex hW (fun j ↦ x j t) i).weights k|
          ≤ ∑ k : Fin d, (xStar.weights k +
              (gossipAverageSimplex hW (fun j ↦ x j t) i).weights k) :=
            Finset.sum_le_sum fun k _ ↦ by
              rw [abs_le]
              constructor <;> linarith [xStar.weights_nonneg k,
                (gossipAverageSimplex hW (fun j ↦ x j t) i).weights_nonneg k]
        _ = 2 := by
            rw [Finset.sum_add_distrib, xStar.total_of_fintype,
              (gossipAverageSimplex hW (fun j ↦ x j t) i).total_of_fintype]
            norm_num
      have hs :
          ∑ k : Fin d, σ i t k * (xStar.weights k -
            (gossipAverageSimplex hW (fun j ↦ x j t) i).weights k) ≤ 2 * B := calc
        ∑ k : Fin d, σ i t k * (xStar.weights k -
            (gossipAverageSimplex hW (fun j ↦ x j t) i).weights k)
          ≤ ∑ k : Fin d, B * |xStar.weights k -
              (gossipAverageSimplex hW (fun j ↦ x j t) i).weights k| :=
            Finset.sum_le_sum fun k _ ↦ (le_abs_self _).trans (by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hσ_bound i t k) (abs_nonneg _))
        _ = B * ∑ k : Fin d, |xStar.weights k -
              (gossipAverageSimplex hW (fun j ↦ x j t) i).weights k| :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ B * 2 := mul_le_mul_of_nonneg_left h_l1 hB
        _ = 2 * B := mul_comm B 2
      exact (mul_le_mul_of_nonneg_left hs (hlam t)).trans_eq (by ring)
    have hsplit_g :
        (∑ k : Fin d, g i t k * ((x i t).weights k - xStar.weights k)) =
        (∑ k : Fin d, g i t k *
          ((x i t).weights k - (gossipAverageSimplex hW (fun j ↦ x j t) i).weights k)) +
        (∑ k : Fin d, (g i t k + lam t * σ i t k) *
          ((gossipAverageSimplex hW (fun j ↦ x j t) i).weights k - xStar.weights k)) +
        lam t * (∑ k : Fin d, σ i t k * (xStar.weights k -
          (gossipAverageSimplex hW (fun j ↦ x j t) i).weights k)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hsub_t := hsubgrad i t
    linarith
  let Φ_net : ℕ → ℝ := fun t ↦ ∑ i : Fin n, discreteKLDiv xStar.weights (x i t).weights
  have hΦ_net_nonneg : 0 ≤ Φ_net T := Finset.sum_nonneg fun i _ ↦
    discreteKLDiv_nonneg xStar.weights_nonneg (fun k ↦ (x i T).weights_nonneg k)
      xStar.total_of_fintype (x i T).total_of_fintype fun k hk ↦ absurd hk (hx_pos i T k).ne'
  have hΦ_net_0 : Φ_net 0 ≤ (n : ℝ) * Real.log d := by
    have hkl_unif : discreteKLDiv xStar.weights (uniformSimplex d).weights ≤ Real.log d := by
      rw [discreteKLDiv_eq_sum]
      have hterm : ∀ k : Fin d,
          xStar.weights k * Real.log (xStar.weights k / (uniformSimplex d).weights k) ≤
            xStar.weights k * Real.log d := fun k ↦ by
        rw [uniformSimplex_weights_apply]
        by_cases hk : xStar.weights k = 0
        · simp [hk]
        · have hk_pos : 0 < xStar.weights k :=
            lt_of_le_of_ne (xStar.weights_nonneg k) (Ne.symm hk)
          refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hk_pos (by positivity)) ?_)
            hk_pos.le
          rw [div_div_eq_mul_div, div_one]
          exact mul_le_of_le_one_left (by positivity) (xStar.weights_apply_le_one k)
      exact (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq
        (by rw [← Finset.sum_mul, xStar.total_of_fintype, one_mul])
    calc Φ_net 0 = ∑ _i : Fin n, discreteKLDiv xStar.weights (uniformSimplex d).weights := by
          simp [Φ_net, hx_init]
      _ ≤ ∑ _i : Fin n, Real.log d := Finset.sum_le_sum fun _ _ ↦ hkl_unif
      _ = (n : ℝ) * Real.log d := by simp [Finset.sum_const, nsmul_eq_mul]
  have hkl_net_step : ∀ t : ℕ,
      (∑ i : Fin n,
        (discreteKLDiv xStar.weights (gossipAverageSimplex hW (fun j ↦ x j t) i).weights -
          discreteKLDiv xStar.weights (x i (t + 1)).weights)) ≤
      Φ_net t - Φ_net (t + 1) := fun t ↦ by
    rw [Finset.sum_sub_distrib]
    have hjensen := sum_discreteKLDiv_gossipAverageSimplex_le hW (fun j ↦ x j t)
      (fun j k ↦ hx_pos j t k) xStar
    dsimp [Φ_net]; linarith
  have htele : ∀ m : ℕ, ∑ t ∈ Finset.range m, (Φ_net t - Φ_net (t + 1)) = Φ_net 0 - Φ_net m :=
    fun m ↦ by induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have hlam_sum := sum_lam_klDrift_eq D κ hT
  have hlam_sq_sum := sum_lam_sq_mul_klDrift_eq D κ B hT
  have hsqrt_div : Real.sqrt (Real.log d / (T : ℝ)) = Real.sqrt (Real.log d) / Real.sqrt T :=
    Real.sqrt_div hlog_pos.le (T : ℝ)
  have hsqrt_prod :
      Real.sqrt (d : ℝ) * Real.sqrt (Real.log d) = Real.sqrt ((d : ℝ) * Real.log d) :=
    (Real.sqrt_mul (Nat.cast_nonneg d) (Real.log d)).symm
  have hsqrt_sum_eq := sum_sqrt_klDrift_eq D T
  let C_cons_G : ℝ := 2 * c_η * Real.sqrt ((d : ℝ) * Real.log d) * G ^ 2
  let C_cons_drift : ℝ := 2 * Real.sqrt 2 * c_η * Real.sqrt ((d : ℝ) * Real.log d) * G * κ * B
  have hcons :
      (∑ t ∈ Finset.range T, ∑ i : Fin n, ∑ k : Fin d,
        g i t k * ((x i t).weights k - (gossipAverageSimplex hW (fun j ↦ x j t) i).weights k)) ≤
        (n : ℝ) * (C_cons_G / γ) * Real.sqrt (T : ℝ) +
          (n : ℝ) * ((C_cons_drift / γ) * klDriftPathLength D T) := by
    have hcons_raw := consensus_inner_sum_le hn T hW hgap g σ x (uniformSimplex d)
      hx_init hη lam hlam hx_gossip hg_bound hσ_bound
    have hsum_lam_eq :
        ∑ t ∈ Finset.range T, (G + lam t * B) =
          (T : ℝ) * G + κ * B * Real.sqrt 2 * klDriftPathLength D T := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.sum_mul]
      dsimp [lam]; rw [hlam_sum, hsqrt_sum_eq]; ring
    have hη_T : η * (T : ℝ) = c_η * Real.sqrt (Real.log d) * Real.sqrt (T : ℝ) := by
      have hdiv : (T : ℝ) / Real.sqrt (T : ℝ) = Real.sqrt (T : ℝ) :=
        div_eq_of_eq_mul hsqrtT_pos.ne' (Real.mul_self_sqrt hT_pos.le).symm
      dsimp [η]; rw [hsqrt_div]
      calc c_η * (Real.sqrt (Real.log d) / Real.sqrt (T : ℝ)) * (T : ℝ)
          = c_η * Real.sqrt (Real.log d) * ((T : ℝ) / Real.sqrt (T : ℝ)) := by ring
        _ = c_η * Real.sqrt (Real.log d) * Real.sqrt (T : ℝ) := by rw [hdiv]
    have hη_le : η ≤ c_η * Real.sqrt (Real.log d) := by
      dsimp [η]; rw [hsqrt_div]
      exact mul_le_mul_of_nonneg_left (div_le_self (Real.sqrt_nonneg _) hsqrtT_ge1) hc_η.le
    have hterm1 :
        (2 * (n : ℝ) * Real.sqrt d * G * η / γ) * ((T : ℝ) * G) =
          (n : ℝ) * (C_cons_G / γ) * Real.sqrt (T : ℝ) := by
      calc (2 * (n : ℝ) * Real.sqrt d * G * η / γ) * ((T : ℝ) * G)
          = (2 * (n : ℝ) * Real.sqrt d * G ^ 2 / γ) * (η * (T : ℝ)) := by ring
        _ = (n : ℝ) * (C_cons_G / γ) * Real.sqrt (T : ℝ) := by
            rw [hη_T]; dsimp [C_cons_G]; rw [← hsqrt_prod]; ring
    have hterm2 :
        (2 * (n : ℝ) * Real.sqrt d * G * η / γ) * (κ * B * Real.sqrt 2 * klDriftPathLength D T) ≤
          (n : ℝ) * ((C_cons_drift / γ) * klDriftPathLength D T) := by
      have hkl_nn : 0 ≤ klDriftPathLength D T := klDriftPathLength_nonneg D T
      have hid :
          (2 * (n : ℝ) * Real.sqrt d * G * η / γ) *
              (κ * B * Real.sqrt 2 * klDriftPathLength D T) =
            η * (2 * (n : ℝ) * Real.sqrt d * G / γ * κ * B * Real.sqrt 2 *
              klDriftPathLength D T) := by ring
      have hid2 :
          (c_η * Real.sqrt (Real.log d)) *
              (2 * (n : ℝ) * Real.sqrt d * G / γ * κ * B * Real.sqrt 2 *
                klDriftPathLength D T) =
            (n : ℝ) * ((C_cons_drift / γ) * klDriftPathLength D T) := by
        dsimp [C_cons_drift]; rw [← hsqrt_prod]; ring
      rw [hid, ← hid2]
      exact mul_le_mul_of_nonneg_right hη_le (by positivity)
    rw [hsum_lam_eq, mul_add] at hcons_raw
    linarith
  have h_eta_terms :
      Real.log d / η + η * ((T : ℝ) * G ^ 2) =
        (1 / c_η + c_η * G ^ 2) * Real.sqrt ((T : ℝ) * Real.log d) := by
    have hsqrt_mul : Real.sqrt ((T : ℝ) * Real.log d) = Real.sqrt T * Real.sqrt (Real.log d) :=
      Real.sqrt_mul hT_pos.le (Real.log d)
    have hsq_T : Real.sqrt T ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
    have hsq_L : Real.sqrt (Real.log d) ^ 2 = Real.log d := Real.sq_sqrt hlog_pos.le
    dsimp [η]; rw [hsqrt_div, hsqrt_mul]
    field_simp [hc_η.ne', hsqrtT_pos.ne', (Real.sqrt_pos.mpr hlog_pos).ne']
    rw [hsq_T, hsq_L]; ring
  have hsum_all :
      (∑ i : Fin n, Optimization.dynamicRegret (f i) (x i) (fun _ ↦ xStar) T) ≤
        (n : ℝ) *
          ((((1 / c_η + c_η * G ^ 2) * Real.sqrt (Real.log d) + C_cons_G) / γ) *
              Real.sqrt (T : ℝ) +
            c_η * Real.sqrt (Real.log d / (T : ℝ)) * κ ^ 2 * B ^ 2 *
              (∑ t ∈ Finset.range (T - 1), klDrift D t) +
            (2 * Real.sqrt 2 * (1 + c_η * Real.sqrt ((d : ℝ) * Real.log d) * G / γ) * κ * B) *
              klDriftPathLength D T) := by
    have hstep_sum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦
      Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hagent_step i t
    rw [Finset.sum_comm] at hstep_sum
    have hbase_nn : 0 ≤ (1 / c_η + c_η * G ^ 2) * Real.sqrt ((T : ℝ) * Real.log d) := by
      positivity
    have hγ_scale :
        (1 / c_η + c_η * G ^ 2) * Real.sqrt ((T : ℝ) * Real.log d) ≤
          ((1 / c_η + c_η * G ^ 2) * Real.sqrt ((T : ℝ) * Real.log d)) / γ :=
      le_div_self hbase_nn hγ0 hγ1
    have hsqrt_T_log :
        Real.sqrt ((T : ℝ) * Real.log d) = Real.sqrt (T : ℝ) * Real.sqrt (Real.log d) :=
      Real.sqrt_mul hT_pos.le (Real.log d)
    have hkl_tot :
        (∑ t ∈ Finset.range T, ∑ i : Fin n,
          (discreteKLDiv xStar.weights (gossipAverageSimplex hW (fun j ↦ x j t) i).weights -
            discreteKLDiv xStar.weights (x i (t + 1)).weights)) / η ≤
          ((n : ℝ) * Real.log d) / η := by
      refine div_le_div_of_nonneg_right ?_ hη.le
      calc
        ∑ t ∈ Finset.range T, ∑ i : Fin n,
            (discreteKLDiv xStar.weights (gossipAverageSimplex hW (fun j ↦ x j t) i).weights -
              discreteKLDiv xStar.weights (x i (t + 1)).weights)
          ≤ ∑ t ∈ Finset.range T, (Φ_net t - Φ_net (t + 1)) :=
            Finset.sum_le_sum fun t _ ↦ hkl_net_step t
        _ = Φ_net 0 - Φ_net T := htele T
        _ ≤ (n : ℝ) * Real.log d := by linarith
    calc
      (∑ i : Fin n, Optimization.dynamicRegret (f i) (x i) (fun _ ↦ xStar) T)
        ≤ ∑ t ∈ Finset.range T, ∑ i : Fin n,
            ((∑ k : Fin d, g i t k *
              ((x i t).weights k - (gossipAverageSimplex hW (fun j ↦ x j t) i).weights k)) +
            (discreteKLDiv xStar.weights (gossipAverageSimplex hW (fun j ↦ x j t) i).weights -
              discreteKLDiv xStar.weights (x i (t + 1)).weights) / η +
            η * (G ^ 2 + (lam t) ^ 2 * B ^ 2) + 2 * B * lam t) := hstep_sum
      _ = (∑ t ∈ Finset.range T, ∑ i : Fin n, ∑ k : Fin d,
            g i t k * ((x i t).weights k - (gossipAverageSimplex hW (fun j ↦ x j t) i).weights k)) +
          (∑ t ∈ Finset.range T, ∑ i : Fin n,
            (discreteKLDiv xStar.weights (gossipAverageSimplex hW (fun j ↦ x j t) i).weights -
              discreteKLDiv xStar.weights (x i (t + 1)).weights)) / η +
          (n : ℝ) * (η * ((T : ℝ) * G ^ 2) + η * (∑ t ∈ Finset.range T, (lam t) ^ 2 * B ^ 2) +
            2 * B * (∑ t ∈ Finset.range T, lam t)) := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
            mul_add]
          ring
      _ ≤ (n : ℝ) * (C_cons_G / γ) * Real.sqrt (T : ℝ) +
          (n : ℝ) * ((C_cons_drift / γ) * klDriftPathLength D T) +
          (n : ℝ) * (Real.log d / η + η * ((T : ℝ) * G ^ 2)) +
          (n : ℝ) * (c_η * Real.sqrt (Real.log d / (T : ℝ)) * κ ^ 2 * B ^ 2 *
            (∑ t ∈ Finset.range (T - 1), klDrift D t)) +
          (n : ℝ) * ((2 * Real.sqrt 2 * κ * B) * klDriftPathLength D T) := by
          have hlam_eq1 :
              η * (∑ t ∈ Finset.range T, (lam t) ^ 2 * B ^ 2) =
                c_η * Real.sqrt (Real.log d / (T : ℝ)) * κ ^ 2 * B ^ 2 *
                  (∑ t ∈ Finset.range (T - 1), klDrift D t) := by
            dsimp [lam]; rw [hlam_sq_sum]; dsimp [η]; ring
          have hlam_eq2 : 2 * B * (∑ t ∈ Finset.range T, lam t) =
              (2 * Real.sqrt 2 * κ * B) * klDriftPathLength D T := by
            dsimp [lam]; rw [hlam_sum, hsqrt_sum_eq]; ring
          rw [hlam_eq1, hlam_eq2]
          have hrhs_dist :
              (n : ℝ) * (Real.log d / η + η * ((T : ℝ) * G ^ 2)) +
                (n : ℝ) * (c_η * Real.sqrt (Real.log d / (T : ℝ)) * κ ^ 2 * B ^ 2 *
                  (∑ t ∈ Finset.range (T - 1), klDrift D t)) +
                (n : ℝ) * ((2 * Real.sqrt 2 * κ * B) * klDriftPathLength D T) =
              ((n : ℝ) * Real.log d) / η +
                (n : ℝ) * (η * ((T : ℝ) * G ^ 2) +
                  c_η * Real.sqrt (Real.log d / (T : ℝ)) * κ ^ 2 * B ^ 2 *
                    (∑ t ∈ Finset.range (T - 1), klDrift D t) +
                  (2 * Real.sqrt 2 * κ * B) * klDriftPathLength D T) := by ring
          linarith [hcons, hkl_tot]
      _ ≤ (n : ℝ) *
            ((((1 / c_η + c_η * G ^ 2) * Real.sqrt (Real.log d) + C_cons_G) / γ) *
                Real.sqrt (T : ℝ) +
              c_η * Real.sqrt (Real.log d / (T : ℝ)) * κ ^ 2 * B ^ 2 *
                (∑ t ∈ Finset.range (T - 1), klDrift D t) +
              (2 * Real.sqrt 2 * (1 + c_η * Real.sqrt ((d : ℝ) * Real.log d) * G / γ) * κ * B) *
                klDriftPathLength D T) := by
          rw [h_eta_terms]
          have hmul_γ := mul_le_mul_of_nonneg_left hγ_scale hn_pos.le
          have h_eq_rhs :
              (n : ℝ) * (C_cons_G / γ) * Real.sqrt (T : ℝ) +
                (n : ℝ) * ((C_cons_drift / γ) * klDriftPathLength D T) +
                (n : ℝ) * (((1 / c_η + c_η * G ^ 2) * Real.sqrt ((T : ℝ) * Real.log d)) / γ) +
                (n : ℝ) * (c_η * Real.sqrt (Real.log d / (T : ℝ)) * κ ^ 2 * B ^ 2 *
                  (∑ t ∈ Finset.range (T - 1), klDrift D t)) +
                (n : ℝ) * ((2 * Real.sqrt 2 * κ * B) * klDriftPathLength D T) =
              (n : ℝ) *
                ((((1 / c_η + c_η * G ^ 2) * Real.sqrt (Real.log d) + C_cons_G) / γ) *
                    Real.sqrt (T : ℝ) +
                  c_η * Real.sqrt (Real.log d / (T : ℝ)) * κ ^ 2 * B ^ 2 *
                    (∑ t ∈ Finset.range (T - 1), klDrift D t) +
                  (2 * Real.sqrt 2 * (1 + c_η * Real.sqrt ((d : ℝ) * Real.log d) * G / γ) *
                    κ * B) * klDriftPathLength D T) := by
            dsimp [C_cons_drift]; rw [hsqrt_T_log]; ring
          linarith
  rw [one_div, inv_mul_le_iff₀ hn_pos]
  simpa [C_cons_G] using hsum_all

/-- Corollary of `distributed_tdmd_regret`
in the sublinear drift regime `klDriftPathLength D T ≤ C_drift √T`: collapses the quadratic drift
sum via `sum_klDrift_le_sqrt_two_mul_pathLength` and bounds the consensus drift term using
`hdrift_sublin`, yielding `(1 / n) ∑_{i : Fin n} Reg_T^{(i)} ≤ (C₀ / γ) √T + C₁ S_T`. -/
theorem distributed_tdmd_regret_of_sublinear_drift {n d : ℕ} [NeZero d] (hn : 1 ≤ n) (hd : 2 ≤ d)
    {T : ℕ} (hT : 1 ≤ T)
    {𝓩 : Type*} [MeasurableSpace 𝓩]
    (D : ℕ → Measure 𝓩)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n))
    {γ : ℝ} (hgap : HasSpectralGap W γ)
    (f : Fin n → ℕ → StdSimplex ℝ (Fin d) → ℝ)
    (g σ : Fin n → ℕ → Fin d → ℝ)
    (x : Fin n → ℕ → StdSimplex ℝ (Fin d))
    (xStar : StdSimplex ℝ (Fin d))
    {G B κ c_η C_drift : ℝ}
    (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hc_η : 0 < c_η)
    (hg_bound : ∀ i t k, |g i t k| ≤ G) (hσ_bound : ∀ i t k, |σ i t k| ≤ B)
    (hdrift_sublin : klDriftPathLength D T ≤ C_drift * Real.sqrt (T : ℝ))
    (hx_init : ∀ i : Fin n, x i 0 = uniformSimplex d)
    (hx_gossip : ∀ i t,
      x i (t + 1) =
        gossipTdmdStep hW (fun j ↦ x j t) (fun j ↦ g j t) (fun j ↦ σ j t)
          (c_η * Real.sqrt (Real.log d / (T : ℝ)))
          (if t = 0 then 0 else κ * Real.sqrt (klDrift D (t - 1))) i)
    (hsubgrad : ∀ i t,
      f i t (x i t) - f i t xStar ≤
        ∑ k : Fin d, g i t k * ((x i t).weights k - xStar.weights k)) :
    (1 / (n : ℝ)) * (∑ i : Fin n, Optimization.dynamicRegret (f i) (x i) (fun _ ↦ xStar) T) ≤
      (((1 / c_η + c_η * G ^ 2) * Real.sqrt (Real.log d) +
          2 * c_η * Real.sqrt ((d : ℝ) * Real.log d) * G ^ 2 +
          2 * Real.sqrt 2 * c_η * Real.sqrt ((d : ℝ) * Real.log d) * G * κ * B * C_drift) / γ) *
        Real.sqrt (T : ℝ) +
        (Real.sqrt 2 * (2 + Real.sqrt 2 * c_η * κ * B * C_drift * Real.sqrt (Real.log d)) *
          κ * B) * klDriftPathLength D T := by
  have hbase := distributed_tdmd_regret hn hd hT D hW hgap f g σ x xStar hB hκ hc_η
    hg_bound hσ_bound hx_init hx_gossip hsubgrad
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hG_nn : 0 ≤ G := (abs_nonneg _).trans (hg_bound ⟨0, hn⟩ 0 ⟨0, NeZero.pos d⟩)
  have hγ0 : 0 < γ := hgap.1
  have hquad_drift :
      c_η * Real.sqrt (Real.log d / (T : ℝ)) * κ ^ 2 * B ^ 2 *
          (∑ t ∈ Finset.range (T - 1), klDrift D t) ≤
        (2 * c_η * κ ^ 2 * B ^ 2 * C_drift * Real.sqrt (Real.log d)) * klDriftPathLength D T := by
    have hsum_sq := sum_klDrift_le_sqrt_two_mul_pathLength D T
    have hsum_sqrt_eq := sum_sqrt_klDrift_eq D T
    have hsum_sqrt_nonneg : 0 ≤ ∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t) :=
      Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    have h1 := mul_le_mul_of_nonneg_left
      (hsum_sq.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdrift_sublin (Real.sqrt_nonneg _)) hsum_sqrt_nonneg))
      (by positivity : 0 ≤ c_η * Real.sqrt (Real.log d / (T : ℝ)) * κ ^ 2 * B ^ 2)
    have hsqrt_div : Real.sqrt (Real.log d / (T : ℝ)) = Real.sqrt (Real.log d) / Real.sqrt T :=
      Real.sqrt_div hlog_pos.le (T : ℝ)
    have h2sq : Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    have hid :
        c_η * Real.sqrt (Real.log d / (T : ℝ)) * κ ^ 2 * B ^ 2 *
            (Real.sqrt 2 * (C_drift * Real.sqrt (T : ℝ)) *
              (∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t))) =
          (2 * c_η * κ ^ 2 * B ^ 2 * C_drift * Real.sqrt (Real.log d)) *
            klDriftPathLength D T := by
      rw [hsum_sqrt_eq, hsqrt_div]
      calc c_η * (Real.sqrt (Real.log d) / Real.sqrt T) * κ ^ 2 * B ^ 2 *
              (Real.sqrt 2 * (C_drift * Real.sqrt (T : ℝ)) * (Real.sqrt 2 * klDriftPathLength D T))
          = (Real.sqrt 2 * Real.sqrt 2) * c_η * κ ^ 2 * B ^ 2 * C_drift *
              Real.sqrt (Real.log d) * (Real.sqrt (T : ℝ) / Real.sqrt (T : ℝ)) *
              klDriftPathLength D T := by ring
        _ = (2 * c_η * κ ^ 2 * B ^ 2 * C_drift * Real.sqrt (Real.log d)) *
              klDriftPathLength D T := by rw [h2sq, div_self hsqrtT_pos.ne']; ring
    exact h1.trans_eq hid
  have hcons_drift :
      (2 * Real.sqrt 2 * c_η * Real.sqrt ((d : ℝ) * Real.log d) * G * κ * B / γ) *
          klDriftPathLength D T ≤
        ((2 * Real.sqrt 2 * c_η * Real.sqrt ((d : ℝ) * Real.log d) * G * κ * B * C_drift) / γ) *
          Real.sqrt (T : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hdrift_sublin
      (by positivity : 0 ≤ 2 * Real.sqrt 2 * c_η * Real.sqrt ((d : ℝ) * Real.log d) *
        G * κ * B / γ)
    exact hmul.trans_eq (by ring)
  have hsplit :
      (2 * Real.sqrt 2 * (1 + c_η * Real.sqrt ((d : ℝ) * Real.log d) * G / γ) * κ * B) *
          klDriftPathLength D T =
        (2 * Real.sqrt 2 * κ * B) * klDriftPathLength D T +
          (2 * Real.sqrt 2 * c_η * Real.sqrt ((d : ℝ) * Real.log d) * G * κ * B / γ) *
            klDriftPathLength D T := by ring
  have h2sq : Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hrhs_eq :
      (((1 / c_η + c_η * G ^ 2) * Real.sqrt (Real.log d) +
          2 * c_η * Real.sqrt ((d : ℝ) * Real.log d) * G ^ 2) / γ) * Real.sqrt (T : ℝ) +
        ((2 * Real.sqrt 2 * c_η * Real.sqrt ((d : ℝ) * Real.log d) * G * κ * B * C_drift) / γ) *
          Real.sqrt (T : ℝ) +
        (2 * c_η * κ ^ 2 * B ^ 2 * C_drift * Real.sqrt (Real.log d)) * klDriftPathLength D T +
        (2 * Real.sqrt 2 * κ * B) * klDriftPathLength D T =
      (((1 / c_η + c_η * G ^ 2) * Real.sqrt (Real.log d) +
          2 * c_η * Real.sqrt ((d : ℝ) * Real.log d) * G ^ 2 +
          2 * Real.sqrt 2 * c_η * Real.sqrt ((d : ℝ) * Real.log d) * G * κ * B * C_drift) / γ) *
        Real.sqrt (T : ℝ) +
        (Real.sqrt 2 * (2 + Real.sqrt 2 * c_η * κ * B * C_drift * Real.sqrt (Real.log d)) *
          κ * B) * klDriftPathLength D T := by
    rw [show (2 : ℝ) * c_η * κ ^ 2 * B ^ 2 * C_drift * Real.sqrt (Real.log d) =
        (Real.sqrt 2 * Real.sqrt 2) * c_η * κ ^ 2 * B ^ 2 * C_drift *
          Real.sqrt (Real.log d) by rw [h2sq]]
    ring
  linarith

/-- Dynamic-regret counterexample for distributed gossip TD-MD: specializing
`tdmd_dynamic_regret_counterexample` to the `n = 2`
connected network `W = !![1 / 2, 1 / 2; 1 / 2, 1 / 2]` (`W ∈ doublyStochastic ℝ (Fin 2)`,
`HasSpectralGap W 1`), without additional structure or an explicit comparator path-length term, the
average dynamic regret over `Fin 2` strictly exceeds
`C₀ √T / γ + C₁ S_T + C₂ κ B ∑_{t < T - 1} √ε_{t+1}` for any claimed universal constants
`C₀, C₁, C₂ : ℝ` (and any `G > 0`, `B ≥ 0`, `κ ≥ 0`, `c_η > 0`). -/
theorem distributed_tdmd_dynamic_regret_counterexample :
    ∀ {G B κ c_η : ℝ}, 0 < G → 0 ≤ B → 0 ≤ κ → 0 < c_η → ∀ C₀ C₁ C₂ : ℝ,
      let W : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]
      let γ : ℝ := 1
      ∃ (T : ℕ) (D : ℕ → Measure Bool) (ell : StdSimplex ℝ (Fin 2) → Bool → ℝ)
        (f : Fin 2 → ℕ → StdSimplex ℝ (Fin 2) → ℝ)
        (g σ : Fin 2 → ℕ → Fin 2 → ℝ) (x : Fin 2 → ℕ → StdSimplex ℝ (Fin 2))
        (xStar : ℕ → StdSimplex ℝ (Fin 2)) (hW : W ∈ doublyStochastic ℝ (Fin 2)),
        1 ≤ T ∧
        HasSpectralGap W γ ∧
        (∀ t, IsProbabilityMeasure (D t)) ∧
        (∀ t, klDiv (D (t + 1)) (D t) ≠ ∞) ∧
        (∀ p, Measurable (ell p)) ∧
        (∀ p z, ell p z ∈ Icc (0 : ℝ) 1) ∧
        (∀ i t, f i t = expectedLoss ell (D t)) ∧
        (∀ i t p q, |f i t p - f i t q| ≤ G * ∑ k : Fin 2, |p.weights k - q.weights k|) ∧
        (∀ i, IsConvexLipschitzLoss Set.univ G
          (fun t (p : Fin 2 → ℝ) ↦ ∑ k : Fin 2, g i t k * p k)) ∧
        (∀ i t (p : StdSimplex ℝ (Fin 2)), f i t p = ∑ k : Fin 2, g i t k * p.weights k) ∧
        (∀ i t, IsMinOn (f i t) Set.univ (xStar t)) ∧
        (∀ i t (p u : StdSimplex ℝ (Fin 2)),
          f i t p - f i t u = ∑ k : Fin 2, g i t k * (p.weights k - u.weights k)) ∧
        (∀ i t k, |g i t k| ≤ G) ∧
        (∀ i t k, |σ i t k| ≤ B) ∧
        (∀ i : Fin 2, x i 0 = uniformSimplex 2) ∧
        (∀ i t,
          x i (t + 1) =
            gossipTdmdStep hW (fun j ↦ x j t) (fun j ↦ g j t) (fun j ↦ σ j t)
              (c_η * Real.sqrt (Real.log 2 / (T : ℝ)))
              (if t = 0 then 0 else κ * Real.sqrt (klDrift D (t - 1))) i) ∧
        C₀ * Real.sqrt (T : ℝ) / γ + C₁ * klDriftPathLength D T +
          C₂ * κ * B * (∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t)) <
          (1 / (2 : ℝ)) *
            (∑ i : Fin 2, Optimization.dynamicRegret (f i) (x i) xStar T) := by
  intro G B κ c_η hG hB hκ hc_η C₀ C₁ C₂
  dsimp only
  let W : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]
  have hW : W ∈ doublyStochastic ℝ (Fin 2) := mem_doublyStochastic_iff_sum.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [W],
      fun i ↦ by fin_cases i <;> (simp [W, Fin.sum_univ_two]; norm_num),
      fun j ↦ by fin_cases j <;> (simp [W, Fin.sum_univ_two]; norm_num)⟩
  have hgap : HasSpectralGap W 1 := by
    refine ⟨zero_lt_one, le_rfl, fun v hv ↦ ?_⟩
    rw [Fin.sum_univ_two] at hv
    have hmul : ∀ i : Fin 2, ∑ j : Fin 2, W i j * v j = 0 := fun i ↦ by
      fin_cases i <;> simp [W, Fin.sum_univ_two] <;> linarith
    simp [hmul]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsqrt_log2_pos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2_pos
  obtain ⟨T, D, ell, g₀, σ₀, xStar, hT, hD, hfin, hmeas, hell1, hlip_exp, hlip_g,
    hexp, hmin, hsubg, hg_bound, hσ_bound, hlt⟩ :=
    tdmd_dynamic_regret_counterexample hG hB hκ hc_η
      (C₀ / Real.sqrt (Real.log 2)) (C₁ / G) C₂
  let η : ℝ := c_η * Real.sqrt (Real.log 2 / (T : ℝ))
  let lam : ℕ → ℝ := fun s ↦ if s = 0 then 0 else κ * Real.sqrt (klDrift D (s - 1))
  let f : Fin 2 → ℕ → StdSimplex ℝ (Fin 2) → ℝ := fun _ t ↦ expectedLoss ell (D t)
  let g : Fin 2 → ℕ → Fin 2 → ℝ := fun _ ↦ g₀
  let σ : Fin 2 → ℕ → Fin 2 → ℝ := fun _ ↦ σ₀
  let traj : ℕ → Fin 2 → StdSimplex ℝ (Fin 2) :=
    Nat.rec (fun _ ↦ uniformSimplex 2) fun t prev i ↦
      gossipTdmdStep hW prev (fun j ↦ g j t) (fun j ↦ σ j t) η (lam t) i
  let x : Fin 2 → ℕ → StdSimplex ℝ (Fin 2) := fun i t ↦ traj t i
  have hgossip_avg : ∀ (y : StdSimplex ℝ (Fin 2)) (i : Fin 2),
      gossipAverageSimplex hW (fun _ ↦ y) i = y := fun y i ↦ by
    ext k
    rw [gossipAverageSimplex_weights_apply, ← Finset.sum_mul,
      doublyStochastic_row_sum hW i, one_mul]
  have hx_eq : ∀ i t,
      x i t = tdmdTrajectory (uniformSimplex 2) g₀ σ₀ (fun _ ↦ η) lam t := by
    intro i t
    induction t generalizing i with
    | zero => rfl
    | succ t ih =>
      have hprev : (fun j : Fin 2 ↦ traj t j) =
          fun _ ↦ tdmdTrajectory (uniformSimplex 2) g₀ σ₀ (fun _ ↦ η) lam t :=
        funext ih
      change gossipTdmdStep hW (fun j ↦ traj t j) (fun j ↦ g j t) (fun j ↦ σ j t) η
          (lam t) i =
        tdmdStep (tdmdTrajectory (uniformSimplex 2) g₀ σ₀ (fun _ ↦ η) lam t)
          (g₀ t) (σ₀ t) η (lam t)
      simp only [gossipTdmdStep, hprev, hgossip_avg, g, σ]
  have hx_fun : ∀ i : Fin 2, x i = tdmdTrajectory (uniformSimplex 2) g₀ σ₀ (fun _ ↦ η) lam :=
    fun i ↦ funext (hx_eq i)
  refine ⟨T, D, ell, f, g, σ, x, xStar, hW, hT, hgap, hD, hfin, hmeas, hell1,
    fun _ _ ↦ rfl, fun _ ↦ hlip_exp, fun _ ↦ hlip_g, fun _ ↦ hexp, fun _ ↦ hmin,
    fun _ ↦ hsubg, fun _ ↦ hg_bound, fun _ ↦ hσ_bound, fun _ ↦ rfl, fun _ _ ↦ rfl, ?_⟩
  have hrhs :
      (1 / (2 : ℝ)) * (∑ i : Fin 2, Optimization.dynamicRegret (f i) (x i) xStar T) =
        Optimization.dynamicRegret (fun t ↦ expectedLoss ell (D t))
          (tdmdTrajectory (uniformSimplex 2) g₀ σ₀ (fun _ ↦ η) lam) xStar T := by
    simp_rw [hx_fun, f]
    rw [Fin.sum_univ_two]
    ring
  have hlhs :
      C₀ * Real.sqrt (T : ℝ) / (1 : ℝ) + C₁ * klDriftPathLength D T +
          C₂ * κ * B * (∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t)) =
        (C₀ / Real.sqrt (Real.log 2)) * Real.sqrt ((T : ℝ) * Real.log 2) +
          (C₁ / G) * G * klDriftPathLength D T +
          C₂ * κ * B * (∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t)) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg T)]
    field_simp [hsqrt_log2_pos.ne', hG.ne']
  rw [hrhs, hlhs]
  exact hlt

end Papers.arxiv_2510_15222

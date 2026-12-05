module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Alcala, Yat Tin Chow, Mahesh Sunkula,
   "Stochastic Moving Anchor Algorithms and a Popov's Scheme with Moving Anchor",
   arXiv:2506.07290, https://arxiv.org/abs/2506.07290. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07290.StochasticEAGV
public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund

import Mathlib.Analysis.PSeries

/-!
# Stochastic Moving-Anchor EAG-V: Variance Summability, Supermartingale & Convergence Rates

This module completes the core convergence analysis of Section 4 of Alcala, Chow, and Sunkula,
*Stochastic Moving Anchor Algorithms and a Popov's Scheme with Moving Anchor*
(`arXiv:2506.07290v1`), in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2506_07290.SatisfiesSummabilityCondition`,
  `Papers.arxiv_2506_07290.condExp_half_condition_sq_eq`: Condition 4.1 (`\eqref{summ_cond_1}`,
  `\eqref{summ_cond_2}`) controlling `(C_G(z^k) - 1) ‖G(z^k)‖^2` and
  `𝔼[(C_G(z^{k+1/2}) - 1) ‖G(z^{k+1/2})‖^2 | ℱ^k]` by `C₁ / (k + 1)^4` and `C₂ / (k + 1)^4`.
- `Papers.arxiv_2506_07290.stochEagvVarError`,
  `Papers.arxiv_2506_07290.stochEagvRepairedVarError`,
  `Papers.arxiv_2506_07290.summable_stochEagvVarError`,
  `summable_stochEagvRepairedVarError`: Lemma 4.7, establishing summability of both the original
  and repaired
  variance error series under Condition 4.1.
- `Papers.arxiv_2506_07290.smct`: Theorem 4.6, the Robbins–Siegmund
  almost-supermartingale convergence theorem derived from
  `MeasureTheory.IsAlmostSupermartingale.ae_summable_and_exists_tendsto`.
- `Papers.arxiv_2506_07290.stochastic_lyapunov_convergence_repaired`,
  `Papers.arxiv_2506_07290.theorem_4_8_counterexample_without_c_inf_bound`: repaired Theorem 4.8
  (almost-sure convergence of `V_k` to a finite nonnegative random variable when `1 ≤ c_∞ * α_∞`)
  together with a 2D counterexample showing `V_k` can remain strictly negative when
  `1 ≤ c_∞ * α_∞` is omitted.
- `Papers.arxiv_2506_07290.integral_stochEagvLyapunovProc_le`,
  `Papers.arxiv_2506_07290.stochastic_eagv_convergence_expectation`,
  `Papers.arxiv_2506_07290.stochastic_eagv_convergence_rate_of_summabilityCondition`: repaired
  Theorem 4.9 in expectation (`𝔼[‖G(z^k)‖^2] = O(1 / k^2)`).

## Source correspondence

Anchored to `main.tex` (`arXiv:2506.07290v1`):

- Condition 4.1 (`\label{summability_condition}`,
  lines 259–266): `SatisfiesSummabilityCondition`, `condExp_half_condition_sq_eq`.
- Theorem 4.6 (`\label{smct}`, lines 561–566): `smct`.
- Lemma 4.7 (`\label{summability_lemma}`, lines 570–600): `stochEagvVarError`,
  `stochEagvRepairedVarError`, `summable_stochEagvVarError`, `summable_stochEagvRepairedVarError`.
- Theorem 4.8 (lines 602–611): `stochastic_lyapunov_convergence_repaired`,
  `theorem_4_8_counterexample_without_c_inf_bound`.
- Theorem 4.9 (lines 615–646): `integral_stochEagvLyapunovProc_le`,
  `stochastic_eagv_convergence_expectation`,
  `stochastic_eagv_convergence_rate_of_summabilityCondition`.

## Formalization notes

1. In Theorem 4.8 (`main.tex`, `arXiv:2506.07290v1`, lines
   602–611), applying Theorem 4.6 to `P^k = V_k` requires `V_k ≥ 0`, which is
   guaranteed under the Section 3 condition `c_∞ ≥ 1 / α_∞`
   (`1 ≤ eagvCInf c₀ δ * eagvAlphaInf R α₀`) included in `stochastic_lyapunov_convergence_repaired`;
   `theorem_4_8_counterexample_without_c_inf_bound` gives a 2D example with `V_k < 0` for all
   `k ≥ 1` when `1 ≤ c_∞ * α_∞` is omitted.
2. In Theorem 4.9 (`main.tex`, `arXiv:2506.07290v1`, lines
   615–646), line 627 uses `\eqref{difference_bound}` pathwise (`V_k ≤ V_0 + sum(k - 1)`), whereas
   taking total expectation yields the `O(1 / k^2)` convergence bound formalized in
   `stochastic_eagv_convergence_rate_of_summabilityCondition`; see
   `Papers.arxiv_2506_07290.StochasticCounterexamples`
   (`theorem_4_9_step_one_lyapunov_pathwise_counterexample`) for a 2D realization where the
   pathwise inequality does not hold.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2506_07290

/-! ### Condition 4.1 and Lemma 4.7: Summability of Variances -/

section VarianceSummability

variable {Ω : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

/-- Condition 4.1 (`\label{summability_condition}`, equations `(4.2)`–`(4.3)`): along the
stochastic moving-anchor EAG-V trajectory `st = stochEagvTrajectory O α₀ c₀ δ z₀ zBar₀ idx`, the
condition-number weighted squared operator norms `(C_G(z^k) - 1) ‖G(z^k)‖^2` and
`𝔼[(C_G(z^{k+1/2}) - 1) ‖G(z^{k+1/2})‖^2 | z^k, z̄^k]` decay at least as fast as
`C₁ / (k + 1)^4` and `C₂ / (k + 1)^4` for fixed positive constants `C₁, C₂ > 0`. -/
def SatisfiesSummabilityCondition (O : StochasticOracle H N) (α₀ c₀ : ℝ) (δ : ℕ → ℝ)
    (z₀ zBar₀ : H) (idx : ℕ → Ω → Fin N × Fin N × Fin N) (C₁ C₂ : ℝ) : Prop :=
  0 < C₁ ∧ 0 < C₂ ∧
    (∀ k : ℕ, ∀ ω : Ω,
      let st := stochEagvTrajectory O α₀ c₀ δ z₀ zBar₀ idx k ω
      (O.C_G st.1 - 1) * ‖O.G st.1‖ ^ 2 ≤ C₁ / ((k : ℝ) + 1) ^ 4) ∧
    (∀ k : ℕ, ∀ ω : Ω,
      let st := stochEagvTrajectory O α₀ c₀ δ z₀ zBar₀ idx k ω
      ((N : ℝ)⁻¹ * ∑ i₁ : Fin N,
        let zh := stochEagvHalf O.comp (eagvAlpha O.R α₀ k) (stdBeta k) st.1 st.2 i₁
        (O.C_G zh - 1) * ‖O.G zh‖ ^ 2) ≤ C₂ / ((k : ℝ) + 1) ^ 4)

/-- Bridge between the conditional expectation `μ[(C_G(z^{k+1/2}) - 1) ‖G(z^{k+1/2})‖^2 | ℱ^k]`
and the discrete conditional average over `i₁ : Fin N` in `SatisfiesSummabilityCondition` under
`IsIIDUniformTriples`. -/
theorem condExp_half_condition_sq_eq {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (O : StochasticOracle H N) (α₀ c₀ : ℝ) (δ : ℕ → ℝ)
    (z₀ zBar₀ : H) {idx : ℕ → Ω → Fin N × Fin N × Fin N}
    (hidx : IsIIDUniformTriples idx μ) (k : ℕ) :
    μ[(fun ω ↦
        let zh := stochEagvIterHalf O.comp (eagvAlpha O.R α₀) stdBeta
          (stochEagvGamma O.K_G_bar (eagvB stdBeta) (eagvC c₀ δ) δ) z₀ zBar₀ idx k ω
        (O.C_G zh - 1) * ‖O.G zh‖ ^ 2) |
      stochEagvFiltration idx hidx.measurable k] =ᵐ[μ]
    fun ω ↦
      let st := stochEagvTrajectory O α₀ c₀ δ z₀ zBar₀ idx k ω
      (N : ℝ)⁻¹ * ∑ i₁ : Fin N,
        let zh := stochEagvHalf O.comp (eagvAlpha O.R α₀ k) (stdBeta k) st.1 st.2 i₁
        (O.C_G zh - 1) * ‖O.G zh‖ ^ 2 := by
  let α := eagvAlpha O.R α₀
  let γ := stochEagvGamma O.K_G_bar (eagvB stdBeta) (eagvC c₀ δ) δ
  let f : H × H → (Fin N × Fin N × Fin N) → ℝ := fun p t ↦
    let zh := stochEagvHalf O.comp (α k) (stdBeta k) p.1 p.2 t.1
    (O.C_G zh - 1) * ‖O.G zh‖ ^ 2
  have hcond := condExp_comp_stochEagvIter_idx O.hN_pos O.comp α stdBeta γ z₀ zBar₀ hidx k f
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr O.hN_pos.ne'
  filter_upwards [hcond] with ω hω
  have hsum :
      (∑ t : Fin N × Fin N × Fin N,
          f (stochEagvTrajectory O α₀ c₀ δ z₀ zBar₀ idx k ω) t) =
        ((N : ℝ) ^ 2) * ∑ i₁ : Fin N,
          f (stochEagvTrajectory O α₀ c₀ δ z₀ zBar₀ idx k ω)
            (i₁, ⟨0, O.hN_pos⟩, ⟨0, O.hN_pos⟩) := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i₁ : Fin N,
        (∑ p : Fin N × Fin N,
          f (stochEagvTrajectory O α₀ c₀ δ z₀ zBar₀ idx k ω) (i₁, p.1, p.2)) =
          ((N : ℝ) ^ 2) *
            f (stochEagvTrajectory O α₀ c₀ δ z₀ zBar₀ idx k ω)
              (i₁, ⟨0, O.hN_pos⟩, ⟨0, O.hN_pos⟩) := by
      intro i₁
      dsimp only [f]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul]
      have hsq : (((N * N : ℕ) : ℝ)) = (N : ℝ) ^ 2 := by push_cast; ring
      rw [hsq]
    simp_rw [hinner, ← Finset.mul_sum]
  change μ[fun ω' ↦ f (stochEagvIter O.comp α stdBeta γ z₀ zBar₀ idx k ω') (idx k ω') |
      stochEagvFiltration idx hidx.measurable k] ω = _
  rw [hω]
  change ((N : ℝ) ^ 3)⁻¹ *
      ∑ t : Fin N × Fin N × Fin N, f (stochEagvTrajectory O α₀ c₀ δ z₀ zBar₀ idx k ω) t = _
  rw [hsum]
  dsimp only [f, α]
  field_simp

/-- Original variance error process `W_k` from Lemma 4.7:
`2 * A_k * α_k * R * (Var(z^k) + 𝔼[Var(z^{k+1/2}) | z^k, z̄^k] / (1 - β_k))`. -/
def stochEagvVarError (O : StochasticOracle H N) (α₀ c₀ : ℝ) (δ : ℕ → ℝ) (z₀ zBar₀ : H)
    (idx : ℕ → Ω → Fin N × Fin N × Fin N) (k : ℕ) (ω : Ω) : ℝ :=
  let α := eagvAlpha O.R α₀
  let A := eagvA α stdBeta
  let st := stochEagvTrajectory O α₀ c₀ δ z₀ zBar₀ idx k ω
  2 * A k * α k * O.R *
    (oracleVar O st.1 + stochEagvHalfCondVar O α₀ c₀ δ z₀ zBar₀ idx k ω / (1 - stdBeta k))

/-- Definitional unfolding of `stochEagvVarError`. -/
@[simp, grind =]
theorem stochEagvVarError_def (O : StochasticOracle H N) (α₀ c₀ : ℝ) (δ : ℕ → ℝ) (z₀ zBar₀ : H)
    (idx : ℕ → Ω → Fin N × Fin N × Fin N) (k : ℕ) (ω : Ω) :
    stochEagvVarError O α₀ c₀ δ z₀ zBar₀ idx k ω =
      2 * eagvA (eagvAlpha O.R α₀) stdBeta k * eagvAlpha O.R α₀ k * O.R *
        (oracleVar O (stochEagvTrajectory O α₀ c₀ δ z₀ zBar₀ idx k ω).1 +
          stochEagvHalfCondVar O α₀ c₀ δ z₀ zBar₀ idx k ω / (1 - stdBeta k)) := by
  rfl

/-- Repaired variance error process `W_k^{\mathrm{rep}}` from `stochastic_descent_lemma_repaired`:
`A_k * (1 + 2 * α_k * R) * Var(z^k) + A_k * (1 + 2 * α_k * R / (1 - β_k)) *`
`𝔼[Var(z^{k+1/2}) | z^k, z̄^k]`. -/
def stochEagvRepairedVarError (O : StochasticOracle H N) (α₀ c₀ : ℝ) (δ : ℕ → ℝ) (z₀ zBar₀ : H)
    (idx : ℕ → Ω → Fin N × Fin N × Fin N) (k : ℕ) (ω : Ω) : ℝ :=
  let α := eagvAlpha O.R α₀
  let A := eagvA α stdBeta
  let st := stochEagvTrajectory O α₀ c₀ δ z₀ zBar₀ idx k ω
  A k * (1 + 2 * α k * O.R) * oracleVar O st.1 +
    A k * (1 + 2 * α k * O.R / (1 - stdBeta k)) * stochEagvHalfCondVar O α₀ c₀ δ z₀ zBar₀ idx k ω

/-- Definitional unfolding of `stochEagvRepairedVarError`. -/
@[simp, grind =]
theorem stochEagvRepairedVarError_def (O : StochasticOracle H N) (α₀ c₀ : ℝ) (δ : ℕ → ℝ)
    (z₀ zBar₀ : H) (idx : ℕ → Ω → Fin N × Fin N × Fin N) (k : ℕ) (ω : Ω) :
    stochEagvRepairedVarError O α₀ c₀ δ z₀ zBar₀ idx k ω =
      eagvA (eagvAlpha O.R α₀) stdBeta k * (1 + 2 * eagvAlpha O.R α₀ k * O.R) *
          oracleVar O (stochEagvTrajectory O α₀ c₀ δ z₀ zBar₀ idx k ω).1 +
        eagvA (eagvAlpha O.R α₀) stdBeta k *
            (1 + 2 * eagvAlpha O.R α₀ k * O.R / (1 - stdBeta k)) *
          stochEagvHalfCondVar O α₀ c₀ δ z₀ zBar₀ idx k ω := by
  rfl

/-- Pointwise nonnegativity `0 ≤ stochEagvVarError ... k ω` when `α₀ ∈ (0, 3 / (4 * R))`. -/
theorem stochEagvVarError_nonneg (O : StochasticOracle H N) {α₀ : ℝ} (c₀ : ℝ) (δ : ℕ → ℝ)
    (z₀ zBar₀ : H) (idx : ℕ → Ω → Fin N × Fin N × Fin N)
    (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * O.R))) (k : ℕ) (ω : Ω) :
    0 ≤ stochEagvVarError O α₀ c₀ δ z₀ zBar₀ idx k ω := by
  have hR_pos : 0 < O.R := O.hR_pos
  have hαk_pos : 0 < eagvAlpha O.R α₀ k := (eagvAlpha_mem_Ioo_inv hR_pos hα₀ k).1
  have hAk_pos : 0 < eagvA (eagvAlpha O.R α₀) stdBeta k := eagvA_pos hαk_pos stdBeta_mem_Ioo
  have h1β : 0 < 1 - stdBeta k := sub_pos.mpr (stdBeta_mem_Ioo k).2
  have hhalf : 0 ≤ stochEagvHalfCondVar O α₀ c₀ δ z₀ zBar₀ idx k ω := by
    rw [stochEagvHalfCondVar_def]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ oracleVar_nonneg O _)
  rw [stochEagvVarError_def]
  exact mul_nonneg (by positivity)
    (add_nonneg (oracleVar_nonneg O _) (div_nonneg hhalf h1β.le))

/-- Pointwise nonnegativity `0 ≤ stochEagvRepairedVarError ... k ω` when `α₀ ∈ (0, 3 / (4 * R))`. -/
theorem stochEagvRepairedVarError_nonneg (O : StochasticOracle H N) {α₀ : ℝ} (c₀ : ℝ) (δ : ℕ → ℝ)
    (z₀ zBar₀ : H) (idx : ℕ → Ω → Fin N × Fin N × Fin N)
    (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * O.R))) (k : ℕ) (ω : Ω) :
    0 ≤ stochEagvRepairedVarError O α₀ c₀ δ z₀ zBar₀ idx k ω := by
  have hR_pos : 0 < O.R := O.hR_pos
  have hαk_pos : 0 < eagvAlpha O.R α₀ k := (eagvAlpha_mem_Ioo_inv hR_pos hα₀ k).1
  have hAk_pos : 0 < eagvA (eagvAlpha O.R α₀) stdBeta k := eagvA_pos hαk_pos stdBeta_mem_Ioo
  have h1β : 0 < 1 - stdBeta k := sub_pos.mpr (stdBeta_mem_Ioo k).2
  have hhalf : 0 ≤ stochEagvHalfCondVar O α₀ c₀ δ z₀ zBar₀ idx k ω := by
    rw [stochEagvHalfCondVar_def]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ oracleVar_nonneg O _)
  rw [stochEagvRepairedVarError_def]
  exact add_nonneg (mul_nonneg (by positivity) (oracleVar_nonneg O _))
    (mul_nonneg (by positivity) hhalf)

private lemma one_div_one_sub_stdBeta_le_two (k : ℕ) : 1 / (1 - stdBeta k) ≤ 2 := by
  have h1β : 1 - stdBeta k = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    rw [stdBeta_def]
    field_simp
    ring
  rw [h1β, one_div_div, div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma summable_one_div_nat_add_one_sq :
    Summable fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
  have h2 : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2 :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h2

private lemma nat_add_one_mul_add_two_div_pow_four_le (k : ℕ) :
    (((k : ℝ) + 1) * ((k : ℝ) + 2)) / ((k : ℝ) + 1) ^ 4 ≤ 2 * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : ((k : ℝ) + 2) ≤ 2 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  calc (((k : ℝ) + 1) * ((k : ℝ) + 2)) / ((k : ℝ) + 1) ^ 4
      ≤ (((k : ℝ) + 1) * (2 * ((k : ℝ) + 1))) / ((k : ℝ) + 1) ^ 4 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk2 hk1.le) (by positivity)
    _ = 2 * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
          have hk1_ne : (k : ℝ) + 1 ≠ 0 := hk1.ne'
          field_simp

/-- Deterministic `O(1 / (k + 1)^2)` upper bound on `stochEagvVarError` under
`SatisfiesSummabilityCondition`. -/
theorem stochEagvVarError_le_of_summabilityCondition (O : StochasticOracle H N)
    {α₀ c₀ C₁ C₂ : ℝ} {δ : ℕ → ℝ} {z₀ zBar₀ : H}
    {idx : ℕ → Ω → Fin N × Fin N × Fin N}
    (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * O.R)))
    (hsumm : SatisfiesSummabilityCondition O α₀ c₀ δ z₀ zBar₀ idx C₁ C₂) (k : ℕ) (ω : Ω) :
    stochEagvVarError O α₀ c₀ δ z₀ zBar₀ idx k ω ≤
      4 * α₀ ^ 2 * O.R * (C₁ + C₂) * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
  obtain ⟨hC₁, hC₂, hcond1, hcond2⟩ := hsumm
  have hR_pos : 0 < O.R := O.hR_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr O.hN_pos
  obtain ⟨_, hαk_hi⟩ := eagvAlpha_mem_Icc hR_pos hα₀ k
  have hαk_pos : 0 < eagvAlpha O.R α₀ k := (eagvAlpha_mem_Ioo_inv hR_pos hα₀ k).1
  have h1β_pos : 0 < 1 - stdBeta k := sub_pos.mpr (stdBeta_mem_Ioo k).2
  have hvar1 :
      oracleVar O (stochEagvTrajectory O α₀ c₀ δ z₀ zBar₀ idx k ω).1 ≤
        C₁ / ((k : ℝ) + 1) ^ 4 :=
    (oracleVar_le O _).trans (hcond1 k ω)
  have hvar2 :
      stochEagvHalfCondVar O α₀ c₀ δ z₀ zBar₀ idx k ω ≤ C₂ / ((k : ℝ) + 1) ^ 4 := by
    rw [stochEagvHalfCondVar_def]
    refine (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i₁ _ ↦ oracleVar_le O _) (by positivity)).trans ?_
    exact hcond2 k ω
  have hdiv2 :
      stochEagvHalfCondVar O α₀ c₀ δ z₀ zBar₀ idx k ω / (1 - stdBeta k) ≤
        2 * (C₂ / ((k : ℝ) + 1) ^ 4) := by
    rw [div_eq_mul_inv]
    calc stochEagvHalfCondVar O α₀ c₀ δ z₀ zBar₀ idx k ω * (1 - stdBeta k)⁻¹
        ≤ (C₂ / ((k : ℝ) + 1) ^ 4) * 2 := by
            refine mul_le_mul hvar2 ?_ (inv_nonneg.mpr h1β_pos.le) (by positivity)
            simpa only [one_div] using one_div_one_sub_stdBeta_le_two k
      _ = 2 * (C₂ / ((k : ℝ) + 1) ^ 4) := by ring
  have hsum_vars :
      oracleVar O (stochEagvTrajectory O α₀ c₀ δ z₀ zBar₀ idx k ω).1 +
          stochEagvHalfCondVar O α₀ c₀ δ z₀ zBar₀ idx k ω / (1 - stdBeta k) ≤
        2 * (C₁ + C₂) / ((k : ℝ) + 1) ^ 4 := by
    have h1 : (C₁ + 2 * C₂) / ((k : ℝ) + 1) ^ 4 ≤ 2 * (C₁ + C₂) / ((k : ℝ) + 1) ^ 4 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    rw [add_div, mul_div_assoc] at h1
    linarith
  have hpref :
      2 * eagvA (eagvAlpha O.R α₀) stdBeta k * eagvAlpha O.R α₀ k * O.R ≤
        α₀ ^ 2 * O.R * (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    rw [eagvA_stdBeta]
    have hsq : eagvAlpha O.R α₀ k ^ 2 ≤ α₀ ^ 2 := by nlinarith [hα₀.1]
    have hmul :
        2 * (eagvAlpha O.R α₀ k * ((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) *
            eagvAlpha O.R α₀ k * O.R =
          (eagvAlpha O.R α₀ k ^ 2) * (O.R * (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by ring
    rw [hmul]
    calc eagvAlpha O.R α₀ k ^ 2 * (O.R * (((k : ℝ) + 1) * ((k : ℝ) + 2)))
        ≤ α₀ ^ 2 * (O.R * (((k : ℝ) + 1) * ((k : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = α₀ ^ 2 * O.R * (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by ring
  rw [stochEagvVarError_def]
  calc 2 * eagvA (eagvAlpha O.R α₀) stdBeta k * eagvAlpha O.R α₀ k * O.R *
          (oracleVar O (stochEagvTrajectory O α₀ c₀ δ z₀ zBar₀ idx k ω).1 +
            stochEagvHalfCondVar O α₀ c₀ δ z₀ zBar₀ idx k ω / (1 - stdBeta k))
      ≤ (α₀ ^ 2 * O.R * (((k : ℝ) + 1) * ((k : ℝ) + 2))) *
          (2 * (C₁ + C₂) / ((k : ℝ) + 1) ^ 4) :=
        mul_le_mul hpref hsum_vars
          (add_nonneg (oracleVar_nonneg O _)
            (div_nonneg
              (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ oracleVar_nonneg O _))
              h1β_pos.le))
          (by positivity)
    _ = 2 * α₀ ^ 2 * O.R * (C₁ + C₂) *
          ((((k : ℝ) + 1) * ((k : ℝ) + 2)) / ((k : ℝ) + 1) ^ 4) := by ring
    _ ≤ 2 * α₀ ^ 2 * O.R * (C₁ + C₂) * (2 * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2)) :=
        mul_le_mul_of_nonneg_left (nat_add_one_mul_add_two_div_pow_four_le k) (by positivity)
    _ = 4 * α₀ ^ 2 * O.R * (C₁ + C₂) * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by ring

/-- **Lemma 4.7 (`\label{summability_lemma}`, original variance sequence)**: under Conditions 1–3,
`β_k = 1 / (k + 2)`, and Condition 4.1 (`SatisfiesSummabilityCondition`), the variance error series
`stochEagvVarError` is pathwise summable for every `ω : Ω`. -/
theorem summable_stochEagvVarError (O : StochasticOracle H N)
    {α₀ c₀ C₁ C₂ : ℝ} {δ : ℕ → ℝ} {z₀ zBar₀ : H}
    {idx : ℕ → Ω → Fin N × Fin N × Fin N}
    (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * O.R)))
    (hsumm : SatisfiesSummabilityCondition O α₀ c₀ δ z₀ zBar₀ idx C₁ C₂) (ω : Ω) :
    Summable fun k ↦ stochEagvVarError O α₀ c₀ δ z₀ zBar₀ idx k ω := by
  have hC₁ : 0 < C₁ := hsumm.1
  have hC₂ : 0 < C₂ := hsumm.2.1
  have hR_pos : 0 < O.R := O.hR_pos
  have hα₀_pos : 0 < α₀ := hα₀.1
  refine Summable.of_nonneg_of_le
    (fun k ↦ stochEagvVarError_nonneg O c₀ δ z₀ zBar₀ idx hα₀ k ω)
    (fun k ↦ stochEagvVarError_le_of_summabilityCondition O hα₀ hsumm k ω) ?_
  exact summable_one_div_nat_add_one_sq.mul_left (4 * α₀ ^ 2 * O.R * (C₁ + C₂))

/-- Deterministic `O(1 / (k + 1)^2)` upper bound on the repaired variance error sequence
`stochEagvRepairedVarError` under `SatisfiesSummabilityCondition`. -/
theorem stochEagvRepairedVarError_le_of_summabilityCondition (O : StochasticOracle H N)
    {α₀ c₀ C₁ C₂ : ℝ} {δ : ℕ → ℝ} {z₀ zBar₀ : H}
    {idx : ℕ → Ω → Fin N × Fin N × Fin N}
    (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * O.R)))
    (hsumm : SatisfiesSummabilityCondition O α₀ c₀ δ z₀ zBar₀ idx C₁ C₂) (k : ℕ) (ω : Ω) :
    stochEagvRepairedVarError O α₀ c₀ δ z₀ zBar₀ idx k ω ≤
      α₀ * (1 + 4 * α₀ * O.R) * (C₁ + C₂) * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
  obtain ⟨hC₁, hC₂, hcond1, hcond2⟩ := hsumm
  have hR_pos : 0 < O.R := O.hR_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr O.hN_pos
  have hα₀_pos : 0 < α₀ := hα₀.1
  obtain ⟨_, hαk_hi⟩ := eagvAlpha_mem_Icc hR_pos hα₀ k
  have hαk_pos : 0 < eagvAlpha O.R α₀ k := (eagvAlpha_mem_Ioo_inv hR_pos hα₀ k).1
  have h1β_pos : 0 < 1 - stdBeta k := sub_pos.mpr (stdBeta_mem_Ioo k).2
  have hAk_le : eagvA (eagvAlpha O.R α₀) stdBeta k ≤ α₀ * (((k : ℝ) + 1) * ((k : ℝ) + 2)) / 2 := by
    rw [eagvA_stdBeta]
    have hk12 : 0 ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
    nlinarith
  have hvar1 :
      oracleVar O (stochEagvTrajectory O α₀ c₀ δ z₀ zBar₀ idx k ω).1 ≤
        C₁ / ((k : ℝ) + 1) ^ 4 :=
    (oracleVar_le O _).trans (hcond1 k ω)
  have hvar2 :
      stochEagvHalfCondVar O α₀ c₀ δ z₀ zBar₀ idx k ω ≤ C₂ / ((k : ℝ) + 1) ^ 4 := by
    rw [stochEagvHalfCondVar_def]
    refine (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i₁ _ ↦ oracleVar_le O _) (by positivity)).trans ?_
    exact hcond2 k ω
  have hterm1 :
      eagvA (eagvAlpha O.R α₀) stdBeta k * (1 + 2 * eagvAlpha O.R α₀ k * O.R) *
          oracleVar O (stochEagvTrajectory O α₀ c₀ δ z₀ zBar₀ idx k ω).1 ≤
        (α₀ * (((k : ℝ) + 1) * ((k : ℝ) + 2)) / 2) * (1 + 4 * α₀ * O.R) *
          (C₁ / ((k : ℝ) + 1) ^ 4) := by
    have hc1 : 1 + 2 * eagvAlpha O.R α₀ k * O.R ≤ 1 + 4 * α₀ * O.R := by nlinarith
    have hmul1 :
        eagvA (eagvAlpha O.R α₀) stdBeta k * (1 + 2 * eagvAlpha O.R α₀ k * O.R) ≤
          (α₀ * (((k : ℝ) + 1) * ((k : ℝ) + 2)) / 2) * (1 + 4 * α₀ * O.R) :=
      mul_le_mul hAk_le hc1 (by positivity) (by positivity)
    exact mul_le_mul hmul1 hvar1 (oracleVar_nonneg O _) (by positivity)
  have hterm2 :
      eagvA (eagvAlpha O.R α₀) stdBeta k *
          (1 + 2 * eagvAlpha O.R α₀ k * O.R / (1 - stdBeta k)) *
        stochEagvHalfCondVar O α₀ c₀ δ z₀ zBar₀ idx k ω ≤
      (α₀ * (((k : ℝ) + 1) * ((k : ℝ) + 2)) / 2) * (1 + 4 * α₀ * O.R) *
        (C₂ / ((k : ℝ) + 1) ^ 4) := by
    have hdiv_le : 2 * eagvAlpha O.R α₀ k * O.R / (1 - stdBeta k) ≤ 4 * α₀ * O.R := by
      rw [div_eq_mul_inv]
      calc 2 * eagvAlpha O.R α₀ k * O.R * (1 - stdBeta k)⁻¹
          ≤ (2 * α₀ * O.R) * 2 := by
              refine mul_le_mul (by nlinarith) ?_ (inv_nonneg.mpr h1β_pos.le) (by positivity)
              simpa only [one_div] using one_div_one_sub_stdBeta_le_two k
        _ = 4 * α₀ * O.R := by ring
    have hc2 : 1 + 2 * eagvAlpha O.R α₀ k * O.R / (1 - stdBeta k) ≤ 1 + 4 * α₀ * O.R := by
      linarith
    have hmul2 :
        eagvA (eagvAlpha O.R α₀) stdBeta k *
            (1 + 2 * eagvAlpha O.R α₀ k * O.R / (1 - stdBeta k)) ≤
          (α₀ * (((k : ℝ) + 1) * ((k : ℝ) + 2)) / 2) * (1 + 4 * α₀ * O.R) :=
      mul_le_mul hAk_le hc2 (by positivity) (by positivity)
    have hhalf_nonneg : 0 ≤ stochEagvHalfCondVar O α₀ c₀ δ z₀ zBar₀ idx k ω := by
      rw [stochEagvHalfCondVar_def]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ oracleVar_nonneg O _)
    exact mul_le_mul hmul2 hvar2 hhalf_nonneg (by positivity)
  rw [stochEagvRepairedVarError_def]
  calc eagvA (eagvAlpha O.R α₀) stdBeta k * (1 + 2 * eagvAlpha O.R α₀ k * O.R) *
          oracleVar O (stochEagvTrajectory O α₀ c₀ δ z₀ zBar₀ idx k ω).1 +
        eagvA (eagvAlpha O.R α₀) stdBeta k *
            (1 + 2 * eagvAlpha O.R α₀ k * O.R / (1 - stdBeta k)) *
          stochEagvHalfCondVar O α₀ c₀ δ z₀ zBar₀ idx k ω
      ≤ (α₀ * (((k : ℝ) + 1) * ((k : ℝ) + 2)) / 2) * (1 + 4 * α₀ * O.R) *
          (C₁ / ((k : ℝ) + 1) ^ 4) +
        (α₀ * (((k : ℝ) + 1) * ((k : ℝ) + 2)) / 2) * (1 + 4 * α₀ * O.R) *
          (C₂ / ((k : ℝ) + 1) ^ 4) := add_le_add hterm1 hterm2
    _ = (α₀ * (1 + 4 * α₀ * O.R) * (C₁ + C₂) / 2) *
          ((((k : ℝ) + 1) * ((k : ℝ) + 2)) / ((k : ℝ) + 1) ^ 4) := by ring
    _ ≤ (α₀ * (1 + 4 * α₀ * O.R) * (C₁ + C₂) / 2) * (2 * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2)) :=
        mul_le_mul_of_nonneg_left (nat_add_one_mul_add_two_div_pow_four_le k) (by positivity)
    _ = α₀ * (1 + 4 * α₀ * O.R) * (C₁ + C₂) * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by ring

/-- **Lemma 4.7 (`\label{summability_lemma}`, repaired variance sequence)**: under Conditions 1–3,
`β_k = 1 / (k + 2)`, and Condition 4.1 (`SatisfiesSummabilityCondition`), the repaired variance
error series `stochEagvRepairedVarError` is pathwise summable for every `ω : Ω`. -/
theorem summable_stochEagvRepairedVarError (O : StochasticOracle H N)
    {α₀ c₀ C₁ C₂ : ℝ} {δ : ℕ → ℝ} {z₀ zBar₀ : H}
    {idx : ℕ → Ω → Fin N × Fin N × Fin N}
    (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * O.R)))
    (hsumm : SatisfiesSummabilityCondition O α₀ c₀ δ z₀ zBar₀ idx C₁ C₂) (ω : Ω) :
    Summable fun k ↦ stochEagvRepairedVarError O α₀ c₀ δ z₀ zBar₀ idx k ω := by
  have hC₁ : 0 < C₁ := hsumm.1
  have hC₂ : 0 < C₂ := hsumm.2.1
  have hR_pos : 0 < O.R := O.hR_pos
  have hα₀_pos : 0 < α₀ := hα₀.1
  refine Summable.of_nonneg_of_le
    (fun k ↦ stochEagvRepairedVarError_nonneg O c₀ δ z₀ zBar₀ idx hα₀ k ω)
    (fun k ↦ stochEagvRepairedVarError_le_of_summabilityCondition O hα₀ hsumm k ω) ?_
  exact summable_one_div_nat_add_one_sq.mul_left (α₀ * (1 + 4 * α₀ * O.R) * (C₁ + C₂))

end VarianceSummability

/-! ### Theorem 4.6 (Supermartingale Convergence) & Theorem 4.8 (Lyapunov Convergence) -/

section AlmostSureConvergence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Theorem 4.6 (`\label{smct}`, Robbins–Siegmund Supermartingale Convergence Theorem)**: for
`ℱ`-adapted a.e.-nonnegative sequences `P, J, W` on a finite measure space `(Ω, mΩ, μ)` with each
`P k` integrable, `∑ k, W k ω < ∞` almost surely, and `μ[P (k + 1) | ℱ k] + J k ≤ᵐ[μ] P k + W k`,
almost surely `P k` converges to a finite nonnegative limit and `∑ k, J k ω < ∞`. -/
theorem smct {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}
    {P J W : ℕ → Ω → ℝ}
    (hP_adp : StronglyAdapted ℱ P) (hJ_adp : StronglyAdapted ℱ J) (hW_adp : StronglyAdapted ℱ W)
    (hP_int : ∀ k, Integrable (P k) μ)
    (hP_nonneg : ∀ k, 0 ≤ᵐ[μ] P k) (hJ_nonneg : ∀ k, 0 ≤ᵐ[μ] J k)
    (hW_nonneg : ∀ k, 0 ≤ᵐ[μ] W k)
    (hW_sum : ∀ᵐ ω ∂μ, Summable (fun k ↦ W k ω))
    (hstep : ∀ k, μ[P (k + 1) | ℱ k] + J k ≤ᵐ[μ] P k + W k) :
    (∀ᵐ ω ∂μ, ∃ p ≥ 0, Filter.Tendsto (fun k ↦ P k ω) Filter.atTop (𝓝 p)) ∧
      ∀ᵐ ω ∂μ, Summable (fun k ↦ J k ω) := by
  have hasm : IsAlmostSupermartingale P 0 J W ℱ μ :=
    isAlmostSupermartingale_iff.mpr
      ⟨hP_adp, stronglyAdapted_zero ℝ ℱ, hJ_adp, hW_adp, hP_int, hP_nonneg,
        fun _ ↦ EventuallyLE.rfl, hJ_nonneg, hW_nonneg, fun k ↦ by
        filter_upwards [hstep k] with ω hω
        simp only [Pi.add_apply, Pi.zero_apply, add_zero, one_mul] at hω ⊢
        linarith⟩
  obtain ⟨hJ_sum, hP_conv⟩ :=
    hasm.ae_summable_and_exists_tendsto (ae_of_all μ fun _ ↦ summable_zero) hW_sum
  exact ⟨hP_conv, hJ_sum⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

/-- **Theorem 4.8 (Repaired Stochastic Lyapunov Functional Convergence)**: under Conditions 1–3,
`β_k = 1 / (k + 2)`, `α₀ ∈ (0, eagvEta O.R O.K_G_bar)`, `0 < c₀`, `0 < δ_k`,
`1 ≤ eagvCInf c₀ δ * eagvAlphaInf O.R α₀`, `O.G zStar = 0`, `IsIIDUniformTriples idx μ`, and
Condition 4.1 (`SatisfiesSummabilityCondition`), with probability `1` the stochastic Lyapunov
functional `stochEagvLyapunovProc` converges to a finite nonnegative random variable. -/
theorem stochastic_lyapunov_convergence_repaired {μ : Measure Ω} [IsProbabilityMeasure μ]
    (O : StochasticOracle H N) {zStar : H} {α₀ c₀ C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    (hα₀ : α₀ ∈ Set.Ioo 0 (eagvEta O.R O.K_G_bar))
    (hc₀ : 0 < c₀) (hδ : ∀ k, 0 < δ k)
    (hcα : 1 ≤ eagvCInf c₀ δ * eagvAlphaInf O.R α₀)
    (hzStar : O.G zStar = 0) (z₀ zBar₀ : H)
    {idx : ℕ → Ω → Fin N × Fin N × Fin N}
    (hidx : IsIIDUniformTriples idx μ)
    (hsumm : SatisfiesSummabilityCondition O α₀ c₀ δ z₀ zBar₀ idx C₁ C₂) :
    ∀ᵐ ω ∂μ, ∃ v ≥ 0,
      Filter.Tendsto (fun k ↦ stochEagvLyapunovProc O zStar α₀ c₀ δ z₀ zBar₀ idx k ω)
        Filter.atTop (𝓝 v) := by
  let α := eagvAlpha O.R α₀
  let A := eagvA α stdBeta
  let B := eagvB stdBeta
  let c := eagvC c₀ δ
  let γ := stochEagvGamma O.K_G_bar B c δ
  let mF := stochEagvFiltration idx hidx.measurable
  let V := stochEagvLyapunovProc O zStar α₀ c₀ δ z₀ zBar₀ idx
  let W := stochEagvRepairedVarError O α₀ c₀ δ z₀ zBar₀ idx
  have hR_pos : 0 < O.R := O.hR_pos
  have hα₀_wide : α₀ ∈ Set.Ioo 0 (3 / (4 * O.R)) :=
    ⟨hα₀.1, lt_of_lt_of_le hα₀.2 (eagvEta_le_three_div_four_mul hR_pos O.one_le_K_G_bar)⟩
  have hV_adp : StronglyAdapted mF V := fun k ↦
    stronglyMeasurable_comp_stochEagvIter O.comp α stdBeta γ z₀ zBar₀ idx hidx.measurable k
      (fun p ↦ eagvLyapunov O.G zStar A B c k p.1 p.2)
  have hW_adp : StronglyAdapted mF W := fun k ↦
    stronglyMeasurable_comp_stochEagvIter O.comp α stdBeta γ z₀ zBar₀ idx hidx.measurable k
      (fun p ↦
        A k * (1 + 2 * α k * O.R) * oracleVar O p.1 +
          A k * (1 + 2 * α k * O.R / (1 - stdBeta k)) *
            ((N : ℝ)⁻¹ * ∑ i₁ : Fin N,
              oracleVar O (stochEagvHalf O.comp (α k) (stdBeta k) p.1 p.2 i₁)))
  have hV_int : ∀ k, Integrable (V k) μ := fun k ↦
    integrable_comp_stochEagvIter O.comp α stdBeta γ z₀ zBar₀ idx hidx.measurable k
      (fun p ↦ eagvLyapunov O.G zStar A B c k p.1 p.2)
  have hV_nonneg : ∀ k, 0 ≤ᵐ[μ] V k := by
    intro k
    refine ae_of_all μ fun ω ↦ ?_
    have hlb := eagvLyapunov_ge_grad_norm_sq (G := O.G) (zStar := zStar) (R := O.R) (α₀ := α₀)
      (c₀ := c₀) (α := α) (c := c) (δ := δ) (k := k) hR_pos hα₀_wide O.hmono hzStar
      (fun j ↦ (eagvAlpha_mem_Icc hR_pos hα₀_wide j).1)
      (eagvCInf_le_eagvC hc₀.le fun j ↦ (hδ j).le) hcα
      (stochEagvTrajectory O α₀ c₀ δ z₀ zBar₀ idx k ω).1
      (stochEagvTrajectory O α₀ c₀ δ z₀ zBar₀ idx k ω).2
    have hα_inf_pos : 0 < eagvAlphaInf O.R α₀ := (normal_alpha_lemma hR_pos hα₀_wide).2.2.1
    have hterm_nonneg :
        0 ≤ eagvAlphaInf O.R α₀ / 4 * ((k : ℝ) + 1) * ((k : ℝ) + 2) *
          ‖O.G (stochEagvTrajectory O α₀ c₀ δ z₀ zBar₀ idx k ω).1‖ ^ 2 := by positivity
    exact hterm_nonneg.trans hlb
  have hstep : ∀ k, μ[V (k + 1) | mF k] + 0 ≤ᵐ[μ] V k + W k := by
    intro k
    have hdesc := stochastic_descent_lemma_repaired O hα₀ hc₀ hδ zStar z₀ zBar₀ hidx k
    have hsub : μ[(fun ω ↦ V k ω - V (k + 1) ω) | mF k] =ᵐ[μ]
        μ[V k | mF k] - μ[V (k + 1) | mF k] :=
      condExp_sub (hV_int k) (hV_int (k + 1)) (mF k)
    have hVk_eq : μ[V k | mF k] = V k :=
      condExp_of_stronglyMeasurable (mF.le k) (hV_adp k) (hV_int k)
    filter_upwards [hdesc, hsub] with ω hω_desc hω_sub
    have hω_sub' : μ[(fun ω' ↦ V k ω' - V (k + 1) ω') | mF k] ω =
        V k ω - μ[V (k + 1) | mF k] ω := by
      simpa only [Pi.sub_apply, hVk_eq] using hω_sub
    rw [hω_sub'] at hω_desc
    have hW_eq :
        -W k ω =
          -eagvA (eagvAlpha O.R α₀) stdBeta k * (1 + 2 * eagvAlpha O.R α₀ k * O.R) *
              oracleVar O (stochEagvTrajectory O α₀ c₀ δ z₀ zBar₀ idx k ω).1 -
            eagvA (eagvAlpha O.R α₀) stdBeta k *
                (1 + 2 * eagvAlpha O.R α₀ k * O.R / (1 - stdBeta k)) *
              stochEagvHalfCondVar O α₀ c₀ δ z₀ zBar₀ idx k ω := by
      dsimp only [W]
      rw [stochEagvRepairedVarError_def]
      ring
    rw [← hW_eq] at hω_desc
    simp only [Pi.add_apply, Pi.zero_apply, add_zero]
    linarith
  exact (smct hV_adp (stronglyAdapted_zero ℝ mF) hW_adp hV_int hV_nonneg
    (fun _ ↦ ae_of_all μ fun _ ↦ le_rfl)
    (fun k ↦ ae_of_all μ fun ω ↦ stochEagvRepairedVarError_nonneg O c₀ δ z₀ zBar₀ idx hα₀_wide k ω)
    (ae_of_all μ fun ω ↦ summable_stochEagvRepairedVarError O hα₀_wide hsumm ω) hstep).1

/-- **Counterexample to unguarded Theorem 4.8 without `1 ≤ c_∞ * α_∞`**: on
`EuclideanSpace ℝ (Fin 2)` with `G = GameTheory.planarSkew` (`R = 1`), `z^0 = z̄^0 = (1, 0)`,
`z^* = 0`, `α₀ = 1 / 2`, `δ = benchmarkDelta`, and `c₀ = 1 / 1000` (violating
`1 ≤ c_∞ * α_∞`), the Lyapunov functional satisfies `V_k < 0` for every `k ≥ 1`, so `V_k` cannot
converge to a nonnegative limit. -/
theorem theorem_4_8_counterexample_without_c_inf_bound :
    let z₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let α := eagvAlpha 1 (1 / 2)
    let A := eagvA α stdBeta
    let B := eagvB stdBeta
    let c := eagvC (1 / 1000) benchmarkDelta
    let γ := eagvGamma B c benchmarkDelta
    ∀ k : ℕ, 1 ≤ k →
      eagvLyapunov GameTheory.planarSkew 0 A B c k
        (detEagvIter GameTheory.planarSkew α stdBeta γ z₀ z₀ k).1
        (detEagvIter GameTheory.planarSkew α stdBeta γ z₀ z₀ k).2 < 0 := by
  intro z₀ α A B c γ k hk
  have hα₀_mem : (1 / 2 : ℝ) ∈ Set.Ioo 0 (3 / (4 * (1 : ℝ))) := by norm_num
  have hα_eq : eagvGenAlpha 1 (1 / 2) stdBeta = α :=
    funext (eagvGenAlpha_stdBeta_eq_eagvAlpha one_pos hα₀_mem)
  have hα_mem : ∀ j, eagvGenAlpha 1 (1 / 2) stdBeta j ∈ Set.Ioo 0 (1 / 1) := by
    intro j
    rw [hα_eq]
    have hmem := eagvAlpha_mem_Ioo_inv one_pos hα₀_mem j
    dsimp only [α]
    simpa using hmem
  have hlip : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin 2),
      ‖GameTheory.planarSkew z₁ - GameTheory.planarSkew z₂‖ ≤ 1 * ‖z₁ - z₂‖ := by
    intro z₁ z₂
    simpa [dist_eq_norm] using GameTheory.lipschitzWith_one_planarSkew.dist_le_mul z₁ z₂
  have hantitone := LpnvLm_1 (β := stdBeta) one_pos stdBeta_mem_Ioo hα_mem
    (by norm_num : (0 : ℝ) < 1 / 1000) benchmarkDelta_pos
    (GameTheory.isMonotoneOperatorOn_planarSkew Set.univ) hlip 0 z₀ z₀
  dsimp only at hantitone
  rw [hα_eq] at hantitone
  have hVk_le_V1 :
      eagvLyapunov GameTheory.planarSkew 0 A B c k
          (detEagvIter GameTheory.planarSkew α stdBeta γ z₀ z₀ k).1
          (detEagvIter GameTheory.planarSkew α stdBeta γ z₀ z₀ k).2 ≤
        eagvLyapunov GameTheory.planarSkew 0 A B c 1
          (detEagvIter GameTheory.planarSkew α stdBeta γ z₀ z₀ 1).1
          (detEagvIter GameTheory.planarSkew α stdBeta γ z₀ z₀ 1).2 :=
    hantitone hk
  have hα0 : α 0 = 1 / 2 := eagvAlpha_zero 1 (1 / 2)
  have hα1 : α 1 = 4 / 9 := by
    dsimp only [α]
    rw [eagvAlpha_succ, eagvAlpha_zero]
    norm_num
  have hc1 : c 1 = 3 / 4000 := by
    dsimp only [c]
    rw [eagvC_succ, eagvC_zero, benchmarkDelta_def]
    norm_num
  have hγ0 : γ 0 = 2000 / 3 := by
    dsimp only [γ, B]
    rw [eagvGamma_def, eagvB_stdBeta, hc1, benchmarkDelta_def]
    norm_num
  have hB0 : B 0 = 1 := eagvB_zero stdBeta
  have hB1 : B 1 = 2 := by
    dsimp only [B]
    rw [eagvB_stdBeta]
    norm_num
  have hG_z₀ : GameTheory.planarSkew z₀ = EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp [z₀, GameTheory.planarSkew_apply_zero, GameTheory.planarSkew_apply_one]
  have hzHalf : detEagvHalf GameTheory.planarSkew α stdBeta 0 z₀ z₀ =
      WithLp.toLp 2 ![1, -(1 / 2 : ℝ)] := by
    rw [detEagvHalf_def, hα0, hG_z₀]
    ext i
    fin_cases i <;> simp [z₀]
  have hG_zHalf : GameTheory.planarSkew (detEagvHalf GameTheory.planarSkew α stdBeta 0 z₀ z₀) =
      WithLp.toLp 2 ![1 / 2, 1] := by
    rw [hzHalf]
    ext i
    fin_cases i <;>
      simp [GameTheory.planarSkew_apply_zero, GameTheory.planarSkew_apply_one]
  have hz1 : (detEagvIter GameTheory.planarSkew α stdBeta γ z₀ z₀ 1).1 =
      WithLp.toLp 2 ![3 / 4, -(1 / 2 : ℝ)] := by
    rw [detEagvIter_succ, detEagvIter_zero, detEagvNext_def, hG_zHalf, hα0]
    ext i
    fin_cases i <;> simp [z₀]; norm_num
  have hG_z1 :
      GameTheory.planarSkew (detEagvIter GameTheory.planarSkew α stdBeta γ z₀ z₀ 1).1 =
        WithLp.toLp 2 ![1 / 2, 3 / 4] := by
    rw [hz1]
    ext i
    fin_cases i <;>
      simp [GameTheory.planarSkew_apply_zero, GameTheory.planarSkew_apply_one]
  have hzBar1 : (detEagvIter GameTheory.planarSkew α stdBeta γ z₀ z₀ 1).2 =
      WithLp.toLp 2 ![1003 / 3, 500] := by
    have hG_next1 : GameTheory.planarSkew (detEagvNext GameTheory.planarSkew α stdBeta 0 z₀ z₀) =
        WithLp.toLp 2 ![1 / 2, 3 / 4] := by
      simpa [detEagvIter_succ, detEagvIter_zero] using hG_z1
    rw [detEagvIter_succ, detEagvIter_zero, detEagvAnchorNext_def, hG_next1, hγ0]
    ext i
    fin_cases i <;> simp [z₀] <;> norm_num
  have hnorm_G1 :
      ‖GameTheory.planarSkew (detEagvIter GameTheory.planarSkew α stdBeta γ z₀ z₀ 1).1‖ ^ 2 =
        13 / 16 := by
    rw [hG_z1, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    norm_num
  have hnorm_zBar1 :
      ‖(0 : EuclideanSpace ℝ (Fin 2)) -
        (detEagvIter GameTheory.planarSkew α stdBeta γ z₀ z₀ 1).2‖ ^ 2 = 3256009 / 9 := by
    rw [zero_sub, norm_neg, hzBar1, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    norm_num
  have hinner1 :
      inner ℝ (GameTheory.planarSkew (detEagvIter GameTheory.planarSkew α stdBeta γ z₀ z₀ 1).1)
        ((detEagvIter GameTheory.planarSkew α stdBeta γ z₀ z₀ 1).1 -
          (detEagvIter GameTheory.planarSkew α stdBeta γ z₀ z₀ 1).2) = -(3253 / 6) := by
    rw [hG_z1, hz1, hzBar1, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]
    norm_num
  have hA1 : A 1 = 4 / 3 := by
    dsimp only [A]
    rw [eagvA_stdBeta, hα1]
    norm_num
  have hV1 :
      eagvLyapunov GameTheory.planarSkew 0 A B c 1
          (detEagvIter GameTheory.planarSkew α stdBeta γ z₀ z₀ 1).1
          (detEagvIter GameTheory.planarSkew α stdBeta γ z₀ z₀ 1).2 = -(9742991 / 12000) := by
    rw [eagvLyapunov_def, hA1, hB1, hc1, hnorm_G1, hinner1, hnorm_zBar1]
    norm_num
  linarith

end AlmostSureConvergence

/-! ### Theorem 4.9 (Expected Convergence Rate) & Literal Counterexamples -/

section ConvergenceRateAndCounterexamples

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

/-- Telescoping expected Lyapunov upper bound: for every `k : ℕ`,
`𝔼[V_k] ≤ (α₀ * R^2 + c₀) * ‖z₀ - zStar‖^2 + ∑ j < k, 𝔼[W_j^{\mathrm{rep}}]`. -/
theorem integral_stochEagvLyapunovProc_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    (O : StochasticOracle H N) {zStar : H} {α₀ c₀ : ℝ} {δ : ℕ → ℝ}
    (hα₀ : α₀ ∈ Set.Ioo 0 (eagvEta O.R O.K_G_bar))
    (hc₀ : 0 < c₀) (hδ : ∀ j, 0 < δ j)
    (hzStar : O.G zStar = 0) (z₀ : H)
    {idx : ℕ → Ω → Fin N × Fin N × Fin N}
    (hidx : IsIIDUniformTriples idx μ) (k : ℕ) :
    ∫ ω, stochEagvLyapunovProc O zStar α₀ c₀ δ z₀ z₀ idx k ω ∂μ ≤
      (α₀ * O.R ^ 2 + c₀) * ‖z₀ - zStar‖ ^ 2 +
        ∑ j ∈ Finset.range k, ∫ ω, stochEagvRepairedVarError O α₀ c₀ δ z₀ z₀ idx j ω ∂μ := by
  let α := eagvAlpha O.R α₀
  let A := eagvA α stdBeta
  let B := eagvB stdBeta
  let c := eagvC c₀ δ
  let γ := stochEagvGamma O.K_G_bar B c δ
  let mF := stochEagvFiltration idx hidx.measurable
  let V := stochEagvLyapunovProc O zStar α₀ c₀ δ z₀ z₀ idx
  let W := stochEagvRepairedVarError O α₀ c₀ δ z₀ z₀ idx
  have hV_int : ∀ j, Integrable (V j) μ := fun j ↦
    integrable_comp_stochEagvIter O.comp α stdBeta γ z₀ z₀ idx hidx.measurable j
      (fun p ↦ eagvLyapunov O.G zStar A B c j p.1 p.2)
  have hW_int : ∀ j, Integrable (W j) μ := fun j ↦
    integrable_comp_stochEagvIter O.comp α stdBeta γ z₀ z₀ idx hidx.measurable j
      (fun p ↦
        A j * (1 + 2 * α j * O.R) * oracleVar O p.1 +
          A j * (1 + 2 * α j * O.R / (1 - stdBeta j)) *
            ((N : ℝ)⁻¹ * ∑ i₁ : Fin N,
              oracleVar O (stochEagvHalf O.comp (α j) (stdBeta j) p.1 p.2 i₁)))
  have hstep_int : ∀ j, ∫ ω, V (j + 1) ω ∂μ ≤ ∫ ω, V j ω ∂μ + ∫ ω, W j ω ∂μ := by
    intro j
    have hdesc := stochastic_descent_lemma_repaired O hα₀ hc₀ hδ zStar z₀ z₀ hidx j
    have hle_cond : μ[(fun ω ↦ V (j + 1) ω - V j ω) | mF j] ≤ᵐ[μ] W j := by
      have hsub := condExp_sub (hV_int j) (hV_int (j + 1)) (mF j)
      have hsub' := condExp_sub (hV_int (j + 1)) (hV_int j) (mF j)
      filter_upwards [hdesc, hsub, hsub'] with ω hω hs1 hs2
      have hs1' : μ[(fun ω' ↦ V j ω' - V (j + 1) ω') | mF j] ω =
          μ[V j | mF j] ω - μ[V (j + 1) | mF j] ω := hs1
      have hs2' : μ[(fun ω' ↦ V (j + 1) ω' - V j ω') | mF j] ω =
          μ[V (j + 1) | mF j] ω - μ[V j | mF j] ω := hs2
      have hW_eq :
          -W j ω =
            -eagvA (eagvAlpha O.R α₀) stdBeta j * (1 + 2 * eagvAlpha O.R α₀ j * O.R) *
                oracleVar O (stochEagvTrajectory O α₀ c₀ δ z₀ z₀ idx j ω).1 -
              eagvA (eagvAlpha O.R α₀) stdBeta j *
                  (1 + 2 * eagvAlpha O.R α₀ j * O.R / (1 - stdBeta j)) *
                stochEagvHalfCondVar O α₀ c₀ δ z₀ z₀ idx j ω := by
        dsimp only [W]
        rw [stochEagvRepairedVarError_def]
        ring
      rw [← hW_eq] at hω
      linarith
    have hint_le : ∫ ω, (V (j + 1) ω - V j ω) ∂μ ≤ ∫ ω, W j ω ∂μ := by
      calc ∫ ω, (V (j + 1) ω - V j ω) ∂μ
          = ∫ ω, μ[(fun ω' ↦ V (j + 1) ω' - V j ω') | mF j] ω ∂μ :=
            (integral_condExp (mF.le j)).symm
        _ ≤ ∫ ω, W j ω ∂μ :=
            integral_mono_ae integrable_condExp (hW_int j) hle_cond
    rw [integral_sub (hV_int (j + 1)) (hV_int j)] at hint_le
    linarith
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    change ∫ ω, V 0 ω ∂μ ≤ (α₀ * O.R ^ 2 + c₀) * ‖z₀ - zStar‖ ^ 2
    have hV0_eq : V 0 = fun _ ↦ eagvLyapunov O.G zStar A B c 0 z₀ z₀ := rfl
    have hα0 : 0 ≤ α 0 := by
      dsimp only [α]
      rw [eagvAlpha_zero]
      exact hα₀.1.le
    rw [hV0_eq, integral_const]
    have hle := eagvLyapunov_zero_le (G := O.G) (zStar := zStar) (R := O.R) (α := α) (c := c)
      O.hR_pos.le hα0 hzStar O.hlip z₀
    dsimp only [A, α, c] at hle ⊢
    rw [eagvLyapunov_def, eagvA_stdBeta, eagvAlpha_zero, eagvC_zero] at hle ⊢
    simpa [Measure.real, measure_univ] using hle
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith [hstep_int k]

/-- **Theorem 4.9 (Repaired Expected Convergence Rate)**: for the stochastic moving-anchor EAG-V
algorithm initialized at `z̄^0 = z^0 = z₀` with `α₀ ∈ (0, eagvEta O.R O.K_G_bar)`, `0 < c₀`,
`0 < δ_k`, `1 ≤ eagvCInf c₀ δ * eagvAlphaInf O.R α₀`, `O.G zStar = 0`, and
`IsIIDUniformTriples idx μ`, the expected squared operator norm satisfies
`𝔼[‖G(z^k)‖^2] ≤ 4 * ((α₀ * R^2 + c₀) * ‖z₀ - zStar‖^2 + ∑ j < k, 𝔼[W_j^{\mathrm{rep}}]) /`
`(α_∞ * (k + 1) * (k + 2))` for every `k : ℕ`. -/
theorem stochastic_eagv_convergence_expectation {μ : Measure Ω} [IsProbabilityMeasure μ]
    (O : StochasticOracle H N) {zStar : H} {α₀ c₀ : ℝ} {δ : ℕ → ℝ}
    (hα₀ : α₀ ∈ Set.Ioo 0 (eagvEta O.R O.K_G_bar))
    (hc₀ : 0 < c₀) (hδ : ∀ j, 0 < δ j)
    (hcα : 1 ≤ eagvCInf c₀ δ * eagvAlphaInf O.R α₀)
    (hzStar : O.G zStar = 0) (z₀ : H)
    {idx : ℕ → Ω → Fin N × Fin N × Fin N}
    (hidx : IsIIDUniformTriples idx μ) (k : ℕ) :
    ∫ ω, ‖O.G (stochEagvTrajectory O α₀ c₀ δ z₀ z₀ idx k ω).1‖ ^ 2 ∂μ ≤
      4 * ((α₀ * O.R ^ 2 + c₀) * ‖z₀ - zStar‖ ^ 2 +
            ∑ j ∈ Finset.range k, ∫ ω, stochEagvRepairedVarError O α₀ c₀ δ z₀ z₀ idx j ω ∂μ) /
          (eagvAlphaInf O.R α₀ * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  have hR_pos : 0 < O.R := O.hR_pos
  have hα₀_wide : α₀ ∈ Set.Ioo 0 (3 / (4 * O.R)) :=
    ⟨hα₀.1, lt_of_lt_of_le hα₀.2 (eagvEta_le_three_div_four_mul hR_pos O.one_le_K_G_bar)⟩
  have hα_inf_pos : 0 < eagvAlphaInf O.R α₀ := (normal_alpha_lemma hR_pos hα₀_wide).2.2.1
  have hden_pos : 0 < eagvAlphaInf O.R α₀ * ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
  have hG_int : Integrable
      (fun ω ↦ eagvAlphaInf O.R α₀ / 4 * ((k : ℝ) + 1) * ((k : ℝ) + 2) *
        ‖O.G (stochEagvTrajectory O α₀ c₀ δ z₀ z₀ idx k ω).1‖ ^ 2) μ :=
    integrable_comp_stochEagvIter O.comp (eagvAlpha O.R α₀) stdBeta
      (stochEagvGamma O.K_G_bar (eagvB stdBeta) (eagvC c₀ δ) δ) z₀ z₀ idx hidx.measurable k
      (fun p ↦ eagvAlphaInf O.R α₀ / 4 * ((k : ℝ) + 1) * ((k : ℝ) + 2) * ‖O.G p.1‖ ^ 2)
  have hV_int : Integrable (stochEagvLyapunovProc O zStar α₀ c₀ δ z₀ z₀ idx k) μ :=
    integrable_comp_stochEagvIter O.comp (eagvAlpha O.R α₀) stdBeta
      (stochEagvGamma O.K_G_bar (eagvB stdBeta) (eagvC c₀ δ) δ) z₀ z₀ idx hidx.measurable k
      (fun p ↦ eagvLyapunov O.G zStar (eagvA (eagvAlpha O.R α₀) stdBeta)
        (eagvB stdBeta) (eagvC c₀ δ) k p.1 p.2)
  have hlb_int :
      eagvAlphaInf O.R α₀ / 4 * ((k : ℝ) + 1) * ((k : ℝ) + 2) *
          ∫ ω, ‖O.G (stochEagvTrajectory O α₀ c₀ δ z₀ z₀ idx k ω).1‖ ^ 2 ∂μ ≤
        ∫ ω, stochEagvLyapunovProc O zStar α₀ c₀ δ z₀ z₀ idx k ω ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono hG_int hV_int fun ω ↦ ?_
    exact eagvLyapunov_ge_grad_norm_sq (G := O.G) (zStar := zStar) (R := O.R) (α₀ := α₀)
      (c₀ := c₀) (α := eagvAlpha O.R α₀) (c := eagvC c₀ δ) (δ := δ) (k := k) hR_pos hα₀_wide
      O.hmono hzStar (fun j ↦ (eagvAlpha_mem_Icc hR_pos hα₀_wide j).1)
      (eagvCInf_le_eagvC hc₀.le fun j ↦ (hδ j).le) hcα
      (stochEagvTrajectory O α₀ c₀ δ z₀ z₀ idx k ω).1
      (stochEagvTrajectory O α₀ c₀ δ z₀ z₀ idx k ω).2
  have hup := integral_stochEagvLyapunovProc_le O hα₀ hc₀ hδ hzStar z₀ hidx k
  rw [le_div_iff₀ hden_pos]
  linarith

/-- Explicit `O(1 / k^2)` expected convergence bound under Condition 4.1
(`SatisfiesSummabilityCondition` with constants `C₁, C₂ > 0`). -/
theorem stochastic_eagv_convergence_rate_of_summabilityCondition {μ : Measure Ω}
    [IsProbabilityMeasure μ] (O : StochasticOracle H N) {zStar : H} {α₀ c₀ C₁ C₂ : ℝ}
    {δ : ℕ → ℝ} (hα₀ : α₀ ∈ Set.Ioo 0 (eagvEta O.R O.K_G_bar))
    (hc₀ : 0 < c₀) (hδ : ∀ j, 0 < δ j)
    (hcα : 1 ≤ eagvCInf c₀ δ * eagvAlphaInf O.R α₀)
    (hzStar : O.G zStar = 0) (z₀ : H)
    {idx : ℕ → Ω → Fin N × Fin N × Fin N}
    (hidx : IsIIDUniformTriples idx μ)
    (hsumm : SatisfiesSummabilityCondition O α₀ c₀ δ z₀ z₀ idx C₁ C₂) (k : ℕ) :
    ∫ ω, ‖O.G (stochEagvTrajectory O α₀ c₀ δ z₀ z₀ idx k ω).1‖ ^ 2 ∂μ ≤
      4 * ((α₀ * O.R ^ 2 + c₀) * ‖z₀ - zStar‖ ^ 2 +
            α₀ * (1 + 4 * α₀ * O.R) * (C₁ + C₂) *
              ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2) /
          (eagvAlphaInf O.R α₀ * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  have hR_pos : 0 < O.R := O.hR_pos
  have hα₀_wide : α₀ ∈ Set.Ioo 0 (3 / (4 * O.R)) :=
    ⟨hα₀.1, lt_of_lt_of_le hα₀.2 (eagvEta_le_three_div_four_mul hR_pos O.one_le_K_G_bar)⟩
  have hα_inf_pos : 0 < eagvAlphaInf O.R α₀ := (normal_alpha_lemma hR_pos hα₀_wide).2.2.1
  have hden_pos : 0 < eagvAlphaInf O.R α₀ * ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
  have hconv := stochastic_eagv_convergence_expectation O hα₀ hc₀ hδ hcα hzStar z₀ hidx k
  have hsum_le :
      (∑ j ∈ Finset.range k, ∫ ω, stochEagvRepairedVarError O α₀ c₀ δ z₀ z₀ idx j ω ∂μ) ≤
        α₀ * (1 + 4 * α₀ * O.R) * (C₁ + C₂) *
          ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc ∫ ω, stochEagvRepairedVarError O α₀ c₀ δ z₀ z₀ idx j ω ∂μ
        ≤ ∫ _, α₀ * (1 + 4 * α₀ * O.R) * (C₁ + C₂) * ((1 : ℝ) / ((j : ℝ) + 1) ^ 2) ∂μ := by
            have hint1 : Integrable (stochEagvRepairedVarError O α₀ c₀ δ z₀ z₀ idx j) μ :=
              integrable_comp_stochEagvIter O.comp (eagvAlpha O.R α₀) stdBeta
                (stochEagvGamma O.K_G_bar (eagvB stdBeta) (eagvC c₀ δ) δ) z₀ z₀ idx
                hidx.measurable j
                (fun p ↦
                  eagvA (eagvAlpha O.R α₀) stdBeta j *
                      (1 + 2 * eagvAlpha O.R α₀ j * O.R) * oracleVar O p.1 +
                    eagvA (eagvAlpha O.R α₀) stdBeta j *
                        (1 + 2 * eagvAlpha O.R α₀ j * O.R / (1 - stdBeta j)) *
                      ((N : ℝ)⁻¹ * ∑ i₁ : Fin N,
                        oracleVar O (stochEagvHalf O.comp (eagvAlpha O.R α₀ j)
                          (stdBeta j) p.1 p.2 i₁)))
            exact integral_mono hint1 (integrable_const _) fun ω ↦
              stochEagvRepairedVarError_le_of_summabilityCondition O hα₀_wide hsumm j ω
      _ = α₀ * (1 + 4 * α₀ * O.R) * (C₁ + C₂) * ((1 : ℝ) / ((j : ℝ) + 1) ^ 2) := by
            simp [Measure.real, measure_univ]
  refine hconv.trans ?_
  exact div_le_div_of_nonneg_right (by linarith) hden_pos.le

end ConvergenceRateAndCounterexamples

end Papers.arxiv_2506_07290

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Lotidis, Panayotis Mertikopoulos,
   Nicholas Bambos, Jose Blanchet, "Robust equilibria in continuous games: From strategic to
   dynamic robustness", arXiv:2512.08138 (v1), https://arxiv.org/abs/2512.08138. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08138.ConvergenceRates
public import Papers.arxiv_2512_08138.SpsaDynamics

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.InfinitePi

/-!
# Payoff-Based FTRL Convergence and Polyhedral Rates under SPSA Feedback (`arXiv:2512.08138v1`)

Formalization under standard Lean axioms of high-probability local convergence (both dual-sublevel
and primal-neighborhood initializations), almost-sure Cesàro error vanishing, polyhedral
decomposable and simplex exponential-weights convergence rates, and a concrete non-vacuity witness
for `thm:SPSA` (Section 4.2 and Appendix C.2) of Kyriakos Lotidis, Panayotis Mertikopoulos,
Nicholas Bambos, and Jose Blanchet, *Robust equilibria in continuous games: From strategic to
dynamic robustness* (`arXiv:2512.08138v1`).

## Main declarations

- **High-probability local convergence (`thm:SPSA`)**: `tendsto_spsaPlay_high_prob`,
  `tendsto_spsaPlay_high_prob_nhdsWithin_proxDom`.
- **Almost-sure error law & polyhedral / simplex rates (`thm:SPSA`)**:
  `ae_tendsto_inv_smul_sum_spsaErr_zero`, `ae_rate_spsaPlay_of_polyhedral`,
  `ae_two_sided_rate_spsaPlay_of_polyhedral`, `ae_exp_rate_spsaPlay_of_simplex_logit`.
- **Non-vacuity witness**: `exists_spsa_convergence_witness`.

## Source correspondence

- `thm:SPSA` (`Body/Dynamic.tex:139-153`, `Appendix/App-Dynamic.tex:514-644`):
  `tendsto_spsaPlay_high_prob`, `tendsto_spsaPlay_high_prob_nhdsWithin_proxDom`,
  `ae_tendsto_inv_smul_sum_spsaErr_zero`, `ae_rate_spsaPlay_of_polyhedral`,
  `ae_two_sided_rate_spsaPlay_of_polyhedral`, `ae_exp_rate_spsaPlay_of_simplex_logit`.
-/

public section

namespace Papers.arxiv_2512_08138

open Filter Finset MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal Topology InnerProductSpace

private lemma exists_spsa_uniform_bounds {N : ℕ} {E : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] (G : ContinuousGame N E) (b : SpsaBasis G.X)
    {L : Fin N → ℝ≥0} (hu_lip : ∀ i, LipschitzOnWith (L i) (gradient (G.u i)) G.feasibleSet)
    {p : PiLp 2 E} (hp : p ∈ G.feasibleSet) {r : Fin N → ℝ} (hr : ∀ i, 0 < r i)
    (hp_ball : ∀ i (v : E i), v ∈ vectorSpan ℝ (G.X i) → ‖v‖ = 1 → p i + r i • v ∈ G.X i) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ x ∈ G.feasibleSet, ∀ δ : ℝ, 0 < δ → (∀ i, δ ≤ r i) →
        ∀ d : SpsaDir G.X, ‖spsaEstimate G.X b G.u x p r δ d‖ ≤ C₂ / δ) ∧
      (∀ x ∈ G.feasibleSet, ∀ δ : ℝ, 0 < δ → (∀ i, δ ≤ r i) →
        ‖((Fintype.card (SpsaDir G.X) : ℝ)⁻¹ •
          ∑ d : SpsaDir G.X, spsaEstimate G.X b G.u x p r δ d) - G.payFieldTangent x‖ ≤
          C₁ * δ) := by
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := G.exists_norm_spsaEstimate_le b hp hr hp_ball
  have hu_lip' : ∀ i, LipschitzOnWith (L i) (gradient (G.u i))
      (Papers.arxiv_2512_08138.feasibleSet G.X) := by
    simpa only [← G.feasibleSet_eq] using hu_lip
  obtain ⟨C₁, hC₁_nn, hC₁⟩ :=
    exists_norm_expectation_spsaEstimate_sub_le G.isCompact_X G.convex_X b
      (fun i y _ ↦ (G.contDiff_u i).differentiable one_ne_zero y) hu_lip'
      (G.feasibleSet_eq ▸ hp) hr hp_ball
  refine ⟨C₁, C₂, hC₁_nn, hC₂_nn, hC₂, fun x hx δ_r hδ_r hδ_r_le ↦ ?_⟩
  rw [← G.payFieldTangent_eq]
  exact hC₁ x (G.feasibleSet_eq ▸ hx) δ_r hδ_r hδ_r_le

private lemma spsa_schedule_noise_bias {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {E : Fin N → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)] {ℱ : Filtration ℕ mΩ}
    (G : ContinuousGame N E) (R : Regularizer (PiLp 2 E) G.feasibleSet) (b : SpsaBasis G.X)
    {p : PiLp 2 E} (hp : p ∈ G.feasibleSet) {r : Fin N → ℝ} (hr : ∀ i, 0 < r i)
    (hp_ball : ∀ i (v : E i), v ∈ vectorSpan ℝ (G.X i) → ‖v‖ = 1 → p i + r i • v ∈ G.X i)
    (γ : ℝ) {δ₀ β : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_le : ∀ i, δ₀ ≤ r i) (hβ0 : 0 < β)
    {σ : ℕ → Ω → SpsaDir G.X} (hσ_meas : ∀ k, Measurable[ℱ (k + 1)] (σ k))
    (hσ_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (σ k) MeasurableSpace.pi) P)
    (hσ_unif : ∀ k (d : SpsaDir G.X), P.real (σ k ⁻¹' {d}) = (Fintype.card (SpsaDir G.X) : ℝ)⁻¹)
    (y₀ : PiLp 2 E) {C₁ C₂ q : ℝ} (hq : 0 < q)
    (hC₂ : ∀ x ∈ G.feasibleSet, ∀ δ : ℝ, 0 < δ → (∀ i, δ ≤ r i) →
      ∀ d : SpsaDir G.X, ‖spsaEstimate G.X b G.u x p r δ d‖ ≤ C₂ / δ)
    (hC₁' : ∀ x ∈ G.feasibleSet, ∀ δ : ℝ, 0 < δ → (∀ i, δ ≤ r i) →
      ‖((Fintype.card (SpsaDir G.X) : ℝ)⁻¹ •
        ∑ d : SpsaDir G.X, spsaEstimate G.X b G.u x p r δ d) - G.payFieldTangent x‖ ≤ C₁ * δ) :
    (∀ k, StronglyMeasurable[ℱ (k + 1)]
        (spsaNoise G R b p r γ (spsaStepRadius δ₀ β) σ y₀ ℱ P k)) ∧
      (∀ k, P[spsaNoise G R b p r γ (spsaStepRadius δ₀ β) σ y₀ ℱ P k | ℱ k] =ᵐ[P] 0) ∧
      (∀ k, Integrable (fun ω ↦
        ‖spsaNoise G R b p r γ (spsaStepRadius δ₀ β) σ y₀ ℱ P k ω‖ ^ q) P) ∧
      (∀ k, ∫ ω, ‖spsaNoise G R b p r γ (spsaStepRadius δ₀ β) σ y₀ ℱ P k ω‖ ^ q ∂P ≤
        ((2 * C₂ / δ₀) * ((k + 1 : ℕ) : ℝ) ^ β) ^ q) ∧
      (∀ᵐ ω ∂P, ∀ k : ℕ,
        ‖spsaBias G R b p r γ (spsaStepRadius δ₀ β) σ y₀ ℱ P k ω‖ ≤
          C₁ * spsaStepRadius δ₀ β k) := by
  have hδ_seq_pos : ∀ k, 0 < spsaStepRadius δ₀ β k := fun k ↦ spsaStepRadius_pos hδ₀_pos k
  have hδ_seq_le : ∀ k i, spsaStepRadius δ₀ β k ≤ r i := fun k i ↦
    (spsaStepRadius_le hδ₀_pos.le hβ0.le k).trans (hδ₀_le i)
  obtain ⟨hU_sm, hU_ce, hU_int, hU_bd_raw⟩ := spsaNoise_properties (P := P) (q := q) G R b γ
    hδ_seq_pos hδ_seq_le hσ_meas y₀ hC₂ hq
  refine ⟨hU_sm, hU_ce, hU_int, fun k ↦ (hU_bd_raw k).trans_eq ?_,
    ae_forall_norm_spsaBias_le G R b hp hr hp_ball γ hδ_seq_pos hδ_seq_le
      hσ_meas hσ_indep hσ_unif y₀ hC₁'⟩
  congr 1
  rw [spsaStepRadius_def, div_div_eq_mul_div, mul_div_right_comm]

/-! ### Section 1: Main `thm:SPSA` Convergence and Polyhedral Rate Theorems -/

section MainSpsaTheorems

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {N : ℕ} {E : Fin N → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]

/-- High-probability local convergence of constant-step-size `FTRL` under `SPSA` payoff-based
feedback (`thm:SPSA`, dual-sublevel initialization): for any strategically robust equilibrium
`xStar`, any regularizer `R`, Lipschitz payoff gradients, exploration schedule
`δ_k = δ₀ / (k + 1) ^ β` with `β ∈ (0, 1 / 2)` and `0 < δ₀ ≤ r i`, and confidence level `δ > 0`,
for all sufficiently small step sizes `0 < γ ≤ γ₀` and dual initializations in
`{y₀ | ∀ z ∈ D, ⟪y₀, z⟫_ℝ < -M₀}`, `spsaPlay` converges to `xStar` with probability `≥ 1 - δ`. -/
theorem tendsto_spsaPlay_high_prob (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) {xStar : PiLp 2 E}
    (hrob : G.IsStrategicallyRobust xStar) (b : SpsaBasis G.X) {L : Fin N → ℝ≥0}
    (hu_lip : ∀ i, LipschitzOnWith (L i) (gradient (G.u i)) G.feasibleSet)
    {p : PiLp 2 E} (hp : p ∈ G.feasibleSet) {r : Fin N → ℝ} (hr : ∀ i, 0 < r i)
    (hp_ball : ∀ i (v : E i), v ∈ vectorSpan ℝ (G.X i) → ‖v‖ = 1 → p i + r i • v ∈ G.X i)
    {ℱ : Filtration ℕ mΩ} {σ : ℕ → Ω → SpsaDir G.X}
    (hσ_meas : ∀ k, Measurable[ℱ (k + 1)] (σ k))
    (hσ_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (σ k) MeasurableSpace.pi) P)
    (hσ_unif : ∀ k (d : SpsaDir G.X), P.real (σ k ⁻¹' {d}) = (Fintype.card (SpsaDir G.X) : ℝ)⁻¹)
    {δ₀ β : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_le : ∀ i, δ₀ ≤ r i)
    (hβ0 : 0 < β) (hβ1 : β < 1 / 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (D : Finset (PiLp 2 E)) (M₀ γ₀ : ℝ),
      0 < M₀ ∧ 0 < γ₀ ∧ (∀ z ∈ D, ‖z‖ = 1) ∧
      tangentCone G.feasibleSet xStar ⊆
        (PointedCone.hull ℝ (D : Set (PiLp 2 E)) : Set (PiLp 2 E)) ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ y₀ : PiLp 2 E, (∀ z ∈ D, ⟪y₀, z⟫_ℝ < -M₀) →
        1 - δ ≤ P.real {ω | Filter.Tendsto
          (fun n ↦ spsaPlay G R b p r γ (spsaStepRadius δ₀ β) σ y₀ n ω)
          Filter.atTop (𝓝 xStar)} := by
  obtain ⟨D, r_sub, c, M, _hr, hc, hM, hD_unit, hD_cone, hfield, hsublevel⟩ :=
    exists_robust_cone_cover_and_sublevel G R hrob
  obtain ⟨C₁, C₂, hC₁_nn, hC₂_nn, hC₂, hC₁'⟩ := exists_spsa_uniform_bounds G b hu_lip hp hr hp_ball
  obtain ⟨μ, q, hμ0, hμ1, h1μ_lt, hq2, hp1⟩ := exists_spsa_exponents hβ0 hβ1
  have hβ_lt1 : β < 1 := by linarith
  let c₂ : ℝ := c / 2
  have hc₂ : 0 < c₂ := half_pos hc
  let M_noise : ℝ := 2 * C₂ / δ₀
  have hM_noise : 0 ≤ M_noise := by positivity
  let S_p : ℝ := ∑' m : ℕ, 1 / ((m + 1 : ℕ) : ℝ) ^ (q * (μ - 1 / 2 - β))
  have hSp_nn : 0 ≤ S_p := tsum_nonneg fun _ ↦ by positivity
  obtain ⟨γ₀, hγ₀_pos, hγ₀_bd⟩ := exists_spsa_small_stepsize
    (A := (D.card : ℝ)) (B := C₁ * δ₀ / (1 - β)) (C := bdgTailConst c₂ q)
    (D_bd := M_noise ^ q * S_p) (μ := μ) (q := q) (δ := δ) (ε := c₂)
    (Nat.cast_nonneg _) (div_nonneg (mul_nonneg hC₁_nn hδ₀_pos.le) (sub_pos.mpr hβ_lt1).le)
    (bdgTailConst_pos hc₂ q).le (mul_nonneg (Real.rpow_nonneg hM_noise q) hSp_nn)
    hμ1 (by linarith) hδ hc₂
  refine ⟨D, M + c, γ₀, by linarith, hγ₀_pos, hD_unit, hD_cone, fun γ hγ hγ_le y₀ hy₀ ↦ ?_⟩
  let δ_seq : ℕ → ℝ := spsaStepRadius δ₀ β
  obtain ⟨hU_sm, hU_ce, hU_int, hU_bd, hbias_ae⟩ :=
    spsa_schedule_noise_bias (q := q) G R b hp hr hp_ball γ
    hδ₀_pos hδ₀_le hβ0 hσ_meas hσ_indep hσ_unif y₀ (by linarith) hC₂ hC₁'
  have hnoise_prob := prob_forall_inner_rescaled_martingale_le_ge_of_rpow_growth hU_sm hU_ce hq2
    hU_int hM_noise hβ0.le hU_bd (fun z hz ↦ (hD_unit z hz).le) hγ hc₂ hp1
  obtain ⟨hbias_coeff, htail_le⟩ := hγ₀_bd γ hγ hγ_le
  have htail_le' : (D.card : ℝ) * (bdgTailConst c₂ q * γ ^ (q * (1 - μ)) * M_noise ^ q * S_p) ≤
      δ := by
    simpa only [mul_assoc] using htail_le
  let goodNoise : Set Ω := {ω | ∀ z ∈ D, ∀ n : ℕ, 0 < n →
    |⟪γ • ∑ k ∈ Finset.range n, spsaNoise G R b p r γ δ_seq σ y₀ ℱ P k ω, z⟫_ℝ| ≤
      c₂ * (γ * (n : ℝ)) ^ μ}
  let goodBias : Set Ω := {ω | ∀ k : ℕ,
    ‖spsaBias G R b p r γ δ_seq σ y₀ ℱ P k ω‖ ≤ C₁ * δ_seq k}
  have hsub_ev : goodNoise ∩ goodBias ⊆
      {ω | Filter.Tendsto (fun n ↦ spsaPlay G R b p r γ δ_seq σ y₀ n ω)
        Filter.atTop (𝓝 xStar)} := by
    intro ω ⟨hω_n, hω_b⟩
    simp only [Set.mem_ofPred_eq]
    have hconv := tendsto_mirrorMap_of_abs_dual_sublevel_drift G R hrob.mem_feasibleSet hD_unit
      hD_cone hc hγ hμ0 hμ1 hfield hsublevel
      (y := fun n ↦ spsaDualLift G R b p r γ δ_seq σ y₀ n ω)
      (err := fun n ↦ spsaNoise G R b p r γ δ_seq σ y₀ ℱ P n ω +
        spsaBias G R b p r γ δ_seq σ y₀ ℱ P n ω)
      (fun z hz ↦ by rw [spsaDualLift_zero]; linarith [hy₀ z hz])
      (fun n ↦ spsaDualLift_succ G R b p r γ δ_seq σ y₀ ℱ P n ω)
      (fun z hz n hn ↦ by
        rw [Finset.sum_add_distrib, smul_add, inner_add_left]
        have h1 : |⟪γ • ∑ k ∈ Finset.range n, spsaNoise G R b p r γ δ_seq σ y₀ ℱ P k ω, z⟫_ℝ| ≤
            c₂ * (γ * (n : ℝ)) ^ μ := hω_n z hz n hn
        have h2 : |⟪γ • ∑ k ∈ Finset.range n, spsaBias G R b p r γ δ_seq σ y₀ ℱ P k ω, z⟫_ℝ| ≤
            c₂ * (γ * (n : ℝ)) ^ μ := by
          calc |⟪γ • ∑ k ∈ Finset.range n, spsaBias G R b p r γ δ_seq σ y₀ ℱ P k ω, z⟫_ℝ|
              ≤ ‖γ • ∑ k ∈ Finset.range n, spsaBias G R b p r γ δ_seq σ y₀ ℱ P k ω‖ * ‖z‖ :=
                abs_real_inner_le_norm _ _
            _ = ‖γ • ∑ k ∈ Finset.range n, spsaBias G R b p r γ δ_seq σ y₀ ℱ P k ω‖ := by
                rw [hD_unit z hz, mul_one]
            _ ≤ (C₁ * δ₀ / (1 - β) * γ ^ (1 - μ)) * (γ * (n : ℝ)) ^ μ :=
                norm_smul_sum_spsaBias_le hC₁_nn hδ₀_pos hβ0 hβ_lt1 hγ h1μ_lt hω_b hn
            _ ≤ c₂ * (γ * (n : ℝ)) ^ μ :=
                mul_le_mul_of_nonneg_right hbias_coeff (Real.rpow_nonneg (by positivity) _)
        calc |⟪γ • ∑ k ∈ Finset.range n, spsaNoise G R b p r γ δ_seq σ y₀ ℱ P k ω, z⟫_ℝ +
                ⟪γ • ∑ k ∈ Finset.range n, spsaBias G R b p r γ δ_seq σ y₀ ℱ P k ω, z⟫_ℝ|
            ≤ |⟪γ • ∑ k ∈ Finset.range n, spsaNoise G R b p r γ δ_seq σ y₀ ℱ P k ω, z⟫_ℝ| +
              |⟪γ • ∑ k ∈ Finset.range n, spsaBias G R b p r γ δ_seq σ y₀ ℱ P k ω, z⟫_ℝ| :=
              abs_add_le _ _
          _ ≤ c₂ * (γ * (n : ℝ)) ^ μ + c₂ * (γ * (n : ℝ)) ^ μ := add_le_add h1 h2
          _ = c * (γ * (n : ℝ)) ^ μ := by dsimp only [c₂]; ring)
    simpa only [mirrorMap_spsaDualLift] using hconv
  have hprob_inter : P.real (goodNoise ∩ goodBias) = P.real goodNoise :=
    measureReal_inter_ae_eq hbias_ae
  calc 1 - δ
      ≤ 1 - (D.card : ℝ) * (bdgTailConst c₂ q * γ ^ (q * (1 - μ)) * M_noise ^ q * S_p) :=
        sub_le_sub_left htail_le' 1
    _ ≤ P.real goodNoise := hnoise_prob
    _ = P.real (goodNoise ∩ goodBias) := hprob_inter.symm
    _ ≤ P.real {ω | Filter.Tendsto (fun n ↦ spsaPlay G R b p r γ δ_seq σ y₀ n ω)
          Filter.atTop (𝓝 xStar)} := measureReal_mono hsub_ev

/-- Main high-probability `SPSA` convergence theorem (`thm:SPSA`, primal-neighborhood
initialization): for any strategically robust equilibrium `xStar`, any regularizer `R`, Lipschitz
payoff gradients, exploration schedule `δ_k = δ₀ / (k + 1) ^ β` (`0 < β < 1 / 2`, `0 < δ₀ ≤ r i`),
and confidence level `δ > 0`, there exist `U_nhd ∈ 𝓝[proxDom G.feasibleSet R] xStar` and `γ₀ > 0`
such that for all `0 < γ ≤ γ₀` and `R.mirrorMap y₀ ∈ U_nhd`, `spsaPlay` converges to `xStar` with
probability at least `1 - δ`. -/
theorem tendsto_spsaPlay_high_prob_nhdsWithin_proxDom (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) {xStar : PiLp 2 E}
    (hrob : G.IsStrategicallyRobust xStar) (b : SpsaBasis G.X) {L : Fin N → ℝ≥0}
    (hu_lip : ∀ i, LipschitzOnWith (L i) (gradient (G.u i)) G.feasibleSet)
    {p : PiLp 2 E} (hp : p ∈ G.feasibleSet) {r : Fin N → ℝ} (hr : ∀ i, 0 < r i)
    (hp_ball : ∀ i (v : E i), v ∈ vectorSpan ℝ (G.X i) → ‖v‖ = 1 → p i + r i • v ∈ G.X i)
    {ℱ : Filtration ℕ mΩ} {σ : ℕ → Ω → SpsaDir G.X}
    (hσ_meas : ∀ k, Measurable[ℱ (k + 1)] (σ k))
    (hσ_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (σ k) MeasurableSpace.pi) P)
    (hσ_unif : ∀ k (d : SpsaDir G.X), P.real (σ k ⁻¹' {d}) = (Fintype.card (SpsaDir G.X) : ℝ)⁻¹)
    {δ₀ β : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_le : ∀ i, δ₀ ≤ r i)
    (hβ0 : 0 < β) (hβ1 : β < 1 / 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U_nhd ∈ 𝓝[proxDom G.feasibleSet R] xStar, ∃ γ₀ > 0,
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ y₀ : PiLp 2 E, R.mirrorMap y₀ ∈ U_nhd →
        1 - δ ≤ P.real {ω | Filter.Tendsto
          (fun n ↦ spsaPlay G R b p r γ (spsaStepRadius δ₀ β) σ y₀ n ω)
          Filter.atTop (𝓝 xStar)} := by
  obtain ⟨D, r_ball, c, B, hr_ball, hc, hB, hD_unit, hD_cone, hfield_var, hfield_D, hfield_bd⟩ :=
    exists_robust_cone_cover_and_primal_ball G hrob
  let ρ_init : ℝ := min (r_ball / 4) (c * r_ball / (8 * B))
  have hρ_init : 0 < ρ_init := lt_min (by positivity) (by positivity)
  let U_nhd : Set (PiLp 2 E) := proxDom G.feasibleSet R ∩ Metric.ball xStar ρ_init
  have hU_nhd : U_nhd ∈ 𝓝[proxDom G.feasibleSet R] xStar :=
    inter_mem_nhdsWithin (proxDom G.feasibleSet R) (Metric.ball_mem_nhds xStar hρ_init)
  let ε : ℝ := min (R.modulus * (r_ball / 4)) (c / 2)
  have hε_pos : 0 < ε := lt_min (mul_pos R.modulus_pos (by positivity)) (half_pos hc)
  let ε₂ : ℝ := ε / 2
  have hε₂_pos : 0 < ε₂ := half_pos hε_pos
  obtain ⟨C₁, C₂, hC₁_nn, hC₂_nn, hC₂, hC₁'⟩ := exists_spsa_uniform_bounds G b hu_lip hp hr hp_ball
  obtain ⟨μ, q, hμ0, hμ1, h1μ_lt, hq2, hp1⟩ := exists_spsa_exponents hβ0 hβ1
  have hβ_lt1 : β < 1 := by linarith
  let M_noise : ℝ := 2 * C₂ / δ₀
  have hM_noise : 0 ≤ M_noise := by positivity
  let S_p : ℝ := ∑' m : ℕ, 1 / ((m + 1 : ℕ) : ℝ) ^ (q * (μ - 1 / 2 - β))
  have hSp_nn : 0 ≤ S_p := tsum_nonneg fun _ ↦ by positivity
  obtain ⟨γ₀, hγ₀_pos, hγ₀_bd⟩ := exists_spsa_small_stepsize
    (A := (Module.finrank ℝ (PiLp 2 E) : ℝ) ^ (1 + q / 2)) (B := C₁ * δ₀ / (1 - β))
    (C := bdgTailConst ε₂ q) (D_bd := M_noise ^ q * S_p) (μ := μ) (q := q) (δ := δ) (ε := ε₂)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (div_nonneg (mul_nonneg hC₁_nn hδ₀_pos.le) (sub_pos.mpr hβ_lt1).le)
    (bdgTailConst_pos hε₂_pos q).le (mul_nonneg (Real.rpow_nonneg hM_noise q) hSp_nn)
    hμ1 (by linarith) hδ hε₂_pos
  refine ⟨U_nhd, hU_nhd, γ₀, hγ₀_pos, fun γ hγ hγ_le y₀ hy₀ ↦ ?_⟩
  have hy₀_ball : ‖R.mirrorMap y₀ - xStar‖ < ρ_init := mem_ball_iff_norm.mp hy₀.2
  let δ_seq : ℕ → ℝ := spsaStepRadius δ₀ β
  obtain ⟨hU_sm, hU_ce, hU_int, hU_bd, hbias_ae⟩ :=
    spsa_schedule_noise_bias (q := q) G R b hp hr hp_ball γ
    hδ₀_pos hδ₀_le hβ0 hσ_meas hσ_indep hσ_unif y₀ (by linarith) hC₂ hC₁'
  have hnoise_prob := prob_forall_norm_rescaled_martingale_le_ge_of_rpow_growth hU_sm hU_ce hq2
    hU_int hM_noise hβ0.le hU_bd hγ hε₂_pos hp1
  obtain ⟨hbias_coeff, htail_le⟩ := hγ₀_bd γ hγ hγ_le
  have htail_le' : (Module.finrank ℝ (PiLp 2 E) : ℝ) ^ (1 + q / 2) *
      (bdgTailConst ε₂ q * γ ^ (q * (1 - μ)) * M_noise ^ q * S_p) ≤ δ := by
    simpa only [mul_assoc] using htail_le
  let goodNoise : Set Ω := {ω | ∀ n : ℕ, 0 < n →
    ‖γ • ∑ k ∈ Finset.range n, spsaNoise G R b p r γ δ_seq σ y₀ ℱ P k ω‖ ≤
      ε₂ * (γ * (n : ℝ)) ^ μ}
  let goodBias : Set Ω := {ω | ∀ k : ℕ,
    ‖spsaBias G R b p r γ δ_seq σ y₀ ℱ P k ω‖ ≤ C₁ * δ_seq k}
  have hsub_ev : goodNoise ∩ goodBias ⊆
      {ω | Filter.Tendsto (fun n ↦ spsaPlay G R b p r γ δ_seq σ y₀ n ω)
        Filter.atTop (𝓝 xStar)} := by
    intro ω ⟨hω_n, hω_b⟩
    simp only [Set.mem_ofPred_eq]
    have hconv := (tendsto_mirrorMap_of_primal_ball_drift G R hrob.mem_feasibleSet hD_unit hD_cone
      hr_ball hc hB hγ hμ0 hμ1 hε_pos.le (min_le_left _ _) (min_le_right _ _)
      hfield_var hfield_D hfield_bd
      (y := fun n ↦ spsaDualLift G R b p r γ δ_seq σ y₀ n ω)
      (err := fun n ↦ spsaNoise G R b p r γ δ_seq σ y₀ ℱ P n ω +
        spsaBias G R b p r γ δ_seq σ y₀ ℱ P n ω)
      (by rw [spsaDualLift_zero]; exact hy₀_ball)
      (fun n ↦ spsaDualLift_succ G R b p r γ δ_seq σ y₀ ℱ P n ω)
      (fun n hn ↦ by
        rw [Finset.sum_add_distrib, smul_add]
        have h1 := hω_n n hn
        have h2 : ‖γ • ∑ k ∈ Finset.range n, spsaBias G R b p r γ δ_seq σ y₀ ℱ P k ω‖ ≤
            ε₂ * (γ * (n : ℝ)) ^ μ :=
          (norm_smul_sum_spsaBias_le hC₁_nn hδ₀_pos hβ0 hβ_lt1 hγ h1μ_lt hω_b hn).trans
            (mul_le_mul_of_nonneg_right hbias_coeff (Real.rpow_nonneg (by positivity) _))
        calc ‖γ • ∑ k ∈ Finset.range n, spsaNoise G R b p r γ δ_seq σ y₀ ℱ P k ω +
                γ • ∑ k ∈ Finset.range n, spsaBias G R b p r γ δ_seq σ y₀ ℱ P k ω‖
            ≤ ‖γ • ∑ k ∈ Finset.range n, spsaNoise G R b p r γ δ_seq σ y₀ ℱ P k ω‖ +
              ‖γ • ∑ k ∈ Finset.range n, spsaBias G R b p r γ δ_seq σ y₀ ℱ P k ω‖ :=
              norm_add_le _ _
          _ ≤ ε₂ * (γ * (n : ℝ)) ^ μ + ε₂ * (γ * (n : ℝ)) ^ μ := add_le_add h1 h2
          _ = ε * (γ * (n : ℝ)) ^ μ := by dsimp only [ε₂]; ring)).2.1
    simpa only [mirrorMap_spsaDualLift] using hconv
  have hprob_inter : P.real (goodNoise ∩ goodBias) = P.real goodNoise :=
    measureReal_inter_ae_eq hbias_ae
  calc 1 - δ
      ≤ 1 - (Module.finrank ℝ (PiLp 2 E) : ℝ) ^ (1 + q / 2) *
          (bdgTailConst ε₂ q * γ ^ (q * (1 - μ)) * M_noise ^ q * S_p) :=
        sub_le_sub_left htail_le' 1
    _ ≤ P.real goodNoise := hnoise_prob
    _ = P.real (goodNoise ∩ goodBias) := hprob_inter.symm
    _ ≤ P.real {ω | Filter.Tendsto (fun n ↦ spsaPlay G R b p r γ δ_seq σ y₀ n ω)
          Filter.atTop (𝓝 xStar)} := measureReal_mono hsub_ev

/-- Almost-sure Cesàro vanishing of the combined `SPSA` noise-plus-bias error for any step size `γ`,
feasible initial exploration radius `0 < δ₀ ≤ r i`, and exponent `β ∈ (0, 1 / 2)`. -/
theorem ae_tendsto_inv_smul_sum_spsaErr_zero (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (b : SpsaBasis G.X) {L : Fin N → ℝ≥0}
    (hu_lip : ∀ i, LipschitzOnWith (L i) (gradient (G.u i)) G.feasibleSet)
    {p : PiLp 2 E} (hp : p ∈ G.feasibleSet) {r : Fin N → ℝ} (hr : ∀ i, 0 < r i)
    (hp_ball : ∀ i (v : E i), v ∈ vectorSpan ℝ (G.X i) → ‖v‖ = 1 → p i + r i • v ∈ G.X i)
    {ℱ : Filtration ℕ mΩ} {σ : ℕ → Ω → SpsaDir G.X}
    (hσ_meas : ∀ k, Measurable[ℱ (k + 1)] (σ k))
    (hσ_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (σ k) MeasurableSpace.pi) P)
    (hσ_unif : ∀ k (d : SpsaDir G.X), P.real (σ k ⁻¹' {d}) = (Fintype.card (SpsaDir G.X) : ℝ)⁻¹)
    (γ : ℝ) {δ₀ β : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_le : ∀ i, δ₀ ≤ r i)
    (hβ0 : 0 < β) (hβ1 : β < 1 / 2) (y₀ : PiLp 2 E) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
        (spsaNoise G R b p r γ (spsaStepRadius δ₀ β) σ y₀ ℱ P k ω +
          spsaBias G R b p r γ (spsaStepRadius δ₀ β) σ y₀ ℱ P k ω))
      Filter.atTop (𝓝 0) := by
  obtain ⟨C₁, C₂, hC₁_nn, hC₂_nn, hC₂, hC₁'⟩ := exists_spsa_uniform_bounds G b hu_lip hp hr hp_ball
  obtain ⟨μ, q, _hμ0, hμ1, _h1μ_lt, hq2, hp1⟩ := exists_spsa_exponents hβ0 hβ1
  have hβ_lt1 : β < 1 := by linarith
  let δ_seq : ℕ → ℝ := spsaStepRadius δ₀ β
  let M_noise : ℝ := 2 * C₂ / δ₀
  have hM_noise : 0 ≤ M_noise := by positivity
  obtain ⟨hU_sm, hU_ce, hU_int, hU_bd, hbias_ae⟩ :=
    spsa_schedule_noise_bias (q := q) G R b hp hr hp_ball γ
    hδ₀_pos hδ₀_le hβ0 hσ_meas hσ_indep hσ_unif y₀ (by linarith) hC₂ hC₁'
  have hnoise_ae := ae_eventually_norm_rescaled_martingale_le_of_rpow_growth hU_sm hU_ce hq2 hU_int
    hM_noise hβ0.le hU_bd (γ := 1) (c := 1) zero_lt_one zero_lt_one hp1
  have htend_noise_pow : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 - μ))) Filter.atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hμ1)).comp tendsto_natCast_atTop_atTop
  have htend_bias_pow :
      Filter.Tendsto (fun n : ℕ ↦ (C₁ * δ₀ / (1 - β)) * (n : ℝ) ^ (-β)) Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop hβ0).comp tendsto_natCast_atTop_atTop).const_mul
        (C₁ * δ₀ / (1 - β))
  filter_upwards [hnoise_ae, hbias_ae] with ω hω_n hω_b
  have h_n0 : Filter.Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, spsaNoise G R b p r γ δ_seq σ y₀ ℱ P k ω)
      Filter.atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ htend_noise_pow
    filter_upwards [hω_n, Filter.eventually_ge_atTop (1 : ℕ)] with n hn_le hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    simp only [one_smul, one_mul] at hn_le
    calc ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, spsaNoise G R b p r γ δ_seq σ y₀ ℱ P k ω‖
        = (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.range n, spsaNoise G R b p r γ δ_seq σ y₀ ℱ P k ω‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      _ ≤ (n : ℝ)⁻¹ * (n : ℝ) ^ μ := mul_le_mul_of_nonneg_left hn_le (inv_nonneg.mpr hn_pos.le)
      _ = (n : ℝ) ^ (-(1 - μ)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
          congr 1; ring
  have h_b0 : Filter.Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, spsaBias G R b p r γ δ_seq σ y₀ ℱ P k ω)
      Filter.atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ htend_bias_pow
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have h1β : 0 < 1 - β := sub_pos.mpr hβ_lt1
    have hsum_bd : ‖∑ k ∈ Finset.range n, spsaBias G R b p r γ δ_seq σ y₀ ℱ P k ω‖ ≤
        (C₁ * δ₀ / (1 - β)) * (n : ℝ) ^ (1 - β) := by
      have h1 : ‖∑ k ∈ Finset.range n, spsaBias G R b p r γ δ_seq σ y₀ ℱ P k ω‖ ≤
          (C₁ * δ₀) * ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ (-β) := by
        calc ‖∑ k ∈ Finset.range n, spsaBias G R b p r γ δ_seq σ y₀ ℱ P k ω‖
            ≤ ∑ k ∈ Finset.range n, ‖spsaBias G R b p r γ δ_seq σ y₀ ℱ P k ω‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.range n, C₁ * δ_seq k := Finset.sum_le_sum fun k _ ↦ hω_b k
          _ = (C₁ * δ₀) * ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ (-β) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              dsimp only [δ_seq]
              rw [spsaStepRadius_def, Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv, mul_assoc]
      have h2 : ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ (-β) ≤ (n : ℝ) ^ (1 - β) / (1 - β) :=
        (le_div_iff₀' h1β).mpr (sum_nat_succ_rpow_neg_le hβ0 hβ_lt1 n)
      calc ‖∑ k ∈ Finset.range n, spsaBias G R b p r γ δ_seq σ y₀ ℱ P k ω‖
          ≤ (C₁ * δ₀) * ((n : ℝ) ^ (1 - β) / (1 - β)) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hC₁_nn hδ₀_pos.le))
        _ = (C₁ * δ₀ / (1 - β)) * (n : ℝ) ^ (1 - β) := by ring
    calc ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, spsaBias G R b p r γ δ_seq σ y₀ ℱ P k ω‖
        = (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.range n, spsaBias G R b p r γ δ_seq σ y₀ ℱ P k ω‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      _ ≤ (n : ℝ)⁻¹ * ((C₁ * δ₀ / (1 - β)) * (n : ℝ) ^ (1 - β)) :=
          mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.mpr hn_pos.le)
      _ = (C₁ * δ₀ / (1 - β)) * ((n : ℝ)⁻¹ * (n : ℝ) ^ (1 - β)) := by ring
      _ = (C₁ * δ₀ / (1 - β)) * (n : ℝ) ^ (-β) := by
          congr 1
          rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
          congr 1; ring
  simpa only [Finset.sum_add_distrib, smul_add, add_zero] using h_n0.add h_b0

/-- Almost-sure polyhedral decomposable convergence rate for `SPSA` (`thm:SPSA`): on an affinely
constrained polyhedral continuous game with decomposable regularizer `R = ∑ i, decomposableReg θ`,
there exist deterministic constants `K > 0`, `c > 0` such that almost surely whenever
`spsaPlay → xStar`, `‖spsaPlay n ω - xStar‖ ≤ K * θ.rateFun (-c * n)` eventually. -/
theorem ae_rate_spsaPlay_of_polyhedral {m d : Fin N → ℕ}
    (G : ContinuousGame N (fun i ↦ EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i, Matrix (Fin (m i)) (Fin (d i)) ℝ) (b_rhs : ∀ i, Fin (m i) → ℝ)
    (hX : ∀ i, G.X i = polyhedralSetLp (A i) (b_rhs i)) (θ : DecomposableKernel)
    {R : Regularizer (PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))) G.feasibleSet}
    (hR : ∀ x ∈ G.feasibleSet, R x = ∑ i, decomposableReg θ (d i) (x i))
    {xStar : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))}
    (hrob : G.IsStrategicallyRobust xStar) (b : SpsaBasis G.X) {L : Fin N → ℝ≥0}
    (hu_lip : ∀ i, LipschitzOnWith (L i) (gradient (G.u i)) G.feasibleSet)
    {p : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))} (hp : p ∈ G.feasibleSet)
    {r : Fin N → ℝ} (hr : ∀ i, 0 < r i)
    (hp_ball : ∀ i (v : EuclideanSpace ℝ (Fin (d i))),
      v ∈ vectorSpan ℝ (G.X i) → ‖v‖ = 1 → p i + r i • v ∈ G.X i)
    {ℱ : Filtration ℕ mΩ} {σ : ℕ → Ω → SpsaDir G.X}
    (hσ_meas : ∀ k, Measurable[ℱ (k + 1)] (σ k))
    (hσ_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (σ k) MeasurableSpace.pi) P)
    (hσ_unif : ∀ k (dir : SpsaDir G.X),
      P.real (σ k ⁻¹' {dir}) = (Fintype.card (SpsaDir G.X) : ℝ)⁻¹)
    {γ δ₀ β : ℝ} (hγ : 0 < γ) (hδ₀_pos : 0 < δ₀) (hδ₀_le : ∀ i, δ₀ ≤ r i)
    (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (y₀ : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))) :
    ∃ K > 0, ∃ c > 0, ∀ᵐ ω ∂P,
      Filter.Tendsto (fun n ↦ spsaPlay G R b p r γ (spsaStepRadius δ₀ β) σ y₀ n ω)
        Filter.atTop (𝓝 xStar) →
      ∀ᶠ n : ℕ in Filter.atTop,
        ‖spsaPlay G R b p r γ (spsaStepRadius δ₀ β) σ y₀ n ω - xStar‖ ≤
          K * θ.rateFun (-c * (n : ℝ)) := by
  have hrate := G.ae_rate_of_tendsto_and_sublinear_noise A b_rhs hX θ hR hrob hγ
    (y := spsaDualLift G R b p r γ (spsaStepRadius δ₀ β) σ y₀)
    (err := fun k ω ↦ spsaNoise G R b p r γ (spsaStepRadius δ₀ β) σ y₀ ℱ P k ω +
      spsaBias G R b p r γ (spsaStepRadius δ₀ β) σ y₀ ℱ P k ω)
    (.of_forall fun ω n ↦ spsaDualLift_succ G R b p r γ (spsaStepRadius δ₀ β) σ y₀ ℱ P n ω)
    (ae_tendsto_inv_smul_sum_spsaErr_zero G R b hu_lip hp hr hp_ball hσ_meas hσ_indep hσ_unif γ
      hδ₀_pos hδ₀_le hβ0 hβ1 y₀)
  simpa only [mirrorMap_spsaDualLift] using hrate

/-- Steep two-sided almost-sure polyhedral convergence rate for `SPSA` (`thm:SPSA`). -/
theorem ae_two_sided_rate_spsaPlay_of_polyhedral {m d : Fin N → ℕ}
    (G : ContinuousGame N (fun i ↦ EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i, Matrix (Fin (m i)) (Fin (d i)) ℝ) (b_rhs : ∀ i, Fin (m i) → ℝ)
    (hX : ∀ i, G.X i = polyhedralSetLp (A i) (b_rhs i))
    (θ : DecomposableKernel) (hbot : θ.rightSlope = ⊥)
    {R : Regularizer (PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))) G.feasibleSet}
    (hR : ∀ x ∈ G.feasibleSet, R x = ∑ i, decomposableReg θ (d i) (x i))
    {xStar : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))}
    (hrob : G.IsStrategicallyRobust xStar)
    (hact : ∃ i₀ : Fin N,
      (activeCoords (xStar i₀).ofLp \ identZeroCoords (polyhedralSet (A i₀) (b_rhs i₀))).Nonempty)
    (b : SpsaBasis G.X) {L : Fin N → ℝ≥0}
    (hu_lip : ∀ i, LipschitzOnWith (L i) (gradient (G.u i)) G.feasibleSet)
    {p : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))} (hp : p ∈ G.feasibleSet)
    {r : Fin N → ℝ} (hr : ∀ i, 0 < r i)
    (hp_ball : ∀ i (v : EuclideanSpace ℝ (Fin (d i))),
      v ∈ vectorSpan ℝ (G.X i) → ‖v‖ = 1 → p i + r i • v ∈ G.X i)
    {ℱ : Filtration ℕ mΩ} {σ : ℕ → Ω → SpsaDir G.X}
    (hσ_meas : ∀ k, Measurable[ℱ (k + 1)] (σ k))
    (hσ_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (σ k) MeasurableSpace.pi) P)
    (hσ_unif : ∀ k (dir : SpsaDir G.X),
      P.real (σ k ⁻¹' {dir}) = (Fintype.card (SpsaDir G.X) : ℝ)⁻¹)
    {γ δ₀ β : ℝ} (hγ : 0 < γ) (hδ₀_pos : 0 < δ₀) (hδ₀_le : ∀ i, δ₀ ≤ r i)
    (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (y₀ : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))) :
    ∃ k_lo > 0, ∃ c_lo > 0, ∃ K > 0, ∃ c > 0, ∀ᵐ ω ∂P,
      Filter.Tendsto (fun n ↦ spsaPlay G R b p r γ (spsaStepRadius δ₀ β) σ y₀ n ω)
        Filter.atTop (𝓝 xStar) →
      ∀ᶠ n : ℕ in Filter.atTop,
        k_lo * θ.rateFun (-c_lo * (n : ℝ)) ≤
          ‖spsaPlay G R b p r γ (spsaStepRadius δ₀ β) σ y₀ n ω - xStar‖ ∧
        ‖spsaPlay G R b p r γ (spsaStepRadius δ₀ β) σ y₀ n ω - xStar‖ ≤
          K * θ.rateFun (-c * (n : ℝ)) := by
  have hrate := G.ae_two_sided_rate_of_tendsto_and_sublinear_noise A b_rhs hX θ hbot hR hrob
    hact hγ
    (y := spsaDualLift G R b p r γ (spsaStepRadius δ₀ β) σ y₀)
    (err := fun k ω ↦ spsaNoise G R b p r γ (spsaStepRadius δ₀ β) σ y₀ ℱ P k ω +
      spsaBias G R b p r γ (spsaStepRadius δ₀ β) σ y₀ ℱ P k ω)
    (.of_forall fun ω n ↦ spsaDualLift_succ G R b p r γ (spsaStepRadius δ₀ β) σ y₀ ℱ P n ω)
    (ae_tendsto_inv_smul_sum_spsaErr_zero G R b hu_lip hp hr hp_ball hσ_meas hσ_indep hσ_unif γ
      hδ₀_pos hδ₀_le hβ0 hβ1 y₀)
  simpa only [mirrorMap_spsaDualLift] using hrate

/-- Exponential-weights simplex specialization of `thm:SPSA`: on a product of probability simplices
with entropic regularization (`R x = ∑ i, entropicRegularizer (x i)`), almost surely whenever
`spsaPlay → xStar`, `k₁ * exp (-c₁ * n) ≤ ‖spsaPlay n ω - xStar‖ ≤ K₂ * exp (-c₂ * n)`
eventually. -/
theorem ae_exp_rate_spsaPlay_of_simplex_logit {A : Fin N → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (G : ContinuousGame N (fun i ↦ EuclideanSpace ℝ (A i)))
    (hX : ∀ i, G.X i = simplexSet (A i))
    {R : Regularizer (PiLp 2 (fun i ↦ EuclideanSpace ℝ (A i))) G.feasibleSet}
    (hR : ∀ x ∈ G.feasibleSet, R x = ∑ i, entropicRegularizer (x i))
    {xStar : PiLp 2 (fun i ↦ EuclideanSpace ℝ (A i))}
    (hrob : G.IsStrategicallyRobust xStar)
    (hcard : ∃ i : Fin N, 2 ≤ Fintype.card (A i))
    (b : SpsaBasis G.X) {L : Fin N → ℝ≥0}
    (hu_lip : ∀ i, LipschitzOnWith (L i) (gradient (G.u i)) G.feasibleSet)
    {p : PiLp 2 (fun i ↦ EuclideanSpace ℝ (A i))} (hp : p ∈ G.feasibleSet)
    {r : Fin N → ℝ} (hr : ∀ i, 0 < r i)
    (hp_ball : ∀ i (v : EuclideanSpace ℝ (A i)),
      v ∈ vectorSpan ℝ (G.X i) → ‖v‖ = 1 → p i + r i • v ∈ G.X i)
    {ℱ : Filtration ℕ mΩ} {σ : ℕ → Ω → SpsaDir G.X}
    (hσ_meas : ∀ k, Measurable[ℱ (k + 1)] (σ k))
    (hσ_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (σ k) MeasurableSpace.pi) P)
    (hσ_unif : ∀ k (dir : SpsaDir G.X),
      P.real (σ k ⁻¹' {dir}) = (Fintype.card (SpsaDir G.X) : ℝ)⁻¹)
    {γ δ₀ β : ℝ} (hγ : 0 < γ) (hδ₀_pos : 0 < δ₀) (hδ₀_le : ∀ i, δ₀ ≤ r i)
    (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (y₀ : PiLp 2 (fun i ↦ EuclideanSpace ℝ (A i))) :
    ∃ k₁ > 0, ∃ c₁ > 0, ∃ K₂ > 0, ∃ c₂ > 0, ∀ᵐ ω ∂P,
      Filter.Tendsto (fun n ↦ spsaPlay G R b p r γ (spsaStepRadius δ₀ β) σ y₀ n ω)
        Filter.atTop (𝓝 xStar) →
      ∀ᶠ n : ℕ in Filter.atTop,
        k₁ * Real.exp (-c₁ * (n : ℝ)) ≤
          ‖spsaPlay G R b p r γ (spsaStepRadius δ₀ β) σ y₀ n ω - xStar‖ ∧
        ‖spsaPlay G R b p r γ (spsaStepRadius δ₀ β) σ y₀ n ω - xStar‖ ≤
          K₂ * Real.exp (-c₂ * (n : ℝ)) := by
  let R_base := Regularizer.pi fun i ↦ entropicRegularizer (A := A i)
  have hset : G.feasibleSet = {x | ∀ i, x i ∈ simplexSet (A i)} :=
    Set.ext fun x ↦ by simp only [ContinuousGame.mem_feasibleSet_iff, hX, Set.mem_ofPred_eq]
  have hR_mir : ∀ y : PiLp 2 (fun i ↦ EuclideanSpace ℝ (A i)),
      R.mirrorMap y = WithLp.toLp 2 fun i ↦ logitMap (y i) := fun y ↦ by
    rw [R.eq_mirrorMap_iff_mem_regSubdiff, mem_regSubdiff_iff]
    have hsub := mem_regSubdiff_iff.mp (R_base.mirrorMap_mem_regSubdiff y)
    have hpi : R_base.mirrorMap y = WithLp.toLp 2 fun i ↦ logitMap (y i) := by
      rw [Regularizer.mirrorMap_pi]
      exact PiLp.ext fun i ↦ mirrorMap_entropicRegularizer (y i)
    rw [hpi] at hsub
    have hmem : (WithLp.toLp 2 fun i ↦ logitMap (y i)) ∈ G.feasibleSet := hset ▸ hsub.1
    refine ⟨hmem, fun x' hx' ↦ ?_⟩
    have h := hsub.2 x' (hset ▸ hx')
    change R_base _ + _ ≤ R_base x' at h
    rw [hR _ hmem, hR _ hx']
    simpa only [R_base, Regularizer.pi_apply] using h
  have hplay_logit : ∀ n ω,
      (WithLp.toLp 2 fun i ↦ logitMap (spsaDualLift G R b p r γ (spsaStepRadius δ₀ β) σ y₀ n ω i)) =
        spsaPlay G R b p r γ (spsaStepRadius δ₀ β) σ y₀ n ω := fun n ω ↦ by
    rw [← hR_mir, mirrorMap_spsaDualLift]
  have hrate := G.ae_exp_rate_of_tendsto_simplex_logit hX hrob hcard hγ
    (y := spsaDualLift G R b p r γ (spsaStepRadius δ₀ β) σ y₀)
    (err := fun k ω ↦ spsaNoise G R b p r γ (spsaStepRadius δ₀ β) σ y₀ ℱ P k ω +
      spsaBias G R b p r γ (spsaStepRadius δ₀ β) σ y₀ ℱ P k ω)
    (.of_forall fun ω n ↦ by
      rw [spsaDualLift_succ G R b p r γ (spsaStepRadius δ₀ β) σ y₀ ℱ P n ω, hR_mir])
    (ae_tendsto_inv_smul_sum_spsaErr_zero G R b hu_lip hp hr hp_ball hσ_meas hσ_indep hσ_unif γ
      hδ₀_pos hδ₀_le hβ0 hβ1 y₀)
  simpa only [hplay_logit] using hrate

end MainSpsaTheorems

/-! ### Section 2: Non-Vacuity Witness -/

section NonVacuityWitness

private def witnessSimplexMatrix : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1

private def witnessSimplexRhs : Fin 1 → ℝ := fun _ ↦ 1

private lemma witness_simplexSet_eq_polyhedral :
    simplexSet (Fin 2) = polyhedralSetLp witnessSimplexMatrix witnessSimplexRhs := by
  ext x
  rw [mem_simplexSet_iff, mem_polyhedralSetLp_iff]
  refine ⟨fun ⟨hnn, hsum⟩ ↦ ⟨funext fun _ ↦ ?_, hnn⟩, fun ⟨hA, hnn⟩ ↦ ⟨hnn, ?_⟩⟩
  · change ∑ j : Fin 2, 1 * x j = 1; simpa [one_mul] using hsum
  · have h0 := congrFun hA 0; change ∑ j : Fin 2, 1 * x j = 1 at h0; simpa [one_mul] using h0

/-- Concrete non-vacuity witness showing all hypotheses of
`tendsto_spsaPlay_high_prob_nhdsWithin_proxDom` and `ae_rate_spsaPlay_of_polyhedral` are jointly
inhabited on the 1-player 2-action simplex game `u(x) = x₀` on `Δ₂ ≃ [0, 1]` with `x* = (1, 0)`,
pivot `p = (1 / 2, 1 / 2)`, radius `r = 1 / 2`, entropic regularizer, and i.i.d. uniform
`SpsaDir` perturbations on an infinite product probability space. -/
theorem exists_spsa_convergence_witness :
    ∃ (G : ContinuousGame 1 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)))
      (A : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 2) ℝ)
      (b_rhs : ∀ _ : Fin 1, Fin 1 → ℝ)
      (R : Regularizer (PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2))) G.feasibleSet)
      (xStar p : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)))
      (r : Fin 1 → ℝ)
      (b : SpsaBasis G.X)
      (L : Fin 1 → ℝ≥0)
      (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ) (σ : ℕ → Ω → SpsaDir G.X),
      (∀ i, G.X i = polyhedralSetLp (A i) (b_rhs i)) ∧
      (∀ x ∈ G.feasibleSet, R x = ∑ i, decomposableReg entropicKernel 2 (x i)) ∧
      G.IsStrategicallyRobust xStar ∧
      (∀ i, LipschitzOnWith (L i) (gradient (G.u i)) G.feasibleSet) ∧
      p ∈ G.feasibleSet ∧
      (∀ i, 0 < r i) ∧
      (∀ i (v : EuclideanSpace ℝ (Fin 2)),
        v ∈ vectorSpan ℝ (G.X i) → ‖v‖ = 1 → p i + r i • v ∈ G.X i) ∧
      (∀ k, Measurable[ℱ (k + 1)] (σ k)) ∧
      (∀ k, Indep (ℱ k) (MeasurableSpace.comap (σ k) MeasurableSpace.pi) P) ∧
      (∀ k (d : SpsaDir G.X), P.real (σ k ⁻¹' {d}) = (Fintype.card (SpsaDir G.X) : ℝ)⁻¹) ∧
      (∃ U_nhd ∈ 𝓝[proxDom G.feasibleSet R] xStar, ∃ γ₀ > 0,
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
          ∀ y₀ : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)), R.mirrorMap y₀ ∈ U_nhd →
            (1 / 2 : ℝ) ≤ P.real {ω | Filter.Tendsto
              (fun n ↦ spsaPlay G R b p r γ (spsaStepRadius (1 / 2) (1 / 4)) σ y₀ n ω)
              Filter.atTop (𝓝 xStar)}) ∧
      (∃ K > 0, ∃ c > 0, ∀ᵐ ω ∂P,
        Filter.Tendsto (fun n ↦ spsaPlay G R b p r 1 (spsaStepRadius (1 / 2) (1 / 4)) σ 0 n ω)
          Filter.atTop (𝓝 xStar) →
        ∀ᶠ n : ℕ in Filter.atTop,
          ‖spsaPlay G R b p r 1 (spsaStepRadius (1 / 2) (1 / 4)) σ 0 n ω - xStar‖ ≤
            K * entropicKernel.rateFun (-c * (n : ℝ))) := by
  let G : ContinuousGame 1 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) :=
    { X := fun _ ↦ simplexSet (Fin 2)
      nonempty_X := fun _ ↦ simplexSet_nonempty
      isCompact_X := fun _ ↦ isCompact_simplexSet
      convex_X := fun _ ↦ convex_simplexSet
      u := fun _ x ↦ x 0 0
      contDiff_u := fun _ ↦
        (contDiff_coord_proj (ι := Fin 2) 0).comp (contDiff_coord_proj (ι := Fin 1) 0) }
  let A : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ witnessSimplexMatrix
  let b_rhs : ∀ _ : Fin 1, Fin 1 → ℝ := fun _ ↦ witnessSimplexRhs
  have hX : ∀ i, G.X i = polyhedralSetLp (A i) (b_rhs i) := fun _ ↦
    witness_simplexSet_eq_polyhedral
  let R_base := Regularizer.pi fun _ : Fin 1 ↦ entropicRegularizer (A := Fin 2)
  have hset : G.feasibleSet = {x | ∀ i : Fin 1, x i ∈ simplexSet (Fin 2)} :=
    Set.ext fun _ ↦ ContinuousGame.mem_feasibleSet_iff
  have hfun : (fun x : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) ↦
      ∑ i : Fin 1, decomposableReg entropicKernel 2 (x i)) = (R_base : _ → ℝ) := funext fun x ↦ by
    dsimp only [R_base]
    rw [Regularizer.pi_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [decomposableReg_apply, entropicRegularizer_apply]
      exact Finset.sum_congr rfl fun a _ ↦ entropicKernel_apply _
  let R : Regularizer (PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2))) G.feasibleSet :=
    { toFun := fun x ↦ ∑ i : Fin 1, decomposableReg entropicKernel 2 (x i)
      modulus := R_base.modulus
      modulus_pos := R_base.modulus_pos
      nonempty := G.nonempty_feasibleSet
      isCompact := G.isCompact_feasibleSet
      continuousOn := (R_base.continuousOn.mono (le_of_eq hset)).congr fun x _ ↦ congrFun hfun x
      strongConvexOn := ⟨G.convex_feasibleSet, fun x hx y hy a b' ha hb hab ↦ by
        have hsc := R_base.strongConvexOn.2 (hset ▸ hx) (hset ▸ hy) ha hb hab
        change R_base (a • x + b' • y) ≤
          a • R_base x + b' • R_base y - a * b' * (R_base.modulus / 2 * ‖x - y‖ ^ 2) at hsc
        simpa only [← hfun] using hsc⟩ }
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let xStar : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 fun _ ↦ e0
  have hxStar : xStar ∈ G.feasibleSet := by
    rw [ContinuousGame.mem_feasibleSet_iff]
    intro i
    change e0 ∈ simplexSet (Fin 2)
    rw [mem_simplexSet_iff]
    exact ⟨fun j ↦ by fin_cases j <;> norm_num [e0], by simp [Fin.sum_univ_two, e0]⟩
  have hgrad_u : ∀ x, gradient (G.u 0) x = xStar := fun x ↦ by
    have hlin : HasGradientAt (G.u 0) xStar x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hf : G.u 0 = fun z ↦ ⟪xStar, z⟫_ℝ := funext fun z ↦ by
        rw [PiLp.inner_apply, Fin.sum_univ_one]
        change z 0 0 = ⟪e0, z 0⟫_ℝ
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [e0]
      rw [hf]
      exact (InnerProductSpace.toDual ℝ _ xStar).hasFDerivAt
    exact hlin.gradient
  have hu_lip : ∀ i : Fin 1, LipschitzOnWith (0 : ℝ≥0) (gradient (G.u i)) G.feasibleSet := by
    intro i; fin_cases i
    intro x _ y _
    simp [hgrad_u]
  have hpf_xStar : G.payField xStar = xStar := by
    refine PiLp.ext fun i ↦ ?_
    fin_cases i
    rw [G.payField_apply, G.payFieldCoord_def]
    have hgrad : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
        G.u 0 (updateProfile xStar 0 z)) e0 (xStar 0) := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hf : (fun z : EuclideanSpace ℝ (Fin 2) ↦ G.u 0 (updateProfile xStar 0 z)) =
          fun z ↦ ⟪e0, z⟫_ℝ := funext fun z ↦ by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [G, e0]
      rw [hf]
      exact (InnerProductSpace.toDual ℝ _ e0).hasFDerivAt
    exact hgrad.gradient
  have hrob : G.IsStrategicallyRobust xStar := by
    rw [G.isStrategicallyRobust_iff_bouligandTangentCone hxStar,
      ← tangentCone_eq_bouligandTangentCone G.convex_feasibleSet hxStar]
    refine ⟨1 / Real.sqrt 2, by positivity, fun v hv ↦ ?_⟩
    have hv0 : v 0 ∈ tangentCone (simplexSet (Fin 2)) e0 := G.tangentCone_feasibleSet_coord hv 0
    rw [mem_tangentCone_iff] at hv0
    have hsub : {w : EuclideanSpace ℝ (Fin 2) |
        ∃ t : ℝ, 0 < t ∧ e0 + t • w ∈ simplexSet (Fin 2)} ⊆
        {w : EuclideanSpace ℝ (Fin 2) | w 0 + w 1 = 0 ∧ w 0 ≤ 0} := by
      rintro w ⟨t, ht, hmem⟩
      rw [mem_simplexSet_iff] at hmem
      have hsum : e0 0 + t * w 0 + (e0 1 + t * w 1) = 1 := by
        simpa [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply] using hmem.2
      have h0 : e0 0 = 1 := by simp [e0]
      have h1 : e0 1 = 0 := by simp [e0]
      have hge : 0 ≤ e0 1 + t * w 1 := by simpa [PiLp.add_apply, PiLp.smul_apply] using hmem.1 1
      have hw_sum : w 0 + w 1 = 0 := by nlinarith
      have hw1_nn : 0 ≤ w 1 := by nlinarith
      exact ⟨hw_sum, by linarith⟩
    have hcl : IsClosed {w : EuclideanSpace ℝ (Fin 2) | w 0 + w 1 = 0 ∧ w 0 ≤ 0} := by
      have hc0 : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) :=
        (PiLp.proj (𝕜 := ℝ) 2 _ 0).continuous
      have hc1 : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) :=
        (PiLp.proj (𝕜 := ℝ) 2 _ 1).continuous
      exact (isClosed_eq (hc0.add hc1) continuous_const).inter
        (isClosed_le hc0 continuous_const)
    obtain ⟨hv_sum, hv0_le⟩ := (closure_minimal hsub hcl) hv0
    have hv1_eq : v 0 1 = -v 0 0 := by linarith
    have hnorm : ‖v‖ = Real.sqrt 2 * (-v 0 0) := by
      have hsq : ‖v‖ ^ 2 = 2 * (-v 0 0) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
          hv1_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        ring
      have hsqrt := congrArg Real.sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg v), Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (neg_nonneg.mpr hv0_le)] at hsqrt
      exact hsqrt
    have hinner : ⟪G.payField xStar, v⟫_ℝ = v 0 0 := by
      rw [hpf_xStar, PiLp.inner_apply, Fin.sum_univ_one]
      change ⟪e0, v 0⟫_ℝ = v 0 0
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [e0]
    rw [hinner, hnorm]
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have : -(1 / Real.sqrt 2) * (Real.sqrt 2 * -v 0 0) = v 0 0 := by field_simp [hsq2.ne']
    linarith
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  let p : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 fun _ ↦ p₀
  have hp : p ∈ G.feasibleSet := by
    rw [ContinuousGame.mem_feasibleSet_iff]
    intro _
    change p₀ ∈ simplexSet (Fin 2)
    rw [mem_simplexSet_iff]
    exact ⟨fun j ↦ by fin_cases j <;> norm_num [p₀], by norm_num [Fin.sum_univ_two, p₀]⟩
  let r : Fin 1 → ℝ := fun _ ↦ 1 / 2
  have hr : ∀ i, 0 < r i := fun _ ↦ by norm_num [r]
  have hp_ball : ∀ i (v : EuclideanSpace ℝ (Fin 2)),
      v ∈ vectorSpan ℝ (G.X i) → ‖v‖ = 1 → p i + r i • v ∈ G.X i := by
    intro _ v hv hv1
    have hsum0 : v 0 + v 1 = 0 := by
      let Lsum : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).toLinearMap +
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).toLinearMap
      have hsub : vectorSpan ℝ (simplexSet (Fin 2)) ≤ LinearMap.ker Lsum := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro w ⟨a, ha, b', hb', rfl⟩
        rw [mem_simplexSet_iff] at ha hb'
        have ha' : a 0 + a 1 = 1 := by simpa [Fin.sum_univ_two] using ha.2
        have hb'' : b' 0 + b' 1 = 1 := by simpa [Fin.sum_univ_two] using hb'.2
        change (a - b') 0 + (a - b') 1 = 0
        simp only [PiLp.sub_apply]
        linarith
      exact hsub hv
    have hv_abs : ∀ j : Fin 2, |v j| ≤ 1 := fun j ↦ by
      have := PiLp.norm_apply_le v j
      rwa [Real.norm_eq_abs, hv1] at this
    change p₀ + (1 / 2 : ℝ) • v ∈ simplexSet (Fin 2)
    rw [mem_simplexSet_iff]
    refine ⟨fun j ↦ ?_, ?_⟩
    · fin_cases j
      · have hj : -1 ≤ v 0 := (abs_le.mp (hv_abs 0)).1
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, p₀]; norm_num; linarith
      · have hj : -1 ≤ v 1 := (abs_le.mp (hv_abs 1)).1
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, p₀]; norm_num; linarith
    · simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, p₀]
      norm_num
      linarith
  let b : SpsaBasis G.X := fun i ↦ stdOrthonormalBasis ℝ (vectorSpan ℝ (G.X i))
  let D_dir := SpsaDir G.X
  have : Nonempty D_dir := ⟨fun _ ↦ (⟨0, lt_max_of_lt_right Nat.one_pos⟩, true)⟩
  let μ₀ : Measure D_dir := (Fintype.card D_dir : ℝ≥0∞)⁻¹ • Measure.count
  have : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)⟩
  let P : Measure (ℕ → D_dir) := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  let σ : ℕ → (ℕ → D_dir) → D_dir := fun k ω ↦ ω k
  let ℱ : Filtration ℕ MeasurableSpace.pi :=
    { seq := fun n ↦ ⨆ k < n, MeasurableSpace.comap (σ k) MeasurableSpace.pi
      mono' := fun i j hij ↦ iSup_le fun k ↦ iSup_le fun hk ↦
        le_iSup_of_le k (le_iSup_of_le (lt_of_lt_of_le hk hij) le_rfl)
      le' := fun n ↦ iSup_le fun k ↦ iSup_le fun _ ↦ (measurable_pi_apply k).comap_le }
  have hσ_meas : ∀ k, Measurable[ℱ (k + 1)] (σ k) := fun k ↦
    Measurable.of_comap_le (le_iSup_of_le k (le_iSup_of_le (Nat.lt_succ_self k) le_rfl))
  have hiIndep : iIndep (fun k : ℕ ↦ MeasurableSpace.comap (σ k) MeasurableSpace.pi) P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ₀)
  have hσ_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (σ k) MeasurableSpace.pi) P := fun k ↦ by
    change Indep (⨆ j < k, MeasurableSpace.comap (σ j) MeasurableSpace.pi)
      (MeasurableSpace.comap (σ k) MeasurableSpace.pi) P
    have hdisj : Disjoint (Set.Iio k) ({k} : Set ℕ) := by
      simp [Set.disjoint_singleton_right]
    have hind := ProbabilityTheory.indep_iSup_of_disjoint
      (fun j ↦ (measurable_pi_apply j).comap_le) hiIndep hdisj
    simpa only [Set.mem_Iio, _root_.iSup_singleton] using hind
  have hσ_unif : ∀ k (d : SpsaDir G.X),
      P.real (σ k ⁻¹' {d}) = (Fintype.card (SpsaDir G.X) : ℝ)⁻¹ := fun k d ↦ by
    have hmap : Measure.map (σ k) P = μ₀ := Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ μ₀) k
    have hpre : P (σ k ⁻¹' {d}) = μ₀ {d} := by
      rw [← Measure.map_apply (measurable_pi_apply k) (MeasurableSet.singleton d), hmap]
    rw [measureReal_def, hpre]
    simp [μ₀, D_dir]
  have hconv := tendsto_spsaPlay_high_prob_nhdsWithin_proxDom G R hrob b hu_lip hp hr hp_ball
    hσ_meas hσ_indep hσ_unif (δ₀ := 1 / 2) (β := 1 / 4) (by norm_num) (fun _ ↦ le_rfl)
    (by norm_num) (by norm_num) (δ := 1 / 2) (by norm_num)
  have hrate := ae_rate_spsaPlay_of_polyhedral G A b_rhs hX entropicKernel (R := R)
    (fun _ _ ↦ rfl) hrob b
    hu_lip hp hr hp_ball hσ_meas hσ_indep hσ_unif (γ := 1) (δ₀ := 1 / 2) (β := 1 / 4)
    zero_lt_one (by norm_num) (fun _ ↦ le_rfl) (by norm_num) (by norm_num) 0
  refine ⟨G, A, b_rhs, R, xStar, p, r, b, fun _ ↦ 0, ℕ → D_dir, MeasurableSpace.pi, P,
    inferInstance, ℱ, σ, hX, fun _ _ ↦ rfl, hrob, hu_lip, hp, hr, hp_ball,
    hσ_meas, hσ_indep, hσ_unif, ?_, hrate⟩
  simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hconv

end NonVacuityWitness

end Papers.arxiv_2512_08138

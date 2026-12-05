module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Casse, Irène Marcovici, Maxence
   Poutrel, "Ergodicity of the hard-core PCA with a random walk method", arXiv:2506.18632,
   https://arxiv.org/abs/2506.18632v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18632.IslandCoupling
public import Papers.arxiv_2506_18632.PercolationGame

import Mathlib.Tactic.Linarith

/-!
# Main Theorem: Ergodicity of $H_n$ and $\tilde{H}_n$ and Absence of Draws (`n = 2, 3`)

Combines the positive-openness convergence `tendsto_unknown_zero_of_pos_rParam` (`IslandCoupling`),
immediate one-step absorption in the boundary regime `rParam ε₀ ε₁ = 0` (`ε₀ = ε₁ = 1/2`), weak
convergence (`WeakConvergence`), and time-reversed percolation game coupling (`PercolationGame`) to
establish Main Theorem 1 of Casse–Marcovici–Poutrel (`arXiv:2506.18632v1`) for
all `n ∈ {2, 3}` and `(ε₀, ε₁) ∈ [0, 1/2]^2 \ {(0, 0)}`. Standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2506_18632

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

section MainTheorem

/-- In the boundary regime `rParam ε₀ ε₁ = 0` (`ε₀ + ε₁ = 1`), `?` disappears at every site after
a single step almost surely, so `P(graphicalEnv n (?^ℤ) ω t 0 = ?) = 0` for all `t ≥ 1`. -/
theorem tendsto_unknown_zero_of_rParam_eq_zero (n : ℕ) {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : rParam ε₀ ε₁ = 0) :
    Tendsto (fun t : ℕ ↦ (noiseGridMeasure ε₀ ε₁ h).real
      {ω | graphicalEnv n (fun _ ↦ .unknown) ω t 0 = .unknown}) atTop (𝓝 0) := by
  refine tendsto_atTop_of_eventually_const (i₀ := 1) fun t ht ↦ ?_
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hs_eq : 1 + s = s + 1 := Nat.add_comm 1 s
  rw [hs_eq]
  let badSlice : Set NoiseLayer := {u | u 0 = .openSite}
  have hbad_meas : MeasurableSet badSlice :=
    (measurableSet_singleton LocalNoise.openSite).preimage (measurable_pi_apply (0 : ℤ))
  have hbad_null :
      (noiseGridMeasure ε₀ ε₁ h) ((fun ω : NoiseGrid ↦ ω s) ⁻¹' badSlice) = 0 := by
    rw [← Measure.map_apply (measurable_pi_apply s) hbad_meas, noiseGridMeasure_map_eval,
      noiseLayerMeasure_def]
    have hpre : badSlice = (fun u : NoiseLayer ↦ u 0) ⁻¹' {LocalNoise.openSite} := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply (0 : ℤ)) (measurableSet_singleton _),
      Measure.infinitePi_map_eval,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      noisePMF_openSite, hr, ENNReal.ofReal_zero]
  have hsub : {ω : NoiseGrid | graphicalEnv n (fun _ ↦ .unknown) ω (s + 1) 0 = .unknown} ⊆
      (fun ω : NoiseGrid ↦ ω s) ⁻¹' badSlice := by
    intro ω hω
    change ω s 0 = .openSite
    by_contra hne
    have hstep := congrFun (graphicalEnv_succ n (fun _ ↦ .unknown) ω s) 0
    rw [hω, graphicalStep_apply] at hstep
    cases hus : ω s 0 with
    | forceZero => rw [hus, envelopeLocalFn_forceZero] at hstep; exact absurd hstep (by decide)
    | forceOne => rw [hus, envelopeLocalFn_forceOne] at hstep; exact absurd hstep (by decide)
    | openSite => exact hne hus
  exact le_antisymm
    ((measureReal_mono hsub).trans (by rw [Measure.real_def, hbad_null, ENNReal.toReal_zero]))
    measureReal_nonneg

/-- Unconditional convergence `P(X_0^{?^ℤ}(t) = ?) → 0` for `n ∈ {2, 3}` throughout the full
ergodicity parameter domain `(ε₀, ε₁) ∈ [0, 1/2]^2 \ {(0, 0)}`. -/
theorem tendsto_unknown_zero {n : ℕ} (hn : n = 2 ∨ n = 3)
    {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁) (h0b : ε₀ ≤ 1 / 2) (h1b : ε₁ ≤ 1 / 2)
    (hne : ε₀ ≠ 0 ∨ ε₁ ≠ 0) :
    Tendsto (fun t : ℕ ↦ (noiseGridMeasure ε₀ ε₁ h).real
      {ω | graphicalEnv n (fun _ ↦ .unknown) ω t 0 = .unknown}) atTop (𝓝 0) := by
  rcases lt_or_eq_of_le (rParam_nonneg h) with hr_pos | hr_zero
  · exact tendsto_unknown_zero_of_pos_rParam hn h h0b h1b hne hr_pos
  · exact tendsto_unknown_zero_of_rParam_eq_zero n h hr_zero.symm

/-- Ergodicity of the envelope PCA $\tilde{H}_n$ (`n ∈ {2, 3}`) on `[0, 1/2]^2 \ {(0, 0)}`. -/
theorem isErgodicPCA_envelope_n2_n3 {n : ℕ} (hn : n = 2 ∨ n = 3)
    {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁) (h0b : ε₀ ≤ 1 / 2) (h1b : ε₁ ≤ 1 / 2)
    (hne : ε₀ ≠ 0 ∨ ε₁ ≠ 0) :
    IsErgodicPCA (envelopeKernel n ε₀ ε₁ h) :=
  isErgodicPCA_envelope_of_tendsto_unknown_zero n ε₀ ε₁ h
    (tendsto_unknown_zero hn h h0b h1b hne)

/-- Ergodicity of the hard-core PCA $H_n$ (`n ∈ {2, 3}`) on `[0, 1/2]^2 \ {(0, 0)}`. -/
theorem isErgodicPCA_hardCore_n2_n3 {n : ℕ} (hn : n = 2 ∨ n = 3)
    {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁) (h0b : ε₀ ≤ 1 / 2) (h1b : ε₁ ≤ 1 / 2)
    (hne : ε₀ ≠ 0 ∨ ε₁ ≠ 0) :
    IsErgodicPCA (hardCoreKernel n ε₀ ε₁ h) :=
  isErgodicPCA_hardCore_of_tendsto_unknown_zero n ε₀ ε₁ h
    (tendsto_unknown_zero hn h h0b h1b hne)

/-- Almost-sure absence of draws in the `n`-ary percolation game (`n ∈ {2, 3}`) for
`(ε₀, ε₁) ∈ [0, 1/2]^2 \ {(0, 0)}`. -/
theorem prob_isDraw_eq_zero_n2_n3 {n : ℕ} (hn : n = 2 ∨ n = 3)
    {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁) (h0b : ε₀ ≤ 1 / 2) (h1b : ε₁ ≤ 1 / 2)
    (hne : ε₀ ≠ 0 ∨ ε₁ ≠ 0) :
    (boardMeasure ε₀ ε₁ h).real {b | IsDraw n b} = 0 :=
  prob_isDraw_eq_zero_of_tendsto_unknown_zero n ε₀ ε₁ h
    (tendsto_unknown_zero hn (validNoiseParams_swap h) h1b h0b hne.symm)

/-- **Main Theorem**: For `n = 2` or `n = 3` and any
`(ε₀, ε₁) ∈ [0, 1/2]^2 \ {(0, 0)}`, the envelope PCA $\tilde{H}_n$ is ergodic, the hard-core
PCA $H_n$ is ergodic, and the percolation game has zero probability of ending in a draw. -/
theorem main_ergodicity_and_no_draw {n : ℕ} (hn : n = 2 ∨ n = 3)
    {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁) (h0b : ε₀ ≤ 1 / 2) (h1b : ε₁ ≤ 1 / 2)
    (hne : ε₀ ≠ 0 ∨ ε₁ ≠ 0) :
    IsErgodicPCA (envelopeKernel n ε₀ ε₁ h) ∧
      IsErgodicPCA (hardCoreKernel n ε₀ ε₁ h) ∧
      (boardMeasure ε₀ ε₁ h).real {b | IsDraw n b} = 0 :=
  ⟨isErgodicPCA_envelope_n2_n3 hn h h0b h1b hne,
    isErgodicPCA_hardCore_n2_n3 hn h h0b h1b hne,
    prob_isDraw_eq_zero_n2_n3 hn h h0b h1b hne⟩

end MainTheorem

end Papers.arxiv_2506_18632

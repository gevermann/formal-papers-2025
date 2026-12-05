module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anderson Melchor Hernandez, Davide
   Pastorello, Giacomo De Palma, "Mean-field limit from general mixtures of experts to quantum
   neural networks", arXiv:2501.14660v1, https://arxiv.org/abs/2501.14660, DOI:
   https://doi.org/10.1007/s11005-026-02065-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14660.PropagationOfChaos
public import Papers.arxiv_2501_14660.QuantumCircuit
public import Papers.arxiv_2501_14660.RateSharpness

/-!
# Mean-Field Limit for General Mixtures of Experts and Quantum Neural Networks

This module assembles the headline results of `arXiv:2501.14660v1` from the general well-posedness,
drift Lipschitz regularity, parametric quantum circuit, propagation-of-chaos, and rate-sharpness
modules:

* **Theorem 3.2 (`ourmainthm`)**: well-posedness of the rescaled gradient-flow interacting particle
  system, pathwise propagation of chaos (`p = 2`), narrow convergence and quantitative `W₂²`
  convergence rate `C₁ (N ^ (-2 / d) + N ^ (-1 / 2))` to the unique solution of the nonlinear
  continuity equation for general `ExpertRegularity` mixtures of experts in dimension `d > 4`
  (both for triangular arrays and for infinite i.i.d. initial sequences with the `stimaL2`
  exchangeable Cauchy bound and `L²(Ω, C([0, T], Torus d))` limit `seq`).
* **Theorem 4.1 (`mfieldq`)**: specialization to parametric `m`-qubit quantum circuits with
  projective `2π`-periodic (in particular involutory / Pauli-type) generators and explicit drift
  Lipschitz constant `C = d * n * (A + 1)`.
* **Theorem 1.1 (`thm:informal`, repaired sharp statements)**: uniform torus initialization with
  rescaled gradient-flow dynamics, proving the sharp squared `W₂²` rate `C₁ * chaosRate d N` and
  the Cauchy–Schwarz unsquared `W₂` rate `√C₁ * (N ^ (-1 / d) + N ^ (-1 / 4))` (while
  `RateSharpness.exists_quantum_counterexample_not_unsquared_bound1` disproves the unsquared
  `chaosRate d N` display in eq. `bound1`).
* **Joint intended-domain inhabitation**: explicit `d = 5 > 4`, `m = 1` non-constant Pauli quantum
  mixture-of-experts realization certifying non-vacuity of all headline hypotheses simultaneously.

All results in this module are proved under standard Lean axioms.

## Source correspondence

* Section 1.1, Theorem 1.1 (`thm:informal`, `bound1`, `campomedio.tex:339-359`):
  `meanFieldLimit_uniform_init`.
* Section 3, Theorem 3.2 (`ourmainthm`, `FKP1`, `stimaL2`, `seq`, `campomedio.tex:697-738`):
  `meanFieldLimit_moe`, `meanFieldLimit_moe_of_sequence`.
* Section 4, Theorem 4.1 (`mfieldq`, `campomedio.tex:867-876`):
  `quantumMoeDriftLipschitzConst_eq`,
  `ParametricQuantumCircuit.HasProjectivePeriodTwoPi.isGloballyLipschitzDrift_moeDrift`,
  `meanFieldLimit_quantum`, `meanFieldLimit_quantum_of_isInvolutory`.
-/

public section

namespace Papers.arxiv_2501_14660

open MeasureTheory ProbabilityTheory Topology Filter Set
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Auxiliary positive-constant lift for `moeDrift` -/

private theorem isGloballyLipschitzDrift_moeDrift_pos {d n : ℕ} {X : Type*}
    {f : (Fin d → ℝ) → X → ℝ} {α β : ℝ} (hf : ExpertRegularity f α β) (data : Fin n → X × ℝ) :
    IsGloballyLipschitzDrift (moeDrift f data)
      (max (moeDriftLipschitzConst d n α β (labelBound data)) 1) :=
  isGloballyLipschitzDrift_iff.mpr fun x y μ ν ↦
    (hf.norm_moeDrift_sub_le data x y μ ν).trans <|
      mul_le_mul_of_nonneg_right (le_max_left _ 1)
        (add_nonneg (norm_nonneg _) (wassersteinDist_nonneg 2 μ ν))

/-! ### Theorem 3.2 (`ourmainthm`): General Mixtures of Experts -/

/-- **Theorem 3.2 (`ourmainthm`)**: complete mean-field limit for a general mixture of `N` experts
satisfying `ExpertRegularity f α β` in dimension `d > 4` on `[0, T]` (`T > 0`):
(I) unique strong solution `Θ N` to the interacting particle system (equivalently the rescaled
negative torus gradient flow of `empiricalLoss`),
(II) coupled i.i.d. McKean processes `Θbar N` satisfying `PathwisePropagationOfChaos` (and
`PropagationOfChaos`) with `p = 2` and rate `C_poc * chaosRate d N`, and
(III) unique weak solution `μ` to the nonlinear continuity equation starting at `μ₀`, with
quantitative `W₂²` error bound `𝔼[W₂²(μ_{Θ_t^N}, μ_t)] ≤ C₁ * chaosRate d N` and narrow convergence
in probability and in `L²` on every bounded continuous test function. -/
theorem meanFieldLimit_moe
    {d n : ℕ} (hd : 4 < d) {X Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {f : (Fin d → ℝ) → X → ℝ} {α β T : ℝ} (hf : ExpertRegularity f α β)
    (data : Fin n → X × ℝ) (hT : 0 < T) (μ₀ : ProbabilityMeasure (Torus d))
    (Θ₀ : ∀ N : ℕ, [NeZero N] → Ω → Fin N → Torus d)
    (hΘ₀_meas : ∀ (N : ℕ) [NeZero N], Measurable (Θ₀ N))
    (hΘ₀_indep : ∀ (N : ℕ) [NeZero N], ProbabilityTheory.iIndepFun (fun i ω ↦ Θ₀ N ω i) P)
    (hΘ₀_law : ∀ (N : ℕ) [NeZero N] (i : Fin N),
      ProbabilityTheory.HasLaw (fun ω ↦ Θ₀ N ω i) (μ₀ : Measure (Torus d)) P) :
    ∃ (Θ Θbar : ∀ N : ℕ, [NeZero N] → ℝ → Ω → Fin N → Torus d)
      (μ : ℝ → ProbabilityMeasure (Torus d)) (C_poc C₁ : ℝ),
      0 < C_poc ∧ 0 < C₁ ∧
      (∀ (N : ℕ) [NeZero N],
        IsParticleSystemStrongSolution (moeDrift f data) T (Θ₀ N) (Θ N) ∧
        (Θ N 0 = Θ₀ N ∧
          (∀ t ∈ Icc 0 T, Measurable (Θ N t)) ∧
          (∀ ω i, ContinuousOn (fun t ↦ Θ N t ω i) (Icc 0 T)) ∧
          ∀ ω i, ∀ t ∈ Icc 0 T,
            HasTorusDerivWithinAt (fun s ↦ Θ N s ω i)
              (-(N : ℝ) • empiricalLossGrad f data (Θ N t ω) i) (Icc 0 T) t) ∧
        ∀ Θ', IsParticleSystemStrongSolution (moeDrift f data) T (Θ₀ N) Θ' →
          ∀ t ∈ Icc 0 T, Θ' t = Θ N t) ∧
      (∀ (N : ℕ) [NeZero N] (i : Fin N),
        IsMcKeanStrongSolution P (moeDrift f data) T
          (fun ω ↦ Θ₀ N ω i) (fun t ω ↦ Θbar N t ω i) μ) ∧
      PathwisePropagationOfChaos P T 2 Θ Θbar μ (fun N ↦ C_poc * chaosRate d N) ∧
      PropagationOfChaos P T 2 Θ Θbar μ (fun N ↦ C_poc * chaosRate d N) ∧
      (IsNonlinearContinuitySolution (moeDrift f data) T μ₀ μ ∧
        ∀ μ', IsNonlinearContinuitySolution (moeDrift f data) T μ₀ μ' →
          ∀ t ∈ Icc 0 T, μ' t = μ t) ∧
      (∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc 0 T,
        ∫ ω, wassersteinDist 2 (empiricalTorusMeasure (Θ N t ω)) (μ t) ^ 2 ∂P ≤
          C₁ * chaosRate d N) ∧
      (∀ t ∈ Icc 0 T,
        (∀ {ε : ℝ}, 0 < ε → Tendsto (fun k : ℕ ↦
          P {ω | ε < wassersteinDist 2 (empiricalTorusMeasure (Θ (k + 1) t ω)) (μ t)})
          atTop (𝓝 0)) ∧
        (∀ g : Torus d →ᵇ ℝ, Tendsto (fun k : ℕ ↦
          ∫ ω, (∫ θ, g θ ∂(empiricalTorusMeasure (Θ (k + 1) t ω) : Measure (Torus d)) -
            ∫ θ, g θ ∂(μ t : Measure (Torus d))) ^ 2 ∂P) atTop (𝓝 0))) := by
  have hb := isGloballyLipschitzDrift_moeDrift_pos hf data
  have hC : 0 < max (moeDriftLipschitzConst d n α β (labelBound data)) 1 :=
    lt_max_of_lt_right one_pos
  obtain ⟨Θ, Θbar, μ, C_poc, hC_poc, hμ_sol, hΘ_sol, hΘbar_sol, h_poc, _⟩ :=
    exists_pathwisePropagationOfChaos_of_isGloballyLipschitzDrift hd P hC hb hT μ₀ Θ₀
      hΘ₀_meas hΘ₀_indep hΘ₀_law
  obtain ⟨C₁, hC₁, hW2⟩ :=
    integral_wassersteinDist_sq_empirical_le_of_pointwise hd P h_poc.toPointwise
  refine ⟨Θ, Θbar, μ, C_poc, C₁, hC_poc, hC₁, fun N _ ↦ ⟨hΘ_sol N,
      (hf.isParticleSystemStrongSolution_moeDrift_iff_gradFlow data T (Θ₀ N) (Θ N)).mp
        (hΘ_sol N),
      fun Θ' hΘ' ↦ hΘ'.unique hT.le hb (hΘ_sol N)⟩,
    hΘbar_sol, h_poc, h_poc.toPropagationOfChaos,
    ⟨hμ_sol, fun μ' hμ' ↦ hμ'.unique hT.le hb hμ_sol⟩, hW2, fun t ht ↦ ?_⟩
  exact tendsto_empiricalTorusMeasure_in_prob_of_integral_sq (by omega : 0 < d) P
    (fun N _ ↦ (hΘ_sol N).measurable_state t ht) (fun N _ ↦ hW2 N t ht)

/-- **Theorem 3.2 (`ourmainthm`) for an infinite i.i.d. initial sequence**: packages all assertions
of `meanFieldLimit_moe` together with almost-sure initial empirical weak convergence, the inter-`N`
exchangeable `L²(Ω, C([0, T], Torus d))` Cauchy bound `stimaL2` (`O(1 / N₂ - 1 / N₁)`), and
particlewise `L²` convergence `seq` to the independent McKean limit processes `θbar k`. -/
theorem meanFieldLimit_moe_of_sequence
    {d n : ℕ} (hd : 4 < d) {X Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {f : (Fin d → ℝ) → X → ℝ} {α β T : ℝ} (hf : ExpertRegularity f α β)
    (data : Fin n → X × ℝ) (hT : 0 < T) (μ₀ : ProbabilityMeasure (Torus d))
    (θ₀ : ℕ → Ω → Torus d) (hθ₀_meas : ∀ k, Measurable (θ₀ k))
    (hθ₀_indep : ProbabilityTheory.iIndepFun θ₀ P)
    (hθ₀_law : ∀ k, ProbabilityTheory.HasLaw (θ₀ k) (μ₀ : Measure (Torus d)) P) :
    ∃ (Θ : ∀ N : ℕ, [NeZero N] → ℝ → Ω → Fin N → Torus d)
      (θbar : ℕ → ℝ → Ω → Torus d)
      (μ : ℝ → ProbabilityMeasure (Torus d)) (C_cauchy C_poc C₁ : ℝ),
      0 < C_cauchy ∧ 0 < C_poc ∧ 0 < C₁ ∧
      (∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦
        empiricalTorusMeasure (fun i : Fin (k + 1) ↦ θ₀ i.1 ω)) atTop (𝓝 μ₀)) ∧
      (∀ (N : ℕ) [NeZero N],
        IsParticleSystemStrongSolution (moeDrift f data) T (fun ω i ↦ θ₀ i.1 ω) (Θ N) ∧
        ∀ Θ', IsParticleSystemStrongSolution (moeDrift f data) T (fun ω i ↦ θ₀ i.1 ω) Θ' →
          ∀ t ∈ Icc 0 T, Θ' t = Θ N t) ∧
      ProbabilityTheory.iIndepFun (fun k ω (t : Icc 0 T) ↦ θbar k t.1 ω) P ∧
      (∀ k, IsMcKeanStrongSolution P (moeDrift f data) T (θ₀ k) (θbar k) μ) ∧
      (∀ {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (hN : N₂ ≤ N₁) (k : ℕ) (hk₂ : k < N₂),
        ∫ ω, (⨆ t : Icc 0 T,
          ‖Θ N₁ t.1 ω ⟨k, lt_of_lt_of_le hk₂ hN⟩ - Θ N₂ t.1 ω ⟨k, hk₂⟩‖ ^ 2) ∂P ≤
          C_cauchy * ((N₂ : ℝ)⁻¹ - (N₁ : ℝ)⁻¹)) ∧
      (∀ k : ℕ, Tendsto (fun N : ℕ ↦
        ∫ ω, (⨆ t : Icc 0 T, ‖Θ (N + k + 1) t.1 ω ⟨k, by omega⟩ - θbar k t.1 ω‖ ^ 2) ∂P)
        atTop (𝓝 0)) ∧
      PathwisePropagationOfChaos P T 2 Θ (fun _ _ t ω i ↦ θbar i.1 t ω) μ
        (fun N ↦ C_poc * chaosRate d N) ∧
      (IsNonlinearContinuitySolution (moeDrift f data) T μ₀ μ ∧
        ∀ μ', IsNonlinearContinuitySolution (moeDrift f data) T μ₀ μ' →
          ∀ t ∈ Icc 0 T, μ' t = μ t) ∧
      (∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc 0 T,
        ∫ ω, wassersteinDist 2 (empiricalTorusMeasure (Θ N t ω)) (μ t) ^ 2 ∂P ≤
          C₁ * chaosRate d N) := by
  have hb := isGloballyLipschitzDrift_moeDrift_pos hf data
  let Θ₀ : ∀ N : ℕ, [NeZero N] → Ω → Fin N → Torus d := fun _ _ ω i ↦ θ₀ i.1 ω
  have hΘ₀_meas : ∀ (N : ℕ) [NeZero N], Measurable (Θ₀ N) := fun _ _ ↦
    measurable_pi_iff.mpr fun i ↦ hθ₀_meas i.1
  have hΘ₀_indep : ∀ (N : ℕ) [NeZero N], ProbabilityTheory.iIndepFun (fun i ω ↦ Θ₀ N ω i) P :=
    fun _ _ ↦ hθ₀_indep.precomp Fin.val_injective
  have hΘ₀_law : ∀ (N : ℕ) [NeZero N] (i : Fin N),
      ProbabilityTheory.HasLaw (fun ω ↦ Θ₀ N ω i) (μ₀ : Measure (Torus d)) P :=
    fun _ _ i ↦ hθ₀_law i.1
  obtain ⟨Θ, Θbar, μ, C_poc, C₁, hC_poc, hC₁, hI, hΘbar_sol, h_poc, _, hμ_uniq, hW2, _⟩ :=
    meanFieldLimit_moe hd P hf data hT μ₀ Θ₀ hΘ₀_meas hΘ₀_indep hΘ₀_law
  have hΘ_sol : ∀ (N : ℕ) [NeZero N],
      IsParticleSystemStrongSolution (moeDrift f data) T (fun ω i ↦ θ₀ i.1 ω) (Θ N) :=
    fun N _ ↦ (hI N).1
  obtain ⟨C_cauchy, hC_cauchy, hCauchy⟩ :=
    integral_sup_moe_particle_sub_particle_sq_le P hf data hT μ₀ θ₀ hθ₀_meas hθ₀_indep hθ₀_law
      Θ hΘ_sol
  obtain ⟨θbar, μ_seq, hμ_seq_sol, hθbar_indep, hθbar_sol, _, hθbar_lim⟩ :=
    tendsto_moe_particle_L2_sup_mcKean P hf data hT μ₀ θ₀ hθ₀_meas hθ₀_indep hθ₀_law Θ hΘ_sol
  have hμ_eq : ∀ t ∈ Icc 0 T, μ_seq t = μ t := hμ_uniq.2 μ_seq hμ_seq_sol
  have hθbar_sol_μ : ∀ k, IsMcKeanStrongSolution P (moeDrift f data) T (θ₀ k) (θbar k) μ :=
    fun k ↦ ⟨(hθbar_sol k).init, (hθbar_sol k).measurable_state,
      fun t ht ↦ by rw [← hμ_eq t ht]; exact (hθbar_sol k).law_eq t ht,
      (hθbar_sol k).continuousOn_traj, fun ω t ht ↦ by
        rw [← hμ_eq t ht]; exact (hθbar_sol k).hasDeriv ω t ht⟩
  have hΘbar_eq : ∀ (N : ℕ) [NeZero N] (i : Fin N), ∀ t ∈ Icc 0 T,
      (fun ω ↦ Θbar N t ω i) = θbar i.1 t := fun N _ i t ht ↦
    ((hΘbar_sol N i).unique hT.le hb (hθbar_sol_μ i.1) t ht).1
  have h_poc_seq : PathwisePropagationOfChaos P T 2 Θ (fun _ _ t ω i ↦ θbar i.1 t ω) μ
      (fun N ↦ C_poc * chaosRate d N) := by
    refine ⟨h_poc.horizon_pos, h_poc.exponent_ge_one, h_poc.measurable_particles,
      h_poc.continuousOn_particles, fun _ _ ω i ↦ (hθbar_sol_μ i.1).continuousOn_traj ω,
      fun _ _ ↦ hθbar_indep.precomp Fin.val_injective,
      fun _ _ t ht i ↦ ⟨((hθbar_sol_μ i.1).measurable_state t ht).aemeasurable,
        ((hθbar_sol_μ i.1).law_eq t ht).symm⟩,
      fun N _ i ↦ Eventually.of_forall fun ω ↦
        (congr_fun (congr_fun (hΘ_sol N).init ω) i).trans
          (congr_fun (hθbar_sol_μ i.1).init ω).symm,
      h_poc.tendsto_rate, fun N _ ↦ ?_⟩
    have hcongr : ∀ i : Fin N,
        (fun ω ↦ ⨆ t : Icc 0 T, ‖Θ N t.1 ω i - θbar i.1 t.1 ω‖ ^ (2 : ℝ)) =
        (fun ω ↦ ⨆ t : Icc 0 T, ‖Θ N t.1 ω i - Θbar N t.1 ω i‖ ^ (2 : ℝ)) := fun i ↦
      funext fun ω ↦ congr_arg iSup <| funext fun t ↦ by
        rw [congr_fun (hΘbar_eq N i t.1 t.2) ω]
    simp_rw [hcongr]
    exact h_poc.pathwise_bound N
  exact ⟨Θ, θbar, μ, C_cauchy, C_poc, C₁, hC_cauchy, hC_poc, hC₁,
    ae_tendsto_empiricalTorusMeasure_of_sequence P μ₀ θ₀ hθ₀_indep hθ₀_law,
    fun N _ ↦ ⟨(hI N).1, (hI N).2.2⟩, hθbar_indep, hθbar_sol_μ, hCauchy, hθbar_lim,
    h_poc_seq, hμ_uniq, hW2⟩

/-! ### Theorem 4.1 (`mfieldq`): Quantum Neural Networks -/

/-- Exact simplification of the mean-field drift Lipschitz constant in Theorem 4.1 (`mfieldq`):
when `α = 1`, `β = 1`, and `0 ≤ A`, `moeDriftLipschitzConst d n 1 1 A = d * n * (A + 1)`. -/
theorem quantumMoeDriftLipschitzConst_eq {d n : ℕ} {A : ℝ} (hA : 0 ≤ A) :
    moeDriftLipschitzConst d n 1 1 A = (d : ℝ) * (n : ℝ) * (A + 1) := by
  rw [moeDriftLipschitzConst_apply]
  have hdn : 0 ≤ (d : ℝ) * (n : ℝ) := mul_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg n)
  rw [max_eq_left (by nlinarith : (1 : ℝ) ^ 2 * (d : ℝ) * (n : ℝ) ≤
    (d : ℝ) * 1 * (n : ℝ) * (A + 1))]
  ring

/-- Global `(ℓ¹, W₂)` Lipschitz continuity of `moeDrift` for any projective `2π`-periodic
parametric quantum circuit with the explicit constant `C = d * n * (labelBound data + 1)` from
Theorem 4.1 (`mfieldq`, eq. `873`). -/
theorem ParametricQuantumCircuit.HasProjectivePeriodTwoPi.isGloballyLipschitzDrift_moeDrift
    {m d n : ℕ} {X : Type*} {Q : ParametricQuantumCircuit m d X}
    (hQ : Q.HasProjectivePeriodTwoPi) (data : Fin n → X × ℝ) :
    IsGloballyLipschitzDrift (moeDrift Q.circuitExpert data)
      ((d : ℝ) * (n : ℝ) * (labelBound data + 1)) := by
  rw [← quantumMoeDriftLipschitzConst_eq (labelBound_nonneg data)]
  exact hQ.expertRegularity.isGloballyLipschitzDrift_moeDrift data

/-- **Theorem 4.1 (`mfieldq`)**: mean-field limit for a classical mixture of `N` identical
parametric `m`-qubit quantum circuits satisfying `HasProjectivePeriodTwoPi` in dimension `d > 4`,
including the explicit drift Lipschitz constant `d * n * (labelBound data + 1)` and all assertions
(I)–(III) of Theorem 3.2. -/
theorem meanFieldLimit_quantum
    {m d n : ℕ} (hd : 4 < d) {X Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {Q : ParametricQuantumCircuit m d X} (hQ : Q.HasProjectivePeriodTwoPi)
    (data : Fin n → X × ℝ) {T : ℝ} (hT : 0 < T) (μ₀ : ProbabilityMeasure (Torus d))
    (Θ₀ : ∀ N : ℕ, [NeZero N] → Ω → Fin N → Torus d)
    (hΘ₀_meas : ∀ (N : ℕ) [NeZero N], Measurable (Θ₀ N))
    (hΘ₀_indep : ∀ (N : ℕ) [NeZero N], ProbabilityTheory.iIndepFun (fun i ω ↦ Θ₀ N ω i) P)
    (hΘ₀_law : ∀ (N : ℕ) [NeZero N] (i : Fin N),
      ProbabilityTheory.HasLaw (fun ω ↦ Θ₀ N ω i) (μ₀ : Measure (Torus d)) P) :
    IsGloballyLipschitzDrift (moeDrift Q.circuitExpert data)
        ((d : ℝ) * (n : ℝ) * (labelBound data + 1)) ∧
      ∃ (Θ Θbar : ∀ N : ℕ, [NeZero N] → ℝ → Ω → Fin N → Torus d)
        (μ : ℝ → ProbabilityMeasure (Torus d)) (C_poc C₁ : ℝ),
        0 < C_poc ∧ 0 < C₁ ∧
        (∀ (N : ℕ) [NeZero N],
          IsParticleSystemStrongSolution (moeDrift Q.circuitExpert data) T (Θ₀ N) (Θ N) ∧
          (Θ N 0 = Θ₀ N ∧
            (∀ t ∈ Icc 0 T, Measurable (Θ N t)) ∧
            (∀ ω i, ContinuousOn (fun t ↦ Θ N t ω i) (Icc 0 T)) ∧
            ∀ ω i, ∀ t ∈ Icc 0 T,
              HasTorusDerivWithinAt (fun s ↦ Θ N s ω i)
                (-(N : ℝ) • empiricalLossGrad Q.circuitExpert data (Θ N t ω) i)
                (Icc 0 T) t) ∧
          ∀ Θ', IsParticleSystemStrongSolution (moeDrift Q.circuitExpert data) T (Θ₀ N) Θ' →
            ∀ t ∈ Icc 0 T, Θ' t = Θ N t) ∧
        (∀ (N : ℕ) [NeZero N] (i : Fin N),
          IsMcKeanStrongSolution P (moeDrift Q.circuitExpert data) T
            (fun ω ↦ Θ₀ N ω i) (fun t ω ↦ Θbar N t ω i) μ) ∧
        PathwisePropagationOfChaos P T 2 Θ Θbar μ (fun N ↦ C_poc * chaosRate d N) ∧
        PropagationOfChaos P T 2 Θ Θbar μ (fun N ↦ C_poc * chaosRate d N) ∧
        (IsNonlinearContinuitySolution (moeDrift Q.circuitExpert data) T μ₀ μ ∧
          ∀ μ', IsNonlinearContinuitySolution (moeDrift Q.circuitExpert data) T μ₀ μ' →
            ∀ t ∈ Icc 0 T, μ' t = μ t) ∧
        (∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc 0 T,
          ∫ ω, wassersteinDist 2 (empiricalTorusMeasure (Θ N t ω)) (μ t) ^ 2 ∂P ≤
            C₁ * chaosRate d N) ∧
        (∀ t ∈ Icc 0 T,
          (∀ {ε : ℝ}, 0 < ε → Tendsto (fun k : ℕ ↦
            P {ω | ε < wassersteinDist 2 (empiricalTorusMeasure (Θ (k + 1) t ω)) (μ t)})
            atTop (𝓝 0)) ∧
          (∀ g : Torus d →ᵇ ℝ, Tendsto (fun k : ℕ ↦
            ∫ ω, (∫ θ, g θ ∂(empiricalTorusMeasure (Θ (k + 1) t ω) : Measure (Torus d)) -
              ∫ θ, g θ ∂(μ t : Measure (Torus d))) ^ 2 ∂P) atTop (𝓝 0))) :=
  ⟨hQ.isGloballyLipschitzDrift_moeDrift data,
    meanFieldLimit_moe hd P hQ.expertRegularity data hT μ₀ Θ₀ hΘ₀_meas hΘ₀_indep hΘ₀_law⟩

/-- Specialization of Theorem 4.1 (`mfieldq`) to involutory (Pauli-type) parametric quantum
circuits (`G_j^2 = I`). -/
theorem meanFieldLimit_quantum_of_isInvolutory
    {m d n : ℕ} (hd : 4 < d) {X Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {Q : ParametricQuantumCircuit m d X} (hQ : Q.IsInvolutory)
    (data : Fin n → X × ℝ) {T : ℝ} (hT : 0 < T) (μ₀ : ProbabilityMeasure (Torus d))
    (Θ₀ : ∀ N : ℕ, [NeZero N] → Ω → Fin N → Torus d)
    (hΘ₀_meas : ∀ (N : ℕ) [NeZero N], Measurable (Θ₀ N))
    (hΘ₀_indep : ∀ (N : ℕ) [NeZero N], ProbabilityTheory.iIndepFun (fun i ω ↦ Θ₀ N ω i) P)
    (hΘ₀_law : ∀ (N : ℕ) [NeZero N] (i : Fin N),
      ProbabilityTheory.HasLaw (fun ω ↦ Θ₀ N ω i) (μ₀ : Measure (Torus d)) P) :
    IsGloballyLipschitzDrift (moeDrift Q.circuitExpert data)
        ((d : ℝ) * (n : ℝ) * (labelBound data + 1)) ∧
      ∃ (Θ Θbar : ∀ N : ℕ, [NeZero N] → ℝ → Ω → Fin N → Torus d)
        (μ : ℝ → ProbabilityMeasure (Torus d)) (C_poc C₁ : ℝ),
        0 < C_poc ∧ 0 < C₁ ∧
        (∀ (N : ℕ) [NeZero N],
          IsParticleSystemStrongSolution (moeDrift Q.circuitExpert data) T (Θ₀ N) (Θ N) ∧
          (Θ N 0 = Θ₀ N ∧
            (∀ t ∈ Icc 0 T, Measurable (Θ N t)) ∧
            (∀ ω i, ContinuousOn (fun t ↦ Θ N t ω i) (Icc 0 T)) ∧
            ∀ ω i, ∀ t ∈ Icc 0 T,
              HasTorusDerivWithinAt (fun s ↦ Θ N s ω i)
                (-(N : ℝ) • empiricalLossGrad Q.circuitExpert data (Θ N t ω) i)
                (Icc 0 T) t) ∧
          ∀ Θ', IsParticleSystemStrongSolution (moeDrift Q.circuitExpert data) T (Θ₀ N) Θ' →
            ∀ t ∈ Icc 0 T, Θ' t = Θ N t) ∧
        (∀ (N : ℕ) [NeZero N] (i : Fin N),
          IsMcKeanStrongSolution P (moeDrift Q.circuitExpert data) T
            (fun ω ↦ Θ₀ N ω i) (fun t ω ↦ Θbar N t ω i) μ) ∧
        PathwisePropagationOfChaos P T 2 Θ Θbar μ (fun N ↦ C_poc * chaosRate d N) ∧
        PropagationOfChaos P T 2 Θ Θbar μ (fun N ↦ C_poc * chaosRate d N) ∧
        (IsNonlinearContinuitySolution (moeDrift Q.circuitExpert data) T μ₀ μ ∧
          ∀ μ', IsNonlinearContinuitySolution (moeDrift Q.circuitExpert data) T μ₀ μ' →
            ∀ t ∈ Icc 0 T, μ' t = μ t) ∧
        (∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc 0 T,
          ∫ ω, wassersteinDist 2 (empiricalTorusMeasure (Θ N t ω)) (μ t) ^ 2 ∂P ≤
            C₁ * chaosRate d N) ∧
        (∀ t ∈ Icc 0 T,
          (∀ {ε : ℝ}, 0 < ε → Tendsto (fun k : ℕ ↦
            P {ω | ε < wassersteinDist 2 (empiricalTorusMeasure (Θ (k + 1) t ω)) (μ t)})
            atTop (𝓝 0)) ∧
          (∀ g : Torus d →ᵇ ℝ, Tendsto (fun k : ℕ ↦
            ∫ ω, (∫ θ, g θ ∂(empiricalTorusMeasure (Θ (k + 1) t ω) : Measure (Torus d)) -
              ∫ θ, g θ ∂(μ t : Measure (Torus d))) ^ 2 ∂P) atTop (𝓝 0))) :=
  meanFieldLimit_quantum hd P hQ.hasProjectivePeriodTwoPi data hT μ₀ Θ₀
    hΘ₀_meas hΘ₀_indep hΘ₀_law

/-! ### Theorem 1.1 (`thm:informal`): Uniform Initialization & Sharp Rates -/

/-- **Theorem 1.1 (`thm:informal`, repaired sharp statement)**: for `d > 4`, `T > 0`, a regular
expert `ExpertRegularity f α β`, and i.i.d. uniform torus initialization, the unique rescaled
gradient-flow empirical measure `μ_{Θ_t^N}` converges to the unique nonlinear continuity-equation
solution `μ_t` with:
1. sharp squared rate `𝔼[W₂²(μ_{Θ_t^N}, μ_t)] ≤ C₁ (N ^ (-2 / d) + N ^ (-1 / 2))`, and
2. sharp Cauchy–Schwarz unsquared rate `𝔼[W₂(μ_{Θ_t^N}, μ_t)] ≤ √C₁ (N ^ (-1 / d) + N ^ (-1 / 4))`.
See `exists_quantum_counterexample_not_unsquared_bound1` for a compiling counterexample showing
that the unsquared `O(N ^ (-2 / d) + N ^ (-1 / 2))` display in eq. `bound1` fails for `d > 4`. -/
theorem meanFieldLimit_uniform_init
    {d n : ℕ} (hd : 4 < d) {X Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {f : (Fin d → ℝ) → X → ℝ} {α β T : ℝ} (hf : ExpertRegularity f α β)
    (data : Fin n → X × ℝ) (hT : 0 < T)
    (Θ₀ : ∀ N : ℕ, [NeZero N] → Ω → Fin N → Torus d)
    (hΘ₀_meas : ∀ (N : ℕ) [NeZero N], Measurable (Θ₀ N))
    (hΘ₀_indep : ∀ (N : ℕ) [NeZero N], ProbabilityTheory.iIndepFun (fun i ω ↦ Θ₀ N ω i) P)
    (hΘ₀_law : ∀ (N : ℕ) [NeZero N] (i : Fin N),
      ProbabilityTheory.HasLaw (fun ω ↦ Θ₀ N ω i)
        (uniformTorusMeasure d : Measure (Torus d)) P) :
    ∃ (Θ : ∀ N : ℕ, [NeZero N] → ℝ → Ω → Fin N → Torus d)
      (μ : ℝ → ProbabilityMeasure (Torus d)) (C₁ : ℝ),
      0 < C₁ ∧
      (∀ (N : ℕ) [NeZero N],
        IsParticleSystemStrongSolution (moeDrift f data) T (Θ₀ N) (Θ N) ∧
        (Θ N 0 = Θ₀ N ∧
          (∀ t ∈ Icc 0 T, Measurable (Θ N t)) ∧
          (∀ ω i, ContinuousOn (fun t ↦ Θ N t ω i) (Icc 0 T)) ∧
          ∀ ω i, ∀ t ∈ Icc 0 T,
            HasTorusDerivWithinAt (fun s ↦ Θ N s ω i)
              (-(N : ℝ) • empiricalLossGrad f data (Θ N t ω) i) (Icc 0 T) t) ∧
        ∀ Θ', IsParticleSystemStrongSolution (moeDrift f data) T (Θ₀ N) Θ' →
          ∀ t ∈ Icc 0 T, Θ' t = Θ N t) ∧
      (IsNonlinearContinuitySolution (moeDrift f data) T (uniformTorusMeasure d) μ ∧
        ∀ μ', IsNonlinearContinuitySolution (moeDrift f data) T (uniformTorusMeasure d) μ' →
          ∀ t ∈ Icc 0 T, μ' t = μ t) ∧
      (∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc 0 T,
        ∫ ω, wassersteinDist 2 (empiricalTorusMeasure (Θ N t ω)) (μ t) ^ 2 ∂P ≤
          C₁ * chaosRate d N) ∧
      (∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc 0 T,
        ∫ ω, wassersteinDist 2 (empiricalTorusMeasure (Θ N t ω)) (μ t) ∂P ≤
          Real.sqrt C₁ * ((N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) + (N : ℝ) ^ (-(1 : ℝ) / 4))) := by
  obtain ⟨Θ, _, μ, _, C₁, _, hC₁, hI, _, _, _, hμ_uniq, hW2, _⟩ :=
    meanFieldLimit_moe hd P hf data hT (uniformTorusMeasure d) Θ₀ hΘ₀_meas hΘ₀_indep hΘ₀_law
  refine ⟨Θ, μ, C₁, hC₁, hI, hμ_uniq, hW2, fun N _ t ht ↦
    unsquared_wassersteinDist_le_sqrt_chaosRate P ((hI N).1.measurable_state t ht) (μ t) hC₁.le
      (hW2 N t ht)⟩

/-! ### Joint Intended-Domain Inhabitation Check (`d = 5 > 4`, `m = 1` Pauli QNN) -/

/-- Non-vacuity realization on the intended domain (`d = 5 > 4`, `m = 1` qubit, non-constant
involutory Pauli rotation circuit, nonzero binary dataset, infinite-product uniform torus
initialization): jointly satisfies every hypothesis of Theorems 1.1, 3.2, and 4.1 and produces a
concrete quantitative mean-field limit on `[0, 1]`. -/
theorem exists_intended_domain_quantum_meanFieldLimit :
    ∃ (Θ Θbar : ∀ N : ℕ, [NeZero N] → ℝ → UniformTorusSampleSpace 5 → Fin N → Torus 5)
      (μ : ℝ → ProbabilityMeasure (Torus 5)) (C_poc C₁ : ℝ),
      0 < C_poc ∧ 0 < C₁ ∧
      (∃ θ₁ θ₂ : Torus 5,
        torusExpert (pauliRotationCircuit 1 5 Bool).circuitExpert θ₁ false ≠
          torusExpert (pauliRotationCircuit 1 5 Bool).circuitExpert θ₂ false) ∧
      IsGloballyLipschitzDrift
        (moeDrift (pauliRotationCircuit 1 5 Bool).circuitExpert symmetricBinaryDataset)
        ((5 : ℝ) * (2 : ℝ) * (labelBound symmetricBinaryDataset + 1)) ∧
      PathwisePropagationOfChaos (uniformTorusSampleMeasure 5) 1 2 Θ Θbar μ
        (fun N ↦ C_poc * chaosRate 5 N) ∧
      IsNonlinearContinuitySolution
        (moeDrift (pauliRotationCircuit 1 5 Bool).circuitExpert symmetricBinaryDataset)
        1 (uniformTorusMeasure 5) μ ∧
      (∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc (0 : ℝ) 1,
        ∫ ω, wassersteinDist 2 (empiricalTorusMeasure (Θ N t ω)) (μ t) ^ 2
          ∂(uniformTorusSampleMeasure 5) ≤ C₁ * chaosRate 5 N) ∧
      (∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc (0 : ℝ) 1,
        ∫ ω, wassersteinDist 2 (empiricalTorusMeasure (Θ N t ω)) (μ t)
          ∂(uniformTorusSampleMeasure 5) ≤
          Real.sqrt C₁ * ((N : ℝ) ^ (-(1 : ℝ) / 5) + (N : ℝ) ^ (-(1 : ℝ) / 4))) := by
  let Θ₀ : ∀ N : ℕ, [NeZero N] → UniformTorusSampleSpace 5 → Fin N → Torus 5 :=
    fun _ _ ω i ↦ ω i.1
  obtain ⟨hlip, Θ, Θbar, μ, C_poc, C₁, hC_poc, hC₁, hI, _, h_poc, _, hμ_uniq, hW2, _⟩ :=
    meanFieldLimit_quantum_of_isInvolutory (d := 5) (by decide)
      (uniformTorusSampleMeasure 5) (pauliRotationCircuit_isInvolutory 1 5 Bool)
      symmetricBinaryDataset zero_lt_one (uniformTorusMeasure 5) Θ₀
      (fun _ _ ↦ measurable_pi_iff.mpr fun i ↦ measurable_uniformTorusCoord i.1)
      (fun _ _ ↦ (iIndepFun_uniformTorusSample 5).precomp Fin.val_injective)
      (fun _ _ i ↦ hasLaw_uniformTorusSample i.1)
  refine ⟨Θ, Θbar, μ, C_poc, C₁, hC_poc, hC₁, ?_, hlip, h_poc, hμ_uniq.1, hW2, fun N _ t ht ↦ ?_⟩
  · refine ⟨0, toTorus 5 (WithLp.toLp 1 (Pi.single (0 : Fin 5) Real.pi)), ?_⟩
    rw [pauliRotationCircuit_torusExpert_zero, pauliRotationCircuit_torusExpert_single_pi]; norm_num
  · simpa only [Nat.cast_ofNat] using
      unsquared_wassersteinDist_le_sqrt_chaosRate (uniformTorusSampleMeasure 5)
        ((hI N).1.measurable_state t ht) (μ t) hC₁.le (hW2 N t ht)

end Papers.arxiv_2501_14660

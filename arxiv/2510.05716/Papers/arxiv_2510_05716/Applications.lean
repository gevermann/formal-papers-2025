module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Krabbe, "A Note on
   "Quasi-Maximum-Likelihood Estimation in Conditionally Heteroscedastic Time Series: A
   Stochastic Recurrence Equations Approach"", arXiv:2510.05716,
   https://arxiv.org/abs/2510.05716. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.Ergodic.AddCircle
public import Mathlib.Dynamics.Ergodic.AddCircleAdd
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Papers.arxiv_2510_05716.PerturbedSreMain

import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Section 1 ARMA-GARCH Conditional Variance Application, Non-Vacuity, and Errata Counterexamples

This module formalizes:

1. **Section 1 ARMA-GARCH conditional mean and variance stability
   (`\eqref{eq:m1}`–`\eqref{eq:m5}`)**:
   - `armaMeanMap` and `armaCondVarMap`: the affine random maps
     `Φ_t^μ(μ) = ω_μ + α_μ Y_{t-1} + β_μ μ` on `ℝ` and
     `Φ_t^σ(v) = ω_σ + α_σ (Y_{t-1} - μ_{t-1})^2 + β_σ v` on `Y = [0, ∞) ⊆ ℝ`.
   - `arma_mean_eas_stability`: when `|β_μ| < 1` and `𝔼[log⁺ |Y_0|] < ∞`, Proposition 2 yields
     `|μbar_t - μ_t| → 0` e.a.s. on `ℝ`.
   - `arma_garch_condVar_eas_stability`: when `ω_σ > 0`, `α_σ ≥ 0`, `0 ≤ β_σ < 1`,
     `𝔼[log⁺ |Y_0|] < ∞`, `𝔼[log⁺ |μ_0|] < ∞`, `𝔼[log⁺ σ_0^2] < ∞`, and `|μbar_t - μ_t| → 0`
     e.a.s., Proposition 3 on the complete subspace `Y = [0, ∞) ⊆ ℝ` yields
     `|σbar_t^2 - σ_t^2| → 0` e.a.s.
2. **Joint intended-domain non-vacuity witness**:
   - `circleRotationEquiv` and `ergodic_circleRotationEquiv`: ergodic irrational rotation on
     `AddCircle (1 : ℝ)` with Haar probability measure `volume`.
   - `nonvacuity_arma_garch_condVar`: concrete non-degenerate conditional variance SRE on
     `Y = Set.Ici (0 : ℝ) ⊆ ℝ` simultaneously inhabiting all hypotheses of `proposition_1`,
     `proposition_2`, and `proposition_3_of_r_eq_one`.
3. **Compiling counterexamples for `README.md#formalization-notes`**:
   - `counterexample_eq_C3_nonlinear`: failure of Equation `\eqref{eq:C3}`
     (`Λ(Φhat_t^{(n)} - Φ_t^{(n)}) → 0` e.a.s.) and the composition inequality on line 215 for
     nonlinear Lipschitz maps on `Y = [0, 2] ⊆ ℝ` at `n = 2`.
   - `counterexample_block_subsequence_nonergodic`: failure of Lemma 3 applied to the block
     subsequence `(Λ(Φ_{kr}^{(r)}) + ε_1)_{k ∈ ℕ}` (lines 251, 289, 309) when `θ` is ergodic on
     `Bool` (`r = 2`) without ergodicity of `θ^r`.

## Main declarations

- `Papers.«arxiv-2510.05716».armaMeanMap`
- `Papers.«arxiv-2510.05716».armaCondVarMap`
- `Papers.«arxiv-2510.05716».arma_mean_eas_stability`
- `Papers.«arxiv-2510.05716».arma_garch_condVar_eas_stability`
- `Papers.«arxiv-2510.05716».nonvacuity_arma_garch_condVar`
- `Papers.«arxiv-2510.05716».counterexample_eq_C3_nonlinear`
- `Papers.«arxiv-2510.05716».counterexample_block_subsequence_nonergodic`

## Source correspondence

- `note_3.tex`, Section 1, Equations `\eqref{eq:m1}`–`\eqref{eq:m5}`
  (lines 96–120): `armaMeanMap`, `armaCondVarMap`, `arma_mean_eas_stability`,
  `arma_garch_condVar_eas_stability`.
- `note_3.tex`, Section `\ref{sec:proofs}`, lines 198–200, 215,
  251, 289, 309: `counterexample_eq_C3_nonlinear`, `counterexample_block_subsequence_nonergodic`.

## Formalization notes

See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_05716

/-! ### 1. Affine Lipschitz Constants and ARMA-GARCH Conditional Variance -/

section ArmaGarch

/-- The restricted Lipschitz constant of any constant map is `0`. -/
theorem lipConstOn_const {B : Type*} [NormedAddCommGroup B] (Y : Set B) (c : B) :
    lipConstOn Y (fun _ ↦ c) = 0 := by
  refine le_antisymm ?_ (lipConstOn_nonneg Y _)
  have h0 : LipschitzOnWith (0 : ℝ≥0) (fun _ : B ↦ c) Y :=
    LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp
  simpa using lipConstOn_le_of_lipschitzOnWith h0

/-- On `Y = [0, ∞) ⊆ ℝ`, the affine map `v ↦ c + β * v` with `0 ≤ β` has restricted Lipschitz
constant `β`. -/
theorem lipConstOn_add_mul_Ici (c : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    lipConstOn (Set.Ici (0 : ℝ)) (fun v ↦ c + β * v) = β := by
  have hK : LipschitzOnWith (⟨β, hβ⟩ : ℝ≥0) (fun v ↦ c + β * v) (Set.Ici (0 : ℝ)) := by
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    have heq : (c + β * x) - (c + β * y) = β * (x - y) := by ring
    rw [heq, abs_mul, abs_of_nonneg hβ]
    rfl
  refine le_antisymm (lipConstOn_le_of_lipschitzOnWith hK) ?_
  have hbound := norm_sub_le_lipConstOn_mul ⟨⟨β, hβ⟩, hK⟩
    (show (1 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num)
    (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num)
  have hdiff : ‖(c + β * 1) - (c + β * 0)‖ = β := by
    rw [Real.norm_eq_abs]
    have : (c + β * 1) - (c + β * 0) = β := by ring
    rw [this, abs_of_nonneg hβ]
  rw [hdiff, Real.norm_eq_abs] at hbound
  simpa using hbound

/-- On `ℝ`, the affine map `v ↦ c + β * v` has restricted Lipschitz constant `|β|`. -/
theorem lipConstOn_add_mul_univ (c β : ℝ) :
    lipConstOn (Set.univ : Set ℝ) (fun v ↦ c + β * v) = |β| := by
  have hK : LipschitzOnWith (⟨|β|, abs_nonneg β⟩ : ℝ≥0) (fun v ↦ c + β * v) (Set.univ : Set ℝ) := by
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    have heq : (c + β * x) - (c + β * y) = β * (x - y) := by ring
    rw [heq, abs_mul]
    rfl
  refine le_antisymm (lipConstOn_le_of_lipschitzOnWith hK) ?_
  have hbound := norm_sub_le_lipConstOn_mul ⟨⟨|β|, abs_nonneg β⟩, hK⟩
    (Set.mem_univ (1 : ℝ)) (Set.mem_univ (0 : ℝ))
  have hdiff : ‖(c + β * 1) - (c + β * 0)‖ = |β| := by
    rw [Real.norm_eq_abs]
    have : (c + β * 1) - (c + β * 0) = β := by ring
    rw [this]
  rw [hdiff, Real.norm_eq_abs] at hbound
  simpa using hbound

/-- Conditional mean update map `Φ_t^μ(μ) = ω_μ + α_μ Y_{t-1} + β_μ μ` from Section 1
(`note_3.tex`, line 109, Equations `\eqref{eq:m2}` and `\eqref{eq:m4}`). -/
def armaMeanMap (ωμ αμ βμ Yprev : ℝ) (μprev : ℝ) : ℝ :=
  ωμ + αμ * Yprev + βμ * μprev

/-- Conditional variance update map `Φ_t^σ(v) = ω_σ + α_σ (Y_{t-1} - μ_{t-1})^2 + β_σ v` from
Section 1 (`note_3.tex`, line 109, Equations `\eqref{eq:m3}` and `\eqref{eq:m5}`). -/
def armaCondVarMap (ωσ ασ βσ Yprev μprev : ℝ) (v : ℝ) : ℝ :=
  ωσ + ασ * (Yprev - μprev) ^ 2 + βσ * v

/-- When `ω_σ > 0`, `α_σ ≥ 0`, and `β_σ ≥ 0`, `armaCondVarMap` maps `[0, ∞)` into `[0, ∞)`. -/
theorem armaCondVarMap_mapsTo_Ici {ωσ ασ βσ : ℝ} (hω : 0 < ωσ) (hα : 0 ≤ ασ) (hβ : 0 ≤ βσ)
    (Yprev μprev : ℝ) :
    MapsTo (armaCondVarMap ωσ ασ βσ Yprev μprev) (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)) := by
  intro v hv
  simp only [Set.mem_Ici, armaCondVarMap] at hv ⊢
  have hsq : 0 ≤ (Yprev - μprev) ^ 2 := sq_nonneg _
  nlinarith

/-- **Conditional mean e.a.s. stability
(`note_3.tex`, Equations `\eqref{eq:m2}` and `\eqref{eq:m4}`)**:
When `|β_μ| < 1` and `(Y_t)_{t ∈ ℤ}` is stationary with `𝔼[log⁺ |Y_0|] < ∞`, Proposition 2 implies
that any initialized conditional mean recursion `μbar_t = ω_μ + α_μ Y_{t-1} + β_μ μbar_{t-1}`
converges exponentially fast almost surely to the stationary ergodic conditional mean `μ_t`. -/
theorem arma_mean_eas_stability
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : Ω ≃ᵐ Ω} (herg : Ergodic θ μ)
    (ωμ αμ βμ : ℝ) (hβ : |βμ| < 1)
    {Y : ℤ → Ω → ℝ}
    (hY_meas : Measurable (Y (-1)))
    (hY_stat : ∀ t : ℤ, ∀ ω : Ω, Y t ω = Y (-1) (zpowEquiv θ (t + 1) ω))
    (hY_log : Integrable (fun ω ↦ log⁺ |Y (-1) ω|) μ)
    {μbar : ℕ → Ω → ℝ}
    (hμbar_sre : ∀ t : ℕ, ∀ᵐ ω ∂μ,
      μbar (t + 1) ω = armaMeanMap ωμ αμ βμ (Y (t : ℤ) ω) (μbar t ω)) :
    let Φ₀μ : Ω → ℝ → ℝ := fun ω v ↦ armaMeanMap ωμ αμ βμ (Y (-1) ω) v
    TendstoExpAE μ (fun (t : ℕ) (ω : Ω) ↦
      ‖μbar t ω - sreLimit Φ₀μ θ (Set.univ : Set ℝ) 0 (t : ℤ) ω‖) := by
  intro Φ₀μ
  have hΦ₀_maps : ∀ ω, MapsTo (Φ₀μ ω) Set.univ Set.univ := fun _ _ _ ↦ Set.mem_univ _
  have hΦ₀_meas : ∀ x ∈ (Set.univ : Set ℝ), Measurable (fun ω ↦ Φ₀μ ω x) := by
    intro x _
    dsimp [Φ₀μ, armaMeanMap]
    fun_prop
  have hΦ₀_lip : ∀ ω, ∃ K : ℝ≥0, LipschitzOnWith K (Φ₀μ ω) Set.univ := by
    intro ω
    refine ⟨⟨|βμ|, abs_nonneg βμ⟩, LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_⟩
    rw [Real.dist_eq, Real.dist_eq]
    have heq : Φ₀μ ω x - Φ₀μ ω y = βμ * (x - y) := by
      dsimp [Φ₀μ, armaMeanMap]
      ring
    rw [heq, abs_mul]
    rfl
  have hlog_diff : Integrable (fun ω ↦ log⁺ ‖Φ₀μ ω 0 - 0‖) μ := by
    have hle : ∀ ω, log⁺ ‖Φ₀μ ω 0 - 0‖ ≤
        2 * Real.log 2 + log⁺ |ωμ| + (log⁺ |αμ| + log⁺ |Y (-1) ω|) := by
      intro ω
      rw [Real.norm_eq_abs, sub_zero]
      have heq : |Φ₀μ ω 0| = |ωμ + αμ * Y (-1) ω| := by
        dsimp [Φ₀μ, armaMeanMap]
        ring_nf
      rw [heq]
      calc log⁺ |ωμ + αμ * Y (-1) ω|
          ≤ log⁺ (|ωμ| + |αμ * Y (-1) ω|) :=
            Real.posLog_le_posLog (by linarith [abs_nonneg (ωμ + αμ * Y (-1) ω)])
              (abs_add_le _ _)
        _ ≤ 2 * Real.log 2 + log⁺ |ωμ| + log⁺ |αμ * Y (-1) ω| :=
            posLog_add_le_two_mul_log_two (abs_nonneg _) (abs_nonneg _)
        _ ≤ 2 * Real.log 2 + log⁺ |ωμ| + (log⁺ |αμ| + log⁺ |Y (-1) ω|) := by
            rw [abs_mul]
            linarith [Real.posLog_mul (x := |αμ|) (y := |Y (-1) ω|)]
    have h0meas : Measurable (fun ω ↦ Φ₀μ ω 0) := hΦ₀_meas 0 (Set.mem_univ 0)
    refine Integrable.mono'
      (((integrable_const (2 * Real.log 2 + log⁺ |ωμ|)).add
        ((integrable_const (log⁺ |αμ|)).add hY_log)))
      (by fun_prop)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.posLog_nonneg)]
    exact hle ω
  have hlip_const : ∀ ω, lipConstOn Set.univ (Φ₀μ ω) = |βμ| := fun ω ↦
    lipConstOn_add_mul_univ (ωμ + αμ * Y (-1) ω) βμ
  have hlog_lip₀ : Integrable (fun ω ↦ log⁺ (lipConstOn Set.univ (Φ₀μ ω))) μ := by
    simp_rw [hlip_const]
    exact integrable_const (log⁺ |βμ|)
  have hneg : HasNegLogExpectation μ
      (fun ω ↦ lipConstOn Set.univ (iterBackward (fun u ↦ shiftMap Φ₀μ θ u ω) 1 0)) := by
    have heq : (fun ω ↦ lipConstOn Set.univ (iterBackward (fun u ↦ shiftMap Φ₀μ θ u ω) 1 0)) =
        fun _ ↦ |βμ| := by
      ext ω
      rw [iterBackward_one, shiftMap_def, zpowEquiv_zero, MeasurableEquiv.refl_apply, hlip_const]
    rw [heq, hasNegLogExpectation_iff_exists_trunc_lt_zero
      (by fun_prop) (Eventually.of_forall fun _ ↦ abs_nonneg _) (integrable_const _)]
    rcases eq_or_ne |βμ| 0 with h0 | hne
    · refine ⟨1, ?_⟩
      simp only [h0, max_eq_right (Real.exp_nonneg _), Real.log_exp, integral_const,
        probReal_univ, one_smul]
      norm_num
    · have hpos : 0 < |βμ| := lt_of_le_of_ne (abs_nonneg βμ) hne.symm
      obtain ⟨M, hM⟩ := exists_nat_gt (-Real.log |βμ|)
      refine ⟨M, ?_⟩
      have hmax : max |βμ| (Real.exp (-(M : ℝ))) = |βμ| := by
        refine max_eq_left ?_
        have hlt : -(M : ℝ) < Real.log |βμ| := by linarith
        exact (Real.exp_lt_exp.mpr hlt).le.trans_eq (Real.exp_log hpos)
      have hlog_neg : Real.log |βμ| < 0 := (Real.log_neg_iff hpos).mpr hβ
      simp only [hmax, integral_const, probReal_univ, one_smul]
      exact hlog_neg
  have hshift_eq : ∀ t : ℤ, ∀ ω : Ω,
      shiftMap Φ₀μ θ (t + 1) ω = fun v ↦ armaMeanMap ωμ αμ βμ (Y t ω) v := by
    intro t ω
    ext v
    rw [shiftMap_def]
    dsimp [Φ₀μ, armaMeanMap]
    rw [← hY_stat t ω]
  refine proposition_2 herg isComplete_univ hΦ₀_maps hΦ₀_meas hΦ₀_lip (Set.mem_univ 0)
    hlog_diff hlog_lip₀ le_rfl hneg (fun _ ↦ Eventually.of_forall fun _ ↦ Set.mem_univ _) ?_
  intro t
  filter_upwards [hμbar_sre t] with ω hstep
  have h1 : shiftMap Φ₀μ θ ((t : ℤ) + 1) ω = fun v ↦ armaMeanMap ωμ αμ βμ (Y (t : ℤ) ω) v :=
    hshift_eq (t : ℤ) ω
  rw [h1]
  exact hstep

/-- **Conditional variance e.a.s. stability (`note_3.tex`, Section 1, Equations `\eqref{eq:m3}` and
`\eqref{eq:m5}`, lines 100–120)**:
On the complete subspace `Y = [0, ∞) ⊆ ℝ` (`Set.Ici (0 : ℝ)`), when `ω_σ > 0`, `α_σ ≥ 0`,
`0 ≤ β_σ < 1`, `(Y_t)` and `(μ_t)` are stationary with finite `𝔼[log⁺ |Y_0|]` and
`𝔼[log⁺ |μ_0|]`, `𝔼[log⁺ σ_0^2] < ∞`, and the initialized mean `μbar_t` converges to `μ_t` e.a.s.,
Proposition 3 implies that any initialized conditional variance sequence `σbar_t^2 ≥ 0` satisfying
`σbar_t^2 = ω_σ + α_σ (Y_{t-1} - μbar_{t-1})^2 + β_σ σbar_{t-1}^2` converges exponentially fast
almost surely to the stationary ergodic conditional variance `σ_t^2`. -/
theorem arma_garch_condVar_eas_stability
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : Ω ≃ᵐ Ω} (herg : Ergodic θ μ)
    (ωσ ασ βσ : ℝ) (hω : 0 < ωσ) (hα : 0 ≤ ασ) (hβ₀ : 0 ≤ βσ) (hβ₁ : βσ < 1)
    {Y μ_stat : ℤ → Ω → ℝ}
    (hY_meas : Measurable (Y (-1))) (hμ_meas : Measurable (μ_stat (-1)))
    (hY_stat : ∀ t : ℤ, ∀ ω : Ω, Y t ω = Y (-1) (zpowEquiv θ (t + 1) ω))
    (hμ_stat : ∀ t : ℤ, ∀ ω : Ω, μ_stat t ω = μ_stat (-1) (zpowEquiv θ (t + 1) ω))
    (hY_log : Integrable (fun ω ↦ log⁺ |Y (-1) ω|) μ)
    (hμ_log : Integrable (fun ω ↦ log⁺ |μ_stat (-1) ω|) μ)
    {μbar : ℕ → Ω → ℝ}
    (hμ_eas : TendstoExpAE μ (fun (t : ℕ) (ω : Ω) ↦ |μbar t ω - μ_stat (t : ℤ) ω|))
    {σbar2 : ℕ → Ω → ℝ}
    (hσbar2_mem : ∀ t : ℕ, ∀ᵐ ω ∂μ, σbar2 t ω ∈ Set.Ici (0 : ℝ))
    (hσbar2_sre : ∀ t : ℕ, ∀ᵐ ω ∂μ,
      σbar2 (t + 1) ω = armaCondVarMap ωσ ασ βσ (Y (t : ℤ) ω) (μbar t ω) (σbar2 t ω))
    (hσ_log : Integrable
      (fun ω ↦ log⁺ ‖sreLimit (fun ω' v ↦ armaCondVarMap ωσ ασ βσ (Y (-1) ω') (μ_stat (-1) ω') v)
        θ (Set.Ici (0 : ℝ)) 0 0 ω‖) μ) :
    let Φ₀σ : Ω → ℝ → ℝ := fun ω v ↦ armaCondVarMap ωσ ασ βσ (Y (-1) ω) (μ_stat (-1) ω) v
    TendstoExpAE μ (fun (t : ℕ) (ω : Ω) ↦
      ‖σbar2 t ω - sreLimit Φ₀σ θ (Set.Ici (0 : ℝ)) 0 (t : ℤ) ω‖) := by
  intro Φ₀σ
  let Y_set : Set ℝ := Set.Ici (0 : ℝ)
  have hY_complete : IsComplete Y_set := isClosed_Ici.isComplete
  have hy0 : (0 : ℝ) ∈ Y_set := le_rfl
  have hΦ₀_maps : ∀ ω, MapsTo (Φ₀σ ω) Y_set Y_set := fun ω ↦
    armaCondVarMap_mapsTo_Ici hω hα hβ₀ (Y (-1) ω) (μ_stat (-1) ω)
  have hΦ₀_meas : ∀ x ∈ Y_set, Measurable (fun ω ↦ Φ₀σ ω x) := by
    intro x _
    dsimp [Φ₀σ, armaCondVarMap]
    fun_prop
  have hΦ₀_lip : ∀ ω, ∃ K : ℝ≥0, LipschitzOnWith K (Φ₀σ ω) Y_set := by
    intro ω
    refine ⟨⟨βσ, hβ₀⟩, LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_⟩
    rw [Real.dist_eq, Real.dist_eq]
    have heq : Φ₀σ ω x - Φ₀σ ω y = βσ * (x - y) := by
      dsimp [Φ₀σ, armaCondVarMap]
      ring
    rw [heq, abs_mul, abs_of_nonneg hβ₀]
    rfl
  have hdiff_log : Integrable (fun ω ↦ log⁺ |Y (-1) ω - μ_stat (-1) ω|) μ := by
    have hsub_le : ∀ ω, log⁺ |Y (-1) ω - μ_stat (-1) ω| ≤
        2 * Real.log 2 + log⁺ |Y (-1) ω| + log⁺ |μ_stat (-1) ω| := fun ω ↦
      (Real.posLog_le_posLog (by linarith [abs_nonneg (Y (-1) ω - μ_stat (-1) ω)])
        (abs_sub _ _)).trans (posLog_add_le_two_mul_log_two (abs_nonneg _) (abs_nonneg _))
    exact Integrable.mono'
      (((integrable_const (2 * Real.log 2)).add hY_log).add hμ_log)
      (by fun_prop)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg Real.posLog_nonneg]
        exact hsub_le ω)
  have hsq_log : Integrable (fun ω ↦ log⁺ ((Y (-1) ω - μ_stat (-1) ω) ^ 2)) μ := by
    have hsq_eq : ∀ ω, log⁺ ((Y (-1) ω - μ_stat (-1) ω) ^ 2) =
        log⁺ (|Y (-1) ω - μ_stat (-1) ω| * |Y (-1) ω - μ_stat (-1) ω|) := fun ω ↦ by
      rw [sq, ← abs_mul]
      simp [abs_mul]
    simp_rw [hsq_eq]
    exact integrable_posLog_mul
      ((hY_meas.sub hμ_meas).norm).aestronglyMeasurable
      ((hY_meas.sub hμ_meas).norm).aestronglyMeasurable
      hdiff_log hdiff_log
  have hlog_diff : Integrable (fun ω ↦ log⁺ ‖Φ₀σ ω 0 - 0‖) μ := by
    have h0meas : Measurable (fun ω ↦ Φ₀σ ω 0) := hΦ₀_meas 0 hy0
    have hle : ∀ ω, log⁺ ‖Φ₀σ ω 0 - 0‖ ≤
        2 * Real.log 2 + log⁺ ωσ + (log⁺ ασ + log⁺ ((Y (-1) ω - μ_stat (-1) ω) ^ 2)) := by
      intro ω
      have hval : ‖Φ₀σ ω 0 - 0‖ = ωσ + ασ * (Y (-1) ω - μ_stat (-1) ω) ^ 2 := by
        have hpos : 0 ≤ ωσ + ασ * (Y (-1) ω - μ_stat (-1) ω) ^ 2 := by
          have := sq_nonneg (Y (-1) ω - μ_stat (-1) ω)
          nlinarith
        rw [Real.norm_eq_abs, sub_zero]
        have heq : Φ₀σ ω 0 = ωσ + ασ * (Y (-1) ω - μ_stat (-1) ω) ^ 2 := by
          dsimp [Φ₀σ, armaCondVarMap]
          ring
        rw [heq, abs_of_nonneg hpos]
      rw [hval]
      calc log⁺ (ωσ + ασ * (Y (-1) ω - μ_stat (-1) ω) ^ 2)
          ≤ 2 * Real.log 2 + log⁺ ωσ + log⁺ (ασ * (Y (-1) ω - μ_stat (-1) ω) ^ 2) :=
            posLog_add_le_two_mul_log_two hω.le (mul_nonneg hα (sq_nonneg _))
        _ ≤ 2 * Real.log 2 + log⁺ ωσ + (log⁺ ασ + log⁺ ((Y (-1) ω - μ_stat (-1) ω) ^ 2)) := by
            linarith [Real.posLog_mul (x := ασ) (y := (Y (-1) ω - μ_stat (-1) ω) ^ 2)]
    exact Integrable.mono'
      ((integrable_const (2 * Real.log 2 + log⁺ ωσ)).add ((integrable_const (log⁺ ασ)).add hsq_log))
      (by fun_prop)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg Real.posLog_nonneg]
        exact hle ω)
  have hlip_const : ∀ ω, lipConstOn Y_set (Φ₀σ ω) = βσ := fun ω ↦
    lipConstOn_add_mul_Ici (ωσ + ασ * (Y (-1) ω - μ_stat (-1) ω) ^ 2) hβ₀
  have hlog_lip₀ : Integrable (fun ω ↦ log⁺ (lipConstOn Y_set (Φ₀σ ω))) μ := by
    simp_rw [hlip_const]
    exact integrable_const (log⁺ βσ)
  have hneg : HasNegLogExpectation μ (fun ω ↦ lipConstOn Y_set (Φ₀σ ω)) := by
    simp_rw [hlip_const]
    rw [hasNegLogExpectation_iff_exists_trunc_lt_zero
      (by fun_prop) (Eventually.of_forall fun _ ↦ hβ₀) (integrable_const _)]
    rcases eq_or_lt_of_le hβ₀ with rfl | hβ_pos
    · refine ⟨1, ?_⟩
      simp only [max_eq_right (Real.exp_nonneg _), Real.log_exp, integral_const,
        probReal_univ, one_smul]
      norm_num
    · obtain ⟨M, hM⟩ := exists_nat_gt (-Real.log βσ)
      refine ⟨M, ?_⟩
      have hmax : max βσ (Real.exp (-(M : ℝ))) = βσ := by
        refine max_eq_left ?_
        have hlt : -(M : ℝ) < Real.log βσ := by linarith
        exact (Real.exp_lt_exp.mpr hlt).le.trans_eq (Real.exp_log hβ_pos)
      have hlog_neg : Real.log βσ < 0 := (Real.log_neg_iff hβ_pos).mpr hβ₁
      simp only [hmax, integral_const, probReal_univ, one_smul]
      exact hlog_neg
  let Φhat : ℤ → Ω → ℝ → ℝ := fun t ω v ↦
    armaCondVarMap ωσ ασ βσ (Y (t - 1) ω) (μbar (t - 1).natAbs ω) v
  have hΦhat_maps : ∀ t : ℤ, ∀ ω, MapsTo (Φhat t ω) Y_set Y_set := fun t ω ↦
    armaCondVarMap_mapsTo_Ici hω hα hβ₀ (Y (t - 1) ω) (μbar (t - 1).natAbs ω)
  have hΦhat_lip : ∀ t : ℤ, ∀ ω, ∃ K : ℝ≥0, LipschitzOnWith K (Φhat t ω) Y_set := by
    intro t ω
    refine ⟨⟨βσ, hβ₀⟩, LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_⟩
    rw [Real.dist_eq, Real.dist_eq]
    have heq : Φhat t ω x - Φhat t ω y = βσ * (x - y) := by
      dsimp [Φhat, armaCondVarMap]
      ring
    rw [heq, abs_mul, abs_of_nonneg hβ₀]
    rfl
  have hdiff_fn : ∀ t : ℕ, ∀ ω,
      (fun x ↦ Φhat (t : ℤ) ω x - shiftMap Φ₀σ θ (t : ℤ) ω x) =
      fun _ ↦ ασ * ((Y ((t : ℤ) - 1) ω - μbar ((t : ℤ) - 1).natAbs ω) ^ 2 -
        (Y ((t : ℤ) - 1) ω - μ_stat ((t : ℤ) - 1) ω) ^ 2) := by
    intro t ω
    ext v
    rw [shiftMap_def]
    dsimp [Φhat, Φ₀σ, armaCondVarMap]
    have hsub_add : ((t : ℤ) - 1) + 1 = (t : ℤ) := by ring
    rw [hY_stat ((t : ℤ) - 1) ω, hμ_stat ((t : ℤ) - 1) ω, hsub_add]
    ring
  have hpert_lip : TendstoExpAE μ
      (fun (t : ℕ) (ω : Ω) ↦
        lipConstOn Y_set (fun x ↦ Φhat (t : ℤ) ω x - shiftMap Φ₀σ θ (t : ℤ) ω x)) := by
    have heq : (fun (t : ℕ) (ω : Ω) ↦
        lipConstOn Y_set (fun x ↦ Φhat (t : ℤ) ω x - shiftMap Φ₀σ θ (t : ℤ) ω x)) =
        fun _ _ ↦ 0 := by
      ext t ω
      rw [hdiff_fn t ω, lipConstOn_const]
    rw [heq]
    exact tendstoExpAE_zero μ
  have hpert_pt : TendstoExpAE μ
      (fun (t : ℕ) (ω : Ω) ↦ ‖Φhat (t : ℤ) ω 0 - shiftMap Φ₀σ θ (t : ℤ) ω 0‖) := by
    let e : ℤ → Ω → ℝ := fun s ω ↦ |μbar s.natAbs ω - μ_stat s ω|
    have he_prev : TendstoExpAE μ (fun t : ℕ ↦ e ((t : ℤ) - 1)) := by
      obtain ⟨γ, hγ, hae⟩ := hμ_eas
      have hγ_pos : 0 < γ := by linarith
      refine ⟨γ, hγ, ?_⟩
      filter_upwards [hae] with ω hω
      rw [← tendsto_add_atTop_iff_nat 1]
      have hscaled := (tendsto_const_nhds (x := γ)).mul hω
      rw [mul_zero] at hscaled
      refine hscaled.congr fun s ↦ ?_
      have he_eq : e (((s + 1 : ℕ) : ℤ) - 1) ω = |μbar s ω - μ_stat (s : ℤ) ω| := by
        dsimp [e]
        have hsub : (s : ℤ) + 1 - 1 = (s : ℤ) := by ring
        rw [hsub, Int.natAbs_natCast]
      rw [he_eq, pow_succ']
      ring
    have he_prev_sq : TendstoExpAE μ (fun t : ℕ ↦ e ((t : ℤ) - 1) * e ((t : ℤ) - 1)) :=
      he_prev.mul (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _) he_prev
    let Z₀ : Ω → ℝ := fun ω ↦ 2 * |Y (-1) ω - μ_stat (-1) ω|
    let Z_prev : ℕ → Ω → ℝ := fun t ω ↦ 2 * |Y ((t : ℤ) - 1) ω - μ_stat ((t : ℤ) - 1) ω|
    have hZ_prev_eq : ∀ t : ℕ, ∀ ω : Ω, Z_prev t ω = Z₀ ((θ^[t]) ω) := by
      intro t ω
      dsimp [Z_prev, Z₀]
      have h1 : ((t : ℤ) - 1) + 1 = (t : ℤ) := by ring
      rw [hY_stat ((t : ℤ) - 1) ω, hμ_stat ((t : ℤ) - 1) ω, h1, zpowEquiv_natCast_apply]
    have hZ₀_int : Integrable (fun ω ↦ log⁺ (Z₀ ω)) μ := by
      have hle : ∀ ω, log⁺ (Z₀ ω) ≤
          2 * Real.log 2 + log⁺ 2 + log⁺ |Y (-1) ω - μ_stat (-1) ω| := by
        intro ω
        dsimp [Z₀]
        have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        linarith [Real.posLog_mul (x := 2) (y := |Y (-1) ω - μ_stat (-1) ω|)]
      exact Integrable.mono'
        ((integrable_const (2 * Real.log 2 + log⁺ 2)).add hdiff_log)
        (by
          dsimp [Z₀]
          fun_prop)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg Real.posLog_nonneg]
          exact hle ω)
    have hZ_stat : TendstoExpAE μ (fun t : ℕ ↦ e ((t : ℤ) - 1) * Z_prev t) := by
      have hstat0 := tendstoExpAE_mul_of_stationary herg.toMeasurePreserving
        (fun t ω ↦ abs_nonneg _)
        (fun ω ↦ by dsimp [Z₀]; positivity)
        (by dsimp [Z₀]; fun_prop)
        hZ₀_int he_prev
      have hfun_eq : (fun (t : ℕ) (ω : Ω) ↦ e ((t : ℤ) - 1) ω * Z₀ ((θ^[t]) ω)) =
          fun t : ℕ ↦ e ((t : ℤ) - 1) * Z_prev t := by
        ext t ω
        simp [hZ_prev_eq t ω]
      rwa [hfun_eq] at hstat0
    have hsum := (he_prev_sq.add hZ_stat).mul_ae_const (fun _ ↦ ασ)
    refine hsum.mono (Eventually.of_forall fun ω ↦ Eventually.of_forall fun t ↦ ?_)
    refine ⟨norm_nonneg _, ?_⟩
    have hval : Φhat (t : ℤ) ω 0 - shiftMap Φ₀σ θ (t : ℤ) ω 0 =
        ασ * ((Y ((t : ℤ) - 1) ω - μbar ((t : ℤ) - 1).natAbs ω) ^ 2 -
          (Y ((t : ℤ) - 1) ω - μ_stat ((t : ℤ) - 1) ω) ^ 2) :=
      congrFun (hdiff_fn t ω) 0
    rw [hval, Real.norm_eq_abs, abs_mul, abs_of_nonneg hα]
    refine mul_le_mul_of_nonneg_left ?_ hα
    let u : ℝ := μbar ((t : ℤ) - 1).natAbs ω - μ_stat ((t : ℤ) - 1) ω
    let w : ℝ := Y ((t : ℤ) - 1) ω - μ_stat ((t : ℤ) - 1) ω
    have hident : (Y ((t : ℤ) - 1) ω - μbar ((t : ℤ) - 1).natAbs ω) ^ 2 -
        (Y ((t : ℤ) - 1) ω - μ_stat ((t : ℤ) - 1) ω) ^ 2 = u * u - 2 * (u * w) := by
      dsimp [u, w]
      ring
    rw [hident]
    calc |u * u - 2 * (u * w)|
        ≤ |u * u| + |2 * (u * w)| := abs_sub _ _
      _ = |u| * |u| + |u| * (2 * |w|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
          ring
      _ = e ((t : ℤ) - 1) ω * e ((t : ℤ) - 1) ω + e ((t : ℤ) - 1) ω * Z_prev t ω := rfl
  refine proposition_3_of_r_eq_one herg hY_complete hΦ₀_maps hΦ₀_meas hΦ₀_lip
    hΦhat_maps hΦhat_lip hy0 hlog_diff hlog_lip₀ hneg hσ_log hpert_pt hpert_lip hσbar2_mem ?_
  intro t
  filter_upwards [hσbar2_sre t] with ω hstep
  have h1 : Φhat ((t + 1 : ℕ) : ℤ) ω =
      fun v ↦ armaCondVarMap ωσ ασ βσ (Y (t : ℤ) ω) (μbar t ω) v := by
    ext v
    dsimp [Φhat, armaCondVarMap]
    have hsub : (t : ℤ) + 1 - 1 = (t : ℤ) := by ring
    rw [hsub, Int.natAbs_natCast]
  rw [h1]
  exact hstep

end ArmaGarch

/-! ### 2. Joint Intended-Domain Non-Vacuity Witness (`AddCircle 1`, `Y = [0, ∞) ⊆ ℝ`) -/

section NonVacuity

local instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- Irrational circle rotation by `√2` as a measurable equivalence on `AddCircle (1 : ℝ)`. -/
noncomputable def circleRotationEquiv : AddCircle (1 : ℝ) ≃ᵐ AddCircle (1 : ℝ) :=
  MeasurableEquiv.addRight (Real.sqrt 2 : AddCircle (1 : ℝ))

/-- Irrational circle rotation by `√2` is ergodic with respect to the Haar probability measure
`volume` on `AddCircle (1 : ℝ)`. -/
theorem ergodic_circleRotationEquiv :
    Ergodic circleRotationEquiv (volume : Measure (AddCircle (1 : ℝ))) := by
  have ha : Irrational ((Real.sqrt 2 : ℝ) / (1 : ℝ)) := by simpa using irrational_sqrt_two
  have hdense : DenseRange (· • (Real.sqrt 2 : AddCircle (1 : ℝ)) : ℤ → AddCircle (1 : ℝ)) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr ha
  have herg_left : Ergodic ((Real.sqrt 2 : AddCircle (1 : ℝ)) + ·)
      (volume : Measure (AddCircle (1 : ℝ))) :=
    AddCircle.ergodic_add_left.mpr (AddCircle.denseRange_zsmul_iff.mp hdense)
  have heq : (circleRotationEquiv : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) =
      ((Real.sqrt 2 : AddCircle (1 : ℝ)) + ·) := by
    ext ω
    exact add_comm ω _
  rwa [heq]

/-- **Joint intended-domain non-vacuity witness**:
On `Ω = AddCircle (1 : ℝ)` with Haar probability measure `volume`, ergodic rotation
`circleRotationEquiv`, and the proper complete subspace `Y = [0, ∞) ⊆ ℝ`, the non-degenerate
conditional variance SRE `Φ₀(ω)(v) = 1 + 1_{[0, 1/2]}(ω) + (1/2) v` with exponentially decaying
perturbation `Φhat_t(ω)(v) = Φ₀(zpowEquiv θ t ω)(v) + (1/2)^|t|` inhabits all hypotheses of
`proposition_1`, `proposition_2`, and `proposition_3_of_r_eq_one` simultaneously. -/
theorem nonvacuity_arma_garch_condVar :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (θ : Ω ≃ᵐ Ω) (Y : Set ℝ) (y : ℝ)
      (Φ₀ : Ω → ℝ → ℝ) (Φhat : ℤ → Ω → ℝ → ℝ) (Yhat : ℕ → Ω → ℝ),
      Ergodic θ μ ∧
      IsComplete Y ∧
      Y ≠ Set.univ ∧
      y ∈ Y ∧
      (∀ ω, MapsTo (Φ₀ ω) Y Y) ∧
      (∀ x ∈ Y, Measurable (fun ω ↦ Φ₀ ω x)) ∧
      (∀ ω, ∃ K : ℝ≥0, LipschitzOnWith K (Φ₀ ω) Y) ∧
      (∀ t : ℤ, ∀ ω, MapsTo (Φhat t ω) Y Y) ∧
      (∀ t : ℤ, ∀ ω, ∃ K : ℝ≥0, LipschitzOnWith K (Φhat t ω) Y) ∧
      Integrable (fun ω ↦ log⁺ ‖Φ₀ ω y - y‖) μ ∧
      Integrable (fun ω ↦ log⁺ (lipConstOn Y (Φ₀ ω))) μ ∧
      HasNegLogExpectation μ (fun ω ↦ lipConstOn Y (Φ₀ ω)) ∧
      Integrable (fun ω ↦ log⁺ ‖sreLimit Φ₀ θ Y y 0 ω‖) μ ∧
      TendstoExpAE μ (fun (t : ℕ) (ω : Ω) ↦ ‖Φhat (t : ℤ) ω y - shiftMap Φ₀ θ (t : ℤ) ω y‖) ∧
      TendstoExpAE μ (fun (t : ℕ) (ω : Ω) ↦
        lipConstOn Y (fun x ↦ Φhat (t : ℤ) ω x - shiftMap Φ₀ θ (t : ℤ) ω x)) ∧
      (∀ t : ℕ, ∀ᵐ ω ∂μ, Yhat t ω ∈ Y) ∧
      (∀ t : ℕ, ∀ᵐ ω ∂μ, Yhat (t + 1) ω = Φhat ((t + 1 : ℕ) : ℤ) ω (Yhat t ω)) ∧
      TendstoExpAE μ (fun (t : ℕ) (ω : Ω) ↦ ‖Yhat t ω - sreLimit Φ₀ θ Y y (t : ℤ) ω‖) := by
  let Ω := AddCircle (1 : ℝ)
  let μ : Measure Ω := volume
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [AddCircle.measure_univ]; simp⟩
  let θ : Ω ≃ᵐ Ω := circleRotationEquiv
  let Y : Set ℝ := Set.Ici (0 : ℝ)
  have hy0 : (0 : ℝ) ∈ Y := le_rfl
  let S₀ : Set Ω := Metric.closedBall (0 : Ω) (1 / 4 : ℝ)
  have hS₀_meas : MeasurableSet S₀ := Metric.isClosed_closedBall.measurableSet
  let a : Ω → ℝ := fun ω ↦ 1 + S₀.indicator (fun _ ↦ (1 : ℝ)) ω
  have ha_meas : Measurable a :=
    measurable_const.add (measurable_const.indicator hS₀_meas)
  have ha_bounds : ∀ ω, 1 ≤ a ω ∧ a ω ≤ 2 := by
    intro ω
    dsimp [a]
    by_cases hω : ω ∈ S₀
    · simp [hω]
      norm_num
    · simp [hω]
  let Φ₀ : Ω → ℝ → ℝ := fun ω v ↦ a ω + (1 / 2 : ℝ) * v
  let Φhat : ℤ → Ω → ℝ → ℝ := fun t ω v ↦ Φ₀ (zpowEquiv θ t ω) v + (1 / 2 : ℝ) ^ t.natAbs
  let Yhat : ℕ → Ω → ℝ := fun t ω ↦ Nat.rec 0 (fun n prev ↦ Φhat ((n + 1 : ℕ) : ℤ) ω prev) t
  have hY_ne_univ : Y ≠ Set.univ := by
    intro heq
    have hmem : (-1 : ℝ) ∈ Y := by rw [heq]; exact Set.mem_univ _
    simp [Y] at hmem
    norm_num at hmem
  have hΦ₀_maps : ∀ ω, MapsTo (Φ₀ ω) Y Y := by
    intro ω v hv
    simp only [Set.mem_Ici, Y, Φ₀] at hv ⊢
    linarith [(ha_bounds ω).1]
  have hΦ₀_meas : ∀ x ∈ Y, Measurable (fun ω ↦ Φ₀ ω x) := by
    intro x _
    dsimp [Φ₀]
    fun_prop
  have hΦ₀_lip : ∀ ω, ∃ K : ℝ≥0, LipschitzOnWith K (Φ₀ ω) Y := by
    intro ω
    refine ⟨⟨1 / 2, by norm_num⟩, LipschitzOnWith.of_dist_le_mul fun x _ z _ ↦ ?_⟩
    rw [Real.dist_eq, Real.dist_eq]
    have heq : Φ₀ ω x - Φ₀ ω z = (1 / 2 : ℝ) * (x - z) := by dsimp [Φ₀]; ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rfl
  have hΦhat_maps : ∀ t : ℤ, ∀ ω, MapsTo (Φhat t ω) Y Y := by
    intro t ω v hv
    have h1 : Φ₀ (zpowEquiv θ t ω) v ∈ Y := hΦ₀_maps (zpowEquiv θ t ω) hv
    simp only [Set.mem_Ici, Y, Φhat] at h1 ⊢
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ t.natAbs := by positivity
    linarith
  have hΦhat_lip : ∀ t : ℤ, ∀ ω, ∃ K : ℝ≥0, LipschitzOnWith K (Φhat t ω) Y := by
    intro t ω
    refine ⟨⟨1 / 2, by norm_num⟩, LipschitzOnWith.of_dist_le_mul fun x _ z _ ↦ ?_⟩
    rw [Real.dist_eq, Real.dist_eq]
    have heq : Φhat t ω x - Φhat t ω z = (1 / 2 : ℝ) * (x - z) := by dsimp [Φhat, Φ₀]; ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rfl
  have hlog_diff : Integrable (fun ω ↦ log⁺ ‖Φ₀ ω 0 - 0‖) μ := by
    have h0meas : Measurable (fun ω ↦ Φ₀ ω 0) := hΦ₀_meas 0 hy0
    refine Integrable.mono' (integrable_const (log⁺ 2))
      (by fun_prop)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg Real.posLog_nonneg]
    have hnorm : ‖Φ₀ ω 0 - 0‖ = a ω := by
      rw [Real.norm_eq_abs, sub_zero]
      have : Φ₀ ω 0 = a ω := by dsimp [Φ₀]; ring
      rw [this, abs_of_nonneg (by linarith [(ha_bounds ω).1])]
    rw [hnorm]
    exact Real.posLog_le_posLog (by linarith [(ha_bounds ω).1]) (ha_bounds ω).2
  have hlip_const : ∀ ω, lipConstOn Y (Φ₀ ω) = 1 / 2 := fun ω ↦
    lipConstOn_add_mul_Ici (a ω) (by norm_num)
  have hlog_lip₀ : Integrable (fun ω ↦ log⁺ (lipConstOn Y (Φ₀ ω))) μ := by
    simp_rw [hlip_const]
    exact integrable_const (log⁺ (1 / 2 : ℝ))
  have hneg : HasNegLogExpectation μ (fun ω ↦ lipConstOn Y (Φ₀ ω)) := by
    simp_rw [hlip_const]
    rw [hasNegLogExpectation_iff_exists_trunc_lt_zero
      (by fun_prop) (Eventually.of_forall fun _ ↦ by norm_num) (integrable_const _)]
    refine ⟨2, ?_⟩
    have hmax : max (1 / 2 : ℝ) (Real.exp (-(2 : ℕ))) = 1 / 2 := by
      refine max_eq_left ?_
      have hexp1 : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      have hexp2 : (4 : ℝ) < Real.exp 2 := by
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]
          norm_num
        rw [hsq]
        nlinarith
      have hinv : Real.exp (-(2 : ℝ)) < 1 / 2 := by
        rw [Real.exp_neg]
        have hpos : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
        rw [inv_lt_comm₀ hpos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith
      simpa using hinv.le
    have hlog_neg : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    simp only [hmax, integral_const, probReal_univ, one_smul]
    exact hlog_neg
  have hneg1 : HasNegLogExpectation μ
      (fun ω ↦ lipConstOn Y (iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) 1 0)) := by
    have heq : (fun ω ↦ lipConstOn Y (iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) 1 0)) =
        fun ω ↦ lipConstOn Y (Φ₀ ω) := by
      ext ω
      rw [iterBackward_one, shiftMap_def, zpowEquiv_zero, MeasurableEquiv.refl_apply]
    rwa [heq]
  have hlog_Y₀ : Integrable (fun ω ↦ log⁺ ‖sreLimit Φ₀ θ Y 0 0 ω‖) μ := by
    obtain ⟨htend, _, _⟩ := exists_stationary_ergodic_sre_solution ergodic_circleRotationEquiv
      isClosed_Ici.isComplete hΦ₀_maps hΦ₀_meas hΦ₀_lip hy0
      hlog_diff hlog_lip₀ le_rfl hneg1
    have hiter_bound : ∀ n : ℕ, ∀ ω : Ω,
        iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) n 0 0 ≤ 4 := by
      intro n ω
      induction n generalizing ω with
      | zero =>
        rw [iterBackward_zero]
        norm_num
      | succ n ih =>
        rw [iterBackward_succ, Function.comp_apply]
        have hih : iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) n (-1) 0 ≤ 4 := by
          rw [iterBackward_shift Φ₀ θ n (-1) ω]
          exact ih (zpowEquiv θ (-1) ω)
        rw [shiftMap_def, zpowEquiv_zero]
        dsimp [Φ₀]
        have ha2 : a ((MeasurableEquiv.refl Ω) ω) ≤ 2 := (ha_bounds _).2
        linarith
    have hlim_le : ∀ᵐ ω ∂μ, ‖sreLimit Φ₀ θ Y 0 0 ω‖ ≤ 4 := by
      filter_upwards [htend 0] with ω hω
      have hnonneg : 0 ≤ sreLimit Φ₀ θ Y 0 0 ω := sreLimit_mem hy0 0 ω
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      exact le_of_tendsto' hω fun n ↦ hiter_bound n ω
    have hmeas0 : Measurable (sreLimit Φ₀ θ Y 0 0) :=
      measurable_sreLimit isClosed_Ici.isComplete hΦ₀_maps hΦ₀_meas hΦ₀_lip hy0 0
    refine Integrable.mono' (integrable_const (log⁺ 4))
      (by fun_prop)
      ?_
    filter_upwards [hlim_le] with ω hle
    rw [Real.norm_of_nonneg Real.posLog_nonneg]
    exact Real.posLog_le_posLog (by linarith [norm_nonneg (sreLimit Φ₀ θ Y 0 0 ω)]) hle
  have hpert_pt : TendstoExpAE μ
      (fun (t : ℕ) (ω : Ω) ↦ ‖Φhat (t : ℤ) ω 0 - shiftMap Φ₀ θ (t : ℤ) ω 0‖) := by
    refine ⟨3 / 2, by norm_num, Eventually.of_forall fun ω ↦ ?_⟩
    have heq : (fun t : ℕ ↦ (3 / 2 : ℝ) ^ t * ‖Φhat (t : ℤ) ω 0 - shiftMap Φ₀ θ (t : ℤ) ω 0‖) =
        fun t : ℕ ↦ (3 / 4 : ℝ) ^ t := by
      ext t
      have hsub : Φhat (t : ℤ) ω 0 - shiftMap Φ₀ θ (t : ℤ) ω 0 = (1 / 2 : ℝ) ^ t := by
        rw [shiftMap_def]
        dsimp [Φhat]
        simp
      rw [hsub, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_pow]
      congr 1
      norm_num
    rw [heq]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hpert_lip : TendstoExpAE μ
      (fun (t : ℕ) (ω : Ω) ↦
        lipConstOn Y (fun x ↦ Φhat (t : ℤ) ω x - shiftMap Φ₀ θ (t : ℤ) ω x)) := by
    have heq : (fun (t : ℕ) (ω : Ω) ↦
        lipConstOn Y (fun x ↦ Φhat (t : ℤ) ω x - shiftMap Φ₀ θ (t : ℤ) ω x)) =
        fun _ _ ↦ 0 := by
      ext t ω
      have hfn : (fun x ↦ Φhat (t : ℤ) ω x - shiftMap Φ₀ θ (t : ℤ) ω x) =
          fun _ ↦ (1 / 2 : ℝ) ^ (t : ℤ).natAbs := by
        ext x
        rw [shiftMap_def]
        dsimp [Φhat]
        ring
      rw [hfn, lipConstOn_const]
    rw [heq]
    exact tendstoExpAE_zero μ
  have hYhat_mem : ∀ t : ℕ, ∀ᵐ ω ∂μ, Yhat t ω ∈ Y := by
    intro t
    refine Eventually.of_forall fun ω ↦ ?_
    induction t with
    | zero => exact hy0
    | succ t ih => exact hΦhat_maps ((t + 1 : ℕ) : ℤ) ω ih
  have hYhat_sre : ∀ t : ℕ, ∀ᵐ ω ∂μ, Yhat (t + 1) ω = Φhat ((t + 1 : ℕ) : ℤ) ω (Yhat t ω) :=
    fun _ ↦ Eventually.of_forall fun _ ↦ rfl
  refine ⟨Ω, inferInstance, μ, hμ_prob, θ, Y, 0, Φ₀, Φhat, Yhat,
    ergodic_circleRotationEquiv, isClosed_Ici.isComplete, hY_ne_univ, hy0,
    hΦ₀_maps, hΦ₀_meas, hΦ₀_lip, hΦhat_maps, hΦhat_lip,
    hlog_diff, hlog_lip₀, hneg, hlog_Y₀, hpert_pt, hpert_lip, hYhat_mem, hYhat_sre, ?_⟩
  exact proposition_3_of_r_eq_one ergodic_circleRotationEquiv isClosed_Ici.isComplete
    hΦ₀_maps hΦ₀_meas hΦ₀_lip hΦhat_maps hΦhat_lip hy0
    hlog_diff hlog_lip₀ hneg hlog_Y₀ hpert_pt hpert_lip hYhat_mem hYhat_sre

end NonVacuity

/-! ### 3. Compiling Counterexamples for `README.md#formalization-notes` -/

section ErrataCounterexamples

/-- **Counterexample 1 (`note_3.tex`, Section `\ref{sec:proofs}`, Equation `\eqref{eq:C3}`,
lines 198–200 and 215)**:
On the compact subset `Y = [0, 2] ⊆ ℝ` (`y = 2`), define the nonlinear Lipschitz maps
`Φ₀(x) = min 2 (1/2 + 3 x)` and `Φhat_t(x) = max 0 (Φ₀(x) - 2^{-|t|})`. Both maps preserve `Y`
and are `3`-Lipschitz on `Y`. For `t ≥ 2`, `Φhat_t(x) - Φ₀(x) = -2^{-t}` is constant on `Y`, so
`Λ(Φhat_t - Φ₀) = 0` and `|Φhat_t(2) - Φ₀(2)| = 2^{-t} → 0` exponentially fast, yet at `n = 2`
we have `Λ(Φhat_t^{(2)} - Φ₀^{(2)}) ≥ 3` for all `t ≥ 3`, disproving Equation `\eqref{eq:C3}` and
the composition inequality on line 215. -/
theorem counterexample_eq_C3_nonlinear :
    let Y : Set ℝ := Set.Icc (0 : ℝ) 2
    let y : ℝ := 2
    let Φ₀ : ℝ → ℝ := fun x ↦ min 2 (1 / 2 + 3 * x)
    let Φhat : ℤ → ℝ → ℝ := fun t x ↦ max 0 (Φ₀ x - (1 / 2 : ℝ) ^ t.natAbs)
    IsComplete Y ∧
    y ∈ Y ∧
    MapsTo Φ₀ Y Y ∧
    (∀ t : ℤ, MapsTo (Φhat t) Y Y) ∧
    (∃ K : ℝ≥0, LipschitzOnWith K Φ₀ Y) ∧
    (∀ t : ℤ, ∃ K : ℝ≥0, LipschitzOnWith K (Φhat t) Y) ∧
    HasNegLogExpectation (Measure.dirac ())
      (fun _ ↦ lipConstOn Y (iterBackward (fun _ ↦ Φ₀) 2 0)) ∧
    TendstoExpAE (Measure.dirac ()) (fun (t : ℕ) _ ↦ ‖Φhat (t : ℤ) y - Φ₀ y‖) ∧
    TendstoExpAE (Measure.dirac ()) (fun (t : ℕ) _ ↦
      lipConstOn Y (fun x ↦ Φhat (t : ℤ) x - Φ₀ x)) ∧
    (∀ t : ℕ, 3 ≤ t →
      3 ≤ lipConstOn Y (fun x ↦
        iterBackward (fun _ ↦ Φhat (t : ℤ)) 2 (t : ℤ) x -
          iterBackward (fun _ ↦ Φ₀) 2 (t : ℤ) x)) ∧
    ¬ TendstoExpAE (Measure.dirac ()) (fun (t : ℕ) _ ↦
      lipConstOn Y (fun x ↦
        iterBackward (fun _ ↦ Φhat (t : ℤ)) 2 (t : ℤ) x -
          iterBackward (fun _ ↦ Φ₀) 2 (t : ℤ) x)) := by
  intro Y y Φ₀ Φhat
  have hΦ₀_maps : MapsTo Φ₀ Y Y := by
    intro x hx
    simp only [Set.mem_Icc, Y, Φ₀] at hx ⊢
    refine ⟨le_min (by norm_num) (by linarith), min_le_left _ _⟩
  have hΦhat_maps : ∀ t : ℤ, MapsTo (Φhat t) Y Y := by
    intro t x hx
    have h1 := hΦ₀_maps hx
    simp only [Set.mem_Icc, Y, Φhat] at h1 ⊢
    refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ t.natAbs := by positivity
    linarith
  have hΦ₀_lip : ∃ K : ℝ≥0, LipschitzOnWith K Φ₀ Y := by
    refine ⟨3, LipschitzOnWith.of_dist_le_mul fun a _ b _ ↦ ?_⟩
    rw [Real.dist_eq, Real.dist_eq]
    dsimp [Φ₀]
    calc |min 2 (1 / 2 + 3 * a) - min 2 (1 / 2 + 3 * b)|
        ≤ |(1 / 2 + 3 * a) - (1 / 2 + 3 * b)| := abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp)
      _ = 3 * |a - b| := by
          have : (1 / 2 + 3 * a) - (1 / 2 + 3 * b) = 3 * (a - b) := by ring
          rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ = ((3 : ℝ≥0) : ℝ) * |a - b| := by norm_num
  have hΦhat_lip : ∀ t : ℤ, ∃ K : ℝ≥0, LipschitzOnWith K (Φhat t) Y := by
    intro t
    obtain ⟨K, hK⟩ := hΦ₀_lip
    refine ⟨K, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
    rw [Real.dist_eq, Real.dist_eq]
    dsimp [Φhat]
    calc |max 0 (Φ₀ a - (1 / 2 : ℝ) ^ t.natAbs) - max 0 (Φ₀ b - (1 / 2 : ℝ) ^ t.natAbs)|
        ≤ |(Φ₀ a - (1 / 2 : ℝ) ^ t.natAbs) - (Φ₀ b - (1 / 2 : ℝ) ^ t.natAbs)| :=
          abs_max_sub_max_le_max _ _ _ _ |>.trans (by simp)
      _ = |Φ₀ a - Φ₀ b| := by ring_nf
      _ ≤ K * |a - b| := by simpa [Real.dist_eq] using hK.dist_le_mul a ha b hb
  have hneg2 : HasNegLogExpectation (Measure.dirac ())
      (fun _ ↦ lipConstOn Y (iterBackward (fun _ ↦ Φ₀) 2 0)) := by
    have hlip0 : lipConstOn Y (iterBackward (fun _ ↦ Φ₀) 2 0) = 0 := by
      refine le_antisymm ?_ (lipConstOn_nonneg Y _)
      have hK0 : LipschitzOnWith (0 : ℝ≥0) (iterBackward (fun _ ↦ Φ₀) 2 0) Y := by
        refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
        have hconst : ∀ x ∈ Y, iterBackward (fun _ ↦ Φ₀) 2 0 x = 2 := by
          intro x hx
          simp only [Set.mem_Icc, Y] at hx
          rw [iterBackward_succ, iterBackward_one, Function.comp_apply]
          dsimp [Φ₀]
          have h1 : 1 / 2 ≤ min (2 : ℝ) (1 / 2 + 3 * x) := le_min (by norm_num) (by linarith)
          exact min_eq_left (by linarith)
        rw [hconst a ha, hconst b hb, dist_self]
        simp
      simpa using lipConstOn_le_of_lipschitzOnWith hK0
    rw [hlip0, hasNegLogExpectation_iff_exists_trunc_lt_zero
      aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ le_rfl) (integrable_const _)]
    refine ⟨1, ?_⟩
    simp only [max_eq_right (Real.exp_nonneg _), Real.log_exp, integral_const,
      probReal_univ, one_smul]
    norm_num
  have hdiff_ge2 : ∀ t : ℕ, 2 ≤ t → ∀ x ∈ Y, Φhat (t : ℤ) x - Φ₀ x = -((1 / 2 : ℝ) ^ t) := by
    intro t ht x hx
    simp only [Set.mem_Icc, Y] at hx
    have hΦ₀_ge : 1 / 2 ≤ Φ₀ x := by
      dsimp [Φ₀]
      exact le_min (by norm_num) (by linarith)
    have hpow_le : (1 / 2 : ℝ) ^ t ≤ 1 / 4 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) ht).trans (by norm_num)
    dsimp [Φhat]
    rw [max_eq_right (by linarith)]
    ring
  have hpt_eas : TendstoExpAE (Measure.dirac ())
      (fun (t : ℕ) _ ↦ ‖Φhat (t : ℤ) y - Φ₀ y‖) := by
    refine ⟨3 / 2, by norm_num, Eventually.of_forall fun _ ↦ ?_⟩
    rw [← tendsto_add_atTop_iff_nat 2]
    have heq : (fun t : ℕ ↦ (3 / 2 : ℝ) ^ (t + 2) * ‖Φhat ((t + 2 : ℕ) : ℤ) y - Φ₀ y‖) =
        fun t : ℕ ↦ (3 / 4 : ℝ) ^ (t + 2) := by
      ext t
      rw [hdiff_ge2 (t + 2) (by omega) y (by norm_num [Y]), Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (by positivity), ← mul_pow]
      congr 1
      norm_num
    rw [heq]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 2)
  have hlip_eas : TendstoExpAE (Measure.dirac ())
      (fun (t : ℕ) _ ↦ lipConstOn Y (fun x ↦ Φhat (t : ℤ) x - Φ₀ x)) := by
    refine ⟨2, one_lt_two, Eventually.of_forall fun _ ↦ ?_⟩
    rw [← tendsto_add_atTop_iff_nat 2]
    have heq : (fun t : ℕ ↦
        (2 : ℝ) ^ (t + 2) * lipConstOn Y (fun x ↦ Φhat ((t + 2 : ℕ) : ℤ) x - Φ₀ x)) =
        fun _ ↦ 0 := by
      ext t
      have h0 : lipConstOn Y (fun x ↦ Φhat ((t + 2 : ℕ) : ℤ) x - Φ₀ x) = 0 := by
        refine le_antisymm ?_ (lipConstOn_nonneg Y _)
        have hK : LipschitzOnWith (0 : ℝ≥0)
            (fun x ↦ Φhat ((t + 2 : ℕ) : ℤ) x - Φ₀ x) Y := by
          refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
          rw [Real.dist_eq, hdiff_ge2 (t + 2) (by omega) a ha,
            hdiff_ge2 (t + 2) (by omega) b hb]
          simp
        simpa using lipConstOn_le_of_lipschitzOnWith hK
      rw [h0, mul_zero]
    rw [heq]
    exact tendsto_const_nhds
  have hlower : ∀ t : ℕ, 3 ≤ t →
      3 ≤ lipConstOn Y (fun x ↦
        iterBackward (fun _ ↦ Φhat (t : ℤ)) 2 (t : ℤ) x -
          iterBackward (fun _ ↦ Φ₀) 2 (t : ℤ) x) := by
    intro t ht
    let p : ℝ := (1 / 2 : ℝ) ^ t
    have hp_pos : 0 < p := by dsimp [p]; positivity
    have hp_le : p ≤ 1 / 8 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) ht).trans (by norm_num)
    have h0_mem : (0 : ℝ) ∈ Y := by norm_num [Y]
    have hp_mem : p ∈ Y := ⟨hp_pos.le, by linarith⟩
    have hΦ₀_iter0 : iterBackward (fun _ ↦ Φ₀) 2 (t : ℤ) 0 = 2 := by
      rw [iterBackward_succ, iterBackward_one, Function.comp_apply]
      dsimp [Φ₀]
      norm_num
    have hΦ₀_iterp : iterBackward (fun _ ↦ Φ₀) 2 (t : ℤ) p = 2 := by
      rw [iterBackward_succ, iterBackward_one, Function.comp_apply]
      dsimp [Φ₀]
      have h1 : min 2 (1 / 2 + 3 * p) = 1 / 2 + 3 * p := min_eq_right (by linarith)
      rw [h1]
      exact min_eq_left (by linarith)
    have hΦhat_iter0 : iterBackward (fun _ ↦ Φhat (t : ℤ)) 2 (t : ℤ) 0 = 2 - 4 * p := by
      rw [iterBackward_succ, iterBackward_one, Function.comp_apply]
      dsimp [Φhat, Φ₀]
      rw [show (1 / 2 : ℝ) ^ t = p from rfl]
      have h1 : max (0 : ℝ) (min 2 (1 / 2 + 3 * 0) - p) = 1 / 2 - p := by
        rw [show min (2 : ℝ) (1 / 2 + 3 * 0) = 1 / 2 by norm_num]
        exact max_eq_right (by linarith)
      rw [h1]
      have h2_le : 1 / 2 + 3 * (1 / 2 - p) ≤ 2 := by
        have hring : 1 / 2 + 3 * (1 / 2 - p) = 2 - 3 * p := by ring
        linarith
      have h2 : min (2 : ℝ) (1 / 2 + 3 * (1 / 2 - p)) = 2 - 3 * p :=
        (min_eq_right h2_le).trans (by ring)
      rw [h2, max_eq_right (by linarith)]
      ring
    have hΦhat_iterp : iterBackward (fun _ ↦ Φhat (t : ℤ)) 2 (t : ℤ) p = 2 - p := by
      rw [iterBackward_succ, iterBackward_one, Function.comp_apply]
      dsimp [Φhat, Φ₀]
      rw [show (1 / 2 : ℝ) ^ t = p from rfl]
      have h1 : max (0 : ℝ) (min 2 (1 / 2 + 3 * p) - p) = 1 / 2 + 2 * p := by
        rw [show min (2 : ℝ) (1 / 2 + 3 * p) = 1 / 2 + 3 * p from min_eq_right (by linarith)]
        rw [max_eq_right (by linarith)]
        ring
      rw [h1]
      have h2 : min (2 : ℝ) (1 / 2 + 3 * (1 / 2 + 2 * p)) = 2 := min_eq_left (by linarith)
      rw [h2, max_eq_right (by linarith)]
    let diffFn : ℝ → ℝ := fun x ↦
      iterBackward (fun _ ↦ Φhat (t : ℤ)) 2 (t : ℤ) x -
        iterBackward (fun _ ↦ Φ₀) 2 (t : ℤ) x
    have hdiff_lip : ∃ K : ℝ≥0, LipschitzOnWith K diffFn Y :=
      exists_lipschitzOnWith_sub
        (iterBackward_exists_lipschitzOnWith (fun _ ↦ hΦhat_maps (t : ℤ))
          (fun _ ↦ hΦhat_lip (t : ℤ)) 2 (t : ℤ))
        (iterBackward_exists_lipschitzOnWith (fun _ ↦ hΦ₀_maps) (fun _ ↦ hΦ₀_lip) 2 (t : ℤ))
    have hbound := norm_sub_le_lipConstOn_mul hdiff_lip hp_mem h0_mem
    have hvalp : diffFn p = -p := by
      change iterBackward (fun _ ↦ Φhat (t : ℤ)) 2 (t : ℤ) p -
        iterBackward (fun _ ↦ Φ₀) 2 (t : ℤ) p = -p
      rw [hΦhat_iterp, hΦ₀_iterp]
      ring
    have hval0 : diffFn 0 = -(4 * p) := by
      change iterBackward (fun _ ↦ Φhat (t : ℤ)) 2 (t : ℤ) 0 -
        iterBackward (fun _ ↦ Φ₀) 2 (t : ℤ) 0 = -(4 * p)
      rw [hΦhat_iter0, hΦ₀_iter0]
      ring
    rw [hvalp, hval0, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_pos hp_pos] at hbound
    have hnum : |-p - -(4 * p)| = 3 * p := by
      have : -p - -(4 * p) = 3 * p := by ring
      rw [this, abs_of_pos (by linarith)]
    rw [hnum] at hbound
    nlinarith
  have hnot_eas : ¬ TendstoExpAE (Measure.dirac ()) (fun (t : ℕ) _ ↦
      lipConstOn Y (fun x ↦
        iterBackward (fun _ ↦ Φhat (t : ℤ)) 2 (t : ℤ) x -
          iterBackward (fun _ ↦ Φ₀) 2 (t : ℤ) x)) := by
    intro heas
    have hae0 := heas.ae_tendsto_zero
    rw [ae_dirac_iff Subsingleton.measurableSet] at hae0
    have hev := (hae0.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)).and
      (Filter.eventually_ge_atTop 3)
    obtain ⟨t, ht1, ht3⟩ := hev.exists
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (lipConstOn_nonneg Y _)] at ht1
    linarith [hlower t ht3]
  exact ⟨isClosed_Icc.isComplete, by norm_num [Y], hΦ₀_maps, hΦhat_maps, hΦ₀_lip, hΦhat_lip,
    hneg2, hpt_eas, hlip_eas, hlower, hnot_eas⟩

/-- **Counterexample 2 (`note_3.tex`, Section `\ref{sec:proofs}`, lines 251, 289, 309)**:
On the two-point probability space `Ω = Bool` with uniform probability measure `μ` and swap map
`θ = not`, `θ` is ergodic (`Ergodic θ μ`), and for `B = ℝ × ℝ`, `Y = Set.univ`, `r = 2`, and
`Φ₀(true)(u, v) = (2 v, 0)`, `Φ₀(false)(u, v) = (u, 0)`, we have `Φ₀^{(2)}(true) = 0` and
`Λ(Φ₀^{(2)}(false)) = 2`, so `-∞ ≤ 𝔼[log Λ(Φ₀^{(2)})] < 0`. However, `θ^2 = id` is not ergodic,
and for every `ε₁ > 0` the block-subsequence product `∏_{k=1}^t (Λ(Φ_{2k}^{(2)}) + ε₁)` equals
`(2 + ε₁)^t → ∞` on `{false}` of probability `1/2`, so Lemma 3 (`\ref{lem:3}`) does not apply
without ergodicity of `θ^r`. -/
theorem counterexample_block_subsequence_nonergodic :
    let μ : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let θ : Bool ≃ᵐ Bool :=
      { toFun := Bool.not
        invFun := Bool.not
        left_inv := Bool.not_not
        right_inv := Bool.not_not
        measurable_toFun := measurable_of_finite _
        measurable_invFun := measurable_of_finite _ }
    let Φ₀ : Bool → ℝ × ℝ → ℝ × ℝ := fun ω p ↦ if ω then (2 * p.2, 0) else (p.1, 0)
    IsProbabilityMeasure μ ∧
    Ergodic θ μ ∧
    HasNegLogExpectation μ
      (fun ω ↦ lipConstOn (Set.univ : Set (ℝ × ℝ))
        (iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) 2 0)) ∧
    ∀ ε₁ : ℝ, 0 < ε₁ →
      ¬ TendstoExpAE μ (fun (t : ℕ) (ω : Bool) ↦
        ∏ k ∈ Finset.range (t + 1),
          (lipConstOn (Set.univ : Set (ℝ × ℝ))
            (iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) 2 (((k + 1) * 2 : ℕ) : ℤ)) + ε₁)) := by
  intro μ θ Φ₀
  have hμ_true : μ {true} = (1 / 2 : ℝ≥0∞) := by simp [μ]
  have hμ_false : μ {false} = (1 / 2 : ℝ≥0∞) := by simp [μ]
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have huniv : (Set.univ : Set Bool) = {true} ∪ {false} := by ext x; cases x <;> simp
    rw [huniv, measure_union (by simp) (by simp), hμ_true, hμ_false]
    exact ENNReal.add_halves 1
  have hmp : MeasurePreserving θ μ μ := by
    refine ⟨θ.measurable, ?_⟩
    refine Measure.ext_of_singleton fun b ↦ ?_
    rw [MeasurableEquiv.map_apply]
    cases b with
    | true =>
      have hpre : θ ⁻¹' {true} = {false} := by ext x; cases x <;> simp [θ]
      rw [hpre, hμ_false, hμ_true]
    | false =>
      have hpre : θ ⁻¹' {false} = {true} := by ext x; cases x <;> simp [θ]
      rw [hpre, hμ_true, hμ_false]
  have herg : Ergodic θ μ := by
    refine Ergodic.of_preimage_eq hmp fun s _ hs_eq ↦ ?_
    rw [eventuallyEmptyOrUniv_iff']
    by_cases ht : true ∈ s
    · right
      have hf : false ∈ s := by
        have : false ∈ θ ⁻¹' s := by simpa [θ] using ht
        rwa [hs_eq] at this
      have huniv : s = Set.univ := by
        ext x
        cases x <;> simp [ht, hf]
      simp [huniv]
    · left
      have hf : false ∉ s := by
        intro hmem
        have : true ∈ θ ⁻¹' s := by simpa [θ] using hmem
        rw [hs_eq] at this
        exact ht this
      have hemp : s = ∅ := by
        ext x
        cases x <;> simp [ht, hf]
      simp [hemp]
  have hθ_inv : ∀ ω : Bool, zpowEquiv θ (-1) ω = !ω := by
    intro ω
    rw [zpowEquiv_neg_one]
    rfl
  have hθ_sq : ∀ k : ℕ, zpowEquiv θ ((k * 2 : ℕ) : ℤ) = Equiv.refl Bool := by
    intro k
    induction k with
    | zero =>
      ext ω
      simp [zpowEquiv_zero]
    | succ k ih =>
      ext ω
      have h1 : (((k + 1) * 2 : ℕ) : ℤ) = ((k * 2 : ℕ) : ℤ) + 1 + 1 := by
        push_cast
        ring
      rw [h1, zpowEquiv_add, zpowEquiv_add, zpowEquiv_one]
      have hprev : (zpowEquiv θ ((k * 2 : ℕ) : ℤ)) ω = ω :=
        congrFun (congrArg DFunLike.coe ih) ω
      change θ (θ ((zpowEquiv θ ((k * 2 : ℕ) : ℤ)) ω)) = ω
      rw [hprev]
      cases ω <;> rfl
  have hiter_true : lipConstOn (Set.univ : Set (ℝ × ℝ))
      (iterBackward (fun u ↦ shiftMap Φ₀ θ u true) 2 0) = 0 := by
    have hfn : iterBackward (fun u ↦ shiftMap Φ₀ θ u true) 2 0 = fun _ ↦ (0, 0) := by
      funext p
      rw [iterBackward_succ, iterBackward_one, Function.comp_apply, shiftMap_def, shiftMap_def,
        zero_sub, zpowEquiv_zero, hθ_inv]
      simp [Φ₀]
    rw [hfn, lipConstOn_const]
  have hiter_false : lipConstOn (Set.univ : Set (ℝ × ℝ))
      (iterBackward (fun u ↦ shiftMap Φ₀ θ u false) 2 0) = 2 := by
    have hfn : iterBackward (fun u ↦ shiftMap Φ₀ θ u false) 2 0 = fun p ↦ (2 * p.2, 0) := by
      funext p
      rw [iterBackward_succ, iterBackward_one, Function.comp_apply, shiftMap_def, shiftMap_def,
        zero_sub, zpowEquiv_zero, hθ_inv]
      simp [Φ₀]
    rw [hfn]
    have hdist : ∀ a b : ℝ × ℝ,
        dist ((2 * a.2, (0 : ℝ)) : ℝ × ℝ) (2 * b.2, 0) ≤ 2 * dist a b := by
      intro a b
      rw [Prod.dist_eq, Prod.dist_eq]
      have heq : |2 * a.2 - 2 * b.2| = 2 * |a.2 - b.2| := by
        have : 2 * a.2 - 2 * b.2 = 2 * (a.2 - b.2) := by ring
        rw [this, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      simp only [Real.dist_eq, dist_self,
        max_eq_left (mul_nonneg zero_le_two (abs_nonneg (a.2 - b.2))), heq]
      exact mul_le_mul_of_nonneg_left (le_max_right |a.1 - b.1| |a.2 - b.2|) zero_le_two
    refine le_antisymm
      (by simpa using (lipConstOn_le_of_lipschitzOnWith
        (LipschitzOnWith.of_dist_le_mul (K := (2 : ℝ≥0))
          (f := fun (p : ℝ × ℝ) ↦ (2 * p.2, 0)) fun a _ b _ ↦ hdist a b))) ?_
    have hb := norm_sub_le_lipConstOn_mul (f := fun (p : ℝ × ℝ) ↦ (2 * p.2, 0))
      ⟨(2 : ℝ≥0), LipschitzOnWith.of_dist_le_mul fun a _ b _ ↦ hdist a b⟩
      (Set.mem_univ ((0, 1) : ℝ × ℝ)) (Set.mem_univ ((0, 0) : ℝ × ℝ))
    simp only [Prod.norm_def, Real.norm_eq_abs] at hb
    norm_num at hb
    linarith
  have hneg : HasNegLogExpectation μ
      (fun ω ↦ lipConstOn (Set.univ : Set (ℝ × ℝ))
        (iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) 2 0)) := by
    rw [hasNegLogExpectation_iff_exists_trunc_lt_zero
      (Measurable.aestronglyMeasurable (measurable_of_finite _))
      (Eventually.of_forall fun _ ↦ lipConstOn_nonneg _ _)
      Integrable.of_finite]
    refine ⟨2, ?_⟩
    rw [integral_fintype (Integrable.of_finite)]
    simp only [Fintype.sum_bool, smul_eq_mul, hiter_true, hiter_false]
    have hμt : μ.real {true} = 1 / 2 := by
      simp [Measure.real, hμ_true]
    have hμf : μ.real {false} = 1 / 2 := by
      simp [Measure.real, hμ_false]
    rw [hμt, hμf]
    have hmax1 : max (0 : ℝ) (Real.exp (-(2 : ℕ))) = Real.exp (-2) :=
      max_eq_right (Real.exp_nonneg _)
    have hmax2 : max (2 : ℝ) (Real.exp (-(2 : ℕ))) = 2 := by
      refine max_eq_left ?_
      have h1 : Real.exp (-(2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      simpa using h1.trans one_le_two
    rw [hmax1, hmax2, Real.log_exp]
    have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    norm_num
    linarith
  refine ⟨hμ_prob, herg, hneg, fun ε₁ hε₁ heas ↦ ?_⟩
  have hae0 := heas.ae_tendsto_zero
  have hfalse_mem : Tendsto (fun t : ℕ ↦
      ∏ k ∈ Finset.range (t + 1),
        (lipConstOn (Set.univ : Set (ℝ × ℝ))
          (iterBackward (fun u ↦ shiftMap Φ₀ θ u false) 2 (((k + 1) * 2 : ℕ) : ℤ)) + ε₁))
      atTop (𝓝 0) := by
    by_contra hnot
    have hsub : ({false} : Set Bool) ⊆
        {ω : Bool | ¬ Tendsto (fun t : ℕ ↦
          ∏ k ∈ Finset.range (t + 1),
            (lipConstOn (Set.univ : Set (ℝ × ℝ))
              (iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) 2 (((k + 1) * 2 : ℕ) : ℤ)) + ε₁))
          atTop (𝓝 0)} := by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact hnot
    have hnull : μ {false} = 0 := measure_mono_null hsub (ae_iff.mp hae0)
    rw [hμ_false] at hnull
    norm_num at hnull
  have hprod_eq : ∀ t : ℕ,
      (∏ k ∈ Finset.range (t + 1),
        (lipConstOn (Set.univ : Set (ℝ × ℝ))
          (iterBackward (fun u ↦ shiftMap Φ₀ θ u false) 2 (((k + 1) * 2 : ℕ) : ℤ)) + ε₁)) =
      (2 + ε₁) ^ (t + 1) := by
    intro t
    have hterm : ∀ k ∈ Finset.range (t + 1),
        lipConstOn (Set.univ : Set (ℝ × ℝ))
          (iterBackward (fun u ↦ shiftMap Φ₀ θ u false) 2 (((k + 1) * 2 : ℕ) : ℤ)) + ε₁ =
        2 + ε₁ := by
      intro k _
      have hshift := iterBackward_shift Φ₀ θ 2 (((k + 1) * 2 : ℕ) : ℤ) false
      have hθ_app : (zpowEquiv θ (((k + 1) * 2 : ℕ) : ℤ)) false = false :=
        congrFun (congrArg DFunLike.coe (hθ_sq (k + 1))) false
      have heq : iterBackward (fun u ↦ shiftMap Φ₀ θ u false) 2 (((k + 1) * 2 : ℕ) : ℤ) =
          iterBackward (fun u ↦ shiftMap Φ₀ θ u false) 2 0 := by
        rw [hshift, hθ_app]
      rw [heq, hiter_false]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
  simp_rw [hprod_eq] at hfalse_mem
  have hev := hfalse_mem.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
  obtain ⟨t, ht⟩ := hev.exists
  have hge : (1 : ℝ) ≤ (2 + ε₁) ^ (t + 1) :=
    one_le_pow₀ (by linarith)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at ht
  linarith

end ErrataCounterexamples

end Papers.arxiv_2510_05716

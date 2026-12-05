module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Badolle, Arthur Theuer, Zhou Fang,
   Ankit Gupta, Mustafa Khammash, "Interpretable Neural Approximation of Stochastic Reaction
   Dynamics with Guaranteed Reliability", arXiv:2512.06294 (v1),
   https://arxiv.org/abs/2512.06294. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2512_06294.CountingPaths

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Benchmark Stochastic Reaction Networks and Pathwise Training Trajectory Example

Complete specification of the nine benchmark Stochastic Reaction Networks studied numerically in
the paper—both with general rate parameters and specialized to the paper's benchmark parameter
tuples—together with the explicit two-jump pure-degradation trajectory verification of the
pathwise compensated integral identity over `[0.15, 0.4]` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_06294.constitutiveGeneExpression`,
  `constitutiveGeneExpressionBenchmark`: two-species constitutive transcription–translation
  network and its benchmark parameterization.
* `Papers.arxiv_2512_06294.selfRegulatoryGeneExpression`,
  `selfRegulatoryGeneExpressionBenchmark`: single-species autorepressive Hill gene expression
  network and its benchmark parameterization.
* `Papers.arxiv_2512_06294.geneticToggleSwitch`, `geneticToggleSwitchBenchmark`: two-protein
  mutually repressing Hill toggle switch network and its benchmark parameterization.
* `Papers.arxiv_2512_06294.sirNetwork`, `sirNetworkBenchmark`: three-species
  susceptible–infected–recovered epidemiological network with waning immunity and mortality.
* `Papers.arxiv_2512_06294.referenceAntitheticControl`,
  `referenceAntitheticControlBenchmark`, `sensorAntitheticControl`,
  `sensorAntitheticControlBenchmark`: four-species reference-based and sensor-based antithetic
  integral feedback gene expression networks.
* `Papers.arxiv_2512_06294.repressilatorNetwork`, `repressilatorNetworkBenchmark`: six-species
  twelve-reaction cyclic three-gene repressilator network.
* `Papers.arxiv_2512_06294.nonlinearConversionCascade`,
  `nonlinearConversionCascadeBenchmark`, `linearConversionCascadeFeedback`,
  `linearConversionCascadeFeedbackBenchmark`: `N`-species `2N`-reaction nonlinear Hill conversion
  cascade and linear conversion cascade with end-product Hill feedback.
* `Papers.arxiv_2512_06294.unitDegradationNetwork`, `twoJumpInit`, `twoJumpCount`,
  `twoJumpState`, `isReactionTrajectory_twoJump`, `twoJump_countingIntegral_Ioc`,
  `twoJump_driftIntegral_eval`, `twoJump_compensated_eval`, `twoJump_training_identity`:
  concrete two-jump pure-degradation trajectory and exact evaluation on `[0.15, 0.4]`.

## Source correspondence

* `main_out.tex` (`arXiv:2512.06294v1`):
  Lines 736–963 (Examples 2.1–2.9 and stoichiometric display in lines 748–766) and
  Lines 1258–1269 (running example evaluation of equation `eq:fc_int_mean` on `[0.15, 0.4]`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_06294

open MeasureTheory Filter Topology
open scoped BigOperators

/-! ### 1. Benchmark Stochastic Reaction Networks -/

section BenchmarkNetworks

private theorem hillRepress_nonneg {α K : ℝ} (hα : 0 ≤ α) (hK : 0 < K) (m : ℕ) (n : ℝ) :
    0 ≤ α / (K + (m : ℝ) ^ n) :=
  div_nonneg hα (add_pos_of_pos_of_nonneg hK (Real.rpow_nonneg (Nat.cast_nonneg m) n)).le

private theorem hillBasalRepress_nonneg {b α K : ℝ} (hb : 0 ≤ b) (hα : 0 ≤ α) (hK : 0 < K)
    (m : ℕ) (n : ℝ) :
    0 ≤ b + α / (K + (m : ℝ) ^ n) :=
  add_nonneg hb (hillRepress_nonneg hα hK m n)

private theorem hillActivate_nonneg {b α K : ℝ} (hb : 0 ≤ b) (hα : 0 ≤ α) (hK : 0 < K)
    (m : ℕ) (n : ℝ) :
    0 ≤ b + α * (m : ℝ) ^ n / (K + (m : ℝ) ^ n) :=
  add_nonneg hb (div_nonneg (mul_nonneg hα (Real.rpow_nonneg (Nat.cast_nonneg m) n))
    (add_pos_of_pos_of_nonneg hK (Real.rpow_nonneg (Nat.cast_nonneg m) n)).le)

/-- Constitutive gene expression network (`N = 2` species `R, P`; `M = 4` reactions `∅ → R`,
`R → R + P`, `R → ∅`, `P → ∅`) with linear mass-action propensities. -/
def constitutiveGeneExpression (κ_r κ_p γ_r γ_p : ℝ)
    (hκ_r : 0 ≤ κ_r) (hκ_p : 0 ≤ κ_p) (hγ_r : 0 ≤ γ_r) (hγ_p : 0 ≤ γ_p) :
    StochasticReactionNetwork 2 4 where
  reactant := ![![0, 0], ![1, 0], ![1, 0], ![0, 1]]
  product := ![![1, 0], ![1, 1], ![0, 0], ![0, 0]]
  propensity k x := ![κ_r, κ_p * (x 0 : ℝ), γ_r * (x 0 : ℝ), γ_p * (x 1 : ℝ)] k
  propensity_nonneg k x := by
    fin_cases k
    · exact hκ_r
    · exact mul_nonneg hκ_p (Nat.cast_nonneg _)
    · exact mul_nonneg hγ_r (Nat.cast_nonneg _)
    · exact mul_nonneg hγ_p (Nat.cast_nonneg _)
  propensity_eq_zero_of_neg k x i hneg := by
    fin_cases k <;> fin_cases i
    · exfalso; norm_num at hneg; omega
    · exfalso; norm_num at hneg; omega
    · exfalso; norm_num at hneg; omega
    · exfalso; norm_num at hneg; omega
    · have hx : x 0 = 0 := by norm_num at hneg; omega
      simp [hx]
    · exfalso; norm_num at hneg; omega
    · exfalso; norm_num at hneg; omega
    · have hx : x 1 = 0 := by norm_num at hneg; omega
      simp [hx]

/-- Benchmark parameterization of `constitutiveGeneExpression` with `κ_r = 10`, `κ_p = 2`,
`γ_r = 1`, and `γ_p = 0.5`. -/
def constitutiveGeneExpressionBenchmark : StochasticReactionNetwork 2 4 :=
  constitutiveGeneExpression 10 2 1 0.5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- First stoichiometric vector `ζ_0 = [1, 0]ᵀ = [1, 0]ᵀ - [0, 0]ᵀ` of
`constitutiveGeneExpression`. -/
@[simp]
theorem constitutiveGeneExpression_stoich_zero (κ_r κ_p γ_r γ_p : ℝ)
    (hκ_r : 0 ≤ κ_r) (hκ_p : 0 ≤ κ_p) (hγ_r : 0 ≤ γ_r) (hγ_p : 0 ≤ γ_p) :
    (constitutiveGeneExpression κ_r κ_p γ_r γ_p hκ_r hκ_p hγ_r hγ_p).stoich 0 = ![1, 0] := by
  ext i; fin_cases i <;> simp [constitutiveGeneExpression]

/-- Second stoichiometric vector `ζ_1 = [0, 1]ᵀ = [1, 1]ᵀ - [1, 0]ᵀ` of
`constitutiveGeneExpression`. -/
@[simp]
theorem constitutiveGeneExpression_stoich_one (κ_r κ_p γ_r γ_p : ℝ)
    (hκ_r : 0 ≤ κ_r) (hκ_p : 0 ≤ κ_p) (hγ_r : 0 ≤ γ_r) (hγ_p : 0 ≤ γ_p) :
    (constitutiveGeneExpression κ_r κ_p γ_r γ_p hκ_r hκ_p hγ_r hγ_p).stoich 1 = ![0, 1] := by
  ext i; fin_cases i <;> simp [constitutiveGeneExpression]

/-- Complete stoichiometric decomposition of `constitutiveGeneExpression`. -/
theorem constitutiveGeneExpression_stoich_decomp (κ_r κ_p γ_r γ_p : ℝ)
    (hκ_r : 0 ≤ κ_r) (hκ_p : 0 ≤ κ_p) (hγ_r : 0 ≤ γ_r) (hγ_p : 0 ≤ γ_p) :
    let net := constitutiveGeneExpression κ_r κ_p γ_r γ_p hκ_r hκ_p hγ_r hγ_p
    net.product 0 = ![1, 0] ∧ net.reactant 0 = ![0, 0] ∧ net.stoich 0 = ![1, 0] ∧
      net.product 1 = ![1, 1] ∧ net.reactant 1 = ![1, 0] ∧ net.stoich 1 = ![0, 1] ∧
      net.stoich 2 = ![-1, 0] ∧ net.stoich 3 = ![0, -1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [constitutiveGeneExpression]

/-- Self-regulatory gene expression network (`N = 1` protein species `P`; `M = 2` reactions
`∅ → P` and `P → ∅`) with repressing Hill production `α / (K + x_0^n)` and linear degradation
`γ x_0`. -/
noncomputable def selfRegulatoryGeneExpression (α K n γ : ℝ)
    (hα : 0 ≤ α) (hK : 0 < K) (hγ : 0 ≤ γ) :
    StochasticReactionNetwork 1 2 where
  reactant := ![![0], ![1]]
  product := ![![1], ![0]]
  propensity k x := ![α / (K + (x 0 : ℝ) ^ n), γ * (x 0 : ℝ)] k
  propensity_nonneg k x := by
    fin_cases k
    · exact hillRepress_nonneg hα hK (x 0) n
    · exact mul_nonneg hγ (Nat.cast_nonneg _)
  propensity_eq_zero_of_neg k x i hneg := by
    fin_cases k <;> fin_cases i
    · exfalso; norm_num at hneg; omega
    · have hx : x 0 = 0 := by norm_num at hneg; omega
      simp [hx]

/-- Benchmark parameterization of `selfRegulatoryGeneExpression` with `α = 10`, `K = 10`,
`n = 0.5`, and `γ = 0.05`. -/
noncomputable def selfRegulatoryGeneExpressionBenchmark : StochasticReactionNetwork 1 2 :=
  selfRegulatoryGeneExpression 10 10 0.5 0.05 (by norm_num) (by norm_num) (by norm_num)

/-- Stoichiometric vectors `ζ_0 = [1]` and `ζ_1 = [-1]` and propensities of
`selfRegulatoryGeneExpression`. -/
theorem selfRegulatoryGeneExpression_stoich (α K n γ : ℝ)
    (hα : 0 ≤ α) (hK : 0 < K) (hγ : 0 ≤ γ) :
    let net := selfRegulatoryGeneExpression α K n γ hα hK hγ
    net.stoich 0 = ![1] ∧ net.stoich 1 = ![-1] ∧
      (∀ x, net.propensity 0 x = α / (K + (x 0 : ℝ) ^ n)) ∧
      (∀ x, net.propensity 1 x = γ * (x 0 : ℝ)) := by
  refine ⟨?_, ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩ <;> ext i <;> fin_cases i <;>
    simp [selfRegulatoryGeneExpression]

/-- Genetic toggle switch network (`N = 2` proteins `P_1, P_2`; `M = 4` reactions `∅ → P_1`,
`∅ → P_2`, `P_1 → ∅`, `P_2 → ∅`) with mutually repressing Hill production propensities. -/
noncomputable def geneticToggleSwitch (b₁ b₂ α₁ α₂ K₁ K₂ n₁ n₂ γ₁ γ₂ : ℝ)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) :
    StochasticReactionNetwork 2 4 where
  reactant := ![![0, 0], ![0, 0], ![1, 0], ![0, 1]]
  product := ![![1, 0], ![0, 1], ![0, 0], ![0, 0]]
  propensity k x :=
    ![b₁ + α₁ / (K₁ + (x 1 : ℝ) ^ n₁), b₂ + α₂ / (K₂ + (x 0 : ℝ) ^ n₂),
      γ₁ * (x 0 : ℝ), γ₂ * (x 1 : ℝ)] k
  propensity_nonneg k x := by
    fin_cases k
    · exact hillBasalRepress_nonneg hb₁ hα₁ hK₁ (x 1) n₁
    · exact hillBasalRepress_nonneg hb₂ hα₂ hK₂ (x 0) n₂
    · exact mul_nonneg hγ₁ (Nat.cast_nonneg _)
    · exact mul_nonneg hγ₂ (Nat.cast_nonneg _)
  propensity_eq_zero_of_neg k x i hneg := by
    fin_cases k <;> fin_cases i
    · exfalso; norm_num at hneg; omega
    · exfalso; norm_num at hneg; omega
    · exfalso; norm_num at hneg; omega
    · exfalso; norm_num at hneg; omega
    · have hx : x 0 = 0 := by norm_num at hneg; omega
      simp [hx]
    · exfalso; norm_num at hneg; omega
    · exfalso; norm_num at hneg; omega
    · have hx : x 1 = 0 := by norm_num at hneg; omega
      simp [hx]

/-- Benchmark parameterization of `geneticToggleSwitch` with `b₁ = b₂ = 1`, `α₁ = 50`, `α₂ = 16`,
`K₁ = K₂ = 1`, `n₁ = 2.5`, `n₂ = 1`, and `γ₁ = γ₂ = 1`. -/
noncomputable def geneticToggleSwitchBenchmark : StochasticReactionNetwork 2 4 :=
  geneticToggleSwitch 1 1 50 16 1 1 2.5 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Stoichiometric vectors of `geneticToggleSwitch`. -/
theorem geneticToggleSwitch_stoich (b₁ b₂ α₁ α₂ K₁ K₂ n₁ n₂ γ₁ γ₂ : ℝ)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) :
    let net := geneticToggleSwitch b₁ b₂ α₁ α₂ K₁ K₂ n₁ n₂ γ₁ γ₂
      hb₁ hb₂ hα₁ hα₂ hK₁ hK₂ hγ₁ hγ₂
    net.stoich 0 = ![1, 0] ∧ net.stoich 1 = ![0, 1] ∧
      net.stoich 2 = ![-1, 0] ∧ net.stoich 3 = ![0, -1] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [geneticToggleSwitch]

/-- Susceptible–infected–recovered epidemiological network (`N = 3` species `S, I, R`; `M = 6`
reactions `S + I → 2I`, `I → R`, `R → S`, `S → ∅`, `I → ∅`, `R → ∅`) with mass-action
kinetics. -/
def sirNetwork (β γ μ δ_S δ_I δ_R : ℝ)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ)
    (hδ_S : 0 ≤ δ_S) (hδ_I : 0 ≤ δ_I) (hδ_R : 0 ≤ δ_R) :
    StochasticReactionNetwork 3 6 where
  reactant := ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  product := ![![0, 2, 0], ![0, 0, 1], ![1, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]
  propensity k x :=
    ![β * (x 0 : ℝ) * (x 1 : ℝ), γ * (x 1 : ℝ), μ * (x 2 : ℝ),
      δ_S * (x 0 : ℝ), δ_I * (x 1 : ℝ), δ_R * (x 2 : ℝ)] k
  propensity_nonneg k x := by
    fin_cases k
    · exact mul_nonneg (mul_nonneg hβ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    · exact mul_nonneg hγ (Nat.cast_nonneg _)
    · exact mul_nonneg hμ (Nat.cast_nonneg _)
    · exact mul_nonneg hδ_S (Nat.cast_nonneg _)
    · exact mul_nonneg hδ_I (Nat.cast_nonneg _)
    · exact mul_nonneg hδ_R (Nat.cast_nonneg _)
  propensity_eq_zero_of_neg k x i hneg := by
    fin_cases k <;> fin_cases i
    · have hx : x 0 = 0 := by norm_num at hneg; omega
      simp [hx]
    · exfalso; norm_num at hneg; omega
    · exfalso; norm_num at hneg; omega
    · exfalso; norm_num at hneg; omega
    · have hx : x 1 = 0 := by norm_num at hneg; omega
      simp [hx]
    · exfalso; norm_num at hneg; omega
    · exfalso; norm_num at hneg; omega
    · exfalso; norm_num at hneg; omega
    · have hx : x 2 = 0 := by norm_num at hneg; omega
      simp [hx]
    · have hx : x 0 = 0 := by norm_num at hneg; omega
      simp [hx]
    · exfalso; norm_num at hneg; omega
    · exfalso; norm_num at hneg; omega
    · exfalso; norm_num at hneg; omega
    · have hx : x 1 = 0 := by norm_num at hneg; omega
      simp [hx]
    · exfalso; norm_num at hneg; omega
    · exfalso; norm_num at hneg; omega
    · exfalso; norm_num at hneg; omega
    · have hx : x 2 = 0 := by norm_num at hneg; omega
      simp [hx]

/-- Benchmark parameterization of `sirNetwork` with `β = 0.0036`, `γ = 0.02`, `μ = 0.007`,
`δ_S = 0.002`, `δ_I = 0.05`, and `δ_R = 0.002`. -/
def sirNetworkBenchmark : StochasticReactionNetwork 3 6 :=
  sirNetwork 0.0036 0.02 0.007 0.002 0.05 0.002
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Stoichiometric vectors of `sirNetwork`. -/
theorem sirNetwork_stoich (β γ μ δ_S δ_I δ_R : ℝ)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ)
    (hδ_S : 0 ≤ δ_S) (hδ_I : 0 ≤ δ_I) (hδ_R : 0 ≤ δ_R) :
    let net := sirNetwork β γ μ δ_S δ_I δ_R hβ hγ hμ hδ_S hδ_I hδ_R
    net.stoich 0 = ![-1, 1, 0] ∧ net.stoich 1 = ![0, -1, 1] ∧
      net.stoich 2 = ![1, 0, -1] ∧ net.stoich 3 = ![-1, 0, 0] ∧
      net.stoich 4 = ![0, -1, 0] ∧ net.stoich 5 = ![0, 0, -1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [sirNetwork]

/-- Reference-based antithetic integral control of gene expression network (`N = 4` species
`R, P, Z_1, Z_2`; `M = 7` reactions `Z_1 → Z_1 + R`, `R → R + P`, `R → ∅`, `P → ∅`,
`P → P + Z_2`, `Z_1 + Z_2 → ∅`, `∅ → Z_1`) with mass-action kinetics. -/
def referenceAntitheticControl (κ_r κ_p γ_r γ_p θ η μ : ℝ)
    (hκ_r : 0 ≤ κ_r) (hκ_p : 0 ≤ κ_p) (hγ_r : 0 ≤ γ_r) (hγ_p : 0 ≤ γ_p)
    (hθ : 0 ≤ θ) (hη : 0 ≤ η) (hμ : 0 ≤ μ) :
    StochasticReactionNetwork 4 7 where
  reactant :=
    ![![0, 0, 1, 0], ![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0],
      ![0, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, 0]]
  product :=
    ![![1, 0, 1, 0], ![1, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
      ![0, 1, 0, 1], ![0, 0, 0, 0], ![0, 0, 1, 0]]
  propensity k x :=
    ![κ_r * (x 2 : ℝ), κ_p * (x 0 : ℝ), γ_r * (x 0 : ℝ), γ_p * (x 1 : ℝ),
      θ * (x 1 : ℝ), η * (x 2 : ℝ) * (x 3 : ℝ), μ] k
  propensity_nonneg k x := by
    fin_cases k
    · exact mul_nonneg hκ_r (Nat.cast_nonneg _)
    · exact mul_nonneg hκ_p (Nat.cast_nonneg _)
    · exact mul_nonneg hγ_r (Nat.cast_nonneg _)
    · exact mul_nonneg hγ_p (Nat.cast_nonneg _)
    · exact mul_nonneg hθ (Nat.cast_nonneg _)
    · exact mul_nonneg (mul_nonneg hη (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    · exact hμ
  propensity_eq_zero_of_neg k x i hneg := by
    fin_cases k <;> fin_cases i <;>
      first
      | (exfalso; norm_num at hneg; omega)
      | (have hx : x 0 = 0 := by norm_num at hneg; omega
         simp [hx])
      | (have hx : x 1 = 0 := by norm_num at hneg; omega
         simp [hx])
      | (have hx : x 2 = 0 := by norm_num at hneg; omega
         simp [hx])
      | (have hx : x 3 = 0 := by norm_num at hneg; omega
         simp [hx])

/-- Benchmark parameterization of `referenceAntitheticControl` with `κ_r = 5`, `κ_p = 2`,
`γ_r = 5`, `γ_p = 0.5`, `θ = 1`, `η = 100`, and `μ = 10`. -/
def referenceAntitheticControlBenchmark : StochasticReactionNetwork 4 7 :=
  referenceAntitheticControl 5 2 5 0.5 1 100 10
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Complete stoichiometric table of `referenceAntitheticControl`. -/
theorem referenceAntitheticControl_stoich (κ_r κ_p γ_r γ_p θ η μ : ℝ)
    (hκ_r : 0 ≤ κ_r) (hκ_p : 0 ≤ κ_p) (hγ_r : 0 ≤ γ_r) (hγ_p : 0 ≤ γ_p)
    (hθ : 0 ≤ θ) (hη : 0 ≤ η) (hμ : 0 ≤ μ) :
    let net := referenceAntitheticControl κ_r κ_p γ_r γ_p θ η μ hκ_r hκ_p hγ_r hγ_p hθ hη hμ
    net.stoich 0 = ![1, 0, 0, 0] ∧ net.stoich 1 = ![0, 1, 0, 0] ∧
      net.stoich 2 = ![-1, 0, 0, 0] ∧ net.stoich 3 = ![0, -1, 0, 0] ∧
      net.stoich 4 = ![0, 0, 0, 1] ∧ net.stoich 5 = ![0, 0, -1, -1] ∧
      net.stoich 6 = ![0, 0, 1, 0] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [referenceAntitheticControl]

/-- Sensor-based antithetic integral control of gene expression network (`N = 4` species
`R, P, Z_1, Z_2`; `M = 7` reactions `∅ → R`, `R → R + P`, `R → ∅`, `P → ∅`, `P → P + Z_2`,
`Z_1 + Z_2 → ∅`, `∅ → Z_1`) where `Z_2` represses mRNA transcription via `b + α / (K + x_3^n)`. -/
noncomputable def sensorAntitheticControl (b α K n κ_p γ_r γ_p θ η μ : ℝ)
    (hb : 0 ≤ b) (hα : 0 ≤ α) (hK : 0 < K)
    (hκ_p : 0 ≤ κ_p) (hγ_r : 0 ≤ γ_r) (hγ_p : 0 ≤ γ_p)
    (hθ : 0 ≤ θ) (hη : 0 ≤ η) (hμ : 0 ≤ μ) :
    StochasticReactionNetwork 4 7 where
  reactant :=
    ![![0, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0],
      ![0, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, 0]]
  product :=
    ![![1, 0, 0, 0], ![1, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
      ![0, 1, 0, 1], ![0, 0, 0, 0], ![0, 0, 1, 0]]
  propensity k x :=
    ![b + α / (K + (x 3 : ℝ) ^ n), κ_p * (x 0 : ℝ), γ_r * (x 0 : ℝ), γ_p * (x 1 : ℝ),
      θ * (x 1 : ℝ), η * (x 2 : ℝ) * (x 3 : ℝ), μ] k
  propensity_nonneg k x := by
    fin_cases k
    · exact hillBasalRepress_nonneg hb hα hK (x 3) n
    · exact mul_nonneg hκ_p (Nat.cast_nonneg _)
    · exact mul_nonneg hγ_r (Nat.cast_nonneg _)
    · exact mul_nonneg hγ_p (Nat.cast_nonneg _)
    · exact mul_nonneg hθ (Nat.cast_nonneg _)
    · exact mul_nonneg (mul_nonneg hη (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    · exact hμ
  propensity_eq_zero_of_neg k x i hneg := by
    fin_cases k <;> fin_cases i <;>
      first
      | (exfalso; norm_num at hneg; omega)
      | (have hx : x 0 = 0 := by norm_num at hneg; omega
         simp [hx])
      | (have hx : x 1 = 0 := by norm_num at hneg; omega
         simp [hx])
      | (have hx : x 2 = 0 := by norm_num at hneg; omega
         simp [hx])
      | (have hx : x 3 = 0 := by norm_num at hneg; omega
         simp [hx])

/-- Benchmark parameterization of `sensorAntitheticControl` with `b = 10`, `α = 5`, `K = 0.5`,
`n = 1`, `κ_p = 2`, `γ_r = 5`, `γ_p = 0.5`, `θ = 1`, `η = 100`, and `μ = 10`. -/
noncomputable def sensorAntitheticControlBenchmark : StochasticReactionNetwork 4 7 :=
  sensorAntitheticControl 10 5 0.5 1 2 5 0.5 1 100 10
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Repressed transcription propensity and complete stoichiometric table of
`sensorAntitheticControl`. -/
theorem sensorAntitheticControl_stoich (b α K n κ_p γ_r γ_p θ η μ : ℝ)
    (hb : 0 ≤ b) (hα : 0 ≤ α) (hK : 0 < K)
    (hκ_p : 0 ≤ κ_p) (hγ_r : 0 ≤ γ_r) (hγ_p : 0 ≤ γ_p)
    (hθ : 0 ≤ θ) (hη : 0 ≤ η) (hμ : 0 ≤ μ) :
    let net := sensorAntitheticControl b α K n κ_p γ_r γ_p θ η μ
      hb hα hK hκ_p hγ_r hγ_p hθ hη hμ
    (∀ x, net.propensity 0 x = b + α / (K + (x 3 : ℝ) ^ n)) ∧
      net.stoich 0 = ![1, 0, 0, 0] ∧ net.stoich 1 = ![0, 1, 0, 0] ∧
      net.stoich 2 = ![-1, 0, 0, 0] ∧ net.stoich 3 = ![0, -1, 0, 0] ∧
      net.stoich 4 = ![0, 0, 0, 1] ∧ net.stoich 5 = ![0, 0, -1, -1] ∧
      net.stoich 6 = ![0, 0, 1, 0] := by
  refine ⟨fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [sensorAntitheticControl]

/-- Three-gene repressilator network (`N = 6` species `R_1, R_2, R_3, P_1, P_2, P_3` indexed
`0..5`; `M = 12` reactions) with cyclic Hill transcriptional repression (`P_3` represses `R_1`,
`P_1` represses `R_2`, `P_2` represses `R_3`), linear translation, and linear mRNA/protein
degradation. -/
noncomputable def repressilatorNetwork (β α K n κ_p γ_r γ_p : Fin 3 → ℝ)
    (hβ : ∀ j, 0 ≤ β j) (hα : ∀ j, 0 ≤ α j) (hK : ∀ j, 0 < K j)
    (hκ_p : ∀ j, 0 ≤ κ_p j) (hγ_r : ∀ j, 0 ≤ γ_r j) (hγ_p : ∀ j, 0 ≤ γ_p j) :
    StochasticReactionNetwork 6 12 where
  reactant k i :=
    if k.val < 3 then 0
    else if k.val < 6 then if i.val = k.val - 3 then 1 else 0
    else if i.val = k.val - 6 then 1 else 0
  product k i :=
    if k.val < 3 then if i.val = k.val then 1 else 0
    else if k.val < 6 then if i.val = k.val - 3 ∨ i.val = k.val then 1 else 0
    else 0
  propensity k x :=
    ![β 0 + α 0 / (K 0 + (x 5 : ℝ) ^ (n 0)),
      β 1 + α 1 / (K 1 + (x 3 : ℝ) ^ (n 1)),
      β 2 + α 2 / (K 2 + (x 4 : ℝ) ^ (n 2)),
      κ_p 0 * (x 0 : ℝ), κ_p 1 * (x 1 : ℝ), κ_p 2 * (x 2 : ℝ),
      γ_r 0 * (x 0 : ℝ), γ_r 1 * (x 1 : ℝ), γ_r 2 * (x 2 : ℝ),
      γ_p 0 * (x 3 : ℝ), γ_p 1 * (x 4 : ℝ), γ_p 2 * (x 5 : ℝ)] k
  propensity_nonneg k x := by
    fin_cases k
    · exact hillBasalRepress_nonneg (hβ 0) (hα 0) (hK 0) (x 5) (n 0)
    · exact hillBasalRepress_nonneg (hβ 1) (hα 1) (hK 1) (x 3) (n 1)
    · exact hillBasalRepress_nonneg (hβ 2) (hα 2) (hK 2) (x 4) (n 2)
    · exact mul_nonneg (hκ_p 0) (Nat.cast_nonneg _)
    · exact mul_nonneg (hκ_p 1) (Nat.cast_nonneg _)
    · exact mul_nonneg (hκ_p 2) (Nat.cast_nonneg _)
    · exact mul_nonneg (hγ_r 0) (Nat.cast_nonneg _)
    · exact mul_nonneg (hγ_r 1) (Nat.cast_nonneg _)
    · exact mul_nonneg (hγ_r 2) (Nat.cast_nonneg _)
    · exact mul_nonneg (hγ_p 0) (Nat.cast_nonneg _)
    · exact mul_nonneg (hγ_p 1) (Nat.cast_nonneg _)
    · exact mul_nonneg (hγ_p 2) (Nat.cast_nonneg _)
  propensity_eq_zero_of_neg k x i hneg := by
    by_cases hk6 : k.val < 6
    · exfalso
      split_ifs at hneg <;> omega
    · have hk3 : ¬ k.val < 3 := by omega
      simp only [hk3, hk6, ↓reduceIte, Nat.cast_zero, zero_sub] at hneg
      by_cases hi : i.val = k.val - 6
      · simp only [hi, ↓reduceIte, Nat.cast_one] at hneg
        have hx0 : x i = 0 := by omega
        fin_cases k
        · exfalso; exact hk6 (by decide)
        · exfalso; exact hk6 (by decide)
        · exfalso; exact hk6 (by decide)
        · exfalso; exact hk6 (by decide)
        · exfalso; exact hk6 (by decide)
        · exfalso; exact hk6 (by decide)
        · have hi' : i = 0 := Fin.ext hi; subst hi'; simp [hx0]
        · have hi' : i = 1 := Fin.ext hi; subst hi'; simp [hx0]
        · have hi' : i = 2 := Fin.ext hi; subst hi'; simp [hx0]
        · have hi' : i = 3 := Fin.ext hi; subst hi'; simp [hx0]
        · have hi' : i = 4 := Fin.ext hi; subst hi'; simp [hx0]
        · have hi' : i = 5 := Fin.ext hi; subst hi'; simp [hx0]
      · simp only [hi, ↓reduceIte, Nat.cast_zero, neg_zero] at hneg
        omega

/-- Benchmark parameterization of `repressilatorNetwork` with `β_j = 1`, `α_j = 10`, `K_j = 1`,
`n_j = 1`, `κ_{p,j} = 2`, `γ_{r,j} = 1`, and `γ_{p,j} = 0.1` for `j ∈ {0, 1, 2}`. -/
noncomputable def repressilatorNetworkBenchmark : StochasticReactionNetwork 6 12 :=
  repressilatorNetwork (fun _ ↦ 1) (fun _ ↦ 10) (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ 0.1)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)

/-- Cyclic Hill transcription propensities and block stoichiometric vectors of
`repressilatorNetwork`. -/
theorem repressilatorNetwork_stoich_and_transcription (β α K n κ_p γ_r γ_p : Fin 3 → ℝ)
    (hβ : ∀ j, 0 ≤ β j) (hα : ∀ j, 0 ≤ α j) (hK : ∀ j, 0 < K j)
    (hκ_p : ∀ j, 0 ≤ κ_p j) (hγ_r : ∀ j, 0 ≤ γ_r j) (hγ_p : ∀ j, 0 ≤ γ_p j) :
    let net := repressilatorNetwork β α K n κ_p γ_r γ_p hβ hα hK hκ_p hγ_r hγ_p
    (∀ x, net.propensity 0 x = β 0 + α 0 / (K 0 + (x 5 : ℝ) ^ (n 0)) ∧
      net.propensity 1 x = β 1 + α 1 / (K 1 + (x 3 : ℝ) ^ (n 1)) ∧
      net.propensity 2 x = β 2 + α 2 / (K 2 + (x 4 : ℝ) ^ (n 2))) ∧
    (∀ (j : Fin 3) (i : Fin 6),
      net.stoich ⟨j.val, by omega⟩ i = if i.val = j.val then 1 else 0) ∧
    (∀ (j : Fin 3) (i : Fin 6),
      net.stoich ⟨j.val + 3, by omega⟩ i = if i.val = j.val + 3 then 1 else 0) ∧
    (∀ (j : Fin 6) (i : Fin 6),
      net.stoich ⟨j.val + 6, by omega⟩ i = if i.val = j.val then -1 else 0) := by
  refine ⟨fun _ ↦ ⟨rfl, rfl, rfl⟩, fun j i ↦ ?_, fun j i ↦ ?_, fun j i ↦ ?_⟩
  · simp [StochasticReactionNetwork.stoich_apply, repressilatorNetwork, j.isLt]
  · have hnot3 : ¬ j.val + 3 < 3 := by omega
    have hlt6 : j.val + 3 < 6 := by omega
    simp only [StochasticReactionNetwork.stoich_apply, repressilatorNetwork, hnot3, hlt6,
      ↓reduceIte, Nat.add_sub_cancel]
    split_ifs <;> omega
  · have hnot3 : ¬ j.val + 6 < 3 := by omega
    have hnot6 : ¬ j.val + 6 < 6 := by omega
    simp only [StochasticReactionNetwork.stoich_apply, repressilatorNetwork, hnot3, hnot6,
      ↓reduceIte, Nat.add_sub_cancel, Nat.cast_zero, zero_sub]
    split_ifs <;> rfl

/-- Nonlinear conversion cascade network with `N ≥ 1` species and `2 * N` reactions: constitutive
influx `∅ → S_1` at rate `κ`, `N - 1` Hill-activated conversions `S_i → S_{i+1}` with propensity
`b + α x_i^n / (K + x_i^n)` when `x_i > 0` (and `0` at `x_i = 0`), and `N` linear degradations
`S_i → ∅` at rate `γ x_i`. -/
noncomputable def nonlinearConversionCascade (N : ℕ) (hN : 1 ≤ N) (κ b α K n γ : ℝ)
    (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hα : 0 ≤ α) (hK : 0 < K) (hγ : 0 ≤ γ) :
    StochasticReactionNetwork N (2 * N) where
  reactant k j :=
    if k.val = 0 then 0
    else if k.val < N then if j.val = k.val - 1 then 1 else 0
    else if j.val = k.val - N then 1 else 0
  product k j :=
    if k.val = 0 then if j = ⟨0, hN⟩ then 1 else 0
    else if k.val < N then if j.val = k.val then 1 else 0
    else 0
  propensity k x :=
    if k.val = 0 then κ
    else if hkN : k.val < N then
      if 0 < x ⟨k.val - 1, by omega⟩ then
        b + α * (x ⟨k.val - 1, by omega⟩ : ℝ) ^ n / (K + (x ⟨k.val - 1, by omega⟩ : ℝ) ^ n)
      else 0
    else
      γ * (x ⟨k.val - N, by omega⟩ : ℝ)
  propensity_nonneg k x := by
    split_ifs
    · exact hκ
    · exact hillActivate_nonneg hb hα hK _ n
    · exact le_rfl
    · exact mul_nonneg hγ (Nat.cast_nonneg _)
  propensity_eq_zero_of_neg k x j hneg := by
    by_cases hk0 : k.val = 0
    · simp only [hk0, ↓reduceIte, Nat.cast_zero, sub_zero] at hneg
      split_ifs at hneg <;> omega
    · simp only [hk0, ↓reduceIte] at hneg ⊢
      by_cases hkN : k.val < N
      · simp only [hkN, ↓reduceDIte, ↓reduceIte] at hneg ⊢
        by_cases hj : j.val = k.val - 1
        · have hxj : x j = 0 := by split_ifs at hneg <;> omega
          have hj_eq : (⟨k.val - 1, by omega⟩ : Fin N) = j := Fin.ext hj.symm
          rw [hj_eq, hxj]
          simp
        · split_ifs at hneg <;> omega
      · simp only [hkN, ↓reduceDIte, ↓reduceIte, Nat.cast_zero, zero_sub] at hneg ⊢
        by_cases hj : j.val = k.val - N
        · have hxj : x j = 0 := by split_ifs at hneg; omega
          have hj_eq : (⟨k.val - N, by omega⟩ : Fin N) = j := Fin.ext hj.symm
          rw [hj_eq, hxj, Nat.cast_zero, mul_zero]
        · split_ifs at hneg; omega

/-- Benchmark parameterization of `nonlinearConversionCascade` with `N = 10`, `κ = 10`, `b = 1`,
`α = 100`, `K = 10`, `n = 1`, and `γ = 1`. -/
noncomputable def nonlinearConversionCascadeBenchmark : StochasticReactionNetwork 10 20 :=
  nonlinearConversionCascade 10 (by decide) 10 1 100 10 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Stoichiometric vectors and propensities across influx, nonlinear Hill conversion, and linear
degradation channels of `nonlinearConversionCascade`. -/
theorem nonlinearConversionCascade_channels {N : ℕ} (hN : 1 ≤ N) (κ b α K n γ : ℝ)
    (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hα : 0 ≤ α) (hK : 0 < K) (hγ : 0 ≤ γ) :
    let net := nonlinearConversionCascade N hN κ b α K n γ hκ hb hα hK hγ
    let k₀ : Fin (2 * N) := ⟨0, by omega⟩
    ((∀ j : Fin N, net.stoich k₀ j = if j.val = 0 then 1 else 0) ∧
      (∀ x : Fin N → ℕ, net.propensity k₀ x = κ)) ∧
    (∀ {i : ℕ} (hi : i + 1 < N),
      let k : Fin (2 * N) := ⟨i + 1, by omega⟩
      let s : Fin N := ⟨i, by omega⟩
      (∀ j : Fin N, net.stoich k j = (if j.val = i + 1 then 1 else 0) -
          (if j.val = i then 1 else 0)) ∧
        (∀ x : Fin N → ℕ, net.propensity k x =
          if 0 < x s then b + α * (x s : ℝ) ^ n / (K + (x s : ℝ) ^ n) else 0)) ∧
    (∀ {i : ℕ} (hi : i < N),
      let k : Fin (2 * N) := ⟨N + i, by omega⟩
      (∀ j : Fin N, net.stoich k j = if j.val = i then -1 else 0) ∧
        (∀ x : Fin N → ℕ, net.propensity k x = γ * (x ⟨i, hi⟩ : ℝ))) := by
  refine ⟨⟨fun j ↦ ?_, fun _ ↦ rfl⟩, fun {i} hi ↦ ⟨fun j ↦ ?_, fun x ↦ ?_⟩,
    fun {i} hi ↦ ⟨fun j ↦ ?_, fun x ↦ ?_⟩⟩
  · simp only [StochasticReactionNetwork.stoich_apply, nonlinearConversionCascade, ↓reduceIte,
      Nat.cast_zero, sub_zero, Fin.ext_iff]
    split_ifs <;> rfl
  · simp only [StochasticReactionNetwork.stoich_apply, nonlinearConversionCascade,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hi, Nat.add_sub_cancel]
    split_ifs <;> rfl
  · have hi0 : i + 1 ≠ 0 := by omega
    simp only [nonlinearConversionCascade, hi0, hi, ↓reduceIte, ↓reduceDIte]
    have hfin : (⟨i + 1 - 1, by omega⟩ : Fin N) = ⟨i, by omega⟩ :=
      Fin.ext (Nat.add_sub_cancel i 1)
    rw [hfin]
  · have hk0 : N + i ≠ 0 := by omega
    have hkN : ¬ N + i < N := by omega
    simp only [StochasticReactionNetwork.stoich_apply, nonlinearConversionCascade, hk0, hkN,
      ↓reduceIte, Nat.add_sub_cancel_left, Nat.cast_zero, zero_sub]
    split_ifs <;> rfl
  · have hk0 : N + i ≠ 0 := by omega
    have hkN : ¬ N + i < N := by omega
    simp only [nonlinearConversionCascade, hk0, hkN, ↓reduceIte, ↓reduceDIte]
    have hfin : (⟨N + i - N, by omega⟩ : Fin N) = ⟨i, hi⟩ :=
      Fin.ext (Nat.add_sub_cancel_left N i)
    rw [hfin]

/-- Linear conversion cascade with feedback network (`N ≥ 1` species, `2 * N` reactions):
end-product Hill-repressed influx `∅ → S_1` with propensity `b + α / (K + x_N^n)`, `N - 1` linear
conversions `S_i → S_{i+1}` at rate `κ x_i`, and `N` linear degradations `S_i → ∅` at rate
`γ x_i`. -/
noncomputable def linearConversionCascadeFeedback (N : ℕ) (hN : 1 ≤ N) (b α K n κ γ : ℝ)
    (hb : 0 ≤ b) (hα : 0 ≤ α) (hK : 0 < K) (hκ : 0 ≤ κ) (hγ : 0 ≤ γ) :
    StochasticReactionNetwork N (2 * N) where
  reactant k j :=
    if k.val = 0 then 0
    else if k.val < N then if j.val = k.val - 1 then 1 else 0
    else if j.val = k.val - N then 1 else 0
  product k j :=
    if k.val = 0 then if j = ⟨0, hN⟩ then 1 else 0
    else if k.val < N then if j.val = k.val then 1 else 0
    else 0
  propensity k x :=
    if k.val = 0 then
      b + α / (K + (x ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : ℝ) ^ n)
    else if hkN : k.val < N then
      κ * (x ⟨k.val - 1, by omega⟩ : ℝ)
    else
      γ * (x ⟨k.val - N, by omega⟩ : ℝ)
  propensity_nonneg k x := by
    split_ifs
    · exact hillBasalRepress_nonneg hb hα hK _ n
    · exact mul_nonneg hκ (Nat.cast_nonneg _)
    · exact mul_nonneg hγ (Nat.cast_nonneg _)
  propensity_eq_zero_of_neg k x j hneg := by
    by_cases hk0 : k.val = 0
    · simp only [hk0, ↓reduceIte, Nat.cast_zero, sub_zero] at hneg
      split_ifs at hneg <;> omega
    · simp only [hk0, ↓reduceIte] at hneg ⊢
      by_cases hkN : k.val < N
      · simp only [hkN, ↓reduceDIte, ↓reduceIte] at hneg ⊢
        by_cases hj : j.val = k.val - 1
        · have hxj : x j = 0 := by split_ifs at hneg <;> omega
          have hj_eq : (⟨k.val - 1, by omega⟩ : Fin N) = j := Fin.ext hj.symm
          rw [hj_eq, hxj, Nat.cast_zero, mul_zero]
        · split_ifs at hneg <;> omega
      · simp only [hkN, ↓reduceDIte, ↓reduceIte, Nat.cast_zero, zero_sub] at hneg ⊢
        by_cases hj : j.val = k.val - N
        · have hxj : x j = 0 := by split_ifs at hneg; omega
          have hj_eq : (⟨k.val - N, by omega⟩ : Fin N) = j := Fin.ext hj.symm
          rw [hj_eq, hxj, Nat.cast_zero, mul_zero]
        · split_ifs at hneg; omega

/-- Benchmark parameterization of `linearConversionCascadeFeedback` with `N = 10`, `b = 1`,
`α = 100`, `K = 10`, `n = 1`, `κ = 5`, and `γ = 1`. -/
noncomputable def linearConversionCascadeFeedbackBenchmark : StochasticReactionNetwork 10 20 :=
  linearConversionCascadeFeedback 10 (by decide) 1 100 10 1 5 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Stoichiometries and propensities across feedback-repressed influx, linear conversion, and
linear degradation channels of `linearConversionCascadeFeedback`. -/
theorem linearConversionCascadeFeedback_channels {N : ℕ} (hN : 1 ≤ N) (b α K n κ γ : ℝ)
    (hb : 0 ≤ b) (hα : 0 ≤ α) (hK : 0 < K) (hκ : 0 ≤ κ) (hγ : 0 ≤ γ) :
    let net := linearConversionCascadeFeedback N hN b α K n κ γ hb hα hK hκ hγ
    let k₀ : Fin (2 * N) := ⟨0, by omega⟩
    let sLast : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
    ((∀ j : Fin N, net.stoich k₀ j = if j.val = 0 then 1 else 0) ∧
      (∀ x : Fin N → ℕ, net.propensity k₀ x = b + α / (K + (x sLast : ℝ) ^ n))) ∧
    (∀ {i : ℕ} (hi : i + 1 < N),
      let k : Fin (2 * N) := ⟨i + 1, by omega⟩
      (∀ j : Fin N, net.stoich k j = (if j.val = i + 1 then 1 else 0) -
          (if j.val = i then 1 else 0)) ∧
        (∀ x : Fin N → ℕ, net.propensity k x = κ * (x ⟨i, by omega⟩ : ℝ))) ∧
    (∀ {i : ℕ} (hi : i < N),
      let k : Fin (2 * N) := ⟨N + i, by omega⟩
      (∀ j : Fin N, net.stoich k j = if j.val = i then -1 else 0) ∧
        (∀ x : Fin N → ℕ, net.propensity k x = γ * (x ⟨i, hi⟩ : ℝ))) := by
  refine ⟨⟨fun j ↦ ?_, fun _ ↦ rfl⟩, fun {i} hi ↦ ⟨fun j ↦ ?_, fun x ↦ ?_⟩,
    fun {i} hi ↦ ⟨fun j ↦ ?_, fun x ↦ ?_⟩⟩
  · simp only [StochasticReactionNetwork.stoich_apply, linearConversionCascadeFeedback, ↓reduceIte,
      Nat.cast_zero, sub_zero, Fin.ext_iff]
    split_ifs <;> rfl
  · simp only [StochasticReactionNetwork.stoich_apply, linearConversionCascadeFeedback,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hi, Nat.add_sub_cancel]
    split_ifs <;> rfl
  · have hi0 : i + 1 ≠ 0 := by omega
    simp only [linearConversionCascadeFeedback, hi0, hi, ↓reduceIte, ↓reduceDIte]
    have hfin : (⟨i + 1 - 1, by omega⟩ : Fin N) = ⟨i, by omega⟩ :=
      Fin.ext (Nat.add_sub_cancel i 1)
    rw [hfin]
  · have hk0 : N + i ≠ 0 := by omega
    have hkN : ¬ N + i < N := by omega
    simp only [StochasticReactionNetwork.stoich_apply, linearConversionCascadeFeedback, hk0, hkN,
      ↓reduceIte, Nat.add_sub_cancel_left, Nat.cast_zero, zero_sub]
    split_ifs <;> rfl
  · have hk0 : N + i ≠ 0 := by omega
    have hkN : ¬ N + i < N := by omega
    simp only [linearConversionCascadeFeedback, hk0, hkN, ↓reduceIte, ↓reduceDIte]
    have hfin : (⟨N + i - N, by omega⟩ : Fin N) = ⟨i, hi⟩ :=
      Fin.ext (Nat.add_sub_cancel_left N i)
    rw [hfin]

end BenchmarkNetworks

/-! ### 2. Concrete Pure-Degradation Trajectory Calculation on `[0.15, 0.4]` -/

section ConcreteTrajectoryExample

/-- Unit-rate (`θ = 1`) single-species pure degradation network `S → ∅` with linear propensity
`λ(x) = x_0`. -/
def unitDegradationNetwork : StochasticReactionNetwork 1 1 where
  reactant _ _ := 1
  product _ _ := 0
  propensity _ x := (x 0 : ℝ)
  propensity_nonneg _ x := Nat.cast_nonneg (x 0)
  propensity_eq_zero_of_neg _ x i hneg := by
    rw [Subsingleton.elim i 0] at hneg
    have hx0 : x 0 = 0 := by omega
    simp [hx0]

/-- Stoichiometric vector `ζ_0 = [-1]` of `unitDegradationNetwork`. -/
@[simp]
theorem unitDegradationNetwork_stoich (k : Fin 1) :
    unitDegradationNetwork.stoich k = fun _ ↦ -1 := by
  ext i
  simp [unitDegradationNetwork]

/-- Propensity `λ_0(x) = x_0` of `unitDegradationNetwork`. -/
@[simp]
theorem unitDegradationNetwork_propensity (k : Fin 1) (x : Fin 1 → ℕ) :
    unitDegradationNetwork.propensity k x = (x 0 : ℝ) := by
  rfl

/-- Exact first-moment function `U(x, id, τ) = x_0 e^{-τ}` of unit-rate pure degradation. -/
noncomputable def unitDegradationFirstMoment (x : Fin 1 → ℕ) (τ : ℝ) : ℝ :=
  (x 0 : ℝ) * Real.exp (-τ)

/-- Unapplied definition lemma for `unitDegradationFirstMoment`. -/
theorem unitDegradationFirstMoment_def :
    unitDegradationFirstMoment = fun x τ ↦ (x 0 : ℝ) * Real.exp (-τ) := by
  rfl

/-- Pointwise evaluation of `unitDegradationFirstMoment`. -/
@[simp]
theorem unitDegradationFirstMoment_apply (x : Fin 1 → ℕ) (τ : ℝ) :
    unitDegradationFirstMoment x τ = (x 0 : ℝ) * Real.exp (-τ) := by
  rfl

/-- Stoichiometric forward difference `Δ_ζ U(x, id, t_β - t) = -e^{-(t_β - t)}` at any positive
abundance state `1 ≤ x_0`. -/
theorem shiftDiff_unitDegradationFirstMoment {x : Fin 1 → ℕ} (hx : 1 ≤ x 0) (t t_β : ℝ) :
    shiftDiff (unitDegradationNetwork.stoich 0)
      (fun y ↦ unitDegradationFirstMoment y (t_β - t)) x = -Real.exp (-(t_β - t)) := by
  have hdisp : displaceState x (unitDegradationNetwork.stoich 0) 0 = x 0 - 1 := by
    simp only [displaceState_apply, unitDegradationNetwork_stoich]
    omega
  rw [shiftDiff_apply, unitDegradationFirstMoment_apply, unitDegradationFirstMoment_apply, hdisp,
    Nat.cast_sub hx, Nat.cast_one]
  ring

/-- Initial state `x₀ = 10` for the concrete pure-degradation sample trajectory. -/
def twoJumpInit : Fin 1 → ℕ := fun _ ↦ 10

/-- Pointwise evaluation of `twoJumpInit`. -/
@[simp]
theorem twoJumpInit_apply (i : Fin 1) : twoJumpInit i = 10 := by rfl

/-- Counting path `R(t)` that jumps once at `t = 0.2 = 1/5` and once at `t = 0.7 = 7/10`. -/
noncomputable def twoJumpCount : Fin 1 → ℝ → ℕ :=
  fun _ t ↦ (if (1 / 5 : ℝ) ≤ t then 1 else 0) + (if (7 / 10 : ℝ) ≤ t then 1 else 0)

/-- Pointwise evaluation of `twoJumpCount`. -/
@[simp]
theorem twoJumpCount_apply (k : Fin 1) (t : ℝ) :
    twoJumpCount k t =
      (if (1 / 5 : ℝ) ≤ t then 1 else 0) + (if (7 / 10 : ℝ) ≤ t then 1 else 0) := by rfl

/-- Abundance trajectory `X(t) = 10 - R(t)` corresponding to `twoJumpInit` and `twoJumpCount`. -/
noncomputable def twoJumpState : ℝ → (Fin 1 → ℕ) :=
  fun t _ ↦ 10 - twoJumpCount 0 t

/-- Pointwise evaluation of `twoJumpState`. -/
@[simp]
theorem twoJumpState_apply (t : ℝ) (i : Fin 1) :
    twoJumpState t i = 10 - twoJumpCount 0 t := by rfl

private theorem twoJumpCount_mono (k : Fin 1) : Monotone (twoJumpCount k) := by
  intro t₁ t₂ ht
  rw [twoJumpCount_apply, twoJumpCount_apply]
  apply Nat.add_le_add <;> split_ifs <;> linarith

private theorem twoJumpCount_right_continuous (k : Fin 1) (s : ℝ) :
    ∃ δ > 0, ∀ u, s ≤ u → u < s + δ → twoJumpCount k u = twoJumpCount k s := by
  by_cases hs1 : s < (1 / 5 : ℝ)
  · refine ⟨(1 / 5 : ℝ) - s, by linarith, fun u hsu hu ↦ ?_⟩
    rw [twoJumpCount_apply, twoJumpCount_apply]
    split_ifs <;> linarith
  · by_cases hs2 : s < (7 / 10 : ℝ)
    · refine ⟨(7 / 10 : ℝ) - s, by linarith, fun u hsu hu ↦ ?_⟩
      rw [twoJumpCount_apply, twoJumpCount_apply]
      split_ifs <;> linarith
    · refine ⟨1, zero_lt_one, fun u hsu _ ↦ ?_⟩
      rw [twoJumpCount_apply, twoJumpCount_apply]
      split_ifs <;> linarith

private theorem leftCount_twoJumpCount (k : Fin 1) (s : ℝ) :
    leftCount (twoJumpCount k) s =
      (if (1 / 5 : ℝ) < s then 1 else 0) + (if (7 / 10 : ℝ) < s then 1 else 0) := by
  have hmono := twoJumpCount_mono k
  apply le_antisymm
  · rw [leftCount_def]
    refine csSup_le ⟨twoJumpCount k (s - 1), s - 1, sub_lt_self s zero_lt_one, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    have hus : u < s := hu
    rw [twoJumpCount_apply]
    apply Nat.add_le_add <;> split_ifs <;> linarith
  · by_cases h2 : (7 / 10 : ℝ) < s
    · calc
        (if (1 / 5 : ℝ) < s then 1 else 0) + (if (7 / 10 : ℝ) < s then 1 else 0) =
            twoJumpCount k (7 / 10 : ℝ) := by
          rw [twoJumpCount_apply]; split_ifs <;> linarith
        _ ≤ leftCount (twoJumpCount k) s := le_leftCount_of_lt hmono h2
    · by_cases h1 : (1 / 5 : ℝ) < s
      · calc
          (if (1 / 5 : ℝ) < s then 1 else 0) + (if (7 / 10 : ℝ) < s then 1 else 0) =
              twoJumpCount k (1 / 5 : ℝ) := by
            rw [twoJumpCount_apply]; split_ifs <;> linarith
          _ ≤ leftCount (twoJumpCount k) s := le_leftCount_of_lt hmono h1
      · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
          ite_eq_right_iff.mpr fun h ↦ (h2 h).elim]
        exact Nat.zero_le _

/-- Exact jump sizes of `twoJumpCount`: unit jumps at `s = 1/5` and `s = 7/10`, and zero
elsewhere. -/
theorem countingJump_twoJumpCount (k : Fin 1) (s : ℝ) :
    countingJump (twoJumpCount k) s =
      if s = (1 / 5 : ℝ) ∨ s = (7 / 10 : ℝ) then 1 else 0 := by
  rw [countingJump_apply, leftCount_twoJumpCount, twoJumpCount_apply]
  rcases lt_trichotomy s (1 / 5 : ℝ) with hlt1 | rfl | hgt1
  · have hnot : ¬ (s = (1 / 5 : ℝ) ∨ s = (7 / 10 : ℝ)) := by rintro (rfl | rfl) <;> linarith
    rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
    split_ifs <;> first | rfl | linarith
  · norm_num
  · rcases lt_trichotomy s (7 / 10 : ℝ) with hlt2 | rfl | hgt2
    · have hnot : ¬ (s = (1 / 5 : ℝ) ∨ s = (7 / 10 : ℝ)) := by rintro (rfl | rfl) <;> linarith
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
      split_ifs <;> first | rfl | linarith
    · norm_num
    · have hnot : ¬ (s = (1 / 5 : ℝ) ∨ s = (7 / 10 : ℝ)) := by rintro (rfl | rfl) <;> linarith
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
      split_ifs <;> rfl

/-- The deterministic two-jump pure-degradation path `(twoJumpState, twoJumpCount)` is a valid
orderly Random Time Change trajectory of `unitDegradationNetwork` on `ℝ₊`. -/
theorem isReactionTrajectory_twoJump :
    IsReactionTrajectory unitDegradationNetwork twoJumpInit twoJumpState twoJumpCount where
  state_nonpos t ht := by
    ext i
    rw [twoJumpState_apply, twoJumpInit_apply, twoJumpCount_apply]
    split_ifs <;> linarith
  count_nonpos k t ht := by
    rw [twoJumpCount_apply]
    split_ifs <;> linarith
  count_mono := twoJumpCount_mono
  count_right_continuous := twoJumpCount_right_continuous
  unit_disjoint_jumps s _ := by
    rw [Fin.sum_univ_one, countingJump_twoJumpCount]
    split_ifs <;> omega
  rtc_eq t _ i := by
    rw [Fin.sum_univ_one, twoJumpState_apply, twoJumpInit_apply, unitDegradationNetwork_stoich]
    dsimp only
    have hle : twoJumpCount 0 t ≤ 2 := by
      rw [twoJumpCount_apply]; split_ifs <;> omega
    omega
  jump_propensity_pos k s _ _ := by
    rw [unitDegradationNetwork_propensity, rtcPreJumpState_apply, Fin.sum_univ_one,
      twoJumpInit_apply, unitDegradationNetwork_stoich, leftCount_twoJumpCount]
    dsimp only
    have hlc : (if (1 / 5 : ℝ) < s then 1 else 0) + (if (7 / 10 : ℝ) < s then 1 else 0) ≤ 2 := by
      split_ifs <;> omega
    exact Nat.cast_pos.mpr (by omega)

/-- Restriction of `isReactionTrajectory_twoJump` to `[0, 1]`. -/
theorem isReactionTrajectoryOn_twoJump :
    IsReactionTrajectoryOn unitDegradationNetwork 1
      (fun k y _ ↦ unitDegradationNetwork.propensity k y)
      twoJumpInit twoJumpState twoJumpCount :=
  isReactionTrajectory_twoJump.toOn 1

/-- At `t_α = 0.15 = 3/20`, the abundance `X(0.15)` equals `10`. -/
theorem twoJumpState_at_three_twentieths : twoJumpState (3 / 20 : ℝ) 0 = 10 := by
  rw [twoJumpState_apply, twoJumpCount_apply]
  norm_num

/-- At `t_β = 0.4 = 2/5`, the abundance `X(0.4)` equals `9`. -/
theorem twoJumpState_at_two_fifths : twoJumpState (2 / 5 : ℝ) 0 = 9 := by
  rw [twoJumpState_apply, twoJumpCount_apply]
  norm_num

/-- Along `twoJumpState`, the abundance stays at least `8` (hence `1 ≤ X(s)_0`) at every time. -/
theorem one_le_twoJumpState (s : ℝ) : 1 ≤ twoJumpState s 0 := by
  rw [twoJumpState_apply]
  have hle : twoJumpCount 0 s ≤ 2 := by
    rw [twoJumpCount_apply]; split_ifs <;> omega
  omega

/-- Over `(0.15, 0.4] = (3/20, 2/5]`, the Stieltjes counting integral against `twoJumpCount 0`
evaluates any integrand `Φ` at the single jump time `s = 0.2 = 1/5`. -/
theorem countingIntegral_twoJumpCount_three_twentieths_two_fifths (Φ : ℝ → ℝ) :
    countingIntegral (twoJumpCount 0) Φ (3 / 20 : ℝ) (2 / 5 : ℝ) = Φ (1 / 5 : ℝ) := by
  rw [countingIntegral_apply, finsum_eq_single _ (1 / 5 : ℝ)]
  · have hmem : (1 / 5 : ℝ) ∈ Set.Ioc (3 / 20 : ℝ) (2 / 5 : ℝ) := by
      simp only [Set.mem_Ioc]; norm_num
    rw [Set.indicator_of_mem hmem, countingJump_twoJumpCount]
    norm_num
  · intro s hs
    by_cases hmem : s ∈ Set.Ioc (3 / 20 : ℝ) (2 / 5 : ℝ)
    · rw [Set.indicator_of_mem hmem, countingJump_twoJumpCount]
      have hs2 : s ≠ (7 / 10 : ℝ) := by linarith [hmem.2]
      split_ifs with h
      · rcases h with rfl | rfl
        · exact (hs rfl).elim
        · exact (hs2 rfl).elim
      · simp
    · exact Set.indicator_of_notMem hmem _

/-- Exact counting-integral evaluation `∫_{(0.15, 0.4]} (-e^{-(0.4 - s)}) dR(s) = -e^{-0.2}` on
the two-jump trajectory. -/
theorem twoJump_countingIntegral_Ioc :
    countingIntegral (twoJumpCount 0) (fun s ↦ -Real.exp (-((2 / 5 : ℝ) - s)))
      (3 / 20 : ℝ) (2 / 5 : ℝ) = -Real.exp (-(1 / 5 : ℝ)) := by
  rw [countingIntegral_twoJumpCount_three_twentieths_two_fifths]
  norm_num

private theorem integral_exp_neg_sub (a b c : ℝ) :
    (∫ s in a..b, Real.exp (-(c - s))) = Real.exp (-(c - b)) - Real.exp (-(c - a)) := by
  have hderiv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun u ↦ Real.exp (-(c - u))) (Real.exp (-(c - s))) s := by
    intro s _
    have hd : HasDerivAt (fun u : ℝ ↦ -(c - u)) (-(0 - 1)) s :=
      ((hasDerivAt_const s c).sub (hasDerivAt_id s)).neg
    simpa only [zero_sub, neg_neg, mul_one] using hd.exp
  have hint : IntervalIntegrable (fun s ↦ Real.exp (-(c - s))) volume a b :=
    (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).intervalIntegrable a b
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private theorem ae_ne_one_fifth : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ (1 / 5 : ℝ) := by
  rw [ae_iff]
  have hset : {s : ℝ | ¬ s ≠ (1 / 5 : ℝ)} = {(1 / 5 : ℝ)} := by ext s; simp
  rw [hset]
  exact measure_singleton _

/-- Splitting of the Lebesgue drift integral `∫_{0.15}^{0.4} X(s) e^{-(0.4 - s)} ds` across the
jump at `s = 0.2` into `10 ∫_{0.15}^{0.2} e^{-(0.4 - s)} ds + 9 ∫_{0.2}^{0.4} e^{-(0.4 - s)} ds`.
-/
theorem twoJump_driftIntegral_split :
    (∫ s in (3 / 20 : ℝ)..(2 / 5 : ℝ), (twoJumpState s 0 : ℝ) * Real.exp (-((2 / 5 : ℝ) - s))) =
      10 * (∫ s in (3 / 20 : ℝ)..(1 / 5 : ℝ), Real.exp (-((2 / 5 : ℝ) - s))) +
        9 * (∫ s in (1 / 5 : ℝ)..(2 / 5 : ℝ), Real.exp (-((2 / 5 : ℝ) - s))) := by
  have hexp_cont : Continuous (fun s : ℝ ↦ Real.exp (-((2 / 5 : ℝ) - s))) :=
    Real.continuous_exp.comp (continuous_const.sub continuous_id).neg
  have hae₁ : ∀ᵐ s ∂volume, s ∈ Set.uIoc (3 / 20 : ℝ) (1 / 5 : ℝ) →
      (twoJumpState s 0 : ℝ) * Real.exp (-((2 / 5 : ℝ) - s)) =
        10 * Real.exp (-((2 / 5 : ℝ) - s)) := by
    filter_upwards [ae_ne_one_fifth] with s hsne hsI
    rw [Set.uIoc_of_le (by norm_num)] at hsI
    have hlt : s < (1 / 5 : ℝ) := lt_of_le_of_ne hsI.2 hsne
    have hstate : twoJumpState s 0 = 10 := by
      rw [twoJumpState_apply, twoJumpCount_apply]
      split_ifs <;> linarith
    rw [hstate, Nat.cast_ofNat]
  have hae₂ : ∀ᵐ s ∂volume, s ∈ Set.uIoc (1 / 5 : ℝ) (2 / 5 : ℝ) →
      (twoJumpState s 0 : ℝ) * Real.exp (-((2 / 5 : ℝ) - s)) =
        9 * Real.exp (-((2 / 5 : ℝ) - s)) := by
    refine Filter.Eventually.of_forall fun s hsI ↦ ?_
    rw [Set.uIoc_of_le (by norm_num)] at hsI
    have hstate : twoJumpState s 0 = 9 := by
      rw [twoJumpState_apply, twoJumpCount_apply]
      split_ifs <;> linarith [hsI.1, hsI.2]
    rw [hstate, Nat.cast_ofNat]
  have hint₁ : IntervalIntegrable
      (fun s ↦ (twoJumpState s 0 : ℝ) * Real.exp (-((2 / 5 : ℝ) - s)))
      volume (3 / 20 : ℝ) (1 / 5 : ℝ) := by
    refine ((hexp_cont.const_mul (10 : ℝ)).intervalIntegrable _ _).congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    exact hae₁.mono fun s hs hsI ↦ (hs hsI).symm
  have hint₂ : IntervalIntegrable
      (fun s ↦ (twoJumpState s 0 : ℝ) * Real.exp (-((2 / 5 : ℝ) - s)))
      volume (1 / 5 : ℝ) (2 / 5 : ℝ) := by
    refine ((hexp_cont.const_mul (9 : ℝ)).intervalIntegrable _ _).congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    exact hae₂.mono fun s hs hsI ↦ (hs hsI).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂,
    intervalIntegral.integral_congr_ae hae₁, intervalIntegral.integral_congr_ae hae₂,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Closed-form evaluation `∫_{0.15}^{0.4} X(s) e^{-(0.4 - s)} ds = 10 (e^{-0.2} - e^{-0.25}) +
9 (1 - e^{-0.2})` on the two-jump trajectory. -/
theorem twoJump_driftIntegral_eval :
    (∫ s in (3 / 20 : ℝ)..(2 / 5 : ℝ), (twoJumpState s 0 : ℝ) * Real.exp (-((2 / 5 : ℝ) - s))) =
      10 * (Real.exp (-(1 / 5 : ℝ)) - Real.exp (-(1 / 4 : ℝ))) +
        9 * (1 - Real.exp (-(1 / 5 : ℝ))) := by
  rw [twoJump_driftIntegral_split, integral_exp_neg_sub, integral_exp_neg_sub]
  have h1 : -((2 / 5 : ℝ) - (1 / 5 : ℝ)) = -(1 / 5 : ℝ) := by norm_num
  have h2 : -((2 / 5 : ℝ) - (3 / 20 : ℝ)) = -(1 / 4 : ℝ) := by norm_num
  have h3 : -((2 / 5 : ℝ) - (2 / 5 : ℝ)) = 0 := by norm_num
  rw [h1, h2, h3, Real.exp_zero]

/-- Compensated trajectory identity `10 e^{-0.25} + ∫_{(0.15, 0.4]} (-e^{-(0.4 - s)}) dR̃(s) = 9`
recovering `X(0.4) = 9`. -/
theorem twoJump_compensated_eval :
    10 * Real.exp (-(1 / 4 : ℝ)) +
      compensatedIntegral (twoJumpCount 0) (fun s ↦ (twoJumpState s 0 : ℝ))
        (fun s ↦ -Real.exp (-((2 / 5 : ℝ) - s))) (3 / 20 : ℝ) (2 / 5 : ℝ) = 9 := by
  rw [compensatedIntegral_apply, twoJump_countingIntegral_Ioc]
  have hneg : (fun s ↦ (twoJumpState s 0 : ℝ) * -Real.exp (-((2 / 5 : ℝ) - s))) =
      fun s ↦ -((twoJumpState s 0 : ℝ) * Real.exp (-((2 / 5 : ℝ) - s))) := by
    ext s
    ring
  rw [hneg, intervalIntegral.integral_neg, twoJump_driftIntegral_eval]
  ring

/-- Operator-form pathwise training identity on `[0.15, 0.4]` for `unitDegradationNetwork` along
`(twoJumpState, twoJumpCount)`: `U(X(0.15), id, 0.4 - 0.15) + ∫_{(0.15, 0.4]} Δ_ζ U(X(s), id,
0.4 - s) dR̃(s) = X(0.4)`. -/
theorem twoJump_training_identity :
    unitDegradationFirstMoment (twoJumpState (3 / 20 : ℝ)) ((2 / 5 : ℝ) - (3 / 20 : ℝ)) +
      compensatedIntegral (twoJumpCount 0)
        (fun s ↦ unitDegradationNetwork.propensity 0 (twoJumpState s))
        (fun s ↦ shiftDiff (unitDegradationNetwork.stoich 0)
          (fun y ↦ unitDegradationFirstMoment y ((2 / 5 : ℝ) - s)) (twoJumpState s))
        (3 / 20 : ℝ) (2 / 5 : ℝ) =
      (twoJumpState (2 / 5 : ℝ) 0 : ℝ) := by
  have hshift : (fun s ↦ shiftDiff (unitDegradationNetwork.stoich 0)
        (fun y ↦ unitDegradationFirstMoment y ((2 / 5 : ℝ) - s)) (twoJumpState s)) =
      fun s ↦ -Real.exp (-((2 / 5 : ℝ) - s)) := by
    ext s
    exact shiftDiff_unitDegradationFirstMoment (one_le_twoJumpState s) s (2 / 5 : ℝ)
  have hprop : (fun s ↦ unitDegradationNetwork.propensity 0 (twoJumpState s)) =
      fun s ↦ (twoJumpState s 0 : ℝ) := rfl
  have hdt : (2 / 5 : ℝ) - (3 / 20 : ℝ) = (1 / 4 : ℝ) := by norm_num
  rw [unitDegradationFirstMoment_apply, twoJumpState_at_three_twentieths,
    twoJumpState_at_two_fifths, hdt, hshift, hprop]
  simpa using twoJump_compensated_eval

end ConcreteTrajectoryExample

end Papers.arxiv_2512_06294

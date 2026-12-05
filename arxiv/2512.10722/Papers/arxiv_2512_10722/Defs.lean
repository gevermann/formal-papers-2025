module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Kalai, Tomer Shoham, Carsten Voelkmann,
   "Further Statistical Study of NISQ Experiments", arXiv:2512.10722,
   https://arxiv.org/abs/2512.10722. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Probability.Product
public import PaperLib.Statistics.Estimation.UniformMixture

import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions and Statistical Models for NISQ Experiments (`arXiv:2512.10722`)

Core mathematical definitions, probabilistic error channels, quantum-circuit fidelity predictors,
and cross-entropy / maximum-likelihood estimators studied in Gil Kalai, Tomer Shoham, and Carsten
Voelkmann, *"Further Statistical Study of NISQ Experiments"* (`arXiv:2512.10722`), formalized
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Papers.arxiv_2512_10722.formula77`, `Papers.arxiv_2512_10722.DigitalErrorModel`,
  `Papers.arxiv_2512_10722.circuitFormula77`: Formula (77) digital error-free fidelity product
  (`main.tex:125`), its independent Bernoulli component-error distribution on
  `Cslib.Probability.PMF.pi`, and its specialization to `Cslib.Quantum.Circuit n`.
- `Papers.arxiv_2512_10722.formula77Avg`, `Papers.arxiv_2512_10722.sycamoreFormula77Star`,
  `Papers.arxiv_2512_10722.formula77TwoGateCycle`,
  `Papers.arxiv_2512_10722.sycamoreFormula77DoubleStar`: homogeneous average-error and combined
  two-gate-cycle approximations (`main.tex:144, 150`).
- `Papers.arxiv_2512_10722.relativeDeviationBound`,
  `Papers.arxiv_2512_10722.sycamoreRelativeDeviation`,
  `Papers.arxiv_2512_10722.patchAdjustedPrediction`,
  `Papers.arxiv_2512_10722.refinedDiscreteFidelity`: relative estimation-deviation formula
  (`main.tex:177`), boundary two-gate removal adjustment for patch circuits
  (`main.tex:843`), and refined discrete-error fidelity incorporating idle and state-preparation
  factors (`main.tex:293–296, 1053–1056`).
- `Papers.arxiv_2512_10722.AsymmetricReadoutRate`,
  `Papers.arxiv_2512_10722.amplitudeDampingPreReadoutOnes`,
  `Papers.arxiv_2512_10722.leakageClassifiedAsOneProb`,
  `Papers.arxiv_2512_10722.circuitXEBScore`,
  `Papers.arxiv_2512_10722.circuitXEBSample`,
  `Papers.arxiv_2512_10722.circuitMLEScore`: asymmetric single-qubit readout error channels
  (`main.tex:412, 502, 1081`), amplitude-damping vs. gate-leakage cycle models
  (`main.tex:1084–1105`), and quantum-circuit XEB and MLE score functionals (`main.tex:912–946`).
- `Papers.arxiv_2512_10722.RGBColor`, `Papers.arxiv_2512_10722.l1ColorDist`,
  `Papers.arxiv_2512_10722.colorbarErrorValue`,
  `Papers.arxiv_2512_10722.colorbarInterpolatedRGB`: 1201-point piecewise-linear RGB colorbar
  interpolation and $L^1$ distance model (`main.tex:554–563`).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_10722

open Finset PaperLib
open Cslib.Quantum

/-! ### 1. Bernoulli Error Indicators and Formula (77) (`main.tex:123–151`) -/

/-- Discrete Bernoulli distribution on `Bool` assigning probability `p ∈ [0, 1]` to `true`
(component error occurs) and `1 - p` to `false` (component operates without error). -/
def bernoulliBool (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFinset (fun b ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) Finset.univ
    (by
      have h1 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      rw [Fintype.sum_bool]
      simp only [ite_true, Bool.false_eq_true, ite_false]
      rw [← ENNReal.ofReal_add hp0 h1]
      ring_nf
      exact ENNReal.ofReal_one)
    (fun _ hx ↦ absurd (Finset.mem_univ _) hx)

/-- Probability of `true` (error) under `bernoulliBool p`. -/
@[simp]
theorem toReal_bernoulliBool_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliBool p hp0 hp1 true).toReal = p := by
  change (ENNReal.ofReal p).toReal = p
  exact ENNReal.toReal_ofReal hp0

/-- Probability of `false` (no error) under `bernoulliBool p`. -/
@[simp]
theorem toReal_bernoulliBool_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliBool p hp0 hp1 false).toReal = 1 - p := by
  change (ENNReal.ofReal (1 - p)).toReal = 1 - p
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)

/-- Formula (77) digital error-model fidelity prediction (`main.tex:125`):
$$\widehat{\phi} = \prod_{g \in \mathcal{G}_1} (1 - e_g)
  \prod_{g \in \mathcal{G}_2} (1 - e_g) \prod_{q \in \mathcal{Q}} (1 - e_q).$$ -/
def formula77 {G₁ G₂ Q : Type*} [Fintype G₁] [Fintype G₂] [Fintype Q]
    (e₁ : G₁ → ℝ) (e₂ : G₂ → ℝ) (eQ : Q → ℝ) : ℝ :=
  (∏ g : G₁, (1 - e₁ g)) * (∏ g : G₂, (1 - e₂ g)) * (∏ q : Q, (1 - eQ q))

/-- Explicit product expansion of `formula77`. -/
theorem formula77_eq {G₁ G₂ Q : Type*} [Fintype G₁] [Fintype G₂] [Fintype Q]
    (e₁ : G₁ → ℝ) (e₂ : G₂ → ℝ) (eQ : Q → ℝ) :
    formula77 e₁ e₂ eQ =
      (∏ g : G₁, (1 - e₁ g)) * (∏ g : G₂, (1 - e₂ g)) * (∏ q : Q, (1 - eQ q)) := by
  rfl

/-- Bundled component error probabilities in `[0, 1]` for single-qubit gates `G₁`, two-qubit gates
`G₂`, and qubit readouts `Q` in the independent digital error model (`main.tex:125–133, 171`). -/
@[ext]
structure DigitalErrorModel (G₁ G₂ Q : Type*) where
  /-- Error probability $e_g \in [0, 1]$ for each 1-qubit gate $g \in \mathcal{G}_1$. -/
  e₁ : G₁ → ℝ
  /-- Error probability $e_g \in [0, 1]$ for each 2-qubit gate $g \in \mathcal{G}_2$. -/
  e₂ : G₂ → ℝ
  /-- Readout error probability $e_q \in [0, 1]$ for each qubit $q \in \mathcal{Q}$. -/
  eQ : Q → ℝ
  /-- Nonnegativity of 1-qubit gate error probabilities. -/
  e₁_nonneg : ∀ g, 0 ≤ e₁ g
  /-- Upper bound `≤ 1` on 1-qubit gate error probabilities. -/
  e₁_le_one : ∀ g, e₁ g ≤ 1
  /-- Nonnegativity of 2-qubit gate error probabilities. -/
  e₂_nonneg : ∀ g, 0 ≤ e₂ g
  /-- Upper bound `≤ 1` on 2-qubit gate error probabilities. -/
  e₂_le_one : ∀ g, e₂ g ≤ 1
  /-- Nonnegativity of readout error probabilities. -/
  eQ_nonneg : ∀ q, 0 ≤ eQ q
  /-- Upper bound `≤ 1` on readout error probabilities. -/
  eQ_le_one : ∀ q, eQ q ≤ 1

/-- Error probability assigned to any component in `(G₁ ⊕ G₂) ⊕ Q` by `M : DigitalErrorModel`. -/
def DigitalErrorModel.componentError {G₁ G₂ Q : Type*} (M : DigitalErrorModel G₁ G₂ Q) :
    (G₁ ⊕ G₂) ⊕ Q → ℝ
  | Sum.inl (Sum.inl g₁) => M.e₁ g₁
  | Sum.inl (Sum.inr g₂) => M.e₂ g₂
  | Sum.inr q => M.eQ q

@[simp]
theorem DigitalErrorModel.componentError_inl_inl {G₁ G₂ Q : Type*}
    (M : DigitalErrorModel G₁ G₂ Q) (g₁ : G₁) :
    M.componentError (Sum.inl (Sum.inl g₁)) = M.e₁ g₁ := by
  rfl

@[simp]
theorem DigitalErrorModel.componentError_inl_inr {G₁ G₂ Q : Type*}
    (M : DigitalErrorModel G₁ G₂ Q) (g₂ : G₂) :
    M.componentError (Sum.inl (Sum.inr g₂)) = M.e₂ g₂ := by
  rfl

@[simp]
theorem DigitalErrorModel.componentError_inr {G₁ G₂ Q : Type*}
    (M : DigitalErrorModel G₁ G₂ Q) (q : Q) :
    M.componentError (Sum.inr q) = M.eQ q := by
  rfl

/-- Nonnegativity of `M.componentError c` for every component `c`. -/
theorem DigitalErrorModel.componentError_nonneg {G₁ G₂ Q : Type*}
    (M : DigitalErrorModel G₁ G₂ Q) (c : (G₁ ⊕ G₂) ⊕ Q) :
    0 ≤ M.componentError c := by
  rcases c with (g₁ | g₂) | q
  · exact M.e₁_nonneg g₁
  · exact M.e₂_nonneg g₂
  · exact M.eQ_nonneg q

/-- Upper bound `M.componentError c ≤ 1` for every component `c`. -/
theorem DigitalErrorModel.componentError_le_one {G₁ G₂ Q : Type*}
    (M : DigitalErrorModel G₁ G₂ Q) (c : (G₁ ⊕ G₂) ⊕ Q) :
    M.componentError c ≤ 1 := by
  rcases c with (g₁ | g₂) | q
  · exact M.e₁_le_one g₁
  · exact M.e₂_le_one g₂
  · exact M.eQ_le_one q

/-- Joint distribution of independent Bernoulli error indicators across all circuit components
`(G₁ ⊕ G₂) ⊕ Q`, constructed via `Cslib.Probability.PMF.pi` (`main.tex:171`). -/
def DigitalErrorModel.errorDistribution {G₁ G₂ Q : Type*} [Fintype G₁] [Fintype G₂] [Fintype Q]
    (M : DigitalErrorModel G₁ G₂ Q) : PMF (((G₁ ⊕ G₂) ⊕ Q) → Bool) :=
  Cslib.Probability.PMF.pi fun c ↦
    bernoulliBool (M.componentError c) (M.componentError_nonneg c) (M.componentError_le_one c)

/-- Point-mass product formula for `DigitalErrorModel.errorDistribution`. -/
theorem DigitalErrorModel.errorDistribution_apply {G₁ G₂ Q : Type*}
    [Fintype G₁] [Fintype G₂] [Fintype Q] (M : DigitalErrorModel G₁ G₂ Q)
    (ω : ((G₁ ⊕ G₂) ⊕ Q) → Bool) :
    M.errorDistribution ω =
      ∏ c : (G₁ ⊕ G₂) ⊕ Q,
        bernoulliBool (M.componentError c) (M.componentError_nonneg c)
          (M.componentError_le_one c) (ω c) := by
  exact Cslib.Probability.PMF.pi_apply _ ω

/-- Indices of single-qubit (`arity = 1`) gate occurrences in a quantum circuit
`C : Cslib.Quantum.Circuit n`. -/
def oneGateIndices {n : ℕ} (C : Circuit n) : Finset (Fin C.length) :=
  Finset.univ.filter fun i ↦ (C.get i).arity = 1

/-- Membership characterization for `oneGateIndices C`. -/
@[simp]
theorem mem_oneGateIndices {n : ℕ} (C : Circuit n) (i : Fin C.length) :
    i ∈ oneGateIndices C ↔ (C.get i).arity = 1 := by
  simp [oneGateIndices]

/-- Indices of two-qubit (`arity = 2`) gate occurrences in a quantum circuit
`C : Cslib.Quantum.Circuit n`. -/
def twoGateIndices {n : ℕ} (C : Circuit n) : Finset (Fin C.length) :=
  Finset.univ.filter fun i ↦ (C.get i).arity = 2

/-- Membership characterization for `twoGateIndices C`. -/
@[simp]
theorem mem_twoGateIndices {n : ℕ} (C : Circuit n) (i : Fin C.length) :
    i ∈ twoGateIndices C ↔ (C.get i).arity = 2 := by
  simp [twoGateIndices]

/-- Formula (77) evaluated directly on the gate occurrences and qubits of a quantum circuit
`C : Cslib.Quantum.Circuit n`. -/
def circuitFormula77 {n : ℕ} (C : Circuit n) (eGate : Fin C.length → ℝ)
    (eQ : Fin n → ℝ) : ℝ :=
  (∏ i ∈ oneGateIndices C, (1 - eGate i)) *
    (∏ i ∈ twoGateIndices C, (1 - eGate i)) *
    (∏ q : Fin n, (1 - eQ q))

/-- Explicit product formula for `circuitFormula77`. -/
theorem circuitFormula77_eq {n : ℕ} (C : Circuit n) (eGate : Fin C.length → ℝ)
    (eQ : Fin n → ℝ) :
    circuitFormula77 C eGate eQ =
      (∏ i ∈ oneGateIndices C, (1 - eGate i)) *
        (∏ i ∈ twoGateIndices C, (1 - eGate i)) *
        (∏ q : Fin n, (1 - eQ q)) := by
  rfl

/-- Reported average simultaneous 1-qubit gate error `0.0016` in the 2019 Sycamore experiment
(`main.tex:139`). -/
abbrev sycamoreE1Avg : ℝ := 0.0016

/-- Reported average simultaneous 2-qubit gate error `0.0062` in the 2019 Sycamore experiment
(`main.tex:140`). -/
abbrev sycamoreE2Avg : ℝ := 0.0062

/-- Reported average simultaneous readout error `0.038` in the 2019 Sycamore experiment
(`main.tex:140`). -/
abbrev sycamoreERoAvg : ℝ := 0.038

/-- Combined 2-gate-cycle error rate `0.0093` absorbing single-qubit gates into 2-gate cycles
(`main.tex:150`). -/
abbrev sycamoreECycle : ℝ := 0.0093

/-- Homogeneous average-error approximation `(1 - e₁Avg)^{|G₁|} (1 - e₂Avg)^{|G₂|} (1 - eRoAvg)^n`
to Formula (77) (`main.tex:144`). -/
def formula77Avg (cardG₁ cardG₂ n : ℕ) (e₁Avg e₂Avg eRoAvg : ℝ) : ℝ :=
  (1 - e₁Avg) ^ cardG₁ * (1 - e₂Avg) ^ cardG₂ * (1 - eRoAvg) ^ n

/-- Explicit power formula for `formula77Avg`. -/
theorem formula77Avg_eq (cardG₁ cardG₂ n : ℕ) (e₁Avg e₂Avg eRoAvg : ℝ) :
    formula77Avg cardG₁ cardG₂ n e₁Avg e₂Avg eRoAvg =
      (1 - e₁Avg) ^ cardG₁ * (1 - e₂Avg) ^ cardG₂ * (1 - eRoAvg) ^ n := by
  rfl

/-- Sycamore average-fidelity approximation
$\hat{\phi}^* = (1 - 0.0016)^{|\mathcal{G}_1|} (1 - 0.0062)^{|\mathcal{G}_2|} (1 - 0.038)^n$
(`main.tex:144`). -/
abbrev sycamoreFormula77Star (cardG₁ cardG₂ n : ℕ) : ℝ :=
  formula77Avg cardG₁ cardG₂ n sycamoreE1Avg sycamoreE2Avg sycamoreERoAvg

/-- Two-gate-cycle fidelity approximation `(1 - eCycle)^{|G₂|} (1 - eRoAvg)^n`
(`main.tex:150`). -/
def formula77TwoGateCycle (cardG₂ n : ℕ) (eCycle eRoAvg : ℝ) : ℝ :=
  (1 - eCycle) ^ cardG₂ * (1 - eRoAvg) ^ n

/-- Sycamore two-gate-cycle fidelity approximation
$\hat{\phi}^{**} = (1 - 0.0093)^{|\mathcal{G}_2|} (1 - 0.038)^n$
(`main.tex:150`). -/
abbrev sycamoreFormula77DoubleStar (cardG₂ n : ℕ) : ℝ :=
  formula77TwoGateCycle cardG₂ n sycamoreECycle sycamoreERoAvg

/-! ### 2. Relative Deviation Formula, Patch Circuits, and Refined Discrete Model -/

/-- Relative deviation bound for Formula (77) under componentwise relative accuracy `δ` and average
component error rates `eRo, e₁, e₂` (`main.tex:177`):
$$\mathrm{DEV} = \delta \cdot (\sqrt{n}\, e_{\mathrm{ro}} + \sqrt{|\mathcal{G}_1|}\, e_1
  + \sqrt{|\mathcal{G}_2|}\, e_2).$$ -/
def relativeDeviationBound (δ eRo e₁ e₂ : ℝ) (n cardG₁ cardG₂ : ℕ) : ℝ :=
  δ * (Real.sqrt n * eRo + Real.sqrt cardG₁ * e₁ + Real.sqrt cardG₂ * e₂)

/-- Explicit algebraic formula for `relativeDeviationBound`. -/
theorem relativeDeviationBound_eq (δ eRo e₁ e₂ : ℝ) (n cardG₁ cardG₂ : ℕ) :
    relativeDeviationBound δ eRo e₁ e₂ n cardG₁ cardG₂ =
      δ * (Real.sqrt n * eRo + Real.sqrt cardG₁ * e₁ + Real.sqrt cardG₂ * e₂) := by
  rfl

/-- Sycamore specialization of Equation (4) (`main.tex:177`) with `δ = 0.2`,
`eRo = 0.038`, `e₁ = 0.0016`, and `e₂ = 0.0062`. -/
abbrev sycamoreRelativeDeviation (n cardG₁ cardG₂ : ℕ) : ℝ :=
  relativeDeviationBound 0.2 sycamoreERoAvg sycamoreE1Avg sycamoreE2Avg n cardG₁ cardG₂

/-- Patch-circuit adjusted prediction `Adj. pred = (1 - e₂Avg)^{-a} · fullPred` accounting for `a`
removed boundary two-qubit gates (`main.tex:843`, Table 6 caption). -/
def patchAdjustedPrediction (e₂Avg : ℝ) (removedTwoGates : ℕ) (fullPred : ℝ) : ℝ :=
  (1 - e₂Avg) ^ (-(removedTwoGates : ℤ)) * fullPred

/-- Explicit formula for `patchAdjustedPrediction`. -/
theorem patchAdjustedPrediction_eq (e₂Avg : ℝ) (removedTwoGates : ℕ) (fullPred : ℝ) :
    patchAdjustedPrediction e₂Avg removedTwoGates fullPred =
      (1 - e₂Avg) ^ (-(removedTwoGates : ℤ)) * fullPred := by
  rfl

/-- Refined discrete-error model fidelity (`main.tex:293–296, 1053–1056`, Table 7 column `(G)`),
multiplying Formula (77) by idle single-qubit gate fidelities and state-preparation (`P0`)
fidelities. -/
def refinedDiscreteFidelity {G₁ G₂ GIdle Q : Type*} [Fintype G₁] [Fintype G₂]
    [Fintype GIdle] [Fintype Q] (e₁ : G₁ → ℝ) (e₂ : G₂ → ℝ) (eQ : Q → ℝ)
    (eIdle : GIdle → ℝ) (ePrep : Q → ℝ) : ℝ :=
  formula77 e₁ e₂ eQ * (∏ g : GIdle, (1 - eIdle g)) * (∏ q : Q, (1 - ePrep q))

/-- Explicit product formula for `refinedDiscreteFidelity`. -/
theorem refinedDiscreteFidelity_eq {G₁ G₂ GIdle Q : Type*} [Fintype G₁] [Fintype G₂]
    [Fintype GIdle] [Fintype Q] (e₁ : G₁ → ℝ) (e₂ : G₂ → ℝ) (eQ : Q → ℝ)
    (eIdle : GIdle → ℝ) (ePrep : Q → ℝ) :
    refinedDiscreteFidelity e₁ e₂ eQ eIdle ePrep =
      formula77 e₁ e₂ eQ * (∏ g : GIdle, (1 - eIdle g)) * (∏ q : Q, (1 - ePrep q)) := by
  rfl

/-! ### 3. Asymmetric Readout Channel, Depth Models, and Quantum-Circuit XEB / MLE -/

/-- Asymmetric single-qubit binary readout error rates $(q_{0 \to 1}, q_{1 \to 0}) \in [0, 1]^2$
(`main.tex:412, 502, 1081`, Tables 1--2 and Figure 7). -/
@[ext]
structure AsymmetricReadoutRate where
  /-- False-positive readout error probability $q_{0 \to 1} = \Pr(\tilde{B} = 1 \mid B = 0)$. -/
  q01 : ℝ
  /-- False-negative readout error probability $q_{1 \to 0} = \Pr(\tilde{B} = 0 \mid B = 1)$. -/
  q10 : ℝ
  /-- Nonnegativity of $q_{0 \to 1}$. -/
  q01_nonneg : 0 ≤ q01
  /-- Upper bound $q_{0 \to 1} \le 1$. -/
  q01_le_one : q01 ≤ 1
  /-- Nonnegativity of $q_{1 \to 0}$. -/
  q10_nonneg : 0 ≤ q10
  /-- Upper bound $q_{1 \to 0} \le 1$. -/
  q10_le_one : q10 ≤ 1

/-- Balanced readout error rate `(q_{0→1} + q_{1→0}) / 2` (`main.tex:502 "Avg", 721`). -/
def AsymmetricReadoutRate.avgError (r : AsymmetricReadoutRate) : ℝ :=
  (r.q01 + r.q10) / 2

theorem AsymmetricReadoutRate.avgError_eq (r : AsymmetricReadoutRate) :
    r.avgError = (r.q01 + r.q10) / 2 := by
  rfl

/-- Readout error asymmetry `q_{1→0} - q_{0→1}` (`main.tex:502 "Diff", 536`). -/
def AsymmetricReadoutRate.diffError (r : AsymmetricReadoutRate) : ℝ :=
  r.q10 - r.q01

theorem AsymmetricReadoutRate.diffError_eq (r : AsymmetricReadoutRate) :
    r.diffError = r.q10 - r.q01 := by
  rfl

/-- Predicted depth-0 proportion of measured `1`'s `1 / 2 + (q_{0→1} - q_{1→0}) / 2` under a
balanced pre-measurement computational-basis distribution (`main.tex:1081`, Figure 7 caption). -/
def AsymmetricReadoutRate.depthZeroOnesProp (r : AsymmetricReadoutRate) : ℝ :=
  1 / 2 + (r.q01 - r.q10) / 2

theorem AsymmetricReadoutRate.depthZeroOnesProp_eq (r : AsymmetricReadoutRate) :
    r.depthZeroOnesProp = 1 / 2 + (r.q01 - r.q10) / 2 := by
  rfl

/-- Stochastic binary readout channel `Bool → PMF Bool` induced by `r : AsymmetricReadoutRate`:
maps `false` (`|0⟩`) to `true` (`1`) with probability `q01`, and maps `true` (`|1⟩`) to `true` (`1`)
with probability `1 - q10` (so to `false` (`0`) with probability `q10`). -/
def AsymmetricReadoutRate.channel (r : AsymmetricReadoutRate) (b : Bool) : PMF Bool :=
  if b then
    bernoulliBool (1 - r.q10) (sub_nonneg.mpr r.q10_le_one) (sub_le_self 1 r.q10_nonneg)
  else
    bernoulliBool r.q01 r.q01_nonneg r.q01_le_one

/-- Transition probability `Pr(B̃ = 1 | B = 0) = q_{0→1}` of `AsymmetricReadoutRate.channel`. -/
@[simp]
theorem toReal_channel_false_true (r : AsymmetricReadoutRate) :
    (r.channel false true).toReal = r.q01 := by
  simp only [AsymmetricReadoutRate.channel, Bool.false_eq_true, ite_false,
    toReal_bernoulliBool_true]

/-- Transition probability `Pr(B̃ = 0 | B = 0) = 1 - q_{0→1}` of `AsymmetricReadoutRate.channel`. -/
@[simp]
theorem toReal_channel_false_false (r : AsymmetricReadoutRate) :
    (r.channel false false).toReal = 1 - r.q01 := by
  simp only [AsymmetricReadoutRate.channel, Bool.false_eq_true, ite_false,
    toReal_bernoulliBool_false]

/-- Transition probability `Pr(B̃ = 1 | B = 1) = 1 - q_{1→0}` of `AsymmetricReadoutRate.channel`. -/
@[simp]
theorem toReal_channel_true_true (r : AsymmetricReadoutRate) :
    (r.channel true true).toReal = 1 - r.q10 := by
  simp only [AsymmetricReadoutRate.channel, ite_true, toReal_bernoulliBool_true]

/-- Transition probability `Pr(B̃ = 0 | B = 1) = q_{1→0}` of `AsymmetricReadoutRate.channel`. -/
@[simp]
theorem toReal_channel_true_false (r : AsymmetricReadoutRate) :
    (r.channel true false).toReal = r.q10 := by
  have h : 1 - (1 - r.q10) = r.q10 := by ring
  simp only [AsymmetricReadoutRate.channel, ite_true, toReal_bernoulliBool_false, h]

/-- Pre-readout excited-state (`|1⟩`) population `(1 / 2) * (1 - γ)^m` after `m` gate cycles under
per-cycle amplitude damping of rate `γ` starting from an unbiased `1 / 2` state
(`main.tex:1084, 1117`). -/
def amplitudeDampingPreReadoutOnes (γ : ℝ) (m : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (1 - γ) ^ m

theorem amplitudeDampingPreReadoutOnes_eq (γ : ℝ) (m : ℕ) :
    amplitudeDampingPreReadoutOnes γ m = (1 / 2 : ℝ) * (1 - γ) ^ m := by
  rfl

/-- Effective `1`-classified probability `1 / 2 + (1 - (1 - λ)^m) / 2` after `m` gate cycles when
per-cycle leakage at rate `λ` moves population from balanced computational states `{|0⟩, |1⟩}` into
non-computational states `{|2⟩, |3⟩, …}` classified as `1` by two-state readout
(`main.tex:1094, 1099–1104`). -/
def leakageClassifiedAsOneProb (lam : ℝ) (m : ℕ) : ℝ :=
  1 / 2 + (1 - (1 - lam) ^ m) / 2

theorem leakageClassifiedAsOneProb_eq (lam : ℝ) (m : ℕ) :
    leakageClassifiedAsOneProb lam m = 1 / 2 + (1 - (1 - lam) ^ m) / 2 := by
  rfl

/-- Single-bitstring linear cross-entropy benchmarking (XEB) score `2^n * p_C(y) - 1` for an
`n`-qubit quantum circuit `C : Cslib.Quantum.Circuit n` started in `|x₀⟩` (`main.tex:912–924`). -/
abbrev circuitXEBScore {n : ℕ} (C : Circuit n) (x₀ y : Fin n → Bool) : ℝ :=
  Statistics.linearCrossEntropyScore (C.measure x₀) y

/-- Empirical `S`-shot linear XEB fidelity estimator `(1 / S) ∑ i, (2^n * p_C(ys i) - 1)` for a
quantum circuit `C : Cslib.Quantum.Circuit n` (`main.tex:912–924`, Figures 3--5). -/
abbrev circuitXEBSample {n S : ℕ} (C : Circuit n) (x₀ : Fin n → Bool)
    (ys : Fin S → (Fin n → Bool)) : ℝ :=
  Statistics.linearCrossEntropySample (C.measure x₀) ys

/-- Maximum-likelihood score function `∑ i, (2^n p_C(ys i) - 1) / (1 + φ (2^n p_C(ys i) - 1))`
for the depolarizing fidelity model on `C : Cslib.Quantum.Circuit n` (`main.tex:913, 921–922`,
referencing Eq. (4.14) of Rinott, Shoham, and Kalai 2022). -/
abbrev circuitMLEScore {n S : ℕ} (C : Circuit n) (x₀ : Fin n → Bool)
    (ys : Fin S → (Fin n → Bool)) (φ : ℝ) : ℝ :=
  Statistics.uniformMixtureScore (C.measure x₀) ys φ

/-! ### 4. RGB Colorbar Interpolation and $L^1$ Retrieval (`main.tex:554–563`) -/

/-- Three-channel RGB color vector `(R, G, B) ∈ ℝ³` (`main.tex:555–562`). -/
abbrev RGBColor : Type := Fin 3 → ℝ

/-- Manhattan ($L^1$) distance `∑ c, |u_c - v_c|` in 3-dimensional RGB color space used to match
gate colors in Figure 2b to the 1201-point legend (`main.tex:561, 663`). -/
def l1ColorDist (u v : RGBColor) : ℝ :=
  ∑ c : Fin 3, |u c - v c|

/-- Piecewise-linearly interpolated error value at index `idx ∈ Fin 1201` across 12 tick intervals
`[ticks k, ticks (k + 1)[` (`k = 0, …, 11`) with 100 grid values per interval plus the top endpoint
`ticks 12` (`main.tex:555–560`). -/
def colorbarErrorValue (ticks : Fin 13 → ℝ) (idx : Fin 1201) : ℝ :=
  if h : idx.val < 1200 then
    let k : Fin 12 := ⟨idx.val / 100, by omega⟩
    let r : ℕ := idx.val % 100
    ticks k.castSucc + ((r : ℝ) / 100) * (ticks k.succ - ticks k.castSucc)
  else
    ticks ⟨12, by decide⟩

theorem colorbarErrorValue_of_lt (ticks : Fin 13 → ℝ) {idx : Fin 1201}
    (h : idx.val < 1200) :
    colorbarErrorValue ticks idx =
      let k : Fin 12 := ⟨idx.val / 100, by omega⟩
      ticks k.castSucc + (((idx.val % 100 : ℕ) : ℝ) / 100) * (ticks k.succ - ticks k.castSucc) := by
  simp [colorbarErrorValue, h]

@[simp]
theorem colorbarErrorValue_zero (ticks : Fin 13 → ℝ) :
    colorbarErrorValue ticks 0 = ticks 0 := by
  simp [colorbarErrorValue]

@[simp]
theorem colorbarErrorValue_top (ticks : Fin 13 → ℝ) :
    colorbarErrorValue ticks ⟨1200, by decide⟩ = ticks ⟨12, by decide⟩ := by
  simp [colorbarErrorValue]

/-- Piecewise-linearly interpolated RGB color vector at index `idx ∈ Fin 1201` across 12 tick
intervals with 99 interior points between neighboring tick colors (`main.tex:556–560`). -/
def colorbarInterpolatedRGB (tickColors : Fin 13 → RGBColor) (idx : Fin 1201) : RGBColor :=
  if h : idx.val < 1200 then
    let k : Fin 12 := ⟨idx.val / 100, by omega⟩
    let r : ℕ := idx.val % 100
    fun c ↦ tickColors k.castSucc c +
      ((r : ℝ) / 100) * (tickColors k.succ c - tickColors k.castSucc c)
  else
    tickColors ⟨12, by decide⟩

end Papers.arxiv_2512_10722

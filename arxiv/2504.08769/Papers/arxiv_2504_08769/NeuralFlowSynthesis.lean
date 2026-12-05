module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dario Izzo, Sebastien Origer, Giacomo
   Acciarini, Francesco Biscani, "High-order expansion of Neural Ordinary Differential Equations
   flows", arXiv:2504.08769 (v1), https://arxiv.org/abs/2504.08769v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2504_08769.MultiIndexTaylor
public import Papers.arxiv_2504_08769.SirenNetwork
public import Papers.arxiv_2504_08769.AdjointSensitivity
public import Papers.arxiv_2504_08769.EventTransitionTensor
public import Papers.arxiv_2504_08769.EventMapInversion
public import Papers.arxiv_2504_08769.UncertaintyPropagation
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Dynamics.Flow.Variational

/-!
# End-to-End NeuralODE Flow, Adjoint, Event Map, ETT, and MGF Synthesis

Synthesizes the NeuralODE dynamics, continuous-time adjoint sensitivity, event-map implicit-function
calculus, Event Transition Tensor (ETT) jet expansions, and multivariate moment-generating function
(MGF) uncertainty propagation of Izzo, Origer, Acciarini, and Biscani (`arXiv:2504.08769v1`), in
standard Lean axioms.

## Main declarations

* `NeuralOdeBenchmarkSpec`, `lotkaVolterraBenchmark`, `binaryAsteroidsBenchmark`,
  `cometLandingBenchmark`, `droneRacingBenchmark`, `benchmarkLayerSpec`, `ettDimension`,
  `stateOnlyEttDimension`, `table1_ett_dimensions`, `stateOnlyEttDimension_lt_ettDimension`.
* `trainedAffineNeuralField`, `contDiff_trainedAffineNeuralField`,
  `exists_lipschitzWith_extendedParamField_trainedAffine`.
* `productUniformBoxMeasure`, `isProbabilityMeasure_productUniformBoxMeasure`,
  `ae_mem_box_productUniformBoxMeasure`, `integrable_exp_productUniformBoxMeasure`,
  `analyticOnNhd_mvMgf_productUniformBoxMeasure`.
* `centralSecondMoment_eventMapTaylorPoly_eq_mvMgf`,
  `trainedAffineNeural_adjoint_ett_mgf_synthesis`, `trainedAffineNeural_sirenEvent_synthesis`.
* `witness_nonlinearSiren_sirenEvent_boxSynthesis`, `witness_hamiltonianNeural_sphericalEvent`,
  `witness_pontryagin_switching_bangBang`, `witness_gcnet_planarGate_and_sirenSpec18`.

## Source correspondence (`main.tex`, `arXiv:2504.08769v1`)

* Table 1 (`tab:problems`) and subset selection (lines 169–195, 306): Section 1.
* Eq. (1)–(6) (`eq:dyn`, `eq:event_map`, `eq:ETT`, `eq:SIREN`, `eq:aug_adjoint`), and MGF
  uncertainty propagation (lines 133–169, 318–432): Section 2.
* Four application regimes (lines 228–302): Section 3.

## Formalization Notes

None beyond those already recorded in `MultiIndexTaylor` and `EventTransitionTensor`.
-/

public section

open Filter MeasureTheory Set Topology
open TauCeti (CoordinateSpace)
open scoped BigOperators ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2504_08769

/-! ### 1. Benchmark Taxonomy, Exact ETT Dimensionalities, and Subset Selection -/

section BenchmarkTaxonomy

/-- Taxonomy specification for a NeuralODE benchmark recording paradigms and dimensions. -/
@[ext]
structure NeuralOdeBenchmarkSpec where
  /-- Whether the dynamics arise from a neural-augmented Hamiltonian. -/
  hamiltonianNeuralOde : Bool
  /-- Whether the system uses a closed-loop neuro-controller (G&CNET). -/
  neuroControlled : Bool
  /-- Whether the NeuralODE is learned from observational trajectory data. -/
  dataDriven : Bool
  /-- Whether the terminal event manifold is represented by a neural network. -/
  neuralEventManifold : Bool
  /-- State dimension `n`. -/
  stateDim : ℕ
  /-- Parameter dimension `|θ|`. -/
  paramDim : ℕ
  /-- ETT Taylor expansion order `k`. -/
  expansionOrder : ℕ

/-- Data-driven Lotka-Volterra predator-prey benchmark (`n = 4, |θ| = 18, k = 4`). -/
def lotkaVolterraBenchmark : NeuralOdeBenchmarkSpec := ⟨false, false, true, false, 4, 18, 4⟩
/-- Data-driven binary-asteroids Hamiltonian NeuralODE benchmark (`n = 6, |θ| = 941, k = 4`). -/
def binaryAsteroidsBenchmark : NeuralOdeBenchmarkSpec := ⟨true, false, true, false, 6, 941, 4⟩
/-- Neuro-controlled comet-landing benchmark (`n = 7, |θ| = 2500, k = 4`). -/
def cometLandingBenchmark : NeuralOdeBenchmarkSpec := ⟨false, true, false, true, 7, 2500, 4⟩
/-- Neuro-controlled drone-racing gate-crossing benchmark (`n = 16, |θ| = 2788, k = 4`). -/
def droneRacingBenchmark : NeuralOdeBenchmarkSpec := ⟨false, true, false, false, 16, 2788, 4⟩
/-- Benchmark SIREN hidden-layer specification (`2 → 4`, `ω₀ = 30`). -/
def benchmarkLayerSpec : SirenLayerSpec 2 4 where ω₀ := SirenNet.defaultOmega0

/-- Exact scalar parameter count `12` of `benchmarkLayerSpec`. -/
lemma benchmarkLayerSpec_paramCount : benchmarkLayerSpec.paramCount = 12 := by
  rw [SirenLayerSpec.paramCount_def]

/-- Exact number of nontrivial ETT components across all `n + |θ|` coordinates up to order `k`. -/
def ettDimension (spec : NeuralOdeBenchmarkSpec) : ℕ :=
  (ettMultiIndexSet (spec.stateDim + spec.paramDim) spec.expansionOrder).card

lemma ettDimension_def (spec : NeuralOdeBenchmarkSpec) : ettDimension spec =
    (ettMultiIndexSet (spec.stateDim + spec.paramDim) spec.expansionOrder).card := by
  rw [ettDimension]

/-- Combinatorial binomial form of `ettDimension`. -/
theorem ettDimension_eq_choose (spec : NeuralOdeBenchmarkSpec) : ettDimension spec =
    (spec.stateDim + spec.paramDim + spec.expansionOrder).choose spec.expansionOrder - 1 := by
  rw [ettDimension_def, card_ettMultiIndexSet]

/-- Number of nontrivial ETT components restricted to state-only perturbations up to order `k`. -/
def stateOnlyEttDimension (spec : NeuralOdeBenchmarkSpec) : ℕ :=
  (ettMultiIndexSet spec.stateDim spec.expansionOrder).card

lemma stateOnlyEttDimension_def (spec : NeuralOdeBenchmarkSpec) : stateOnlyEttDimension spec =
    (ettMultiIndexSet spec.stateDim spec.expansionOrder).card := by rw [stateOnlyEttDimension]

/-- Combinatorial binomial form of `stateOnlyEttDimension`. -/
theorem stateOnlyEttDimension_eq_choose (spec : NeuralOdeBenchmarkSpec) :
    stateOnlyEttDimension spec =
      (spec.stateDim + spec.expansionOrder).choose spec.expansionOrder - 1 := by
  rw [stateOnlyEttDimension_def, card_ettMultiIndexSet]

/-- Closed-form ETT component count at expansion order `k = 4`. -/
theorem ettMultiIndexSet_card_four (d : ℕ) :
    (ettMultiIndexSet d 4).card = (d + 4) * (d + 3) * (d + 2) * (d + 1) / 24 - 1 := by
  rw [card_ettMultiIndexSet, Nat.choose_eq_descFactorial_div_factorial]
  have hdesc : (d + 4).descFactorial 4 = (d + 4) * (d + 3) * (d + 2) * (d + 1) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_succ, Nat.descFactorial_zero, show d + 4 - 3 = d + 1 by omega,
      show d + 4 - 2 = d + 2 by omega, show d + 4 - 1 = d + 3 by omega, Nat.sub_zero, mul_one]; ring
  rw [hdesc, show Nat.factorial 4 = 24 by decide]

/-- Exact full and state-only ETT component counts for all four NeuralODE benchmarks. -/
theorem table1_ett_dimensions :
    ettDimension lotkaVolterraBenchmark = 14949 ∧
      stateOnlyEttDimension lotkaVolterraBenchmark = 69 ∧
      ettDimension binaryAsteroidsBenchmark = 33866274974 ∧
      stateOnlyEttDimension binaryAsteroidsBenchmark = 209 ∧
      ettDimension cometLandingBenchmark = 1652484467204 ∧
      stateOnlyEttDimension cometLandingBenchmark = 329 ∧
      ettDimension droneRacingBenchmark = 2584930117769 ∧
      stateOnlyEttDimension droneRacingBenchmark = 4844 := by
  simp only [ettDimension_def, stateOnlyEttDimension_def, lotkaVolterraBenchmark,
    binaryAsteroidsBenchmark, cometLandingBenchmark, droneRacingBenchmark,
    ettMultiIndexSet_card_four]; norm_num

/-- Monotonicity of the ETT component count with respect to ambient dimension `d`. -/
theorem card_ettMultiIndexSet_mono_dim {d₁ d₂ k : ℕ} (hd : d₁ ≤ d₂) :
    (ettMultiIndexSet d₁ k).card ≤ (ettMultiIndexSet d₂ k).card := by
  rw [card_ettMultiIndexSet, card_ettMultiIndexSet]
  exact Nat.sub_le_sub_right (Nat.choose_le_choose k (Nat.add_le_add_right hd k)) 1

/-- Strict monotonicity of the ETT component count in ambient dimension `d` for `1 ≤ k`. -/
theorem card_ettMultiIndexSet_strictMono_dim {d₁ d₂ k : ℕ} (hk : 1 ≤ k) (hd : d₁ < d₂) :
    (ettMultiIndexSet d₁ k).card < (ettMultiIndexSet d₂ k).card := by
  rw [card_ettMultiIndexSet, card_ettMultiIndexSet]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h1 : 1 ≤ (d₁ + (m + 1)).choose (m + 1) := Nat.choose_pos (by omega)
  have hpos : 0 < (d₁ + (m + 1)).choose m := Nat.choose_pos (by omega)
  have hsucc : (d₁ + (m + 1)).choose (m + 1) < (d₁ + (m + 1) + 1).choose (m + 1) := by
    rw [Nat.choose_succ_succ, Nat.succ_eq_add_one]; omega
  exact lt_of_lt_of_le (Nat.sub_lt_sub_right h1 hsucc) (Nat.sub_le_sub_right
    (Nat.choose_le_choose (m + 1) (by omega)) 1)

/-- State-only ETT subset selection strictly reduces dimensionality when `1 ≤ paramDim, k`. -/
theorem stateOnlyEttDimension_lt_ettDimension {spec : NeuralOdeBenchmarkSpec}
    (hp : 1 ≤ spec.paramDim) (hk : 1 ≤ spec.expansionOrder) :
    stateOnlyEttDimension spec < ettDimension spec := by
  rw [stateOnlyEttDimension_def, ettDimension_def]
  exact card_ettMultiIndexSet_strictMono_dim hk (by omega)

end BenchmarkTaxonomy

/-! ### 2. Trained Affine-Neural Field, Product Box Measure, and Unified Synthesis -/

section UnifiedSynthesis

/-- Time-invariant affine-neural vector field `ẋ = A_lin x + B_lin (net.eval x) + C_lin θ`. -/
noncomputable def trainedAffineNeuralField {n m p : ℕ}
    (A_lin : CoordinateSpace n →L[ℝ] CoordinateSpace n)
    (B_lin : CoordinateSpace m →L[ℝ] CoordinateSpace n)
    (C_lin : CoordinateSpace p →L[ℝ] CoordinateSpace n) (net : SirenNet n m)
    (x : CoordinateSpace n) (θ : CoordinateSpace p) (_t : ℝ) : CoordinateSpace n :=
  affineNeuralVecField A_lin B_lin net x + C_lin θ

lemma trainedAffineNeuralField_def {n m p : ℕ}
    (A_lin : CoordinateSpace n →L[ℝ] CoordinateSpace n)
    (B_lin : CoordinateSpace m →L[ℝ] CoordinateSpace n)
    (C_lin : CoordinateSpace p →L[ℝ] CoordinateSpace n) (net : SirenNet n m)
    (x : CoordinateSpace n) (θ : CoordinateSpace p) (t : ℝ) :
    trainedAffineNeuralField A_lin B_lin C_lin net x θ t =
      affineNeuralVecField A_lin B_lin net x + C_lin θ := by rw [trainedAffineNeuralField]

@[simp, grind =]
lemma trainedAffineNeuralField_apply {n m p : ℕ}
    (A_lin : CoordinateSpace n →L[ℝ] CoordinateSpace n)
    (B_lin : CoordinateSpace m →L[ℝ] CoordinateSpace n)
    (C_lin : CoordinateSpace p →L[ℝ] CoordinateSpace n) (net : SirenNet n m)
    (x : CoordinateSpace n) (θ : CoordinateSpace p) (t : ℝ) :
    trainedAffineNeuralField A_lin B_lin C_lin net x θ t =
      affineNeuralVecField A_lin B_lin net x + C_lin θ := by rw [trainedAffineNeuralField]

/-- `trainedAffineNeuralField` is `C^ω` (`ContDiff ℝ ⊤`) jointly in `(x, θ, t)`. -/
theorem contDiff_trainedAffineNeuralField {n m p : ℕ}
    (A_lin : CoordinateSpace n →L[ℝ] CoordinateSpace n)
    (B_lin : CoordinateSpace m →L[ℝ] CoordinateSpace n)
    (C_lin : CoordinateSpace p →L[ℝ] CoordinateSpace n) (net : SirenNet n m) :
    ContDiff ℝ ⊤ (fun q : (CoordinateSpace n × CoordinateSpace p) × ℝ ↦
      trainedAffineNeuralField A_lin B_lin C_lin net q.1.1 q.1.2 q.2) := by
  rw [show (fun q : (CoordinateSpace n × CoordinateSpace p) × ℝ ↦
      trainedAffineNeuralField A_lin B_lin C_lin net q.1.1 q.1.2 q.2) = fun q ↦
      affineNeuralVecField A_lin B_lin net q.1.1 + C_lin q.1.2 from
    funext fun q ↦ trainedAffineNeuralField_apply A_lin B_lin C_lin net q.1.1 q.1.2 q.2]
  exact ((contDiff_affineNeuralVecField A_lin B_lin net ⊤).comp
    (contDiff_fst.comp contDiff_fst)).add (C_lin.contDiff.comp (contDiff_snd.comp contDiff_fst))

/-- Global Lipschitz suspension witness for `extendedParamField (trainedAffineNeuralField ...)`.
-/
theorem exists_lipschitzWith_extendedParamField_trainedAffine {n m p : ℕ}
    (A_lin : CoordinateSpace n →L[ℝ] CoordinateSpace n)
    (B_lin : CoordinateSpace m →L[ℝ] CoordinateSpace n)
    (C_lin : CoordinateSpace p →L[ℝ] CoordinateSpace n) (net : SirenNet n m) :
    ∃ K : ℝ≥0, LipschitzWith K (TauCeti.timeDependentSuspension
      (extendedParamField (trainedAffineNeuralField A_lin B_lin C_lin net))) := by
  obtain ⟨K_x, hK_x⟩ := exists_lipschitzWith_affineNeuralVecField A_lin B_lin net
  refine ⟨K_x + ‖C_lin‖₊, LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_⟩
  rw [TauCeti.timeDependentSuspension_apply, TauCeti.timeDependentSuspension_apply,
    extendedParamField_apply, extendedParamField_apply, Prod.dist_eq, Prod.dist_eq,
    dist_self, dist_self]
  refine max_le (by positivity) (max_le ?_ (by positivity))
  have hadd : dist (affineNeuralVecField A_lin B_lin net p₁.2.1 + C_lin p₁.2.2)
      (affineNeuralVecField A_lin B_lin net p₂.2.1 + C_lin p₂.2.2) ≤
      dist (affineNeuralVecField A_lin B_lin net p₁.2.1)
        (affineNeuralVecField A_lin B_lin net p₂.2.1) + dist (C_lin p₁.2.2) (C_lin p₂.2.2) := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, add_sub_add_comm]; exact norm_add_le _ _
  calc dist (trainedAffineNeuralField A_lin B_lin C_lin net p₁.2.1 p₁.2.2 p₁.1)
        (trainedAffineNeuralField A_lin B_lin C_lin net p₂.2.1 p₂.2.2 p₂.1)
      = dist (affineNeuralVecField A_lin B_lin net p₁.2.1 + C_lin p₁.2.2)
          (affineNeuralVecField A_lin B_lin net p₂.2.1 + C_lin p₂.2.2) := by
        simp only [trainedAffineNeuralField_apply]
    _ ≤ (K_x : ℝ) * dist p₁.2.1 p₂.2.1 + (‖C_lin‖₊ : ℝ) * dist p₁.2.2 p₂.2.2 :=
        hadd.trans (add_le_add (hK_x.dist_le_mul _ _) (C_lin.lipschitzWith.dist_le_mul _ _))
    _ ≤ (K_x : ℝ) * dist p₁ p₂ + (‖C_lin‖₊ : ℝ) * dist p₁ p₂ :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_of_le_right (le_max_left _ _)) K_x.2)
          (mul_le_mul_of_nonneg_left (le_max_of_le_right (le_max_right _ _)) ‖C_lin‖₊.2)
    _ = ((K_x + ‖C_lin‖₊ : ℝ≥0) : ℝ) * dist p₁ p₂ := by push_cast; ring

/-- Pointwise identification of centered `eventMapTaylorPoly` with `ettPolyVariation`. -/
theorem eventMapTaylorPoly_sub_eq_ettPolyVariation {n p : ℕ} (k : ℕ)
    (F : CoordinateSpace n × CoordinateSpace p → CoordinateSpace n) (x₀ : CoordinateSpace n)
    (θ₀ : CoordinateSpace p) (j : Fin n) (δz : CoordinateSpace (n + p)) :
    eventMapTaylorPoly k F x₀ ((stateParamEquiv n p).symm δz).1
        θ₀ ((stateParamEquiv n p).symm δz).2 j - F (x₀, θ₀) j =
      ettPolyVariation k (eventTransitionTensor F x₀ θ₀ j) δz := by
  rw [eventMapTaylorPoly_eq_nominal_add_sum_ett, Prod.mk.eta,
    (stateParamEquiv n p).apply_symm_apply δz, ettPolyVariation_def]; ring

/-- Central second moment propagation for `eventMapTaylorPoly` via `eventTransitionTensor` and
multivariate MGF derivatives at `0`, under exponential moment integrability. -/
theorem centralSecondMoment_eventMapTaylorPoly_eq_mvMgf {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (k : ℕ)
    (F : CoordinateSpace n × CoordinateSpace p → CoordinateSpace n) (x₀ : CoordinateSpace n)
    (θ₀ : CoordinateSpace p) (j : Fin n) {Z : Ω → CoordinateSpace (n + p)}
    (hZ : AEMeasurable Z μ) {R : ℝ} (hR : 0 < R)
    (hexp : Integrable (fun ω ↦ Real.exp (R * ‖Z ω‖)) μ) :
    centralSecondMoment μ (fun ω ↦ eventMapTaylorPoly k F x₀ ((stateParamEquiv n p).symm
      (Z ω)).1 θ₀ ((stateParamEquiv n p).symm (Z ω)).2 j - F (x₀, θ₀) j) =
      (∑ γ ∈ multiIndexRangeSet (n + p) 2 (2 * k), ettPolyPowCoeff (n + p) k
        (eventTransitionTensor F x₀ θ₀ j) 2 γ * multiIndexPartial γ (mvMgf μ Z) 0) -
      (∑ α ∈ ettMultiIndexSet (n + p) k,
        eventTransitionTensor F x₀ θ₀ j α * multiIndexPartial α (mvMgf μ Z) 0) ^ 2 := by
  simp_rw [eventMapTaylorPoly_sub_eq_ettPolyVariation]
  exact centralSecondMoment_ettPolyVariation_eq_mvMgf k (eventTransitionTensor F x₀ θ₀ j) hZ hR hexp

/-- Central second moment propagation for `eventMapTaylorPoly` on a.e. box-supported `Z`. -/
theorem centralSecondMoment_eventMapTaylorPoly_eq_mvMgf_of_ae_mem_Icc
    {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] (k : ℕ)
    (F : CoordinateSpace n × CoordinateSpace p → CoordinateSpace n) (x₀ : CoordinateSpace n)
    (θ₀ : CoordinateSpace p) (j : Fin n) {Z : Ω → CoordinateSpace (n + p)}
    (hZ : AEMeasurable Z μ) {lo hi : Fin (n + p) → ℝ}
    (hbox : ∀ᵐ ω ∂μ, ∀ i : Fin (n + p), Z ω i ∈ Icc (lo i) (hi i)) :
    centralSecondMoment μ (fun ω ↦ eventMapTaylorPoly k F x₀ ((stateParamEquiv n p).symm
      (Z ω)).1 θ₀ ((stateParamEquiv n p).symm (Z ω)).2 j - F (x₀, θ₀) j) =
      (∑ γ ∈ multiIndexRangeSet (n + p) 2 (2 * k), ettPolyPowCoeff (n + p) k
        (eventTransitionTensor F x₀ θ₀ j) 2 γ * multiIndexPartial γ (mvMgf μ Z) 0) -
      (∑ α ∈ ettMultiIndexSet (n + p) k,
        eventTransitionTensor F x₀ θ₀ j α * multiIndexPartial α (mvMgf μ Z) 0) ^ 2 :=
  centralSecondMoment_eventMapTaylorPoly_eq_mvMgf k F x₀ θ₀ j hZ one_pos
    (integrable_exp_mul_norm_of_ae_mem_Icc hZ hbox 1)

/-- Continuous product uniform probability measure on the coordinate box `∏ i, [lo i, hi i]`. -/
noncomputable def productUniformBoxMeasure {d : ℕ} (lo hi : Fin d → ℝ) : Measure (Fin d → ℝ) :=
  Measure.pi fun i : Fin d ↦ (volume (Icc (lo i) (hi i)))⁻¹ • volume.restrict (Icc (lo i) (hi i))

lemma productUniformBoxMeasure_def {d : ℕ} (lo hi : Fin d → ℝ) :
    productUniformBoxMeasure lo hi = Measure.pi fun i : Fin d ↦
      (volume (Icc (lo i) (hi i)))⁻¹ • volume.restrict (Icc (lo i) (hi i)) := by
  rw [productUniformBoxMeasure]

private lemma isFiniteMeasure_uniformIcc (a b : ℝ) :
    IsFiniteMeasure ((volume (Icc a b))⁻¹ • volume.restrict (Icc a b)) := by
  refine ⟨?_⟩; by_cases hab : a < b
  · have hne0 : volume (Icc a b) ≠ 0 := by
      rw [Real.volume_Icc]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    simp only [smul_apply, Measure.restrict_apply, MeasurableSet.univ, univ_inter, smul_eq_mul]
    rw [ENNReal.inv_mul_cancel hne0 (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)]
    exact ENNReal.one_lt_top
  · rw [Measure.restrict_eq_zero.mpr (by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (le_of_not_gt hab)))]
    simp

/-- When `lo i < hi i` for every `i`, `productUniformBoxMeasure lo hi` is a probability measure.
-/
theorem isProbabilityMeasure_productUniformBoxMeasure {d : ℕ} {lo hi : Fin d → ℝ}
    (h : ∀ i : Fin d, lo i < hi i) : IsProbabilityMeasure (productUniformBoxMeasure lo hi) := by
  have hfac : ∀ i : Fin d, IsProbabilityMeasure
      ((volume (Icc (lo i) (hi i)))⁻¹ • volume.restrict (Icc (lo i) (hi i))) := fun i ↦ ⟨by
    have hne0 : volume (Icc (lo i) (hi i)) ≠ 0 := by
      rw [Real.volume_Icc]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (h i))).ne'
    simp only [smul_apply, Measure.restrict_apply, MeasurableSet.univ, univ_inter, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hne0 (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)⟩
  rw [productUniformBoxMeasure_def]; exact Measure.pi.instIsProbabilityMeasure _

/-- Points drawn from `productUniformBoxMeasure lo hi` lie a.e. inside `∏ i, [lo i, hi i]`. -/
theorem ae_mem_box_productUniformBoxMeasure {d : ℕ} (lo hi : Fin d → ℝ) :
    ∀ᵐ ω ∂(productUniformBoxMeasure lo hi), ∀ i : Fin d, ω i ∈ Icc (lo i) (hi i) := by
  have : ∀ i : Fin d, SigmaFinite ((volume (Icc (lo i) (hi i)))⁻¹ •
      volume.restrict (Icc (lo i) (hi i))) := fun i ↦ (isFiniteMeasure_uniformIcc _ _).toSigmaFinite
  rw [productUniformBoxMeasure_def]; exact Filter.eventually_all.mpr fun i ↦
    Measure.tendsto_eval_ae_ae.eventually
      (Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _)

/-- Exponential moment integrability of `WithLp.toLp 2` under `productUniformBoxMeasure lo hi`. -/
theorem integrable_exp_productUniformBoxMeasure {d : ℕ} {lo hi : Fin d → ℝ}
    (h : ∀ i : Fin d, lo i < hi i) (R : ℝ) :
    Integrable (fun ω : Fin d → ℝ ↦ Real.exp (R * ‖WithLp.toLp 2 ω‖))
      (productUniformBoxMeasure lo hi) := by
  have := isProbabilityMeasure_productUniformBoxMeasure h
  have hbox : ∀ᵐ ω ∂(productUniformBoxMeasure lo hi),
      ∀ i : Fin d, (WithLp.toLp 2 ω : CoordinateSpace d) i ∈ Icc (lo i) (hi i) := by
    filter_upwards [ae_mem_box_productUniformBoxMeasure lo hi] with ω hω i
    simpa [PiLp.toLp_apply] using hω i
  exact integrable_exp_mul_norm_of_ae_mem_Icc (WithLp.measurable_toLp 2 (Fin d → ℝ)).aemeasurable
    hbox R

/-- Real analyticity of the multivariate MGF of `WithLp.toLp 2` under
`productUniformBoxMeasure lo hi` on every open ball `Metric.ball 0 R`. -/
theorem analyticOnNhd_mvMgf_productUniformBoxMeasure {d : ℕ} {lo hi : Fin d → ℝ}
    (h : ∀ i : Fin d, lo i < hi i) (R : ℝ) :
    AnalyticOnNhd ℝ (mvMgf (productUniformBoxMeasure lo hi)
      (WithLp.toLp 2 : (Fin d → ℝ) → CoordinateSpace d)) (Metric.ball 0 R) :=
  analyticOnNhd_mvMgf ((WithLp.measurable_toLp 2 (Fin d → ℝ)).aemeasurable)
    (integrable_exp_productUniformBoxMeasure h R)

/-- Transparent six-part synthesis bundle for `trainedAffineNeural_adjoint_ett_mgf_synthesis`
and `trainedAffineNeural_sirenEvent_synthesis`. -/
abbrev TrainedAffineSynthesisResult {Ω : Type*} [MeasurableSpace Ω] {n m p : ℕ} (k : ℕ)
    (A_lin : CoordinateSpace n →L[ℝ] CoordinateSpace n)
    (B_lin : CoordinateSpace m →L[ℝ] CoordinateSpace n)
    (C_lin : CoordinateSpace p →L[ℝ] CoordinateSpace n) (net : SirenNet n m)
    (e : CoordinateSpace n → CoordinateSpace p → ℝ → ℝ) (x₀ x_obs : CoordinateSpace n)
    (θ₀ : CoordinateSpace p) (t₀ t_nom : ℝ) (μ : Measure Ω)
    (δz : Ω → CoordinateSpace (n + p)) : Prop :=
  let f := trainedAffineNeuralField A_lin B_lin C_lin net
  ∃ (K : ℝ≥0) (hv : LipschitzWith K (TauCeti.timeDependentSuspension (extendedParamField f)))
    (a : ℝ → CoordinateSpace n) (lam : ℝ → CoordinateSpace p)
    (hc : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
      (eventCondition (paramFlow f hv t₀) e) ((x₀, θ₀), t_nom))
    (hi_inv : (fderiv ℝ (eventCondition (paramFlow f hv t₀) e) ((x₀, θ₀), t_nom) ∘L
      ContinuousLinearMap.inr ℝ (CoordinateSpace n × CoordinateSpace p) ℝ).IsInvertible)
    (U : Set (CoordinateSpace n × CoordinateSpace p)),
    let Φ := paramFlow f hv t₀; let t_star := eventTriggerTime Φ e x₀ θ₀ t_nom (by simp) hc hi_inv
    let F := eventMap Φ t_star
    ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun q : (ℝ × ℝ) ×
      (CoordinateSpace n × CoordinateSpace p) ↦ paramFlow f hv q.1.1 q.1.2 q.2.1 q.2.2) ∧
    (IsAdjointTrajectoryOn f θ₀ t₀ t_nom x₀ x_obs (fun t ↦ Φ t x₀ θ₀) a lam ∧
      HasFDerivAt (fun x ↦ stepPredLoss (Φ t_nom x θ₀) x_obs) (innerSL ℝ (a t₀)) x₀ ∧
      HasFDerivAt (fun q ↦ stepPredLoss (Φ t_nom x₀ q) x_obs) (innerSL ℝ (lam t₀)) θ₀) ∧
    (IsOpen U ∧ (x₀, θ₀) ∈ U ∧
      ContDiffOn ℝ (k : WithTop ℕ∞) t_star U ∧ ContDiffOn ℝ (k : WithTop ℕ∞) F U ∧
      ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) F U ∧ (∀ q ∈ U, e (F q) q.2 (t_star q) = 0) ∧
      HasFDerivAt F (fderiv ℝ (fun q : CoordinateSpace n × CoordinateSpace p ↦
            Φ t_nom q.1 q.2) (x₀, θ₀) +
          (fderiv ℝ t_star (x₀, θ₀)).smulRight (f (Φ t_nom x₀ θ₀) θ₀ t_nom)) (x₀, θ₀)) ∧
    (∀ {c_aug : Fin ((n + p) + 1) → (Fin ((n + p) + 1) → ℕ) → ℝ}, (∀ j, (fun δw ↦
        truncateMultiIndexPoly k (c_aug j) (augmentedEventInputMap Φ e
          (augCoordEquiv n p ((x₀, θ₀), t_nom) + δw) - augCoordEquiv n p ((x₀, θ₀), 0)) -
          (augCoordEquiv n p ((x₀, θ₀), t_nom) + δw) j) =o[𝓝 0] (fun δw ↦ ‖δw‖ ^ k)) →
      ∀ (δx₀ : CoordinateSpace n) (δθ : CoordinateSpace p) (j : Fin n),
        let z₀ := stateParamEquiv n p (x₀, θ₀); let w₀ := augCoordEquiv n p ((x₀, θ₀), t_nom)
        let P_t := fun z ↦ truncateMultiIndexPoly k (c_aug (Fin.natAdd (n + p) 0))
          (stateParamEquiv (n + p) 1 (z - z₀, 0))
        mvTaylorPoly k (fun z ↦ let q := (stateParamEquiv n p).symm z; Φ (P_t z) q.1 q.2 j)
          z₀ (stateParamEquiv n p (δx₀, δθ)) = eventMapTaylorPoly k F x₀ δx₀ θ₀ δθ j ∧
        mvTaylorPoly k (fun z ↦ let q := (stateParamEquiv n p).symm z
          mvTaylorPolyVec k (fun w ↦ let qt := (augCoordEquiv n p).symm w; Φ qt.2 qt.1.1 qt.1.2)
            w₀ (augCoordEquiv n p (q, P_t z) - w₀) j) z₀ (stateParamEquiv n p (δx₀, δθ)) =
          eventMapTaylorPoly k F x₀ δx₀ θ₀ δθ j) ∧
    (∀ {s : Set (CoordinateSpace n × CoordinateSpace p)} {δx₀ : CoordinateSpace n}
      {δθ : CoordinateSpace p} (j : Fin n) {M : ℝ}, IsOpen s → Convex ℝ s → s ⊆ U →
      (x₀, θ₀) ∈ s → (x₀ + δx₀, θ₀ + δθ) ∈ s → (∀ r ∈ s, ‖iteratedFDeriv ℝ (k + 1) F r‖ ≤ M) →
      |F (x₀ + δx₀, θ₀ + δθ) j - eventMapTaylorPoly k F x₀ δx₀ θ₀ δθ j| ≤
        M * ‖stateParamEquiv n p (δx₀, δθ)‖ ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) ∧
    ((∀ R : ℝ, AnalyticOnNhd ℝ (mvMgf μ δz) (Metric.ball 0 R)) ∧
      (∀ j : Fin n, centralSecondMoment μ (fun ω ↦ eventMapTaylorPoly k F x₀
          ((stateParamEquiv n p).symm (δz ω)).1 θ₀ ((stateParamEquiv n p).symm (δz ω)).2 j -
            F (x₀, θ₀) j) = (∑ γ ∈ multiIndexRangeSet (n + p) 2 (2 * k),
            ettPolyPowCoeff (n + p) k (eventTransitionTensor F x₀ θ₀ j) 2 γ *
              multiIndexPartial γ (mvMgf μ δz) 0) - (∑ α ∈ ettMultiIndexSet (n + p) k,
            eventTransitionTensor F x₀ θ₀ j α * multiIndexPartial α (mvMgf μ δz) 0) ^ 2))

/-- Unified NeuralODE -> Flow -> Adjoint -> Event Map -> ETT -> MGF synthesis for any trained
affine-neural field `f = trainedAffineNeuralField A_lin B_lin C_lin net`. -/
theorem trainedAffineNeural_adjoint_ett_mgf_synthesis
    {Ω : Type*} [MeasurableSpace Ω] {n m p k : ℕ} (hk : 1 ≤ k)
    (A_lin : CoordinateSpace n →L[ℝ] CoordinateSpace n)
    (B_lin : CoordinateSpace m →L[ℝ] CoordinateSpace n)
    (C_lin : CoordinateSpace p →L[ℝ] CoordinateSpace n) (net : SirenNet n m)
    {e : CoordinateSpace n → CoordinateSpace p → ℝ → ℝ}
    (he_cd : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
      (fun q : (CoordinateSpace n × CoordinateSpace p) × ℝ ↦ e q.1.1 q.1.2 q.2))
    (x₀ x_obs : CoordinateSpace n) (θ₀ : CoordinateSpace p) (t₀ t_nom : ℝ)
    (htrans : ∀ {K : ℝ≥0} (hv : LipschitzWith K (TauCeti.timeDependentSuspension
        (extendedParamField (trainedAffineNeuralField A_lin B_lin C_lin net)))),
      IsTransversalNominalEvent (paramFlow (trainedAffineNeuralField A_lin B_lin C_lin net) hv t₀)
        (trainedAffineNeuralField A_lin B_lin C_lin net) e x₀ θ₀ t_nom)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (δz : Ω → CoordinateSpace (n + p))
    (hδz : AEMeasurable δz μ) {lo hi : Fin (n + p) → ℝ}
    (hbox : ∀ᵐ ω ∂μ, ∀ i : Fin (n + p), δz ω i ∈ Icc (lo i) (hi i)) :
    TrainedAffineSynthesisResult k A_lin B_lin C_lin net e x₀ x_obs θ₀ t₀ t_nom μ δz := by
  dsimp only [TrainedAffineSynthesisResult]; let f := trainedAffineNeuralField A_lin B_lin C_lin net
  obtain ⟨K, hv⟩ := exists_lipschitzWith_extendedParamField_trainedAffine A_lin B_lin C_lin net
  have hf_top := contDiff_trainedAffineNeuralField A_lin B_lin C_lin net
  have hflow_cd : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun q : (ℝ × ℝ) ×
      (CoordinateSpace n × CoordinateSpace p) ↦ paramFlow f hv q.1.1 q.1.2 q.2.1 q.2.2) := by
    simpa using contDiff_paramFlow hv k (hf_top.of_le le_top)
  obtain ⟨a, lam, hadj, hgx, hgθ⟩ :=
    exists_adjoint_gradient_of_paramFlow hv (hf_top.of_le le_top) θ₀ t₀ t_nom x₀ x_obs
  let Φ := paramFlow f hv t₀
  have hΦ_full_cd : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
      (fun qt : (CoordinateSpace n × CoordinateSpace p) × ℝ ↦ Φ qt.2 qt.1.1 qt.1.2) :=
    hflow_cd.comp ((contDiff_const.prodMk contDiff_snd).prodMk contDiff_fst)
  have hslice_Φ : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
      (fun q : CoordinateSpace (n + p) × ℝ ↦ flowSlice Φ q.2 q.1) univ := by
    rw [show (fun q : CoordinateSpace (n + p) × ℝ ↦ flowSlice Φ q.2 q.1) =
        (fun qt : (CoordinateSpace n × CoordinateSpace p) × ℝ ↦ Φ qt.2 qt.1.1 qt.1.2) ∘
          (fun q : CoordinateSpace (n + p) × ℝ ↦ (((stateParamEquiv n p).symm q.1), q.2)) from
      funext fun q ↦ by simp [flowSlice_def]]
    exact (hΦ_full_cd.comp (((stateParamEquiv n p).symm.contDiff.comp contDiff_fst).prodMk
      contDiff_snd)).contDiffOn
  have hslice_e : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun q : CoordinateSpace (n + p) × ℝ ↦
      e (flowSlice Φ q.2 q.1) ((stateParamEquiv n p).symm q.1).2 q.2) univ :=
    (he_cd.comp (((contDiffOn_univ.mp hslice_Φ).prodMk (contDiff_snd.comp
      ((stateParamEquiv n p).symm.contDiff.comp contDiff_fst))).prodMk contDiff_snd)).contDiffOn
  have hΦt := hasDerivAt_paramFlow hv t₀ t_nom x₀ θ₀
  have he_diff_slice : DifferentiableAt ℝ (fun q : CoordinateSpace n × ℝ ↦ e q.1 θ₀ q.2)
      (Φ t_nom x₀ θ₀, t_nom) := (he_cd.comp
    ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)).differentiable (by simp) _
  have htrans' := htrans hv
  obtain ⟨hc, hi_inv, U, hU_open, hU_mem, ht_on, hF_on, he_zero⟩ :=
    exists_isOpen_contDiffOn_eventMap (k := ((k + 1 : ℕ) : WithTop ℕ∞)) (by simp) isOpen_univ
      (mem_univ _) hslice_e hslice_Φ hΦt he_diff_slice htrans'
  let t_star := eventTriggerTime Φ e x₀ θ₀ t_nom (by simp) hc hi_inv; let F := eventMap Φ t_star
  have hk_le : (k : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_succ k
  have hk_ne : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (Nat.succ_le_iff.mp hk).ne'
  have hF_salt := hasFDerivAt_eventMap (by simp) hc ((hΦ_full_cd.differentiable (by simp)) _)
    hΦt hi_inv
  refine ⟨K, hv, a, lam, hc, hi_inv, U, hflow_cd, ⟨hadj, hgx, hgθ⟩,
    ⟨hU_open, hU_mem, ht_on.of_le hk_le, hF_on.of_le hk_le, hF_on, he_zero, hF_salt⟩, ?_, ?_, ?_⟩
  · intro c_aug hc_aug_inv δx₀ δθ j
    have ht_eq : eventTriggerTime Φ e x₀ θ₀ t_nom hk_ne (hc.of_le hk_le) hi_inv = t_star := by
      simp only [t_star, eventTriggerTime_def, ContDiffAt.implicitFunction_def]
    have hnom := (isTransversalNominalEvent_iff Φ f e x₀ θ₀ t_nom).mp htrans' |>.1
    simpa only [ht_eq] using augmented_jet_inversion_eq_eventMapTaylorPoly hk_ne (hc.of_le hk_le)
      ((hΦ_full_cd.contDiffAt).of_le hk_le) hi_inv hnom hc_aug_inv δx₀ δθ j
  · exact fun {s δx₀ δθ} j {M} hs_open hs_conv hs_sub hz₀ hz₁ hM ↦
      abs_eventMap_sub_eventMapTaylorPoly_le j hs_open hs_conv hz₀ hz₁ (hF_on.mono hs_sub) hM
  · exact ⟨fun R ↦ analyticOnNhd_mvMgf hδz (integrable_exp_mul_norm_of_ae_mem_Icc hδz hbox R),
      fun j ↦ centralSecondMoment_eventMapTaylorPoly_eq_mvMgf_of_ae_mem_Icc k F x₀ θ₀ j hδz hbox⟩

/-- Specialization of `trainedAffineNeural_adjoint_ett_mgf_synthesis` for a scalar SIREN neural
event surface `sirenEventSurface net_ev`. -/
theorem trainedAffineNeural_sirenEvent_synthesis
    {Ω : Type*} [MeasurableSpace Ω] {n m p k : ℕ} (hk : 1 ≤ k)
    (A_lin : CoordinateSpace n →L[ℝ] CoordinateSpace n)
    (B_lin : CoordinateSpace m →L[ℝ] CoordinateSpace n)
    (C_lin : CoordinateSpace p →L[ℝ] CoordinateSpace n)
    (net : SirenNet n m) (net_ev : SirenNet n 1)
    (x₀ x_obs : CoordinateSpace n) (θ₀ : CoordinateSpace p) (t₀ t_nom : ℝ)
    (htrans : ∀ {K : ℝ≥0} (hv : LipschitzWith K (TauCeti.timeDependentSuspension
        (extendedParamField (trainedAffineNeuralField A_lin B_lin C_lin net)))),
      IsTransversalNominalEvent (paramFlow (trainedAffineNeuralField A_lin B_lin C_lin net) hv t₀)
        (trainedAffineNeuralField A_lin B_lin C_lin net)
        (fun x _ _ ↦ sirenEventSurface net_ev x) x₀ θ₀ t_nom)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (δz : Ω → CoordinateSpace (n + p))
    (hδz : AEMeasurable δz μ) {lo hi : Fin (n + p) → ℝ}
    (hbox : ∀ᵐ ω ∂μ, ∀ i : Fin (n + p), δz ω i ∈ Icc (lo i) (hi i)) :
    TrainedAffineSynthesisResult k A_lin B_lin C_lin net
      (fun x _ _ ↦ sirenEventSurface net_ev x) x₀ x_obs θ₀ t₀ t_nom μ δz :=
  trainedAffineNeural_adjoint_ett_mgf_synthesis hk A_lin B_lin C_lin net
    ((contDiff_sirenEventSurface net_ev _).comp (contDiff_fst.comp contDiff_fst))
    x₀ x_obs θ₀ t₀ t_nom htrans μ δz hδz hbox

end UnifiedSynthesis

/-! ### 3. Concrete Intended-Domain Witnesses Across All Four Paper Regimes -/

section IntendedDomainWitnesses

private lemma zeroParam_eventMap_contDiffOn {n : ℕ}
    {Φ : ℝ → CoordinateSpace n → CoordinateSpace 0 → CoordinateSpace n}
    {f : CoordinateSpace n → CoordinateSpace 0 → ℝ → CoordinateSpace n}
    {e : CoordinateSpace n → CoordinateSpace 0 → ℝ → ℝ} {x₀ : CoordinateSpace n} {t_nom : ℝ}
    (hΦ_cd : ContDiff ℝ 2 (fun q : CoordinateSpace (n + 0) × ℝ ↦ flowSlice Φ q.2 q.1))
    (he_cd : ContDiff ℝ 2 (fun q : (CoordinateSpace n × CoordinateSpace 0) × ℝ ↦
      e q.1.1 q.1.2 q.2))
    (hΦt : HasDerivAt (fun t ↦ Φ t x₀ 0) (f (Φ t_nom x₀ 0) 0 t_nom) t_nom)
    (htrans : IsTransversalNominalEvent Φ f e x₀ 0 t_nom) :
    ∃ (hc : ContDiffAt ℝ 2 (eventCondition Φ e) ((x₀, 0), t_nom))
      (hi_inv : (fderiv ℝ (eventCondition Φ e) ((x₀, 0), t_nom) ∘L
        ContinuousLinearMap.inr ℝ (CoordinateSpace n × CoordinateSpace 0) ℝ).IsInvertible)
      (U : Set (CoordinateSpace n × CoordinateSpace 0)),
      IsOpen U ∧ (x₀, 0) ∈ U ∧
        ContDiffOn ℝ 2 (eventTriggerTime Φ e x₀ 0 t_nom (by simp) hc hi_inv) U ∧
        ContDiffOn ℝ 2 (eventMap Φ (eventTriggerTime Φ e x₀ 0 t_nom (by simp) hc hi_inv)) U := by
  have he_slice : ContDiffOn ℝ 2 (fun q : CoordinateSpace (n + 0) × ℝ ↦
      e (flowSlice Φ q.2 q.1) ((stateParamEquiv n 0).symm q.1).2 q.2) univ :=
    (he_cd.comp ((hΦ_cd.prodMk (contDiff_snd.comp
      ((stateParamEquiv n 0).symm.contDiff.comp contDiff_fst))).prodMk contDiff_snd)).contDiffOn
  have he_da : DifferentiableAt ℝ (fun q : CoordinateSpace n × ℝ ↦ e q.1 0 q.2)
      (Φ t_nom x₀ 0, t_nom) :=
    (he_cd.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)).differentiable
      (by simp) _
  obtain ⟨hc, hi_inv, U, hU_open, hU_mem, ht_on, hF_on, _⟩ :=
    exists_isOpen_contDiffOn_eventMap (k := 2) (by simp) isOpen_univ (mem_univ _)
      he_slice hΦ_cd.contDiffOn hΦt he_da htrans
  exact ⟨hc, hi_inv, U, hU_open, hU_mem, ht_on, hF_on⟩

/-! #### Witness 1: Nonlinear SIREN NeuralODE + SIREN Event + Product Box MGF -/

/-- Nonzero SIREN dynamics network (`2 → 1 → 2`, `ω₀ = 30`) used in Witness 1. -/
def witness1DynNet : SirenNet 2 2 where
  hiddenDim := 1; ω₀ := SirenNet.defaultOmega0
  hidden := SirenChain.single ⟨!![0, 1], ![1]⟩; outWeight := ![![1], ![0]]; outBias := ![2, 0]

/-- Nonzero SIREN event surface network (`2 → 1 → 1`, `ω₀ = 30`) used in Witness 1. -/
noncomputable def witness1EvNet : SirenNet 2 1 where
  hiddenDim := 1; ω₀ := SirenNet.defaultOmega0
  hidden := SirenChain.single ⟨!![1, 0], ![-30 * (2 + Real.sin 1)]⟩
  outWeight := ![![1]]; outBias := ![0]

/-- Parameter-to-state coupling `p ↦ p 0 • single 0 1` used in Witness 1. -/
noncomputable def witness1Clin : CoordinateSpace 1 →L[ℝ] CoordinateSpace 2 :=
  (EuclideanSpace.proj (0 : Fin 1) : CoordinateSpace 1 →L[ℝ] ℝ).smulRight
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

private lemma witness1DynNet_eval (x : CoordinateSpace 2) :
    witness1DynNet.eval x = WithLp.toLp 2 ![2 + Real.sin (30 * x 1 + 1), 0] := by
  ext i; rw [SirenNet.eval_apply]; dsimp only [witness1DynNet]
  have h0 : (∑ j : Fin 1, ![![1], ![0]] 0 j * (SirenChain.eval SirenNet.defaultOmega0
      (SirenChain.single ⟨!![0, 1], ![1]⟩) x) j) + ![2, 0] 0 = 2 + Real.sin (30 * x 1 + 1) := by
    rw [SirenNet.defaultOmega0_def, Fin.sum_univ_one, SirenChain.eval_single,
      SirenLayer.eval_apply, Fin.sum_univ_two]; simp; ring
  fin_cases i <;> [exact h0; simp]

private lemma witness1EvNet_surface (x : CoordinateSpace 2) :
    sirenEventSurface witness1EvNet x = Real.sin (30 * x 0 - 30 * (2 + Real.sin 1)) := by
  rw [sirenEventSurface_apply, SirenNet.eval_apply]; dsimp only [witness1EvNet]
  change (∑ j : Fin 1, ![![1]] 0 j * (SirenChain.eval SirenNet.defaultOmega0 (SirenChain.single
    ⟨!![1, 0], ![-30 * (2 + Real.sin 1)]⟩) x) j) + ![0] 0 = _
  rw [SirenNet.defaultOmega0_def, Fin.sum_univ_one, SirenChain.eval_single,
    SirenLayer.eval_apply, Fin.sum_univ_two]; simp; ring_nf

private lemma hasDerivAt_two_add_sin (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 2 + Real.sin (30 * u + 1)) (30 * Real.cos (30 * s + 1)) s := by
  have hm : HasDerivAt (fun u : ℝ ↦ 30 * u + 1) 30 s :=
    (((hasDerivAt_id' s).const_mul 30).add_const 1).congr_deriv (by ring)
  have h1 := ((Real.hasDerivAt_sin (30 * s + 1)).comp s hm).const_add 2
  exact h1.congr_deriv (by ring)

private lemma witness1_paramFlow_closedForm {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension (extendedParamField
      (trainedAffineNeuralField 0 (ContinuousLinearMap.id ℝ _) witness1Clin witness1DynNet))))
    (t : ℝ) (x : CoordinateSpace 2) (p : CoordinateSpace 1) :
    paramFlow (trainedAffineNeuralField 0 (ContinuousLinearMap.id ℝ _)
        witness1Clin witness1DynNet) hv 0 t x p =
      WithLp.toLp 2 ![x 0 + t * (2 + Real.sin (30 * x 1 + 1) + p 0), x 1] := by
  let f := trainedAffineNeuralField 0 (ContinuousLinearMap.id ℝ _) witness1Clin witness1DynNet
  let dir : CoordinateSpace 2 := WithLp.toLp 2 ![2 + Real.sin (30 * x 1 + 1) + p 0, 0]
  let y : ℝ → CoordinateSpace 2 := fun u ↦ x + u • dir
  have hy_eq : ∀ u : ℝ, y u =
      WithLp.toLp 2 ![x 0 + u * (2 + Real.sin (30 * x 1 + 1) + p 0), x 1] := fun u ↦ by
    ext i; fin_cases i <;> simp [y, dir]
  have hf_y : ∀ u : ℝ, f (y u) p u = dir := fun u ↦ by
    have hy1 : y u 1 = x 1 := by rw [hy_eq u]; simp
    ext i; dsimp only [f]; rw [trainedAffineNeuralField_apply, affineNeuralVecField_apply,
      PiLp.add_apply, PiLp.add_apply, zero_apply, PiLp.zero_apply, zero_add,
      ContinuousLinearMap.id_apply, witness1DynNet_eval, hy1]
    fin_cases i <;> simp [witness1Clin, dir]
  have hy_deriv : ∀ u : ℝ, HasDerivAt (fun s ↦ (y s, p)) (extendedParamField f u (y u, p)) u :=
    fun u ↦ by
      have hy_d := (((hasDerivAt_id' u).smul_const dir).congr_deriv (one_smul ℝ _)).const_add x
      rw [extendedParamField_apply, hf_y u]; exact hy_d.prodMk (hasDerivAt_const u p)
  have heq := congrArg Prod.fst
    (TauCeti.eq_timeDependentFlow (extendedParamField f) hv hy_deriv 0 t)
  rw [show y 0 = x by simp [y]] at heq; rw [← hy_eq t]; simpa [paramFlow_def, f] using heq.symm

private lemma witness1_eventTotalDeriv {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension (extendedParamField
      (trainedAffineNeuralField 0 (ContinuousLinearMap.id ℝ _) witness1Clin witness1DynNet)))) :
    let f := trainedAffineNeuralField 0 (ContinuousLinearMap.id ℝ _) witness1Clin witness1DynNet
    let e : CoordinateSpace 2 → CoordinateSpace 1 → ℝ → ℝ :=
      fun x _ _ ↦ sirenEventSurface witness1EvNet x
    let Φ := paramFlow f hv 0
    eventTotalDeriv f e (Φ 1 0 0) 0 1 = 30 * (2 + Real.sin 1) ∧
      IsTransversalNominalEvent Φ f e 0 0 1 := by
  intro f e Φ
  have hnom : Φ 1 0 0 = WithLp.toLp 2 ![2 + Real.sin 1, 0] := by
    dsimp only [Φ, f]; rw [witness1_paramFlow_closedForm hv]; simp
  have hf_nom : f (Φ 1 0 0) 0 1 = WithLp.toLp 2 ![2 + Real.sin 1, 0] := by
    ext i; dsimp only [f]; rw [trainedAffineNeuralField_apply, affineNeuralVecField_apply,
      PiLp.add_apply, PiLp.add_apply, zero_apply, PiLp.zero_apply, zero_add,
      ContinuousLinearMap.id_apply, witness1DynNet_eval, hnom]; fin_cases i <;> simp [witness1Clin]
  have hed : eventTotalDeriv f e (Φ 1 0 0) 0 1 = 30 * (2 + Real.sin 1) := by
    rw [eventTotalDeriv_def]; let v_nom := f (Φ 1 0 0) 0 1
    have hcd := (contDiff_sirenEventSurface witness1EvNet 1).differentiable one_ne_zero (Φ 1 0 0)
    have hcd' : HasFDerivAt (sirenEventSurface witness1EvNet)
        (fderiv ℝ (sirenEventSurface witness1EvNet) (Φ 1 0 0)) (Φ 1 0 0 + (0 : ℝ) • v_nom) := by
      simpa using hcd.hasFDerivAt
    have hcomp := hcd'.comp_hasDerivAt (0 : ℝ) ((((hasDerivAt_id' (0 : ℝ)).smul_const
      v_nom).congr_deriv (one_smul ℝ _)).const_add (Φ 1 0 0))
    have heval : (sirenEventSurface witness1EvNet ∘ fun s : ℝ ↦ Φ 1 0 0 + s • v_nom) =
        fun s : ℝ ↦ Real.sin (30 * (2 + Real.sin 1) * s) := funext fun s ↦ by
      change sirenEventSurface witness1EvNet (Φ 1 0 0 + s • v_nom) = _
      rw [witness1EvNet_surface, show (Φ 1 0 0 + s • v_nom) 0 = (2 + Real.sin 1) +
        s * (2 + Real.sin 1) by rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hnom]
                                simp [v_nom, hf_nom]]; ring_nf
    have hm : HasDerivAt (fun s : ℝ ↦ 30 * (2 + Real.sin 1) * s) (30 * (2 + Real.sin 1)) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (30 * (2 + Real.sin 1))).congr_deriv (by ring)
    have hsin_d := (Real.hasDerivAt_sin (30 * (2 + Real.sin 1) * 0)).comp (0 : ℝ) hm
    rw [heval] at hcomp; change deriv (fun s ↦ e (Φ 1 0 0) 0 s) 1 +
      fderiv ℝ (sirenEventSurface witness1EvNet) (Φ 1 0 0) v_nom = _
    rw [show deriv (fun _ : ℝ ↦ e (Φ 1 0 0) 0 1) 1 = 0 by simp [e], zero_add, hcomp.unique hsin_d]
    simp
  refine ⟨hed, ?_⟩; rw [isTransversalNominalEvent_iff, hed]
  refine ⟨?_, (by linarith [Real.neg_one_le_sin 1] : 0 < 30 * (2 + Real.sin 1)).ne'⟩
  simp only [e, witness1EvNet_surface, hnom, Matrix.cons_val_zero]; ring_nf; simp

/-- **Witness 1 (Nonlinear SIREN NeuralODE + SIREN Neural Event Surface + Product Box MGF)**:
constructs nonzero `witness1DynNet : SirenNet 2 2` and `witness1EvNet : SirenNet 2 1` (`ω₀ = 30`),
proves the exact closed form of `paramFlow`, establishes `IsTransversalNominalEvent` at
`(0, 0, 1)` with `eventTotalDeriv = 30 * (2 + Real.sin 1) ≠ 0`, proves nontrivial sensitivity and
second derivatives, and instantiates `trainedAffineNeural_sirenEvent_synthesis` with
`productUniformBoxMeasure` on `[-1/10, 1/10]^3`. -/
theorem witness_nonlinearSiren_sirenEvent_boxSynthesis :
    let A_lin : CoordinateSpace 2 →L[ℝ] CoordinateSpace 2 := 0
    let B_lin := ContinuousLinearMap.id ℝ (CoordinateSpace 2)
    let f := trainedAffineNeuralField A_lin B_lin witness1Clin witness1DynNet
    let e : CoordinateSpace 2 → CoordinateSpace 1 → ℝ → ℝ :=
      fun x _ _ ↦ sirenEventSurface witness1EvNet x
    let lo : Fin (2 + 1) → ℝ := fun _ ↦ -1 / 10
    let hi : Fin (2 + 1) → ℝ := fun _ ↦ 1 / 10
    let μ := productUniformBoxMeasure lo hi
    witness1DynNet.eval 0 ≠ 0 ∧
      witness1EvNet.eval (WithLp.toLp 2 ![2 + Real.sin 1 + Real.pi / 60, 0]) ≠ 0 ∧
      IsProbabilityMeasure μ ∧
      (∀ {K : ℝ≥0} (hv : LipschitzWith K (TauCeti.timeDependentSuspension
        (extendedParamField f))) (t : ℝ) (x : CoordinateSpace 2) (p : CoordinateSpace 1),
        paramFlow f hv 0 t x p =
          WithLp.toLp 2 ![x 0 + t * (2 + Real.sin (30 * x 1 + 1) + p 0), x 1]) ∧
      (∃ (K : ℝ≥0) (hv : LipschitzWith K (TauCeti.timeDependentSuspension (extendedParamField f)))
        (a : ℝ → CoordinateSpace 2) (lam : ℝ → CoordinateSpace 1)
        (hc : ContDiffAt ℝ ((2 + 1 : ℕ) : WithTop ℕ∞)
          (eventCondition (paramFlow f hv 0) e) ((0, 0), 1))
        (hi_inv : (fderiv ℝ (eventCondition (paramFlow f hv 0) e) ((0, 0), 1) ∘L
          ContinuousLinearMap.inr ℝ (CoordinateSpace 2 × CoordinateSpace 1) ℝ).IsInvertible)
        (U : Set (CoordinateSpace 2 × CoordinateSpace 1)),
        let Φ := paramFlow f hv 0; let t_star := eventTriggerTime Φ e 0 0 1 (by simp) hc hi_inv
        let F := eventMap Φ t_star
        IsTransversalNominalEvent Φ f e 0 0 1 ∧
        eventTotalDeriv f e (Φ 1 0 0) 0 1 = 30 * (2 + Real.sin 1) ∧
        iteratedDeriv 2 (fun s : ℝ ↦ Φ 1 (s • EuclideanSpace.single 1 1) 0 0) 0 ≠ 0 ∧
        fderiv ℝ t_star (0, 0) (EuclideanSpace.single 1 1, 0) ≠ 0 ∧
        iteratedDeriv 2 (fun s : ℝ ↦ t_star (s • EuclideanSpace.single 1 1, 0)) 0 ≠ 0 ∧
        fderiv ℝ F (0, 0) (EuclideanSpace.single 1 1, 0) ≠ 0 ∧
        IsOpen U ∧ (0, 0) ∈ U ∧ ContDiffOn ℝ 2 F U ∧
        (∀ R : ℝ, AnalyticOnNhd ℝ (mvMgf μ (WithLp.toLp 2)) (Metric.ball 0 R)) ∧
        (∀ j : Fin 2, centralSecondMoment μ (fun ω ↦
            eventMapTaylorPoly 2 F 0 ((stateParamEquiv 2 1).symm (WithLp.toLp 2 ω)).1
              0 ((stateParamEquiv 2 1).symm (WithLp.toLp 2 ω)).2 j - F (0, 0) j) =
            (∑ γ ∈ multiIndexRangeSet (2 + 1) 2 (2 * 2),
              ettPolyPowCoeff (2 + 1) 2 (eventTransitionTensor F 0 0 j) 2 γ *
                multiIndexPartial γ (mvMgf μ (WithLp.toLp 2)) 0) -
            (∑ α ∈ ettMultiIndexSet (2 + 1) 2,
              eventTransitionTensor F 0 0 j α *
                multiIndexPartial α (mvMgf μ (WithLp.toLp 2)) 0) ^ 2)) := by
  dsimp only; let A_lin : CoordinateSpace 2 →L[ℝ] CoordinateSpace 2 := 0
  let B_lin := ContinuousLinearMap.id ℝ (CoordinateSpace 2)
  let f := trainedAffineNeuralField A_lin B_lin witness1Clin witness1DynNet
  let e : CoordinateSpace 2 → CoordinateSpace 1 → ℝ → ℝ :=
    fun x _ _ ↦ sirenEventSurface witness1EvNet x
  let lo : Fin (2 + 1) → ℝ := fun _ ↦ -1 / 10; let hi : Fin (2 + 1) → ℝ := fun _ ↦ 1 / 10
  let μ := productUniformBoxMeasure lo hi
  have hprob :=
    isProbabilityMeasure_productUniformBoxMeasure (lo := lo) (hi := hi) fun _ ↦ by norm_num
  have hdyn_ne : witness1DynNet.eval 0 ≠ 0 := by
    intro h0; have hv0 := congrArg (fun v : CoordinateSpace 2 ↦ v 0) h0
    rw [witness1DynNet_eval] at hv0; simp only [Matrix.cons_val_zero] at hv0
    linarith [Real.neg_one_le_sin (30 * (0 : CoordinateSpace 2) 1 + 1),
      show (0 : CoordinateSpace 2) 0 = 0 from rfl]
  have hev_ne : witness1EvNet.eval (WithLp.toLp 2 ![2 + Real.sin 1 + Real.pi / 60, 0]) ≠ 0 := by
    intro h0; have hv0 := congrArg (fun v : CoordinateSpace 1 ↦ v 0) h0
    have hs : sirenEventSurface witness1EvNet
        (WithLp.toLp 2 ![2 + Real.sin 1 + Real.pi / 60, 0]) = 0 := by
      rw [sirenEventSurface_apply, hv0]; rfl
    rw [witness1EvNet_surface, show 30 * (WithLp.toLp 2 ![2 + Real.sin 1 + Real.pi / 60, 0] :
        CoordinateSpace 2) 0 - 30 * (2 + Real.sin 1) = Real.pi / 2 by simp; ring,
      Real.sin_pi_div_two] at hs; norm_num at hs
  have hclosed : ∀ {K : ℝ≥0} (hv : LipschitzWith K (TauCeti.timeDependentSuspension
      (extendedParamField f))) (t : ℝ) (x : CoordinateSpace 2) (p : CoordinateSpace 1),
      paramFlow f hv 0 t x p =
        WithLp.toLp 2 ![x 0 + t * (2 + Real.sin (30 * x 1 + 1) + p 0), x 1] :=
    fun hv t x p ↦ witness1_paramFlow_closedForm hv t x p
  have htrans : ∀ {K : ℝ≥0} (hv : LipschitzWith K (TauCeti.timeDependentSuspension
      (extendedParamField f))), IsTransversalNominalEvent (paramFlow f hv 0) f e 0 0 1 :=
    fun hv ↦ (witness1_eventTotalDeriv hv).2
  have hbox : ∀ᵐ ω ∂μ, ∀ i : Fin (2 + 1),
      (WithLp.toLp 2 ω : CoordinateSpace 3) i ∈ Icc (lo i) (hi i) := by
    filter_upwards [ae_mem_box_productUniformBoxMeasure lo hi] with ω hω i
    simpa [PiLp.toLp_apply] using hω i
  obtain ⟨K, hv, a, lam, hc, hi_inv, U, _, _, ⟨hU_open, hU_mem, _, hF_on, _, _, hF_salt⟩,
      _, _, ⟨hmgf_an, hmgf_mom⟩⟩ := trainedAffineNeural_sirenEvent_synthesis (k := 2) (by decide)
    A_lin B_lin witness1Clin witness1DynNet witness1EvNet 0 0 0 0 1 htrans μ (WithLp.toLp 2)
    ((WithLp.measurable_toLp 2 (Fin 3 → ℝ)).aemeasurable) hbox
  let Φ := paramFlow f hv 0; let t_star := eventTriggerTime Φ e 0 0 1 (by simp) hc hi_inv
  let F := eventMap Φ t_star; obtain ⟨hed_hv, htrans_hv⟩ := witness1_eventTotalDeriv hv
  have hsin_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hm0 : HasDerivAt (fun u : ℝ ↦ 30 * u + 1) 30 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_mul 30).add_const 1).congr_deriv (by ring)
  have hPhi_d2 : iteratedDeriv 2 (fun s : ℝ ↦ Φ 1 (s • EuclideanSpace.single 1 1) 0 0) 0 ≠ 0 := by
    have hslice : (fun s : ℝ ↦ Φ 1 (s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 0) =
        fun s : ℝ ↦ 2 + Real.sin (30 * s + 1) :=
      funext fun s ↦ by dsimp only [Φ]; rw [hclosed hv]; simp
    have h1 : deriv (fun s : ℝ ↦ 2 + Real.sin (30 * s + 1)) =
        fun s : ℝ ↦ 30 * Real.cos (30 * s + 1) := funext fun s ↦ (hasDerivAt_two_add_sin s).deriv
    have h2_0 := ((Real.hasDerivAt_cos (30 * (0 : ℝ) + 1)).comp (0 : ℝ) hm0).const_mul 30
    have h2 : HasDerivAt (fun s : ℝ ↦ 30 * Real.cos (30 * s + 1))
        (30 * (-Real.sin (30 * (0 : ℝ) + 1) * 30)) 0 := h2_0.congr_deriv rfl
    rw [hslice, iteratedDeriv_succ, iteratedDeriv_one, h1, h2.deriv]
    simp only [mul_zero, zero_add]; linarith
  let r : CoordinateSpace 2 × CoordinateSpace 1 → ℝ :=
    fun q ↦ (2 + Real.sin 1 - q.1 0) / (2 + Real.sin (30 * q.1 1 + 1) + q.2 0)
  have hden1 : 0 < 2 + Real.sin 1 := by linarith
  have ht_ev : t_star =ᶠ[𝓝 (0, 0)] r := by
    have hden0 : 0 < 2 + Real.sin (30 * (0 : CoordinateSpace 2) 1 + 1) +
        (0 : CoordinateSpace 1) 0 := by simpa using hden1
    have hc_den : ContinuousAt (fun q : CoordinateSpace 2 × CoordinateSpace 1 ↦
        2 + Real.sin (30 * q.1 1 + 1) + q.2 0) (0, 0) :=
      (continuousAt_const.add (Real.continuous_sin.continuousAt.comp ((continuousAt_const.mul
        ((EuclideanSpace.proj (1 : Fin 2) : _ →L[ℝ] ℝ).continuous.continuousAt.comp
          continuousAt_fst)).add continuousAt_const))).add ((EuclideanSpace.proj (0 : Fin 1) :
        _ →L[ℝ] ℝ).continuous.continuousAt.comp continuousAt_snd)
    have hr_cont : ContinuousAt r (0, 0) := (continuousAt_const.sub ((EuclideanSpace.proj
      (0 : Fin 2) : _ →L[ℝ] ℝ).continuous.continuousAt.comp continuousAt_fst)).div hc_den hden0.ne'
    have hr0 : r (0, 0) = 1 := by
      dsimp only [r]; simp only [PiLp.zero_apply, sub_zero, mul_zero, zero_add, add_zero]
      exact div_self hden1.ne'
    have htend : Tendsto (fun q ↦ (q, r q)) (𝓝 (0, 0)) (𝓝 ((0, 0), 1)) := by
      simpa only [hr0, id_eq] using (continuousAt_id.prodMk hr_cont).tendsto
    filter_upwards [hc_den.eventually (lt_mem_nhds hden0), htend.eventually
      (eventually_eq_eventTriggerTime_iff (by simp) hc hi_inv
        ((isTransversalNominalEvent_iff Φ f e 0 0 1).mp htrans_hv).1)] with q hq_den hq_iff
    have hzero : e (Φ (r q) q.1 q.2) q.2 (r q) = 0 := by
      dsimp only [Φ]; rw [hclosed hv]; simp only [e, witness1EvNet_surface, Matrix.cons_val_zero]
      rw [show q.1 0 + r q * (2 + Real.sin (30 * q.1 1 + 1) + q.2 0) = 2 + Real.sin 1 by
        dsimp only [r]; field_simp [hq_den.ne']; ring]; ring_nf; simp
    exact (hq_iff.mp hzero).symm
  let g : ℝ → ℝ := fun s ↦ (2 + Real.sin 1) / (2 + Real.sin (30 * s + 1))
  have hg_eq : (fun s : ℝ ↦ t_star (s • EuclideanSpace.single 1 1, 0)) =ᶠ[𝓝 0] g := by
    have ht0 : Tendsto (fun s : ℝ ↦ (s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
        (0 : CoordinateSpace 1))) (𝓝 0) (𝓝 (0, 0)) := by
      simpa [nhds_prod_eq] using
        (continuousAt_id.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).prodMk
          (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : CoordinateSpace 1)) (𝓝 0) (𝓝 0))
    filter_upwards [ht0.eventually ht_ev] with s hs; simpa [r, g] using hs
  have hline_0 : HasDerivAt (fun s : ℝ ↦ (s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
      (0 : CoordinateSpace 1))) (EuclideanSpace.single 1 1, 0) (0 : ℝ) :=
    (((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).congr_deriv
      (one_smul ℝ _)).prodMk (hasDerivAt_const 0 (0 : CoordinateSpace 1))
  have ht_d1 : fderiv ℝ t_star (0, 0) (EuclideanSpace.single 1 1, 0) ≠ 0 := by
    have ht_diff : DifferentiableAt ℝ t_star (0, 0) := by
      dsimp only [t_star]; rw [eventTriggerTime_def]
      exact (hc.contDiffAt_implicitFunction (by simp) hi_inv).differentiableAt (by simp)
    have hdiff' : HasFDerivAt t_star (fderiv ℝ t_star (0, 0)) ((0 : ℝ) •
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ), (0 : CoordinateSpace 1)) := by
      simpa using ht_diff.hasFDerivAt
    have hcomp : HasDerivAt g (fderiv ℝ t_star (0, 0) (EuclideanSpace.single 1 1, 0)) 0 :=
      (hdiff'.comp_hasDerivAt (0 : ℝ) hline_0).congr_of_eventuallyEq hg_eq.symm
    rw [hcomp.unique ((hasDerivAt_const (0 : ℝ) (2 + Real.sin 1)).fun_div
      (hasDerivAt_two_add_sin 0) (by simpa using hden1.ne'))]
    have hcos_pos : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    simp only [mul_zero, zero_add, zero_mul, zero_sub]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hden1.ne' (mul_ne_zero (by norm_num)
      hcos_pos.ne'))) (pow_ne_zero 2 hden1.ne')
  have ht_d2 : iteratedDeriv 2 (fun s : ℝ ↦ t_star (s • EuclideanSpace.single 1 1, 0)) 0 ≠ 0 := by
    have hden_ev : ∀ᶠ s : ℝ in 𝓝 0, 0 < 2 + Real.sin (30 * s + 1) := (by fun_prop : ContinuousAt
      (fun s : ℝ ↦ 2 + Real.sin (30 * s + 1)) 0).eventually (lt_mem_nhds (by simpa using hden1))
    have hderiv_ev : deriv g =ᶠ[𝓝 0] fun s : ℝ ↦
        -(2 + Real.sin 1) * (30 * Real.cos (30 * s + 1)) / (2 + Real.sin (30 * s + 1)) ^ 2 := by
      filter_upwards [hden_ev] with s hs
      rw [((hasDerivAt_const s (2 + Real.sin 1)).fun_div (hasDerivAt_two_add_sin s) hs.ne').deriv]
      ring
    have hnum : HasDerivAt (fun s : ℝ ↦ -(2 + Real.sin 1) * (30 * Real.cos (30 * s + 1)))
        (-(2 + Real.sin 1) * (30 * (-Real.sin (30 * 0 + 1) * 30))) 0 :=
      ((((Real.hasDerivAt_cos (30 * (0 : ℝ) + 1)).comp (0 : ℝ) hm0).const_mul 30).const_mul
        (-(2 + Real.sin 1))).congr_deriv (by ring)
    have hd2_g := hnum.fun_div ((hasDerivAt_two_add_sin 0).pow 2)
      (by simpa using pow_ne_zero 2 hden1.ne')
    rw [iteratedDeriv_succ, iteratedDeriv_one, ((hg_eq.deriv).trans hderiv_ev).deriv_eq]
    change deriv (fun y : ℝ ↦ -(2 + Real.sin 1) * (30 * Real.cos (30 * y + 1)) /
      ((fun u : ℝ ↦ 2 + Real.sin (30 * u + 1)) ^ 2) y) 0 ≠ 0
    rw [hd2_g.deriv, show ((-(2 + Real.sin 1) * (30 * (-Real.sin (30 * (0 : ℝ) + 1) * 30)) *
            ((fun u : ℝ ↦ 2 + Real.sin (30 * u + 1)) ^ 2) 0 - -(2 + Real.sin 1) * (30 * Real.cos
          (30 * (0 : ℝ) + 1)) * ((2 : ℕ) * (2 + Real.sin (30 * (0 : ℝ) + 1)) ^ (2 - 1) *
          (30 * Real.cos (30 * (0 : ℝ) + 1)))) / (((fun u : ℝ ↦ 2 + Real.sin (30 * u + 1)) ^ 2) 0)
          ^ 2) = 900 * (2 + Real.sin 1) ^ 2 * (Real.sin 1 * (2 + Real.sin 1) + 2 * Real.cos 1 ^ 2) /
          (2 + Real.sin 1) ^ 4 by
      simp only [Pi.pow_apply, mul_zero, zero_add, Nat.cast_ofNat,
        Nat.add_one_sub_one, pow_one]; ring]
    exact div_ne_zero (by positivity : (0 : ℝ) < 900 * (2 + Real.sin 1) ^ 2 *
      (Real.sin 1 * (2 + Real.sin 1) + 2 * Real.cos 1 ^ 2)).ne' (pow_ne_zero 4 hden1.ne')
  have hF_d1 : fderiv ℝ F (0, 0) (EuclideanSpace.single 1 1, 0) ≠ 0 := by
    have hcoord : fderiv ℝ F (0, 0) (EuclideanSpace.single 1 1, 0) 1 = 1 := by
      rw [hF_salt.fderiv]; simp only [add_apply, PiLp.add_apply,
        ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul]
      have hfn1 : f (Φ 1 0 0) 0 1 1 = 0 := by
        dsimp only [f]; rw [trainedAffineNeuralField_apply, affineNeuralVecField_apply,
          PiLp.add_apply, PiLp.add_apply, zero_apply, PiLp.zero_apply, zero_add,
          ContinuousLinearMap.id_apply, witness1DynNet_eval]; simp
      let Φ₁ : CoordinateSpace 2 × CoordinateSpace 1 → CoordinateSpace 2 := fun q ↦ Φ 1 q.1 q.2
      have hcd_q : DifferentiableAt ℝ Φ₁ (0, 0) := by
        rw [show Φ₁ = fun q ↦ (q.1 0 + 1 * (2 + Real.sin (30 * q.1 1 + 1) + q.2 0)) •
              EuclideanSpace.single 0 1 + q.1 1 • EuclideanSpace.single 1 1 from funext fun q ↦ by
            dsimp only [Φ₁, Φ]; rw [hclosed hv 1 q.1 q.2]; ext i; fin_cases i <;> simp]
        have hq0 := (EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ).contDiff.comp
          (contDiff_fst : ContDiff ℝ 1 (Prod.fst : CoordinateSpace 2 × CoordinateSpace 1 → _))
        have hq1 := (EuclideanSpace.proj (1 : Fin 2) : _ →L[ℝ] ℝ).contDiff.comp
          (contDiff_fst : ContDiff ℝ 1 (Prod.fst : CoordinateSpace 2 × CoordinateSpace 1 → _))
        have hp0 := (EuclideanSpace.proj (0 : Fin 1) : _ →L[ℝ] ℝ).contDiff.comp
          (contDiff_snd : ContDiff ℝ 1 (Prod.snd : CoordinateSpace 2 × CoordinateSpace 1 → _))
        exact (((hq0.add (contDiff_const.mul ((contDiff_const.add
          ((contDiff_const.mul hq1).add contDiff_const).sin).add hp0))).smul contDiff_const).add
          (hq1.smul contDiff_const)).differentiable one_ne_zero _
      have hcd_q0 : HasFDerivAt Φ₁ (fderiv ℝ Φ₁ (0, 0))
          ((0 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ), (0 : CoordinateSpace 1)) := by
        simpa only [zero_smul] using hcd_q.hasFDerivAt
      have hline_vec := hcd_q0.comp_hasDerivAt (0 : ℝ) hline_0
      have hline_coord := ((EuclideanSpace.proj (1 : Fin 2) :
        CoordinateSpace 2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline_vec)
      have heval : (fun s : ℝ ↦ Φ₁ (s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ), 0) 1) =
          fun s : ℝ ↦ s := funext fun s ↦ by dsimp only [Φ₁, Φ]; rw [hclosed hv]; simp
      have hPhi1 := (hline_coord.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
        (congrFun heval s).symm)).unique (hasDerivAt_id' (0 : ℝ))
      rw [hfn1, mul_zero, add_zero]; simpa only [Φ₁, PiLp.proj_apply] using hPhi1
    intro h0; have h01 := congrArg (fun v : CoordinateSpace 2 ↦ v 1) h0
    rw [hcoord] at h01; norm_num at h01
  exact ⟨hdyn_ne, hev_ne, hprob, hclosed, K, hv, a, lam, hc, hi_inv, U, htrans_hv, hed_hv,
    hPhi_d2, ht_d1, ht_d2, hF_d1, hU_open, hU_mem, hF_on, hmgf_an, hmgf_mom⟩

/-! #### Witness 2: 6D Hamiltonian NeuralODE + Energy Conservation + Spherical Event -/

/-- Base Hamiltonian `H_base(q, p) = p₀ + ½ ‖q‖²` on `CoordinateSpace 3 × CoordinateSpace 3`. -/
noncomputable def witness2BaseH (qp : CoordinateSpace 3 × CoordinateSpace 3) : ℝ :=
  qp.2 0 + (1 / 2 : ℝ) * ‖qp.1‖ ^ 2

/-- Hidden SIREN layer (`6 → 1`) coupling all 6 phase-space coordinates in Witness 2. -/
def witness2Layer : SirenLayer (3 + 3) 1 where weight := Matrix.of fun _ _ ↦ (1 : ℝ); bias := 0

/-- Nonzero SIREN perturbation `N_H : CoordinateSpace 6 → CoordinateSpace 1` (`ω₀ = 30`). -/
noncomputable def witness2NetH : SirenNet (3 + 3) 1 where
  hiddenDim := 1; ω₀ := SirenNet.defaultOmega0
  hidden := SirenChain.single witness2Layer; outWeight := ![![1 / 1000]]; outBias := 0

private noncomputable def witness2PreActLin : (CoordinateSpace 3 × CoordinateSpace 3) →L[ℝ] ℝ :=
  (30 : ℝ) • ((∑ l : Fin 3, (EuclideanSpace.proj l : CoordinateSpace 3 →L[ℝ] ℝ)).comp
      (ContinuousLinearMap.fst ℝ _ _) +
    (∑ l : Fin 3, (EuclideanSpace.proj l : CoordinateSpace 3 →L[ℝ] ℝ)).comp
      (ContinuousLinearMap.snd ℝ _ _))

private noncomputable def witness2GradVec : CoordinateSpace 3 :=
  WithLp.toLp 2 fun _ ↦ (30 / 1000 : ℝ)

private lemma witness2NetH_eval_concat (q p : CoordinateSpace 3) :
    (witness2NetH.eval (concatCoords q p)) 0 =
      (1 / 1000 : ℝ) * Real.sin (witness2PreActLin (q, p)) := by
  rw [SirenNet.eval_apply]; dsimp only [witness2NetH]
  change (∑ j : Fin 1, ![![1 / 1000]] 0 j * (SirenChain.eval SirenNet.defaultOmega0
    (SirenChain.single witness2Layer) (concatCoords q p)) j) + 0 = _
  rw [SirenNet.defaultOmega0_def, Fin.sum_univ_one, SirenChain.eval_single,
    SirenLayer.eval_apply, Fin.sum_univ_add]
  simp [witness2Layer, witness2PreActLin, concatCoords_castAdd, concatCoords_natAdd, mul_add]

private lemma witness2_hamiltonianNeuralField_eq (q p : CoordinateSpace 3) :
    hamiltonianNeuralField witness2BaseH witness2NetH (q, p) =
      (EuclideanSpace.single 0 1 + Real.cos (witness2PreActLin (q, p)) • witness2GradVec,
       -(q + Real.cos (witness2PreActLin (q, p)) • witness2GradVec)) := by
  let c3 : CoordinateSpace 3 := WithLp.toLp 2 fun _ ↦ (30 : ℝ)
  have hinner3 : ∀ v : CoordinateSpace 3, ⟪c3, v⟫_ℝ = 30 * ∑ l : Fin 3, v l := fun v ↦ by
    rw [PiLp.inner_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by simp [c3]; ring
  have hsin_grad : ∀ (v : CoordinateSpace 3) (c0 : ℝ),
      HasFDerivAt (fun y : CoordinateSpace 3 ↦ (1 / 1000 : ℝ) * Real.sin (⟪c3, y⟫_ℝ + c0))
        (innerSL ℝ (Real.cos (⟪c3, v⟫_ℝ + c0) • witness2GradVec)) v := fun v c0 ↦ by
    have hdu : HasFDerivAt (fun y : CoordinateSpace 3 ↦ ⟪c3, y⟫_ℝ + c0) (innerSL ℝ c3) v :=
      ((show (fun y : CoordinateSpace 3 ↦ ⟪c3, y⟫_ℝ) = innerSL ℝ c3 from
        funext fun y ↦ (innerSL_apply_apply ℝ c3 y).symm) ▸ (innerSL ℝ c3).hasFDerivAt).add_const _
    refine (((Real.hasDerivAt_sin (⟪c3, v⟫_ℝ + c0)).comp_hasFDerivAt v hdu).const_mul
      (1 / 1000 : ℝ)).congr_fderiv ?_
    ext1 w; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, c3, witness2GradVec, PiLp.smul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hp_fderiv : fderiv ℝ (fun p' ↦ neuralTotalHamiltonian witness2BaseH witness2NetH (q, p')) p =
      innerSL ℝ (EuclideanSpace.single 0 1 +
        Real.cos (witness2PreActLin (q, p)) • witness2GradVec) := by
    have hp0 : HasFDerivAt (fun p' : CoordinateSpace 3 ↦ p' 0 + (1 / 2 : ℝ) * ‖q‖ ^ 2)
        (innerSL ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) p :=
      ((show (fun p' : CoordinateSpace 3 ↦ p' 0) = innerSL ℝ (EuclideanSpace.single (0 : Fin 3) 1)
          from funext fun p' ↦ by simp [innerSL_apply_apply, EuclideanSpace.inner_single_left]) ▸
        (innerSL ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).hasFDerivAt).add_const _
    rw [show (fun p' ↦ neuralTotalHamiltonian witness2BaseH witness2NetH (q, p')) = fun p' ↦
        (p' 0 + (1 / 2 : ℝ) * ‖q‖ ^ 2) + (1 / 1000 : ℝ) * Real.sin (⟪c3, p'⟫_ℝ + 30 * ∑ l, q l)
        from funext fun p' ↦ by rw [neuralTotalHamiltonian_apply, witness2BaseH,
          witness2NetH_eval_concat]; simp [witness2PreActLin, hinner3, add_comm],
      (hp0.fun_add (hsin_grad p (30 * ∑ l : Fin 3, q l))).fderiv]
    ext1 w; simp [witness2PreActLin, hinner3, add_comm]
  have hq_fderiv : fderiv ℝ (fun q' ↦ neuralTotalHamiltonian witness2BaseH witness2NetH (q', p)) q =
      innerSL ℝ (q + Real.cos (witness2PreActLin (q, p)) • witness2GradVec) := by
    have hq0 : HasFDerivAt (fun q' : CoordinateSpace 3 ↦ p 0 + (1 / 2 : ℝ) * ‖q'‖ ^ 2)
        (innerSL ℝ q) q := (((hasFDerivAt_id q).norm_sq.const_mul (1 / 2 : ℝ)).const_add
        (p 0)).congr_fderiv (by ext1 v; simp [smul_eq_mul])
    rw [show (fun q' ↦ neuralTotalHamiltonian witness2BaseH witness2NetH (q', p)) = fun q' ↦
        (p 0 + (1 / 2 : ℝ) * ‖q'‖ ^ 2) + (1 / 1000 : ℝ) * Real.sin (⟪c3, q'⟫_ℝ + 30 * ∑ l, p l)
        from funext fun q' ↦ by rw [neuralTotalHamiltonian_apply, witness2BaseH,
          witness2NetH_eval_concat]; simp [witness2PreActLin, hinner3],
      (hq0.fun_add (hsin_grad q (30 * ∑ l : Fin 3, p l))).fderiv]
    ext1 w; simp [witness2PreActLin, hinner3]
  have hdual : ∀ v : CoordinateSpace 3, (InnerProductSpace.toDual ℝ (CoordinateSpace 3)).symm
      (innerSL ℝ v) = v := fun v ↦ (InnerProductSpace.toDual ℝ _).symm_apply_eq.mpr rfl
  rw [hamiltonianNeuralField_apply, hp_fderiv, hq_fderiv, hdual, hdual]

private lemma witness2_hamiltonianNeuralField_lipschitz :
    ∃ K : ℝ≥0, LipschitzWith K (hamiltonianNeuralField witness2BaseH witness2NetH) := by
  let L : ℝ := 1 + ‖witness2PreActLin‖ * ‖witness2GradVec‖
  refine ⟨⟨L, by positivity⟩, LipschitzWith.of_dist_le_mul fun qp₁ qp₂ ↦ ?_⟩
  have hcos : ‖Real.cos (witness2PreActLin qp₁) • witness2GradVec -
      Real.cos (witness2PreActLin qp₂) • witness2GradVec‖ ≤
      ‖witness2PreActLin‖ * ‖witness2GradVec‖ * dist qp₁ qp₂ := by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have hl := (Real.lipschitzWith_cos.comp witness2PreActLin.lipschitzWith).dist_le_mul qp₁ qp₂
    rw [Function.comp_apply, Function.comp_apply, Real.dist_eq, NNReal.coe_mul, NNReal.coe_one,
      one_mul, coe_nnNorm] at hl
    exact (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans_eq (by ring)
  rw [witness2_hamiltonianNeuralField_eq, witness2_hamiltonianNeuralField_eq, Prod.dist_eq]
  refine max_le ?_ ?_
  · rw [dist_eq_norm, add_sub_add_left_eq_sub]
    exact hcos.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) dist_nonneg)
  · rw [dist_eq_norm, show -(qp₁.1 + Real.cos (witness2PreActLin qp₁) • witness2GradVec) -
        -(qp₂.1 + Real.cos (witness2PreActLin qp₂) • witness2GradVec) = -(qp₁.1 - qp₂.1) -
        (Real.cos (witness2PreActLin qp₁) • witness2GradVec -
          Real.cos (witness2PreActLin qp₂) • witness2GradVec) by abel]
    calc ‖-(qp₁.1 - qp₂.1) - _‖ ≤ ‖-(qp₁.1 - qp₂.1)‖ + ‖Real.cos (witness2PreActLin qp₁) •
            witness2GradVec - Real.cos (witness2PreActLin qp₂) • witness2GradVec‖ := norm_sub_le _ _
      _ ≤ 1 * dist qp₁ qp₂ + ‖witness2PreActLin‖ * ‖witness2GradVec‖ * dist qp₁ qp₂ := by
          rw [one_mul]; refine add_le_add ?_ hcos
          rw [norm_neg, ← dist_eq_norm]; exact le_max_left _ _
      _ = L * dist qp₁ qp₂ := by dsimp only [L]; ring

/-- **Witness 2 (`n = 6`, `d = 3` Hamiltonian NeuralODE + Energy Conservation + Spherical Event)**:
constructs `witness2BaseH` and nonzero `witness2NetH : SirenNet (3 + 3) 1`, proves
`ContDiff ℝ ⊤` and global `LipschitzWith` for `hamiltonianNeuralField`, verifies energy
conservation on `[0, 1]`, and establishes `IsTransversalNominalEvent` and `C^2` `eventMap`. -/
theorem witness_hamiltonianNeural_sphericalEvent :
    let v_H := hamiltonianNeuralField witness2BaseH witness2NetH
    witness2NetH.eval (WithLp.toLp 2 ![Real.pi / 60, 0, 0, 0, 0, 0]) ≠ 0 ∧
      ContDiff ℝ ⊤ v_H ∧ ∃ (K : ℝ≥0) (hv : LipschitzWith K v_H),
        let flow_H := TauCeti.flowOfLipschitz v_H hv
        let Φ₆ : ℝ → CoordinateSpace 6 → CoordinateSpace 0 → CoordinateSpace 6 :=
          fun t x _ ↦ stateParamEquiv 3 3 (flow_H t ((stateParamEquiv 3 3).symm x))
        let f₆ : CoordinateSpace 6 → CoordinateSpace 0 → ℝ → CoordinateSpace 6 :=
          fun x _ _ ↦ stateParamEquiv 3 3 (v_H ((stateParamEquiv 3 3).symm x))
        let piPos : CoordinateSpace 6 →L[ℝ] CoordinateSpace 3 :=
          (ContinuousLinearMap.fst ℝ (CoordinateSpace 3) (CoordinateSpace 3)).comp
            ((stateParamEquiv 3 3).symm : _ →L[ℝ] _)
        let R : ℝ := ‖piPos (Φ₆ 1 0 0)‖
        0 < R ∧
        (∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
          neuralTotalHamiltonian witness2BaseH witness2NetH (flow_H t₁ (0, 0)) =
            neuralTotalHamiltonian witness2BaseH witness2NetH (flow_H t₂ (0, 0))) ∧
        IsTransversalNominalEvent Φ₆ f₆ (sphericalEvent (p := 0) piPos 0 R) 0 0 1 ∧
        (∃ (hc : ContDiffAt ℝ 2 (eventCondition Φ₆ (sphericalEvent (p := 0) piPos 0 R)) ((0, 0), 1))
          (hi_inv : (fderiv ℝ (eventCondition Φ₆ (sphericalEvent (p := 0) piPos 0 R))
            ((0, 0), 1) ∘L ContinuousLinearMap.inr ℝ
              (CoordinateSpace 6 × CoordinateSpace 0) ℝ).IsInvertible)
          (U : Set (CoordinateSpace 6 × CoordinateSpace 0)),
          IsOpen U ∧ (0, 0) ∈ U ∧
            ContDiffOn ℝ 2 (eventTriggerTime Φ₆ (sphericalEvent (p := 0) piPos 0 R)
              0 0 1 (by simp) hc hi_inv) U ∧
            ContDiffOn ℝ 2 (eventMap Φ₆ (eventTriggerTime Φ₆ (sphericalEvent (p := 0) piPos 0 R)
              0 0 1 (by simp) hc hi_inv)) U) := by
  dsimp only; let v_H := hamiltonianNeuralField witness2BaseH witness2NetH
  have hnet_ne : witness2NetH.eval (WithLp.toLp 2 ![Real.pi / 60, 0, 0, 0, 0, 0]) ≠ 0 := by
    intro h0; have hv0 := congrArg (fun v : CoordinateSpace 1 ↦ v 0) h0
    rw [show WithLp.toLp 2 ![Real.pi / 60, 0, 0, 0, 0, 0] = concatCoords
        (WithLp.toLp 2 ![Real.pi / 60, 0, 0]) (0 : CoordinateSpace 3) from by
        ext i; fin_cases i <;> rfl, witness2NetH_eval_concat, show witness2PreActLin
        (WithLp.toLp 2 ![Real.pi / 60, 0, 0], 0) = Real.pi / 2 by
        simp [witness2PreActLin, Fin.sum_univ_three]; ring, Real.sin_pi_div_two, mul_one] at hv0
    change (1 / 1000 : ℝ) = 0 at hv0; norm_num at hv0
  have hbase_cd : ContDiff ℝ (⊤ + 1) witness2BaseH := by
    have h1 := (EuclideanSpace.proj (0 : Fin 3) : _ →L[ℝ] ℝ).contDiff.comp (contDiff_snd :
      ContDiff ℝ ⊤ (Prod.snd : CoordinateSpace 3 × CoordinateSpace 3 → _))
    change ContDiff ℝ (⊤ + 1) (fun qp : CoordinateSpace 3 × CoordinateSpace 3 ↦
      qp.2 0 + (1 / 2 : ℝ) * ‖qp.1‖ ^ 2)
    exact (h1.add (contDiff_const.mul (contDiff_fst.norm_sq ℝ))).of_le le_top
  have hcd_v : ContDiff ℝ ⊤ v_H := contDiff_hamiltonianNeuralField witness2NetH hbase_cd
  obtain ⟨K, hv⟩ := witness2_hamiltonianNeuralField_lipschitz
  let flow_H := TauCeti.flowOfLipschitz v_H hv
  let Φ₆ : ℝ → CoordinateSpace 6 → CoordinateSpace 0 → CoordinateSpace 6 :=
    fun t x _ ↦ stateParamEquiv 3 3 (flow_H t ((stateParamEquiv 3 3).symm x))
  let f₆ : CoordinateSpace 6 → CoordinateSpace 0 → ℝ → CoordinateSpace 6 :=
    fun x _ _ ↦ stateParamEquiv 3 3 (v_H ((stateParamEquiv 3 3).symm x))
  let piPos : CoordinateSpace 6 →L[ℝ] CoordinateSpace 3 := (ContinuousLinearMap.fst ℝ
    (CoordinateSpace 3) (CoordinateSpace 3)).comp ((stateParamEquiv 3 3).symm : _ →L[ℝ] _)
  let R : ℝ := ‖piPos (Φ₆ 1 0 0)‖
  have h_energy : ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
      neuralTotalHamiltonian witness2BaseH witness2NetH (flow_H t₁ (0, 0)) =
        neuralTotalHamiltonian witness2BaseH witness2NetH (flow_H t₂ (0, 0)) :=
    fun t₁ ht₁ t₂ ht₂ ↦ neuralTotalHamiltonian_const_on_Icc witness2NetH
      ((TauCeti.isIntegralCurve_flowOfLipschitz hv (0, 0)).isIntegralCurveOn _)
      (fun t _ ↦ (hbase_cd.differentiable (by simp)) _) ht₁ ht₂
  have hv_coord : ∀ qp : CoordinateSpace 3 × CoordinateSpace 3,
      (97 / 100 : ℝ) ≤ (v_H qp).1 0 ∧ ∀ l : Fin 3, l ≠ 0 → |(v_H qp).1 l| ≤ (3 / 100 : ℝ) :=
    fun qp ↦ by
      have hcos_le : |Real.cos (witness2PreActLin qp) * (30 / 1000 : ℝ)| ≤ (3 / 100 : ℝ) := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 30 / 1000)]
        linarith [Real.abs_cos_le_one (witness2PreActLin qp)]
      have hcoord_eq : ∀ l : Fin 3, (v_H qp).1 l = EuclideanSpace.single (0 : Fin 3) 1 l +
          Real.cos (witness2PreActLin qp) * (30 / 1000 : ℝ) := fun l ↦ by
        dsimp only [v_H]; rw [witness2_hamiltonianNeuralField_eq]
        simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, witness2GradVec]
      refine ⟨?_, fun l hl ↦ ?_⟩
      · rw [hcoord_eq 0]; simp only [PiLp.single_apply, ↓reduceIte]
        linarith [(abs_le.mp hcos_le).1]
      · rw [hcoord_eq l, show EuclideanSpace.single (0 : Fin 3) (1 : ℝ) l = 0 by simp [hl.symm],
          zero_add]; exact hcos_le
  have hflow_cont : Continuous (fun t : ℝ ↦ flow_H t (0, 0)) :=
    (TauCeti.isIntegralCurve_flowOfLipschitz hv (0, 0)).continuous
  have hflow_int : ∀ l : Fin 3,
      (flow_H 1 (0, 0)).1 l = ∫ t in (0 : ℝ)..1, (v_H (flow_H t (0, 0))).1 l := fun l ↦ by
    have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (flow_H s (0, 0)).1 l)
        ((v_H (flow_H t (0, 0))).1 l) t := fun t ↦ ((EuclideanSpace.proj l : _ →L[ℝ]
        ℝ).hasFDerivAt.comp_hasDerivAt t (TauCeti.hasDerivAt_flowOfLipschitz hv (0, 0) t).fst
      ).congr_deriv rfl
    have hcont_l : Continuous (fun t : ℝ ↦ (v_H (flow_H t (0, 0))).1 l) :=
      (EuclideanSpace.proj l).continuous.comp (continuous_fst.comp (hv.continuous.comp hflow_cont))
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (hcont_l.intervalIntegrable 0 1)
    rw [show (flow_H 0 (0, 0)).1 l = 0 by simp [flow_H], sub_zero] at h; exact h.symm
  have hq1_0 : (97 / 100 : ℝ) ≤ (flow_H 1 (0, 0)).1 0 := by
    rw [hflow_int 0]
    have hcont_0 : Continuous (fun t : ℝ ↦ (v_H (flow_H t (0, 0))).1 0) :=
      (EuclideanSpace.proj 0).continuous.comp (continuous_fst.comp (hv.continuous.comp hflow_cont))
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] using
      intervalIntegral.integral_mono_on (μ := volume) zero_le_one intervalIntegrable_const
        (hcont_0.intervalIntegrable 0 1) fun t _ ↦ (hv_coord (flow_H t (0, 0))).1
  have hq1_tail : ∀ l : Fin 3, l ≠ 0 → |(flow_H 1 (0, 0)).1 l| ≤ (3 / 100 : ℝ) := fun l hl ↦ by
    rw [hflow_int l]; have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      zero_le_one (f := fun t ↦ (v_H (flow_H t (0, 0))).1 l) (g := fun _ ↦ (3 / 100 : ℝ))
      (Filter.Eventually.of_forall fun t _ ↦ by
        simpa [Real.norm_eq_abs] using (hv_coord (flow_H t (0, 0))).2 l hl)
      intervalIntegrable_const
    rw [Real.norm_eq_abs, show ∫ _ in (0 : ℝ)..1, (3 / 100 : ℝ) = 3 / 100 by simp] at h; exact h
  have h0_eq : ((stateParamEquiv 3 3).symm (0 : CoordinateSpace 6)) = (0, 0) := by
    rw [map_zero, Prod.zero_eq_mk]
  have hpi_flow1 : piPos (Φ₆ 1 0 0) = (flow_H 1 (0, 0)).1 := by simp [piPos, Φ₆, h0_eq]
  have hR_pos : 0 < R := by
    dsimp only [R]; rw [hpi_flow1]; have h0 : |(flow_H 1 (0, 0)).1 0| ≤ ‖(flow_H 1 (0, 0)).1‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (flow_H 1 (0, 0)).1 0
    linarith [le_abs_self ((flow_H 1 (0, 0)).1 0)]
  have hinner_pos : 0 < ⟪piPos (Φ₆ 1 0 0) - 0, piPos (f₆ (Φ₆ 1 0 0) 0 1)⟫_ℝ := by
    have hpi_f : piPos (f₆ (Φ₆ 1 0 0) 0 1) = (v_H (flow_H 1 (0, 0))).1 := by
      simp [piPos, f₆, Φ₆, h0_eq]
    rw [sub_zero, hpi_flow1, hpi_f, PiLp.inner_apply, Fin.sum_univ_three]
    have h0_prod := mul_le_mul hq1_0 (hv_coord (flow_H 1 (0, 0))).1 (by norm_num) (by linarith)
    have htail : ∀ l : Fin 3, l ≠ 0 → -(3 / 100 : ℝ) * (3 / 100 : ℝ) ≤
        (flow_H 1 (0, 0)).1 l * (v_H (flow_H 1 (0, 0))).1 l := fun l hl ↦ by
      have habs : |(flow_H 1 (0, 0)).1 l * (v_H (flow_H 1 (0, 0))).1 l| ≤
          (3 / 100) * (3 / 100) := by
        rw [abs_mul]; exact mul_le_mul (hq1_tail l hl) ((hv_coord (flow_H 1 (0, 0))).2 l hl)
          (abs_nonneg _) (by norm_num)
      linarith [(abs_le.mp habs).1]
    simp only [RCLike.inner_apply, conj_trivial]
    linarith [htail 1 (by decide), htail 2 (by decide)]
  have htrans : IsTransversalNominalEvent Φ₆ f₆ (sphericalEvent (p := 0) piPos 0 R) 0 0 1 := by
    rw [isTransversalNominalEvent_sphericalEvent_iff]; exact ⟨by simp [R], hinner_pos.ne'⟩
  have hΦ_full_cd : ContDiff ℝ 2 (fun q : CoordinateSpace (6 + 0) × ℝ ↦ flowSlice Φ₆ q.2 q.1) := by
    have hflow_cd := TauCeti.contDiff_flowOfLipschitz 1 v_H hv (hcd_v.of_le le_top)
    let L_x : CoordinateSpace (6 + 0) →L[ℝ] CoordinateSpace 3 × CoordinateSpace 3 :=
      (stateParamEquiv 3 3).symm.toContinuousLinearMap.comp ((ContinuousLinearMap.fst ℝ
        (CoordinateSpace 6) (CoordinateSpace 0)).comp
          (stateParamEquiv 6 0).symm.toContinuousLinearMap)
    rw [show (fun q : CoordinateSpace (6 + 0) × ℝ ↦ flowSlice Φ₆ q.2 q.1) = fun q ↦
        (stateParamEquiv 3 3) (Function.uncurry flow_H (q.2, L_x q.1)) from
      funext fun q ↦ by simp [flowSlice_def, Φ₆, L_x]]
    exact ((stateParamEquiv 3 3).contDiff.comp (hflow_cd.comp (contDiff_snd.prodMk
      (L_x.contDiff.comp contDiff_fst)))).of_le le_rfl
  have hΦt : HasDerivAt (fun t ↦ Φ₆ t 0 0) (f₆ (Φ₆ 1 0 0) 0 1) 1 := by
    have hcomp : HasDerivAt (fun t ↦ (stateParamEquiv 3 3) (flow_H t (0, 0)))
        ((stateParamEquiv 3 3) (v_H (flow_H 1 (0, 0)))) 1 :=
      (stateParamEquiv 3 3).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (1 : ℝ)
        (TauCeti.hasDerivAt_flowOfLipschitz hv (0, 0) 1)
    simpa only [Φ₆, f₆, h0_eq, ContinuousLinearEquiv.symm_apply_apply] using hcomp
  exact ⟨hnet_ne, hcd_v, K, hv, hR_pos, h_energy, htrans,
    zeroParam_eventMap_contDiffOn hΦ_full_cd
      ((contDiff_sphericalEvent (n := 6) (p := 0) piPos 0 R).of_le le_top) hΦt htrans⟩

/-! #### Witness 3: Pontryagin Switching Event + Bang-Bang Uniqueness -/

/-- Nonzero SIREN drift vector field (`2 → 1 → 2`, `ω₀ = 30`) used in Witness 3. -/
def witness3DriftNet : SirenNet 2 2 where
  hiddenDim := 1; ω₀ := SirenNet.defaultOmega0
  hidden := SirenChain.single ⟨!![1, 0], ![0]⟩; outWeight := ![![0], ![1]]; outBias := ![0, 1]

private lemma witness3DriftNet_eval (x : CoordinateSpace 2) :
    witness3DriftNet.eval x = WithLp.toLp 2 ![0, Real.sin (30 * x 0) + 1] := by
  ext i; rw [SirenNet.eval_apply]; dsimp only [witness3DriftNet]
  have h1 : (∑ j : Fin 1, ![![0], ![1]] 1 j * (SirenChain.eval SirenNet.defaultOmega0
      (SirenChain.single ⟨!![1, 0], ![0]⟩) x) j) + ![0, 1] 1 = Real.sin (30 * x 0) + 1 := by
    rw [SirenNet.defaultOmega0_def, Fin.sum_univ_one, SirenChain.eval_single,
      SirenLayer.eval_apply, Fin.sum_univ_two]; simp
  fin_cases i <;> [simp; exact h1]

/-- **Witness 3 (Pontryagin Switching Event + Bang-Bang Uniqueness)**:
constructs nonzero `witness3DriftNet : SirenNet 2 2` (`f₀`) and control `g _ = single 0 1`,
builds the `n = 4` augmented `(x, λ)` flow crossing `switchingEventFun g x λ = 0` transversally
at `t_nom = 1`, obtains `C^2` `eventMap`, and verifies bang-bang optimality for `t < 1` and
`1 < t`. -/
theorem witness_pontryagin_switching_bangBang :
    let f₀ : CoordinateSpace 2 → CoordinateSpace 2 := witness3DriftNet.eval
    let g : CoordinateSpace 2 → CoordinateSpace 2 := fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    let f_aug : CoordinateSpace 4 → CoordinateSpace 0 → ℝ → CoordinateSpace 4 := fun z _ _ ↦
      let p := (stateParamEquiv 2 2).symm z
      stateParamEquiv 2 2 (f₀ p.1, -((fderiv ℝ f₀ p.1).adjoint p.2))
    let Φ_aug : ℝ → CoordinateSpace 4 → CoordinateSpace 0 → CoordinateSpace 4 := fun t z _ ↦
      let p := (stateParamEquiv 2 2).symm z
      stateParamEquiv 2 2 (p.1 + t • WithLp.toLp 2 ![0, Real.sin (30 * p.1 0) + 1],
        p.2 + t • WithLp.toLp 2 ![-30 * Real.cos (30 * p.1 0) * p.2 1, 0])
    let e_sw : CoordinateSpace 4 → CoordinateSpace 0 → ℝ → ℝ := fun z _ _ ↦
      switchingEventFun g ((stateParamEquiv 2 2).symm z).1 ((stateParamEquiv 2 2).symm z).2
    let z₀ : CoordinateSpace 4 := stateParamEquiv 2 2 (0, WithLp.toLp 2 ![1, 1 / 30])
    witness3DriftNet.eval 0 ≠ 0 ∧
      (∀ t z, HasDerivAt (fun s ↦ Φ_aug s z 0) (f_aug (Φ_aug t z 0) 0 t) t) ∧
      IsTransversalNominalEvent Φ_aug f_aug e_sw z₀ 0 1 ∧
      eventTotalDeriv f_aug e_sw (Φ_aug 1 z₀ 0) 0 1 = -1 ∧
      (∃ (hc : ContDiffAt ℝ 2 (eventCondition Φ_aug e_sw) ((z₀, 0), 1))
        (hi_inv : (fderiv ℝ (eventCondition Φ_aug e_sw) ((z₀, 0), 1) ∘L
          ContinuousLinearMap.inr ℝ (CoordinateSpace 4 × CoordinateSpace 0) ℝ).IsInvertible)
        (U : Set (CoordinateSpace 4 × CoordinateSpace 0)),
        IsOpen U ∧ (z₀, 0) ∈ U ∧ ContDiffOn ℝ 2 (eventMap Φ_aug
          (eventTriggerTime Φ_aug e_sw z₀ 0 1 (by simp) hc hi_inv)) U) ∧
      (∀ {u_max : ℝ}, 0 < u_max →
        (∀ t : ℝ, t < 1 →
          let x := ((stateParamEquiv 2 2).symm (Φ_aug t z₀ 0)).1
          let lam := ((stateParamEquiv 2 2).symm (Φ_aug t z₀ 0)).2
          (0 : ℝ) ∈ Icc (0 : ℝ) u_max ∧
            (∀ u ∈ Icc (0 : ℝ) u_max,
              timeOptimalPontryaginH f₀ g x lam 0 ≤ timeOptimalPontryaginH f₀ g x lam u) ∧
            (∀ u ∈ Icc (0 : ℝ) u_max,
              timeOptimalPontryaginH f₀ g x lam u = timeOptimalPontryaginH f₀ g x lam 0 → u = 0)) ∧
        (∀ t : ℝ, 1 < t →
          let x := ((stateParamEquiv 2 2).symm (Φ_aug t z₀ 0)).1
          let lam := ((stateParamEquiv 2 2).symm (Φ_aug t z₀ 0)).2
          u_max ∈ Icc (0 : ℝ) u_max ∧
            (∀ u ∈ Icc (0 : ℝ) u_max,
              timeOptimalPontryaginH f₀ g x lam u_max ≤ timeOptimalPontryaginH f₀ g x lam u) ∧
            (∀ u ∈ Icc (0 : ℝ) u_max, timeOptimalPontryaginH f₀ g x lam u =
              timeOptimalPontryaginH f₀ g x lam u_max → u = u_max))) := by
  dsimp only; let f₀ : CoordinateSpace 2 → CoordinateSpace 2 := witness3DriftNet.eval
  let g : CoordinateSpace 2 → CoordinateSpace 2 := fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)
  let f_aug : CoordinateSpace 4 → CoordinateSpace 0 → ℝ → CoordinateSpace 4 := fun z _ _ ↦
    let p := (stateParamEquiv 2 2).symm z
    stateParamEquiv 2 2 (f₀ p.1, -((fderiv ℝ f₀ p.1).adjoint p.2))
  let Φ_aug : ℝ → CoordinateSpace 4 → CoordinateSpace 0 → CoordinateSpace 4 := fun t z _ ↦
    let p := (stateParamEquiv 2 2).symm z; stateParamEquiv 2 2
      (p.1 + t • WithLp.toLp 2 ![0, Real.sin (30 * p.1 0) + 1],
       p.2 + t • WithLp.toLp 2 ![-30 * Real.cos (30 * p.1 0) * p.2 1, 0])
  let e_sw : CoordinateSpace 4 → CoordinateSpace 0 → ℝ → ℝ := fun z _ _ ↦
    switchingEventFun g ((stateParamEquiv 2 2).symm z).1 ((stateParamEquiv 2 2).symm z).2
  let z₀ : CoordinateSpace 4 := stateParamEquiv 2 2 (0, WithLp.toLp 2 ![1, 1 / 30])
  have hf0_ne : witness3DriftNet.eval 0 ≠ 0 := by
    intro h0; have h1 := congrArg (fun v : CoordinateSpace 2 ↦ v 1) h0
    rw [witness3DriftNet_eval] at h1; simp at h1
  have hadj_eq : ∀ (x lam : CoordinateSpace 2), -((fderiv ℝ f₀ x).adjoint lam) =
      WithLp.toLp 2 ![-30 * Real.cos (30 * x 0) * lam 1, 0] := fun x lam ↦ by
    let D : CoordinateSpace 2 →L[ℝ] CoordinateSpace 2 := (30 * Real.cos (30 * x 0)) •
      ((EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 1))
    have hfd_f0 : HasFDerivAt f₀ D x := by
      have hmul : HasFDerivAt (fun y : CoordinateSpace 2 ↦ 30 * y 0)
          ((30 : ℝ) • (EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ)) x :=
        (EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ).hasFDerivAt.const_mul 30
      have hd_1_0 := ((Real.hasDerivAt_sin (30 * x 0)).comp_hasFDerivAt x hmul).add_const 1
      have hd_1 : HasFDerivAt (fun y : CoordinateSpace 2 ↦ Real.sin (30 * y 0) + 1)
          ((30 * Real.cos (30 * x 0)) • (EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ)) x :=
        hd_1_0.congr_fderiv (by ext1 v; simp [smul_eq_mul]; ring)
      have heq_vec : f₀ = fun y ↦ (Real.sin (30 * y 0) + 1) • EuclideanSpace.single (1 : Fin 2) 1 :=
        funext fun y ↦ by
          change witness3DriftNet.eval y = _
          rw [witness3DriftNet_eval]; ext i; fin_cases i <;> simp
      refine heq_vec ▸ ((hd_1.smul_const (EuclideanSpace.single (1 : Fin 2) 1)).congr_fderiv
        (by ext1 v; simp [D, smul_smul]))
    rw [hfd_f0.fderiv]; refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
    simp only [D, smul_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two, PiLp.single_apply, RCLike.inner_apply,
      conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num [Fin.isValue]; ring
  have hf_aug_eq : ∀ z, f_aug z 0 1 = let p := (stateParamEquiv 2 2).symm z
      stateParamEquiv 2 2 (WithLp.toLp 2 ![0, Real.sin (30 * p.1 0) + 1],
        WithLp.toLp 2 ![-30 * Real.cos (30 * p.1 0) * p.2 1, 0]) := fun z ↦ by
    dsimp only [f_aug]; congr 1; exact Prod.ext (witness3DriftNet_eval _) (hadj_eq _ _)
  have hderiv : ∀ t z, HasDerivAt (fun s ↦ Φ_aug s z 0) (f_aug (Φ_aug t z 0) 0 t) t := by
    intro t z; let p := (stateParamEquiv 2 2).symm z
    let v₁ : CoordinateSpace 2 := WithLp.toLp 2 ![0, Real.sin (30 * p.1 0) + 1]
    let v₂ : CoordinateSpace 2 := WithLp.toLp 2 ![-30 * Real.cos (30 * p.1 0) * p.2 1, 0]
    have hline := ((((hasDerivAt_id' t).smul_const v₁).congr_deriv (one_smul ℝ _)).const_add p.1
      ).prodMk ((((hasDerivAt_id' t).smul_const v₂).congr_deriv (one_smul ℝ _)).const_add p.2)
    have hinv : (stateParamEquiv 2 2).symm (Φ_aug t z 0) = (p.1 + t • v₁, p.2 + t • v₂) := by
      simp [Φ_aug, p, v₁, v₂]
    have hrhs : f_aug (Φ_aug t z 0) 0 t = stateParamEquiv 2 2 (v₁, v₂) := by
      change f_aug (Φ_aug t z 0) 0 1 = _; rw [hf_aug_eq]; dsimp only
      rw [show ((stateParamEquiv 2 2).symm (Φ_aug t z 0)).1 0 = p.1 0 by rw [hinv]; simp [v₁],
        show ((stateParamEquiv 2 2).symm (Φ_aug t z 0)).2 1 = p.2 1 by rw [hinv]; simp [v₂]]
    rw [hrhs]; exact (stateParamEquiv 2 2).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hline
  have hPhi_z0 : ∀ t : ℝ, (stateParamEquiv 2 2).symm (Φ_aug t z₀ 0) =
      (WithLp.toLp 2 ![0, t], WithLp.toLp 2 ![1 - t, 1 / 30]) := fun t ↦ by
    have hz₀ : (stateParamEquiv 2 2).symm z₀ = (0, WithLp.toLp 2 ![1, 1 / 30]) := by simp [z₀]
    simp only [Φ_aug, hz₀, ContinuousLinearEquiv.symm_apply_apply]
    refine Prod.ext (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> [simp; simp]; ring)
  have he_sw_eq : ∀ z θ t, e_sw z θ t = ((stateParamEquiv 2 2).symm z).2 0 := fun z _ _ ↦ by
    simp [e_sw, switchingEventFun_apply, g, PiLp.inner_apply]
  have hed : eventTotalDeriv f_aug e_sw (Φ_aug 1 z₀ 0) 0 1 = -1 := by
    rw [eventTotalDeriv_def]
    have he_cd : DifferentiableAt ℝ (fun y : CoordinateSpace 4 ↦ e_sw y 0 1) (Φ_aug 1 z₀ 0) := by
      rw [show (fun y : CoordinateSpace 4 ↦ e_sw y 0 1) = fun y ↦ (EuclideanSpace.proj (0 : Fin 2) :
          _ →L[ℝ] ℝ) ((stateParamEquiv 2 2).symm y).2 from funext fun y ↦ by simp [he_sw_eq]]
      exact ((EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ).contDiff.comp
        (contDiff_snd.comp (stateParamEquiv 2 2).symm.contDiff)).differentiable one_ne_zero _
    have he_fd : HasFDerivAt (fun y : CoordinateSpace 4 ↦ e_sw y 0 1) (fderiv ℝ (fun y ↦
        e_sw y 0 1) (Φ_aug 1 z₀ 0)) (Φ_aug 1 z₀ 0 + (0 : ℝ) • f_aug (Φ_aug 1 z₀ 0) 0 1) := by
      simpa using he_cd.hasFDerivAt
    have hcomp := he_fd.comp_hasDerivAt (0 : ℝ) ((((hasDerivAt_id' (0 : ℝ)).smul_const
      (f_aug (Φ_aug 1 z₀ 0) 0 1)).congr_deriv (one_smul ℝ _)).const_add (Φ_aug 1 z₀ 0))
    have heval : ((fun y : CoordinateSpace 4 ↦ e_sw y 0 1) ∘
        fun s : ℝ ↦ Φ_aug 1 z₀ 0 + s • f_aug (Φ_aug 1 z₀ 0) 0 1) = fun s : ℝ ↦ -s :=
      funext fun s ↦ by
        change e_sw (Φ_aug 1 z₀ 0 + s • f_aug (Φ_aug 1 z₀ 0) 0 1) 0 1 = -s
        simp only [he_sw_eq, map_add, map_smul, hf_aug_eq, hPhi_z0 1, Prod.snd_add, Prod.smul_snd,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          ContinuousLinearEquiv.symm_apply_apply]; ring_nf; simp
    rw [heval] at hcomp; rw [show deriv (fun s : ℝ ↦ e_sw (Φ_aug 1 z₀ 0) 0 s) 1 = 0 by
      simp [he_sw_eq, deriv_const], zero_add, hcomp.unique (hasDerivAt_id' (0 : ℝ)).neg]
  have htrans : IsTransversalNominalEvent Φ_aug f_aug e_sw z₀ 0 1 := by
    rw [isTransversalNominalEvent_iff, hed]; refine ⟨?_, by norm_num⟩
    simp only [he_sw_eq, hPhi_z0 1, PiLp.toLp_apply, Matrix.cons_val_zero]; norm_num
  have hΦ_cd : ContDiff ℝ 2 (fun q : CoordinateSpace (4 + 0) × ℝ ↦ flowSlice Φ_aug q.2 q.1) := by
    let p_fn : CoordinateSpace (4 + 0) × ℝ → CoordinateSpace 2 × CoordinateSpace 2 := fun q ↦
      (stateParamEquiv 2 2).symm (((stateParamEquiv 4 0).symm q.1).1)
    have hp_cd : ContDiff ℝ 2 p_fn := (stateParamEquiv 2 2).symm.contDiff.comp
      (contDiff_fst.comp ((stateParamEquiv 4 0).symm.contDiff.comp contDiff_fst))
    rw [show (fun q : CoordinateSpace (4 + 0) × ℝ ↦ flowSlice Φ_aug q.2 q.1) = fun q ↦
        stateParamEquiv 2 2 ((p_fn q).1 + q.2 • ((Real.sin (30 * (p_fn q).1 0) + 1) •
            EuclideanSpace.single 1 1), (p_fn q).2 + q.2 • ((-30 * Real.cos (30 * (p_fn q).1 0) *
            (p_fn q).2 1) • EuclideanSpace.single 0 1)) from funext fun q ↦ by
      simp only [flowSlice_def, Φ_aug, p_fn]; congr 2 <;> [skip; skip] <;>
        (ext i; fin_cases i <;> simp)]
    have hp10 := (EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ).contDiff.comp
      (contDiff_fst.comp hp_cd)
    have hp21 := (EuclideanSpace.proj (1 : Fin 2) : _ →L[ℝ] ℝ).contDiff.comp
      (contDiff_snd.comp hp_cd)
    exact (stateParamEquiv 2 2).contDiff.comp (((contDiff_fst.comp hp_cd).add (contDiff_snd.smul
      ((((contDiff_const.mul hp10).sin).add contDiff_const).smul contDiff_const))).prodMk
      ((contDiff_snd.comp hp_cd).add (contDiff_snd.smul
        (((contDiff_const.mul ((contDiff_const.mul hp10).cos)).mul hp21).smul contDiff_const))))
  have he_cd : ContDiff ℝ 2 (fun q : (CoordinateSpace 4 × CoordinateSpace 0) × ℝ ↦
      e_sw q.1.1 q.1.2 q.2) := by
    rw [show (fun q : (CoordinateSpace 4 × CoordinateSpace 0) × ℝ ↦ e_sw q.1.1 q.1.2 q.2) =
        fun q ↦ (EuclideanSpace.proj (0 : Fin 2) : CoordinateSpace 2 →L[ℝ] ℝ)
          ((stateParamEquiv 2 2).symm q.1.1).2 from funext fun q ↦ by simp [he_sw_eq]]
    exact (EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ).contDiff.comp (contDiff_snd.comp
      ((stateParamEquiv 2 2).symm.contDiff.comp (contDiff_fst.comp contDiff_fst)))
  obtain ⟨hc, hi_inv, U, hU_open, hU_mem, _, hF_on⟩ :=
    zeroParam_eventMap_contDiffOn hΦ_cd he_cd (hderiv 1 z₀) htrans
  refine ⟨hf0_ne, hderiv, htrans, hed, ⟨hc, hi_inv, U, hU_open, hU_mem, hF_on⟩, fun {u_max} hu ↦ ?_⟩
  refine ⟨fun t ht ↦ pontryagin_bang_zero_unique_min f₀ g hu ?_,
    fun t ht ↦ pontryagin_bang_max_unique_min f₀ g hu ?_⟩ <;>
    · rw [hPhi_z0 t, switchingEventFun_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp [g]; linarith

/-! #### Witness 4: Closed-Loop G&CNET (n = 7, nu = 4) + Gate Crossing + 18-Param SirenSpec -/

/-- Nonzero closed-loop G&CNET policy (`7 → 1 → 4`, `ω₀ = 30`) used in Witness 4. -/
def witness4GcNet : SirenNet 7 4 where
  hiddenDim := 1; ω₀ := SirenNet.defaultOmega0
  hidden := SirenChain.single ⟨Matrix.of fun _ (j : Fin 7) ↦ if j = 4 then (1 : ℝ) else 0, ![0]⟩
  outWeight := Matrix.of fun (i : Fin 4) _ ↦ if i = 0 then (1 : ℝ) else 0; outBias := ![1, 0, 0, 0]

/-- Double-integrator + mass-depletion plant `f_plant(x, u)` (`n = 7, nu = 4`) used in Witness 4.
-/
noncomputable def witness4Plant (x : CoordinateSpace 7) (u : CoordinateSpace 4) :
    CoordinateSpace 7 := WithLp.toLp 2 ![x 3, x 4, x 5, u 0, u 1, u 2, -u 3]

/-- 18-parameter SIREN architecture specification (`1 → 4 → 2`, `ω₀ = 30`). -/
def lotkaVolterraSirenSpec : SirenSpec 1 2 where
  hiddenDim := 4; ω₀ := SirenNet.defaultOmega0; hiddenShape := SirenShape.single 4

private noncomputable def witness4Lx : CoordinateSpace 7 →L[ℝ] CoordinateSpace 7 :=
  (EuclideanSpace.proj (3 : Fin 7) : _ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1) +
  (EuclideanSpace.proj (4 : Fin 7) : _ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 1) +
  (EuclideanSpace.proj (5 : Fin 7) : _ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 2 1)

private noncomputable def witness4Lu : CoordinateSpace 4 →L[ℝ] CoordinateSpace 7 :=
  (EuclideanSpace.proj (0 : Fin 4) : _ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 3 1) +
  (EuclideanSpace.proj (1 : Fin 4) : _ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 4 1) +
  (EuclideanSpace.proj (2 : Fin 4) : _ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 5 1) -
  (EuclideanSpace.proj (3 : Fin 4) : _ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 6 1)

private lemma witness4Plant_eq (x : CoordinateSpace 7) (u : CoordinateSpace 4) :
    witness4Plant x u = witness4Lx x + witness4Lu u := by
  ext i; fin_cases i <;> simp [witness4Plant, witness4Lx, witness4Lu]

private lemma witness4GcNet_eval_eq (x : CoordinateSpace 7) :
    witness4GcNet.eval x = WithLp.toLp 2 ![1 + Real.sin (30 * x 4), 0, 0, 0] := by
  ext i; rw [SirenNet.eval_apply]; dsimp only [witness4GcNet]
  change (∑ j : Fin 1, (if i = 0 then (1 : ℝ) else 0) * (SirenChain.eval SirenNet.defaultOmega0
    (SirenChain.single ⟨Matrix.of fun _ (j : Fin 7) ↦ if j = 4 then (1 : ℝ) else 0, ![0]⟩)
    x) j) + ![1, 0, 0, 0] i = _
  rw [SirenNet.defaultOmega0_def, Fin.sum_univ_one, SirenChain.eval_single, SirenLayer.eval_apply,
    Fin.sum_univ_seven]; simp only [Matrix.of_apply]; fin_cases i <;> simp [Fin.isValue]; ring_nf

/-- **Witness 4 (`n = 7, nu = 4` Closed-Loop G&CNET + Gate Crossing + 18-Parameter `SirenSpec`)**:
constructs nonzero `witness4GcNet : SirenNet 7 4` (`ω₀ = 30`) and plant `witness4Plant`, proves
`ContDiff ℝ ⊤` and `LipschitzWith`, verifies `IsTransversalNominalEvent` and `C^2` `eventMap`
for `planarGateEvent`, and verifies `lotkaVolterraSirenSpec` (`paramCount = 18`). -/
theorem witness_gcnet_planarGate_and_sirenSpec18 :
    let v_gc := gcnetClosedLoopVecField witness4Plant witness4GcNet
    let θ₁₈ : CoordinateSpace lotkaVolterraSirenSpec.paramCount := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    witness4GcNet.eval 0 ≠ 0 ∧ ContDiff ℝ ⊤ v_gc ∧
      (∃ (K : ℝ≥0) (hv : LipschitzWith K v_gc),
        let flow_gc := TauCeti.flowOfLipschitz v_gc hv
        let Φ₇ : ℝ → CoordinateSpace 7 → CoordinateSpace 0 → CoordinateSpace 7 :=
          fun t x _ ↦ flow_gc t x
        let f₇ : CoordinateSpace 7 → CoordinateSpace 0 → ℝ → CoordinateSpace 7 := fun x _ _ ↦ v_gc x
        let piPos : CoordinateSpace 7 →L[ℝ] CoordinateSpace 3 :=
          (EuclideanSpace.proj (0 : Fin 7) : CoordinateSpace 7 →L[ℝ] ℝ).smulRight
              (EuclideanSpace.single (0 : Fin 3) 1) +
            (EuclideanSpace.proj (1 : Fin 7) : CoordinateSpace 7 →L[ℝ] ℝ).smulRight
              (EuclideanSpace.single (1 : Fin 3) 1) +
            (EuclideanSpace.proj (2 : Fin 7) : CoordinateSpace 7 →L[ℝ] ℝ).smulRight
              (EuclideanSpace.single (2 : Fin 3) 1)
        let n_gate := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
        let c_gate := EuclideanSpace.single (0 : Fin 3) (1 / 2 : ℝ)
        let e_gate := planarGateEvent (p := 0) piPos n_gate c_gate
        flow_gc 1 0 = WithLp.toLp 2 ![1 / 2, 0, 0, 1, 0, 0, 0] ∧
        IsTransversalNominalEvent Φ₇ f₇ e_gate 0 0 1 ∧
        eventTotalDeriv f₇ e_gate (Φ₇ 1 0 0) 0 1 = 1 ∧
        (∃ (hc : ContDiffAt ℝ 2 (eventCondition Φ₇ e_gate) ((0, 0), 1))
          (hi_inv : (fderiv ℝ (eventCondition Φ₇ e_gate) ((0, 0), 1) ∘L
            ContinuousLinearMap.inr ℝ (CoordinateSpace 7 × CoordinateSpace 0) ℝ).IsInvertible)
          (U : Set (CoordinateSpace 7 × CoordinateSpace 0)),
          IsOpen U ∧ (0, 0) ∈ U ∧ ContDiffOn ℝ 2 (eventMap Φ₇
            (eventTriggerTime Φ₇ e_gate 0 0 1 (by simp) hc hi_inv)) U)) ∧
      lotkaVolterraSirenSpec.paramCount = 18 ∧
      (lotkaVolterraSirenSpec.toSirenNet θ₁₈).paramCount = 18 ∧
      ContDiff ℝ ⊤ (fun p : CoordinateSpace lotkaVolterraSirenSpec.paramCount × CoordinateSpace 1 ↦
        lotkaVolterraSirenSpec.evalWithParams p.1 p.2) := by
  dsimp only; let v_gc := gcnetClosedLoopVecField witness4Plant witness4GcNet
  let θ₁₈ : CoordinateSpace lotkaVolterraSirenSpec.paramCount := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hgc_ne : witness4GcNet.eval 0 ≠ 0 := by
    intro h0; have hv0 := congrArg (fun v : CoordinateSpace 4 ↦ v 0) h0
    rw [witness4GcNet_eval_eq] at hv0; simp at hv0
  have hplant_cd : ContDiff ℝ ⊤ (fun p : CoordinateSpace 7 × CoordinateSpace 4 ↦
      witness4Plant p.1 p.2) := by
    rw [show (fun p : CoordinateSpace 7 × CoordinateSpace 4 ↦ witness4Plant p.1 p.2) = fun p ↦
        witness4Lx p.1 + witness4Lu p.2 from funext fun p ↦ witness4Plant_eq p.1 p.2]
    exact (witness4Lx.contDiff.comp contDiff_fst).add (witness4Lu.contDiff.comp contDiff_snd)
  have hv_cd : ContDiff ℝ ⊤ v_gc := contDiff_gcnetClosedLoopVecField witness4GcNet hplant_cd
  have hv_lip : ∃ K : ℝ≥0, LipschitzWith K v_gc := by
    obtain ⟨K_net, hK_net⟩ := witness4GcNet.exists_lipschitzWith_eval
    rw [show v_gc = fun x ↦ witness4Lx x + witness4Lu (witness4GcNet.eval x) from funext fun x ↦ by
      dsimp only [v_gc]; rw [gcnetClosedLoopVecField_apply]; exact witness4Plant_eq x _]
    refine ⟨‖witness4Lx‖₊ + ‖witness4Lu‖₊ * K_net, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [dist_eq_norm, add_sub_add_comm]
    refine (norm_add_le _ _).trans ((add_le_add (witness4Lx.lipschitzWith.dist_le_mul x y)
      ((witness4Lu.lipschitzWith.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
        (hK_net.dist_le_mul x y) (norm_nonneg _)))).trans_eq (by push_cast; ring))
  obtain ⟨K, hv⟩ := hv_lip; let flow_gc := TauCeti.flowOfLipschitz v_gc hv
  let Φ₇ : ℝ → CoordinateSpace 7 → CoordinateSpace 0 → CoordinateSpace 7 := fun t x _ ↦ flow_gc t x
  let f₇ : CoordinateSpace 7 → CoordinateSpace 0 → ℝ → CoordinateSpace 7 := fun x _ _ ↦ v_gc x
  let piPos : CoordinateSpace 7 →L[ℝ] CoordinateSpace 3 :=
    (EuclideanSpace.proj (0 : Fin 7) : _ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj (1 : Fin 7) : _ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 1) +
    (EuclideanSpace.proj (2 : Fin 7) : _ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 2 1)
  let n_gate := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let c_gate := EuclideanSpace.single (0 : Fin 3) (1 / 2 : ℝ)
  let e_gate := planarGateEvent (p := 0) piPos n_gate c_gate
  have hflow_closed : ∀ t : ℝ, ∀ x₀ : CoordinateSpace 7, flow_gc t x₀ =
      x₀ + t • WithLp.toLp 2 ![x₀ 3, x₀ 4, x₀ 5, 1 + Real.sin (30 * x₀ 4), 0, 0, 0] +
        (t ^ 2 / 2) • WithLp.toLp 2 ![1 + Real.sin (30 * x₀ 4), 0, 0, 0, 0, 0, 0] := by
    intro t x₀; let a0 : ℝ := 1 + Real.sin (30 * x₀ 4)
    let v1 : CoordinateSpace 7 := WithLp.toLp 2 ![x₀ 3, x₀ 4, x₀ 5, a0, 0, 0, 0]
    let v2 : CoordinateSpace 7 := WithLp.toLp 2 ![a0, 0, 0, 0, 0, 0, 0]
    let γ : ℝ → CoordinateSpace 7 := fun s ↦ x₀ + s • v1 + (s ^ 2 / 2) • v2
    have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (v_gc (γ s)) s := fun s ↦ by
      have hd1 := (((hasDerivAt_id' s).smul_const v1).congr_deriv (one_smul ℝ _)).const_add x₀
      have hd2 := (by simpa using ((hasDerivAt_pow 2 s).div_const 2) :
        HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s).smul_const v2
      have hrhs : v_gc (γ s) = v1 + s • v2 := by
        ext i; dsimp only [v_gc]; rw [gcnetClosedLoopVecField_apply, witness4Plant,
          witness4GcNet_eval_eq, show γ s 4 = x₀ 4 by simp [γ, v1, v2]]
        fin_cases i <;> simp [γ, v1, v2, a0]
      exact hrhs ▸ (hd1.add hd2)
    have heq := TauCeti.eq_flowOfLipschitz hv hγ_deriv t
    rw [show γ 0 = x₀ by simp [γ]] at heq; exact heq.symm
  have hflow_1_0 : flow_gc 1 0 = WithLp.toLp 2 ![1 / 2, 0, 0, 1, 0, 0, 0] := by
    rw [hflow_closed 1 0]; ext i; fin_cases i <;> simp
  have hpi_apply : ∀ x : CoordinateSpace 7, piPos x = WithLp.toLp 2 ![x 0, x 1, x 2] :=
    fun x ↦ by ext i; fin_cases i <;> simp [piPos]
  have hed : eventTotalDeriv f₇ e_gate (Φ₇ 1 0 0) 0 1 = 1 := by
    rw [eventTotalDeriv_planarGateEvent, show f₇ (Φ₇ 1 0 0) 0 1 =
      WithLp.toLp 2 ![1, 0, 0, 1, 0, 0, 0] from by
      change v_gc (flow_gc 1 0) = _; dsimp only [v_gc]
      rw [hflow_1_0, gcnetClosedLoopVecField_apply, witness4Plant, witness4GcNet_eval_eq]
      ext i; fin_cases i <;> simp, hpi_apply, PiLp.inner_apply, Fin.sum_univ_three]; simp [n_gate]
  have htrans : IsTransversalNominalEvent Φ₇ f₇ e_gate 0 0 1 := by
    rw [isTransversalNominalEvent_planarGateEvent_iff]; refine ⟨?_, ?_⟩
    · change ⟪n_gate, piPos (flow_gc 1 0) - c_gate⟫_ℝ = 0
      rw [hflow_1_0, hpi_apply, PiLp.inner_apply, Fin.sum_univ_three]; simp [n_gate, c_gate]
    · rw [← eventTotalDeriv_planarGateEvent piPos n_gate c_gate f₇ (Φ₇ 1 0 0) 0 1, hed]; norm_num
  have hΦ_cd : ContDiff ℝ 2 (fun q : CoordinateSpace (7 + 0) × ℝ ↦ flowSlice Φ₇ q.2 q.1) := by
    let L_x : CoordinateSpace (7 + 0) →L[ℝ] CoordinateSpace 7 := (ContinuousLinearMap.fst ℝ
      (CoordinateSpace 7) (CoordinateSpace 0)).comp (stateParamEquiv 7 0).symm.toContinuousLinearMap
    rw [show (fun q : CoordinateSpace (7 + 0) × ℝ ↦ flowSlice Φ₇ q.2 q.1) =
        fun q ↦ Function.uncurry flow_gc (q.2, L_x q.1) from
      funext fun q ↦ by simp [flowSlice_def, Φ₇, L_x]]
    exact ((TauCeti.contDiff_flowOfLipschitz 1 v_gc hv (hv_cd.of_le le_top)).comp
      (contDiff_snd.prodMk (L_x.contDiff.comp contDiff_fst))).of_le le_rfl
  obtain ⟨hc, hi_inv, U, hU_open, hU_mem, _, hF_on⟩ := zeroParam_eventMap_contDiffOn hΦ_cd
    ((contDiff_planarGateEvent (n := 7) (p := 0) piPos n_gate c_gate).of_le le_top)
    (TauCeti.hasDerivAt_flowOfLipschitz hv 0 1) htrans
  have hspec_pc : lotkaVolterraSirenSpec.paramCount = 18 := by
    rw [SirenSpec.paramCount_def]; dsimp only [lotkaVolterraSirenSpec]
    rw [SirenShape.paramCount_single]
  exact ⟨hgc_ne, hv_cd, ⟨K, hv, hflow_1_0, htrans, hed, ⟨hc, hi_inv, U, hU_open, hU_mem, hF_on⟩⟩,
    hspec_pc, by rw [SirenSpec.paramCount_toSirenNet, hspec_pc],
    lotkaVolterraSirenSpec.contDiff_evalWithParams ⊤⟩

end IntendedDomainWitnesses

end Papers.arxiv_2504_08769

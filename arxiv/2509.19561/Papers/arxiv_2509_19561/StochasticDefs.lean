module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Choudhary, Jalal Fadili, Vyacheslav
   Kungurtsev, "Inexact and Stochastic Gradient Optimization Algorithms with Inertia and Hessian
   Driven Damping", arXiv:2509.19561, https://arxiv.org/abs/2509.19561. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19561.AlgorithmDefs
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Process.Adapted

import PaperLib.Statistics.Bayesian.MeanSquareError
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic IGAHD Recurrence, Conditional Variance Identities, and Lyapunov Setup

Foundational definitions, Hilbert-space conditional expectation orthogonality, minibatch
conditional variance bounds, and S-IGAHD recurrence propagation lemmas for the Stochastic Inertial
Gradient Algorithm with Hessian Driven Damping (`Papers/arxiv-2509.19561/`), built on canonical
`Mathlib` (`v4.36.0`), `TauCeti`, and `PaperLib` carriers (`Optimization.metricProj`,
`ProbabilityTheory.integral_inner_eq_integral_inner_condExp`, `TauCeti.HasLipschitzGrad`,
`MeasureTheory.Filtration`, `MeasureTheory.condExp`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2509.19561».InEllPlus`, `Papers.«arxiv-2509.19561».InEllPPlus`,
  `Papers.«arxiv-2509.19561».InDetEllPPlus`: adapted nonnegative and `p`-summable sequence spaces.
* `Papers.«arxiv-2509.19561».memLp_two_inner_integrable`,
  `Papers.«arxiv-2509.19561».condExp_inner_eq_inner_condExp`,
  `Papers.«arxiv-2509.19561».condExp_inner_eq_zero_of_condExp_eq_zero`,
  `Papers.«arxiv-2509.19561».condExp_inner_eq_zero_of_le_of_condExp_eq_zero`: Hilbert-space `L²`
  conditional expectation pull-out and tower orthogonality.
* `Papers.«arxiv-2509.19561».condSqNorm`, `Papers.«arxiv-2509.19561».condStd`,
  `Papers.«arxiv-2509.19561».miniBatchAvg`, `Papers.«arxiv-2509.19561».miniBatchAvg_def`,
  `Papers.«arxiv-2509.19561».minibatch_condExp_sub_eq_zero`,
  `Papers.«arxiv-2509.19561».minibatch_condSqNorm_eq`,
  `Papers.«arxiv-2509.19561».minibatch_condSqNorm_le`,
  `Papers.«arxiv-2509.19561».minibatch_condSqNorm_tower_le`: conditional second-moment and
  standard-deviation wrappers and minibatch variance identities and upper bounds on
  `miniBatchAvg`.
* `Papers.«arxiv-2509.19561».stochZ`, `Papers.«arxiv-2509.19561».stochLyapV`,
  `Papers.«arxiv-2509.19561».stochErrM`, `Papers.«arxiv-2509.19561».stochErrorCoeff`,
  `Papers.«arxiv-2509.19561».IsStochIGAHD`,
  `Papers.«arxiv-2509.19561».IsStochIGAHD.condExp_gy_eq_condExp_gradf_y`,
  `Papers.«arxiv-2509.19561».IsStochIGAHD.condExp_inner_proj_stochErrM_eq_zero`,
  `Papers.«arxiv-2509.19561».trivialQuadStochIGAHD`: S-IGAHD recurrence predicate, stochastic
  Lyapunov processes, measurability/integrability propagation, conditional noise identities using
  `Optimization.metricProj`, and joint satisfiability witness.
-/

public noncomputable section

namespace Papers.arxiv_2509_19561

open Filter Finset MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology

/-! ### Adapted Nonnegative and `p`-Summable Sequence Spaces -/

section SequenceSpaces
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Space `ℓ⁺(ℱ)` of `ℱ`-strongly adapted nonnegative real random sequences. -/
def InEllPlus (ℱ : Filtration ℕ mΩ) (a : ℕ → Ω → ℝ) : Prop :=
  (∀ k, StronglyMeasurable[ℱ k] (a k)) ∧ ∀ k ω, 0 ≤ a k ω
/-- Defining formula for `InEllPlus`. -/
theorem inEllPlus_def (ℱ : Filtration ℕ mΩ) (a : ℕ → Ω → ℝ) :
    InEllPlus ℱ a = ((∀ k, StronglyMeasurable[ℱ k] (a k)) ∧ ∀ k ω, 0 ≤ a k ω) := by rfl
/-- Characterization of `InEllPlus`. -/
@[simp, grind =] theorem inEllPlus_iff {ℱ : Filtration ℕ mΩ} {a : ℕ → Ω → ℝ} :
    InEllPlus ℱ a ↔ (∀ k, StronglyMeasurable[ℱ k] (a k)) ∧ ∀ k ω, 0 ≤ a k ω := by exact Iff.rfl

/-- Space `ℓᵖ₊(ℱ)` of `ℱ`-adapted nonnegative random sequences `p`-summable `μ`-almost surely
(`0 < p`). -/
def InEllPPlus (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (p : ℝ) (a : ℕ → Ω → ℝ) : Prop :=
  0 < p ∧ InEllPlus ℱ a ∧ ∀ᵐ ω ∂μ, Summable (fun k ↦ (a k ω) ^ p)
/-- Defining formula for `InEllPPlus`. -/
theorem inEllPPlus_def (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (p : ℝ) (a : ℕ → Ω → ℝ) :
    InEllPPlus ℱ μ p a =
      (0 < p ∧ InEllPlus ℱ a ∧ ∀ᵐ ω ∂μ, Summable (fun k ↦ (a k ω) ^ p)) := by rfl
/-- Characterization of `InEllPPlus`. -/
@[simp, grind =] theorem inEllPPlus_iff {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {p : ℝ}
    {a : ℕ → Ω → ℝ} :
    InEllPPlus ℱ μ p a ↔ 0 < p ∧ InEllPlus ℱ a ∧ ∀ᵐ ω ∂μ, Summable (fun k ↦ (a k ω) ^ p) := by
  exact Iff.rfl

/-- Space `ℓᵖ₊` of deterministic nonnegative `p`-summable real sequences (`0 < p`). -/
def InDetEllPPlus (p : ℝ) (a : ℕ → ℝ) : Prop :=
  0 < p ∧ (∀ k, 0 ≤ a k) ∧ Summable (fun k ↦ (a k) ^ p)
/-- Defining formula for `InDetEllPPlus`. -/
theorem inDetEllPPlus_def (p : ℝ) (a : ℕ → ℝ) :
    InDetEllPPlus p a = (0 < p ∧ (∀ k, 0 ≤ a k) ∧ Summable (fun k ↦ (a k) ^ p)) := by rfl
/-- Characterization of `InDetEllPPlus`. -/
@[simp, grind =] theorem inDetEllPPlus_iff {p : ℝ} {a : ℕ → ℝ} :
    InDetEllPPlus p a ↔ 0 < p ∧ (∀ k, 0 ≤ a k) ∧ Summable (fun k ↦ (a k) ^ p) := by exact Iff.rfl

end SequenceSpaces

/-! ### Hilbert-Space Conditional Expectation Orthogonality and `L²` Algebra -/

section CondExpHilbert
variable {Ω H : Type*} {m m₁ m₂ m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Cauchy--Schwarz `L¹` integrability of the pointwise inner product of two `L²(μ; H)` maps. -/
theorem memLp_two_inner_integrable {X Z : Ω → H} (hX : MemLp X 2 μ) (hZ : MemLp Z 2 μ) :
    Integrable (fun ω ↦ ⟪X ω, Z ω⟫_ℝ) μ := by
  have hdom : Integrable (fun ω ↦ (1 / 2 : ℝ) * (‖X ω‖ ^ 2 + ‖Z ω‖ ^ 2)) μ :=
    ((hX.integrable_norm_pow two_ne_zero).add (hZ.integrable_norm_pow two_ne_zero)).const_mul _
  refine hdom.mono' (hX.aestronglyMeasurable.inner hZ.aestronglyMeasurable)
    (ae_of_all μ fun ω ↦ ?_)
  have hcs : |⟪X ω, Z ω⟫_ℝ| ≤ ‖X ω‖ * ‖Z ω‖ := by
    simpa [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (X ω) (Z ω)
  rw [Real.norm_eq_abs]; nlinarith [sq_nonneg (‖X ω‖ - ‖Z ω‖)]

/-- Pull-out identity for Hilbert-space conditional expectation: for `X, Z ∈ L²(μ; H)` with `Z`
almost-everywhere `m`-strongly measurable on a finite measure space,
`μ[⟪X, Z⟫_ℝ | m] =ᵐ[μ] ⟪μ[X | m], Z⟫_ℝ`. -/
theorem condExp_inner_eq_inner_condExp [CompleteSpace H] [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {X Z : Ω → H} (hX : MemLp X 2 μ) (hZm : AEStronglyMeasurable[m] Z μ) (hZ : MemLp Z 2 μ) :
    μ[fun ω ↦ ⟪X ω, Z ω⟫_ℝ | m] =ᵐ[μ] fun ω ↦ ⟪μ[X | m] ω, Z ω⟫_ℝ := by
  symm
  have hg_int : Integrable (fun ω ↦ ⟪μ[X | m] ω, Z ω⟫_ℝ) μ :=
    memLp_two_inner_integrable (hX.condExp (m := m) one_le_two) hZ
  refine ae_eq_condExp_of_forall_setIntegral_eq hm (memLp_two_inner_integrable hX hZ)
    (fun _ _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_)
    (stronglyMeasurable_condExp.aestronglyMeasurable.inner hZm)
  have hs0 : MeasurableSet s := hm s hs
  have hZind_m : AEStronglyMeasurable[m] (s.indicator Z) μ :=
    (hZm.stronglyMeasurable_mk.indicator hs).aestronglyMeasurable.congr
      (by filter_upwards [hZm.ae_eq_mk] with ω hω; by_cases hωs : ω ∈ s <;> simp [hωs, hω])
  have hint (Y : Ω → H) : ∫ ω in s, ⟪Y ω, Z ω⟫_ℝ ∂μ = ∫ ω, ⟪Y ω, s.indicator Z ω⟫_ℝ ∂μ := by
    rw [← integral_indicator hs0]
    exact integral_congr_ae (ae_of_all μ fun ω ↦ by by_cases hω : ω ∈ s <;> simp [hω])
  rw [hint (μ[X | m]), hint X, (ProbabilityTheory.integral_inner_eq_integral_inner_condExp hm hX
    hZind_m (MemLp.indicator hs0.nullMeasurableSet hZ)).symm]

/-- Conditional expectation orthogonality when `μ[X | m] =ᵐ[μ] 0` and `Z` is `m`-measurable. -/
theorem condExp_inner_eq_zero_of_condExp_eq_zero [CompleteSpace H] [IsFiniteMeasure μ]
    (hm : m ≤ m₀) {X Z : Ω → H} (hX : MemLp X 2 μ) (hZm : AEStronglyMeasurable[m] Z μ)
    (hZ : MemLp Z 2 μ) (hX0 : μ[X | m] =ᵐ[μ] 0) :
    μ[fun ω ↦ ⟪X ω, Z ω⟫_ℝ | m] =ᵐ[μ] 0 := by
  filter_upwards [condExp_inner_eq_inner_condExp hm hX hZm hZ, hX0] with ω hω h0
  simp [hω, h0]

/-- Tower conditional orthogonality: if `m₁ ≤ m₂ ≤ m₀`, `Z` is `m₂`-measurable in `L²`, and
`μ[X | m₂] =ᵐ[μ] 0`, then `μ[⟪X, Z⟫_ℝ | m₁] =ᵐ[μ] 0`. -/
theorem condExp_inner_eq_zero_of_le_of_condExp_eq_zero [CompleteSpace H] [IsFiniteMeasure μ]
    (hm₁ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) {X Z : Ω → H} (hX : MemLp X 2 μ)
    (hZm₂ : AEStronglyMeasurable[m₂] Z μ) (hZ : MemLp Z 2 μ) (hX0 : μ[X | m₂] =ᵐ[μ] 0) :
    μ[fun ω ↦ ⟪X ω, Z ω⟫_ℝ | m₁] =ᵐ[μ] 0 :=
  (condExp_condExp_of_le hm₁ hm₂).symm.trans
    ((condExp_congr_ae (condExp_inner_eq_zero_of_condExp_eq_zero hm₂ hX hZm₂ hZ hX0)).trans
      (by simp))

end CondExpHilbert

/-! ### Conditional Second Moment, Conditional Standard Deviation, and Minibatch Sampling -/

section CondVarianceAndMinibatch
variable {Ω H : Type*} {m m₁ m₂ m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}

section CondSqNorm
variable [SeminormedAddCommGroup H]

/-- Nonnegative `m`-measurable representative `max 0 (μ[‖X‖² | m] ω)` of the conditional squared
norm of `X`. -/
def condSqNorm (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω) (X : Ω → H) (ω : Ω) : ℝ :=
  max 0 (μ[fun ω' ↦ ‖X ω'‖ ^ 2 | m] ω)
/-- Defining formula for `condSqNorm`. -/
theorem condSqNorm_def (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω) (X : Ω → H) :
    condSqNorm m μ X = fun ω ↦ max 0 (μ[fun ω' ↦ ‖X ω'‖ ^ 2 | m] ω) := by rfl
/-- Pointwise evaluation of `condSqNorm`. -/
@[simp, grind =] theorem condSqNorm_apply (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω)
    (X : Ω → H) (ω : Ω) : condSqNorm m μ X ω = max 0 (μ[fun ω' ↦ ‖X ω'‖ ^ 2 | m] ω) := by rfl
/-- Pointwise nonnegativity of `condSqNorm`. -/
theorem condSqNorm_nonneg (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω) (X : Ω → H) (ω : Ω) :
    0 ≤ condSqNorm m μ X ω := le_max_left 0 _
/-- `m`-strong measurability of `condSqNorm m μ X`. -/
theorem stronglyMeasurable_condSqNorm (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω) (X : Ω → H) :
    StronglyMeasurable[m] (condSqNorm m μ X) :=
  @StronglyMeasurable.sup _ _ _ _ m _ _ _ stronglyMeasurable_const stronglyMeasurable_condExp
/-- Almost-everywhere agreement of `condSqNorm m μ X` with `μ[‖X‖² | m]`. -/
theorem condSqNorm_ae_eq_condExp (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω) (X : Ω → H) :
    condSqNorm m μ X =ᵐ[μ] μ[fun ω ↦ ‖X ω‖ ^ 2 | m] := by
  filter_upwards [condExp_nonneg (m := m) (ae_of_all μ fun ω ↦ sq_nonneg ‖X ω‖)] with ω hω
  exact max_eq_right hω
/-- `L¹(μ)` integrability of `condSqNorm m μ X`. -/
theorem integrable_condSqNorm (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω) (X : Ω → H) :
    Integrable (condSqNorm m μ X) μ :=
  integrable_condExp.congr (condSqNorm_ae_eq_condExp m μ X).symm
/-- Total expectation identity `∫ condSqNorm m μ X ∂μ = ∫ ‖X‖² ∂μ` on sigma-finite trims. -/
theorem integral_condSqNorm (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)] (X : Ω → H) :
    ∫ ω, condSqNorm m μ X ω ∂μ = ∫ ω, ‖X ω‖ ^ 2 ∂μ := by
  rw [integral_congr_ae (condSqNorm_ae_eq_condExp m μ X), integral_condExp hm]

/-- Conditional root-mean-square norm `√(condSqNorm m μ X ω)`. -/
def condStd (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω) (X : Ω → H) (ω : Ω) : ℝ :=
  √(condSqNorm m μ X ω)
/-- Defining formula for `condStd`. -/
theorem condStd_def (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω) (X : Ω → H) :
    condStd m μ X = fun ω ↦ √(condSqNorm m μ X ω) := by rfl
/-- Pointwise evaluation of `condStd`. -/
@[simp, grind =] theorem condStd_apply (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω)
    (X : Ω → H) (ω : Ω) : condStd m μ X ω = √(condSqNorm m μ X ω) := by rfl
/-- Pointwise nonnegativity of `condStd`. -/
theorem condStd_nonneg (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω) (X : Ω → H) (ω : Ω) :
    0 ≤ condStd m μ X ω := Real.sqrt_nonneg _
/-- `m`-strong measurability of `condStd m μ X`. -/
theorem stronglyMeasurable_condStd (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω) (X : Ω → H) :
    StronglyMeasurable[m] (condStd m μ X) :=
  Real.continuous_sqrt.comp_stronglyMeasurable (stronglyMeasurable_condSqNorm m μ X)
/-- Squaring `condStd` recovers `condSqNorm` pointwise everywhere. -/
theorem condStd_sq (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω)
    (X : Ω → H) (ω : Ω) : condStd m μ X ω ^ 2 = condSqNorm m μ X ω :=
  Real.sq_sqrt (condSqNorm_nonneg m μ X ω)

end CondSqNorm

section MiniBatchAvg

/-- Empirical average of a vector family `v : α → E` over a finite mini-batch `B : Finset α`:
`(#B : ℝ)⁻¹ • ∑ r ∈ B, v r` (evaluating to `0` on `∅`). -/
noncomputable def miniBatchAvg {α E : Type*} [AddCommMonoid E] [Module ℝ E]
    (v : α → E) (B : Finset α) : E :=
  (#B : ℝ)⁻¹ • ∑ r ∈ B, v r

/-- Definitional expansion of `miniBatchAvg`. -/
theorem miniBatchAvg_def {α E : Type*} [AddCommMonoid E] [Module ℝ E]
    (v : α → E) (B : Finset α) :
    miniBatchAvg v B = (#B : ℝ)⁻¹ • ∑ r ∈ B, v r := by
  rfl

end MiniBatchAvg

section Minibatch
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma miniBatchAvg_sub_eq {N : ℕ} (hN : 0 < N) (g : Fin N → Ω → H) (μGrad : Ω → H)
    (ω : Ω) :
    miniBatchAvg (fun i ↦ g i ω) Finset.univ - μGrad ω =
      (N : ℝ)⁻¹ • ∑ i : Fin N, (g i ω - μGrad ω) := by
  rw [miniBatchAvg_def, Finset.card_univ, Fintype.card_fin, sum_sub_distrib, smul_sub,
    sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN.ne'), one_smul]

/-- Conditional unbiasedness of the minibatch average when each draw is conditionally unbiased. -/
theorem minibatch_condExp_sub_eq_zero [CompleteSpace H] {N : ℕ} (hN : 0 < N)
    {g : Fin N → Ω → H} {μGrad : Ω → H} (hg : ∀ i, Integrable (g i) μ)
    (hμGrad : Integrable μGrad μ) (hunb : ∀ i, μ[fun ω ↦ g i ω - μGrad ω | m] =ᵐ[μ] 0) :
    μ[fun ω ↦ miniBatchAvg (fun i ↦ g i ω) Finset.univ - μGrad ω | m] =ᵐ[μ] 0 := by
  rw [show (fun ω ↦ miniBatchAvg (fun i ↦ g i ω) Finset.univ - μGrad ω) =
      (N : ℝ)⁻¹ • ∑ i : Fin N, fun ω ↦ g i ω - μGrad ω
      by ext ω; rw [Pi.smul_apply, Finset.sum_apply, miniBatchAvg_sub_eq hN]]
  refine (condExp_smul (N : ℝ)⁻¹ _ m).trans ?_
  filter_upwards [condExp_finsetSum (s := Finset.univ) (f := fun i ω ↦ g i ω - μGrad ω)
      (fun i _ ↦ (hg i).sub hμGrad) m, eventually_all.2 hunb] with ω hω h0
  simp [hω, h0]

private lemma norm_finset_sum_sq_eq {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → H) :
    ‖∑ i ∈ s, v i‖ ^ 2 = (∑ i ∈ s, ‖v i‖ ^ 2) + ∑ i ∈ s, ∑ j ∈ s.erase i, ⟪v i, v j⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner,
    Finset.sum_congr rfl fun i _ ↦ inner_sum s v (v i)]
  have hsplit : ∀ i ∈ s, (∑ j ∈ s, ⟪v i, v j⟫_ℝ) =
      ‖v i‖ ^ 2 + ∑ j ∈ s.erase i, ⟪v i, v j⟫_ℝ := fun i hi ↦ by
    rw [← Finset.add_sum_erase s (fun j ↦ ⟪v i, v j⟫_ℝ) hi, real_inner_self_eq_norm_sq]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]

/-- Exact `1 / N` conditional variance scaling for conditionally pairwise-orthogonal minibatch
errors with common conditional variance `v`. -/
theorem minibatch_condSqNorm_eq {N : ℕ} (hN : 0 < N) {g : Fin N → Ω → H} {μGrad : Ω → H}
    {v : Ω → ℝ} (hg : ∀ i, MemLp (g i) 2 μ) (hμGrad : MemLp μGrad 2 μ)
    (horth : ∀ i j, i ≠ j → μ[fun ω ↦ ⟪g i ω - μGrad ω, g j ω - μGrad ω⟫_ℝ | m] =ᵐ[μ] 0)
    (hvar : ∀ i, μ[fun ω ↦ ‖g i ω - μGrad ω‖ ^ 2 | m] =ᵐ[μ] v) :
    μ[fun ω ↦ ‖miniBatchAvg (fun i ↦ g i ω) Finset.univ - μGrad ω‖ ^ 2 | m] =ᵐ[μ]
      (N : ℝ)⁻¹ • v := by
  let d : Fin N → Ω → H := fun i ω ↦ g i ω - μGrad ω
  have hd_sq : ∀ i, Integrable (fun ω ↦ ‖d i ω‖ ^ 2) μ :=
    fun i ↦ ((hg i).sub hμGrad).integrable_norm_pow two_ne_zero
  have hd_in : ∀ i j, Integrable (fun ω ↦ ⟪d i ω, d j ω⟫_ℝ) μ :=
    fun i j ↦ memLp_two_inner_integrable ((hg i).sub hμGrad) ((hg j).sub hμGrad)
  let S₁ : Ω → ℝ := ∑ i : Fin N, fun ω ↦ ‖d i ω‖ ^ 2
  let S₂ : Ω → ℝ := ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, fun ω ↦ ⟪d i ω, d j ω⟫_ℝ
  rw [show (fun ω ↦ ‖miniBatchAvg (fun i ↦ g i ω) Finset.univ - μGrad ω‖ ^ 2) =
      ((N : ℝ)⁻¹ ^ 2) • (S₁ + S₂) by
    ext ω; rw [miniBatchAvg_sub_eq hN, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      norm_finset_sum_sq_eq]; simp [S₁, S₂, d, Finset.sum_apply, smul_eq_mul]]
  have hcond2 : μ[S₂ | m] =ᵐ[μ] 0 := by
    have hinner : ∀ i : Fin N,
        μ[∑ j ∈ Finset.univ.erase i, fun ω ↦ ⟪d i ω, d j ω⟫_ℝ | m] =ᵐ[μ] 0 := fun i ↦ by
      have hall : ∀ᵐ ω ∂μ, ∀ j ∈ Finset.univ.erase i,
          μ[fun ω' ↦ ⟪d i ω', d j ω'⟫_ℝ | m] ω = 0 := by
        rw [eventually_all]; intro j; by_cases hij : j ∈ Finset.univ.erase i
        · filter_upwards [horth i j (Finset.ne_of_mem_erase hij).symm] with ω hω _ using hω
        · exact ae_of_all μ fun _ hmem ↦ (hij hmem).elim
      filter_upwards [condExp_finsetSum (s := Finset.univ.erase i)
        (f := fun j ω ↦ ⟪d i ω, d j ω⟫_ℝ) (fun j _ ↦ hd_in i j) m, hall] with ω hω h0
      rw [hω, Finset.sum_apply, Finset.sum_eq_zero h0]; rfl
    filter_upwards [condExp_finsetSum (s := Finset.univ)
      (f := fun i ↦ ∑ j ∈ Finset.univ.erase i, fun ω ↦ ⟪d i ω, d j ω⟫_ℝ)
      (fun i _ ↦ integrable_finsetSum' _ fun j _ ↦ hd_in i j) m,
      eventually_all.2 hinner] with ω hω h0
    rw [hω, Finset.sum_apply, Finset.sum_eq_zero fun i _ ↦ h0 i]; rfl
  filter_upwards [condExp_smul ((N : ℝ)⁻¹ ^ 2) (S₁ + S₂) m (μ := μ),
    condExp_add (integrable_finsetSum' _ fun i _ ↦ hd_sq i)
      (integrable_finsetSum' _ fun i _ ↦ integrable_finsetSum' _ fun j _ ↦ hd_in i j) m,
    condExp_finsetSum (s := Finset.univ) (f := fun i ω ↦ ‖d i ω‖ ^ 2) (fun i _ ↦ hd_sq i) m,
    hcond2, eventually_all.2 hvar] with ω hsmul hadd hc1 hc2 hv
  simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul] at hsmul hadd hc1 hc2 ⊢
  rw [hsmul, hadd, hc2, add_zero, hc1, Finset.sum_apply, Finset.sum_congr rfl fun i _ ↦ hv i,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  field_simp [hNR]

/-- Conditional variance decomposition and second-moment upper bound for i.i.d. minibatch gradient
sampling. -/
theorem minibatch_condSqNorm_le [CompleteSpace H] [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {N : ℕ} (hN : 0 < N) {g : Fin N → Ω → H} {μGrad : Ω → H}
    (hg : ∀ i, MemLp (g i) 2 μ) (hμGrad_m : AEStronglyMeasurable[m] μGrad μ)
    (hμGrad : MemLp μGrad 2 μ)
    (horth : ∀ i j, i ≠ j → μ[fun ω ↦ ⟪g i ω - μGrad ω, g j ω - μGrad ω⟫_ℝ | m] =ᵐ[μ] 0)
    (hunb : μ[g ⟨0, hN⟩ | m] =ᵐ[μ] μGrad)
    (hident : ∀ i, μ[fun ω ↦ ‖g i ω - μGrad ω‖ ^ 2 | m] =ᵐ[μ]
      μ[fun ω ↦ ‖g ⟨0, hN⟩ ω - μGrad ω‖ ^ 2 | m]) :
    (μ[fun ω ↦ ‖miniBatchAvg (fun i ↦ g i ω) Finset.univ - μGrad ω‖ ^ 2 | m] =ᵐ[μ]
      fun ω ↦ (N : ℝ)⁻¹ * (μ[fun ω' ↦ ‖g ⟨0, hN⟩ ω'‖ ^ 2 | m] ω - ‖μGrad ω‖ ^ 2)) ∧
      (condSqNorm m μ (fun ω ↦ miniBatchAvg (fun i ↦ g i ω) Finset.univ - μGrad ω) ≤ᵐ[μ]
        fun ω ↦ (N : ℝ)⁻¹ * condSqNorm m μ (g ⟨0, hN⟩) ω) := by
  let i0 : Fin N := ⟨0, hN⟩
  let f₁ : Ω → ℝ := fun ω ↦ ‖g i0 ω‖ ^ 2
  let f₂ : Ω → ℝ := fun ω ↦ ‖μGrad ω‖ ^ 2
  let f₃ : Ω → ℝ := fun ω ↦ ⟪g i0 ω, μGrad ω⟫_ℝ
  have hf1 : Integrable f₁ μ := (hg i0).integrable_norm_pow two_ne_zero
  have hf2 : Integrable f₂ μ := hμGrad.integrable_norm_pow two_ne_zero
  have hf3 : Integrable f₃ μ := memLp_two_inner_integrable (hg i0) hμGrad
  have hf2_cond : μ[f₂ | m] =ᵐ[μ] f₂ := by
    have hmk_meas : StronglyMeasurable[m] (fun ω ↦ ‖hμGrad_m.mk μGrad ω‖ ^ 2) :=
      hμGrad_m.stronglyMeasurable_mk.norm.pow 2
    have hmk_ae : f₂ =ᵐ[μ] fun ω ↦ ‖hμGrad_m.mk μGrad ω‖ ^ 2 := by
      filter_upwards [hμGrad_m.ae_eq_mk] with ω hω using by simp [f₂, hω]
    refine (condExp_congr_ae hmk_ae).trans ?_
    rw [condExp_of_stronglyMeasurable hm hmk_meas (hf2.congr hmk_ae)]
    exact hmk_ae.symm
  have hf3_cond : μ[(2 : ℝ) • f₃ | m] =ᵐ[μ] fun ω ↦ 2 * f₂ ω := by
    filter_upwards [condExp_smul (2 : ℝ) f₃ m (μ := μ),
      condExp_inner_eq_inner_condExp hm (hg i0) hμGrad_m hμGrad, hunb] with ω h1 h2 h3
    simp only [Pi.smul_apply, smul_eq_mul, f₃, f₂] at h1 ⊢
    rw [h1, h2, h3, real_inner_self_eq_norm_sq]
  have hbias_var : μ[fun ω ↦ ‖g i0 ω - μGrad ω‖ ^ 2 | m] =ᵐ[μ]
      fun ω ↦ μ[f₁ | m] ω - f₂ ω := by
    rw [show (fun ω ↦ ‖g i0 ω - μGrad ω‖ ^ 2) = (f₁ + f₂) - (2 : ℝ) • f₃ by
      ext ω; simp only [f₁, f₂, f₃, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [norm_sub_sq_real]; ring]
    filter_upwards [condExp_sub (hf1.add hf2) (hf3.smul (2 : ℝ)) m, condExp_add hf1 hf2 m,
      hf2_cond, hf3_cond] with ω hsub hadd hμc hinc
    simp only [Pi.sub_apply, Pi.add_apply] at hsub hadd; rw [hsub, hadd, hμc, hinc]; ring
  have heq : μ[fun ω ↦ ‖miniBatchAvg (fun i ↦ g i ω) Finset.univ - μGrad ω‖ ^ 2 | m] =ᵐ[μ]
      fun ω ↦ (N : ℝ)⁻¹ * (μ[fun ω' ↦ ‖g ⟨0, hN⟩ ω'‖ ^ 2 | m] ω - ‖μGrad ω‖ ^ 2) := by
    filter_upwards [minibatch_condSqNorm_eq hN hg hμGrad horth hident, hbias_var] with ω h1 h2
    simp only [Pi.smul_apply, smul_eq_mul] at h1; rw [h1, h2]
  refine ⟨heq, ?_⟩
  filter_upwards [condSqNorm_ae_eq_condExp m μ
      (fun ω ↦ miniBatchAvg (fun i ↦ g i ω) Finset.univ - μGrad ω),
    condSqNorm_ae_eq_condExp m μ (g i0), heq] with ω h1 h2 h3
  rw [h1, h3, h2]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (by positivity)

/-- Tower conditional second-moment bound across `m₁ ≤ m₂ ≤ m₀` for intermediate minibatch
sampling. -/
theorem minibatch_condSqNorm_tower_le [CompleteSpace H] [IsFiniteMeasure μ]
    (hm₁ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) {N : ℕ} (hN : 0 < N) {g : Fin N → Ω → H} {μGrad : Ω → H}
    (hg : ∀ i, MemLp (g i) 2 μ) (hμGrad_m₂ : AEStronglyMeasurable[m₂] μGrad μ)
    (hμGrad : MemLp μGrad 2 μ)
    (horth : ∀ i j, i ≠ j → μ[fun ω ↦ ⟪g i ω - μGrad ω, g j ω - μGrad ω⟫_ℝ | m₂] =ᵐ[μ] 0)
    (hunb : μ[g ⟨0, hN⟩ | m₂] =ᵐ[μ] μGrad)
    (hident : ∀ i, μ[fun ω ↦ ‖g i ω - μGrad ω‖ ^ 2 | m₂] =ᵐ[μ]
      μ[fun ω ↦ ‖g ⟨0, hN⟩ ω - μGrad ω‖ ^ 2 | m₂]) :
    condSqNorm m₁ μ (fun ω ↦ miniBatchAvg (fun i ↦ g i ω) Finset.univ - μGrad ω) ≤ᵐ[μ]
      fun ω ↦ (N : ℝ)⁻¹ * condSqNorm m₁ μ (g ⟨0, hN⟩) ω := by
  let i0 : Fin N := ⟨0, hN⟩
  have hm₂_le : μ[fun ω ↦ ‖miniBatchAvg (fun i ↦ g i ω) Finset.univ - μGrad ω‖ ^ 2 | m₂] ≤ᵐ[μ]
      (N : ℝ)⁻¹ • μ[fun ω ↦ ‖g i0 ω‖ ^ 2 | m₂] := by
    filter_upwards [(minibatch_condSqNorm_le hm₂ hN hg hμGrad_m₂ hμGrad horth hunb hident).1]
      with ω hω
    rw [hω, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (by positivity)
  filter_upwards [condSqNorm_ae_eq_condExp m₁ μ
      (fun ω ↦ miniBatchAvg (fun i ↦ g i ω) Finset.univ - μGrad ω),
    condSqNorm_ae_eq_condExp m₁ μ (g i0),
    condExp_condExp_of_le
      (f := fun ω ↦ ‖miniBatchAvg (fun i ↦ g i ω) Finset.univ - μGrad ω‖ ^ 2) hm₁ hm₂ (μ := μ),
    condExp_mono (m := m₁) integrable_condExp (integrable_condExp.smul (N : ℝ)⁻¹) hm₂_le,
    condExp_smul (N : ℝ)⁻¹ (μ[fun ω ↦ ‖g i0 ω‖ ^ 2 | m₂]) m₁ (μ := μ),
    condExp_condExp_of_le (f := fun ω ↦ ‖g i0 ω‖ ^ 2) hm₁ hm₂ (μ := μ)]
    with ω hc1 hc2 htl hm_le hs htr
  simp only [Pi.smul_apply, smul_eq_mul] at hs
  rw [hc1, ← htl, hc2, ← htr, ← hs]; exact hm_le

end Minibatch
end CondVarianceAndMinibatch

/-! ### S-IGAHD Recurrence and Stochastic Lyapunov Objects -/

section StochLyapunovDefs
variable {Ω H : Type*}

section BasicDefs
variable [NormedAddCommGroup H] [Module ℝ H]

/-- Stochastic Lyapunov anchor process
`z_k(ω) = x_{k-1}(ω) + t_k • (x_k(ω) - x_{k-1}(ω) + (β_{k-1} √s_{k-1}) • gradf(x_{k-1}(ω)))`. -/
def stochZ (gradf : H → H) (x : ℕ → Ω → H) (s β : ℕ → ℝ) (α : ℝ) (k : ℕ) (ω : Ω) : H :=
  x (k - 1) ω +
    timeScale α k • (x k ω - x (k - 1) ω + (β (k - 1) * √(s (k - 1))) • gradf (x (k - 1) ω))
/-- Defining formula for `stochZ`. -/
theorem stochZ_def (gradf : H → H) (x : ℕ → Ω → H) (s β : ℕ → ℝ) (α : ℝ) :
    stochZ gradf x s β α = fun k ω ↦ x (k - 1) ω + timeScale α k •
      (x k ω - x (k - 1) ω + (β (k - 1) * √(s (k - 1))) • gradf (x (k - 1) ω)) := by rfl
/-- Pointwise evaluation of `stochZ`. -/
@[simp, grind =] theorem stochZ_apply (gradf : H → H) (x : ℕ → Ω → H) (s β : ℕ → ℝ) (α : ℝ)
    (k : ℕ) (ω : Ω) : stochZ gradf x s β α k ω = x (k - 1) ω + timeScale α k •
      (x k ω - x (k - 1) ω + (β (k - 1) * √(s (k - 1))) • gradf (x (k - 1) ω)) := by rfl
/-- Samplewise relation `stochZ(ω) - xStar = detLyapVec(x(·, ω), xStar)`. -/
theorem stochZ_sub_eq_detLyapVec (gradf : H → H) (x : ℕ → Ω → H) (s β : ℕ → ℝ) (α : ℝ)
    (xStar : H) (k : ℕ) (ω : Ω) :
    stochZ gradf x s β α k ω - xStar = detLyapVec gradf (fun n ↦ x n ω) s β α xStar k := by
  rw [stochZ_apply, detLyapVec_apply]; abel

/-- Minimizer-choice-free stochastic Lyapunov process
`V_k(ω) = s_k t_k² (f(x_k(ω)) - minVal) + (1/2) dist(z_k(ω), argminSet f)²`. -/
def stochLyapV (f : H → ℝ) (gradf : H → H) (x : ℕ → Ω → H) (s β : ℕ → ℝ) (α minVal : ℝ)
    (k : ℕ) (ω : Ω) : ℝ :=
  s k * timeScale α k ^ 2 * (f (x k ω) - minVal) +
    (1 / 2 : ℝ) * Metric.infDist (stochZ gradf x s β α k ω) (argminSet f) ^ 2
/-- Defining formula for `stochLyapV`. -/
theorem stochLyapV_def (f : H → ℝ) (gradf : H → H) (x : ℕ → Ω → H) (s β : ℕ → ℝ)
    (α minVal : ℝ) : stochLyapV f gradf x s β α minVal = fun k ω ↦
      s k * timeScale α k ^ 2 * (f (x k ω) - minVal) +
        (1 / 2 : ℝ) * Metric.infDist (stochZ gradf x s β α k ω) (argminSet f) ^ 2 := by rfl
/-- Pointwise evaluation of `stochLyapV`. -/
@[simp, grind =] theorem stochLyapV_apply (f : H → ℝ) (gradf : H → H) (x : ℕ → Ω → H)
    (s β : ℕ → ℝ) (α minVal : ℝ) (k : ℕ) (ω : Ω) :
    stochLyapV f gradf x s β α minVal k ω =
      s k * timeScale α k ^ 2 * (f (x k ω) - minVal) +
        (1 / 2 : ℝ) * Metric.infDist (stochZ gradf x s β α k ω) (argminSet f) ^ 2 := by rfl
/-- Nonnegativity of `stochLyapV` when `0 ≤ s k` and `xStar ∈ argminSet f`. -/
theorem stochLyapV_nonneg {f : H → ℝ} {gradf : H → H} {x : ℕ → Ω → H} {s β : ℕ → ℝ} {α : ℝ}
    {xStar : H} (hxStar : xStar ∈ argminSet f) {k : ℕ} (hs : 0 ≤ s k) (ω : Ω) :
    0 ≤ stochLyapV f gradf x s β α (f xStar) k ω := by
  rw [stochLyapV_apply]
  exact add_nonneg (mul_nonneg (mul_nonneg hs (sq_nonneg (timeScale α k)))
    (sub_nonneg_of_mem_argminSet hxStar (x k ω))) (by positivity)

/-- Combined stochastic gradient-noise vector
`M_k = (β_k √s_k t_{k+1}) • Mx_k - (β_{k-1} √s_{k-1} t_k) • MxPrev_k + (s_k t_{k+1}) • My_k`. -/
def stochErrM (Mx MxPrev My : ℕ → Ω → H) (s β : ℕ → ℝ) (α : ℝ) (k : ℕ) (ω : Ω) : H :=
  (β k * √(s k) * timeScale α (k + 1)) • Mx k ω -
    (β (k - 1) * √(s (k - 1)) * timeScale α k) • MxPrev k ω +
    (s k * timeScale α (k + 1)) • My k ω
/-- Defining formula for `stochErrM`. -/
theorem stochErrM_def (Mx MxPrev My : ℕ → Ω → H) (s β : ℕ → ℝ) (α : ℝ) :
    stochErrM Mx MxPrev My s β α = fun k ω ↦
      (β k * √(s k) * timeScale α (k + 1)) • Mx k ω -
        (β (k - 1) * √(s (k - 1)) * timeScale α k) • MxPrev k ω +
        (s k * timeScale α (k + 1)) • My k ω := by rfl
/-- Pointwise evaluation of `stochErrM`. -/
@[simp, grind =] theorem stochErrM_apply (Mx MxPrev My : ℕ → Ω → H) (s β : ℕ → ℝ) (α : ℝ)
    (k : ℕ) (ω : Ω) : stochErrM Mx MxPrev My s β α k ω =
      (β k * √(s k) * timeScale α (k + 1)) • Mx k ω -
        (β (k - 1) * √(s (k - 1)) * timeScale α k) • MxPrev k ω +
        (s k * timeScale α (k + 1)) • My k ω := by rfl

/-- Conditional variance noise coefficient
`e_k = 4 β_k² s_k σ_{x,k}² + β_{k-1}² s_{k-1} σ_{x⁻,k}² + 4 s_k² σ_{y,k}²`. -/
def stochErrorCoeff (σx σxPrev σy : ℕ → Ω → ℝ) (s β : ℕ → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  4 * β k ^ 2 * s k * σx k ω ^ 2 + β (k - 1) ^ 2 * s (k - 1) * σxPrev k ω ^ 2 +
    4 * s k ^ 2 * σy k ω ^ 2
/-- Defining formula for `stochErrorCoeff`. -/
theorem stochErrorCoeff_def (σx σxPrev σy : ℕ → Ω → ℝ) (s β : ℕ → ℝ) :
    stochErrorCoeff σx σxPrev σy s β = fun k ω ↦
      4 * β k ^ 2 * s k * σx k ω ^ 2 + β (k - 1) ^ 2 * s (k - 1) * σxPrev k ω ^ 2 +
        4 * s k ^ 2 * σy k ω ^ 2 := by rfl
/-- Pointwise evaluation of `stochErrorCoeff`. -/
@[simp, grind =] theorem stochErrorCoeff_apply (σx σxPrev σy : ℕ → Ω → ℝ) (s β : ℕ → ℝ)
    (k : ℕ) (ω : Ω) : stochErrorCoeff σx σxPrev σy s β k ω =
      4 * β k ^ 2 * s k * σx k ω ^ 2 + β (k - 1) ^ 2 * s (k - 1) * σxPrev k ω ^ 2 +
        4 * s k ^ 2 * σy k ω ^ 2 := by rfl
/-- Pointwise nonnegativity of `stochErrorCoeff` when step-sizes `s` are nonnegative. -/
theorem stochErrorCoeff_nonneg {σx σxPrev σy : ℕ → Ω → ℝ} {s β : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n)
    (k : ℕ) (ω : Ω) : 0 ≤ stochErrorCoeff σx σxPrev σy s β k ω := by
  rw [stochErrorCoeff_apply]; have := hs k; have := hs (k - 1); positivity

end BasicDefs

section RecurrenceAndPropagation
variable {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Stochastic Inertial Gradient Algorithm with Hessian Driven Damping (S-IGAHD) recurrence,
two-stage filtration `ℱ k ≤ 𝒢 k ≤ ℱ (k + 1)`, `L²(μ)` integrability, and conditional unbiasedness
and cross-sample orthogonality assumptions. -/
structure IsStochIGAHD (ℱ : Filtration ℕ mΩ) (𝒢 : ℕ → MeasurableSpace Ω) (μ : Measure[mΩ] Ω)
    (gradf : H → H) (x y Gx GxPrev Gy Mx MxPrev My : ℕ → Ω → H) (s β : ℕ → ℝ)
    (α L : ℝ) : Prop where
  /-- Viscous damping threshold `3 ≤ α`. -/
  alpha_ge_three : 3 ≤ α
  /-- Initialization identity `x 1 = x 0`. -/
  x_one_eq_x_zero : x 1 = x 0
  /-- Positive step-sizes bounded above by `1 / L` (`0 < s k ∧ s k * L ≤ 1`). -/
  step_bounds : ∀ k, 0 < s k ∧ s k * L ≤ 1
  /-- Nonincreasing step-size schedule `s (k + 1) ≤ s k`. -/
  step_succ_le : ∀ k, s (k + 1) ≤ s k
  /-- Hessian-driven damping parameter range `0 < β k ∧ β k < √(s k) / 2`. -/
  beta_bounds : ∀ k, 0 < β k ∧ β k < √(s k) / 2
  /-- Extrapolated `y`-update formula for `k ≥ 1`. -/
  y_step : ∀ k ≥ 1, ∀ ω, y k ω = x k ω + alphaCoeff α k • (x k ω - x (k - 1) ω) -
    (β k * √(s k)) • Gx k ω + (β (k - 1) * √(s (k - 1)) * (1 - 1 / (k : ℝ))) • GxPrev k ω
  /-- Gradient-step `x`-update formula for `k ≥ 1`. -/
  x_step : ∀ k ≥ 1, ∀ ω, x (k + 1) ω = y k ω - s k • Gy k ω
  /-- Stochastic gradient residual at `x_k`. -/
  mx_eq : ∀ k ω, Mx k ω = Gx k ω - gradf (x k ω)
  /-- Stochastic gradient residual at `x_{k-1}`. -/
  mxPrev_eq : ∀ k ω, MxPrev k ω = GxPrev k ω - gradf (x (k - 1) ω)
  /-- Stochastic gradient residual at `y_k`. -/
  my_eq : ∀ k ω, My k ω = Gy k ω - gradf (y k ω)
  /-- Two-stage filtration sandwich `ℱ k ≤ 𝒢 k ≤ ℱ (k + 1)`. -/
  filtration_le : ∀ k, ℱ k ≤ 𝒢 k ∧ 𝒢 k ≤ ℱ (k + 1)
  /-- `ℱ k`-strong measurability of `x k`. -/
  stronglyMeasurable_x : ∀ k, StronglyMeasurable[ℱ k] (x k)
  /-- `𝒢 k`-strong measurability of `y k`. -/
  stronglyMeasurable_y : ∀ k, StronglyMeasurable[𝒢 k] (y k)
  /-- `𝒢 k`-strong measurability of `Mx k`. -/
  stronglyMeasurable_mx : ∀ k, StronglyMeasurable[𝒢 k] (Mx k)
  /-- `𝒢 k`-strong measurability of `MxPrev k`. -/
  stronglyMeasurable_mxPrev : ∀ k, StronglyMeasurable[𝒢 k] (MxPrev k)
  /-- `ℱ (k + 1)`-strong measurability of `My k`. -/
  stronglyMeasurable_my : ∀ k, StronglyMeasurable[ℱ (k + 1)] (My k)
  /-- Square-integrability of initial iterate `x 0`. -/
  memLp_x_zero : MemLp (x 0) 2 μ
  /-- Square-integrability of stochastic gradient errors `Mx k`, `MxPrev k`, `My k`. -/
  memLp_errors : ∀ k, MemLp (Mx k) 2 μ ∧ MemLp (MxPrev k) 2 μ ∧ MemLp (My k) 2 μ
  /-- Conditional unbiasedness `μ[Mx k | ℱ k] =ᵐ[μ] 0`. -/
  condExp_mx_eq_zero : ∀ k, μ[Mx k | ℱ k] =ᵐ[μ] 0
  /-- Conditional unbiasedness `μ[MxPrev k | ℱ k] =ᵐ[μ] 0`. -/
  condExp_mxPrev_eq_zero : ∀ k, μ[MxPrev k | ℱ k] =ᵐ[μ] 0
  /-- Intermediate conditional unbiasedness `μ[My k | 𝒢 k] =ᵐ[μ] 0`. -/
  condExp_my_eq_zero : ∀ k, μ[My k | 𝒢 k] =ᵐ[μ] 0
  /-- Conditional orthogonality `μ[⟪Mx k, MxPrev k⟫_ℝ | ℱ k] =ᵐ[μ] 0`. -/
  condExp_inner_mx_mxPrev_eq_zero : ∀ k, μ[fun ω ↦ ⟪Mx k ω, MxPrev k ω⟫_ℝ | ℱ k] =ᵐ[μ] 0

namespace IsStochIGAHD
variable {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω} {μ : Measure[mΩ] Ω}
  {f : H → ℝ} {gradf : H → H} {x y Gx GxPrev Gy Mx MxPrev My : ℕ → Ω → H}
  {s β : ℕ → ℝ} {α L : ℝ}

/-- Viscous damping parameter satisfies `1 < α`. -/
theorem alpha_gt_one (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L) :
    1 < α := by linarith [h.alpha_ge_three]
/-- Step-sizes are strictly positive at every iteration. -/
theorem step_pos (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L) (k : ℕ) :
    0 < s k := (h.step_bounds k).1
/-- Step-sizes are nonnegative at every iteration. -/
theorem step_nonneg (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L) (k : ℕ) :
    0 ≤ s k := (h.step_pos k).le
/-- Step-sizes satisfy `s k * L ≤ 1` at every iteration. -/
theorem step_mul_L_le_one (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (k : ℕ) : s k * L ≤ 1 := (h.step_bounds k).2
/-- Step-size sequence `s` is antitone on `ℕ`. -/
theorem step_antitone (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L) :
    Antitone s := antitone_nat_of_succ_le h.step_succ_le
/-- Hessian damping parameters `β k` are strictly positive. -/
theorem beta_pos (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L) (k : ℕ) :
    0 < β k := (h.beta_bounds k).1
/-- Hessian damping parameters `β k` are nonnegative. -/
theorem beta_nonneg (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L) (k : ℕ) :
    0 ≤ β k := (h.beta_pos k).le
/-- Hessian damping parameters satisfy `β k < √(s k) / 2`. -/
theorem beta_lt_half_sqrt (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (k : ℕ) : β k < √(s k) / 2 := (h.beta_bounds k).2
/-- First-stage filtration inclusion `ℱ k ≤ 𝒢 k`. -/
theorem filtration_le_mid (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (k : ℕ) : ℱ k ≤ 𝒢 k := (h.filtration_le k).1
/-- Second-stage filtration inclusion `𝒢 k ≤ ℱ (k + 1)`. -/
theorem mid_le_filtration_succ
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L) (k : ℕ) :
    𝒢 k ≤ ℱ (k + 1) := (h.filtration_le k).2
/-- Ambient measurability inclusion `𝒢 k ≤ mΩ`. -/
theorem mid_le_ambient (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (k : ℕ) : 𝒢 k ≤ mΩ := (h.mid_le_filtration_succ k).trans (ℱ.le (k + 1))
/-- Square-integrability of `Mx k`. -/
theorem memLp_mx (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L) (k : ℕ) :
    MemLp (Mx k) 2 μ := (h.memLp_errors k).1
/-- Square-integrability of `MxPrev k`. -/
theorem memLp_mxPrev (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (k : ℕ) : MemLp (MxPrev k) 2 μ := (h.memLp_errors k).2.1
/-- Square-integrability of `My k`. -/
theorem memLp_my (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L) (k : ℕ) :
    MemLp (My k) 2 μ := (h.memLp_errors k).2.2

/-- Decomposed `Gx` identity `Gx k ω = gradf (x k ω) + Mx k ω`. -/
theorem gx_eq_grad_add_mx (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (k : ℕ) (ω : Ω) : Gx k ω = gradf (x k ω) + Mx k ω := by
  rw [← sub_add_cancel (Gx k ω) (gradf (x k ω)), ← h.mx_eq k ω]; abel
/-- Decomposed `GxPrev` identity `GxPrev k ω = gradf (x (k - 1) ω) + MxPrev k ω`. -/
theorem gxPrev_eq_grad_add_mxPrev
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L) (k : ℕ) (ω : Ω) :
    GxPrev k ω = gradf (x (k - 1) ω) + MxPrev k ω := by
  rw [← sub_add_cancel (GxPrev k ω) (gradf (x (k - 1) ω)), ← h.mxPrev_eq k ω]; abel
/-- Decomposed `Gy` identity `Gy k ω = gradf (y k ω) + My k ω`. -/
theorem gy_eq_grad_add_my (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (k : ℕ) (ω : Ω) : Gy k ω = gradf (y k ω) + My k ω := by
  rw [← sub_add_cancel (Gy k ω) (gradf (y k ω)), ← h.my_eq k ω]; abel

/-- Decomposed `y`-step formula in terms of true gradients and stochastic noise terms. -/
theorem y_step_grad_add_err (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    y k ω = x k ω + alphaCoeff α k • (x k ω - x (k - 1) ω) -
      (β k * √(s k)) • (gradf (x k ω) + Mx k ω) +
      (β (k - 1) * √(s (k - 1)) * (1 - 1 / (k : ℝ))) • (gradf (x (k - 1) ω) + MxPrev k ω) := by
  rw [h.y_step k hk ω, h.gx_eq_grad_add_mx k ω, h.gxPrev_eq_grad_add_mxPrev k ω]
/-- Decomposed `x`-step formula in terms of true gradients and stochastic noise terms. -/
theorem x_step_grad_add_err (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    x (k + 1) ω = y k ω - s k • (gradf (y k ω) + My k ω) := by
  rw [h.x_step k hk ω, h.gy_eq_grad_add_my k ω]

omit [InnerProductSpace ℝ H] in
private lemma memLp_lipschitz_comp [IsFiniteMeasure μ] {g : H → H} {C : ℝ} (hg : Continuous g)
    (hlip : ∀ u, ‖g u - g 0‖ ≤ C * ‖u‖) {Z : Ω → H} (hZ : MemLp Z 2 μ) :
    MemLp (fun ω ↦ g (Z ω)) 2 μ := by
  refine MemLp.mono' ((hZ.norm.const_smul C).add (memLp_const ‖g 0‖))
    (hg.comp_aestronglyMeasurable hZ.aestronglyMeasurable) (ae_of_all μ fun ω ↦ ?_)
  calc ‖g (Z ω)‖ = ‖(g (Z ω) - g 0) + g 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖g (Z ω) - g 0‖ + ‖g 0‖ := norm_add_le _ _
    _ ≤ C * ‖Z ω‖ + ‖g 0‖ := by linarith [hlip (Z ω)]

private lemma memLp_gradf_comp [IsFiniteMeasure μ] (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    {Z : Ω → H} (hZ : MemLp Z 2 μ) : MemLp (fun ω ↦ gradf (Z ω)) 2 μ :=
  memLp_lipschitz_comp hsmooth.continuous_grad
    (fun u ↦ by simpa [sub_zero] using hsmooth.lipschitz u 0) hZ

private lemma memLp_y_of_memLp_x [IsFiniteMeasure μ]
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {k : ℕ} (hk : 1 ≤ k)
    (hx_k : MemLp (x k) 2 μ) (hx_prev : MemLp (x (k - 1)) 2 μ) : MemLp (y k) 2 μ := by
  rw [show y k = (x k + alphaCoeff α k • (x k - x (k - 1))) -
      (β k * √(s k)) • (fun ω ↦ gradf (x k ω) + Mx k ω) +
      (β (k - 1) * √(s (k - 1)) * (1 - 1 / (k : ℝ))) •
        (fun ω ↦ gradf (x (k - 1) ω) + MxPrev k ω) from funext (h.y_step_grad_add_err hk)]
  exact ((hx_k.add ((hx_k.sub hx_prev).const_smul _)).sub
    (((memLp_gradf_comp hsmooth hx_k).add (h.memLp_mx k)).const_smul _)).add
    (((memLp_gradf_comp hsmooth hx_prev).add (h.memLp_mxPrev k)).const_smul _)

/-- Inductive `L²(μ)` propagation for all iterates `x k` under `L`-smoothness. -/
theorem memLp_x [IsFiniteMeasure μ]
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) : ∀ k, MemLp (x k) 2 μ
  | 0 => h.memLp_x_zero
  | 1 => h.x_one_eq_x_zero ▸ h.memLp_x_zero
  | m + 2 => by
      have hy_m1 := h.memLp_y_of_memLp_x hsmooth (Nat.succ_pos m)
        (h.memLp_x hsmooth (m + 1)) (h.memLp_x hsmooth m)
      rw [show x (m + 2) = y (m + 1) - s (m + 1) • fun ω ↦ gradf (y (m + 1) ω) + My (m + 1) ω
        from funext (h.x_step_grad_add_err (Nat.succ_pos m))]
      exact hy_m1.sub (((memLp_gradf_comp hsmooth hy_m1).add (h.memLp_my (m + 1))).const_smul _)

/-- Square-integrability of the extrapolated iterate `y k` for every `k ≥ 1`. -/
theorem memLp_y [IsFiniteMeasure μ]
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {k : ℕ} (hk : 1 ≤ k) : MemLp (y k) 2 μ :=
  h.memLp_y_of_memLp_x hsmooth hk (h.memLp_x hsmooth k) (h.memLp_x hsmooth (k - 1))

/-- Square-integrability of the stochastic anchor process `stochZ` at every iteration `k`. -/
theorem memLp_stochZ [IsFiniteMeasure μ]
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (k : ℕ) :
    MemLp (stochZ gradf x s β α k) 2 μ := by
  have hx_k := h.memLp_x hsmooth k
  have hx_prev := h.memLp_x hsmooth (k - 1)
  rw [show stochZ gradf x s β α k = x (k - 1) + timeScale α k •
      ((x k - x (k - 1)) + (β (k - 1) * √(s (k - 1))) • fun ω ↦ gradf (x (k - 1) ω))
      by ext ω; simp [stochZ_apply]]
  exact hx_prev.add (((hx_k.sub hx_prev).add
    ((memLp_gradf_comp hsmooth hx_prev).const_smul _)).const_smul _)

/-- Strong adaptedness of `stochZ` to the filtration `ℱ`. -/
theorem stronglyAdapted_stochZ
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) :
    StronglyAdapted ℱ (stochZ gradf x s β α) := fun k ↦ by
  have hx_prev := (h.stronglyMeasurable_x (k - 1)).mono (ℱ.mono (Nat.sub_le k 1))
  rw [show stochZ gradf x s β α k = x (k - 1) + timeScale α k •
      ((x k - x (k - 1)) + (β (k - 1) * √(s (k - 1))) • fun ω ↦ gradf (x (k - 1) ω))
      by ext ω; simp [stochZ_apply]]
  exact hx_prev.add ((((h.stronglyMeasurable_x k).sub hx_prev).add
    ((hsmooth.continuous_grad.comp_stronglyMeasurable hx_prev).const_smul _)).const_smul _)

/-- Strong adaptedness of `stochLyapV` to the filtration `ℱ`. -/
theorem stronglyAdapted_stochLyapV
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (minVal : ℝ) :
    StronglyAdapted ℱ (stochLyapV f gradf x s β α minVal) := fun k ↦ by
  have hf_meas : StronglyMeasurable[ℱ k] (fun ω ↦ f (x k ω) - minVal) :=
    (hsmooth.continuous.comp_stronglyMeasurable (h.stronglyMeasurable_x k)).sub
      stronglyMeasurable_const
  have hd_meas := ((Metric.continuous_infDist_pt (s := argminSet f)).comp_stronglyMeasurable
    (h.stronglyAdapted_stochZ hsmooth k)).pow 2
  rw [show stochLyapV f gradf x s β α minVal k =
      (s k * timeScale α k ^ 2) • (fun ω ↦ f (x k ω) - minVal) +
        (1 / 2 : ℝ) • fun ω ↦ Metric.infDist (stochZ gradf x s β α k ω) (argminSet f) ^ 2
      by ext ω; simp [stochLyapV_apply, smul_eq_mul]]
  exact (hf_meas.const_smul _).add (hd_meas.const_smul _)

/-- `L¹(μ)` integrability of `stochLyapV` at every iteration `k` under `ConvexSmoothProblem`. -/
theorem integrable_stochLyapV [IsFiniteMeasure μ]
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hprob : ConvexSmoothProblem f gradf L) (minVal : ℝ) (k : ℕ) :
    Integrable (stochLyapV f gradf x s β α minVal k) μ := by
  obtain ⟨xStar, hxStar⟩ := hprob.nonempty_argminSet
  have hx_k := h.memLp_x hprob.hasLipschitzGrad k
  have hz_k := h.memLp_stochZ hprob.hasLipschitzGrad k
  have hf_int : Integrable (fun ω ↦ f (x k ω) - minVal) μ := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ f (x k ω) - minVal) μ :=
      (hprob.hasLipschitzGrad.continuous.comp_aestronglyMeasurable hx_k.aestronglyMeasurable).sub
        aestronglyMeasurable_const
    have hdom : Integrable (fun ω ↦ L / 2 * ‖x k ω - xStar‖ ^ 2 + |f xStar - minVal|) μ :=
      (((hx_k.sub (memLp_const xStar)).integrable_norm_pow two_ne_zero).const_mul (L / 2)).add
        (integrable_const _)
    refine hdom.mono' hmeas (ae_of_all μ fun ω ↦ ?_)
    have hlow := sub_nonneg_of_mem_argminSet hxStar (x k ω)
    have hupp := hprob.hasLipschitzGrad.sub_le_half_mul_norm_sub_sq_of_isMin hxStar (x k ω)
    rw [Real.norm_eq_abs, show f (x k ω) - minVal = (f (x k ω) - f xStar) + (f xStar - minVal)
      by ring]
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hlow]; linarith)
  have hd_int : Integrable
      (fun ω ↦ Metric.infDist (stochZ gradf x s β α k ω) (argminSet f) ^ 2) μ := by
    have hmeas := ((Metric.continuous_infDist_pt (s := argminSet f)).comp_aestronglyMeasurable
      hz_k.aestronglyMeasurable).pow 2
    refine ((hz_k.sub (memLp_const xStar)).integrable_norm_pow two_ne_zero).mono' hmeas
      (ae_of_all μ fun ω ↦ ?_)
    have hle : Metric.infDist (stochZ gradf x s β α k ω) (argminSet f) ≤
        ‖stochZ gradf x s β α k ω - xStar‖ := by
      simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hxStar
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ Metric.infDist_nonneg hle 2
  rw [show stochLyapV f gradf x s β α minVal k =
      (s k * timeScale α k ^ 2) • (fun ω ↦ f (x k ω) - minVal) +
        (1 / 2 : ℝ) • fun ω ↦ Metric.infDist (stochZ gradf x s β α k ω) (argminSet f) ^ 2
      by ext ω; simp [stochLyapV_apply, smul_eq_mul]]
  exact (hf_int.const_mul _).add (hd_int.const_mul _)

/-- `ℱ (k + 1)`-strong measurability of the combined stochastic error `stochErrM` at index `k`. -/
theorem stronglyMeasurable_stochErrM
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)] (stochErrM Mx MxPrev My s β α k) := by
  rw [show stochErrM Mx MxPrev My s β α k =
      ((β k * √(s k) * timeScale α (k + 1)) • Mx k -
        (β (k - 1) * √(s (k - 1)) * timeScale α k) • MxPrev k) +
        (s k * timeScale α (k + 1)) • My k by ext ω; simp [stochErrM_apply]]
  exact ((((h.stronglyMeasurable_mx k).mono (h.mid_le_filtration_succ k)).const_smul _).sub
    (((h.stronglyMeasurable_mxPrev k).mono (h.mid_le_filtration_succ k)).const_smul _)).add
    ((h.stronglyMeasurable_my k).const_smul _)

/-- Square-integrability of `stochErrM` at every iteration `k`. -/
theorem memLp_stochErrM (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (k : ℕ) : MemLp (stochErrM Mx MxPrev My s β α k) 2 μ := by
  rw [show stochErrM Mx MxPrev My s β α k =
      ((β k * √(s k) * timeScale α (k + 1)) • Mx k -
        (β (k - 1) * √(s (k - 1)) * timeScale α k) • MxPrev k) +
        (s k * timeScale α (k + 1)) • My k by ext ω; simp [stochErrM_apply]]
  exact (((h.memLp_mx k).const_smul _).sub ((h.memLp_mxPrev k).const_smul _)).add
    ((h.memLp_my k).const_smul _)

/-- Conditional unbiasedness `μ[My k | ℱ k] =ᵐ[μ] 0` via the tower property through `𝒢 k`. -/
theorem condExp_my_filtration_eq_zero [CompleteSpace H] [IsFiniteMeasure μ]
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L) (k : ℕ) :
    μ[My k | ℱ k] =ᵐ[μ] 0 :=
  (condExp_condExp_of_le (h.filtration_le_mid k) (h.mid_le_ambient k)).symm.trans
    ((condExp_congr_ae (h.condExp_my_eq_zero k)).trans (by simp))

/-- Conditional expectation identity `μ[Gy k | ℱ k] =ᵐ[μ] μ[gradf ∘ y k | ℱ k]` (`eq:exp_G2`)
for `k ≥ 1`. -/
theorem condExp_gy_eq_condExp_gradf_y [CompleteSpace H] [IsFiniteMeasure μ]
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {k : ℕ} (hk : 1 ≤ k) :
    μ[Gy k | ℱ k] =ᵐ[μ] μ[fun ω ↦ gradf (y k ω) | ℱ k] := by
  rw [show Gy k = (fun ω ↦ gradf (y k ω)) + My k from funext (h.gy_eq_grad_add_my k)]
  have hgrad_int : Integrable (fun ω ↦ gradf (y k ω)) μ :=
    (memLp_gradf_comp hsmooth (h.memLp_y hsmooth hk)).integrable one_le_two
  filter_upwards [condExp_add hgrad_int ((h.memLp_my k).integrable one_le_two) (ℱ k),
    h.condExp_my_filtration_eq_zero k] with ω hadd h0
  simp only [Pi.add_apply, Pi.zero_apply] at hadd h0
  rw [hadd, h0, add_zero]

private lemma condExp_linComb3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m : MeasurableSpace Ω} (c₁ c₂ c₃ : ℝ) {f₁ f₂ f₃ : Ω → E}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    μ[(c₁ • f₁ + c₂ • f₂) + c₃ • f₃ | m] =ᵐ[μ]
      fun ω ↦ c₁ • μ[f₁ | m] ω + c₂ • μ[f₂ | m] ω + c₃ • μ[f₃ | m] ω := by
  filter_upwards [condExp_add ((h₁.smul c₁).add (h₂.smul c₂)) (h₃.smul c₃) m,
    condExp_add (h₁.smul c₁) (h₂.smul c₂) m, condExp_smul c₁ f₁ m (μ := μ),
    condExp_smul c₂ f₂ m (μ := μ), condExp_smul c₃ f₃ m (μ := μ)] with ω ha1 ha2 hs1 hs2 hs3
  simp only [Pi.add_apply, Pi.smul_apply] at ha1 ha2 hs1 hs2 hs3
  rw [ha1, ha2, hs1, hs2, hs3]

/-- Conditional unbiasedness `μ[stochErrM k | ℱ k] =ᵐ[μ] 0` of the combined noise vector. -/
theorem condExp_stochErrM_eq_zero [CompleteSpace H] [IsFiniteMeasure μ]
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L) (k : ℕ) :
    μ[stochErrM Mx MxPrev My s β α k | ℱ k] =ᵐ[μ] 0 := by
  let c₁ : ℝ := β k * √(s k) * timeScale α (k + 1)
  let c₂ : ℝ := -(β (k - 1) * √(s (k - 1)) * timeScale α k)
  let c₃ : ℝ := s k * timeScale α (k + 1)
  rw [show stochErrM Mx MxPrev My s β α k = (c₁ • Mx k + c₂ • MxPrev k) + c₃ • My k
    by ext ω; simp [stochErrM_apply, c₁, c₂, c₃, sub_eq_add_neg, neg_smul]]
  filter_upwards [condExp_linComb3 (m := ℱ k) c₁ c₂ c₃ ((h.memLp_mx k).integrable one_le_two)
      ((h.memLp_mxPrev k).integrable one_le_two) ((h.memLp_my k).integrable one_le_two),
    h.condExp_mx_eq_zero k, h.condExp_mxPrev_eq_zero k, h.condExp_my_filtration_eq_zero k]
    with ω hlc hx0 hxp0 hy0
  simp [hlc, hx0, hxp0, hy0]

/-- Conditional orthogonality `μ[⟪My k, gradf (y k)⟫_ℝ | ℱ k] =ᵐ[μ] 0` for `k ≥ 1`. -/
theorem condExp_inner_my_gradf_y_eq_zero [CompleteSpace H] [IsFiniteMeasure μ]
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {k : ℕ} (hk : 1 ≤ k) :
    μ[fun ω ↦ ⟪My k ω, gradf (y k ω)⟫_ℝ | ℱ k] =ᵐ[μ] 0 :=
  condExp_inner_eq_zero_of_le_of_condExp_eq_zero (h.filtration_le_mid k) (h.mid_le_ambient k)
    (h.memLp_my k)
    (hsmooth.continuous_grad.comp_stronglyMeasurable
      (h.stronglyMeasurable_y k)).aestronglyMeasurable
    (memLp_gradf_comp hsmooth (h.memLp_y hsmooth hk)) (h.condExp_my_eq_zero k)

/-- Conditional orthogonality `μ[⟪My k, Mx k⟫_ℝ | ℱ k] =ᵐ[μ] 0`. -/
theorem condExp_inner_my_mx_eq_zero [CompleteSpace H] [IsFiniteMeasure μ]
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L) (k : ℕ) :
    μ[fun ω ↦ ⟪My k ω, Mx k ω⟫_ℝ | ℱ k] =ᵐ[μ] 0 :=
  condExp_inner_eq_zero_of_le_of_condExp_eq_zero (h.filtration_le_mid k) (h.mid_le_ambient k)
    (h.memLp_my k) (h.stronglyMeasurable_mx k).aestronglyMeasurable (h.memLp_mx k)
    (h.condExp_my_eq_zero k)

/-- Conditional orthogonality `μ[⟪My k, MxPrev k⟫_ℝ | ℱ k] =ᵐ[μ] 0`. -/
theorem condExp_inner_my_mxPrev_eq_zero [CompleteSpace H] [IsFiniteMeasure μ]
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L) (k : ℕ) :
    μ[fun ω ↦ ⟪My k ω, MxPrev k ω⟫_ℝ | ℱ k] =ᵐ[μ] 0 :=
  condExp_inner_eq_zero_of_le_of_condExp_eq_zero (h.filtration_le_mid k) (h.mid_le_ambient k)
    (h.memLp_my k) (h.stronglyMeasurable_mxPrev k).aestronglyMeasurable (h.memLp_mxPrev k)
    (h.condExp_my_eq_zero k)

/-- Conditional orthogonality `μ[⟪v_k, M_k⟫_ℝ | ℱ k] =ᵐ[μ] 0` where
`v_k(ω) = stochZ_k(ω) - Optimization.metricProj (argminSet f) (stochZ_k(ω))` is the
projection residual onto `argminSet f`. -/
theorem condExp_inner_proj_stochErrM_eq_zero [CompleteSpace H] [IsFiniteMeasure μ]
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hprob : ConvexSmoothProblem f gradf L) (k : ℕ) :
    μ[fun ω ↦ ⟪stochZ gradf x s β α k ω -
        Optimization.metricProj (argminSet f) (stochZ gradf x s β α k ω),
      stochErrM Mx MxPrev My s β α k ω⟫_ℝ | ℱ k] =ᵐ[μ] 0 := by
  let Z := stochZ gradf x s β α k
  let P := Optimization.metricProj (argminSet f)
  have hZ_lp := h.memLp_stochZ hprob.hasLipschitzGrad k
  have hZ_meas := h.stronglyAdapted_stochZ hprob.hasLipschitzGrad k
  have hv_meas : StronglyMeasurable[ℱ k] (fun ω ↦ Z ω - P (Z ω)) :=
    hZ_meas.sub
      ((Optimization.continuous_metricProj (argminSet f)).comp_stronglyMeasurable hZ_meas)
  have hP_lp : MemLp (fun ω ↦ P (Z ω)) 2 μ :=
    memLp_lipschitz_comp (C := 1) (Optimization.continuous_metricProj (argminSet f))
      (fun u ↦ by
        have hlip := (Optimization.lipschitzWith_one_metricProj (argminSet f)).dist_le_mul u 0
        rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, sub_zero] at hlip
        exact hlip)
      hZ_lp
  rw [show (fun ω ↦ ⟪Z ω - P (Z ω), stochErrM Mx MxPrev My s β α k ω⟫_ℝ) =
      fun ω ↦ ⟪stochErrM Mx MxPrev My s β α k ω, Z ω - P (Z ω)⟫_ℝ
      from funext fun ω ↦ real_inner_comm _ _]
  exact condExp_inner_eq_zero_of_condExp_eq_zero (ℱ.le k) (h.memLp_stochErrM k)
    hv_meas.aestronglyMeasurable (hZ_lp.sub hP_lp) (h.condExp_stochErrM_eq_zero k)

/-- Exact conditional second-moment expansion of `stochErrM` with linear step-size factors `s k`
and `s (k - 1)` from `(√(s k))² = s k` and `(√(s (k - 1)))² = s (k - 1)`:
`μ[‖M_k‖² | ℱ k] =ᵐ[μ] β_k² s_k t_{k+1}² μ[‖Mx_k‖² | ℱ k] +
  β_{k-1}² s_{k-1} t_k² μ[‖MxPrev_k‖² | ℱ k] + s_k² t_{k+1}² μ[‖My_k‖² | ℱ k]`. -/
theorem condExp_norm_sq_stochErrM_eq [CompleteSpace H] [IsFiniteMeasure μ]
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L) (k : ℕ) :
    μ[fun ω ↦ ‖stochErrM Mx MxPrev My s β α k ω‖ ^ 2 | ℱ k] =ᵐ[μ]
      fun ω ↦ β k ^ 2 * s k * timeScale α (k + 1) ^ 2 * μ[fun ω' ↦ ‖Mx k ω'‖ ^ 2 | ℱ k] ω +
        β (k - 1) ^ 2 * s (k - 1) * timeScale α k ^ 2 * μ[fun ω' ↦ ‖MxPrev k ω'‖ ^ 2 | ℱ k] ω +
        s k ^ 2 * timeScale α (k + 1) ^ 2 * μ[fun ω' ↦ ‖My k ω'‖ ^ 2 | ℱ k] ω := by
  let c₁ : ℝ := β k * √(s k) * timeScale α (k + 1)
  let c₂ : ℝ := β (k - 1) * √(s (k - 1)) * timeScale α k
  let c₃ : ℝ := s k * timeScale α (k + 1)
  let n₁ : Ω → ℝ := fun ω ↦ ‖Mx k ω‖ ^ 2
  let n₂ : Ω → ℝ := fun ω ↦ ‖MxPrev k ω‖ ^ 2
  let n₃ : Ω → ℝ := fun ω ↦ ‖My k ω‖ ^ 2
  let p₁ : Ω → ℝ := fun ω ↦ ⟪Mx k ω, MxPrev k ω⟫_ℝ
  let p₂ : Ω → ℝ := fun ω ↦ ⟪My k ω, Mx k ω⟫_ℝ
  let p₃ : Ω → ℝ := fun ω ↦ ⟪My k ω, MxPrev k ω⟫_ℝ
  let q : Ω → ℝ := ((c₁ ^ 2) • n₁ + (c₂ ^ 2) • n₂) + (c₃ ^ 2) • n₃
  let r : Ω → ℝ := ((-2 * c₁ * c₂) • p₁ + (2 * c₁ * c₃) • p₂) + (-2 * c₂ * c₃) • p₃
  rw [show (fun ω ↦ ‖stochErrM Mx MxPrev My s β α k ω‖ ^ 2) = q + r by
    ext ω; simp only [stochErrM_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, q, r,
      n₁, n₂, n₃, p₁, p₂, p₃]
    change ‖(c₁ • Mx k ω - c₂ • MxPrev k ω) + c₃ • My k ω‖ ^ 2 = _
    rw [norm_add_sq_real, norm_sub_sq_real, inner_sub_left, norm_smul, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, mul_pow,
      sq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (Mx k ω) (My k ω), real_inner_comm (MxPrev k ω) (My k ω)]; ring]
  have hn1 : Integrable n₁ μ := (h.memLp_mx k).integrable_norm_pow two_ne_zero
  have hn2 : Integrable n₂ μ := (h.memLp_mxPrev k).integrable_norm_pow two_ne_zero
  have hn3 : Integrable n₃ μ := (h.memLp_my k).integrable_norm_pow two_ne_zero
  have hp1 : Integrable p₁ μ := memLp_two_inner_integrable (h.memLp_mx k) (h.memLp_mxPrev k)
  have hp2 : Integrable p₂ μ := memLp_two_inner_integrable (h.memLp_my k) (h.memLp_mx k)
  have hp3 : Integrable p₃ μ := memLp_two_inner_integrable (h.memLp_my k) (h.memLp_mxPrev k)
  filter_upwards [condExp_add
      (((hn1.smul (c₁ ^ 2)).add (hn2.smul (c₂ ^ 2))).add (hn3.smul (c₃ ^ 2)))
      (((hp1.smul (-2 * c₁ * c₂)).add (hp2.smul (2 * c₁ * c₃))).add (hp3.smul (-2 * c₂ * c₃)))
      (ℱ k),
    condExp_linComb3 (m := ℱ k) (c₁ ^ 2) (c₂ ^ 2) (c₃ ^ 2) hn1 hn2 hn3,
    condExp_linComb3 (m := ℱ k) (-2 * c₁ * c₂) (2 * c₁ * c₃) (-2 * c₂ * c₃) hp1 hp2 hp3,
    h.condExp_inner_mx_mxPrev_eq_zero k, h.condExp_inner_my_mx_eq_zero k,
    h.condExp_inner_my_mxPrev_eq_zero k] with ω hadd hqc hrc hz1 hz2 hz3
  simp only [Pi.add_apply, smul_eq_mul] at hadd hqc hrc
  change _ = 0 at hz1 hz2 hz3
  rw [hadd, hqc, hrc, hz1, hz2, hz3]
  dsimp [c₁, c₂, c₃]
  rw [mul_pow, mul_pow, Real.sq_sqrt (h.step_nonneg k), mul_pow, mul_pow,
    Real.sq_sqrt (h.step_nonneg (k - 1))]; ring

end IsStochIGAHD
end RecurrenceAndPropagation
end StochLyapunovDefs

/-! ### Non-Vacuity Joint Satisfiability Witness -/

section NonVacuityWitness

/-- Joint satisfiability witness: on `Unit` with `Measure.dirac ()` and constant filtration,
`f z = z ^ 2 / 2` on `ℝ`, `s k = 1 / 2`, `β k = √(1 / 2) / 4`, `α = 3`, `L = 1`, and zero
stochastic gradient noise satisfy `ConvexSmoothProblem` and `IsStochIGAHD` starting at
`x 0 () = 1`. -/
theorem trivialQuadStochIGAHD :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit))
      (𝒢 : ℕ → MeasurableSpace Unit) (x y Gx GxPrev : ℕ → Unit → ℝ),
      ConvexSmoothProblem (fun z : ℝ ↦ z ^ 2 / 2) id 1 ∧
        IsStochIGAHD ℱ 𝒢 (Measure.dirac ()) id x y Gx GxPrev y 0 0 0
          (fun _ ↦ 1 / 2) (fun _ ↦ √(1 / 2) / 4) 3 1 ∧
        x 0 () = 1 := by
  obtain ⟨xDet, yDet, hprob, hdet, _, hx0⟩ := trivialQuadInexactIGAHD
  rcases isInexactIGAHD_iff.1 hdet with ⟨hα, hx10, hs, hs_dec, _, hy_step, hx_step⟩
  let mU : MeasurableSpace Unit := inferInstance
  refine ⟨⟨fun _ ↦ mU, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩, fun _ ↦ mU, fun k _ ↦ xDet k,
    fun k _ ↦ yDet k, fun k _ ↦ xDet k, fun k _ ↦ xDet (k - 1), hprob, ?_, hx0⟩
  have hβ : ∀ _ : ℕ, 0 < √(1 / 2 : ℝ) / 4 ∧ √(1 / 2 : ℝ) / 4 < √(1 / 2 : ℝ) / 2 := fun _ ↦ by
    have hsqrt : 0 < √(1 / 2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    exact ⟨by positivity, by linarith⟩
  refine ⟨hα, funext fun _ ↦ hx10, hs, hs_dec, hβ, fun k hk _ ↦ by simpa using hy_step k hk,
    fun k hk _ ↦ by simpa using hx_step k hk, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
    fun _ _ ↦ by simp, fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ ↦ stronglyMeasurable_const,
    fun _ ↦ stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_zero,
    fun _ ↦ stronglyMeasurable_zero, fun _ ↦ stronglyMeasurable_zero, memLp_const (xDet 0),
    fun _ ↦ ⟨MemLp.zero, MemLp.zero, MemLp.zero⟩, fun _ ↦ by simp, fun _ ↦ by simp,
    fun _ ↦ by simp, fun k ↦ by
      rw [show (fun ω : Unit ↦ ⟪(0 : ℕ → Unit → ℝ) k ω, (0 : ℕ → Unit → ℝ) k ω⟫_ℝ) = 0 by
        ext; simp]; simp⟩

end NonVacuityWitness

end Papers.arxiv_2509_19561

end

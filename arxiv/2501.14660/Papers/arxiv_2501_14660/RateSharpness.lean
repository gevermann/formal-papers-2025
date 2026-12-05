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

public import PaperLib.MeasureTheory.OptimalTransport.EmpiricalRate
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2501_14660.McKeanWellPosedness
public import Papers.arxiv_2501_14660.ObjectiveDrift
public import Papers.arxiv_2501_14660.QuantumCircuit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Group.Measure

/-!
# Quantization Counterexample to the Unsquared Theorem 1.1 Rate and Sharp Jensen Bound

This module establishes two complementary results concerning the convergence rate in Theorem 1.1
(`thm:informal`, eq. `bound1`) of `arXiv:2501.14660v1`:

1. **Sharp Jensen unsquared corollary** (`unsquared_wassersteinDist_le_of_sq_le`,
   `unsquared_wassersteinDist_le_sqrt_chaosRate`): any `O(N ^ (-2 / d) + N ^ (-1 / 2))` bound on
   `𝔼[W₂²(μ_{Θ^N}, μ)]` implies `𝔼[W₂(μ_{Θ^N}, μ)] ≤ √C₁ * (N ^ (-1 / d) + N ^ (-1 / 4))` via
   Cauchy–Schwarz.
2. **Quantization disproof of the unsquared `bound1` rate for all `d > 4`**
   (`not_unsquared_bound1_on_uniform_torus`, `exists_quantum_counterexample_not_unsquared_bound1`):
   for `pauliRotationCircuit 1 d Bool` and `symmetricBinaryDataset`, `uniformTorusMeasure d` has
   vanishing mean-field drift and is the unique stationary solution of the nonlinear continuity
   equation. By volume-packing quantization, the expected unsquared `W₂` error is at least
   `(π / 4) * N ^ (-1 / d)`, refuting eq. `bound1` for every `d > 4`.

All results in this module are proved under standard Lean axioms.

## Source correspondence

* Section 1, Theorem 1.1 (`thm:informal`, eq. `bound1`, `campomedio.tex:340-359`):
  `unsquared_wassersteinDist_le_sqrt_chaosRate`, `not_unsquared_bound1_on_uniform_torus`,
  `exists_quantum_counterexample_not_unsquared_bound1`.
-/

public section

namespace Papers.arxiv_2501_14660

open MeasureTheory ProbabilityTheory Topology Filter Set
open scoped ENNReal NNReal

/-! ### Sharp Jensen unsquared Wasserstein bounds -/

private theorem sq_integral_le_integral_sq_of_integrable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {g : Ω → ℝ} (hg1 : Integrable g P) (hg2 : Integrable (fun ω ↦ g ω ^ 2) P) :
    (∫ ω, g ω ∂P) ^ 2 ≤ ∫ ω, g ω ^ 2 ∂P := by
  let m : ℝ := ∫ ω, g ω ∂P
  have hnn : 0 ≤ ∫ ω, (g ω - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hpt : ∀ ω, (g ω - m) ^ 2 = (g ω ^ 2 - 2 * m * g ω) + m ^ 2 := fun ω ↦ by ring
  simp_rw [hpt] at hnn
  have hsub : Integrable (fun ω ↦ g ω ^ 2 - 2 * m * g ω) P := hg2.sub (hg1.const_mul (2 * m))
  rw [integral_add hsub (integrable_const _), integral_sub hg2 (hg1.const_mul (2 * m)),
    integral_const_mul, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
    one_smul] at hnn
  change 0 ≤ ∫ ω, g ω ^ 2 ∂P - 2 * m * m + m ^ 2 at hnn
  linarith

private theorem integrable_wassersteinDist_empirical {d N : ℕ} [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Θ : Ω → Fin N → Torus d} (hΘ : Measurable Θ) (μ : ProbabilityMeasure (Torus d)) :
    Integrable (fun ω ↦ wassersteinDist 2 (empiricalTorusMeasure (Θ ω)) μ) P := by
  have hm :=
    (measurable_wassersteinDist_empiricalTorusMeasure one_le_two ENNReal.ofNat_ne_top μ).comp hΘ
  refine Integrable.of_bound hm.aestronglyMeasurable (2 * d * Real.pi)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (wassersteinDist_nonneg 2 _ _)]
  exact wassersteinDist_le_diam one_le_two ENNReal.ofNat_ne_top _ _

private theorem integrable_wassersteinDist_empirical_sq {d N : ℕ} [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Θ : Ω → Fin N → Torus d} (hΘ : Measurable Θ) (μ : ProbabilityMeasure (Torus d)) :
    Integrable (fun ω ↦ wassersteinDist 2 (empiricalTorusMeasure (Θ ω)) μ ^ 2) P := by
  have hm := ((measurable_wassersteinDist_empiricalTorusMeasure one_le_two ENNReal.ofNat_ne_top
    μ).comp hΘ).pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable ((2 * d * Real.pi) ^ 2)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (wassersteinDist_nonneg 2 _ _)
    (wassersteinDist_le_diam one_le_two ENNReal.ofNat_ne_top _ _) 2

/-- Sharp Cauchy–Schwarz / Jensen unsquared Wasserstein bound from a second-moment bound on
`W₂²(μ_{Θ^N}, μ)`. -/
theorem unsquared_wassersteinDist_le_of_sq_le
    {d N : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {Θ : Ω → Fin N → Torus d} (hΘ : Measurable Θ)
    (μ : ProbabilityMeasure (Torus d)) {R : ℝ}
    (hsq : ∫ ω, wassersteinDist 2 (empiricalTorusMeasure (Θ ω)) μ ^ 2 ∂P ≤ R) :
    ∫ ω, wassersteinDist 2 (empiricalTorusMeasure (Θ ω)) μ ∂P ≤ Real.sqrt R :=
  (Real.le_sqrt_of_sq_le (sq_integral_le_integral_sq_of_integrable P
    (integrable_wassersteinDist_empirical P hΘ μ)
    (integrable_wassersteinDist_empirical_sq P hΘ μ))).trans (Real.sqrt_le_sqrt hsq)

private theorem sqrt_add_le_add_sqrt_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b), ?_⟩
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hcross : 0 ≤ 2 * Real.sqrt a * Real.sqrt b := by positivity
  linarith

/-- Sharp unsquared rate `√C₁ * (N ^ (-1 / d) + N ^ (-1 / 4))` implied via Cauchy–Schwarz by any
`C₁ * chaosRate d N` bound on `𝔼[W₂²(μ_{Θ^N}, μ)]`. -/
theorem unsquared_wassersteinDist_le_sqrt_chaosRate
    {d N : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {Θ : Ω → Fin N → Torus d} (hΘ : Measurable Θ)
    (μ : ProbabilityMeasure (Torus d)) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hsq : ∫ ω, wassersteinDist 2 (empiricalTorusMeasure (Θ ω)) μ ^ 2 ∂P ≤
      C₁ * chaosRate d N) :
    ∫ ω, wassersteinDist 2 (empiricalTorusMeasure (Θ ω)) μ ∂P ≤
      Real.sqrt C₁ * ((N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) + (N : ℝ) ^ (-(1 : ℝ) / 4)) := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  refine (unsquared_wassersteinDist_le_of_sq_le P hΘ μ hsq).trans ?_
  rw [Real.sqrt_mul hC₁, chaosRate_apply]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg C₁)
  refine (sqrt_add_le_add_sqrt_of_nonneg (Real.rpow_nonneg hN_pos.le _)
    (Real.rpow_nonneg hN_pos.le _)).trans_eq ?_
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hN_pos.le]
  congr 2 <;> ring

/-! ### Canonical infinite product space of i.i.d. uniform torus initializations -/

/-- Canonical infinite product sample space for countable i.i.d. uniform torus initializations. -/
abbrev UniformTorusSampleSpace (d : ℕ) : Type := ℕ → Torus d

/-- Infinite product probability measure of i.i.d. `uniformTorusMeasure d` marginals on `ℕ`. -/
noncomputable def uniformTorusSampleMeasure (d : ℕ) : Measure (UniformTorusSampleSpace d) :=
  Measure.infinitePi (fun _ : ℕ ↦ (uniformTorusMeasure d : Measure (Torus d)))

theorem uniformTorusSampleMeasure_def (d : ℕ) :
    uniformTorusSampleMeasure d =
      Measure.infinitePi (fun _ : ℕ ↦ (uniformTorusMeasure d : Measure (Torus d))) := by rfl

/-- Probability measure instance for `uniformTorusSampleMeasure d`. -/
instance instIsProbabilityMeasureUniformTorusSampleMeasure (d : ℕ) :
    IsProbabilityMeasure (uniformTorusSampleMeasure d) := by
  rw [uniformTorusSampleMeasure_def]; infer_instance

/-- Measurability of the `k`-th coordinate projection on `UniformTorusSampleSpace d`. -/
theorem measurable_uniformTorusCoord {d : ℕ} (k : ℕ) :
    Measurable (fun ω : UniformTorusSampleSpace d ↦ ω k) := measurable_pi_apply k

/-- Mutual independence of the coordinate random variables under `uniformTorusSampleMeasure d`. -/
theorem iIndepFun_uniformTorusSample (d : ℕ) :
    ProbabilityTheory.iIndepFun (fun k (ω : UniformTorusSampleSpace d) ↦ ω k)
      (uniformTorusSampleMeasure d) := by
  rw [uniformTorusSampleMeasure_def]
  exact ProbabilityTheory.iIndepFun_infinitePi (X := fun _ (x : Torus d) ↦ x) fun _ ↦ measurable_id

/-- Each coordinate on `UniformTorusSampleSpace d` has law `uniformTorusMeasure d`. -/
theorem hasLaw_uniformTorusSample {d : ℕ} (k : ℕ) :
    ProbabilityTheory.HasLaw (fun ω : UniformTorusSampleSpace d ↦ ω k)
      (uniformTorusMeasure d : Measure (Torus d)) (uniformTorusSampleMeasure d) := by
  rw [uniformTorusSampleMeasure_def]
  exact ⟨(measurable_uniformTorusCoord k).aemeasurable, (measurePreserving_eval_infinitePi
    (μ := fun _ : ℕ ↦ (uniformTorusMeasure d : Measure (Torus d))) k).map_eq⟩

/-! ### Symmetric dataset, Haar invariance, and stationary uniform solution -/

/-- Symmetric two-point binary training dataset `{(false, 1), (true, -1)}`. -/
def symmetricBinaryDataset : Fin 2 → Bool × ℝ :=
  fun j ↦ if j = 0 then (false, 1) else (true, -1)

theorem symmetricBinaryDataset_def :
    symmetricBinaryDataset = fun j ↦ if j = 0 then (false, 1) else (true, -1) := by rfl

@[simp]
theorem symmetricBinaryDataset_apply (j : Fin 2) :
    symmetricBinaryDataset j = if j = 0 then (false, 1) else (true, -1) := by rfl

/-- Left translation invariance of `uniformTorusMeasure d` on `Torus d`. -/
theorem measurePreserving_add_uniformTorusMeasure (d : ℕ) (a : Torus d) :
    MeasurePreserving (fun θ : Torus d ↦ a + θ)
      (uniformTorusMeasure d : Measure (Torus d)) (uniformTorusMeasure d : Measure (Torus d)) := by
  have hmeas : Measurable (fun θ : Torus d ↦ a + θ) := (continuous_const_add a).measurable
  refine ⟨hmeas, ?_⟩
  let μ : Measure (Fin d → AddCircle (2 * Real.pi)) :=
    Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle
  have hcomm : (fun θ : Torus d ↦ a + θ) ∘ WithLp.toLp 1 =
      WithLp.toLp 1 ∘ fun x : Fin d → AddCircle (2 * Real.pi) ↦ fun i ↦ a i + x i := by
    ext x i; rfl
  have hshift_meas : Measurable (fun x : Fin d → AddCircle (2 * Real.pi) ↦ fun i ↦ a i + x i) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_const_add (a i)).comp (measurable_pi_apply i)
  have hpi : μ.map (fun x : Fin d → AddCircle (2 * Real.pi) ↦ fun i ↦ a i + x i) = μ := by
    rw [Measure.pi_map_pi fun i ↦ (measurable_const_add (a i)).aemeasurable]
    exact congrArg Measure.pi <| funext fun i ↦
      map_add_left_eq_self (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))) (a i)
  rw [uniformTorusMeasure_toMeasure, Measure.map_map hmeas (WithLp.measurable_toLp 1 _), hcomm,
    ← Measure.map_map (WithLp.measurable_toLp 1 _) hshift_meas, hpi]

/-- Half-period shift anti-symmetry of `pauliRotationCircuit` along the zeroth coordinate. -/
theorem torusExpert_pauliRotationCircuit_add_single_pi (m d : ℕ) [NeZero m] [NeZero d]
    {X : Type*} (θ : Torus d) (x : X) :
    torusExpert (pauliRotationCircuit m d X).circuitExpert
        (toTorus d (WithLp.toLp 1 (Pi.single (0 : Fin d) Real.pi)) + θ) x =
      -torusExpert (pauliRotationCircuit m d X).circuitExpert θ x := by
  let aVec : TangentL1 d := WithLp.toLp 1 (Pi.single (0 : Fin d) Real.pi)
  let v : TangentL1 d := liftMinNorm θ
  have hper :=
    (pauliRotationCircuit_isInvolutory m d X).hasProjectivePeriodTwoPi.periodic_circuitExpert x
  have hsum_a : ∑ j : Fin d, aVec j = Real.pi := by simp [aVec, Finset.sum_pi_single']
  rw [show θ = toTorus d v from (toTorus_liftMinNorm θ).symm, ← map_add,
    torusExpert_toTorus hper, torusExpert_toTorus hper,
    pauliRotationCircuit_circuitExpert_eq_cos_sum, pauliRotationCircuit_circuitExpert_eq_cos_sum]
  have hsum : ∑ j : Fin d, (aVec + v) j = Real.pi + ∑ j : Fin d, v j := by
    simp_rw [PiLp.add_apply, Finset.sum_add_distrib, hsum_a]
  rw [hsum, Real.cos_add]; simp

/-- Vanishing expectation of `pauliRotationCircuit` under `uniformTorusMeasure d` (`d ≥ 1`). -/
theorem integral_pauliRotationCircuit_uniformTorusMeasure (m d : ℕ) [NeZero m] [NeZero d]
    {X : Type*} (x : X) :
    ∫ θ, torusExpert (pauliRotationCircuit m d X).circuitExpert θ x
      ∂(uniformTorusMeasure d : Measure (Torus d)) = 0 := by
  let a : Torus d := toTorus d (WithLp.toLp 1 (Pi.single (0 : Fin d) Real.pi))
  let g : Torus d → ℝ := fun θ ↦ torusExpert (pauliRotationCircuit m d X).circuitExpert θ x
  have hg_cont : Continuous g :=
    (pauliRotationCircuit_expertRegularity m d X).continuous_torusExpert x
  have mp := measurePreserving_add_uniformTorusMeasure d a
  have hshift : ∫ θ, g θ ∂(uniformTorusMeasure d : Measure (Torus d)) =
      ∫ θ, g (a + θ) ∂(uniformTorusMeasure d : Measure (Torus d)) := by
    conv_lhs => rw [← mp.map_eq]
    exact integral_map (continuous_const_add a).measurable.aemeasurable hg_cont.aestronglyMeasurable
  have hanti : ∫ θ, g (a + θ) ∂(uniformTorusMeasure d : Measure (Torus d)) =
      -∫ θ, g θ ∂(uniformTorusMeasure d : Measure (Torus d)) := by
    change ∫ θ, torusExpert (pauliRotationCircuit m d X).circuitExpert
        (toTorus d (WithLp.toLp 1 (Pi.single (0 : Fin d) Real.pi)) + θ) x
        ∂(uniformTorusMeasure d : Measure (Torus d)) = _
    simp_rw [torusExpert_pauliRotationCircuit_add_single_pi]; exact integral_neg g
  linarith

/-- Vanishing of the mean-field drift `moeDrift` at `uniformTorusMeasure d` for
`pauliRotationCircuit 1 d Bool` and `symmetricBinaryDataset`. -/
theorem moeDrift_pauliRotation_uniform_eq_zero (d : ℕ) [NeZero d] (θ : Torus d) :
    moeDrift (pauliRotationCircuit 1 d Bool).circuitExpert symmetricBinaryDataset
      (θ, uniformTorusMeasure d) = 0 := by
  have hgrad : torusExpertGrad (pauliRotationCircuit 1 d Bool).circuitExpert θ false =
      torusExpertGrad (pauliRotationCircuit 1 d Bool).circuitExpert θ true := by
    ext k
    simp only [torusExpertGrad_apply, liftPeriodicToTorus_apply, coordPartial_apply,
      pauliRotationCircuit_circuitExpert_eq_cos_sum]
  have h0 : symmetricBinaryDataset 0 = (false, 1) := by simp [symmetricBinaryDataset_apply]
  have h1 : symmetricBinaryDataset 1 = (true, -1) := by
    rw [symmetricBinaryDataset_apply, ite_eq_right_iff]; intro h; cases h
  rw [moeDrift_apply, Fin.sum_univ_two, h0, h1]
  simp only [integral_pauliRotationCircuit_uniformTorusMeasure, sub_zero, one_smul, neg_smul,
    hgrad, add_neg_cancel]

/-- On `[0, T]` (`T > 0`), the constant curve `fun _ ↦ uniformTorusMeasure d` is the unique weak
solution to the nonlinear continuity equation for `pauliRotationCircuit 1 d Bool` and
`symmetricBinaryDataset` starting from `uniformTorusMeasure d`. -/
theorem stationary_uniform_isNonlinearContinuitySolution (d : ℕ) [NeZero d]
    {T : ℝ} (hT : 0 < T) :
    IsNonlinearContinuitySolution
        (moeDrift (pauliRotationCircuit 1 d Bool).circuitExpert symmetricBinaryDataset)
        T (uniformTorusMeasure d) (fun _ ↦ uniformTorusMeasure d) ∧
      ∀ μ', IsNonlinearContinuitySolution
          (moeDrift (pauliRotationCircuit 1 d Bool).circuitExpert symmetricBinaryDataset)
          T (uniformTorusMeasure d) μ' →
        ∀ t ∈ Icc 0 T, μ' t = uniformTorusMeasure d := by
  let b := moeDrift (pauliRotationCircuit 1 d Bool).circuitExpert symmetricBinaryDataset
  have hb : IsGloballyLipschitzDrift b
      (moeDriftLipschitzConst d 2 1 1 (labelBound symmetricBinaryDataset)) :=
    (pauliRotationCircuit_expertRegularity 1 d Bool).isGloballyLipschitzDrift_moeDrift
      symmetricBinaryDataset
  have hmck : IsMcKeanStrongSolution (uniformTorusMeasure d : Measure (Torus d)) b T id
      (fun _ ω ↦ ω) (fun _ ↦ uniformTorusMeasure d) := by
    refine ⟨rfl, fun _ _ ↦ measurable_id, fun _ _ ↦ Measure.map_id.symm,
      fun _ ↦ continuousOn_const, fun ω t _ ↦ ?_⟩
    rw [show b (ω, uniformTorusMeasure d) = 0 from moeDrift_pauliRotation_uniform_eq_zero d ω]
    simpa [hasTorusDerivWithinAt_iff] using tendsto_const_nhds
  have hstat := hmck.isNonlinearContinuitySolution hT.le hb rfl
  exact ⟨hstat, fun μ' hμ' t ht ↦ hμ'.unique hT.le hb hstat t ht⟩

/-! ### Quantization lower bound and refutation of the unsquared Theorem 1.1 rate -/

/-- Uniform quantization lower bound `(π / 4) * N ^ (-1 / d) ≤ 𝔼[W₂(μ_{Θ_t^N}, μ_t)]` for the
stationary uniform Haar law of `pauliRotationCircuit 1 d Bool` and `symmetricBinaryDataset`. -/
theorem le_wassersteinDist_empirical_pauliRotation_particle
    {d N : ℕ} [NeZero d] [NeZero N] {T : ℝ} (hT : 0 < T)
    {Θ : ℝ → UniformTorusSampleSpace d → Fin N → Torus d}
    (hΘ : IsParticleSystemStrongSolution
      (moeDrift (pauliRotationCircuit 1 d Bool).circuitExpert symmetricBinaryDataset)
      T (fun ω i ↦ ω i.1) Θ)
    {μ : ℝ → ProbabilityMeasure (Torus d)}
    (hμ : IsNonlinearContinuitySolution
      (moeDrift (pauliRotationCircuit 1 d Bool).circuitExpert symmetricBinaryDataset)
      T (uniformTorusMeasure d) μ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (Real.pi / 4) * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) ≤
      ∫ ω, wassersteinDist 2 (empiricalTorusMeasure (Θ t ω)) (μ t)
        ∂(uniformTorusSampleMeasure d) := by
  have hμ_eq : μ t = uniformTorusMeasure d :=
    (stationary_uniform_isNonlinearContinuitySolution d hT).2 μ hμ t ht
  have hint_W := integrable_wassersteinDist_empirical (uniformTorusSampleMeasure d)
    (hΘ.measurable_state t ht) (μ t)
  have hpt : ∀ ω : UniformTorusSampleSpace d,
      (Real.pi / 4) * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) ≤
        wassersteinDist 2 (empiricalTorusMeasure (Θ t ω)) (μ t) := fun ω ↦ by
    have hq := le_wassersteinEDist_empirical_haarAddCircle
      (hd := Nat.succ_le_of_lt (NeZero.pos d)) (L := 2 * Real.pi) (p := 2) one_le_two (Θ t ω)
    rw [show (2 * Real.pi / 8) = Real.pi / 4 by ring, ← empiricalTorusMeasure_def,
      ← uniformTorusMeasure_toMeasure, ← wassersteinDist_apply] at hq
    rwa [hμ_eq]
  calc (Real.pi / 4) * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ))
      = ∫ _ω, (Real.pi / 4) * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ))
          ∂(uniformTorusSampleMeasure d) := by
        rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
    _ ≤ ∫ ω, wassersteinDist 2 (empiricalTorusMeasure (Θ t ω)) (μ t)
          ∂(uniformTorusSampleMeasure d) := integral_mono (integrable_const _) hint_W hpt

/-- For every `d > 4`, `T > 0`, and `t ∈ [0, T]`, the unsquared `O(N ^ (-2 / d) + N ^ (-1 / 2))`
rate asserted in eq. `bound1` of Theorem 1.1 fails for `pauliRotationCircuit 1 d Bool` and
`symmetricBinaryDataset` initialized from `uniformTorusSampleMeasure d`. -/
theorem not_unsquared_bound1_on_uniform_torus
    {d : ℕ} (hd : 4 < d) {T : ℝ} (hT : 0 < T)
    (Θ : ∀ N : ℕ, [NeZero N] → ℝ → UniformTorusSampleSpace d → Fin N → Torus d)
    (hΘ : ∀ (N : ℕ) [NeZero N], IsParticleSystemStrongSolution
      (moeDrift (pauliRotationCircuit 1 d Bool).circuitExpert symmetricBinaryDataset)
      T (fun ω i ↦ ω i.1) (Θ N))
    {μ : ℝ → ProbabilityMeasure (Torus d)}
    (hμ : IsNonlinearContinuitySolution
      (moeDrift (pauliRotationCircuit 1 d Bool).circuitExpert symmetricBinaryDataset)
      T (uniformTorusMeasure d) μ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ¬ ∃ C > (0 : ℝ), ∀ (N : ℕ) [NeZero N],
      ∫ ω, wassersteinDist 2 (empiricalTorusMeasure (Θ N t ω)) (μ t)
        ∂(uniformTorusSampleMeasure d) ≤ C * chaosRate d N := by
  rintro ⟨C, _, hbound⟩
  have : NeZero d := ⟨by omega⟩
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hd_gt4 : (4 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hpi4 : (0 : ℝ) < Real.pi / 4 := by positivity
  have h_le : ∀ N : ℕ, 1 ≤ N →
      Real.pi / 4 ≤ C * ((N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) +
        (N : ℝ) ^ ((1 : ℝ) / (d : ℝ) - 1 / 2)) := fun N hN ↦ by
    have : NeZero N := ⟨Nat.pos_iff_ne_zero.mp hN⟩
    have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
    have hmul := mul_le_mul_of_nonneg_right
      ((le_wassersteinDist_empirical_pauliRotation_particle hT (hΘ N) hμ ht).trans (hbound N))
      (Real.rpow_nonneg hN_pos.le ((1 : ℝ) / (d : ℝ)))
    rw [chaosRate_apply, mul_assoc, ← Real.rpow_add hN_pos,
      show -(1 : ℝ) / (d : ℝ) + 1 / (d : ℝ) = 0 by ring, Real.rpow_zero, mul_one] at hmul
    refine hmul.trans_eq ?_
    rw [mul_assoc, add_mul, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
    congr 2 <;> ring
  have ht1 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (div_pos zero_lt_one hd_pos)).comp
      tendsto_natCast_atTop_atTop).congr fun N ↦ by rw [Function.comp_apply, neg_div]
  have hexp2 : 0 < (1 / 2 : ℝ) - (1 : ℝ) / (d : ℝ) := by
    have : (1 : ℝ) / (d : ℝ) < 1 / 4 := one_div_lt_one_div_of_lt (by norm_num) hd_gt4
    linarith
  have ht2 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / (d : ℝ) - 1 / 2)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop hexp2).comp tendsto_natCast_atTop_atTop).congr fun N ↦ by
      rw [Function.comp_apply]; congr 1; ring
  have ht_rhs : Tendsto (fun N : ℕ ↦
      C * ((N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) + (N : ℝ) ^ ((1 : ℝ) / (d : ℝ) - 1 / 2)))
      atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (ht1.add ht2).const_mul C
  have hpi4_le : Real.pi / 4 ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds ht_rhs (Filter.eventually_atTop.mpr ⟨1, h_le⟩)
  linarith

/-- Compiling standalone counterexample at `d = 5 > 4`, `m = 1`, `T = 1`, `t = 1` certifying
every hypothesis of Theorem 1.1 (`thm:informal`, lines 340–359) while refuting the unsquared
rate bound `eq. bound1`. -/
theorem exists_quantum_counterexample_not_unsquared_bound1 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ (Q : ParametricQuantumCircuit 1 5 Bool) (data : Fin 2 → Bool × ℝ)
        (Θ₀ : ∀ N : ℕ, [NeZero N] → Ω → Fin N → Torus 5)
        (Θ : ∀ N : ℕ, [NeZero N] → ℝ → Ω → Fin N → Torus 5)
        (μ : ℝ → ProbabilityMeasure (Torus 5)),
        Q.IsInvolutory ∧
          ExpertRegularity Q.circuitExpert 1 1 ∧
          (∃ θ₁ θ₂ : Torus 5, ∃ x : Bool,
            torusExpert Q.circuitExpert θ₁ x ≠ torusExpert Q.circuitExpert θ₂ x) ∧
          (∀ j : Fin 2, (data j).2 ≠ 0) ∧
          (∀ (N : ℕ) [NeZero N], Measurable (Θ₀ N)) ∧
          (∀ (N : ℕ) [NeZero N], ProbabilityTheory.iIndepFun (fun i ω ↦ Θ₀ N ω i) P) ∧
          (∀ (N : ℕ) [NeZero N], ∀ i : Fin N, ProbabilityTheory.HasLaw (fun ω ↦ Θ₀ N ω i)
            (uniformTorusMeasure 5 : Measure (Torus 5)) P) ∧
          (∀ (N : ℕ) [NeZero N],
            IsParticleSystemStrongSolution (moeDrift Q.circuitExpert data) 1 (Θ₀ N) (Θ N) ∧
              (Θ N 0 = Θ₀ N ∧
                (∀ t ∈ Icc (0 : ℝ) 1, Measurable (Θ N t)) ∧
                (∀ ω i, ContinuousOn (fun t ↦ Θ N t ω i) (Icc (0 : ℝ) 1)) ∧
                ∀ ω i, ∀ t ∈ Icc (0 : ℝ) 1,
                  HasTorusDerivWithinAt (fun s ↦ Θ N s ω i)
                    (-(N : ℝ) • empiricalLossGrad Q.circuitExpert data (Θ N t ω) i)
                    (Icc (0 : ℝ) 1) t) ∧
              ∀ Θ', IsParticleSystemStrongSolution (moeDrift Q.circuitExpert data) 1
                (Θ₀ N) Θ' → ∀ t ∈ Icc (0 : ℝ) 1, Θ' t = Θ N t) ∧
          (IsNonlinearContinuitySolution (moeDrift Q.circuitExpert data) 1
              (uniformTorusMeasure 5) μ ∧
            ∀ μ', IsNonlinearContinuitySolution (moeDrift Q.circuitExpert data) 1
              (uniformTorusMeasure 5) μ' → ∀ t ∈ Icc (0 : ℝ) 1, μ' t = μ t) ∧
          ¬ ∃ C > (0 : ℝ), ∀ (N : ℕ) [NeZero N],
            ∫ ω, wassersteinDist 2 (empiricalTorusMeasure (Θ N 1 ω)) (μ 1) ∂P ≤
              C * chaosRate 5 N := by
  let Q := pauliRotationCircuit 1 5 Bool
  let data := symmetricBinaryDataset
  let Θ₀ : ∀ N : ℕ, [NeZero N] → UniformTorusSampleSpace 5 → Fin N → Torus 5 :=
    fun _ _ ω i ↦ ω i.1
  have hQ_reg := pauliRotationCircuit_expertRegularity 1 5 Bool
  have hC := moeDriftLipschitzConst_pos (d := 5) (n := 2) (α := 1)
    (by positivity) (by positivity) zero_lt_one 1 (labelBound data)
  have hb := hQ_reg.isGloballyLipschitzDrift_moeDrift data
  have hΘ₀_meas : ∀ (N : ℕ) [NeZero N], Measurable (Θ₀ N) := fun N _ ↦
    measurable_pi_iff.mpr fun i ↦ measurable_uniformTorusCoord i.1
  let hpart := fun (N : ℕ) [NeZero N] ↦
    exists_unique_isParticleSystemStrongSolution hC hb zero_lt_one (hΘ₀_meas N)
  let Θ : ∀ N : ℕ, [NeZero N] → ℝ → UniformTorusSampleSpace 5 → Fin N → Torus 5 :=
    fun N _ ↦ Classical.choose (hpart N)
  have hΘ_sol : ∀ (N : ℕ) [NeZero N],
      IsParticleSystemStrongSolution (moeDrift Q.circuitExpert data) 1 (Θ₀ N) (Θ N) :=
    fun N _ ↦ (Classical.choose_spec (hpart N)).1
  have hΘ_uniq : ∀ (N : ℕ) [NeZero N] Θ',
      IsParticleSystemStrongSolution (moeDrift Q.circuitExpert data) 1 (Θ₀ N) Θ' →
      ∀ t ∈ Icc (0 : ℝ) 1, Θ' t = Θ N t :=
    fun N _ ↦ (Classical.choose_spec (hpart N)).2
  let μ : ℝ → ProbabilityMeasure (Torus 5) := fun _ ↦ uniformTorusMeasure 5
  obtain ⟨hμ_sol, hμ_uniq⟩ := stationary_uniform_isNonlinearContinuitySolution 5 zero_lt_one
  refine ⟨UniformTorusSampleSpace 5, inferInstance, uniformTorusSampleMeasure 5, inferInstance,
    Q, data, Θ₀, Θ, μ, pauliRotationCircuit_isInvolutory 1 5 Bool, hQ_reg, ?_, ?_, hΘ₀_meas,
    fun N _ ↦ (iIndepFun_uniformTorusSample 5).precomp Fin.val_injective,
    fun N _ i ↦ hasLaw_uniformTorusSample i.1, fun N _ ↦ ⟨hΘ_sol N,
      (hQ_reg.isParticleSystemStrongSolution_moeDrift_iff_gradFlow data 1 (Θ₀ N) (Θ N)).mp
        (hΘ_sol N), hΘ_uniq N⟩, ⟨hμ_sol, hμ_uniq⟩, ?_⟩
  · refine ⟨0, toTorus 5 (WithLp.toLp 1 (Pi.single (0 : Fin 5) Real.pi)), false, ?_⟩
    rw [pauliRotationCircuit_torusExpert_zero, pauliRotationCircuit_torusExpert_single_pi]; norm_num
  · intro j; fin_cases j <;> simp [data]
  · exact not_unsquared_bound1_on_uniform_torus (d := 5) (by decide) zero_lt_one Θ hΘ_sol hμ_sol
      ⟨zero_le_one, le_rfl⟩

end Papers.arxiv_2501_14660

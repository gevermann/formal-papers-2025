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

public import Papers.arxiv_2512_08138.ConvergenceSFO
public import Papers.arxiv_2512_08138.MirrorDescentContrast
public import Papers.arxiv_2512_08138.SpsaEstimator

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# FTRL-SPSA Dynamics, Tangential Lift, and Growing-Variance Concentration (`arXiv:2512.08138v1`)

Formalization under standard Lean axioms of Follow-the-Regularized-Leader (`FTRL`) with
single-point stochastic approximation (`SPSA`) payoff-based gradient estimation, the tangential
perpendicular-space lift connecting `G.payFieldTangent` to `G.payField`, uniform-in-time noise and
bias bounds, power-sum bounds, and growing-variance Burkholder–Davis–Gundy concentration and
Borel–Cantelli strong law supporting `thm:SPSA` (Section 4.2 and Appendix C.2) of Kyriakos
Lotidis, Panayotis Mertikopoulos, Nicholas Bambos, and Jose Blanchet, *Robust equilibria in
continuous games: From strategic to dynamic robustness* (`arXiv:2512.08138v1`).

## Main declarations

- **SPSA schedule & FTRL-SPSA dynamics**: `spsaStepRadius`, `spsaStepRadius_pos`,
  `spsaStepRadius_le`, `tendsto_spsaStepRadius_zero`, `spsaDual`, `spsaPlay`, `spsaSignal`,
  `spsaPlay_mem_feasibleSet`, `spsaPlay_mem_proxDom`, `spsaDual_eq_add_sum`,
  `stronglyAdapted_spsaDual`, `stronglyAdapted_spsaPlay`, `stronglyMeasurable_spsaSignal`.
- **Tangential lift & noise-bias decomposition**:
  `ContinuousGame.payField_sub_payFieldTangent_mem_perpSpace`, `spsaDualLift`,
  `spsaDualLift_sub_spsaDual_mem_perpSpace`, `mirrorMap_spsaDualLift`, `spsaNoise`, `spsaBias`,
  `spsaDualLift_succ`.
- **Noise/bias bounds & growing-variance martingale bounds**: `spsaNoise_properties`,
  `ae_forall_norm_spsaBias_le`, `sum_nat_succ_rpow_neg_le`, `norm_smul_sum_spsaBias_le`,
  `exists_spsa_exponents`, `exists_spsa_small_stepsize`, `measureReal_inter_ae_eq`,
  `prob_forall_inner_rescaled_martingale_le_ge_of_rpow_growth`,
  `prob_forall_norm_rescaled_martingale_le_ge_of_rpow_growth`,
  `ae_eventually_norm_rescaled_martingale_le_of_rpow_growth`.

## Source correspondence

- `thm:SPSA` (`Body/Dynamic.tex:139-153`, `Appendix/App-Dynamic.tex:514-644`): dynamics,
  noise-bias decomposition, power-sum bounds, and growing-variance martingale concentration.

## Formalization notes

None (the $O(\delta_n)$ bias bound relies on Lipschitz payoff gradients as proved in
`Papers.«arxiv-2512.08138».SpsaEstimator`).
-/

public section

namespace Papers.arxiv_2512_08138

open Filter Finset MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal Topology InnerProductSpace

/-! ### Section 1: SPSA Step Radius Schedule and FTRL-SPSA Dynamics -/

section SpsaDynamics

/-- Polynomial SPSA exploration radius schedule `δ_k = δ₀ / (k + 1) ^ β`. -/
noncomputable def spsaStepRadius (δ₀ β : ℝ) (k : ℕ) : ℝ :=
  δ₀ / ((k + 1 : ℕ) : ℝ) ^ β

/-- Definitional unfolding of `spsaStepRadius`. -/
theorem spsaStepRadius_def (δ₀ β : ℝ) (k : ℕ) :
    spsaStepRadius δ₀ β k = δ₀ / ((k + 1 : ℕ) : ℝ) ^ β := by
  rfl

/-- Positivity of `spsaStepRadius δ₀ β k` whenever `0 < δ₀`. -/
theorem spsaStepRadius_pos {δ₀ β : ℝ} (hδ₀ : 0 < δ₀) (k : ℕ) :
    0 < spsaStepRadius δ₀ β k := by
  rw [spsaStepRadius_def]
  exact div_pos hδ₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) β)

/-- Monotone upper bound `spsaStepRadius δ₀ β k ≤ δ₀` whenever `0 ≤ δ₀` and `0 ≤ β`. -/
theorem spsaStepRadius_le {δ₀ β : ℝ} (hδ₀ : 0 ≤ δ₀) (hβ : 0 ≤ β) (k : ℕ) :
    spsaStepRadius δ₀ β k ≤ δ₀ := by
  rw [spsaStepRadius_def]
  have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  exact div_le_self hδ₀ (Real.one_le_rpow h1 hβ)

/-- Vanishing of `spsaStepRadius δ₀ β` as `k → ∞` whenever `0 < β`. -/
theorem tendsto_spsaStepRadius_zero (δ₀ : ℝ) {β : ℝ} (hβ : 0 < β) :
    Filter.Tendsto (spsaStepRadius δ₀ β) Filter.atTop (𝓝 0) := by
  have hpow : Filter.Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-β)) Filter.atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hβ).comp
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
  simpa only [mul_zero] using (hpow.const_mul δ₀).congr fun k ↦ by
    rw [spsaStepRadius_def, Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ} {E : Fin N → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]

/-- Constant-step-size `FTRL` dual process `y_{n+1} = y_n + γ • vhat_n` driven by the single-point
`SPSA` estimator with radius schedule `δ_seq` and random perturbation directions `σ`. -/
noncomputable def spsaDual (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (b : SpsaBasis G.X) (p : PiLp 2 E)
    (r : Fin N → ℝ) (γ : ℝ) (δ_seq : ℕ → ℝ) (σ : ℕ → Ω → SpsaDir G.X) (y₀ : PiLp 2 E) :
    ℕ → Ω → PiLp 2 E
  | 0 => fun _ ↦ y₀
  | n + 1 => fun ω ↦
      spsaDual G R b p r γ δ_seq σ y₀ n ω +
        γ • spsaEstimate G.X b G.u (R.mirrorMap (spsaDual G R b p r γ δ_seq σ y₀ n ω))
          p r (δ_seq n) (σ n ω)

/-- Definitional characterization of `spsaDual` at `0` and `n + 1`. -/
theorem spsaDual_def (G : ContinuousGame N E) (R : Regularizer (PiLp 2 E) G.feasibleSet)
    (b : SpsaBasis G.X) (p : PiLp 2 E) (r : Fin N → ℝ) (γ : ℝ) (δ_seq : ℕ → ℝ)
    (σ : ℕ → Ω → SpsaDir G.X) (y₀ : PiLp 2 E) :
    spsaDual G R b p r γ δ_seq σ y₀ 0 = (fun _ ↦ y₀) ∧
      ∀ n ω, spsaDual G R b p r γ δ_seq σ y₀ (n + 1) ω =
        spsaDual G R b p r γ δ_seq σ y₀ n ω +
          γ • spsaEstimate G.X b G.u (R.mirrorMap (spsaDual G R b p r γ δ_seq σ y₀ n ω))
            p r (δ_seq n) (σ n ω) :=
  ⟨rfl, fun _ _ ↦ rfl⟩

@[simp, grind =]
theorem spsaDual_zero (G : ContinuousGame N E) (R : Regularizer (PiLp 2 E) G.feasibleSet)
    (b : SpsaBasis G.X) (p : PiLp 2 E) (r : Fin N → ℝ) (γ : ℝ) (δ_seq : ℕ → ℝ)
    (σ : ℕ → Ω → SpsaDir G.X) (y₀ : PiLp 2 E) (ω : Ω) :
    spsaDual G R b p r γ δ_seq σ y₀ 0 ω = y₀ := by
  rfl

@[simp, grind =]
theorem spsaDual_succ (G : ContinuousGame N E) (R : Regularizer (PiLp 2 E) G.feasibleSet)
    (b : SpsaBasis G.X) (p : PiLp 2 E) (r : Fin N → ℝ) (γ : ℝ) (δ_seq : ℕ → ℝ)
    (σ : ℕ → Ω → SpsaDir G.X) (y₀ : PiLp 2 E) (n : ℕ) (ω : Ω) :
    spsaDual G R b p r γ δ_seq σ y₀ (n + 1) ω =
      spsaDual G R b p r γ δ_seq σ y₀ n ω +
        γ • spsaEstimate G.X b G.u (R.mirrorMap (spsaDual G R b p r γ δ_seq σ y₀ n ω))
          p r (δ_seq n) (σ n ω) := by
  rfl

/-- Primal `FTRL` action trajectory `x_n = R.mirrorMap (y_n)` under `SPSA` feedback. -/
noncomputable def spsaPlay (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (b : SpsaBasis G.X) (p : PiLp 2 E)
    (r : Fin N → ℝ) (γ : ℝ) (δ_seq : ℕ → ℝ) (σ : ℕ → Ω → SpsaDir G.X) (y₀ : PiLp 2 E)
    (n : ℕ) (ω : Ω) : PiLp 2 E :=
  R.mirrorMap (spsaDual G R b p r γ δ_seq σ y₀ n ω)

/-- Definitional unfolding of `spsaPlay`. -/
theorem spsaPlay_def (G : ContinuousGame N E) (R : Regularizer (PiLp 2 E) G.feasibleSet)
    (b : SpsaBasis G.X) (p : PiLp 2 E) (r : Fin N → ℝ) (γ : ℝ) (δ_seq : ℕ → ℝ)
    (σ : ℕ → Ω → SpsaDir G.X) (y₀ : PiLp 2 E) (n : ℕ) (ω : Ω) :
    spsaPlay G R b p r γ δ_seq σ y₀ n ω =
      R.mirrorMap (spsaDual G R b p r γ δ_seq σ y₀ n ω) := by
  rfl

@[simp]
theorem spsaPlay_zero (G : ContinuousGame N E) (R : Regularizer (PiLp 2 E) G.feasibleSet)
    (b : SpsaBasis G.X) (p : PiLp 2 E) (r : Fin N → ℝ) (γ : ℝ) (δ_seq : ℕ → ℝ)
    (σ : ℕ → Ω → SpsaDir G.X) (y₀ : PiLp 2 E) (ω : Ω) :
    spsaPlay G R b p r γ δ_seq σ y₀ 0 ω = R.mirrorMap y₀ := by
  rfl

/-- Realized `SPSA` payoff-gradient estimate along `spsaPlay` at round `k`. -/
noncomputable def spsaSignal (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (b : SpsaBasis G.X) (p : PiLp 2 E)
    (r : Fin N → ℝ) (γ : ℝ) (δ_seq : ℕ → ℝ) (σ : ℕ → Ω → SpsaDir G.X) (y₀ : PiLp 2 E)
    (k : ℕ) (ω : Ω) : PiLp 2 E :=
  spsaEstimate G.X b G.u (spsaPlay G R b p r γ δ_seq σ y₀ k ω) p r (δ_seq k) (σ k ω)

/-- Definitional unfolding of `spsaSignal`. -/
theorem spsaSignal_def (G : ContinuousGame N E) (R : Regularizer (PiLp 2 E) G.feasibleSet)
    (b : SpsaBasis G.X) (p : PiLp 2 E) (r : Fin N → ℝ) (γ : ℝ) (δ_seq : ℕ → ℝ)
    (σ : ℕ → Ω → SpsaDir G.X) (y₀ : PiLp 2 E) (k : ℕ) (ω : Ω) :
    spsaSignal G R b p r γ δ_seq σ y₀ k ω =
      spsaEstimate G.X b G.u (spsaPlay G R b p r γ δ_seq σ y₀ k ω) p r (δ_seq k) (σ k ω) := by
  rfl

/-- Every `spsaPlay` iterate belongs to `G.feasibleSet`. -/
theorem spsaPlay_mem_feasibleSet (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (b : SpsaBasis G.X) (p : PiLp 2 E)
    (r : Fin N → ℝ) (γ : ℝ) (δ_seq : ℕ → ℝ) (σ : ℕ → Ω → SpsaDir G.X) (y₀ : PiLp 2 E)
    (n : ℕ) (ω : Ω) :
    spsaPlay G R b p r γ δ_seq σ y₀ n ω ∈ G.feasibleSet :=
  R.mirrorMap_mem _

/-- Every `spsaPlay` iterate belongs to `proxDom G.feasibleSet R`. -/
theorem spsaPlay_mem_proxDom (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (b : SpsaBasis G.X) (p : PiLp 2 E)
    (r : Fin N → ℝ) (γ : ℝ) (δ_seq : ℕ → ℝ) (σ : ℕ → Ω → SpsaDir G.X) (y₀ : PiLp 2 E)
    (n : ℕ) (ω : Ω) :
    spsaPlay G R b p r γ δ_seq σ y₀ n ω ∈ proxDom G.feasibleSet R := by
  rw [← R.range_mirrorMap_eq_proxDom]
  exact ⟨spsaDual G R b p r γ δ_seq σ y₀ n ω, rfl⟩

/-- Telescoping sum representation of `spsaDual`. -/
theorem spsaDual_eq_add_sum (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (b : SpsaBasis G.X) (p : PiLp 2 E)
    (r : Fin N → ℝ) (γ : ℝ) (δ_seq : ℕ → ℝ) (σ : ℕ → Ω → SpsaDir G.X) (y₀ : PiLp 2 E)
    (n : ℕ) (ω : Ω) :
    spsaDual G R b p r γ δ_seq σ y₀ n ω =
      y₀ + γ • ∑ k ∈ Finset.range n, spsaSignal G R b p r γ δ_seq σ y₀ k ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [spsaDual_succ, ← spsaPlay_def, ← spsaSignal_def, ih, Finset.sum_range_succ, smul_add]
    abel

private lemma continuous_spsaEstimate_of_dir (G : ContinuousGame N E) (b : SpsaBasis G.X)
    (p : PiLp 2 E) (r : Fin N → ℝ) (δ : ℝ) (d : SpsaDir G.X) :
    Continuous (fun z : PiLp 2 E ↦ spsaEstimate G.X b G.u z p r δ d) := by
  have hact : Continuous (fun z : PiLp 2 E ↦ spsaAction G.X b z p r δ d) := by
    refine Continuous.comp (PiLp.continuousLinearEquiv 2 ℝ E).symm.continuous
      (continuous_pi fun i ↦ ?_)
    simp_rw [spsaAction_apply]
    have hz : Continuous (fun z : PiLp 2 E ↦ z i) := (PiLp.proj (𝕜 := ℝ) 2 E i).continuous
    exact (hz.add ((continuous_const.sub hz).const_smul (δ / r i))).add continuous_const
  refine Continuous.comp (PiLp.continuousLinearEquiv 2 ℝ E).symm.continuous
    (continuous_pi fun i ↦ ?_)
  simp_rw [spsaEstimate_apply, spsaSingleEstimate_def]
  exact (((G.contDiff_u i).continuous.comp hact).smul continuous_const).const_smul _

private lemma spsaSignal_eq_sum_indicator (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (b : SpsaBasis G.X) (p : PiLp 2 E)
    (r : Fin N → ℝ) (γ : ℝ) (δ_seq : ℕ → ℝ) (σ : ℕ → Ω → SpsaDir G.X) (y₀ : PiLp 2 E)
    (k : ℕ) :
    spsaSignal G R b p r γ δ_seq σ y₀ k =
      ∑ d : SpsaDir G.X, Set.indicator (σ k ⁻¹' {d}) (1 : Ω → ℝ) •
        (fun ω ↦ spsaEstimate G.X b G.u (spsaPlay G R b p r γ δ_seq σ y₀ k ω) p r (δ_seq k) d) := by
  funext ω
  rw [Finset.sum_apply, Finset.sum_eq_single (σ k ω)]
  · simp [spsaSignal_def]
  · intro d _ hd; simp [hd.symm]
  · simp

/-- Adaptedness of `spsaDual` to a filtration `ℱ` whenever each `σ k` is `ℱ (k + 1)`-measurable. -/
theorem stronglyAdapted_spsaDual {ℱ : Filtration ℕ mΩ} (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (b : SpsaBasis G.X) (p : PiLp 2 E)
    (r : Fin N → ℝ) (γ : ℝ) (δ_seq : ℕ → ℝ) {σ : ℕ → Ω → SpsaDir G.X}
    (hσ : ∀ k, Measurable[ℱ (k + 1)] (σ k)) (y₀ : PiLp 2 E) :
    StronglyAdapted ℱ (spsaDual G R b p r γ δ_seq σ y₀) := by
  intro n
  induction n with
  | zero => exact stronglyMeasurable_const
  | succ n ih =>
    have ih' : StronglyMeasurable[ℱ (n + 1)] (spsaDual G R b p r γ δ_seq σ y₀ n) :=
      ih.mono (ℱ.mono (Nat.le_succ n))
    have hplay : StronglyMeasurable[ℱ (n + 1)] (spsaPlay G R b p r γ δ_seq σ y₀ n) :=
      R.continuous_mirrorMap.comp_stronglyMeasurable ih'
    have hsig : StronglyMeasurable[ℱ (n + 1)] (spsaSignal G R b p r γ δ_seq σ y₀ n) := by
      rw [spsaSignal_eq_sum_indicator]
      refine Finset.stronglyMeasurable_sum Finset.univ fun d _ ↦ ?_
      have hind : StronglyMeasurable[ℱ (n + 1)] (Set.indicator (σ n ⁻¹' {d}) (1 : Ω → ℝ)) :=
        stronglyMeasurable_const.indicator (hσ n (MeasurableSet.singleton d))
      exact hind.smul ((continuous_spsaEstimate_of_dir G b p r (δ_seq n) d).comp_stronglyMeasurable
        hplay)
    exact ih'.add (hsig.const_smul γ)

/-- Adaptedness of `spsaPlay` to a filtration `ℱ` whenever each `σ k` is `ℱ (k + 1)`-measurable. -/
theorem stronglyAdapted_spsaPlay {ℱ : Filtration ℕ mΩ} (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (b : SpsaBasis G.X) (p : PiLp 2 E)
    (r : Fin N → ℝ) (γ : ℝ) (δ_seq : ℕ → ℝ) {σ : ℕ → Ω → SpsaDir G.X}
    (hσ : ∀ k, Measurable[ℱ (k + 1)] (σ k)) (y₀ : PiLp 2 E) :
    StronglyAdapted ℱ (spsaPlay G R b p r γ δ_seq σ y₀) := fun n ↦
  R.continuous_mirrorMap.comp_stronglyMeasurable
    (stronglyAdapted_spsaDual G R b p r γ δ_seq hσ y₀ n)

/-- `ℱ (k + 1)`-strong measurability of `spsaSignal` at round `k`. -/
theorem stronglyMeasurable_spsaSignal {ℱ : Filtration ℕ mΩ} (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (b : SpsaBasis G.X) (p : PiLp 2 E)
    (r : Fin N → ℝ) (γ : ℝ) (δ_seq : ℕ → ℝ) {σ : ℕ → Ω → SpsaDir G.X}
    (hσ : ∀ k, Measurable[ℱ (k + 1)] (σ k)) (y₀ : PiLp 2 E) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)] (spsaSignal G R b p r γ δ_seq σ y₀ k) := by
  rw [spsaSignal_eq_sum_indicator]
  have hplay : StronglyMeasurable[ℱ (k + 1)] (spsaPlay G R b p r γ δ_seq σ y₀ k) :=
    (stronglyAdapted_spsaPlay G R b p r γ δ_seq hσ y₀ k).mono (ℱ.mono (Nat.le_succ k))
  refine Finset.stronglyMeasurable_sum Finset.univ fun d _ ↦ ?_
  have hind : StronglyMeasurable[ℱ (k + 1)] (Set.indicator (σ k ⁻¹' {d}) (1 : Ω → ℝ)) :=
    stronglyMeasurable_const.indicator (hσ k (MeasurableSet.singleton d))
  exact hind.smul ((continuous_spsaEstimate_of_dir G b p r (δ_seq k) d).comp_stronglyMeasurable
    hplay)

end SpsaDynamics

/-! ### Section 2: Tangential Perpendicular-Space Lift and Noise-Bias Decomposition -/

section PerpSpaceLift

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ} {E : Fin N → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]

/-- The difference between the full payoff field `G.payField z` and its tangential projection
`G.payFieldTangent z` lies in the perpendicular subspace `perpSpace G.feasibleSet`. -/
theorem ContinuousGame.payField_sub_payFieldTangent_mem_perpSpace (G : ContinuousGame N E)
    (z : PiLp 2 E) :
    G.payField z - G.payFieldTangent z ∈ perpSpace G.feasibleSet := by
  rw [mem_perpSpace_iff]
  intro x hx x' hx'
  rw [inner_sub_left, sub_eq_zero, PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [G.payFieldTangent_apply, G.payFieldTangentCoord_def, G.payField_apply]
  have horth := Submodule.starProjection_inner_eq_zero (G.payFieldCoord i z) ((x' - x).ofLp i)
    (vsub_mem_vectorSpan ℝ ((G.mem_feasibleSet_iff.mp hx') i) ((G.mem_feasibleSet_iff.mp hx) i))
  rw [inner_sub_left, sub_eq_zero] at horth
  exact horth

/-- Lifted dual process adding the cumulative normal component
`γ • ∑ k < n, (G.payField (x_k) - G.payFieldTangent (x_k)) ∈ perpSpace G.feasibleSet` to
`spsaDual`, preserving the exact primal trajectory `spsaPlay` under `R.mirrorMap`. -/
noncomputable def spsaDualLift (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (b : SpsaBasis G.X) (p : PiLp 2 E)
    (r : Fin N → ℝ) (γ : ℝ) (δ_seq : ℕ → ℝ) (σ : ℕ → Ω → SpsaDir G.X) (y₀ : PiLp 2 E)
    (n : ℕ) (ω : Ω) : PiLp 2 E :=
  spsaDual G R b p r γ δ_seq σ y₀ n ω +
    γ • ∑ k ∈ Finset.range n,
      (G.payField (spsaPlay G R b p r γ δ_seq σ y₀ k ω) -
        G.payFieldTangent (spsaPlay G R b p r γ δ_seq σ y₀ k ω))

/-- Definitional unfolding of `spsaDualLift`. -/
theorem spsaDualLift_def (G : ContinuousGame N E) (R : Regularizer (PiLp 2 E) G.feasibleSet)
    (b : SpsaBasis G.X) (p : PiLp 2 E) (r : Fin N → ℝ) (γ : ℝ) (δ_seq : ℕ → ℝ)
    (σ : ℕ → Ω → SpsaDir G.X) (y₀ : PiLp 2 E) (n : ℕ) (ω : Ω) :
    spsaDualLift G R b p r γ δ_seq σ y₀ n ω =
      spsaDual G R b p r γ δ_seq σ y₀ n ω +
        γ • ∑ k ∈ Finset.range n,
          (G.payField (spsaPlay G R b p r γ δ_seq σ y₀ k ω) -
            G.payFieldTangent (spsaPlay G R b p r γ δ_seq σ y₀ k ω)) := by
  rfl

@[simp, grind =]
theorem spsaDualLift_zero (G : ContinuousGame N E) (R : Regularizer (PiLp 2 E) G.feasibleSet)
    (b : SpsaBasis G.X) (p : PiLp 2 E) (r : Fin N → ℝ) (γ : ℝ) (δ_seq : ℕ → ℝ)
    (σ : ℕ → Ω → SpsaDir G.X) (y₀ : PiLp 2 E) (ω : Ω) :
    spsaDualLift G R b p r γ δ_seq σ y₀ 0 ω = y₀ := by
  simp [spsaDualLift_def]

/-- `spsaDualLift` and `spsaDual` differ by an element of `perpSpace G.feasibleSet`. -/
theorem spsaDualLift_sub_spsaDual_mem_perpSpace (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (b : SpsaBasis G.X) (p : PiLp 2 E)
    (r : Fin N → ℝ) (γ : ℝ) (δ_seq : ℕ → ℝ) (σ : ℕ → Ω → SpsaDir G.X) (y₀ : PiLp 2 E)
    (n : ℕ) (ω : Ω) :
    spsaDualLift G R b p r γ δ_seq σ y₀ n ω - spsaDual G R b p r γ δ_seq σ y₀ n ω ∈
      perpSpace G.feasibleSet := by
  rw [spsaDualLift_def, add_sub_cancel_left]
  exact Submodule.smul_mem _ γ (Submodule.sum_mem _ fun k _ ↦
    G.payField_sub_payFieldTangent_mem_perpSpace _)

/-- The lifted dual iterate `spsaDualLift` maps to the exact same primal profile `spsaPlay`. -/
@[simp]
theorem mirrorMap_spsaDualLift (G : ContinuousGame N E) (R : Regularizer (PiLp 2 E) G.feasibleSet)
    (b : SpsaBasis G.X) (p : PiLp 2 E) (r : Fin N → ℝ) (γ : ℝ) (δ_seq : ℕ → ℝ)
    (σ : ℕ → Ω → SpsaDir G.X) (y₀ : PiLp 2 E) (n : ℕ) (ω : Ω) :
    R.mirrorMap (spsaDualLift G R b p r γ δ_seq σ y₀ n ω) =
      spsaPlay G R b p r γ δ_seq σ y₀ n ω :=
  R.mirrorMap_eq_of_sub_mem_perpSpace
    (spsaDualLift_sub_spsaDual_mem_perpSpace G R b p r γ δ_seq σ y₀ n ω)

/-- Zero-mean martingale-difference noise component of the `SPSA` estimator at round `k`. -/
noncomputable def spsaNoise (G : ContinuousGame N E) (R : Regularizer (PiLp 2 E) G.feasibleSet)
    (b : SpsaBasis G.X) (p : PiLp 2 E) (r : Fin N → ℝ) (γ : ℝ) (δ_seq : ℕ → ℝ)
    (σ : ℕ → Ω → SpsaDir G.X) (y₀ : PiLp 2 E) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
    (k : ℕ) (ω : Ω) : PiLp 2 E :=
  spsaSignal G R b p r γ δ_seq σ y₀ k ω -
    P[spsaSignal G R b p r γ δ_seq σ y₀ k | ℱ k] ω

/-- Definitional unfolding of `spsaNoise`. -/
theorem spsaNoise_def (G : ContinuousGame N E) (R : Regularizer (PiLp 2 E) G.feasibleSet)
    (b : SpsaBasis G.X) (p : PiLp 2 E) (r : Fin N → ℝ) (γ : ℝ) (δ_seq : ℕ → ℝ)
    (σ : ℕ → Ω → SpsaDir G.X) (y₀ : PiLp 2 E) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
    (k : ℕ) (ω : Ω) :
    spsaNoise G R b p r γ δ_seq σ y₀ ℱ P k ω =
      spsaSignal G R b p r γ δ_seq σ y₀ k ω -
        P[spsaSignal G R b p r γ δ_seq σ y₀ k | ℱ k] ω := by
  rfl

/-- Conditional tangential bias component of the `SPSA` estimator at round `k`. -/
noncomputable def spsaBias (G : ContinuousGame N E) (R : Regularizer (PiLp 2 E) G.feasibleSet)
    (b : SpsaBasis G.X) (p : PiLp 2 E) (r : Fin N → ℝ) (γ : ℝ) (δ_seq : ℕ → ℝ)
    (σ : ℕ → Ω → SpsaDir G.X) (y₀ : PiLp 2 E) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
    (k : ℕ) (ω : Ω) : PiLp 2 E :=
  P[spsaSignal G R b p r γ δ_seq σ y₀ k | ℱ k] ω -
    G.payFieldTangent (spsaPlay G R b p r γ δ_seq σ y₀ k ω)

/-- Definitional unfolding of `spsaBias`. -/
theorem spsaBias_def (G : ContinuousGame N E) (R : Regularizer (PiLp 2 E) G.feasibleSet)
    (b : SpsaBasis G.X) (p : PiLp 2 E) (r : Fin N → ℝ) (γ : ℝ) (δ_seq : ℕ → ℝ)
    (σ : ℕ → Ω → SpsaDir G.X) (y₀ : PiLp 2 E) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
    (k : ℕ) (ω : Ω) :
    spsaBias G R b p r γ δ_seq σ y₀ ℱ P k ω =
      P[spsaSignal G R b p r γ δ_seq σ y₀ k | ℱ k] ω -
        G.payFieldTangent (spsaPlay G R b p r γ δ_seq σ y₀ k ω) := by
  rfl

/-- Exact perturbed `FTRL` recursion satisfied by `spsaDualLift` with full payoff field `G.payField`
and total perturbation `spsaNoise + spsaBias`. -/
theorem spsaDualLift_succ (G : ContinuousGame N E) (R : Regularizer (PiLp 2 E) G.feasibleSet)
    (b : SpsaBasis G.X) (p : PiLp 2 E) (r : Fin N → ℝ) (γ : ℝ) (δ_seq : ℕ → ℝ)
    (σ : ℕ → Ω → SpsaDir G.X) (y₀ : PiLp 2 E) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
    (n : ℕ) (ω : Ω) :
    spsaDualLift G R b p r γ δ_seq σ y₀ (n + 1) ω =
      spsaDualLift G R b p r γ δ_seq σ y₀ n ω +
        γ • (G.payField (R.mirrorMap (spsaDualLift G R b p r γ δ_seq σ y₀ n ω)) +
          (spsaNoise G R b p r γ δ_seq σ y₀ ℱ P n ω +
            spsaBias G R b p r γ δ_seq σ y₀ ℱ P n ω)) := by
  rw [mirrorMap_spsaDualLift, spsaDualLift_def, spsaDualLift_def, spsaDual_succ, ← spsaPlay_def,
    ← spsaSignal_def, Finset.sum_range_succ, smul_add, spsaNoise_def, spsaBias_def]
  have hsum :
      G.payField (spsaPlay G R b p r γ δ_seq σ y₀ n ω) +
        (spsaSignal G R b p r γ δ_seq σ y₀ n ω -
            P[spsaSignal G R b p r γ δ_seq σ y₀ n | ℱ n] ω +
          (P[spsaSignal G R b p r γ δ_seq σ y₀ n | ℱ n] ω -
            G.payFieldTangent (spsaPlay G R b p r γ δ_seq σ y₀ n ω))) =
      spsaSignal G R b p r γ δ_seq σ y₀ n ω +
        (G.payField (spsaPlay G R b p r γ δ_seq σ y₀ n ω) -
          G.payFieldTangent (spsaPlay G R b p r γ δ_seq σ y₀ n ω)) := by
    abel
  rw [hsum, smul_add]
  abel

end PerpSpaceLift

/-! ### Section 3: Uniform-in-Time Noise Moments and Conditional Bias Bounds -/

section NoiseAndBiasBounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {N : ℕ} {E : Fin N → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]

omit [IsProbabilityMeasure P] in
private lemma condExp_finset_sum_ae {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {m : MeasurableSpace Ω} {κ : Type*} (s : Finset κ) {f : κ → Ω → F}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    P[∑ i ∈ s, f i | m] =ᵐ[P] ∑ i ∈ s, P[f i | m] := by
  classical
  induction s using Finset.induction with
  | empty => simp [condExp_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := condExp_add (hf a (Finset.mem_insert_self a s))
      (integrable_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) m
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [← Finset.sum_fn] at h1
    filter_upwards [h1, h2] with ω h1ω h2ω
    simp only [Finset.sum_apply, Pi.add_apply] at h1ω h2ω ⊢
    rw [h1ω, h2ω]

/-- Adaptedness, martingale-difference property, and `q`-th moment bounds for `spsaNoise`. -/
theorem spsaNoise_properties {ℱ : Filtration ℕ mΩ} (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (b : SpsaBasis G.X) {p : PiLp 2 E}
    {r : Fin N → ℝ} (γ : ℝ) {δ_seq : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ_seq k)
    (hδ_le : ∀ k i, δ_seq k ≤ r i) {σ : ℕ → Ω → SpsaDir G.X}
    (hσ_meas : ∀ k, Measurable[ℱ (k + 1)] (σ k)) (y₀ : PiLp 2 E) {C₂ : ℝ}
    (hC₂ : ∀ x ∈ G.feasibleSet, ∀ δ : ℝ, 0 < δ → (∀ i, δ ≤ r i) →
      ∀ d : SpsaDir G.X, ‖spsaEstimate G.X b G.u x p r δ d‖ ≤ C₂ / δ)
    {q : ℝ} (hq : 0 < q) :
    (∀ k, StronglyMeasurable[ℱ (k + 1)] (spsaNoise G R b p r γ δ_seq σ y₀ ℱ P k)) ∧
      (∀ k, P[spsaNoise G R b p r γ δ_seq σ y₀ ℱ P k | ℱ k] =ᵐ[P] 0) ∧
      (∀ k, Integrable (fun ω ↦ ‖spsaNoise G R b p r γ δ_seq σ y₀ ℱ P k ω‖ ^ q) P) ∧
      (∀ k, ∫ ω, ‖spsaNoise G R b p r γ δ_seq σ y₀ ℱ P k ω‖ ^ q ∂P ≤
        (2 * C₂ / δ_seq k) ^ q) := by
  have : CompleteSpace (PiLp 2 E) := FiniteDimensional.completeSpace ℝ (PiLp 2 E)
  have hsig_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (spsaSignal G R b p r γ δ_seq σ y₀ k) :=
    stronglyMeasurable_spsaSignal G R b p r γ δ_seq hσ_meas y₀
  have hsig_bd : ∀ k ω, ‖spsaSignal G R b p r γ δ_seq σ y₀ k ω‖ ≤ C₂ / δ_seq k := fun k ω ↦
    hC₂ _ (spsaPlay_mem_feasibleSet G R b p r γ δ_seq σ y₀ k ω) (δ_seq k) (hδ_pos k)
      (hδ_le k) (σ k ω)
  have hsig_int : ∀ k, Integrable (spsaSignal G R b p r γ δ_seq σ y₀ k) P := fun k ↦
    Integrable.of_bound ((hsig_sm k).mono (ℱ.le (k + 1))).aestronglyMeasurable (C₂ / δ_seq k)
      (.of_forall (hsig_bd k))
  have hnoise_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (spsaNoise G R b p r γ δ_seq σ y₀ ℱ P k) :=
    fun k ↦ (hsig_sm k).sub (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ k)))
  have hnoise_ce : ∀ k, P[spsaNoise G R b p r γ δ_seq σ y₀ ℱ P k | ℱ k] =ᵐ[P] 0 := fun k ↦ by
    have hsub := condExp_sub (hsig_int k)
      (integrable_condExp (μ := P) (m := ℱ k) (f := spsaSignal G R b p r γ δ_seq σ y₀ k))
      (ℱ k)
    have hidem : P[P[spsaSignal G R b p r γ δ_seq σ y₀ k | ℱ k] | ℱ k] =ᵐ[P]
        P[spsaSignal G R b p r γ δ_seq σ y₀ k | ℱ k] :=
      condExp_condExp_of_le le_rfl (ℱ.le k)
    filter_upwards [hsub, hidem] with ω hω hω'
    change P[spsaSignal G R b p r γ δ_seq σ y₀ k -
      P[spsaSignal G R b p r γ δ_seq σ y₀ k | ℱ k] | ℱ k] ω = 0
    rw [hω, Pi.sub_apply, hω', sub_self]
  have hce_bd : ∀ k, ∀ᵐ ω ∂P, ‖P[spsaSignal G R b p r γ δ_seq σ y₀ k | ℱ k] ω‖ ≤ C₂ / δ_seq k :=
    fun k ↦ by
      exact ae_bdd_norm_condExp_of_ae_bdd_norm (.of_forall (hsig_bd k))
  have hnoise_bd : ∀ k, ∀ᵐ ω ∂P,
      ‖spsaNoise G R b p r γ δ_seq σ y₀ ℱ P k ω‖ ≤ 2 * C₂ / δ_seq k := fun k ↦ by
    filter_upwards [hce_bd k] with ω hω
    rw [spsaNoise_def]
    calc ‖spsaSignal G R b p r γ δ_seq σ y₀ k ω -
            P[spsaSignal G R b p r γ δ_seq σ y₀ k | ℱ k] ω‖
        ≤ ‖spsaSignal G R b p r γ δ_seq σ y₀ k ω‖ +
            ‖P[spsaSignal G R b p r γ δ_seq σ y₀ k | ℱ k] ω‖ := norm_sub_le _ _
      _ ≤ C₂ / δ_seq k + C₂ / δ_seq k := add_le_add (hsig_bd k ω) hω
      _ = 2 * C₂ / δ_seq k := by ring
  have hnoise_rpow_ae : ∀ k, ∀ᵐ ω ∂P,
      ‖spsaNoise G R b p r γ δ_seq σ y₀ ℱ P k ω‖ ^ q ≤ (2 * C₂ / δ_seq k) ^ q := fun k ↦ by
    filter_upwards [hnoise_bd k] with ω hω
    exact Real.rpow_le_rpow (norm_nonneg _) hω hq.le
  have hnoise_int : ∀ k,
      Integrable (fun ω ↦ ‖spsaNoise G R b p r γ δ_seq σ y₀ ℱ P k ω‖ ^ q) P := fun k ↦ by
    have haesm : AEStronglyMeasurable
        (fun ω ↦ ‖spsaNoise G R b p r γ δ_seq σ y₀ ℱ P k ω‖ ^ q) P :=
      ((continuous_norm.comp_stronglyMeasurable
        ((hnoise_sm k).mono (ℱ.le (k + 1)))).measurable.pow_const q).aestronglyMeasurable
    refine Integrable.of_bound haesm ((2 * C₂ / δ_seq k) ^ q) ?_
    filter_upwards [hnoise_rpow_ae k] with ω hω
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
  refine ⟨hnoise_sm, hnoise_ce, hnoise_int, fun k ↦ ?_⟩
  refine (integral_mono_ae (hnoise_int k) (integrable_const _) (hnoise_rpow_ae k)).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

/-- Uniform almost-sure `O(δ_k)` bound on `spsaBias` across all time steps `k`. -/
theorem ae_forall_norm_spsaBias_le {ℱ : Filtration ℕ mΩ} (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (b : SpsaBasis G.X) {p : PiLp 2 E}
    (hp : p ∈ G.feasibleSet) {r : Fin N → ℝ} (hr : ∀ i, 0 < r i)
    (hp_ball : ∀ i (v : E i), v ∈ vectorSpan ℝ (G.X i) → ‖v‖ = 1 → p i + r i • v ∈ G.X i)
    (γ : ℝ) {δ_seq : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ_seq k) (hδ_le : ∀ k i, δ_seq k ≤ r i)
    {σ : ℕ → Ω → SpsaDir G.X} (hσ_meas : ∀ k, Measurable[ℱ (k + 1)] (σ k))
    (hσ_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (σ k) MeasurableSpace.pi) P)
    (hσ_unif : ∀ k (d : SpsaDir G.X), P.real (σ k ⁻¹' {d}) = (Fintype.card (SpsaDir G.X) : ℝ)⁻¹)
    (y₀ : PiLp 2 E) {C₁ : ℝ}
    (hC₁ : ∀ x ∈ G.feasibleSet, ∀ δ : ℝ, 0 < δ → (∀ i, δ ≤ r i) →
      ‖((Fintype.card (SpsaDir G.X) : ℝ)⁻¹ •
        ∑ d : SpsaDir G.X, spsaEstimate G.X b G.u x p r δ d) - G.payFieldTangent x‖ ≤ C₁ * δ) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, ‖spsaBias G R b p r γ δ_seq σ y₀ ℱ P k ω‖ ≤ C₁ * δ_seq k := by
  have : CompleteSpace (PiLp 2 E) := FiniteDimensional.completeSpace ℝ (PiLp 2 E)
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := G.exists_norm_spsaEstimate_le b hp hr hp_ball
  rw [ae_all_iff]
  intro k
  let x : Ω → PiLp 2 E := spsaPlay G R b p r γ δ_seq σ y₀ k
  let Gdir : SpsaDir G.X → Ω → PiLp 2 E := fun d ω ↦
    spsaEstimate G.X b G.u (x ω) p r (δ_seq k) d
  let ind : SpsaDir G.X → Ω → ℝ := fun d ↦ Set.indicator (σ k ⁻¹' {d}) (1 : Ω → ℝ)
  have hx_sm : StronglyMeasurable[ℱ k] x :=
    stronglyAdapted_spsaPlay G R b p r γ δ_seq hσ_meas y₀ k
  have hGdir_sm : ∀ d, StronglyMeasurable[ℱ k] (Gdir d) := fun d ↦
    (continuous_spsaEstimate_of_dir G b p r (δ_seq k) d).comp_stronglyMeasurable hx_sm
  have hσk_meas : Measurable (σ k) := (hσ_meas k).mono (ℱ.le (k + 1)) le_rfl
  have hσk_le : MeasurableSpace.comap (σ k) MeasurableSpace.pi ≤ mΩ := hσk_meas.comap_le
  have hind_sm : ∀ d, StronglyMeasurable[MeasurableSpace.comap (σ k) MeasurableSpace.pi] (ind d) :=
    fun d ↦ stronglyMeasurable_const.indicator ⟨{d}, MeasurableSet.singleton d, rfl⟩
  have hind_int : ∀ d, Integrable (ind d) P := fun d ↦
    (integrable_const (1 : ℝ)).indicator (hσk_meas (MeasurableSet.singleton d))
  have hind_G_int : ∀ d, Integrable (ind d • Gdir d) P := fun d ↦ by
    refine Integrable.of_bound
      (((hind_sm d).mono hσk_le).smul ((hGdir_sm d).mono (ℱ.le k))).aestronglyMeasurable
      (C₂ / δ_seq k) (.of_forall fun ω ↦ ?_)
    rw [Pi.smul_apply', norm_smul]
    dsimp only [ind]
    by_cases hω : ω ∈ σ k ⁻¹' {d}
    · rw [Set.indicator_of_mem hω _, Pi.one_apply, norm_one, one_mul]
      exact hC₂ _ (spsaPlay_mem_feasibleSet G R b p r γ δ_seq σ y₀ k ω) (δ_seq k) (hδ_pos k)
        (hδ_le k) d
    · rw [Set.indicator_of_notMem hω _, norm_zero, zero_mul]
      exact div_nonneg hC₂_nn (hδ_pos k).le
  have hce_term : ∀ d : SpsaDir G.X,
      P[ind d • Gdir d | ℱ k] =ᵐ[P] fun ω ↦ (Fintype.card (SpsaDir G.X) : ℝ)⁻¹ • Gdir d ω :=
    fun d ↦ by
      have hpull := condExp_smul_of_aestronglyMeasurable_right (hind_int d) (hind_G_int d)
        (hGdir_sm d).aestronglyMeasurable
      have hindep := condExp_indep_eq hσk_le (ℱ.le k) (hind_sm d) (hσ_indep k).symm
      have hint_val : P[ind d] = (Fintype.card (SpsaDir G.X) : ℝ)⁻¹ := by
        dsimp only [ind]
        rw [integral_indicator_one (hσk_meas (MeasurableSet.singleton d)), hσ_unif k d]
      filter_upwards [hpull, hindep] with ω h1 h2
      rw [h1, Pi.smul_apply', h2, hint_val]
  have hsum_eq : spsaSignal G R b p r γ δ_seq σ y₀ k = ∑ d : SpsaDir G.X, ind d • Gdir d :=
    spsaSignal_eq_sum_indicator G R b p r γ δ_seq σ y₀ k
  have hcsum := (condExp_congr_ae (.of_forall fun ω ↦ congrFun hsum_eq ω)).trans
    (condExp_finset_sum_ae (P := P) (m := ℱ k) Finset.univ fun d _ ↦ hind_G_int d)
  filter_upwards [hcsum, ae_all_iff.mpr hce_term] with ω hsum hd
  rw [spsaBias_def]
  simp only [Finset.sum_apply] at hsum
  rw [hsum]
  simp_rw [hd, ← Finset.smul_sum]
  exact hC₁ (x ω) (spsaPlay_mem_feasibleSet G R b p r γ δ_seq σ y₀ k ω) (δ_seq k) (hδ_pos k)
    (hδ_le k)

end NoiseAndBiasBounds

/-! ### Section 4: Power-Sum Bounds, Parameter Choice, and Growing-Variance Concentration -/

section PowerSumsAndConcentration

private lemma sum_nat_succ_rpow_le {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ α ≤ (n : ℝ) ^ (1 + α) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [Real.rpow_nonneg]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hsum : ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ α ≤ (n : ℝ) * (n : ℝ) ^ α := by
      calc ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ α
          ≤ ∑ _k ∈ Finset.range n, (n : ℝ) ^ α :=
            Finset.sum_le_sum fun k hk ↦ Real.rpow_le_rpow (Nat.cast_nonneg _)
              (Nat.cast_le.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hk))) hα
        _ = (n : ℝ) * (n : ℝ) ^ α := by simp [nsmul_eq_mul]
    refine hsum.trans_eq ?_
    conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]

/-- Telescoping bound `(1 - β) * ∑_{k<n} (k + 1) ^ (-β) ≤ n ^ (1 - β)` for `β ∈ (0, 1)`. -/
theorem sum_nat_succ_rpow_neg_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) :
    (1 - β) * ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ (-β) ≤ (n : ℝ) ^ (1 - β) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hstep : ∀ k : ℕ,
      (1 - β) * ((k + 1 : ℕ) : ℝ) ^ (-β) ≤ ((k + 1 : ℕ) : ℝ) ^ (1 - β) - (k : ℝ) ^ (1 - β) := by
    intro k
    have hab : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (1 - β)) (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
      (continuous_id.rpow_const fun _ ↦ Or.inr h1β.le).continuousOn
    have hderiv : ∀ t ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ ↦ t ^ (1 - β)) ((1 - β) * t ^ (-β)) t := fun t ht ↦ by
      have ht_pos : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg k) ht.1
      simpa [sub_sub_cancel_left] using Real.hasDerivAt_rpow_const (p := 1 - β) (Or.inl ht_pos.ne')
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - β))
      (fun t ↦ (1 - β) * t ^ (-β)) hab hcont hderiv
    have hden : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
    rw [hden, div_one] at hslope
    have hξ_pos : 0 < ξ := lt_of_le_of_lt (Nat.cast_nonneg k) hξ.1
    have hpow : ((k + 1 : ℕ) : ℝ) ^ (-β) ≤ ξ ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos hξ_pos hξ.2.le (neg_nonpos.mpr hβ0.le)
    calc (1 - β) * ((k + 1 : ℕ) : ℝ) ^ (-β)
        ≤ (1 - β) * ξ ^ (-β) := mul_le_mul_of_nonneg_left hpow h1β.le
      _ = ((k + 1 : ℕ) : ℝ) ^ (1 - β) - (k : ℝ) ^ (1 - β) := hslope
  calc (1 - β) * ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ (-β)
      = ∑ k ∈ Finset.range n, (1 - β) * ((k + 1 : ℕ) : ℝ) ^ (-β) := Finset.mul_sum _ _ _
    _ ≤ ∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ℝ) ^ (1 - β) - (k : ℝ) ^ (1 - β)) :=
        Finset.sum_le_sum fun k _ ↦ hstep k
    _ = (n : ℝ) ^ (1 - β) - (0 : ℝ) ^ (1 - β) := by
        simpa using Finset.sum_range_sub (fun k : ℕ ↦ (k : ℝ) ^ (1 - β)) n
    _ = (n : ℝ) ^ (1 - β) := by rw [Real.zero_rpow h1β.ne', sub_zero]

/-- Cumulative SPSA bias bound `‖γ • ∑_{k<n} bias k‖ ≤ (C₁ δ₀ / (1 - β) * γ^(1 - μ)) * (γ n)^μ`. -/
theorem norm_smul_sum_spsaBias_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {bias : ℕ → F} {C₁ δ₀ β γ μ : ℝ} (hC₁ : 0 ≤ C₁) (hδ₀ : 0 < δ₀) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ : 0 < γ) (h1μ_lt : 1 - μ < β)
    (hbias : ∀ k : ℕ, ‖bias k‖ ≤ C₁ * spsaStepRadius δ₀ β k) {n : ℕ} (hn : 0 < n) :
    ‖γ • ∑ k ∈ Finset.range n, bias k‖ ≤
      (C₁ * δ₀ / (1 - β) * γ ^ (1 - μ)) * (γ * (n : ℝ)) ^ μ := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsum_bd : ‖∑ k ∈ Finset.range n, bias k‖ ≤ C₁ * δ₀ / (1 - β) * (n : ℝ) ^ (1 - β) := by
    have h1 : ‖∑ k ∈ Finset.range n, bias k‖ ≤
        (C₁ * δ₀) * ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ (-β) := by
      calc ‖∑ k ∈ Finset.range n, bias k‖
          ≤ ∑ k ∈ Finset.range n, ‖bias k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range n, C₁ * spsaStepRadius δ₀ β k :=
            Finset.sum_le_sum fun k _ ↦ hbias k
        _ = (C₁ * δ₀) * ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ (-β) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [spsaStepRadius_def, Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv, mul_assoc]
    have h2 : ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ (-β) ≤ (n : ℝ) ^ (1 - β) / (1 - β) :=
      (le_div_iff₀' h1β).mpr (sum_nat_succ_rpow_neg_le hβ0 hβ1 n)
    calc ‖∑ k ∈ Finset.range n, bias k‖
        ≤ (C₁ * δ₀) * ((n : ℝ) ^ (1 - β) / (1 - β)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hC₁ hδ₀.le))
      _ = C₁ * δ₀ / (1 - β) * (n : ℝ) ^ (1 - β) := by ring
  have hpow_le : (n : ℝ) ^ (1 - β) ≤ (n : ℝ) ^ μ :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
  have hγ_split : γ * (n : ℝ) ^ μ = γ ^ (1 - μ) * (γ * (n : ℝ)) ^ μ := by
    rw [Real.mul_rpow hγ.le (Nat.cast_nonneg n), ← mul_assoc, ← Real.rpow_add hγ,
      sub_add_cancel, Real.rpow_one]
  calc ‖γ • ∑ k ∈ Finset.range n, bias k‖
      = γ * ‖∑ k ∈ Finset.range n, bias k‖ := by rw [norm_smul, Real.norm_of_nonneg hγ.le]
    _ ≤ γ * (C₁ * δ₀ / (1 - β) * (n : ℝ) ^ (1 - β)) := mul_le_mul_of_nonneg_left hsum_bd hγ.le
    _ ≤ γ * (C₁ * δ₀ / (1 - β) * (n : ℝ) ^ μ) := by gcongr
    _ = (C₁ * δ₀ / (1 - β)) * (γ * (n : ℝ) ^ μ) := by ring
    _ = (C₁ * δ₀ / (1 - β) * γ ^ (1 - μ)) * (γ * (n : ℝ)) ^ μ := by rw [hγ_split]; ring

/-- Choice of exponents `μ ∈ (3 / 4, 1)` and `q > 2` with `1 - μ < β` and
`q * (μ - 1 / 2 - β) > 1`. -/
theorem exists_spsa_exponents {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2) :
    ∃ μ q : ℝ, 0 < μ ∧ μ < 1 ∧ 1 - μ < β ∧ 2 < q ∧ 1 < q * (μ - 1 / 2 - β) := by
  let μ : ℝ := (1 + max (1 - β) (β + 1 / 2)) / 2
  have hmax_lt : max (1 - β) (β + 1 / 2) < 1 := max_lt (by linarith) (by linarith)
  have hμ1 : μ < 1 := by dsimp only [μ]; linarith
  have h1μ_lt : 1 - μ < β := by
    have hle : 1 - β ≤ max (1 - β) (β + 1 / 2) := le_max_left _ _
    dsimp only [μ]; linarith
  have hgap : 0 < μ - 1 / 2 - β := by
    have hle : β + 1 / 2 ≤ max (1 - β) (β + 1 / 2) := le_max_right _ _
    dsimp only [μ]; linarith
  have hμ0 : 0 < μ := by linarith
  let q : ℝ := max 3 (2 / (μ - 1 / 2 - β))
  have hq2 : 2 < q := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hq_mul : 1 < q * (μ - 1 / 2 - β) := by
    have h2le : 2 ≤ q * (μ - 1 / 2 - β) := (div_le_iff₀ hgap).mp (le_max_right _ _)
    linarith
  exact ⟨μ, q, hμ0, hμ1, h1μ_lt, hq2, hq_mul⟩

private lemma prob_real_ge_one_sub_of_compl_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {good : Set Ω} (hgood : MeasurableSet good)
    {r : ℝ} (hr : 0 ≤ r) (hcompl : P (goodᶜ) ≤ ENNReal.ofReal r) :
    1 - r ≤ P.real good := by
  have hreal_compl : P.real (goodᶜ) ≤ r := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcompl).trans_eq (ENNReal.toReal_ofReal hr)
  have hprob_add : P.real good + P.real (goodᶜ) = 1 := by
    have h := measure_add_measure_compl (μ := P) hgood
    rw [measure_univ] at h
    have htr := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _), ENNReal.toReal_one,
      ← measureReal_def, ← measureReal_def] at htr
  linarith

private lemma stronglyMeasurable_const_smul_sum {Ω F : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ℱ : Filtration ℕ mΩ} {U : ℕ → Ω → F}
    (hU_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (U k)) (γ : ℝ) (n : ℕ) :
    StronglyMeasurable (fun ω ↦ γ • ∑ k ∈ Finset.range n, U k ω) := by
  rw [show (fun ω ↦ γ • ∑ k ∈ Finset.range n, U k ω) =
    γ • (∑ k ∈ Finset.range n, U k) by ext ω; simp]
  exact (Finset.stronglyMeasurable_sum (Finset.range n) fun k _ ↦
    (hU_sm k).mono (ℱ.le (k + 1))).const_smul γ

private lemma rpow_growth_ratio_eq (m : ℕ) (q μ β : ℝ) :
    ((m + 1 : ℕ) : ℝ) ^ (1 + β * q) / ((m + 1 : ℕ) : ℝ) ^ (1 + q * (μ - 1 / 2)) =
      1 / ((m + 1 : ℕ) : ℝ) ^ (q * (μ - 1 / 2 - β)) := by
  have hm : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  rw [← Real.rpow_sub hm, show 1 + β * q - (1 + q * (μ - 1 / 2)) = -(q * (μ - 1 / 2 - β)) by ring,
    Real.rpow_neg hm.le, ← one_div]

/-- Uniform infinite-horizon probability bound for rescaled martingale partial sums along a finite
set `D` of unit-bounded directions under polynomially growing `q`-th moments
`∫ ω, ‖U k ω‖ ^ q ∂P ≤ (M * (k + 1) ^ β) ^ q`. -/
theorem prob_forall_inner_rescaled_martingale_le_ge_of_rpow_growth {Ω F : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {ℱ : Filtration ℕ mΩ} {U : ℕ → Ω → F}
    (hU_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (U k)) (hU_ce : ∀ k, P[U k | ℱ k] =ᵐ[P] 0)
    {q : ℝ} (hq : 2 < q) (hU_int : ∀ k, Integrable (fun ω ↦ ‖U k ω‖ ^ q) P)
    {M β : ℝ} (hM : 0 ≤ M) (hβ : 0 ≤ β)
    (hU_bd : ∀ k, ∫ ω, ‖U k ω‖ ^ q ∂P ≤ (M * ((k + 1 : ℕ) : ℝ) ^ β) ^ q)
    {D : Finset F} (hD : ∀ z ∈ D, ‖z‖ ≤ 1)
    {γ μ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hp1 : 1 < q * (μ - 1 / 2 - β)) :
    1 - (D.card : ℝ) * (bdgTailConst c q * γ ^ (q * (1 - μ)) * M ^ q *
        ∑' m : ℕ, 1 / ((m + 1 : ℕ) : ℝ) ^ (q * (μ - 1 / 2 - β))) ≤
      P.real {ω | ∀ z ∈ D, ∀ n : ℕ, 0 < n →
        |⟪γ • ∑ k ∈ Finset.range n, U k ω, z⟫_ℝ| ≤ c * (γ * (n : ℝ)) ^ μ} := by
  let p : ℝ := q * (μ - 1 / 2 - β)
  have hsum_shift : Summable (fun m : ℕ ↦ 1 / ((m + 1 : ℕ) : ℝ) ^ p) :=
    (_root_.summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hp1)
  let K₀ : ℝ := bdgTailConst c q * γ ^ (q * (1 - μ)) * M ^ q
  have hK₀_nn : 0 ≤ K₀ := by have := (bdgTailConst_pos hc q).le; positivity
  let good : Set Ω := {ω | ∀ z ∈ D, ∀ n : ℕ, 0 < n →
    |⟪γ • ∑ k ∈ Finset.range n, U k ω, z⟫_ℝ| ≤ c * (γ * (n : ℝ)) ^ μ}
  have hgood_meas : MeasurableSet good := by
    rw [show good = ⋂ z ∈ D, ⋂ n : ℕ, ⋂ (_ : 0 < n),
        {ω | |⟪γ • ∑ k ∈ Finset.range n, U k ω, z⟫_ℝ| ≤ c * (γ * (n : ℝ)) ^ μ} from by
      ext ω; simp [good]]
    refine Finset.measurableSet_biInter D fun z _ ↦ MeasurableSet.iInter fun n ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_le ?_ measurable_const
    exact (continuous_abs.comp (continuous_id.inner continuous_const)).comp_stronglyMeasurable
      (stronglyMeasurable_const_smul_sum hU_sm γ n) |>.measurable
  let badSup : F → ℕ → Set Ω := fun z m ↦
    {ω | c * (γ * ((m + 1 : ℕ) : ℝ)) ^ μ <
      partialSups (fun j ω' ↦ |⟪γ • ∑ k ∈ Finset.range j, U k ω', z⟫_ℝ|) (m + 1) ω}
  have hcompl_sub : goodᶜ ⊆ ⋃ z ∈ D, ⋃ m : ℕ, badSup z m := by
    intro ω hω
    simp only [good, Set.mem_compl_iff, Set.mem_ofPred_eq] at hω
    push Not at hω
    rcases hω with ⟨z, hz, n, hn, hlt⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    refine Set.mem_biUnion hz (Set.mem_iUnion.mpr ⟨m, ?_⟩)
    simp only [badSup, Set.mem_ofPred_eq]
    exact hlt.trans_le (le_partialSups_of_le
      (fun j ω' ↦ |⟪γ • ∑ k ∈ Finset.range j, U k ω', z⟫_ℝ|) le_rfl ω)
  have hterm_bd : ∀ z ∈ D, ∀ m : ℕ,
      P (badSup z m) ≤ ENNReal.ofReal (K₀ * (1 / ((m + 1 : ℕ) : ℝ) ^ p)) := fun z hz m ↦ by
    have hbd := prob_partialSups_inner_rescaled_martingale_gt_le hU_sm hU_ce hq.le hU_int
      (σ := fun k ↦ M * ((k + 1 : ℕ) : ℝ) ^ β) hU_bd (hD z hz) hγ (μ_exp := μ) hc (Nat.succ_pos m)
    have hsum_σ : ∑ k ∈ Finset.range (m + 1), (M * ((k + 1 : ℕ) : ℝ) ^ β) ^ q ≤
        M ^ q * ((m + 1 : ℕ) : ℝ) ^ (1 + β * q) := by
      calc ∑ k ∈ Finset.range (m + 1), (M * ((k + 1 : ℕ) : ℝ) ^ β) ^ q
          = M ^ q * ∑ k ∈ Finset.range (m + 1), ((k + 1 : ℕ) : ℝ) ^ (β * q) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Real.mul_rpow hM (Real.rpow_nonneg (Nat.cast_nonneg _) _),
              ← Real.rpow_mul (Nat.cast_nonneg _)]
        _ ≤ M ^ q * ((m + 1 : ℕ) : ℝ) ^ (1 + β * q) :=
            mul_le_mul_of_nonneg_left (sum_nat_succ_rpow_le (by positivity) (m + 1))
              (Real.rpow_nonneg hM q)
    have hle_rhs :
        bdgTailConst c q * (γ ^ (q * (1 - μ)) *
            ∑ k ∈ Finset.range (m + 1), (M * ((k + 1 : ℕ) : ℝ) ^ β) ^ q) /
          ((m + 1 : ℕ) : ℝ) ^ (1 + q * (μ - 1 / 2)) ≤ K₀ * (1 / ((m + 1 : ℕ) : ℝ) ^ p) := by
      have hbdg_nn : 0 ≤ bdgTailConst c q := (bdgTailConst_pos hc q).le
      calc bdgTailConst c q * (γ ^ (q * (1 - μ)) *
              ∑ k ∈ Finset.range (m + 1), (M * ((k + 1 : ℕ) : ℝ) ^ β) ^ q) /
            ((m + 1 : ℕ) : ℝ) ^ (1 + q * (μ - 1 / 2))
          ≤ bdgTailConst c q * (γ ^ (q * (1 - μ)) *
              (M ^ q * ((m + 1 : ℕ) : ℝ) ^ (1 + β * q))) /
            ((m + 1 : ℕ) : ℝ) ^ (1 + q * (μ - 1 / 2)) := by
            gcongr
        _ = K₀ * (((m + 1 : ℕ) : ℝ) ^ (1 + β * q) /
              ((m + 1 : ℕ) : ℝ) ^ (1 + q * (μ - 1 / 2))) := by dsimp only [K₀]; ring
        _ = K₀ * (1 / ((m + 1 : ℕ) : ℝ) ^ p) := by rw [rpow_growth_ratio_eq]
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (badSup z m)), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal (hbd.trans hle_rhs)
  let S_p : ℝ := ∑' m : ℕ, 1 / ((m + 1 : ℕ) : ℝ) ^ p
  have hSp_nn : 0 ≤ S_p := tsum_nonneg fun _ ↦ by positivity
  have hmeas_compl : P (goodᶜ) ≤ ENNReal.ofReal ((D.card : ℝ) * (K₀ * S_p)) := by
    calc P (goodᶜ)
        ≤ P (⋃ z ∈ D, ⋃ m : ℕ, badSup z m) := measure_mono hcompl_sub
      _ ≤ ∑ z ∈ D, P (⋃ m : ℕ, badSup z m) := measure_biUnion_finset_le D _
      _ ≤ ∑ z ∈ D, ∑' m : ℕ, P (badSup z m) := Finset.sum_le_sum fun z _ ↦ measure_iUnion_le _
      _ ≤ ∑ _z ∈ D, ∑' m : ℕ, ENNReal.ofReal (K₀ * (1 / ((m + 1 : ℕ) : ℝ) ^ p)) :=
          Finset.sum_le_sum fun z hz ↦ tsum_le_tsum (hterm_bd z hz)
      _ = ∑ _z ∈ D, ENNReal.ofReal (K₀ * S_p) := by
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) (hsum_shift.mul_left K₀),
            tsum_mul_left]
      _ = ENNReal.ofReal ((D.card : ℝ) * (K₀ * S_p)) := by
          rw [Finset.sum_const, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
  exact prob_real_ge_one_sub_of_compl_le hgood_meas (by positivity) hmeas_compl

private lemma norm_rescaled_badSup_bound_of_rpow_growth {Ω F : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {ℱ : Filtration ℕ mΩ} {U : ℕ → Ω → F}
    (hU_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (U k)) (hU_ce : ∀ k, P[U k | ℱ k] =ᵐ[P] 0)
    {q : ℝ} (hq : 2 < q) (hU_int : ∀ k, Integrable (fun ω ↦ ‖U k ω‖ ^ q) P)
    {M β : ℝ} (hM : 0 ≤ M) (hβ : 0 ≤ β)
    (hU_bd : ∀ k, ∫ ω, ‖U k ω‖ ^ q ∂P ≤ (M * ((k + 1 : ℕ) : ℝ) ^ β) ^ q)
    {γ μ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hp1 : 1 < q * (μ - 1 / 2 - β)) :
    Summable (fun m : ℕ ↦
      ((Module.finrank ℝ F : ℝ) ^ (1 + q / 2) * bdgTailConst c q * γ ^ (q * (1 - μ)) * M ^ q) *
        (1 / ((m + 1 : ℕ) : ℝ) ^ (q * (μ - 1 / 2 - β)))) ∧
      ∀ m : ℕ,
        P {ω | c * (γ * ((m + 1 : ℕ) : ℝ)) ^ μ <
            partialSups (fun j ω' ↦ ‖γ • ∑ k ∈ Finset.range j, U k ω'‖) (m + 1) ω} ≤
          ENNReal.ofReal (((Module.finrank ℝ F : ℝ) ^ (1 + q / 2) * bdgTailConst c q *
            γ ^ (q * (1 - μ)) * M ^ q) *
            (1 / ((m + 1 : ℕ) : ℝ) ^ (q * (μ - 1 / 2 - β)))) := by
  let p : ℝ := q * (μ - 1 / 2 - β)
  have hsum_shift : Summable (fun m : ℕ ↦ 1 / ((m + 1 : ℕ) : ℝ) ^ p) :=
    (_root_.summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hp1)
  let K₀ : ℝ :=
    (Module.finrank ℝ F : ℝ) ^ (1 + q / 2) * bdgTailConst c q * γ ^ (q * (1 - μ)) * M ^ q
  refine ⟨hsum_shift.mul_left K₀, fun m ↦ ?_⟩
  have hbd := prob_partialSups_norm_rescaled_martingale_gt_le hU_sm hU_ce hq.le hU_int
    (σ := fun k ↦ M * ((k + 1 : ℕ) : ℝ) ^ β) hU_bd hγ (μ_exp := μ) hc (Nat.succ_pos m)
  have hsum_σ : ∑ k ∈ Finset.range (m + 1), (M * ((k + 1 : ℕ) : ℝ) ^ β) ^ q ≤
      M ^ q * ((m + 1 : ℕ) : ℝ) ^ (1 + β * q) := by
    calc ∑ k ∈ Finset.range (m + 1), (M * ((k + 1 : ℕ) : ℝ) ^ β) ^ q
        = M ^ q * ∑ k ∈ Finset.range (m + 1), ((k + 1 : ℕ) : ℝ) ^ (β * q) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Real.mul_rpow hM (Real.rpow_nonneg (Nat.cast_nonneg _) _),
            ← Real.rpow_mul (Nat.cast_nonneg _)]
      _ ≤ M ^ q * ((m + 1 : ℕ) : ℝ) ^ (1 + β * q) :=
          mul_le_mul_of_nonneg_left (sum_nat_succ_rpow_le (by positivity) (m + 1))
            (Real.rpow_nonneg hM q)
  have hle_rhs :
      (Module.finrank ℝ F : ℝ) ^ (1 + q / 2) * bdgTailConst c q *
          (γ ^ (q * (1 - μ)) * ∑ k ∈ Finset.range (m + 1), (M * ((k + 1 : ℕ) : ℝ) ^ β) ^ q) /
        ((m + 1 : ℕ) : ℝ) ^ (1 + q * (μ - 1 / 2)) ≤ K₀ * (1 / ((m + 1 : ℕ) : ℝ) ^ p) := by
    have hbdg_nn : 0 ≤ bdgTailConst c q := (bdgTailConst_pos hc q).le
    have hdim_nn : 0 ≤ (Module.finrank ℝ F : ℝ) ^ (1 + q / 2) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc (Module.finrank ℝ F : ℝ) ^ (1 + q / 2) * bdgTailConst c q *
            (γ ^ (q * (1 - μ)) * ∑ k ∈ Finset.range (m + 1), (M * ((k + 1 : ℕ) : ℝ) ^ β) ^ q) /
          ((m + 1 : ℕ) : ℝ) ^ (1 + q * (μ - 1 / 2))
        ≤ (Module.finrank ℝ F : ℝ) ^ (1 + q / 2) * bdgTailConst c q *
            (γ ^ (q * (1 - μ)) * (M ^ q * ((m + 1 : ℕ) : ℝ) ^ (1 + β * q))) /
          ((m + 1 : ℕ) : ℝ) ^ (1 + q * (μ - 1 / 2)) := by
          gcongr
      _ = K₀ * (((m + 1 : ℕ) : ℝ) ^ (1 + β * q) /
            ((m + 1 : ℕ) : ℝ) ^ (1 + q * (μ - 1 / 2))) := by dsimp only [K₀]; ring
      _ = K₀ * (1 / ((m + 1 : ℕ) : ℝ) ^ p) := by rw [rpow_growth_ratio_eq]
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
  exact ENNReal.ofReal_le_ofReal (hbd.trans hle_rhs)

/-- Uniform infinite-horizon probability bound for the norms of rescaled martingale partial sums
under polynomially growing `q`-th moments `∫ ω, ‖U k ω‖ ^ q ∂P ≤ (M * (k + 1) ^ β) ^ q`. -/
theorem prob_forall_norm_rescaled_martingale_le_ge_of_rpow_growth {Ω F : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {ℱ : Filtration ℕ mΩ} {U : ℕ → Ω → F}
    (hU_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (U k)) (hU_ce : ∀ k, P[U k | ℱ k] =ᵐ[P] 0)
    {q : ℝ} (hq : 2 < q) (hU_int : ∀ k, Integrable (fun ω ↦ ‖U k ω‖ ^ q) P)
    {M β : ℝ} (hM : 0 ≤ M) (hβ : 0 ≤ β)
    (hU_bd : ∀ k, ∫ ω, ‖U k ω‖ ^ q ∂P ≤ (M * ((k + 1 : ℕ) : ℝ) ^ β) ^ q)
    {γ μ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hp1 : 1 < q * (μ - 1 / 2 - β)) :
    1 - (Module.finrank ℝ F : ℝ) ^ (1 + q / 2) *
        (bdgTailConst c q * γ ^ (q * (1 - μ)) * M ^ q *
          ∑' m : ℕ, 1 / ((m + 1 : ℕ) : ℝ) ^ (q * (μ - 1 / 2 - β))) ≤
      P.real {ω | ∀ n : ℕ, 0 < n →
        ‖γ • ∑ k ∈ Finset.range n, U k ω‖ ≤ c * (γ * (n : ℝ)) ^ μ} := by
  obtain ⟨hsum_term, hterm_bd⟩ :=
    norm_rescaled_badSup_bound_of_rpow_growth hU_sm hU_ce hq hU_int hM hβ hU_bd hγ hc hp1
  have hdim_nn : 0 ≤ (Module.finrank ℝ F : ℝ) ^ (1 + q / 2) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hbdg_nn : 0 ≤ bdgTailConst c q := (bdgTailConst_pos hc q).le
  let K₀ : ℝ :=
    (Module.finrank ℝ F : ℝ) ^ (1 + q / 2) * bdgTailConst c q * γ ^ (q * (1 - μ)) * M ^ q
  have hK₀_nn : 0 ≤ K₀ := by positivity
  let good : Set Ω :=
    {ω | ∀ n : ℕ, 0 < n → ‖γ • ∑ k ∈ Finset.range n, U k ω‖ ≤ c * (γ * (n : ℝ)) ^ μ}
  have hgood_meas : MeasurableSet good := by
    rw [show good = ⋂ n : ℕ, ⋂ (_ : 0 < n),
        {ω | ‖γ • ∑ k ∈ Finset.range n, U k ω‖ ≤ c * (γ * (n : ℝ)) ^ μ} from by ext ω; simp [good]]
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ measurableSet_le
      (continuous_norm.comp_stronglyMeasurable
        (stronglyMeasurable_const_smul_sum hU_sm γ n)).measurable
      measurable_const
  let badSup : ℕ → Set Ω := fun m ↦
    {ω | c * (γ * ((m + 1 : ℕ) : ℝ)) ^ μ <
      partialSups (fun j ω' ↦ ‖γ • ∑ k ∈ Finset.range j, U k ω'‖) (m + 1) ω}
  have hcompl_sub : goodᶜ ⊆ ⋃ m : ℕ, badSup m := by
    intro ω hω
    simp only [good, Set.mem_compl_iff, Set.mem_ofPred_eq] at hω
    push Not at hω
    rcases hω with ⟨n, hn, hlt⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    refine Set.mem_iUnion.mpr ⟨m, ?_⟩
    simp only [badSup, Set.mem_ofPred_eq]
    exact hlt.trans_le
      (le_partialSups_of_le (fun j ω' ↦ ‖γ • ∑ k ∈ Finset.range j, U k ω'‖) le_rfl ω)
  let S_p : ℝ := ∑' m : ℕ, 1 / ((m + 1 : ℕ) : ℝ) ^ (q * (μ - 1 / 2 - β))
  have hSp_nn : 0 ≤ S_p := tsum_nonneg fun _ ↦ by positivity
  have hmeas_compl : P (goodᶜ) ≤ ENNReal.ofReal (K₀ * S_p) := by
    calc P (goodᶜ)
        ≤ P (⋃ m : ℕ, badSup m) := measure_mono hcompl_sub
      _ ≤ ∑' m : ℕ, P (badSup m) := measure_iUnion_le _
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (K₀ * (1 / ((m + 1 : ℕ) : ℝ) ^ (q * (μ - 1 / 2 - β)))) :=
          tsum_le_tsum hterm_bd
      _ = ENNReal.ofReal (K₀ * S_p) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsum_term, tsum_mul_left]
  have hK₀_eq : K₀ * S_p = (Module.finrank ℝ F : ℝ) ^ (1 + q / 2) *
      (bdgTailConst c q * γ ^ (q * (1 - μ)) * M ^ q * S_p) := by dsimp only [K₀]; ring
  rw [← hK₀_eq]
  exact prob_real_ge_one_sub_of_compl_le hgood_meas (by positivity) hmeas_compl

/-- Almost-sure eventual rescaled martingale norm bound via Borel–Cantelli under polynomially
growing `q`-th moments `∫ ω, ‖U k ω‖ ^ q ∂P ≤ (M * (k + 1) ^ β) ^ q`. -/
theorem ae_eventually_norm_rescaled_martingale_le_of_rpow_growth {Ω F : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {ℱ : Filtration ℕ mΩ} {U : ℕ → Ω → F}
    (hU_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (U k)) (hU_ce : ∀ k, P[U k | ℱ k] =ᵐ[P] 0)
    {q : ℝ} (hq : 2 < q) (hU_int : ∀ k, Integrable (fun ω ↦ ‖U k ω‖ ^ q) P)
    {M β : ℝ} (hM : 0 ≤ M) (hβ : 0 ≤ β)
    (hU_bd : ∀ k, ∫ ω, ‖U k ω‖ ^ q ∂P ≤ (M * ((k + 1 : ℕ) : ℝ) ^ β) ^ q)
    {γ μ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hp1 : 1 < q * (μ - 1 / 2 - β)) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in Filter.atTop,
      ‖γ • ∑ k ∈ Finset.range n, U k ω‖ ≤ c * (γ * (n : ℝ)) ^ μ := by
  obtain ⟨hsum, hbd⟩ :=
    norm_rescaled_badSup_bound_of_rpow_growth hU_sm hU_ce hq hU_int hM hβ hU_bd hγ hc hp1
  have hdim_nn : 0 ≤ (Module.finrank ℝ F : ℝ) ^ (1 + q / 2) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hbdg_nn : 0 ≤ bdgTailConst c q := (bdgTailConst_pos hc q).le
  have hlt : ∑' m : ℕ, P {ω | c * (γ * ((m + 1 : ℕ) : ℝ)) ^ μ <
      partialSups (fun j ω' ↦ ‖γ • ∑ k ∈ Finset.range j, U k ω'‖) (m + 1) ω} < ⊤ :=
    (tsum_le_tsum hbd).trans_lt (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
      exact ENNReal.ofReal_lt_top)
  filter_upwards [MeasureTheory.ae_eventually_notMem hlt.ne] with ω hω
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hω
  refine Filter.eventually_atTop.mpr ⟨M₀ + 1, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm_not := hM₀ m (by omega)
  simp only [not_lt] at hm_not
  exact (le_partialSups_of_le (fun j ω' ↦ ‖γ • ∑ k ∈ Finset.range j, U k ω'‖) le_rfl ω).trans hm_not

/-- Step-size threshold `γ₀ > 0` simultaneously making cumulative bias and BDG tail bounds small. -/
theorem exists_spsa_small_stepsize {A B C D_bd μ q δ ε : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hD : 0 ≤ D_bd) (hμ1 : μ < 1) (hq : 0 < q) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      B * γ ^ (1 - μ) ≤ ε ∧ A * (C * γ ^ (q * (1 - μ)) * D_bd) ≤ δ := by
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ1
  have hq1μ : 0 < q * (1 - μ) := mul_pos hq h1μ
  let K₁ : ℝ := B + 1
  let K₂ : ℝ := A * (C * D_bd) + 1
  have hK₁ : 0 < K₁ := by positivity
  have hK₂ : 0 < K₂ := by positivity
  let γ₁ : ℝ := (ε / K₁) ^ ((1 - μ)⁻¹)
  let γ₂ : ℝ := (δ / K₂) ^ ((q * (1 - μ))⁻¹)
  have hγ₁ : 0 < γ₁ := Real.rpow_pos_of_pos (div_pos hε hK₁) _
  have hγ₂ : 0 < γ₂ := Real.rpow_pos_of_pos (div_pos hδ hK₂) _
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hγ_le ↦ ⟨?_, ?_⟩⟩
  · have hpow : γ ^ (1 - μ) ≤ ε / K₁ := by
      calc γ ^ (1 - μ) ≤ γ₁ ^ (1 - μ) :=
            Real.rpow_le_rpow hγ.le (hγ_le.trans (min_le_left _ _)) h1μ.le
        _ = ε / K₁ := by
            dsimp only [γ₁]
            rw [← Real.rpow_mul (div_pos hε hK₁).le, inv_mul_cancel₀ h1μ.ne', Real.rpow_one]
    calc B * γ ^ (1 - μ) ≤ K₁ * (ε / K₁) :=
          mul_le_mul (by dsimp only [K₁]; linarith) hpow (by positivity) hK₁.le
      _ = ε := mul_div_cancel₀ ε hK₁.ne'
  · have hpow : γ ^ (q * (1 - μ)) ≤ δ / K₂ := by
      calc γ ^ (q * (1 - μ)) ≤ γ₂ ^ (q * (1 - μ)) :=
            Real.rpow_le_rpow hγ.le (hγ_le.trans (min_le_right _ _)) hq1μ.le
        _ = δ / K₂ := by
            dsimp only [γ₂]
            rw [← Real.rpow_mul (div_pos hδ hK₂).le, inv_mul_cancel₀ hq1μ.ne', Real.rpow_one]
    calc A * (C * γ ^ (q * (1 - μ)) * D_bd)
        = (A * (C * D_bd)) * γ ^ (q * (1 - μ)) := by ring
      _ ≤ K₂ * (δ / K₂) :=
          mul_le_mul (by dsimp only [K₂]; linarith) hpow (by positivity) hK₂.le
      _ = δ := mul_div_cancel₀ δ hK₂.ne'

/-- Intersecting with an almost-sure event preserves `P.real`. -/
theorem measureReal_inter_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {s t : Set Ω} (ht : ∀ᵐ ω ∂P, ω ∈ t) :
    P.real (s ∩ t) = P.real s := by
  have hcompl : P tᶜ = 0 := ae_iff.mp ht
  have hle : P s ≤ P (s ∩ t) := by
    calc P s ≤ P ((s ∩ t) ∪ tᶜ) := measure_mono fun ω hω ↦ by
            by_cases h : ω ∈ t
            · exact Or.inl ⟨hω, h⟩
            · exact Or.inr h
      _ ≤ P (s ∩ t) + P tᶜ := measure_union_le _ _
      _ = P (s ∩ t) := by rw [hcompl, add_zero]
  have heq : P (s ∩ t) = P s := le_antisymm (measure_mono Set.inter_subset_left) hle
  simp only [measureReal_def, heq]

end PowerSumsAndConcentration

end Papers.arxiv_2512_08138

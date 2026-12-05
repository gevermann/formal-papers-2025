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

public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2512_08138.GamesAndEquilibria
public import Papers.arxiv_2512_08138.MartingaleBounds
public import Papers.arxiv_2512_08138.MirrorMaps
public import Papers.arxiv_2512_08138.StrategicRobustness

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# High-Probability Local Convergence of FTRL under SFO Feedback (`arXiv:2512.08138v1`)

Formalization under standard Lean axioms of Follow-the-Regularized-Leader (`FTRL`) dynamics with
stochastic first-order oracle (`SFO`) feedback, conditional sub-Gaussian martingale difference
noise and its fourth-moment bound, deterministic dual-sublevel and primal-neighborhood trapping and
convergence engines, norm-valued Borel–Cantelli martingale concentration, and high-probability
local convergence toward strategically robust equilibria from Sections 2.2 and 4.1 and
Appendix C.2 of Kyriakos Lotidis, Panayotis Mertikopoulos, Nicholas Bambos, and Jose Blanchet,
*Robust equilibria in continuous games: From strategic to dynamic robustness*
(`arXiv:2512.08138v1`). While `Appendix/App-Dynamic.tex:354` initializes the dual iterate `y₀` in
a dual sublevel `{y | ∀ z ∈ D, ⟪y, z⟫ < -M₀}`, `Body/Dynamic.tex:54-64` states initialization in
a primal neighborhood of `x*` inside `proxDom G.feasibleSet R`; this module establishes both the
dual-sublevel formulation (`tendsto_sfoPlay_high_prob`) and the exact primal-neighborhood
formulation (`tendsto_sfoPlay_high_prob_nhdsWithin_proxDom`) unconditionally.

## Main declarations

- **SFO feedback and FTRL dynamics**:
  `Papers.«arxiv-2512.08138».sfoSignal`, `sfoDual`, `sfoPlay`, `sfoDual_eq_add_sum`,
  `sfoDual_add`, `stronglyAdapted_sfoDual`, `stronglyAdapted_sfoPlay`,
  `condExp_sfoSignal_sfoPlay`.
- **Conditional sub-Gaussian noise & fourth-moment bridge**:
  `Papers.«arxiv-2512.08138».IsCondSubGaussianNoise`,
  `IsCondSubGaussianNoise.hasSubgaussianMGF_inner`,
  `IsCondSubGaussianNoise.integrable_norm_rpow_four`,
  `IsCondSubGaussianNoise.integral_norm_rpow_four_le`.
- **Deterministic dual-sublevel & primal-neighborhood trapping engines**:
  `Papers.«arxiv-2512.08138».exists_robust_cone_cover_and_sublevel`,
  `dual_sublevel_trapping_of_drift`, `tendsto_mirrorMap_of_dual_sublevel_drift`,
  `tendsto_mirrorMap_of_abs_dual_sublevel_drift`, `exists_robust_cone_cover_and_primal_ball`,
  `tendsto_mirrorMap_of_primal_ball_drift`.
- **Rescaled BDG concentration, Borel–Cantelli, and high-probability SFO convergence**:
  `Papers.«arxiv-2512.08138».prob_forall_inner_rescaled_martingale_le_ge`,
  `prob_forall_norm_rescaled_martingale_le_ge_of_rpow_bound`,
  `prob_forall_norm_rescaled_martingale_le_ge`,
  `ae_eventually_norm_rescaled_martingale_le_of_rpow_bound`,
  `ae_eventually_norm_rescaled_martingale_le`, `ae_tendsto_inv_smul_sum_eq_zero_of_rpow_bound`,
  `ae_tendsto_inv_smul_sum_eq_zero`, `tendsto_sfoPlay_high_prob_of_moment_bound`,
  `tendsto_sfoPlay_high_prob`, `tendsto_sfoPlay_high_prob_nhdsWithin_proxDom_of_moment_bound`,
  `tendsto_sfoPlay_high_prob_nhdsWithin_proxDom`.

## Source correspondence

- `\eqref{eq:FTRL}`, `\eqref{eq:SFO}` (`Body/Prelims.tex:86-90, 176-184`):
  `sfoSignal`, `sfoDual`, `sfoPlay`, `condExp_sfoSignal_sfoPlay`, `IsCondSubGaussianNoise`.
- `thm:sfo` (`Body/Dynamic.tex:54-64`, `Appendix/App-Dynamic.tex:307-373`):
  `exists_robust_cone_cover_and_sublevel`, `tendsto_mirrorMap_of_dual_sublevel_drift`,
  `exists_robust_cone_cover_and_primal_ball`, `tendsto_mirrorMap_of_primal_ball_drift`,
  `prob_forall_inner_rescaled_martingale_le_ge`, `tendsto_sfoPlay_high_prob_of_moment_bound`,
  `tendsto_sfoPlay_high_prob`, `tendsto_sfoPlay_high_prob_nhdsWithin_proxDom_of_moment_bound`,
  `tendsto_sfoPlay_high_prob_nhdsWithin_proxDom`.
-/

public section

namespace Papers.arxiv_2512_08138

open Filter Finset MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal Topology InnerProductSpace

/-! ### Section 1: SFO Feedback Model and Constant-Step-Size FTRL Dynamics -/

section SfoDynamics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ} {E : Fin N → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]

/-- Stochastic first-order oracle (`SFO`) payoff-gradient signal `G.payField x + U k ω` at action
profile `x`, round `k`, and sample `ω`. -/
noncomputable def sfoSignal (G : ContinuousGame N E) (U : ℕ → Ω → PiLp 2 E) (x : PiLp 2 E)
    (k : ℕ) (ω : Ω) : PiLp 2 E :=
  G.payField x + U k ω

/-- Definitional unfolding of `sfoSignal`. -/
theorem sfoSignal_def (G : ContinuousGame N E) (U : ℕ → Ω → PiLp 2 E) (x : PiLp 2 E) (k : ℕ)
    (ω : Ω) : sfoSignal G U x k ω = G.payField x + U k ω := by rfl

@[simp, grind =]
theorem sfoSignal_apply (G : ContinuousGame N E) (U : ℕ → Ω → PiLp 2 E) (x : PiLp 2 E) (k : ℕ)
    (ω : Ω) (i : Fin N) : sfoSignal G U x k ω i = G.payFieldCoord i x + U k ω i := by
  rw [sfoSignal_def, PiLp.add_apply, G.payField_apply]

/-- Constant-step-size `FTRL` dual process `y_{n+1} = y_n + γ • (G.payField (Q y_n) + U_n)` under
`SFO` feedback starting from initial dual vector `y₀`. -/
noncomputable def sfoDual (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (γ : ℝ) (U : ℕ → Ω → PiLp 2 E)
    (y₀ : PiLp 2 E) : ℕ → Ω → PiLp 2 E
  | 0 => fun _ ↦ y₀
  | n + 1 => fun ω ↦
      sfoDual G R γ U y₀ n ω + γ • sfoSignal G U (R.mirrorMap (sfoDual G R γ U y₀ n ω)) n ω

/-- Definitional characterization of `sfoDual` at `0` and `n + 1`. -/
theorem sfoDual_def (G : ContinuousGame N E) (R : Regularizer (PiLp 2 E) G.feasibleSet) (γ : ℝ)
    (U : ℕ → Ω → PiLp 2 E) (y₀ : PiLp 2 E) :
    sfoDual G R γ U y₀ 0 = (fun _ ↦ y₀) ∧
      ∀ n ω, sfoDual G R γ U y₀ (n + 1) ω =
        sfoDual G R γ U y₀ n ω + γ • sfoSignal G U (R.mirrorMap (sfoDual G R γ U y₀ n ω)) n ω :=
  ⟨rfl, fun _ _ ↦ rfl⟩

@[simp, grind =]
theorem sfoDual_zero (G : ContinuousGame N E) (R : Regularizer (PiLp 2 E) G.feasibleSet) (γ : ℝ)
    (U : ℕ → Ω → PiLp 2 E) (y₀ : PiLp 2 E) (ω : Ω) :
    sfoDual G R γ U y₀ 0 ω = y₀ := by rfl

@[simp, grind =]
theorem sfoDual_succ (G : ContinuousGame N E) (R : Regularizer (PiLp 2 E) G.feasibleSet) (γ : ℝ)
    (U : ℕ → Ω → PiLp 2 E) (y₀ : PiLp 2 E) (n : ℕ) (ω : Ω) :
    sfoDual G R γ U y₀ (n + 1) ω =
      sfoDual G R γ U y₀ n ω + γ • (G.payField (R.mirrorMap (sfoDual G R γ U y₀ n ω)) + U n ω) := by
  rfl

/-- Constant-step-size `FTRL` primal action trajectory `x_n = Q(y_n)` under `SFO` feedback. -/
noncomputable def sfoPlay (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (γ : ℝ) (U : ℕ → Ω → PiLp 2 E)
    (y₀ : PiLp 2 E) (n : ℕ) (ω : Ω) : PiLp 2 E :=
  R.mirrorMap (sfoDual G R γ U y₀ n ω)

/-- Definitional unfolding of `sfoPlay`. -/
theorem sfoPlay_def (G : ContinuousGame N E) (R : Regularizer (PiLp 2 E) G.feasibleSet) (γ : ℝ)
    (U : ℕ → Ω → PiLp 2 E) (y₀ : PiLp 2 E) (n : ℕ) (ω : Ω) :
    sfoPlay G R γ U y₀ n ω = R.mirrorMap (sfoDual G R γ U y₀ n ω) := by rfl

@[simp]
theorem sfoPlay_zero (G : ContinuousGame N E) (R : Regularizer (PiLp 2 E) G.feasibleSet) (γ : ℝ)
    (U : ℕ → Ω → PiLp 2 E) (y₀ : PiLp 2 E) (ω : Ω) :
    sfoPlay G R γ U y₀ 0 ω = R.mirrorMap y₀ := by rfl

/-- Every `sfoPlay` iterate belongs to `G.feasibleSet`. -/
theorem sfoPlay_mem_feasibleSet (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (γ : ℝ) (U : ℕ → Ω → PiLp 2 E)
    (y₀ : PiLp 2 E) (n : ℕ) (ω : Ω) :
    sfoPlay G R γ U y₀ n ω ∈ G.feasibleSet :=
  R.mirrorMap_mem _

/-- Every `sfoPlay` iterate belongs to `proxDom G.feasibleSet R`. -/
theorem sfoPlay_mem_proxDom (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (γ : ℝ) (U : ℕ → Ω → PiLp 2 E)
    (y₀ : PiLp 2 E) (n : ℕ) (ω : Ω) :
    sfoPlay G R γ U y₀ n ω ∈ proxDom G.feasibleSet R := by
  rw [← R.range_mirrorMap_eq_proxDom]
  exact ⟨sfoDual G R γ U y₀ n ω, rfl⟩

/-- Telescoping decomposition of `sfoDual` into initial dual state, cumulative payoff gradients,
and cumulative noise. -/
theorem sfoDual_eq_add_sum (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (γ : ℝ) (U : ℕ → Ω → PiLp 2 E)
    (y₀ : PiLp 2 E) (n : ℕ) (ω : Ω) :
    sfoDual G R γ U y₀ n ω =
      y₀ + γ • ∑ k ∈ Finset.range n, G.payField (sfoPlay G R γ U y₀ k ω) +
        γ • ∑ k ∈ Finset.range n, U k ω := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [sfoDual_succ, ← sfoPlay_def, ih, Finset.sum_range_succ, Finset.sum_range_succ,
        smul_add, smul_add, smul_add]
      abel

/-- Time-shift semigroup property of `sfoDual`: running `T + m` steps from `y₀` equals running
`m` steps with shifted noise `fun k ↦ U (T + k)` from `sfoDual G R γ U y₀ T ω`. -/
theorem sfoDual_add (G : ContinuousGame N E) (R : Regularizer (PiLp 2 E) G.feasibleSet) (γ : ℝ)
    (U : ℕ → Ω → PiLp 2 E) (y₀ : PiLp 2 E) (T m : ℕ) (ω : Ω) :
    sfoDual G R γ U y₀ (T + m) ω =
      sfoDual G R γ (fun k ↦ U (T + k)) (sfoDual G R γ U y₀ T ω) m ω := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.add_succ, sfoDual_succ, sfoDual_succ, ih]

/-- Time-shift semigroup property of `sfoPlay`. -/
theorem sfoPlay_add (G : ContinuousGame N E) (R : Regularizer (PiLp 2 E) G.feasibleSet) (γ : ℝ)
    (U : ℕ → Ω → PiLp 2 E) (y₀ : PiLp 2 E) (T m : ℕ) (ω : Ω) :
    sfoPlay G R γ U y₀ (T + m) ω =
      sfoPlay G R γ (fun k ↦ U (T + k)) (sfoDual G R γ U y₀ T ω) m ω := by
  rw [sfoPlay_def, sfoPlay_def, sfoDual_add]

/-- Adaptedness of `sfoDual` to a filtration `ℱ` when each `U k` is `ℱ (k + 1)`-strongly
measurable. -/
theorem stronglyAdapted_sfoDual {ℱ : Filtration ℕ mΩ} (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (γ : ℝ) {U : ℕ → Ω → PiLp 2 E}
    (hU : ∀ k, StronglyMeasurable[ℱ (k + 1)] (U k)) (y₀ : PiLp 2 E) :
    StronglyAdapted ℱ (sfoDual G R γ U y₀) := by
  intro n
  induction n with
  | zero => exact stronglyMeasurable_const
  | succ n ih =>
      have ih' : StronglyMeasurable[ℱ (n + 1)] (sfoDual G R γ U y₀ n) :=
        ih.mono (ℱ.mono (Nat.le_succ n))
      have hpf : StronglyMeasurable[ℱ (n + 1)]
          (fun ω ↦ G.payField (R.mirrorMap (sfoDual G R γ U y₀ n ω))) :=
        (G.continuous_payField.comp R.continuous_mirrorMap).comp_stronglyMeasurable ih'
      exact ih'.add ((hpf.add (hU n)).const_smul γ)

/-- Adaptedness of `sfoPlay` to a filtration `ℱ` when each `U k` is `ℱ (k + 1)`-strongly
measurable. -/
theorem stronglyAdapted_sfoPlay {ℱ : Filtration ℕ mΩ} (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (γ : ℝ) {U : ℕ → Ω → PiLp 2 E}
    (hU : ∀ k, StronglyMeasurable[ℱ (k + 1)] (U k)) (y₀ : PiLp 2 E) :
    StronglyAdapted ℱ (sfoPlay G R γ U y₀) := fun n ↦
  R.continuous_mirrorMap.comp_stronglyMeasurable (stronglyAdapted_sfoDual G R γ hU y₀ n)

/-- Conditional unbiasedness of the `SFO` signal along `sfoPlay`:
`P[fun ω ↦ sfoSignal G U (sfoPlay G R γ U y₀ k ω) k ω | ℱ k] =ᵐ[P] G.payField ∘ sfoPlay ... k`. -/
theorem condExp_sfoSignal_sfoPlay {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    (G : ContinuousGame N E) (R : Regularizer (PiLp 2 E) G.feasibleSet) (γ : ℝ)
    {U : ℕ → Ω → PiLp 2 E} (hU_sm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (U j))
    (hU_int : ∀ j, Integrable (U j) P) (hU_ce : ∀ j, P[U j | ℱ j] =ᵐ[P] 0)
    (y₀ : PiLp 2 E) (k : ℕ) :
    P[fun ω ↦ sfoSignal G U (sfoPlay G R γ U y₀ k ω) k ω | ℱ k] =ᵐ[P]
      fun ω ↦ G.payField (sfoPlay G R γ U y₀ k ω) := by
  have : CompleteSpace (PiLp 2 E) := FiniteDimensional.completeSpace ℝ (PiLp 2 E)
  let V : Ω → PiLp 2 E := fun ω ↦ G.payField (sfoPlay G R γ U y₀ k ω)
  have hV_sm : StronglyMeasurable[ℱ k] V :=
    G.continuous_payField.comp_stronglyMeasurable (stronglyAdapted_sfoPlay G R γ hU_sm y₀ k)
  obtain ⟨C, hC⟩ :=
    (G.isCompact_feasibleSet.image G.continuous_payField).isBounded.exists_norm_le
  have hV_int : Integrable V P := Integrable.of_bound (hV_sm.mono (ℱ.le k)).aestronglyMeasurable C
    (.of_forall fun ω ↦
      hC (V ω) ⟨sfoPlay G R γ U y₀ k ω, sfoPlay_mem_feasibleSet G R γ U y₀ k ω, rfl⟩)
  have hadd := condExp_add hV_int (hU_int k) (ℱ k)
  have hpull : P[V | ℱ k] = V := condExp_of_stronglyMeasurable (ℱ.le k) hV_sm hV_int
  filter_upwards [hadd, hU_ce k] with ω h1 h2
  change (P[V + U k | ℱ k]) ω = V ω
  rw [h1, hpull, Pi.add_apply, h2, Pi.zero_apply, add_zero]

end SfoDynamics

/-! ### Section 2: Conditional Sub-Gaussian Noise and Fourth-Moment Bound -/

section CondSubGaussian

/-- Conditional `σ`-sub-Gaussian martingale difference sequence in a real inner product space `F`:
each `U k` is `ℱ (k + 1)`-strongly measurable, conditionally centered (`P[U k | ℱ k] =ᵐ[P] 0`),
exponentially integrable along every direction `v : F`, and satisfies the conditional MGF bound
`P[fun ω ↦ Real.exp ⟪v, U k ω⟫_ℝ | ℱ k] ≤ᵐ[P] fun _ ↦ Real.exp (σ ^ 2 * ‖v‖ ^ 2 / 2)`. -/
structure IsCondSubGaussianNoise {Ω F : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (σ : ℝ) (U : ℕ → Ω → F) (ℱ : Filtration ℕ mΩ)
    (P : Measure Ω) : Prop where
  /-- Nonnegativity of the sub-Gaussian scale parameter `σ`. -/
  σ_nonneg : 0 ≤ σ
  /-- Adaptedness of `U k` to `ℱ (k + 1)`. -/
  stronglyMeasurable_succ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (U k)
  /-- Conditional zero-mean property given `ℱ k`. -/
  condExp_eq_zero : ∀ k, P[U k | ℱ k] =ᵐ[P] 0
  /-- Exponential integrability of all directional projections `⟪v, U k ω⟫_ℝ`. -/
  integrable_exp_inner : ∀ k (v : F), Integrable (fun ω ↦ Real.exp ⟪v, U k ω⟫_ℝ) P
  /-- Conditional moment-generating function bound along every direction `v : F`. -/
  condExp_exp_inner_le : ∀ k (v : F),
    P[fun ω ↦ Real.exp ⟪v, U k ω⟫_ℝ | ℱ k] ≤ᵐ[P] fun _ ↦ Real.exp (σ ^ 2 * ‖v‖ ^ 2 / 2)

/-- Definitional characterization of `IsCondSubGaussianNoise`. -/
theorem isCondSubGaussianNoise_def {Ω F : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (σ : ℝ) (U : ℕ → Ω → F) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) :
    IsCondSubGaussianNoise σ U ℱ P ↔
      0 ≤ σ ∧ (∀ k, StronglyMeasurable[ℱ (k + 1)] (U k)) ∧ (∀ k, P[U k | ℱ k] =ᵐ[P] 0) ∧
        (∀ k (v : F), Integrable (fun ω ↦ Real.exp ⟪v, U k ω⟫_ℝ) P) ∧
        ∀ k (v : F), P[fun ω ↦ Real.exp ⟪v, U k ω⟫_ℝ | ℱ k] ≤ᵐ[P]
          fun _ ↦ Real.exp (σ ^ 2 * ‖v‖ ^ 2 / 2) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Identically zero noise is conditionally `σ`-sub-Gaussian for every `0 ≤ σ`. -/
theorem isCondSubGaussianNoise_zero {Ω F : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {σ : ℝ} (hσ : 0 ≤ σ) (ℱ : Filtration ℕ mΩ)
    (P : Measure Ω) [IsFiniteMeasure P] :
    IsCondSubGaussianNoise σ (fun _ _ ↦ (0 : F)) ℱ P where
  σ_nonneg := hσ
  stronglyMeasurable_succ _ := stronglyMeasurable_const
  condExp_eq_zero _ := EventuallyEq.of_eq condExp_zero
  integrable_exp_inner _ _ := by simp
  condExp_exp_inner_le k v := by
    simp only [inner_zero_right, Real.exp_zero]
    have hce : P[fun _ : Ω ↦ (1 : ℝ) | ℱ k] = fun _ ↦ (1 : ℝ) :=
      condExp_const (ℱ.le k) (1 : ℝ)
    rw [hce]
    exact .of_forall fun _ ↦ Real.one_le_exp (by positivity)

/-- Every directional projection `ω ↦ ⟪v, U k ω⟫_ℝ` of a conditionally `σ`-sub-Gaussian sequence on
a probability space has a `(σ ^ 2 * ‖v‖ ^ 2)`-sub-Gaussian MGF. -/
theorem IsCondSubGaussianNoise.hasSubgaussianMGF_inner {Ω F : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {σ : ℝ} {U : ℕ → Ω → F}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : IsCondSubGaussianNoise σ U ℱ P) (k : ℕ) (v : F) :
    HasSubgaussianMGF (fun ω ↦ ⟪v, U k ω⟫_ℝ) (Real.toNNReal (σ ^ 2 * ‖v‖ ^ 2)) P where
  integrable_exp_mul t := by
    simpa only [inner_smul_left, starRingEnd_apply, star_trivial] using
      hU.integrable_exp_inner k (t • v)
  mgf_le t := by
    rw [mgf]
    have heq : (fun ω ↦ Real.exp (t * ⟪v, U k ω⟫_ℝ)) = fun ω ↦ Real.exp ⟪t • v, U k ω⟫_ℝ := by
      ext ω; simp [inner_smul_left]
    rw [heq, ← integral_condExp (ℱ.le k)]
    refine (integral_mono_ae integrable_condExp (integrable_const _)
      (hU.condExp_exp_inner_le k (t • v))).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      Real.coe_toNNReal _ (by positivity)]
    congr 1; ring

private lemma pow_four_le_exp_add_exp_neg (z : ℝ) :
    z ^ 4 ≤ 256 * (Real.exp z + Real.exp (-z)) := by
  have h1 : |z| / 4 ≤ Real.exp (|z| / 4) := by
    linarith [Real.add_one_le_exp (|z| / 4)]
  have hpow : (|z| / 4) ^ 4 ≤ Real.exp (|z| / 4) ^ 4 :=
    pow_le_pow_left₀ (by positivity) h1 4
  have hexp4 : Real.exp (|z| / 4) ^ 4 = Real.exp |z| := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have habs : |z| ^ 4 = z ^ 4 := by
    calc |z| ^ 4 = (|z| ^ 2) ^ 2 := by ring
      _ = z ^ 4 := by rw [sq_abs]; ring
  have h256 : z ^ 4 ≤ 256 * Real.exp |z| := by
    rw [hexp4] at hpow
    have : (|z| / 4) ^ 4 = z ^ 4 / 256 := by rw [div_pow, habs]; norm_num
    linarith
  rcases le_or_gt 0 z with hz | hz
  · rw [abs_of_nonneg hz] at h256
    linarith [Real.exp_pos (-z)]
  · rw [abs_of_neg hz] at h256
    linarith [Real.exp_pos z]

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
  rw [Real.exp_neg] at h
  have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hmul :
      (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ * Real.exp (1 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hexp_pos.le
  rw [inv_mul_cancel₀ hexp_pos.ne'] at hmul
  linarith

private lemma abs_rpow_four_eq_pow (z : ℝ) : |z| ^ (4 : ℝ) = z ^ 4 := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc |z| ^ 4 = (|z| ^ 2) ^ 2 := by ring
    _ = z ^ 4 := by rw [sq_abs]; ring

private lemma norm_rpow_four_le_finrank_sum_inner {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (x : F) :
    ‖x‖ ^ (4 : ℝ) ≤ (Module.finrank ℝ F : ℝ) *
      ∑ i : Fin (Module.finrank ℝ F), ⟪stdOrthonormalBasis ℝ F i, x⟫_ℝ ^ 4 := by
  have hsq : ‖x‖ ^ 2 = ∑ i, ⟪stdOrthonormalBasis ℝ F i, x⟫_ℝ ^ 2 := by
    rw [← (stdOrthonormalBasis ℝ F).repr.norm_map x, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(stdOrthonormalBasis ℝ F).repr_apply_apply, Real.norm_eq_abs, sq_abs]
  have h4 : ‖x‖ ^ (4 : ℝ) = (‖x‖ ^ 2) ^ 2 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  rw [h4, hsq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin (Module.finrank ℝ F))) (fun _ ↦ (1 : ℝ))
    (fun i ↦ ⟪stdOrthonormalBasis ℝ F i, x⟫_ℝ ^ 2)
  simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    one_pow, mul_one] at hcs
  refine hcs.trans_eq ?_
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma IsCondSubGaussianNoise.integrable_inner_rpow_four {Ω F : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {σ : ℝ} {U : ℕ → Ω → F} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : IsCondSubGaussianNoise σ U ℱ P) (k : ℕ) (v : F) :
    Integrable (fun ω ↦ ⟪v, U k ω⟫_ℝ ^ 4) P := by
  have hm := ((hU.hasSubgaussianMGF_inner k v).memLp 4).integrable_norm_rpow
    (by norm_num : ((4 : ℝ≥0) : ℝ≥0∞) ≠ 0) (by norm_num)
  simpa only [ENNReal.coe_toReal, NNReal.coe_ofNat, Real.norm_eq_abs, abs_rpow_four_eq_pow] using hm

/-- Integrability of the fourth norm moment `ω ↦ ‖U k ω‖ ^ (4 : ℝ)` for conditional sub-Gaussian
noise in finite dimensions. -/
theorem IsCondSubGaussianNoise.integrable_norm_rpow_four {Ω F : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {σ : ℝ} {U : ℕ → Ω → F} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : IsCondSubGaussianNoise σ U ℱ P) (k : ℕ) :
    Integrable (fun ω ↦ ‖U k ω‖ ^ (4 : ℝ)) P := by
  let d := Module.finrank ℝ F
  have hsm : StronglyMeasurable (U k) := (hU.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))
  have hint_coord :
      ∀ i : Fin d, Integrable (fun ω ↦ ⟪stdOrthonormalBasis ℝ F i, U k ω⟫_ℝ ^ 4) P :=
    fun i ↦ hU.integrable_inner_rpow_four k (stdOrthonormalBasis ℝ F i)
  refine ((integrable_finsetSum Finset.univ fun i _ ↦ hint_coord i).const_mul (d : ℝ)).mono'
    ((continuous_norm.comp_stronglyMeasurable hsm).measurable.pow_const
      (4 : ℝ)).aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact norm_rpow_four_le_finrank_sum_inner (U k ω)

/-- Explicit fourth-moment bound `∫ ω, ‖U k ω‖ ^ 4 ∂P ≤ (6 * finrank F * σ) ^ 4` for conditional
`σ`-sub-Gaussian noise in a finite-dimensional real inner product space `F`. -/
theorem IsCondSubGaussianNoise.integral_norm_rpow_four_le {Ω F : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {σ : ℝ} {U : ℕ → Ω → F} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : IsCondSubGaussianNoise σ U ℱ P) (k : ℕ) :
    ∫ ω, ‖U k ω‖ ^ (4 : ℝ) ∂P ≤ (6 * (Module.finrank ℝ F : ℝ) * σ) ^ (4 : ℝ) := by
  let b := stdOrthonormalBasis ℝ F
  let d := Module.finrank ℝ F
  have h4_rhs : (6 * (d : ℝ) * σ) ^ (4 : ℝ) = (6 * (d : ℝ) * σ) ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h4_rhs]
  rcases eq_or_lt_of_le hU.σ_nonneg with rfl | hσ_pos
  · have hae_coord : ∀ i : Fin d, ∀ᵐ ω ∂P, ⟪b i, U k ω⟫_ℝ = 0 := fun i ↦ by
      have h0 : HasSubgaussianMGF (fun ω ↦ ⟪b i, U k ω⟫_ℝ) 0 P := by
        simpa using hU.hasSubgaussianMGF_inner k (b i)
      exact h0.ae_eq_zero_of_hasSubgaussianMGF_zero
    have hae_norm : (fun ω ↦ ‖U k ω‖ ^ (4 : ℝ)) =ᵐ[P] 0 := by
      filter_upwards [ae_all_iff.mpr hae_coord] with ω hω
      have hle := norm_rpow_four_le_finrank_sum_inner (U k ω)
      have hsum0 : ∑ i : Fin d, ⟪b i, U k ω⟫_ℝ ^ 4 = 0 := by simp [hω]
      rw [hsum0, mul_zero] at hle
      exact le_antisymm hle (Real.rpow_nonneg (norm_nonneg _) _)
    rw [integral_congr_ae hae_norm]
    simp
  · have hcoord_bd : ∀ i : Fin d, ∫ ω, ⟪b i, U k ω⟫_ℝ ^ 4 ∂P ≤ 512 * Real.exp (1 / 2) * σ ^ 4 := by
      intro i
      have hnorm_bi : ‖b i‖ = 1 := b.orthonormal.1 i
      have hmgf_pos : ∫ ω, Real.exp (σ⁻¹ * ⟪b i, U k ω⟫_ℝ) ∂P ≤ Real.exp (1 / 2) := by
        refine ((hU.hasSubgaussianMGF_inner k (b i)).mgf_le σ⁻¹).trans_eq ?_
        rw [Real.coe_toNNReal _ (by positivity), hnorm_bi, one_pow, mul_one]
        congr 1; field_simp [hσ_pos.ne']
      have hmgf_neg : ∫ ω, Real.exp (-σ⁻¹ * ⟪b i, U k ω⟫_ℝ) ∂P ≤ Real.exp (1 / 2) := by
        refine ((hU.hasSubgaussianMGF_inner k (b i)).mgf_le (-σ⁻¹)).trans_eq ?_
        rw [Real.coe_toNNReal _ (by positivity), hnorm_bi, one_pow, mul_one]
        congr 1; field_simp [hσ_pos.ne']
      have hint_p := (hU.hasSubgaussianMGF_inner k (b i)).integrable_exp_mul σ⁻¹
      have hint_m := (hU.hasSubgaussianMGF_inner k (b i)).integrable_exp_mul (-σ⁻¹)
      have hdom : ∀ ω, ⟪b i, U k ω⟫_ℝ ^ 4 ≤
          256 * σ ^ 4 * (Real.exp (σ⁻¹ * ⟪b i, U k ω⟫_ℝ) + Real.exp (-σ⁻¹ * ⟪b i, U k ω⟫_ℝ)) := by
        intro ω
        have h := pow_four_le_exp_add_exp_neg (σ⁻¹ * ⟪b i, U k ω⟫_ℝ)
        have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ σ ^ 4)
        have hlhs : σ ^ 4 * (σ⁻¹ * ⟪b i, U k ω⟫_ℝ) ^ 4 = ⟪b i, U k ω⟫_ℝ ^ 4 := by
          field_simp [hσ_pos.ne']
        rw [hlhs, show -(σ⁻¹ * ⟪b i, U k ω⟫_ℝ) = -σ⁻¹ * ⟪b i, U k ω⟫_ℝ by ring] at hmul
        linarith
      calc ∫ ω, ⟪b i, U k ω⟫_ℝ ^ 4 ∂P
          ≤ ∫ ω, 256 * σ ^ 4 * (Real.exp (σ⁻¹ * ⟪b i, U k ω⟫_ℝ) +
              Real.exp (-σ⁻¹ * ⟪b i, U k ω⟫_ℝ)) ∂P :=
            integral_mono (hU.integrable_inner_rpow_four k (b i))
              ((hint_p.add hint_m).const_mul (256 * σ ^ 4)) hdom
        _ = 256 * σ ^ 4 * (∫ ω, Real.exp (σ⁻¹ * ⟪b i, U k ω⟫_ℝ) ∂P +
              ∫ ω, Real.exp (-σ⁻¹ * ⟪b i, U k ω⟫_ℝ) ∂P) := by
            rw [integral_const_mul, integral_add hint_p hint_m]
        _ ≤ 256 * σ ^ 4 * (Real.exp (1 / 2) + Real.exp (1 / 2)) :=
            mul_le_mul_of_nonneg_left (add_le_add hmgf_pos hmgf_neg) (by positivity)
        _ = 512 * Real.exp (1 / 2) * σ ^ 4 := by ring
    have hsum_int : Integrable (fun ω ↦ (d : ℝ) * ∑ i : Fin d, ⟪b i, U k ω⟫_ℝ ^ 4) P :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hU.integrable_inner_rpow_four k (b i)).const_mul
        (d : ℝ)
    refine (integral_mono (hU.integrable_norm_rpow_four k) hsum_int fun ω ↦
      norm_rpow_four_le_finrank_sum_inner (U k ω)).trans ?_
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
      hU.integrable_inner_rpow_four k (b i)]
    have hsum_le : ∑ i : Fin d, ∫ ω, ⟪b i, U k ω⟫_ℝ ^ 4 ∂P ≤
        (d : ℝ) * (512 * Real.exp (1 / 2) * σ ^ 4) := by
      refine (Finset.sum_le_sum fun i _ ↦ hcoord_bd i).trans_eq ?_
      simp [d, nsmul_eq_mul]
    by_cases hd0 : d = 0
    · simp [hd0]
    · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero hd0
      have hd_pow : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 4 := pow_le_pow_right₀ hd1 (by norm_num)
      have h1 : (d : ℝ) * ∑ i : Fin d, ∫ ω, ⟪b i, U k ω⟫_ℝ ^ 4 ∂P ≤
          512 * Real.exp (1 / 2) * (d : ℝ) ^ 2 * σ ^ 4 := by
        have hd_nn : (0 : ℝ) ≤ d := by positivity
        nlinarith
      have h1296 : 512 * Real.exp (1 / 2) ≤ 1296 := by linarith [exp_half_le_two]
      have h2 : 512 * Real.exp (1 / 2) * (d : ℝ) ^ 2 * σ ^ 4 ≤ 1296 * (d : ℝ) ^ 4 * σ ^ 4 := by
        gcongr
      calc (d : ℝ) * ∑ i : Fin d, ∫ ω, ⟪b i, U k ω⟫_ℝ ^ 4 ∂P
          ≤ 1296 * (d : ℝ) ^ 4 * σ ^ 4 := h1.trans h2
        _ = (6 * (d : ℝ) * σ) ^ 4 := by ring

end CondSubGaussian

/-! ### Section 3: Strategic-Robustness Cone Cover and Deterministic Dual-Sublevel Trapping -/

section DeterministicSublevelEngine

variable {N : ℕ} {E : Fin N → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]

/-- For a strategically robust equilibrium `xStar` of `G` and a regularizer `R`, there exist a
finite unit-vector conic cover `D` of `tangentCone G.feasibleSet xStar`, a primal radius `r > 0`, a
drift margin `c > 0`, and a dual sublevel threshold `M > 0` such that `⟪G.payField x, z⟫_ℝ ≤ -c`
whenever `‖xStar - x‖ < r` and `z ∈ D`, while `(∀ z ∈ D, ⟪y, z⟫_ℝ < -M)` forces
`‖xStar - R.mirrorMap y‖ < r`. -/
theorem exists_robust_cone_cover_and_sublevel (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) {xStar : PiLp 2 E}
    (hrob : G.IsStrategicallyRobust xStar) :
    ∃ (D : Finset (PiLp 2 E)) (r c M : ℝ),
      0 < r ∧ 0 < c ∧ 0 < M ∧
      (∀ z ∈ D, ‖z‖ = 1) ∧
      tangentCone G.feasibleSet xStar ⊆
        (PointedCone.hull ℝ (D : Set (PiLp 2 E)) : Set (PiLp 2 E)) ∧
      (∀ x : PiLp 2 E, ‖xStar - x‖ < r → ∀ z ∈ D, ⟪G.payField x, z⟫_ℝ ≤ -c) ∧
      (∀ y : PiLp 2 E, (∀ z ∈ D, ⟪y, z⟫_ℝ < -M) → ‖xStar - R.mirrorMap y‖ < r) := by
  have hxStar : xStar ∈ G.feasibleSet := hrob.mem_feasibleSet
  obtain ⟨D, hD_unit, hD_cone, hD_neg⟩ :=
    exists_finset_unit_tangentCone_subset_hull_and_neg_inner G hrob
  have hD_boul : Optimization.bouligandTangentCone G.feasibleSet xStar ⊆
      (PointedCone.hull ℝ (D : Set (PiLp 2 E)) : Set (PiLp 2 E)) := by
    rwa [← tangentCone_eq_bouligandTangentCone G.convex_feasibleSet hxStar]
  by_cases hD : D.Nonempty
  · let c₀ : ℝ := -D.sup' hD (fun z ↦ ⟪G.payField xStar, z⟫_ℝ)
    have hc₀_pos : 0 < c₀ := by
      dsimp only [c₀]; rw [neg_pos, Finset.sup'_lt_iff]; exact hD_neg
    let c : ℝ := c₀ / 2
    have hc_pos : 0 < c := half_pos hc₀_pos
    obtain ⟨r, hr_pos, hball⟩ :=
      Metric.continuousAt_iff.mp G.continuous_payField.continuousAt c hc_pos
    obtain ⟨M, hM_pos, hsublevel⟩ :=
      R.exists_sublevel_norm_mirrorMap_sub_lt hxStar hD_unit hD_boul hr_pos
    refine ⟨D, r, c, M, hr_pos, hc_pos, hM_pos, hD_unit, hD_cone, fun x hx z hz ↦ ?_, hsublevel⟩
    have hpf_lt : ‖G.payField x - G.payField xStar‖ < c := by
      simpa [dist_eq_norm] using hball (by rwa [dist_eq_norm, norm_sub_rev])
    have hz_le : ⟪G.payField xStar, z⟫_ℝ ≤ -c₀ := by
      have := Finset.le_sup' (fun w ↦ ⟪G.payField xStar, w⟫_ℝ) hz; dsimp only [c₀]; linarith
    have hdiff_le : ⟪G.payField x - G.payField xStar, z⟫_ℝ ≤ c :=
      (real_inner_le_norm _ _).trans (by rw [hD_unit z hz, mul_one]; exact hpf_lt.le)
    have hsplit :
        ⟪G.payField x, z⟫_ℝ = ⟪G.payField xStar, z⟫_ℝ + ⟪G.payField x - G.payField xStar, z⟫_ℝ := by
      rw [inner_sub_left]; ring
    dsimp only [c] at hdiff_le ⊢; linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hD; subst hD
    obtain ⟨M, hM_pos, hsublevel⟩ :=
      R.exists_sublevel_norm_mirrorMap_sub_lt hxStar hD_unit hD_boul zero_lt_one
    exact ⟨∅, 1, 1, M, zero_lt_one, zero_lt_one, hM_pos, hD_unit, hD_cone, by simp, hsublevel⟩

private lemma dual_telescoping_sum {F : Type*} [AddCommGroup F] [Module ℝ F]
    {y : ℕ → F} {v err : ℕ → F} {γ : ℝ}
    (hy_step : ∀ n, y (n + 1) = y n + γ • (v n + err n)) (n : ℕ) :
    y n = y 0 + γ • ∑ k ∈ Finset.range n, v k + γ • ∑ k ∈ Finset.range n, err k := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [hy_step n, ih, Finset.sum_range_succ, Finset.sum_range_succ, smul_add, smul_add, smul_add]
      abel

private lemma drift_step_lt_neg_M {M c t μ : ℝ} (hc : 0 < c) (ht : 0 < t) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) : -M - c - c * t + c * t ^ μ < -M := by
  rcases lt_or_ge t 1 with ht1 | ht1
  · have hrpow : t ^ μ < 1 := Real.rpow_lt_one ht.le ht1 hμ0
    nlinarith
  · have hrpow : t ^ μ ≤ t := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht1 hμ1.le
    nlinarith

private lemma eventually_le_linear_drift_of_sublinear_drift {A a b γ μ : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hγ : 0 < γ) (hμ1 : μ < 1) {f : ℕ → ℝ}
    (hf : ∀ n : ℕ, 0 < n → f n ≤ A - a * (γ * (n : ℝ)) + b * (γ * (n : ℝ)) ^ μ) :
    (∀ᶠ n : ℕ in Filter.atTop, f n ≤ -(a * γ / 4) * (n : ℝ)) ∧
      Filter.Tendsto f Filter.atTop Filter.atBot := by
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ1
  let R₀ : ℝ := max 1 ((4 * b / a) ^ ((1 - μ)⁻¹))
  obtain ⟨K, hK⟩ := exists_nat_gt (max 1 (max (R₀ / γ) (A / ((a / 2) * γ))))
  have hev : ∀ᶠ n : ℕ in Filter.atTop, f n ≤ -(a * γ / 4) * (n : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨K, fun n hn ↦ ?_⟩
    have hmax_lt : max 1 (max (R₀ / γ) (A / ((a / 2) * γ))) < (n : ℝ) :=
      hK.trans_le (Nat.cast_le.mpr hn)
    have hn1 : (1 : ℝ) < n := (le_max_left _ _).trans_lt hmax_lt
    have hn_pos : 0 < n := by exact_mod_cast (zero_lt_one.trans hn1)
    let t : ℝ := γ * (n : ℝ)
    have ht_pos : 0 < t := mul_pos hγ (zero_lt_one.trans hn1)
    have ht_ge_R₀ : R₀ ≤ t :=
      ((div_lt_iff₀ hγ).mp
        ((le_trans (le_max_left _ _) (le_max_right _ _)).trans_lt hmax_lt)).le.trans_eq
        (mul_comm _ _)
    have hpow_le : 4 * b / a ≤ t / t ^ μ := by
      have hbase_pow : ((4 * b / a) ^ ((1 - μ)⁻¹)) ^ (1 - μ) = 4 * b / a := by
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ h1μ.ne', Real.rpow_one]
      have hmono := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans ht_ge_R₀) h1μ.le
      rwa [hbase_pow, Real.rpow_sub ht_pos, Real.rpow_one] at hmono
    have hb_le : b * t ^ μ ≤ (a / 4) * t := by
      have hmul := (le_div_iff₀ (Real.rpow_pos_of_pos ht_pos μ)).mp hpow_le
      have hmul' : 4 * b * t ^ μ ≤ a * t := by
        calc 4 * b * t ^ μ = a * (4 * b / a * t ^ μ) := by field_simp [ha.ne']
          _ ≤ a * t := mul_le_mul_of_nonneg_left hmul ha.le
      linarith
    have hA_le : A ≤ (a / 2) * t := by
      have hlt := (le_trans (le_max_right _ _) (le_max_right _ _)).trans_lt hmax_lt
      exact ((div_lt_iff₀ (by positivity : 0 < (a / 2) * γ)).mp hlt).le.trans_eq (by ring)
    have hfn := hf n hn_pos
    change f n ≤ -(a * γ / 4) * (n : ℝ)
    dsimp only [t] at hb_le hA_le; linarith
  refine ⟨hev, Filter.tendsto_atTop_atBot.mpr fun B ↦ ?_⟩
  let s : ℝ := a * γ / 4
  have hs : 0 < s := by positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (-B / s)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N₀ M, fun n hn ↦ ?_⟩
  have hfn := hN₀ n ((le_max_left _ _).trans hn)
  have hmul := (div_lt_iff₀ hs).mp (hM.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hn)))
  dsimp only [s] at hmul; linarith

/-- Deterministic dual-sublevel trapping and linear-drift bound for constant-step-size `FTRL` with
perturbed payoff gradients: if `y 0` starts inside `{y | ∀ z ∈ D, ⟪y, z⟫_ℝ < -M - c}` and the
cumulative perturbation along every `z ∈ D` is bounded above by `c * (γ * n) ^ μ` (`0 < μ < 1`),
then `y n` remains strictly below `-M` along `D` for all `n : ℕ` and satisfies the linear drift
bound `⟪y n, z⟫_ℝ ≤ -M - c - c * (γ * n) + c * (γ * n) ^ μ` for all `n ≥ 1`. -/
theorem dual_sublevel_trapping_of_drift (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) {xStar : PiLp 2 E}
    {D : Finset (PiLp 2 E)} {r c M γ μ : ℝ}
    (hc : 0 < c) (hγ : 0 < γ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hfield : ∀ x : PiLp 2 E, ‖xStar - x‖ < r → ∀ z ∈ D, ⟪G.payField x, z⟫_ℝ ≤ -c)
    (hsublevel : ∀ y : PiLp 2 E, (∀ z ∈ D, ⟪y, z⟫_ℝ < -M) → ‖xStar - R.mirrorMap y‖ < r)
    {y err : ℕ → PiLp 2 E}
    (hy0 : ∀ z ∈ D, ⟪y 0, z⟫_ℝ < -M - c)
    (hy_step : ∀ n, y (n + 1) = y n + γ • (G.payField (R.mirrorMap (y n)) + err n))
    (herr : ∀ z ∈ D, ∀ n : ℕ, 0 < n →
      ⟪γ • ∑ k ∈ Finset.range n, err k, z⟫_ℝ ≤ c * (γ * (n : ℝ)) ^ μ) :
    (∀ n : ℕ, ∀ z ∈ D, ⟪y n, z⟫_ℝ < -M) ∧
      (∀ z ∈ D, ∀ n : ℕ, 0 < n →
        ⟪y n, z⟫_ℝ ≤ -M - c - c * (γ * (n : ℝ)) + c * (γ * (n : ℝ)) ^ μ) := by
  have htrap_and_bd : ∀ n : ℕ, (∀ z ∈ D, ⟪y n, z⟫_ℝ < -M) ∧
      (0 < n → ∀ z ∈ D, ⟪y n, z⟫_ℝ ≤ -M - c - c * (γ * (n : ℝ)) + c * (γ * (n : ℝ)) ^ μ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        rcases eq_or_ne n 0 with rfl | hn0
        · exact ⟨fun z hz ↦ by linarith [hy0 z hz], fun hpos ↦ absurd hpos (lt_irrefl 0)⟩
        · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
          have hbd : ∀ z ∈ D,
              ⟪y n, z⟫_ℝ ≤ -M - c - c * (γ * (n : ℝ)) + c * (γ * (n : ℝ)) ^ μ := by
            intro z hz
            have htel := dual_telescoping_sum hy_step n
            have hinner_tel : ⟪y n, z⟫_ℝ = ⟪y 0, z⟫_ℝ +
                γ * ∑ k ∈ Finset.range n, ⟪G.payField (R.mirrorMap (y k)), z⟫_ℝ +
                ⟪γ • ∑ k ∈ Finset.range n, err k, z⟫_ℝ := by
              rw [htel, inner_add_left, inner_add_left, inner_smul_left, sum_inner]
              simp
            have hsum_pf :
                ∑ k ∈ Finset.range n, ⟪G.payField (R.mirrorMap (y k)), z⟫_ℝ ≤ -(n : ℝ) * c := by
              calc ∑ k ∈ Finset.range n, ⟪G.payField (R.mirrorMap (y k)), z⟫_ℝ
                  ≤ ∑ _k ∈ Finset.range n, (-c) := by
                    refine Finset.sum_le_sum fun k hk ↦ ?_
                    have hk_lt : k < n := Finset.mem_range.mp hk
                    exact hfield (R.mirrorMap (y k)) (hsublevel (y k) (ih k hk_lt).1) z hz
                _ = -(n : ℝ) * c := by simp [nsmul_eq_mul]
            have hmul_pf :
                γ * ∑ k ∈ Finset.range n, ⟪G.payField (R.mirrorMap (y k)), z⟫_ℝ ≤
                  -c * (γ * (n : ℝ)) := by
              nlinarith
            linarith [hy0 z hz, herr z hz n hn_pos]
          refine ⟨fun z hz ↦ ?_, fun _ ↦ hbd⟩
          have ht_pos : 0 < γ * (n : ℝ) := mul_pos hγ (Nat.cast_pos.mpr hn_pos)
          exact (hbd z hz).trans_lt (drift_step_lt_neg_M hc ht_pos hμ0 hμ1)
  exact ⟨fun n ↦ (htrap_and_bd n).1, fun z hz n hn ↦ (htrap_and_bd n).2 hn z hz⟩

/-- Deterministic `FTRL` primal convergence engine from dual sublevel drift: under the hypotheses
of `dual_sublevel_trapping_of_drift`, the primal sequence `n ↦ R.mirrorMap (y n)` converges to
`xStar`. -/
theorem tendsto_mirrorMap_of_dual_sublevel_drift (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) {xStar : PiLp 2 E} (hxStar : xStar ∈ G.feasibleSet)
    {D : Finset (PiLp 2 E)} (hD_unit : ∀ z ∈ D, ‖z‖ = 1)
    (hD_cone : tangentCone G.feasibleSet xStar ⊆
      (PointedCone.hull ℝ (D : Set (PiLp 2 E)) : Set (PiLp 2 E)))
    {r c M γ μ : ℝ} (hc : 0 < c) (hγ : 0 < γ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hfield : ∀ x : PiLp 2 E, ‖xStar - x‖ < r → ∀ z ∈ D, ⟪G.payField x, z⟫_ℝ ≤ -c)
    (hsublevel : ∀ y : PiLp 2 E, (∀ z ∈ D, ⟪y, z⟫_ℝ < -M) → ‖xStar - R.mirrorMap y‖ < r)
    {y err : ℕ → PiLp 2 E}
    (hy0 : ∀ z ∈ D, ⟪y 0, z⟫_ℝ < -M - c)
    (hy_step : ∀ n, y (n + 1) = y n + γ • (G.payField (R.mirrorMap (y n)) + err n))
    (herr : ∀ z ∈ D, ∀ n : ℕ, 0 < n →
      ⟪γ • ∑ k ∈ Finset.range n, err k, z⟫_ℝ ≤ c * (γ * (n : ℝ)) ^ μ) :
    Filter.Tendsto (fun n ↦ R.mirrorMap (y n)) Filter.atTop (𝓝 xStar) := by
  have hD_boul : Optimization.bouligandTangentCone G.feasibleSet xStar ⊆
      (PointedCone.hull ℝ (D : Set (PiLp 2 E)) : Set (PiLp 2 E)) := by
    rwa [← tangentCone_eq_bouligandTangentCone G.convex_feasibleSet hxStar]
  have hdr := (dual_sublevel_trapping_of_drift G R hc hγ hμ0 hμ1 hfield hsublevel hy0 hy_step
    herr).2
  exact R.tendsto_mirrorMap_of_tendsto_inner_atBot hxStar hD_unit hD_boul fun z hz ↦
    (eventually_le_linear_drift_of_sublinear_drift hc hc.le hγ hμ1 (hdr z hz)).2

/-- Absolute-value variant of `tendsto_mirrorMap_of_dual_sublevel_drift` assuming
`|⟪γ • ∑ k < n, err k, z⟫_ℝ| ≤ c * (γ * n) ^ μ` for all `z ∈ D` and `n ≥ 1`. -/
theorem tendsto_mirrorMap_of_abs_dual_sublevel_drift (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) {xStar : PiLp 2 E} (hxStar : xStar ∈ G.feasibleSet)
    {D : Finset (PiLp 2 E)} (hD_unit : ∀ z ∈ D, ‖z‖ = 1)
    (hD_cone : tangentCone G.feasibleSet xStar ⊆
      (PointedCone.hull ℝ (D : Set (PiLp 2 E)) : Set (PiLp 2 E)))
    {r c M γ μ : ℝ} (hc : 0 < c) (hγ : 0 < γ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hfield : ∀ x : PiLp 2 E, ‖xStar - x‖ < r → ∀ z ∈ D, ⟪G.payField x, z⟫_ℝ ≤ -c)
    (hsublevel : ∀ y : PiLp 2 E, (∀ z ∈ D, ⟪y, z⟫_ℝ < -M) → ‖xStar - R.mirrorMap y‖ < r)
    {y err : ℕ → PiLp 2 E}
    (hy0 : ∀ z ∈ D, ⟪y 0, z⟫_ℝ < -M - c)
    (hy_step : ∀ n, y (n + 1) = y n + γ • (G.payField (R.mirrorMap (y n)) + err n))
    (herr : ∀ z ∈ D, ∀ n : ℕ, 0 < n →
      |⟪γ • ∑ k ∈ Finset.range n, err k, z⟫_ℝ| ≤ c * (γ * (n : ℝ)) ^ μ) :
    Filter.Tendsto (fun n ↦ R.mirrorMap (y n)) Filter.atTop (𝓝 xStar) :=
  tendsto_mirrorMap_of_dual_sublevel_drift G R hxStar hD_unit hD_cone hc hγ hμ0 hμ1 hfield
    hsublevel hy0 hy_step fun z hz n hn ↦ (le_abs_self _).trans (herr z hz n hn)

/-- Primal-ball geometric margin and gradient bound at a strategically robust equilibrium `xStar`:
there exist a finite unit-vector cover `D` of `tangentCone G.feasibleSet xStar`, radius `r > 0`,
variational/directional margin `c > 0`, and field norm bound `B > 0` such that on `‖x - xStar‖ < r`,
both `⟪G.payField x, x' - xStar⟫_ℝ ≤ -c * ‖x' - xStar‖` (`x' ∈ G.feasibleSet`) and
`⟪G.payField x, z⟫_ℝ ≤ -c` (`z ∈ D`) hold, while `‖G.payField x‖ ≤ B` on `G.feasibleSet`. -/
theorem exists_robust_cone_cover_and_primal_ball (G : ContinuousGame N E) {xStar : PiLp 2 E}
    (hrob : G.IsStrategicallyRobust xStar) :
    ∃ (D : Finset (PiLp 2 E)) (r c B : ℝ),
      0 < r ∧ 0 < c ∧ 0 < B ∧
      (∀ z ∈ D, ‖z‖ = 1) ∧
      tangentCone G.feasibleSet xStar ⊆
        (PointedCone.hull ℝ (D : Set (PiLp 2 E)) : Set (PiLp 2 E)) ∧
      (∀ x : PiLp 2 E, ‖x - xStar‖ < r →
        ∀ x' ∈ G.feasibleSet, ⟪G.payField x, x' - xStar⟫_ℝ ≤ -c * ‖x' - xStar‖) ∧
      (∀ x : PiLp 2 E, ‖x - xStar‖ < r → ∀ z ∈ D, ⟪G.payField x, z⟫_ℝ ≤ -c) ∧
      (∀ x ∈ G.feasibleSet, ‖G.payField x‖ ≤ B) := by
  have hxStar : xStar ∈ G.feasibleSet := hrob.mem_feasibleSet
  obtain ⟨ρ, hρ_pos, hρ⟩ :=
    (G.isStrategicallyRobust_iff_bouligandTangentCone hxStar).mp hrob
  rw [← tangentCone_eq_bouligandTangentCone G.convex_feasibleSet hxStar] at hρ
  obtain ⟨D, hD_unit, hD_cone, hD_neg⟩ :=
    exists_finset_unit_tangentCone_subset_hull_and_neg_inner G hrob
  obtain ⟨M_bd, hM_bd⟩ := (G.isCompact_feasibleSet.image G.continuous_payField.norm).bddAbove
  let B : ℝ := max 1 M_bd
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left 1 M_bd)
  have hB_bd : ∀ x ∈ G.feasibleSet, ‖G.payField x‖ ≤ B := fun x hx ↦
    (hM_bd ⟨x, hx, rfl⟩).trans (le_max_right 1 M_bd)
  let c₀ : ℝ :=
    if hD : D.Nonempty then min ρ (-D.sup' hD (fun z ↦ ⟪G.payField xStar, z⟫_ℝ)) else ρ
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀]
    split_ifs with hD
    · refine lt_min hρ_pos ?_
      rw [neg_pos, Finset.sup'_lt_iff]
      exact hD_neg
    · exact hρ_pos
  have hc₀_le_ρ : c₀ ≤ ρ := by
    dsimp only [c₀]; split_ifs with hD; exacts [min_le_left _ _, le_rfl]
  have hc₀_D : ∀ z ∈ D, ⟪G.payField xStar, z⟫_ℝ ≤ -c₀ := fun z hz ↦ by
    have hD : D.Nonempty := ⟨z, hz⟩
    have hc₀_le : c₀ ≤ -D.sup' hD (fun w ↦ ⟪G.payField xStar, w⟫_ℝ) := by
      dsimp only [c₀]; rw [dite_eq_left hD]; exact min_le_right _ _
    have hsup : ⟪G.payField xStar, z⟫_ℝ ≤ D.sup' hD (fun w ↦ ⟪G.payField xStar, w⟫_ℝ) :=
      Finset.le_sup' (fun w ↦ ⟪G.payField xStar, w⟫_ℝ) hz
    linarith
  let c : ℝ := c₀ / 2
  have hc_pos : 0 < c := half_pos hc₀_pos
  obtain ⟨r, hr_pos, hball⟩ :=
    Metric.continuousAt_iff.mp G.continuous_payField.continuousAt c hc_pos
  refine ⟨D, r, c, B, hr_pos, hc_pos, hB_pos, hD_unit, hD_cone, ?_, ?_, hB_bd⟩
  · intro x hx x' hx'
    have hpf_lt : ‖G.payField x - G.payField xStar‖ < c := by
      simpa [dist_eq_norm] using hball (by simpa [dist_eq_norm] using hx)
    have hstar : ⟪G.payField xStar, x' - xStar⟫_ℝ ≤ -c₀ * ‖x' - xStar‖ :=
      (hρ (x' - xStar) (sub_mem_tangentCone hx')).trans
        (mul_le_mul_of_nonneg_right (neg_le_neg hc₀_le_ρ) (norm_nonneg _))
    have hdiff : ⟪G.payField x - G.payField xStar, x' - xStar⟫_ℝ ≤ c * ‖x' - xStar‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hpf_lt.le (norm_nonneg _))
    rw [show ⟪G.payField x, x' - xStar⟫_ℝ =
      ⟪G.payField xStar, x' - xStar⟫_ℝ + ⟪G.payField x - G.payField xStar, x' - xStar⟫_ℝ by
        rw [inner_sub_left]; ring]
    dsimp only [c] at hdiff ⊢; linarith
  · intro x hx z hz
    have hpf_lt : ‖G.payField x - G.payField xStar‖ < c := by
      simpa [dist_eq_norm] using hball (by simpa [dist_eq_norm] using hx)
    have hdiff : ⟪G.payField x - G.payField xStar, z⟫_ℝ ≤ c :=
      (real_inner_le_norm _ _).trans
        (by rw [hD_unit z hz, mul_one]; exact hpf_lt.le)
    have hsplit : ⟪G.payField x, z⟫_ℝ =
        ⟪G.payField xStar, z⟫_ℝ + ⟪G.payField x - G.payField xStar, z⟫_ℝ := by
      rw [inner_sub_left]; ring
    have hstar := hc₀_D z hz
    dsimp only [c] at hdiff ⊢; linarith

/-- Deterministic `FTRL` primal trapping, convergence, and linear dual drift from a primal ball
around `xStar`: if `‖R.mirrorMap (y 0) - xStar‖ < min (r / 4) (c * r / (8 * B))` and cumulative
perturbations satisfy `‖γ • ∑ k < n, err k‖ ≤ ε * (γ * n) ^ μ` with `0 < μ < 1` and
`0 ≤ ε ≤ min (R.modulus * (r / 4)) (c / 2)`, then `‖R.mirrorMap (y n) - xStar‖ < r / 2` for all
`n`, `R.mirrorMap (y n) → xStar`, and `y n` exhibits linear dual drift `-c₀ * n` along `D`. -/
theorem tendsto_mirrorMap_of_primal_ball_drift (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) {xStar : PiLp 2 E} (hxStar : xStar ∈ G.feasibleSet)
    {D : Finset (PiLp 2 E)} (hD_unit : ∀ z ∈ D, ‖z‖ = 1)
    (hD_cone : tangentCone G.feasibleSet xStar ⊆
      (PointedCone.hull ℝ (D : Set (PiLp 2 E)) : Set (PiLp 2 E)))
    {r c B γ μ ε : ℝ} (hr : 0 < r) (hc : 0 < c) (hB : 0 < B) (hγ : 0 < γ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hε0 : 0 ≤ ε)
    (hε_mod : ε ≤ R.modulus * (r / 4)) (hε_c : ε ≤ c / 2)
    (hfield_var : ∀ x : PiLp 2 E, ‖x - xStar‖ < r →
      ∀ x' ∈ G.feasibleSet, ⟪G.payField x, x' - xStar⟫_ℝ ≤ -c * ‖x' - xStar‖)
    (hfield_D : ∀ x : PiLp 2 E, ‖x - xStar‖ < r → ∀ z ∈ D, ⟪G.payField x, z⟫_ℝ ≤ -c)
    (hfield_bd : ∀ x ∈ G.feasibleSet, ‖G.payField x‖ ≤ B)
    {y err : ℕ → PiLp 2 E}
    (hy0 : ‖R.mirrorMap (y 0) - xStar‖ < min (r / 4) (c * r / (8 * B)))
    (hy_step : ∀ n, y (n + 1) = y n + γ • (G.payField (R.mirrorMap (y n)) + err n))
    (herr : ∀ n : ℕ, 0 < n → ‖γ • ∑ k ∈ Finset.range n, err k‖ ≤ ε * (γ * (n : ℝ)) ^ μ) :
    (∀ n : ℕ, ‖R.mirrorMap (y n) - xStar‖ < r / 2) ∧
      Filter.Tendsto (fun n ↦ R.mirrorMap (y n)) Filter.atTop (𝓝 xStar) ∧
      ∃ c₀ > 0, ∀ᶠ n : ℕ in Filter.atTop, ∀ z ∈ D, ⟪y n, z⟫_ℝ ≤ -c₀ * (n : ℝ) := by
  have hx0_r4 : ‖R.mirrorMap (y 0) - xStar‖ < r / 4 := lt_of_lt_of_le hy0 (min_le_left _ _)
  have hx0_B : ‖R.mirrorMap (y 0) - xStar‖ < c * r / (8 * B) :=
    lt_of_lt_of_le hy0 (min_le_right _ _)
  have htrap : ∀ n : ℕ, ‖R.mirrorMap (y n) - xStar‖ < r / 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        rcases eq_or_ne n 0 with rfl | hn0
        · linarith
        · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
          by_contra hge
          push Not at hge
          set x₀ : PiLp 2 E := R.mirrorMap (y 0)
          set xₙ : PiLp 2 E := R.mirrorMap (y n)
          have hxn_mem : xₙ ∈ G.feasibleSet := R.mirrorMap_mem (y n)
          have htri_lo : r / 4 < ‖xₙ - x₀‖ := by
            have htri : ‖xₙ - xStar‖ ≤ ‖xₙ - x₀‖ + ‖x₀ - xStar‖ :=
              (norm_add_le (xₙ - x₀) (x₀ - xStar)).trans_eq' (by abel_nf)
            linarith
          have hxn_x0_pos : 0 < ‖xₙ - x₀‖ := lt_trans (by positivity) htri_lo
          have htri_hi : ‖xₙ - x₀‖ ≤ (3 / 2 : ℝ) * ‖xₙ - xStar‖ := by
            have htri : ‖xₙ - x₀‖ ≤ ‖xₙ - xStar‖ + ‖x₀ - xStar‖ :=
              (norm_sub_le (xₙ - xStar) (x₀ - xStar)).trans_eq' (by abel_nf)
            linarith
          have hsc : R.modulus * ‖xₙ - x₀‖ ^ 2 ≤ ⟪y n - y 0, xₙ - x₀⟫_ℝ :=
            R.modulus_mul_norm_mirrorMap_sub_sq_le_inner (y n) (y 0)
          let Sₙ : PiLp 2 E := γ • ∑ k ∈ Finset.range n, G.payField (R.mirrorMap (y k))
          let Eₙ : PiLp 2 E := γ • ∑ k ∈ Finset.range n, err k
          have hy_diff : y n - y 0 = Sₙ + Eₙ := by rw [dual_telescoping_sum hy_step n]; abel
          have hinner_split : ⟪y n - y 0, xₙ - x₀⟫_ℝ =
              ⟪Sₙ, xₙ - xStar⟫_ℝ + ⟪Sₙ, xStar - x₀⟫_ℝ + ⟪Eₙ, xₙ - x₀⟫_ℝ := by
            calc ⟪y n - y 0, xₙ - x₀⟫_ℝ
                = ⟪Sₙ, xₙ - x₀⟫_ℝ + ⟪Eₙ, xₙ - x₀⟫_ℝ := by rw [hy_diff, inner_add_left]
              _ = ⟪Sₙ, (xₙ - xStar) + (xStar - x₀)⟫_ℝ + ⟪Eₙ, xₙ - x₀⟫_ℝ := by
                  rw [show xₙ - x₀ = (xₙ - xStar) + (xStar - x₀) by abel]
              _ = ⟪Sₙ, xₙ - xStar⟫_ℝ + ⟪Sₙ, xStar - x₀⟫_ℝ + ⟪Eₙ, xₙ - x₀⟫_ℝ := by
                  rw [inner_add_right]
          have hS_var : ⟪Sₙ, xₙ - xStar⟫_ℝ ≤ -(γ * (n : ℝ)) * c * ‖xₙ - xStar‖ := by
            have hsum_le : ∑ k ∈ Finset.range n,
                ⟪G.payField (R.mirrorMap (y k)), xₙ - xStar⟫_ℝ ≤
                (n : ℝ) * (-c * ‖xₙ - xStar‖) := by
              refine (Finset.sum_le_sum fun k hk ↦ hfield_var (R.mirrorMap (y k))
                (by linarith [ih k (Finset.mem_range.mp hk)]) xₙ hxn_mem).trans_eq ?_
              simp [nsmul_eq_mul]
            calc ⟪Sₙ, xₙ - xStar⟫_ℝ
                = γ * ∑ k ∈ Finset.range n, ⟪G.payField (R.mirrorMap (y k)), xₙ - xStar⟫_ℝ := by
                    simp only [Sₙ, inner_smul_left, sum_inner, starRingEnd_apply, star_trivial]
              _ ≤ γ * ((n : ℝ) * (-c * ‖xₙ - xStar‖)) := mul_le_mul_of_nonneg_left hsum_le hγ.le
              _ = -(γ * (n : ℝ)) * c * ‖xₙ - xStar‖ := by ring
          have hS_norm : ‖Sₙ‖ ≤ (γ * (n : ℝ)) * B := by
            have hsum_bd : ‖∑ k ∈ Finset.range n, G.payField (R.mirrorMap (y k))‖ ≤
                (n : ℝ) * B := (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦
              hfield_bd _ (R.mirrorMap_mem (y k))).trans_eq (by simp [nsmul_eq_mul]))
            calc ‖Sₙ‖ = γ * ‖∑ k ∈ Finset.range n, G.payField (R.mirrorMap (y k))‖ := by
                  simp only [Sₙ, norm_smul, Real.norm_of_nonneg hγ.le]
              _ ≤ γ * ((n : ℝ) * B) := mul_le_mul_of_nonneg_left hsum_bd hγ.le
              _ = (γ * (n : ℝ)) * B := by ring
          have hS_x0 : ⟪Sₙ, xStar - x₀⟫_ℝ ≤ (γ * (n : ℝ)) * (c / 4) * ‖xₙ - xStar‖ := by
            have hcs : ⟪Sₙ, xStar - x₀⟫_ℝ ≤ ‖Sₙ‖ * ‖x₀ - xStar‖ := by
              rw [norm_sub_rev x₀ xStar]; exact real_inner_le_norm _ _
            have hmul1 : ‖Sₙ‖ * ‖x₀ - xStar‖ ≤ ((γ * (n : ℝ)) * B) * (c * r / (8 * B)) :=
              mul_le_mul hS_norm hx0_B.le (norm_nonneg _) (by positivity)
            have h_eq : ((γ * (n : ℝ)) * B) * (c * r / (8 * B)) =
                (γ * (n : ℝ)) * (c / 4) * (r / 2) := by field_simp [hB.ne']; ring
            have hmul2 : (γ * (n : ℝ)) * (c / 4) * (r / 2) ≤
                (γ * (n : ℝ)) * (c / 4) * ‖xₙ - xStar‖ :=
              mul_le_mul_of_nonneg_left hge (by positivity)
            linarith
          have hS_comb : ⟪Sₙ, xₙ - xStar⟫_ℝ + ⟪Sₙ, xStar - x₀⟫_ℝ ≤
              -(3 / 4 : ℝ) * c * (γ * (n : ℝ)) * ‖xₙ - xStar‖ := by linarith
          have hE_bd : ⟪Eₙ, xₙ - x₀⟫_ℝ ≤ ε * (γ * (n : ℝ)) ^ μ * ‖xₙ - x₀‖ :=
            (real_inner_le_norm Eₙ (xₙ - x₀)).trans
              (mul_le_mul_of_nonneg_right (herr n hn_pos) (norm_nonneg _))
          have ht_nn : 0 ≤ γ * (n : ℝ) := by positivity
          rcases le_or_gt (γ * (n : ℝ)) 1 with ht1 | ht1
          · have hrpow_le : (γ * (n : ℝ)) ^ μ ≤ 1 := Real.rpow_le_one ht_nn ht1 hμ0.le
            have hE_le : ⟪Eₙ, xₙ - x₀⟫_ℝ ≤ (R.modulus * (r / 4)) * ‖xₙ - x₀‖ := by
              calc ⟪Eₙ, xₙ - x₀⟫_ℝ ≤ ε * (γ * (n : ℝ)) ^ μ * ‖xₙ - x₀‖ := hE_bd
                _ ≤ ε * 1 * ‖xₙ - x₀‖ := mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hrpow_le hε0) (norm_nonneg _)
                _ ≤ (R.modulus * (r / 4)) * ‖xₙ - x₀‖ := by
                    rw [mul_one]; exact mul_le_mul_of_nonneg_right hε_mod (norm_nonneg _)
            have hS_nonpos : ⟪Sₙ, xₙ - xStar⟫_ℝ + ⟪Sₙ, xStar - x₀⟫_ℝ ≤ 0 :=
              hS_comb.trans (by
                have : 0 ≤ (3 / 4 : ℝ) * c * (γ * (n : ℝ)) * ‖xₙ - xStar‖ := by positivity
                linarith)
            have hsc_lt : (R.modulus * (r / 4)) * ‖xₙ - x₀‖ < R.modulus * ‖xₙ - x₀‖ ^ 2 := by
              calc (R.modulus * (r / 4)) * ‖xₙ - x₀‖
                  < (R.modulus * ‖xₙ - x₀‖) * ‖xₙ - x₀‖ :=
                    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left htri_lo R.modulus_pos)
                      hxn_x0_pos
                _ = R.modulus * ‖xₙ - x₀‖ ^ 2 := by ring
            linarith
          · have hrpow_le : (γ * (n : ℝ)) ^ μ ≤ γ * (n : ℝ) := by
              simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht1.le hμ1.le
            have hE_le : ⟪Eₙ, xₙ - x₀⟫_ℝ ≤ (3 / 2 : ℝ) * ε * (γ * (n : ℝ)) * ‖xₙ - xStar‖ := by
              calc ⟪Eₙ, xₙ - x₀⟫_ℝ ≤ ε * (γ * (n : ℝ)) ^ μ * ‖xₙ - x₀‖ := hE_bd
                _ ≤ ε * (γ * (n : ℝ)) * ((3 / 2 : ℝ) * ‖xₙ - xStar‖) := mul_le_mul
                    (mul_le_mul_of_nonneg_left hrpow_le hε0) htri_hi (norm_nonneg _) (by positivity)
                _ = (3 / 2 : ℝ) * ε * (γ * (n : ℝ)) * ‖xₙ - xStar‖ := by ring
            have hle0 : ((3 / 2 : ℝ) * ε - (3 / 4 : ℝ) * c) * ((γ * (n : ℝ)) * ‖xₙ - xStar‖) ≤
                0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg ht_nn (norm_nonneg _))
            have hsc_pos : 0 < R.modulus * ‖xₙ - x₀‖ ^ 2 :=
              mul_pos R.modulus_pos (sq_pos_of_pos hxn_x0_pos)
            linarith
  let A : ℝ := if hD : D.Nonempty then D.sup' hD (fun z ↦ ⟪y 0, z⟫_ℝ) else 0
  have hA : ∀ z ∈ D, ⟪y 0, z⟫_ℝ ≤ A := fun z hz ↦ by
    have hD : D.Nonempty := ⟨z, hz⟩
    dsimp only [A]; rw [dite_eq_left hD]; exact Finset.le_sup' (fun w ↦ ⟪y 0, w⟫_ℝ) hz
  have hdr_D : ∀ z ∈ D, ∀ n : ℕ, 0 < n →
      ⟪y n, z⟫_ℝ ≤ A - c * (γ * (n : ℝ)) + ε * (γ * (n : ℝ)) ^ μ := fun z hz n hn ↦ by
    have htel := dual_telescoping_sum hy_step n
    have hinner_tel : ⟪y n, z⟫_ℝ = ⟪y 0, z⟫_ℝ +
        γ * ∑ k ∈ Finset.range n, ⟪G.payField (R.mirrorMap (y k)), z⟫_ℝ +
        ⟪γ • ∑ k ∈ Finset.range n, err k, z⟫_ℝ := by
      rw [htel, inner_add_left, inner_add_left, inner_smul_left, sum_inner]; simp
    have hsum_pf : ∑ k ∈ Finset.range n, ⟪G.payField (R.mirrorMap (y k)), z⟫_ℝ ≤ -(n : ℝ) * c :=
      (Finset.sum_le_sum fun k _ ↦
        hfield_D (R.mirrorMap (y k)) (by linarith [htrap k]) z hz).trans_eq
        (by simp [nsmul_eq_mul])
    have hmul_pf : γ * ∑ k ∈ Finset.range n, ⟪G.payField (R.mirrorMap (y k)), z⟫_ℝ ≤
        -c * (γ * (n : ℝ)) := by nlinarith
    have herr_z : ⟪γ • ∑ k ∈ Finset.range n, err k, z⟫_ℝ ≤ ε * (γ * (n : ℝ)) ^ μ :=
      (real_inner_le_norm _ _).trans (by rw [hD_unit z hz, mul_one]; exact herr n hn)
    linarith [hA z hz]
  let g : ℕ → ℝ := fun n ↦ A - c * (γ * (n : ℝ)) + ε * (γ * (n : ℝ)) ^ μ
  have hg_ev := eventually_le_linear_drift_of_sublinear_drift hc hε0 hγ hμ1 (f := g)
    fun _ _ ↦ le_rfl
  have hD_boul : Optimization.bouligandTangentCone G.feasibleSet xStar ⊆
      (PointedCone.hull ℝ (D : Set (PiLp 2 E)) : Set (PiLp 2 E)) := by
    rwa [← tangentCone_eq_bouligandTangentCone G.convex_feasibleSet hxStar]
  refine ⟨htrap, R.tendsto_mirrorMap_of_tendsto_inner_atBot hxStar hD_unit hD_boul fun z hz ↦ ?_,
    c * γ / 4, by positivity, ?_⟩
  · exact (eventually_le_linear_drift_of_sublinear_drift hc hε0 hγ hμ1 (hdr_D z hz)).2
  · filter_upwards [hg_ev.1, Filter.eventually_ge_atTop (1 : ℕ)] with n hn_g hn1 z hz
    exact (hdr_D z hz n hn1).trans hn_g

end DeterministicSublevelEngine

/-! ### Section 4: Rescaled BDG Tail Summability and High-Probability SFO Convergence -/

section HighProbSfoConvergence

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

private lemma nat_succ_div_rpow_one_add (m : ℕ) (p : ℝ) :
    ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (1 + p) = 1 / ((m + 1 : ℕ) : ℝ) ^ p := by
  have ha_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  conv_lhs => lhs; rw [← Real.rpow_one ((m + 1 : ℕ) : ℝ)]
  rw [← Real.rpow_sub ha_pos, show (1 : ℝ) - (1 + p) = -p by ring,
    Real.rpow_neg ha_pos.le, one_div]

/-- Uniform infinite-horizon probability bound for rescaled martingale partial sums across a finite
family `D` of unit-bounded directions: when `2 < q` and `1 / 2 + 1 / q < μ < 1`, the joint event
`{ω | ∀ z ∈ D, ∀ n ≥ 1, |⟪γ • ∑ k < n, U k ω, z⟫_ℝ| ≤ c * (γ * n) ^ μ}` holds with probability at
least
`1 - D.card * bdgTailConst c q * γ ^ (q * (1 - μ)) * σ ^ q * ∑' n, 1 / n ^ (q * (μ - 1 / 2))`. -/
theorem prob_forall_inner_rescaled_martingale_le_ge {Ω F : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {ℱ : Filtration ℕ mΩ} {U : ℕ → Ω → F}
    (hU_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (U k)) (hU_ce : ∀ k, P[U k | ℱ k] =ᵐ[P] 0)
    {q : ℝ} (hq : 2 < q) (hU_int : ∀ k, Integrable (fun ω ↦ ‖U k ω‖ ^ q) P)
    {σ : ℝ} (hσ : 0 ≤ σ) (hU_bd : ∀ k, ∫ ω, ‖U k ω‖ ^ q ∂P ≤ σ ^ q)
    {D : Finset F} (hD : ∀ z ∈ D, ‖z‖ ≤ 1)
    {γ μ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hμ_lo : 1 / 2 + 1 / q < μ) :
    1 - (D.card : ℝ) * (bdgTailConst c q * γ ^ (q * (1 - μ)) * σ ^ q *
        ∑' m : ℕ, 1 / ((m + 1 : ℕ) : ℝ) ^ (q * (μ - 1 / 2))) ≤
      P.real {ω | ∀ z ∈ D, ∀ n : ℕ, 0 < n →
        |⟪γ • ∑ k ∈ Finset.range n, U k ω, z⟫_ℝ| ≤ c * (γ * (n : ℝ)) ^ μ} := by
  let p : ℝ := q * (μ - 1 / 2)
  have hq0 : 0 < q := by linarith
  have hp1 : 1 < p := by
    dsimp only [p]
    have hsub : 1 / q < μ - 1 / 2 := by linarith
    have := (div_lt_iff₀ hq0).mp hsub
    linarith
  have hsum_shift : Summable (fun m : ℕ ↦ 1 / ((m + 1 : ℕ) : ℝ) ^ p) :=
    (_root_.summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hp1)
  let K₀ : ℝ := bdgTailConst c q * γ ^ (q * (1 - μ)) * σ ^ q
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
      (σ := fun _ ↦ σ) hU_bd (hD z hz) hγ (μ_exp := μ) hc (Nat.succ_pos m)
    have hrhs_eq :
        bdgTailConst c q * (γ ^ (q * (1 - μ)) * ∑ _k ∈ Finset.range (m + 1), σ ^ q) /
          ((m + 1 : ℕ) : ℝ) ^ (1 + q * (μ - 1 / 2)) = K₀ * (1 / ((m + 1 : ℕ) : ℝ) ^ p) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc bdgTailConst c q * (γ ^ (q * (1 - μ)) * (((m + 1 : ℕ) : ℝ) * σ ^ q)) /
              ((m + 1 : ℕ) : ℝ) ^ (1 + p)
          = K₀ * (((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (1 + p)) := by dsimp only [K₀]; ring
        _ = K₀ * (1 / ((m + 1 : ℕ) : ℝ) ^ p) := by rw [nat_succ_div_rpow_one_add]
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (badSup z m)), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal (hbd.trans_eq hrhs_eq)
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

private lemma norm_rescaled_badSup_bound {Ω F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {ℱ : Filtration ℕ mΩ} {U : ℕ → Ω → F}
    (hU_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (U k)) (hU_ce : ∀ k, P[U k | ℱ k] =ᵐ[P] 0)
    {q : ℝ} (hq : 2 < q) (hU_int : ∀ k, Integrable (fun ω ↦ ‖U k ω‖ ^ q) P)
    {σ : ℝ} (hU_bd : ∀ k, ∫ ω, ‖U k ω‖ ^ q ∂P ≤ σ ^ q)
    {γ μ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hμ_lo : 1 / 2 + 1 / q < μ) :
    Summable (fun m : ℕ ↦
      ((Module.finrank ℝ F : ℝ) ^ (1 + q / 2) * bdgTailConst c q * γ ^ (q * (1 - μ)) * σ ^ q) *
        (1 / ((m + 1 : ℕ) : ℝ) ^ (q * (μ - 1 / 2)))) ∧
      ∀ m : ℕ,
        P {ω | c * (γ * ((m + 1 : ℕ) : ℝ)) ^ μ <
            partialSups (fun j ω' ↦ ‖γ • ∑ k ∈ Finset.range j, U k ω'‖) (m + 1) ω} ≤
          ENNReal.ofReal (((Module.finrank ℝ F : ℝ) ^ (1 + q / 2) * bdgTailConst c q *
            γ ^ (q * (1 - μ)) * σ ^ q) * (1 / ((m + 1 : ℕ) : ℝ) ^ (q * (μ - 1 / 2)))) := by
  let p : ℝ := q * (μ - 1 / 2)
  have hq0 : 0 < q := by linarith
  have hp1 : 1 < p := by
    dsimp only [p]
    have hsub : 1 / q < μ - 1 / 2 := by linarith
    have := (div_lt_iff₀ hq0).mp hsub
    linarith
  have hsum_shift : Summable (fun m : ℕ ↦ 1 / ((m + 1 : ℕ) : ℝ) ^ p) :=
    (_root_.summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hp1)
  let K₀ : ℝ :=
    (Module.finrank ℝ F : ℝ) ^ (1 + q / 2) * bdgTailConst c q * γ ^ (q * (1 - μ)) * σ ^ q
  refine ⟨hsum_shift.mul_left K₀, fun m ↦ ?_⟩
  have hbd := prob_partialSups_norm_rescaled_martingale_gt_le hU_sm hU_ce hq.le hU_int
    (σ := fun _ ↦ σ) hU_bd hγ (μ_exp := μ) hc (Nat.succ_pos m)
  have hrhs_eq :
      (Module.finrank ℝ F : ℝ) ^ (1 + q / 2) * bdgTailConst c q *
          (γ ^ (q * (1 - μ)) * ∑ _k ∈ Finset.range (m + 1), σ ^ q) /
        ((m + 1 : ℕ) : ℝ) ^ (1 + q * (μ - 1 / 2)) = K₀ * (1 / ((m + 1 : ℕ) : ℝ) ^ p) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (Module.finrank ℝ F : ℝ) ^ (1 + q / 2) * bdgTailConst c q *
            (γ ^ (q * (1 - μ)) * (((m + 1 : ℕ) : ℝ) * σ ^ q)) / ((m + 1 : ℕ) : ℝ) ^ (1 + p)
        = K₀ * (((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (1 + p)) := by dsimp only [K₀]; ring
      _ = K₀ * (1 / ((m + 1 : ℕ) : ℝ) ^ p) := by rw [nat_succ_div_rpow_one_add]
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
  exact ENNReal.ofReal_le_ofReal (hbd.trans_eq hrhs_eq)

/-- Uniform infinite-horizon probability bound for the norms of rescaled martingale partial sums
when `2 < q` and `1 / 2 + 1 / q < μ`. -/
theorem prob_forall_norm_rescaled_martingale_le_ge_of_rpow_bound {Ω F : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {ℱ : Filtration ℕ mΩ} {U : ℕ → Ω → F}
    (hU_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (U k)) (hU_ce : ∀ k, P[U k | ℱ k] =ᵐ[P] 0)
    {q : ℝ} (hq : 2 < q) (hU_int : ∀ k, Integrable (fun ω ↦ ‖U k ω‖ ^ q) P)
    {σ : ℝ} (hσ : 0 ≤ σ) (hU_bd : ∀ k, ∫ ω, ‖U k ω‖ ^ q ∂P ≤ σ ^ q)
    {γ μ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hμ_lo : 1 / 2 + 1 / q < μ) :
    1 - (Module.finrank ℝ F : ℝ) ^ (1 + q / 2) *
        (bdgTailConst c q * γ ^ (q * (1 - μ)) * σ ^ q *
          ∑' m : ℕ, 1 / ((m + 1 : ℕ) : ℝ) ^ (q * (μ - 1 / 2))) ≤
      P.real {ω | ∀ n : ℕ, 0 < n →
        ‖γ • ∑ k ∈ Finset.range n, U k ω‖ ≤ c * (γ * (n : ℝ)) ^ μ} := by
  obtain ⟨hsum_term, hterm_bd⟩ :=
    norm_rescaled_badSup_bound hU_sm hU_ce hq hU_int hU_bd hγ hc hμ_lo
  have hdim_nn : 0 ≤ (Module.finrank ℝ F : ℝ) ^ (1 + q / 2) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hbdg_nn : 0 ≤ bdgTailConst c q := (bdgTailConst_pos hc q).le
  let K₀ : ℝ :=
    (Module.finrank ℝ F : ℝ) ^ (1 + q / 2) * bdgTailConst c q * γ ^ (q * (1 - μ)) * σ ^ q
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
  let S_p : ℝ := ∑' m : ℕ, 1 / ((m + 1 : ℕ) : ℝ) ^ (q * (μ - 1 / 2))
  have hSp_nn : 0 ≤ S_p := tsum_nonneg fun _ ↦ by positivity
  have hmeas_compl : P (goodᶜ) ≤ ENNReal.ofReal (K₀ * S_p) := by
    calc P (goodᶜ)
        ≤ P (⋃ m : ℕ, badSup m) := measure_mono hcompl_sub
      _ ≤ ∑' m : ℕ, P (badSup m) := measure_iUnion_le _
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (K₀ * (1 / ((m + 1 : ℕ) : ℝ) ^ (q * (μ - 1 / 2)))) :=
          tsum_le_tsum hterm_bd
      _ = ENNReal.ofReal (K₀ * S_p) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsum_term, tsum_mul_left]
  have hK₀_eq : K₀ * S_p = (Module.finrank ℝ F : ℝ) ^ (1 + q / 2) *
      (bdgTailConst c q * γ ^ (q * (1 - μ)) * σ ^ q * S_p) := by dsimp only [K₀]; ring
  rw [← hK₀_eq]
  exact prob_real_ge_one_sub_of_compl_le hgood_meas (by positivity) hmeas_compl

/-- Sub-Gaussian specialization of `prob_forall_norm_rescaled_martingale_le_ge_of_rpow_bound`
with exponent `q = 4` (`3 / 4 < μ`). -/
theorem prob_forall_norm_rescaled_martingale_le_ge {Ω F : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {ℱ : Filtration ℕ mΩ} {σ : ℝ} {U : ℕ → Ω → F}
    (hU : IsCondSubGaussianNoise σ U ℱ P) {γ μ c : ℝ} (hγ : 0 < γ) (hc : 0 < c)
    (hμ_lo : 3 / 4 < μ) :
    1 - (Module.finrank ℝ F : ℝ) ^ (3 : ℝ) * (bdgTailConst c 4 * γ ^ (4 * (1 - μ)) *
        (6 * (Module.finrank ℝ F : ℝ) * σ) ^ (4 : ℝ) *
        ∑' m : ℕ, 1 / ((m + 1 : ℕ) : ℝ) ^ (4 * (μ - 1 / 2))) ≤
      P.real {ω | ∀ n : ℕ, 0 < n →
        ‖γ • ∑ k ∈ Finset.range n, U k ω‖ ≤ c * (γ * (n : ℝ)) ^ μ} := by
  have hσ : 0 ≤ 6 * (Module.finrank ℝ F : ℝ) * σ := by have := hU.σ_nonneg; positivity
  simpa only [show (1 : ℝ) + (4 : ℝ) / 2 = 3 by norm_num] using
    prob_forall_norm_rescaled_martingale_le_ge_of_rpow_bound hU.stronglyMeasurable_succ
      hU.condExp_eq_zero (q := 4) (by norm_num) hU.integrable_norm_rpow_four hσ
      hU.integral_norm_rpow_four_le hγ hc (by linarith)

/-- Almost-sure eventual rescaled martingale norm bound via the first Borel–Cantelli lemma:
for `2 < q` and `1 / 2 + 1 / q < μ`, almost surely eventually
`‖γ • ∑ k < n, U k ω‖ ≤ c * (γ * n) ^ μ`. -/
theorem ae_eventually_norm_rescaled_martingale_le_of_rpow_bound {Ω F : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {ℱ : Filtration ℕ mΩ} {U : ℕ → Ω → F}
    (hU_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (U k)) (hU_ce : ∀ k, P[U k | ℱ k] =ᵐ[P] 0)
    {q : ℝ} (hq : 2 < q) (hU_int : ∀ k, Integrable (fun ω ↦ ‖U k ω‖ ^ q) P)
    {σ : ℝ} (hσ : 0 ≤ σ) (hU_bd : ∀ k, ∫ ω, ‖U k ω‖ ^ q ∂P ≤ σ ^ q)
    {γ μ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hμ_lo : 1 / 2 + 1 / q < μ) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in Filter.atTop,
      ‖γ • ∑ k ∈ Finset.range n, U k ω‖ ≤ c * (γ * (n : ℝ)) ^ μ := by
  obtain ⟨hsum, hbd⟩ := norm_rescaled_badSup_bound hU_sm hU_ce hq hU_int hU_bd hγ hc hμ_lo
  have hdim_nn : 0 ≤ (Module.finrank ℝ F : ℝ) ^ (1 + q / 2) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hbdg_nn : 0 ≤ bdgTailConst c q := (bdgTailConst_pos hc q).le
  let K₀ : ℝ :=
    (Module.finrank ℝ F : ℝ) ^ (1 + q / 2) * bdgTailConst c q * γ ^ (q * (1 - μ)) * σ ^ q
  have hK₀_nn : 0 ≤ K₀ := by positivity
  have hlt : ∑' m : ℕ, P {ω | c * (γ * ((m + 1 : ℕ) : ℝ)) ^ μ <
      partialSups (fun j ω' ↦ ‖γ • ∑ k ∈ Finset.range j, U k ω'‖) (m + 1) ω} < ⊤ :=
    (tsum_le_tsum hbd).trans_lt (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
      exact ENNReal.ofReal_lt_top)
  filter_upwards [MeasureTheory.ae_eventually_notMem hlt.ne] with ω hω
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hω
  refine Filter.eventually_atTop.mpr ⟨M + 1, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm_not := hM m (by omega)
  simp only [not_lt] at hm_not
  exact (le_partialSups_of_le (fun j ω' ↦ ‖γ • ∑ k ∈ Finset.range j, U k ω'‖)
    le_rfl ω).trans hm_not

/-- Sub-Gaussian specialization of `ae_eventually_norm_rescaled_martingale_le_of_rpow_bound`. -/
theorem ae_eventually_norm_rescaled_martingale_le {Ω F : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {ℱ : Filtration ℕ mΩ} {σ : ℝ} {U : ℕ → Ω → F}
    (hU : IsCondSubGaussianNoise σ U ℱ P) {γ μ c : ℝ} (hγ : 0 < γ) (hc : 0 < c)
    (hμ_lo : 3 / 4 < μ) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in Filter.atTop,
      ‖γ • ∑ k ∈ Finset.range n, U k ω‖ ≤ c * (γ * (n : ℝ)) ^ μ :=
  ae_eventually_norm_rescaled_martingale_le_of_rpow_bound hU.stronglyMeasurable_succ
    hU.condExp_eq_zero (q := 4) (by norm_num) hU.integrable_norm_rpow_four
    (by have := hU.σ_nonneg; positivity) hU.integral_norm_rpow_four_le hγ hc (by linarith)

/-- Martingale strong law of large numbers under bounded `q`-th moments (`q > 2`):
almost surely `(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, U k ω → 0`. -/
theorem ae_tendsto_inv_smul_sum_eq_zero_of_rpow_bound {Ω F : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {ℱ : Filtration ℕ mΩ} {U : ℕ → Ω → F}
    (hU_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (U k)) (hU_ce : ∀ k, P[U k | ℱ k] =ᵐ[P] 0)
    {q : ℝ} (hq : 2 < q) (hU_int : ∀ k, Integrable (fun ω ↦ ‖U k ω‖ ^ q) P)
    {σ : ℝ} (hσ : 0 ≤ σ) (hU_bd : ∀ k, ∫ ω, ‖U k ω‖ ^ q ∂P ≤ σ ^ q) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, U k ω)
      Filter.atTop (𝓝 0) := by
  have hq0 : 0 < q := by linarith
  let μ : ℝ := (3 / 2 + 1 / q) / 2
  have h1q_lt : 1 / q < 1 / 2 := (div_lt_div_iff₀ hq0 zero_lt_two).mpr (by linarith)
  have hμ_lo : 1 / 2 + 1 / q < μ := by dsimp only [μ]; linarith
  have hμ1 : μ < 1 := by dsimp only [μ]; linarith
  have htend_rpow : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 - μ))) Filter.atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hμ1)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ae_eventually_norm_rescaled_martingale_le_of_rpow_bound hU_sm hU_ce hq hU_int
    hσ hU_bd (γ := 1) (c := 1) zero_lt_one zero_lt_one hμ_lo] with ω hω
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ htend_rpow
  filter_upwards [hω, Filter.eventually_ge_atTop (1 : ℕ)] with n hn_le hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  simp only [one_smul, one_mul] at hn_le
  calc ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, U k ω‖
      = (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.range n, U k ω‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    _ ≤ (n : ℝ)⁻¹ * (n : ℝ) ^ μ := mul_le_mul_of_nonneg_left hn_le (inv_nonneg.mpr hn_pos.le)
    _ = (n : ℝ) ^ (-(1 - μ)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
          congr 1; ring

/-- Martingale strong law of large numbers for conditional sub-Gaussian martingale difference
noise: almost surely `(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, U k ω → 0`. -/
theorem ae_tendsto_inv_smul_sum_eq_zero {Ω F : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {ℱ : Filtration ℕ mΩ} {σ : ℝ} {U : ℕ → Ω → F}
    (hU : IsCondSubGaussianNoise σ U ℱ P) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, U k ω)
      Filter.atTop (𝓝 0) :=
  ae_tendsto_inv_smul_sum_eq_zero_of_rpow_bound hU.stronglyMeasurable_succ hU.condExp_eq_zero
    (q := 4) (by norm_num) hU.integrable_norm_rpow_four
    (by have := hU.σ_nonneg; positivity) hU.integral_norm_rpow_four_le

private lemma exists_small_stepsize_rpow_le {q σ δ c A : ℝ} (hq : 2 < q) (hσ : 0 ≤ σ)
    (hδ : 0 < δ) (hc : 0 < c) (hA : 0 ≤ A) :
    ∃ μ γ₀ : ℝ, 0 < μ ∧ μ < 1 ∧ 1 / 2 + 1 / q < μ ∧ 0 < γ₀ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        A * (bdgTailConst c q * γ ^ (q * (1 - μ)) * σ ^ q *
          ∑' m : ℕ, 1 / ((m + 1 : ℕ) : ℝ) ^ (q * (μ - 1 / 2))) ≤ δ := by
  have hq0 : 0 < q := by linarith
  let μ : ℝ := (3 / 2 + 1 / q) / 2
  have h1q_lt : 1 / q < 1 / 2 := (div_lt_div_iff₀ hq0 zero_lt_two).mpr (by linarith)
  have hμ_lo : 1 / 2 + 1 / q < μ := by dsimp only [μ]; linarith
  have hμ1 : μ < 1 := by dsimp only [μ]; linarith
  have hμ0 : 0 < μ := by positivity
  let β : ℝ := q * (1 - μ)
  have hβ_pos : 0 < β := mul_pos hq0 (sub_pos.mpr hμ1)
  let S_p : ℝ := ∑' m : ℕ, 1 / ((m + 1 : ℕ) : ℝ) ^ (q * (μ - 1 / 2))
  have hSp_nn : 0 ≤ S_p := tsum_nonneg fun _ ↦ by positivity
  let K' : ℝ := A * (bdgTailConst c q * σ ^ q * S_p) + 1
  have hK'_pos : 0 < K' := by
    have := (bdgTailConst_pos hc q).le
    positivity
  let γ₀ : ℝ := (δ / K') ^ (β⁻¹)
  refine ⟨μ, γ₀, hμ0, hμ1, hμ_lo, Real.rpow_pos_of_pos (div_pos hδ hK'_pos) _, fun γ hγ hγ_le ↦ ?_⟩
  have hγ_pow : γ ^ β ≤ δ / K' := by
    calc γ ^ β ≤ γ₀ ^ β := Real.rpow_le_rpow hγ.le hγ_le hβ_pos.le
      _ = δ / K' := by
        dsimp only [γ₀]
        rw [← Real.rpow_mul (div_pos hδ hK'_pos).le, inv_mul_cancel₀ hβ_pos.ne', Real.rpow_one]
  calc A * (bdgTailConst c q * γ ^ β * σ ^ q * S_p)
      = (A * (bdgTailConst c q * σ ^ q * S_p)) * γ ^ β := by ring
    _ ≤ K' * (δ / K') := mul_le_mul (by dsimp only [K']; linarith) hγ_pow
        (by positivity) hK'_pos.le
    _ = δ := mul_div_cancel₀ δ hK'_pos.ne'

section GameConvergence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {N : ℕ} {E : Fin N → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]

/-- High-probability local convergence of constant-step-size `FTRL` under `SFO` feedback with
bounded `q`-th noise moments (`q > 2`): for any strategically robust equilibrium `xStar` of `G`,
any regularizer `R`, and any confidence parameter `δ > 0`, there exist a finite unit-vector cover
`D` of `tangentCone G.feasibleSet xStar`, a dual sublevel threshold `M₀ > 0`, and a step-size
threshold `γ₀ > 0` such that for every `0 < γ ≤ γ₀` and every initial dual vector `y₀` satisfying
`∀ z ∈ D, ⟪y₀, z⟫_ℝ < -M₀`, the primal sequence `sfoPlay G R γ U y₀` converges to `xStar` with
probability at least `1 - δ`. -/
theorem tendsto_sfoPlay_high_prob_of_moment_bound (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) {xStar : PiLp 2 E}
    (hrob : G.IsStrategicallyRobust xStar) {ℱ : Filtration ℕ mΩ}
    {U : ℕ → Ω → PiLp 2 E} (hU_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (U k))
    (hU_ce : ∀ k, P[U k | ℱ k] =ᵐ[P] 0) {q : ℝ} (hq : 2 < q)
    (hU_int : ∀ k, Integrable (fun ω ↦ ‖U k ω‖ ^ q) P) {σ : ℝ} (hσ : 0 ≤ σ)
    (hU_bd : ∀ k, ∫ ω, ‖U k ω‖ ^ q ∂P ≤ σ ^ q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (D : Finset (PiLp 2 E)) (M₀ γ₀ : ℝ),
      0 < M₀ ∧ 0 < γ₀ ∧ (∀ z ∈ D, ‖z‖ = 1) ∧
      tangentCone G.feasibleSet xStar ⊆
        (PointedCone.hull ℝ (D : Set (PiLp 2 E)) : Set (PiLp 2 E)) ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ y₀ : PiLp 2 E, (∀ z ∈ D, ⟪y₀, z⟫_ℝ < -M₀) →
        1 - δ ≤ P.real {ω | Filter.Tendsto (fun n ↦ sfoPlay G R γ U y₀ n ω)
          Filter.atTop (𝓝 xStar)} := by
  obtain ⟨D, r, c, M, hr, hc, hM, hD_unit, hD_cone, hfield, hsublevel⟩ :=
    exists_robust_cone_cover_and_sublevel G R hrob
  obtain ⟨μ, γ₀, hμ0, hμ1, hμ_lo, hγ₀_pos, hstep_bd⟩ :=
    exists_small_stepsize_rpow_le hq hσ hδ hc (Nat.cast_nonneg D.card)
  refine ⟨D, M + c, γ₀, by linarith, hγ₀_pos, hD_unit, hD_cone, fun γ hγ hγ_le y₀ hy₀ ↦ ?_⟩
  have hgood_prob := prob_forall_inner_rescaled_martingale_le_ge hU_sm hU_ce hq hU_int hσ hU_bd
    (fun z hz ↦ (hD_unit z hz).le) hγ hc hμ_lo
  have herr_tot := hstep_bd γ hγ hγ_le
  have hsub_ev :
      {ω | ∀ z ∈ D, ∀ n : ℕ, 0 < n →
        |⟪γ • ∑ k ∈ Finset.range n, U k ω, z⟫_ℝ| ≤ c * (γ * (n : ℝ)) ^ μ} ⊆
      {ω | Filter.Tendsto (fun n ↦ sfoPlay G R γ U y₀ n ω) Filter.atTop (𝓝 xStar)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact tendsto_mirrorMap_of_abs_dual_sublevel_drift G R hrob.mem_feasibleSet hD_unit hD_cone hc
      hγ hμ0 hμ1 hfield hsublevel (fun z hz ↦ by rw [sfoDual_zero]; linarith [hy₀ z hz])
      (fun n ↦ rfl) hω
  exact (sub_le_sub_left herr_tot 1).trans (hgood_prob.trans (measureReal_mono hsub_ev))

/-- Main high-probability `SFO` convergence theorem (`thm:sfo`, dual-sublevel initialization):
under conditional `σ`-sub-Gaussian martingale difference noise `IsCondSubGaussianNoise σ U ℱ P`,
for any strategically robust equilibrium `xStar` of `G`, any regularizer `R`, and any `δ > 0`, for
all sufficiently small step sizes `0 < γ ≤ γ₀`, initializing `y₀` in the dual sublevel
`{y | ∀ z ∈ D, ⟪y, z⟫_ℝ < -M₀}` guarantees `P(sfoPlay G R γ U y₀ · ω → xStar) ≥ 1 - δ`. -/
theorem tendsto_sfoPlay_high_prob (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) {xStar : PiLp 2 E}
    (hrob : G.IsStrategicallyRobust xStar) {ℱ : Filtration ℕ mΩ}
    {σ : ℝ} {U : ℕ → Ω → PiLp 2 E} (hU : IsCondSubGaussianNoise σ U ℱ P)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (D : Finset (PiLp 2 E)) (M₀ γ₀ : ℝ),
      0 < M₀ ∧ 0 < γ₀ ∧ (∀ z ∈ D, ‖z‖ = 1) ∧
      tangentCone G.feasibleSet xStar ⊆
        (PointedCone.hull ℝ (D : Set (PiLp 2 E)) : Set (PiLp 2 E)) ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ y₀ : PiLp 2 E, (∀ z ∈ D, ⟪y₀, z⟫_ℝ < -M₀) →
        1 - δ ≤ P.real {ω | Filter.Tendsto (fun n ↦ sfoPlay G R γ U y₀ n ω)
          Filter.atTop (𝓝 xStar)} :=
  tendsto_sfoPlay_high_prob_of_moment_bound G R hrob hU.stronglyMeasurable_succ hU.condExp_eq_zero
    (q := 4) (by norm_num) hU.integrable_norm_rpow_four
    (by have := hU.σ_nonneg; positivity) hU.integral_norm_rpow_four_le hδ

/-- Primal-neighborhood high-probability `SFO` convergence under bounded `q`-th noise moments
(`q > 2`): there exists a neighborhood `U_nhd ∈ 𝓝[proxDom G.feasibleSet R] xStar` and `γ₀ > 0`
such that for all `0 < γ ≤ γ₀` and any `y₀` with `R.mirrorMap y₀ ∈ U_nhd`,
`sfoPlay G R γ U y₀` converges to `xStar` with probability at least `1 - δ`. -/
theorem tendsto_sfoPlay_high_prob_nhdsWithin_proxDom_of_moment_bound (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) {xStar : PiLp 2 E}
    (hrob : G.IsStrategicallyRobust xStar) {ℱ : Filtration ℕ mΩ}
    {U : ℕ → Ω → PiLp 2 E} (hU_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (U k))
    (hU_ce : ∀ k, P[U k | ℱ k] =ᵐ[P] 0) {q : ℝ} (hq : 2 < q)
    (hU_int : ∀ k, Integrable (fun ω ↦ ‖U k ω‖ ^ q) P) {σ : ℝ} (hσ : 0 ≤ σ)
    (hU_bd : ∀ k, ∫ ω, ‖U k ω‖ ^ q ∂P ≤ σ ^ q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U_nhd ∈ 𝓝[proxDom G.feasibleSet R] xStar, ∃ γ₀ > 0,
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ y₀ : PiLp 2 E, R.mirrorMap y₀ ∈ U_nhd →
        1 - δ ≤ P.real {ω | Filter.Tendsto (fun n ↦ sfoPlay G R γ U y₀ n ω)
          Filter.atTop (𝓝 xStar)} := by
  obtain ⟨D, r, c, B, hr, hc, hB, hD_unit, hD_cone, hfield_var, hfield_D, hfield_bd⟩ :=
    exists_robust_cone_cover_and_primal_ball G hrob
  let δ₀ : ℝ := min (r / 4) (c * r / (8 * B))
  have hδ₀ : 0 < δ₀ := lt_min (by positivity) (by positivity)
  let U_nhd : Set (PiLp 2 E) := proxDom G.feasibleSet R ∩ Metric.ball xStar δ₀
  have hU_nhd : U_nhd ∈ 𝓝[proxDom G.feasibleSet R] xStar :=
    inter_mem_nhdsWithin (proxDom G.feasibleSet R) (Metric.ball_mem_nhds xStar hδ₀)
  let ε : ℝ := min (R.modulus * (r / 4)) (c / 2)
  have hε_pos : 0 < ε := lt_min (mul_pos R.modulus_pos (by positivity)) (half_pos hc)
  obtain ⟨μ, γ₀, hμ0, hμ1, hμ_lo, hγ₀_pos, hstep_bd⟩ :=
    exists_small_stepsize_rpow_le hq hσ hδ hε_pos (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine ⟨U_nhd, hU_nhd, γ₀, hγ₀_pos, fun γ hγ hγ_le y₀ hy₀ ↦ ?_⟩
  have hy₀_ball : ‖R.mirrorMap y₀ - xStar‖ < δ₀ := mem_ball_iff_norm.mp hy₀.2
  have hgood_prob := prob_forall_norm_rescaled_martingale_le_ge_of_rpow_bound hU_sm hU_ce hq
    hU_int hσ hU_bd hγ hε_pos hμ_lo
  have herr_tot := hstep_bd γ hγ hγ_le
  have hsub_ev :
      {ω | ∀ n : ℕ, 0 < n → ‖γ • ∑ k ∈ Finset.range n, U k ω‖ ≤ ε * (γ * (n : ℝ)) ^ μ} ⊆
      {ω | Filter.Tendsto (fun n ↦ sfoPlay G R γ U y₀ n ω) Filter.atTop (𝓝 xStar)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact (tendsto_mirrorMap_of_primal_ball_drift G R hrob.mem_feasibleSet hD_unit hD_cone hr hc hB
      hγ hμ0 hμ1 hε_pos.le (min_le_left _ _) (min_le_right _ _) hfield_var hfield_D hfield_bd
      (by rw [sfoDual_zero]; exact hy₀_ball) (fun n ↦ sfoDual_succ G R γ U y₀ n ω) hω).2.1
  exact (sub_le_sub_left herr_tot 1).trans (hgood_prob.trans (measureReal_mono hsub_ev))

/-- Main high-probability `SFO` convergence theorem (`thm:sfo`, primal-neighborhood
initialization): under conditional `σ`-sub-Gaussian martingale difference noise
`IsCondSubGaussianNoise σ U ℱ P`, for any strategically robust equilibrium `xStar` of `G` and any
`δ > 0`, there exist a neighborhood `U_nhd ∈ 𝓝[proxDom G.feasibleSet R] xStar` and `γ₀ > 0` such
that for all `0 < γ ≤ γ₀` and `R.mirrorMap y₀ ∈ U_nhd`, `sfoPlay G R γ U y₀` converges to `xStar`
with probability at least `1 - δ`. -/
theorem tendsto_sfoPlay_high_prob_nhdsWithin_proxDom (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) {xStar : PiLp 2 E}
    (hrob : G.IsStrategicallyRobust xStar) {ℱ : Filtration ℕ mΩ}
    {σ : ℝ} {U : ℕ → Ω → PiLp 2 E} (hU : IsCondSubGaussianNoise σ U ℱ P)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ U_nhd ∈ 𝓝[proxDom G.feasibleSet R] xStar, ∃ γ₀ > 0,
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ y₀ : PiLp 2 E, R.mirrorMap y₀ ∈ U_nhd →
        1 - δ ≤ P.real {ω | Filter.Tendsto (fun n ↦ sfoPlay G R γ U y₀ n ω)
          Filter.atTop (𝓝 xStar)} :=
  tendsto_sfoPlay_high_prob_nhdsWithin_proxDom_of_moment_bound G R hrob
    hU.stronglyMeasurable_succ hU.condExp_eq_zero (q := 4) (by norm_num)
    hU.integrable_norm_rpow_four (by have := hU.σ_nonneg; positivity)
    hU.integral_norm_rpow_four_le hδ

end GameConvergence

end HighProbSfoConvergence

end Papers.arxiv_2512_08138

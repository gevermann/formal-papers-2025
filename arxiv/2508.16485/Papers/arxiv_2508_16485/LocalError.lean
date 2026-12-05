module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Scott, Dáire O'Kane, Andraž
   Jelinčič, James Foster, "Underdamped Langevin MCMC with third order convergence",
   arXiv:2508.16485 (v1), https://arxiv.org/abs/2508.16485. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16485.QuicsortHigherRemainderBounds
public import Papers.arxiv_2508_16485.UldHigherRemainderBounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalExpectation

/-!
# Local Error Constants, Conditional Helpers, and Order 1–2 Local Bounds

This module defines the local error constants (`localStrongCX1`..`3`, `localStrongCV1`..`3`,
`localWeakCX1`..`3`, `localWeakCV1`..`3`), the Monte Carlo strong error estimator
(`eq:strong_error_estimator`), reusable conditional-expectation and Fubini swap helpers, and the
order 1–2 one-step local strong `L_2`, weak expectation, filtered `L_2` conditional weak, and
phase-space error bounds (`thm:local_error_bounds`, `thm:local_error_bounds_app`,
`thm:conditional_local_error_bounds_app` of `arXiv:2508.16485v1`). Order-3 local bounds follow in
`LocalHigherError`.

## Main declarations

* `Papers.«arxiv-2508.16485».localStrongCX1`..`localStrongCX3`,
  `localStrongCV1`..`localStrongCV3`, `localWeakCX1`..`localWeakCX3`,
  `localWeakCV1`..`localWeakCV3`: explicit local error constants.
* `Papers.«arxiv-2508.16485».strongErrorEstimator`: Monte Carlo strong error estimator
  (`eq:strong_error_estimator`).
* `Papers.«arxiv-2508.16485».local_error_bounds_one`, `local_error_bounds_two`,
  `conditional_local_error_bounds_one`, `conditional_local_error_bounds_two`,
  `local_error_phase_one`, `local_error_phase_two`, and `SolvesULD.*` specializations.

## Source correspondence

* `thm:local_error_bounds` (lines 460–478), `eq:strong_error_estimator` (lines 540–547),
  `thm:local_error_bounds_app` (lines 1808–1896), and `thm:conditional_local_error_bounds_app`
  (lines 1899–1928) in `arXiv:2508.16485v1`.

## Formalization notes

* Line 1879 / 1880 / 1890 / 1892: the proof prints `γ ^ 2 - u * m` in place of `γ ^ 2 + u * M₁`
  (and `γ ^ 2 + 2 * u * M₁` for momentum) when bounding `‖(γ ^ 2 I - c u ∇² f(x))((1/60)H - M)‖`.
* Line 1886: the proof omits the `h^{3.5}` QUICSORT stage term
  `-(σ * u) • thirdDeriv f x v L₃`; `localStrongCV3` bounds it alongside the ULD stochastic terms.
* Lines 1860 & 1923: the triple integral `∫∫∫ ∇³ f(x_{t₀})(v_{r₂}, W_{t₀,r₃})` is not centered
  because `v_{r₂}` depends on `W` over `[t₀, r₂]`. Decomposing `v_{r₂} = v_{t₀} + (v_{r₂} - v_{t₀})`
  gives a genuinely centered `v_{t₀}` integral and an `O(d h^4)` residual, so the weak and
  conditional `L_2` weak error bounds (`eq:position_momentum_weak_error_bounds_3`,
  `eq:position_momentum_L2_weak_error_bounds_3`) remain valid.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16485

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators Topology

/-! ### Diffusion Coefficient Bridge, Local Constants, and Strong Error Estimator -/

section ConstantsAndEstimator

/-- Unification between `uldSigma` and `langevinSigma`. -/
theorem uldSigma_eq_langevinSigma (γ u : ℝ) : uldSigma γ u = langevinSigma γ u := by
  rw [uldSigma_def, langevinSigma_def]

/-- Order-1 local position strong `L_2` error constant. -/
def localStrongCX1 (γ u M₁ : ℝ) : ℝ := quicsortRemCX1 γ u M₁ + uldRemCX1 γ u M₁
/-- Order-1 local momentum strong `L_2` error constant. -/
def localStrongCV1 (γ u M₁ : ℝ) : ℝ := quicsortRemCV1 γ u M₁ + uldRemCV1 γ u M₁
/-- Order-1 local position weak error constant. -/
def localWeakCX1 (γ u M₁ : ℝ) : ℝ := quicsortRemCX1 γ u M₁ + uldRemCX1 γ u M₁
/-- Order-1 local momentum weak error constant. -/
def localWeakCV1 (γ u M₁ : ℝ) : ℝ := quicsortRemCV1 γ u M₁ + uldRemCV1 γ u M₁

/-- Order-2 local position strong `L_2` error constant. -/
def localStrongCX2 (γ u M₁ : ℝ) : ℝ := quicsortRemCX2 γ u M₁ + uldRemCX2 γ u M₁
/-- Order-2 local momentum strong `L_2` error constant. -/
def localStrongCV2 (γ u M₁ M₂ : ℝ) : ℝ := quicsortRemCV2 γ u M₁ M₂ + uldRemCV2 γ u M₁ M₂
/-- Order-2 local position weak error constant. -/
def localWeakCX2 (γ u M₁ : ℝ) : ℝ := quicsortRemCX2 γ u M₁ + uldRemCX2 γ u M₁
/-- Order-2 local momentum weak error constant. -/
def localWeakCV2 (γ u M₁ M₂ : ℝ) : ℝ := quicsortRemCV2 γ u M₁ M₂ + uldRemCV2 γ u M₁ M₂

/-- Order-3 local position strong `L_2` error constant. -/
def localStrongCX3 (γ u M₁ M₂ : ℝ) : ℝ :=
  uldSigma γ u * (γ ^ 2 + u * M₁) + quicsortRemCX3 γ u M₁ M₂ + uldRemCX3 γ u M₁ M₂

/-- Order-3 local momentum strong `L_2` error constant. -/
def localStrongCV3 (γ u M₁ M₂ M₃ : ℝ) : ℝ :=
  γ * uldSigma γ u * (γ ^ 2 + 2 * u * M₁) + 3 * uldSigma γ u * u * Real.sqrt u * M₂ +
    quicsortRemCV3 γ u M₁ M₂ M₃ + uldRemCV3 γ u M₁ M₂ M₃

/-- Order-3 local position weak error constant. -/
def localWeakCX3 (γ u M₁ M₂ : ℝ) : ℝ := quicsortRemCX3 γ u M₁ M₂ + uldRemCX3 γ u M₁ M₂

/-- Order-3 local momentum weak error constant. -/
def localWeakCV3 (γ u M₁ M₂ M₃ : ℝ) : ℝ :=
  uldSigma γ u * u * M₂ * (γ * Real.sqrt u + u * Real.sqrt M₁ + uldSigma γ u) +
    quicsortRemCV3 γ u M₁ M₂ M₃ + uldRemCV3 γ u M₁ M₂ M₃

theorem localStrongCX1_def (γ u M₁ : ℝ) :
    localStrongCX1 γ u M₁ = quicsortRemCX1 γ u M₁ + uldRemCX1 γ u M₁ := by rw [localStrongCX1]

theorem localStrongCV1_def (γ u M₁ : ℝ) :
    localStrongCV1 γ u M₁ = quicsortRemCV1 γ u M₁ + uldRemCV1 γ u M₁ := by rw [localStrongCV1]

theorem localWeakCX1_def (γ u M₁ : ℝ) :
    localWeakCX1 γ u M₁ = quicsortRemCX1 γ u M₁ + uldRemCX1 γ u M₁ := by rw [localWeakCX1]

theorem localWeakCV1_def (γ u M₁ : ℝ) :
    localWeakCV1 γ u M₁ = quicsortRemCV1 γ u M₁ + uldRemCV1 γ u M₁ := by rw [localWeakCV1]

theorem localStrongCX2_def (γ u M₁ : ℝ) :
    localStrongCX2 γ u M₁ = quicsortRemCX2 γ u M₁ + uldRemCX2 γ u M₁ := by rw [localStrongCX2]

theorem localStrongCV2_def (γ u M₁ M₂ : ℝ) :
    localStrongCV2 γ u M₁ M₂ = quicsortRemCV2 γ u M₁ M₂ + uldRemCV2 γ u M₁ M₂ := by
  rw [localStrongCV2]

theorem localWeakCX2_def (γ u M₁ : ℝ) :
    localWeakCX2 γ u M₁ = quicsortRemCX2 γ u M₁ + uldRemCX2 γ u M₁ := by rw [localWeakCX2]

theorem localWeakCV2_def (γ u M₁ M₂ : ℝ) :
    localWeakCV2 γ u M₁ M₂ = quicsortRemCV2 γ u M₁ M₂ + uldRemCV2 γ u M₁ M₂ := by
  rw [localWeakCV2]

theorem localStrongCX3_def (γ u M₁ M₂ : ℝ) :
    localStrongCX3 γ u M₁ M₂ =
      uldSigma γ u * (γ ^ 2 + u * M₁) + quicsortRemCX3 γ u M₁ M₂ + uldRemCX3 γ u M₁ M₂ := by
  rw [localStrongCX3]

theorem localStrongCV3_def (γ u M₁ M₂ M₃ : ℝ) :
    localStrongCV3 γ u M₁ M₂ M₃ =
      γ * uldSigma γ u * (γ ^ 2 + 2 * u * M₁) + 3 * uldSigma γ u * u * Real.sqrt u * M₂ +
        quicsortRemCV3 γ u M₁ M₂ M₃ + uldRemCV3 γ u M₁ M₂ M₃ := by
  rw [localStrongCV3]

theorem localWeakCX3_def (γ u M₁ M₂ : ℝ) :
    localWeakCX3 γ u M₁ M₂ = quicsortRemCX3 γ u M₁ M₂ + uldRemCX3 γ u M₁ M₂ := by
  rw [localWeakCX3]

theorem localWeakCV3_def (γ u M₁ M₂ M₃ : ℝ) :
    localWeakCV3 γ u M₁ M₂ M₃ =
      uldSigma γ u * u * M₂ * (γ * Real.sqrt u + u * Real.sqrt M₁ + uldSigma γ u) +
        quicsortRemCV3 γ u M₁ M₂ M₃ + uldRemCV3 γ u M₁ M₂ M₃ := by
  rw [localWeakCV3]

theorem localStrongCX1_pos {γ u M₁ : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hM₁ : 0 ≤ M₁) :
    0 < localStrongCX1 γ u M₁ :=
  add_pos (quicsortRemCX1_pos hγ hu hM₁) (uldRemCX1_pos hγ hu hM₁)

theorem localStrongCV1_pos {γ u M₁ : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hM₁ : 0 ≤ M₁) :
    0 < localStrongCV1 γ u M₁ :=
  add_pos (quicsortRemCV1_pos hγ hu hM₁) (uldRemCV1_pos hγ hu hM₁)

theorem localWeakCX1_pos {γ u M₁ : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hM₁ : 0 ≤ M₁) :
    0 < localWeakCX1 γ u M₁ :=
  add_pos (quicsortRemCX1_pos hγ hu hM₁) (uldRemCX1_pos hγ hu hM₁)

theorem localWeakCV1_pos {γ u M₁ : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hM₁ : 0 ≤ M₁) :
    0 < localWeakCV1 γ u M₁ :=
  add_pos (quicsortRemCV1_pos hγ hu hM₁) (uldRemCV1_pos hγ hu hM₁)

theorem localStrongCX2_pos {γ u M₁ : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hM₁ : 0 ≤ M₁) :
    0 < localStrongCX2 γ u M₁ :=
  add_pos (quicsortRemCX2_pos hγ hu hM₁) (uldRemCX2_pos hγ hu hM₁)

theorem localStrongCV2_pos {γ u M₁ M₂ : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) : 0 < localStrongCV2 γ u M₁ M₂ :=
  add_pos (quicsortRemCV2_pos hγ hu hM₁ hM₂) (uldRemCV2_pos hγ hu hM₁ hM₂)

theorem localWeakCX2_pos {γ u M₁ : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hM₁ : 0 ≤ M₁) :
    0 < localWeakCX2 γ u M₁ :=
  add_pos (quicsortRemCX2_pos hγ hu hM₁) (uldRemCX2_pos hγ hu hM₁)

theorem localWeakCV2_pos {γ u M₁ M₂ : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) : 0 < localWeakCV2 γ u M₁ M₂ :=
  add_pos (quicsortRemCV2_pos hγ hu hM₁ hM₂) (uldRemCV2_pos hγ hu hM₁ hM₂)

theorem localStrongCX3_pos {γ u M₁ M₂ : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) : 0 < localStrongCX3 γ u M₁ M₂ := by
  have hσ : 0 ≤ uldSigma γ u := uldSigma_nonneg
  have h1 : 0 < quicsortRemCX3 γ u M₁ M₂ := quicsortRemCX3_pos hγ hu hM₁ hM₂
  have h2 : 0 < uldRemCX3 γ u M₁ M₂ := uldRemCX3_pos hγ hu hM₁ hM₂
  rw [localStrongCX3_def]; positivity

theorem localStrongCV3_pos {γ u M₁ M₂ M₃ : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) : 0 < localStrongCV3 γ u M₁ M₂ M₃ := by
  have hσ : 0 ≤ uldSigma γ u := uldSigma_nonneg
  have h1 : 0 < quicsortRemCV3 γ u M₁ M₂ M₃ := quicsortRemCV3_pos hγ hu hM₁ hM₂ hM₃
  have h2 : 0 < uldRemCV3 γ u M₁ M₂ M₃ := uldRemCV3_pos hγ hu hM₁ hM₂ hM₃
  rw [localStrongCV3_def]; positivity

theorem localWeakCX3_pos {γ u M₁ M₂ : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) : 0 < localWeakCX3 γ u M₁ M₂ :=
  add_pos (quicsortRemCX3_pos hγ hu hM₁ hM₂) (uldRemCX3_pos hγ hu hM₁ hM₂)

theorem localWeakCV3_pos {γ u M₁ M₂ M₃ : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) : 0 < localWeakCV3 γ u M₁ M₂ M₃ := by
  have hσ : 0 ≤ uldSigma γ u := uldSigma_nonneg
  have h1 : 0 < quicsortRemCV3 γ u M₁ M₂ M₃ := quicsortRemCV3_pos hγ hu hM₁ hM₂ hM₃
  have h2 : 0 < uldRemCV3 γ u M₁ M₂ M₃ := uldRemCV3_pos hγ hu hM₁ hM₂ hM₃
  rw [localWeakCV3_def]; positivity

/-- Monte Carlo strong error estimator `S_{N,J}` (`eq:strong_error_estimator`, L544). -/
def strongErrorEstimator {d : ℕ} (J : ℕ)
    (Xcoarse Xfine : Fin J → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (((J : ℝ)⁻¹) * ∑ j : Fin J, ‖Xcoarse j - Xfine j‖ ^ 2)

theorem strongErrorEstimator_def {d : ℕ} (J : ℕ)
    (Xcoarse Xfine : Fin J → EuclideanSpace ℝ (Fin d)) :
    strongErrorEstimator J Xcoarse Xfine =
      Real.sqrt (((J : ℝ)⁻¹) * ∑ j : Fin J, ‖Xcoarse j - Xfine j‖ ^ 2) := by
  rw [strongErrorEstimator]

theorem strongErrorEstimator_nonneg {d : ℕ} (J : ℕ)
    (Xcoarse Xfine : Fin J → EuclideanSpace ℝ (Fin d)) :
    0 ≤ strongErrorEstimator J Xcoarse Xfine :=
  Real.sqrt_nonneg _

end ConstantsAndEstimator

/-! ### Conditional Expectation Zeroing, Displacement, and Order-3 Helpers -/

section LocalErrorHelpers

private lemma euc_eq_sum_single {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    x = ∑ i : Fin d, (x i) • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  have hsum : ∀ (S : Finset (Fin d)) (g : Fin d → EuclideanSpace ℝ (Fin d)),
      (∑ i ∈ S, g i) j = ∑ i ∈ S, g i j := by
    intro S g
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum]
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma condExp_finset_sum {Ω E : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {P : Measure Ω} {k : ℕ}
    (s : Finset (Fin k)) (f : Fin k → Ω → E) (hf : ∀ i ∈ s, Integrable (f i) P) :
    P[fun ω ↦ ∑ i ∈ s, f i ω | m] =ᵐ[P] fun ω ↦ ∑ i ∈ s, P[f i | m] ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hfa := hf a (Finset.mem_insert_self a s)
      have hfs : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
        integrable_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      refine (condExp_add hfa hfs m).trans ?_
      filter_upwards [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)] with ω hω
      simp [hω]

/-- Integrability of `ω ↦ L ω (Z ω)` when each basis image `L · e` and `Z` lie in `L₂(P)`. -/
theorem integrable_clm_apply {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {d₁ d₂ : ℕ}
    {L : Ω → EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂)}
    {Z : Ω → EuclideanSpace ℝ (Fin d₁)}
    (hL_meas : ∀ e, Measurable (fun ω ↦ L ω e))
    (hL_mem : ∀ e, MemLp (fun ω ↦ L ω e) 2 P)
    (hZ_meas : Measurable Z) (hZ_mem : MemLp Z 2 P) :
    Integrable (fun ω ↦ L ω (Z ω)) P := by
  let e : Fin d₁ → EuclideanSpace ℝ (Fin d₁) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hdecomp : (fun ω ↦ L ω (Z ω)) = fun ω ↦ ∑ i : Fin d₁, (Z ω i) • L ω (e i) := by
    ext ω j
    conv_lhs => rw [euc_eq_sum_single (Z ω)]
    simp only [map_sum, map_smul, e]
  rw [hdecomp]
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  have hZi_m : Measurable (fun ω ↦ Z ω i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d₁ ↦ ℝ) i).measurable.comp hZ_meas
  have hZi_mem : MemLp (fun ω ↦ Z ω i) 2 P := by
    refine hZ_mem.norm.mono' hZi_m.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]; exact PiLp.norm_apply_le (Z ω) i
  refine (hZi_mem.norm.integrable_mul (hL_mem (e i)).norm).mono'
    (hZi_m.aestronglyMeasurable.smul (hL_meas (e i)).aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
  rw [norm_smul]; exact le_rfl

/-- Conditional expectation of `ω ↦ L ω (Z ω)` vanishes a.e. whenever `L` is `m₂`-measurable in
`L₂` and `Z` is `m₁`-measurable in `L₂`, independent of `m₂`, and centered (`∫ Z = 0`). -/
theorem condExp_clm_indep_eq_zero {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d₁ d₂ : ℕ} (hm₁ : m₁ ≤ m) (hm₂ : m₂ ≤ m)
    {L : Ω → EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂)}
    {Z : Ω → EuclideanSpace ℝ (Fin d₁)}
    (hL_meas : ∀ e, Measurable[m₂] (fun ω ↦ L ω e))
    (hL_mem : ∀ e, MemLp (fun ω ↦ L ω e) 2 P)
    (hZ_meas : Measurable[m₁] Z) (hZ_mem : MemLp Z 2 P)
    (hind : Indep m₁ m₂ P) (hZ_int0 : ∫ ω, Z ω ∂P = 0) :
    P[fun ω ↦ L ω (Z ω) | m₂] =ᵐ[P] 0 := by
  let e : Fin d₁ → EuclideanSpace ℝ (Fin d₁) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hdecomp : (fun ω ↦ L ω (Z ω)) = fun ω ↦ ∑ i : Fin d₁, (Z ω i) • L ω (e i) := by
    ext ω j
    conv_lhs => rw [euc_eq_sum_single (Z ω)]
    simp only [map_sum, map_smul, e]
  have hZi_meas : ∀ i : Fin d₁, Measurable[m₁] (fun ω ↦ Z ω i) := fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d₁ ↦ ℝ) i).measurable.comp hZ_meas
  have hZi_mem : ∀ i : Fin d₁, MemLp (fun ω ↦ Z ω i) 2 P := fun i ↦ by
    refine hZ_mem.norm.mono' ((hZi_meas i).mono hm₁ le_rfl).aestronglyMeasurable (.of_forall ?_)
    intro ω; rw [Real.norm_eq_abs]; exact PiLp.norm_apply_le (Z ω) i
  have hZi_int : ∀ i : Fin d₁, Integrable (fun ω ↦ Z ω i) P := fun i ↦
    (hZi_mem i).integrable one_le_two
  have hterm_int : ∀ i : Fin d₁, Integrable (fun ω ↦ (Z ω i) • L ω (e i)) P := fun i ↦ by
    have hm_t : AEStronglyMeasurable (fun ω ↦ (Z ω i) • L ω (e i)) P :=
      ((hZi_meas i).mono hm₁ le_rfl).aestronglyMeasurable.smul
        ((hL_meas (e i)).mono hm₂ le_rfl).aestronglyMeasurable
    refine ((hZi_mem i).norm.integrable_mul (hL_mem (e i)).norm).mono' hm_t (.of_forall fun ω ↦ ?_)
    rw [norm_smul]; exact le_rfl
  have hZi_zero : ∀ i : Fin d₁, ∫ ω, Z ω i ∂P = 0 := fun i ↦ by
    have hproj := (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d₁) →L[ℝ] ℝ)).integral_comp_comm
      (hZ_mem.integrable one_le_two)).symm
    change (∫ ω, Z ω ∂P) i = ∫ ω, Z ω i ∂P at hproj
    rw [← hproj, hZ_int0, PiLp.zero_apply]
  have hterm_ce : ∀ i : Fin d₁, P[fun ω ↦ (Z ω i) • L ω (e i) | m₂] =ᵐ[P] 0 := fun i ↦ by
    have hpull := condExp_smul_of_aestronglyMeasurable_right (m := m₂) (hZi_int i) (hterm_int i)
      ((hL_meas (e i)).stronglyMeasurable.aestronglyMeasurable)
    have hce_i := condExp_indep_eq hm₁ hm₂ (hZi_meas i).stronglyMeasurable hind
    filter_upwards [hpull, hce_i] with ω h1 h2
    change P[(fun ω ↦ Z ω i) • fun ω ↦ L ω (e i) | m₂] ω =
      (0 : Ω → EuclideanSpace ℝ (Fin d₂)) ω
    rw [h1]
    change P[fun ω ↦ Z ω i | m₂] ω • L ω (e i) = 0
    rw [h2, hZi_zero i, zero_smul]
  rw [hdecomp]
  refine (condExp_finset_sum m₂ Finset.univ (fun i ω ↦ (Z ω i) • L ω (e i))
    fun i _ ↦ hterm_int i).trans ?_
  have hae_all : ∀ᵐ ω ∂P, ∀ i : Fin d₁, P[fun ω ↦ (Z ω i) • L ω (e i) | m₂] ω = 0 :=
    ae_all_iff.mpr hterm_ce
  filter_upwards [hae_all] with ω hω
  simp [hω]

private def clampIcc (a b r : ℝ) : ℝ := max a (min b r)

private lemma clampIcc_mem {a b : ℝ} (hab : a ≤ b) (r : ℝ) : clampIcc a b r ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma clampIcc_eq {a b r : ℝ} (hr : r ∈ Icc a b) : clampIcc a b r = r := by
  dsimp only [clampIcc]; rw [min_eq_right hr.2, max_eq_right hr.1]

/-- Fubini swap between `∫ ω, · ∂P` and `∫ r in a..b, ·` for path-continuous `L₂` processes. -/
theorem integral_intervalIntegral_swap_L2 {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {a b : ℝ} (hab : a ≤ b) {X : ℝ → Ω → E}
    (hX_c : ∀ ω, ContinuousOn (fun r ↦ X r ω) (Icc a b))
    (hX_m : ∀ r ∈ Icc a b, Measurable (X r))
    (hX_mem : ∀ r ∈ Icc a b, MemLp (X r) 2 P)
    {C : ℝ} (hC : ∀ r ∈ Icc a b, lpNorm (X r) 2 P ≤ C) :
    ∫ ω, (∫ r in a..b, X r ω) ∂P = ∫ r in a..b, (∫ ω, X r ω ∂P) := by
  let X' : ℝ → Ω → E := fun r ω ↦ X (clampIcc a b r) ω
  have hclamp_c : Continuous (clampIcc a b) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hX'_c : ∀ ω, Continuous (fun r ↦ X' r ω) := fun ω ↦
    (hX_c ω).comp_continuous hclamp_c (fun r ↦ clampIcc_mem hab r)
  have hX'_m : ∀ r, Measurable (X' r) := fun r ↦ hX_m _ (clampIcc_mem hab r)
  have hX'_unc : Measurable (Function.uncurry X') :=
    measurable_uncurry_of_continuous_of_measurable hX'_c hX'_m
  let μI : Measure ℝ := volume.restrict (Ioc a b)
  have hX'_int : Integrable (Function.uncurry X') (μI.prod P) := by
    refine ⟨hX'_unc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hX'_unc.eNorm.aemeasurable]
    have hinner : ∀ r : ℝ, ∫⁻ ω, ‖Function.uncurry X' (r, ω)‖ₑ ∂P ≤ ENNReal.ofReal (max C 0) :=
      fun r ↦ by
        have hm_r := hX_mem _ (clampIcc_mem hab r)
        have hl1 : eLpNorm (X' r) 1 P ≤ eLpNorm (X' r) 2 P := by
          simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num)
            hm_r.aestronglyMeasurable (μ := P)
        have hl1_eq : eLpNorm (X' r) 1 P = ∫⁻ ω, ‖X' r ω‖ₑ ∂P :=
          eLpNorm_one_eq_lintegral_eNorm hm_r.aestronglyMeasurable
        have hl2_le : eLpNorm (X' r) 2 P ≤ ENNReal.ofReal (max C 0) := by
          rw [← ENNReal.ofReal_toReal hm_r.eLpNorm_lt_top.ne]
          exact ENNReal.ofReal_le_ofReal
            ((hC _ (clampIcc_mem hab r)).trans (le_max_left C 0))
        exact (hl1_eq ▸ hl1).trans hl2_le
    calc ∫⁻ r, ∫⁻ ω, ‖Function.uncurry X' (r, ω)‖ₑ ∂P ∂μI
        ≤ ∫⁻ _r, ENNReal.ofReal (max C 0) ∂μI := lintegral_mono hinner
      _ = ENNReal.ofReal (max C 0) * μI Set.univ := lintegral_const _
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μI _)
  have hL : ∫ ω, (∫ r in a..b, X r ω) ∂P = ∫ ω, (∫ r, X' r ω ∂μI) ∂P := by
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
      dsimp only [X']; rw [clampIcc_eq (Ioc_subset_Icc_self hr)]
  have hR : ∫ r, (∫ ω, X' r ω ∂P) ∂μI = ∫ r in a..b, (∫ ω, X r ω ∂P) := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
      dsimp only [X']; rw [clampIcc_eq (Ioc_subset_Icc_self hr)]
  exact hL.trans ((integral_integral_swap hX'_int).symm.trans hR)

/-- Post-`t₀` Brownian increment measurability for `W r - W t₀`. -/
theorem measurable_shift_bmInc {Ω : Type*} {d : ℕ}
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (t₀ : ℝ≥0) {r : ℝ} (hr : (t₀ : ℝ) ≤ r) :
    Measurable[MeasurableSpace.comap
      (fun ω (s : ℝ≥0) ↦ W (t₀ + s : ℝ) ω - W t₀ ω) inferInstance]
      (fun ω ↦ W r ω - W t₀ ω) := by
  have heq : (fun ω ↦ W r ω - W t₀ ω) =
      (fun f : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ f (r - t₀).toNNReal) ∘
        (fun ω (s : ℝ≥0) ↦ W (t₀ + s : ℝ) ω - W t₀ ω) := by
    ext ω; simp [Real.coe_toNNReal _ (sub_nonneg.mpr hr)]
  rw [heq]
  exact (measurable_pi_apply (r - t₀).toNNReal).comp (measurable_iff_comap_le.mpr le_rfl)

/-- Initial independence `(x₀, v₀) ⟂ W` from `ℱ 0`-measurability of `(x₀, v₀)`. -/
theorem indepFun_init_of_filtered {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hW : IsFilteredStandardBrownianVec ℱ W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} (hx₀ : Measurable[ℱ 0] x₀)
    (hv₀ : Measurable[ℱ 0] v₀) :
    IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P := by
  have h0 := hW.indep_shift 0
  have h0' : Indep (.comap (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) inferInstance) (ℱ 0) P := by
    simpa only [NNReal.coe_zero, zero_add, hW.init_zero, sub_zero] using h0
  exact (IndepFun_iff_Indep _ _ _).mpr
    (indep_of_indep_of_le_right h0' (hx₀.prodMk hv₀).comap_le).symm

/-- Stationary `L_4` position displacement bound `‖x_r - x_{t₀}‖_4 ≤ (r - t₀) 3^{1/4} √(u d)`. -/
theorem lpNorm_uldPos_sub_L4_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ r : ℝ} (ht₀ : 0 ≤ t₀) (hr : t₀ ≤ r) :
    MemLp (fun ω ↦ uldPos f γ u W x₀ v₀ r ω - uldPos f γ u W x₀ v₀ t₀ ω) 4 P ∧
      lpNorm (fun ω ↦ uldPos f γ u W x₀ v₀ r ω - uldPos f γ u W x₀ v₀ t₀ ω) 4 P ≤
        (r - t₀) * (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d) := by
  have h := lpNorm_uldPos_sub_le ha1 ha2 hγ hu hW hz₀ hind ht₀ hr (p := 2) (by omega)
  norm_num [show Nat.doubleFactorial (2 * 2 - 1) = 3 by decide] at h ⊢
  exact h

/-- Stationary `L_4` momentum displacement bound `‖v_r - v_{t₀}‖_4` for `0 ≤ r - t₀ ≤ 1`. -/
theorem lpNorm_uldVel_sub_L4_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ r : ℝ} (ht₀ : 0 ≤ t₀) (hr : t₀ ≤ r) (_hr1 : r - t₀ ≤ 1) :
    MemLp (fun ω ↦ uldVel f γ u W x₀ v₀ r ω - uldVel f γ u W x₀ v₀ t₀ ω) 4 P ∧
      lpNorm (fun ω ↦ uldVel f γ u W x₀ v₀ r ω - uldVel f γ u W x₀ v₀ t₀ ω) 4 P ≤
        (3 : ℝ) ^ (1 / 4 : ℝ) * (γ * Real.sqrt u + u * Real.sqrt M₁ + uldSigma γ u) *
          Real.sqrt (r - t₀) * Real.sqrt d := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨x₀', v₀', hx₀', hv₀', hz₀', hind', hae⟩ :=
    exists_measurable_uld_version (γ := γ) (u := u) hW hz₀ hind
  let x' := uldPos f γ u W x₀' v₀'
  let v' := uldVel f γ u W x₀' v₀'
  have hsol' := solvesULD_uldPos_uldVel r ha2 γ u hW.continuous_path x₀' v₀'
  have hx_c : ∀ ω, ContinuousOn (fun s ↦ x' s ω) (Icc t₀ r) := fun ω ↦
    (continuous_uldPos f γ u hW.continuous_path x₀' v₀' ω).continuousOn
  have hv_c : ∀ ω, ContinuousOn (fun s ↦ v' s ω) (Icc t₀ r) := fun ω ↦
    (continuous_uldVel f γ u hW.continuous_path x₀' v₀' ω).continuousOn
  have hg_c : ∀ ω, ContinuousOn (fun s ↦ gradient f (x' s ω)) (Icc t₀ r) := fun ω ↦
    ha2.continuous_gradient.comp_continuousOn (hx_c ω)
  have hx_m : ∀ s ∈ Icc t₀ r, Measurable (x' s) := fun s hs ↦
    measurable_uldPos ha2 γ u hW.continuous_path (fun t ↦ hW.measurable_eval t) hx₀' hv₀'
      (ht₀.trans hs.1)
  have hv_m : ∀ s ∈ Icc t₀ r, Measurable (v' s) := fun s hs ↦
    measurable_uldVel ha2 γ u hW.continuous_path (fun t ↦ hW.measurable_eval t) hx₀' hv₀'
      (ht₀.trans hs.1)
  have hg_m : ∀ s ∈ Icc t₀ r, Measurable (fun ω ↦ gradient f (x' s ω)) := fun s hs ↦
    ha2.continuous_gradient.measurable.comp (hx_m s hs)
  have hv_mem4 : ∀ s ∈ Icc t₀ r, MemLp (v' s) 4 P := fun s hs ↦
    (uld_pos_grad_memLp ha1 ha2 hγ hu hW hz₀' hind' (ht₀.trans hs.1) (p := 2) (by omega)).1
  have hg_mem4 : ∀ s ∈ Icc t₀ r, MemLp (fun ω ↦ gradient f (x' s ω)) 4 P := fun s hs ↦
    (uld_pos_grad_memLp ha1 ha2 hγ hu hW hz₀' hind' (ht₀.trans hs.1) (p := 2) (by omega)).2.2
  have hiv := primitive_pow_bound hr (by norm_num) ENNReal.ofNat_ne_top hv_c hv_m hv_mem4 0
    ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d)) fun s hs ↦ by
      simpa using global_lp_bounds_v_four ha1 ha2 hγ hu hW hz₀' hind' (ht₀.trans hs.1)
  have hig := primitive_pow_bound hr (by norm_num) ENNReal.ofNat_ne_top hg_c hg_m hg_mem4 0
    ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (M₁ * d)) fun s hs ↦ by
      simpa using global_lp_bounds_nabla_f_four ha1 ha2 hγ hu hW hz₀' hind' (ht₀.trans hs.1)
  have hrm := right_mem_Icc.mpr hr
  have hv_int := lpNorm_memLp_smul γ (hiv.2.2.1 r hrm) (hiv.2.2.2 r hrm)
  have hg_int := lpNorm_memLp_smul u (hig.2.2.1 r hrm) (hig.2.2.2 r hrm)
  have hw_term : MemLp (fun ω ↦ uldSigma γ u • (W r ω - W t₀ ω)) 4 P ∧
      lpNorm (fun ω ↦ uldSigma γ u • (W r ω - W t₀ ω)) 4 P ≤
        uldSigma γ u * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (d * (r - t₀))) := by
    rcases eq_or_lt_of_le hr with rfl | hlt_r
    · have h0 : (fun ω ↦ uldSigma γ u • (W t₀ ω - W t₀ ω)) = 0 := by ext ω; simp
      rw [h0]; exact ⟨MemLp.zero, by simp⟩
    · let t₀nn : ℝ≥0 := ⟨t₀, ht₀⟩
      have ht₀_eq : (t₀nn : ℝ) = t₀ := NNReal.coe_mk t₀ ht₀
      have hw4 := memLp_bmW hW t₀nn hlt_r 4
      have hwb := lpNorm_bmW_le hW t₀nn hlt_r (p := 2) (by omega)
      norm_num [show Nat.doubleFactorial (2 * 2 - 1) = 3 by decide] at hwb hw4
      have hs := lpNorm_memLp_smul (uldSigma γ u) hw4 hwb
      rw [abs_of_nonneg uldSigma_nonneg, ht₀_eq] at hs
      have hbm_eq : (fun ω ↦ uldSigma γ u • (W r ω - W t₀ ω)) =
          fun ω ↦ uldSigma γ u • bmW W t₀nn r ω :=
        funext fun ω ↦ by rw [bmW_eq, ht₀_eq]
      rw [hbm_eq, Real.sqrt_mul (Nat.cast_nonneg d)]
      exact hs
  have h1 := lpNorm_memLp_sub (by norm_num : (1 : ℝ≥0∞) ≤ 4) (lpNorm_memLp_neg hv_int.1 hv_int.2).1
    hg_int.1 (lpNorm_memLp_neg hv_int.1 hv_int.2).2 hg_int.2
  have h2 := lpNorm_memLp_add (by norm_num : (1 : ℝ≥0∞) ≤ 4) h1.1 hw_term.1 h1.2 hw_term.2
  let G : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    (-(γ • ∫ s in t₀..r, v' s ω) - u • ∫ s in t₀..r, gradient f (x' s ω)) +
      uldSigma γ u • (W r ω - W t₀ ω)
  change MemLp G 4 P ∧ lpNorm G 4 P ≤ _ at h2
  have heq : G =ᵐ[P] fun ω ↦ uldVel f γ u W x₀ v₀ r ω - uldVel f γ u W x₀ v₀ t₀ ω :=
    hae.mono fun ω hω ↦ by
      have hveq := hsol'.vel_sub_eq ha2 ht₀ hr le_rfl ω
      rw [← uldSigma_eq_langevinSigma] at hveq
      dsimp only [G, x', v']
      rw [(hω r).2, (hω t₀).2, hveq]
      module
  refine ⟨h2.1.ae_eq heq, ?_⟩
  rw [show lpNorm (fun ω ↦ uldVel f γ u W x₀ v₀ r ω - uldVel f γ u W x₀ v₀ t₀ ω) 4 P =
      lpNorm G 4 P by simp only [lpNorm, eLpNorm_congr_ae heq]]
  refine h2.2.trans ?_
  have hr0 : 0 ≤ r - t₀ := sub_nonneg.mpr hr
  have hrt_le : r - t₀ ≤ Real.sqrt (r - t₀) := by
    rw [Real.le_sqrt (by positivity) hr0]
    nlinarith
  have hM1 := ha2.nonneg
  have hσ : 0 ≤ uldSigma γ u := uldSigma_nonneg
  have hrt3 : (0 : ℝ) ≤ (3 : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hc1 : |γ| * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d) / (↑0 + 1) * (r - t₀) ^ (0 + 1)) ≤
      (3 : ℝ) ^ (1 / 4 : ℝ) * (γ * Real.sqrt u) * Real.sqrt (r - t₀) * Real.sqrt d := by
    rw [abs_of_nonneg hγ, Real.sqrt_mul hu.le]; norm_num
    calc γ * ((3 : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt u * Real.sqrt d) * (r - t₀))
        = (3 : ℝ) ^ (1 / 4 : ℝ) * (γ * Real.sqrt u) * (r - t₀) * Real.sqrt d := by ring
      _ ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * (γ * Real.sqrt u) * Real.sqrt (r - t₀) * Real.sqrt d := by
          gcongr
  have hc2 : |u| * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (M₁ * d) / (↑0 + 1) * (r - t₀) ^ (0 + 1)) ≤
      (3 : ℝ) ^ (1 / 4 : ℝ) * (u * Real.sqrt M₁) * Real.sqrt (r - t₀) * Real.sqrt d := by
    rw [abs_of_pos hu, Real.sqrt_mul hM1]; norm_num
    calc u * ((3 : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt M₁ * Real.sqrt d) * (r - t₀))
        = (3 : ℝ) ^ (1 / 4 : ℝ) * (u * Real.sqrt M₁) * (r - t₀) * Real.sqrt d := by ring
      _ ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * (u * Real.sqrt M₁) * Real.sqrt (r - t₀) * Real.sqrt d := by
          gcongr
  have hc3 : uldSigma γ u * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (d * (r - t₀))) =
      (3 : ℝ) ^ (1 / 4 : ℝ) * uldSigma γ u * Real.sqrt (r - t₀) * Real.sqrt d := by
    rw [Real.sqrt_mul (Nat.cast_nonneg d)]; ring
  linarith

/-- Monotonicity `h ^ 4 ≤ h ^ (3.5 : ℝ)` for `0 ≤ h ≤ 1`. -/
theorem h3_half_le_of_le_one {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    h ^ 4 ≤ h ^ (3.5 : ℝ) := by
  rcases eq_or_lt_of_le hh0 with rfl | hp
  · norm_num
  · have h4 : h ^ (4 : ℕ) = h ^ (3.5 : ℝ) * h ^ (0.5 : ℝ) := by
      rw [← Real.rpow_natCast, show ((4 : ℕ) : ℝ) = 3.5 + 0.5 by norm_num, Real.rpow_add hp]
    have h05 : h ^ (0.5 : ℝ) ≤ 1 := Real.rpow_le_one hh0 hh1 (by norm_num)
    rw [h4]
    exact (mul_le_mul_of_nonneg_left h05 (by positivity)).trans_eq (mul_one _)

/-- Phase-space `L_2` triangle bound `lpNorm (phasePack ∘ (X, V)) 2 P ≤ ‖X‖₂ + ‖V‖₂`. -/
theorem lpNorm_phasePack_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X V : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 P) (hV : MemLp V 2 P) :
    MemLp (fun ω ↦ phasePack d (X ω, V ω)) 2 P ∧
      lpNorm (fun ω ↦ phasePack d (X ω, V ω)) 2 P ≤ lpNorm X 2 P + lpNorm V 2 P := by
  have h1 : MemLp (fun ω ↦ phasePack d (X ω, 0)) 2 P ∧
      lpNorm (fun ω ↦ phasePack d (X ω, 0)) 2 P ≤ lpNorm X 2 P := by
    have hm : AEStronglyMeasurable (fun ω ↦ phasePack d (X ω, 0)) P :=
      ((phasePack d).continuous.measurable.comp_aemeasurable
        (hX.aestronglyMeasurable.aemeasurable.prodMk aemeasurable_const)).aestronglyMeasurable
    have hmem : MemLp (fun ω ↦ phasePack d (X ω, 0)) 2 P :=
      hX.norm.mono' hm (.of_forall fun ω ↦ by
        have := norm_phasePack_sq (X ω) 0; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero] at this
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp this).le)
    refine ⟨hmem, ?_⟩
    exact (lpNorm_mono_real hX.norm fun ω ↦ by
      have := norm_phasePack_sq (X ω) 0; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero] at this
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp this).le).trans_eq
        (lpNorm_norm hX.aestronglyMeasurable 2)
  have h2 : MemLp (fun ω ↦ phasePack d (0, V ω)) 2 P ∧
      lpNorm (fun ω ↦ phasePack d (0, V ω)) 2 P ≤ lpNorm V 2 P := by
    have hm : AEStronglyMeasurable (fun ω ↦ phasePack d (0, V ω)) P :=
      ((phasePack d).continuous.measurable.comp_aemeasurable
        (aemeasurable_const.prodMk hV.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
    have hmem : MemLp (fun ω ↦ phasePack d (0, V ω)) 2 P :=
      hV.norm.mono' hm (.of_forall fun ω ↦ by
        have := norm_phasePack_sq 0 (V ω); simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, zero_add] at this
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp this).le)
    refine ⟨hmem, ?_⟩
    exact (lpNorm_mono_real hV.norm fun ω ↦ by
      have := norm_phasePack_sq 0 (V ω); simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add] at this
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp this).le).trans_eq
        (lpNorm_norm hV.aestronglyMeasurable 2)
  have hsum := lpNorm_memLp_add one_le_two h1.1 h2.1 h1.2 h2.2
  have heq : (fun ω ↦ phasePack d (X ω, 0) + phasePack d (0, V ω)) =
      fun ω ↦ phasePack d (X ω, V ω) := by
    ext ω i; simp [← map_add]
  rw [heq] at hsum
  exact hsum

/-- Phase-space Bochner expectation triangle bound `‖∫ phasePack d (X, V)‖ ≤ ‖∫ X‖ + ‖∫ V‖`. -/
theorem norm_integral_phasePack_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X V : Ω → EuclideanSpace ℝ (Fin d)} (hX : Integrable X P) (hV : Integrable V P) :
    ‖∫ ω, phasePack d (X ω, V ω) ∂P‖ ≤ ‖∫ ω, X ω ∂P‖ + ‖∫ ω, V ω ∂P‖ := by
  change ‖∫ ω, (phasePack d).toContinuousLinearMap (X ω, V ω) ∂P‖ ≤ _
  rw [(phasePack d).toContinuousLinearMap.integral_comp_comm (hX.prodMk hV)]
  have hpair : ∫ ω, (X ω, V ω) ∂P = (∫ ω, X ω ∂P, ∫ ω, V ω ∂P) := Prod.ext
    (((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))).integral_comp_comm (hX.prodMk hV)).symm)
    (((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))).integral_comp_comm (hX.prodMk hV)).symm)
  rw [hpair]
  exact norm_phasePack_le _ _

end LocalErrorHelpers

/-! ### Order 1 and Order 2 Local Error Bounds (`thm:local_error_bounds_app`,
    `thm:conditional_local_error_bounds_app`, `thm:local_error_bounds`) -/

section LocalErrorOrdersOneTwo

/-- First-order one-step position and momentum local strong and weak error bounds
(`eq:position_momentum_strong_error_bounds_1`, `eq:position_momentum_weak_error_bounds_1`). -/
theorem local_error_bounds_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    let h := t₁ - t₀
    let Xh := fun ω ↦ (quicsortNext f γ u h (uldPos f γ u W x₀ v₀ t₀ ω)
      (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).1
    let Vh := fun ω ↦ (quicsortNext f γ u h (uldPos f γ u W x₀ v₀ t₀ ω)
      (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).2
    (MemLp (fun ω ↦ Xh ω - uldPos f γ u W x₀ v₀ t₁ ω) 2 P ∧
      lpNorm (fun ω ↦ Xh ω - uldPos f γ u W x₀ v₀ t₁ ω) 2 P ≤
        localStrongCX1 γ u M₁ * Real.sqrt d * h ^ 2) ∧
    (MemLp (fun ω ↦ Vh ω - uldVel f γ u W x₀ v₀ t₁ ω) 2 P ∧
      lpNorm (fun ω ↦ Vh ω - uldVel f γ u W x₀ v₀ t₁ ω) 2 P ≤
        localStrongCV1 γ u M₁ * Real.sqrt d * h ^ 2) ∧
    ‖∫ ω, (Xh ω - uldPos f γ u W x₀ v₀ t₁ ω) ∂P‖ ≤
      localWeakCX1 γ u M₁ * Real.sqrt d * h ^ 2 ∧
    ‖∫ ω, (Vh ω - uldVel f γ u W x₀ v₀ t₁ ω) ∂P‖ ≤
      localWeakCV1 γ u M₁ * Real.sqrt d * h ^ 2 := by
  intro h Xh Vh
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hqX, hqV⟩ :=
    quicsort_remainder_strong_bounds_one ha1 ha2 hγ hu hW hz₀ hind ht₀ hlt hh1
  obtain ⟨huX, huV⟩ :=
    uld_remainder_strong_bounds_one ha1 ha2 hγ hu hW hz₀ hind ht₀ hlt.le
  have hX_eq : (fun ω ↦ Xh ω - uldPos f γ u W x₀ v₀ t₁ ω) = fun ω ↦
      quicsortRemX1 f γ u h (uldPos f γ u W x₀ v₀ t₀ ω) (uldVel f γ u W x₀ v₀ t₀ ω)
        (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω) -
      uldRemX1 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
        (fun r ↦ uldVel f γ u W x₀ v₀ r ω) := by
    funext ω
    dsimp only [Xh, h]
    rw [quicsortNext_fst, quicsortXNext_brownian_taylor_one f γ u hW hlt,
      uldPos_expansion_1 ha2 γ u hW.continuous_path x₀ v₀ ht₀ hlt.le,
      ← uldSigma_eq_langevinSigma]
    module
  have hV_eq : (fun ω ↦ Vh ω - uldVel f γ u W x₀ v₀ t₁ ω) = fun ω ↦
      quicsortRemV1 f γ u h (uldPos f γ u W x₀ v₀ t₀ ω) (uldVel f γ u W x₀ v₀ t₀ ω)
        (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω) -
      uldRemV1 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
        (fun r ↦ uldVel f γ u W x₀ v₀ r ω) := by
    funext ω
    dsimp only [Vh, h]
    rw [quicsortNext_snd, quicsortVNext_brownian_taylor_one f γ u hW hlt,
      uldVel_expansion_1 ha2 γ u hW.continuous_path x₀ v₀ ht₀ hlt.le,
      ← uldSigma_eq_langevinSigma, bmW_eq]
    module
  have hsX := lpNorm_memLp_sub one_le_two hqX.1 huX.1 hqX.2 huX.2
  have hsV := lpNorm_memLp_sub one_le_two hqV.1 huV.1 hqV.2 huV.2
  rw [← hX_eq] at hsX
  rw [← hV_eq] at hsV
  have hsX' : MemLp (fun ω ↦ Xh ω - uldPos f γ u W x₀ v₀ t₁ ω) 2 P ∧
      lpNorm (fun ω ↦ Xh ω - uldPos f γ u W x₀ v₀ t₁ ω) 2 P ≤
        localStrongCX1 γ u M₁ * Real.sqrt d * h ^ 2 :=
    ⟨hsX.1, hsX.2.trans_eq (by rw [localStrongCX1_def]; ring)⟩
  have hsV' : MemLp (fun ω ↦ Vh ω - uldVel f γ u W x₀ v₀ t₁ ω) 2 P ∧
      lpNorm (fun ω ↦ Vh ω - uldVel f γ u W x₀ v₀ t₁ ω) 2 P ≤
        localStrongCV1 γ u M₁ * Real.sqrt d * h ^ 2 :=
    ⟨hsV.1, hsV.2.trans_eq (by rw [localStrongCV1_def]; ring)⟩
  refine ⟨hsX', hsV', ?_, ?_⟩
  · exact (norm_integral_le_lpNorm_two hsX'.1).trans
      (hsX'.2.trans_eq (by rw [localStrongCX1_def, localWeakCX1_def]))
  · exact (norm_integral_le_lpNorm_two hsV'.1).trans
      (hsV'.2.trans_eq (by rw [localStrongCV1_def, localWeakCV1_def]))

/-- Filtered order-1 conditional `L_2` local error bounds
(`eq:position_momentum_L2_weak_error_bounds_1`). -/
theorem conditional_local_error_bounds_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsFilteredStandardBrownianVec ℱ W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hx₀ : Measurable[ℱ 0] x₀) (hv₀ : Measurable[ℱ 0] v₀)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    let h := t₁ - t₀
    let Xh := fun ω ↦ (quicsortNext f γ u h (uldPos f γ u W x₀ v₀ t₀ ω)
      (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).1
    let Vh := fun ω ↦ (quicsortNext f γ u h (uldPos f γ u W x₀ v₀ t₀ ω)
      (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).2
    (MemLp P[fun ω ↦ Xh ω - uldPos f γ u W x₀ v₀ t₁ ω | ℱ t₀] 2 P ∧
      lpNorm P[fun ω ↦ Xh ω - uldPos f γ u W x₀ v₀ t₁ ω | ℱ t₀] 2 P ≤
        localWeakCX1 γ u M₁ * Real.sqrt d * h ^ 2) ∧
    (MemLp P[fun ω ↦ Vh ω - uldVel f γ u W x₀ v₀ t₁ ω | ℱ t₀] 2 P ∧
      lpNorm P[fun ω ↦ Vh ω - uldVel f γ u W x₀ v₀ t₁ ω | ℱ t₀] 2 P ≤
        localWeakCV1 γ u M₁ * Real.sqrt d * h ^ 2) := by
  have hind := indepFun_init_of_filtered hW hx₀ hv₀
  obtain ⟨hsX, hsV, _, _⟩ := local_error_bounds_one ha1 ha2 hγ hu hW.toIsStandardBrownianVec
    hz₀ hind t₀.coe_nonneg hlt hh1
  exact ⟨⟨hsX.1.condExp one_le_two, (hsX.1.lpNorm_condExp_le_lpNorm one_le_two).trans
      (hsX.2.trans_eq (by rw [localStrongCX1_def, localWeakCX1_def]))⟩,
    ⟨hsV.1.condExp one_le_two, (hsV.1.lpNorm_condExp_le_lpNorm one_le_two).trans
      (hsV.2.trans_eq (by rw [localStrongCV1_def, localWeakCV1_def]))⟩⟩

/-- Joint phase-space order-1 local error bounds (`thm:local_error_bounds`, order 1). -/
theorem local_error_phase_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsFilteredStandardBrownianVec ℱ W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hx₀ : Measurable[ℱ 0] x₀) (hv₀ : Measurable[ℱ 0] v₀)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    let h := t₁ - t₀
    let err := fun ω ↦ phasePack d
      ((quicsortNext f γ u h (uldPos f γ u W x₀ v₀ t₀ ω) (uldVel f γ u W x₀ v₀ t₀ ω)
          (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).1 - uldPos f γ u W x₀ v₀ t₁ ω,
        (quicsortNext f γ u h (uldPos f γ u W x₀ v₀ t₀ ω) (uldVel f γ u W x₀ v₀ t₀ ω)
          (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).2 - uldVel f γ u W x₀ v₀ t₁ ω)
    (MemLp err 2 P ∧ lpNorm err 2 P ≤
      (localStrongCX1 γ u M₁ + localStrongCV1 γ u M₁) * Real.sqrt d * h ^ 2) ∧
    ‖∫ ω, err ω ∂P‖ ≤ (localWeakCX1 γ u M₁ + localWeakCV1 γ u M₁) * Real.sqrt d * h ^ 2 ∧
    (MemLp P[err | ℱ t₀] 2 P ∧ lpNorm P[err | ℱ t₀] 2 P ≤
      (localWeakCX1 γ u M₁ + localWeakCV1 γ u M₁) * Real.sqrt d * h ^ 2) := by
  intro h err
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hind := indepFun_init_of_filtered hW hx₀ hv₀
  obtain ⟨hsX, hsV, hwX, hwV⟩ := local_error_bounds_one ha1 ha2 hγ hu hW.toIsStandardBrownianVec
    hz₀ hind t₀.coe_nonneg hlt hh1
  have hp := lpNorm_phasePack_le hsX.1 hsV.1
  have hs : MemLp err 2 P ∧ lpNorm err 2 P ≤
      (localStrongCX1 γ u M₁ + localStrongCV1 γ u M₁) * Real.sqrt d * h ^ 2 :=
    ⟨hp.1, hp.2.trans ((add_le_add hsX.2 hsV.2).trans_eq (by dsimp only [h]; ring))⟩
  have hw : ‖∫ ω, err ω ∂P‖ ≤
      (localWeakCX1 γ u M₁ + localWeakCV1 γ u M₁) * Real.sqrt d * h ^ 2 :=
    (norm_integral_phasePack_le (hsX.1.integrable one_le_two)
      (hsV.1.integrable one_le_two)).trans
        ((add_le_add hwX hwV).trans_eq (by dsimp only [h]; ring))
  have hc : MemLp P[err | ℱ t₀] 2 P ∧ lpNorm P[err | ℱ t₀] 2 P ≤
      (localWeakCX1 γ u M₁ + localWeakCV1 γ u M₁) * Real.sqrt d * h ^ 2 := by
    refine ⟨hs.1.condExp one_le_two,
      (hs.1.lpNorm_condExp_le_lpNorm one_le_two).trans (hs.2.trans_eq ?_)⟩
    rw [localStrongCX1_def, localWeakCX1_def, localStrongCV1_def, localWeakCV1_def]
  exact ⟨hs, hw, hc⟩

/-- Second-order one-step position and momentum local strong and weak error bounds
(`eq:position_momentum_strong_error_bounds_2`, `eq:position_momentum_weak_error_bounds_2`). -/
theorem local_error_bounds_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f) (ha3 : HasPotentialA3 M₂ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    let h := t₁ - t₀
    let Xh := fun ω ↦ (quicsortNext f γ u h (uldPos f γ u W x₀ v₀ t₀ ω)
      (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).1
    let Vh := fun ω ↦ (quicsortNext f γ u h (uldPos f γ u W x₀ v₀ t₀ ω)
      (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).2
    (MemLp (fun ω ↦ Xh ω - uldPos f γ u W x₀ v₀ t₁ ω) 2 P ∧
      lpNorm (fun ω ↦ Xh ω - uldPos f γ u W x₀ v₀ t₁ ω) 2 P ≤
        localStrongCX2 γ u M₁ * Real.sqrt d * h ^ 3) ∧
    (MemLp (fun ω ↦ Vh ω - uldVel f γ u W x₀ v₀ t₁ ω) 2 P ∧
      lpNorm (fun ω ↦ Vh ω - uldVel f γ u W x₀ v₀ t₁ ω) 2 P ≤
        localStrongCV2 γ u M₁ M₂ * d * h ^ 3) ∧
    ‖∫ ω, (Xh ω - uldPos f γ u W x₀ v₀ t₁ ω) ∂P‖ ≤
      localWeakCX2 γ u M₁ * Real.sqrt d * h ^ 3 ∧
    ‖∫ ω, (Vh ω - uldVel f γ u W x₀ v₀ t₁ ω) ∂P‖ ≤
      localWeakCV2 γ u M₁ M₂ * d * h ^ 3 := by
  intro h Xh Vh
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hqX, hqV⟩ :=
    quicsort_remainder_strong_bounds_two ha1 ha2 ha3 hγ hu hW hz₀ hind ht₀ hlt hh1
  obtain ⟨huX, huV⟩ :=
    uld_remainder_strong_bounds_two ha1 ha2 ha3 hγ hu hW hz₀ hind ht₀ hlt.le
  have hX_eq : (fun ω ↦ Xh ω - uldPos f γ u W x₀ v₀ t₁ ω) = fun ω ↦
      quicsortRemX2 f γ u h (uldPos f γ u W x₀ v₀ t₀ ω) (uldVel f γ u W x₀ v₀ t₀ ω)
        (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω) -
      uldRemX2 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
        (fun r ↦ uldVel f γ u W x₀ v₀ r ω) := by
    funext ω
    dsimp only [Xh, h]
    rw [quicsortNext_fst, quicsortXNext_brownian_taylor_two f γ u hW hlt,
      uldPos_expansion_2 ha2 ha3 γ u hW.continuous_path x₀ v₀ ht₀ hlt.le,
      ← uldSigma_eq_langevinSigma]
    module
  have hV_eq : (fun ω ↦ Vh ω - uldVel f γ u W x₀ v₀ t₁ ω) = fun ω ↦
      quicsortRemV2 f γ u h (uldPos f γ u W x₀ v₀ t₀ ω) (uldVel f γ u W x₀ v₀ t₀ ω)
        (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω) -
      uldRemV2 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
        (fun r ↦ uldVel f γ u W x₀ v₀ r ω) := by
    funext ω
    dsimp only [Vh, h]
    rw [quicsortNext_snd, quicsortVNext_brownian_taylor_two ha3 γ u hW hlt,
      uldVel_expansion_2 ha2 ha3 γ u hW.continuous_path x₀ v₀ ht₀ hlt.le,
      ← uldSigma_eq_langevinSigma, bmW_eq]
    module
  have hsX := lpNorm_memLp_sub one_le_two hqX.1 huX.1 hqX.2 huX.2
  have hsV := lpNorm_memLp_sub one_le_two hqV.1 huV.1 hqV.2 huV.2
  rw [← hX_eq] at hsX
  rw [← hV_eq] at hsV
  have hsX' : MemLp (fun ω ↦ Xh ω - uldPos f γ u W x₀ v₀ t₁ ω) 2 P ∧
      lpNorm (fun ω ↦ Xh ω - uldPos f γ u W x₀ v₀ t₁ ω) 2 P ≤
        localStrongCX2 γ u M₁ * Real.sqrt d * h ^ 3 :=
    ⟨hsX.1, hsX.2.trans_eq (by rw [localStrongCX2_def]; ring)⟩
  have hsV' : MemLp (fun ω ↦ Vh ω - uldVel f γ u W x₀ v₀ t₁ ω) 2 P ∧
      lpNorm (fun ω ↦ Vh ω - uldVel f γ u W x₀ v₀ t₁ ω) 2 P ≤
        localStrongCV2 γ u M₁ M₂ * d * h ^ 3 :=
    ⟨hsV.1, hsV.2.trans_eq (by rw [localStrongCV2_def]; ring)⟩
  refine ⟨hsX', hsV', ?_, ?_⟩
  · exact (norm_integral_le_lpNorm_two hsX'.1).trans
      (hsX'.2.trans_eq (by rw [localStrongCX2_def, localWeakCX2_def]))
  · exact (norm_integral_le_lpNorm_two hsV'.1).trans
      (hsV'.2.trans_eq (by rw [localStrongCV2_def, localWeakCV2_def]))

/-- Filtered order-2 conditional `L_2` local error bounds
(`eq:position_momentum_L2_weak_error_bounds_2`). -/
theorem conditional_local_error_bounds_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f) (ha3 : HasPotentialA3 M₂ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsFilteredStandardBrownianVec ℱ W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hx₀ : Measurable[ℱ 0] x₀) (hv₀ : Measurable[ℱ 0] v₀)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    let h := t₁ - t₀
    let Xh := fun ω ↦ (quicsortNext f γ u h (uldPos f γ u W x₀ v₀ t₀ ω)
      (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).1
    let Vh := fun ω ↦ (quicsortNext f γ u h (uldPos f γ u W x₀ v₀ t₀ ω)
      (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).2
    (MemLp P[fun ω ↦ Xh ω - uldPos f γ u W x₀ v₀ t₁ ω | ℱ t₀] 2 P ∧
      lpNorm P[fun ω ↦ Xh ω - uldPos f γ u W x₀ v₀ t₁ ω | ℱ t₀] 2 P ≤
        localWeakCX2 γ u M₁ * Real.sqrt d * h ^ 3) ∧
    (MemLp P[fun ω ↦ Vh ω - uldVel f γ u W x₀ v₀ t₁ ω | ℱ t₀] 2 P ∧
      lpNorm P[fun ω ↦ Vh ω - uldVel f γ u W x₀ v₀ t₁ ω | ℱ t₀] 2 P ≤
        localWeakCV2 γ u M₁ M₂ * d * h ^ 3) := by
  have hind := indepFun_init_of_filtered hW hx₀ hv₀
  obtain ⟨hsX, hsV, _, _⟩ := local_error_bounds_two ha1 ha2 ha3 hγ hu
    hW.toIsStandardBrownianVec hz₀ hind t₀.coe_nonneg hlt hh1
  exact ⟨⟨hsX.1.condExp one_le_two, (hsX.1.lpNorm_condExp_le_lpNorm one_le_two).trans
      (hsX.2.trans_eq (by rw [localStrongCX2_def, localWeakCX2_def]))⟩,
    ⟨hsV.1.condExp one_le_two, (hsV.1.lpNorm_condExp_le_lpNorm one_le_two).trans
      (hsV.2.trans_eq (by rw [localStrongCV2_def, localWeakCV2_def]))⟩⟩

/-- Joint phase-space order-2 local error bounds (`thm:local_error_bounds`, order 2). -/
theorem local_error_phase_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f) (ha3 : HasPotentialA3 M₂ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsFilteredStandardBrownianVec ℱ W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hx₀ : Measurable[ℱ 0] x₀) (hv₀ : Measurable[ℱ 0] v₀)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    let h := t₁ - t₀
    let err := fun ω ↦ phasePack d
      ((quicsortNext f γ u h (uldPos f γ u W x₀ v₀ t₀ ω) (uldVel f γ u W x₀ v₀ t₀ ω)
          (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).1 - uldPos f γ u W x₀ v₀ t₁ ω,
        (quicsortNext f γ u h (uldPos f γ u W x₀ v₀ t₀ ω) (uldVel f γ u W x₀ v₀ t₀ ω)
          (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).2 - uldVel f γ u W x₀ v₀ t₁ ω)
    (MemLp err 2 P ∧ lpNorm err 2 P ≤
      (localStrongCX2 γ u M₁ + localStrongCV2 γ u M₁ M₂) * d * h ^ 3) ∧
    ‖∫ ω, err ω ∂P‖ ≤ (localWeakCX2 γ u M₁ + localWeakCV2 γ u M₁ M₂) * d * h ^ 3 ∧
    (MemLp P[err | ℱ t₀] 2 P ∧ lpNorm P[err | ℱ t₀] 2 P ≤
      (localWeakCX2 γ u M₁ + localWeakCV2 γ u M₁ M₂) * d * h ^ 3) := by
  intro h err
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hind := indepFun_init_of_filtered hW hx₀ hv₀
  obtain ⟨hsX, hsV, hwX, hwV⟩ := local_error_bounds_two ha1 ha2 ha3 hγ hu
    hW.toIsStandardBrownianVec hz₀ hind t₀.coe_nonneg hlt hh1
  have hsd := sqrt_nat_le_cast d
  have hh0 : 0 ≤ h ^ 3 := pow_nonneg (sub_pos.mpr hlt).le 3
  have hcX : 0 ≤ localStrongCX2 γ u M₁ := (localStrongCX2_pos hγ hu ha2.nonneg).le
  have hX_d : lpNorm (fun ω ↦ (quicsortNext f γ u h (uldPos f γ u W x₀ v₀ t₀ ω)
        (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).1 -
        uldPos f γ u W x₀ v₀ t₁ ω) 2 P ≤
      localStrongCX2 γ u M₁ * d * h ^ 3 := by
    dsimp only [h]; exact hsX.2.trans (by gcongr)
  have hwX_d : ‖∫ ω, ((quicsortNext f γ u h (uldPos f γ u W x₀ v₀ t₀ ω)
        (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).1 -
        uldPos f γ u W x₀ v₀ t₁ ω) ∂P‖ ≤
      localWeakCX2 γ u M₁ * d * h ^ 3 := by
    have hwc : 0 ≤ localWeakCX2 γ u M₁ := (localWeakCX2_pos hγ hu ha2.nonneg).le
    dsimp only [h]; exact hwX.trans (by gcongr)
  have hp := lpNorm_phasePack_le hsX.1 hsV.1
  have hs : MemLp err 2 P ∧ lpNorm err 2 P ≤
      (localStrongCX2 γ u M₁ + localStrongCV2 γ u M₁ M₂) * d * h ^ 3 :=
    ⟨hp.1, hp.2.trans ((add_le_add hX_d hsV.2).trans_eq (by dsimp only [h]; ring))⟩
  have hw : ‖∫ ω, err ω ∂P‖ ≤
      (localWeakCX2 γ u M₁ + localWeakCV2 γ u M₁ M₂) * d * h ^ 3 :=
    (norm_integral_phasePack_le (hsX.1.integrable one_le_two)
      (hsV.1.integrable one_le_two)).trans
        ((add_le_add hwX_d hwV).trans_eq (by dsimp only [h]; ring))
  have hc : MemLp P[err | ℱ t₀] 2 P ∧ lpNorm P[err | ℱ t₀] 2 P ≤
      (localWeakCX2 γ u M₁ + localWeakCV2 γ u M₁ M₂) * d * h ^ 3 := by
    refine ⟨hs.1.condExp one_le_two,
      (hs.1.lpNorm_condExp_le_lpNorm one_le_two).trans (hs.2.trans_eq ?_)⟩
    rw [localStrongCX2_def, localWeakCX2_def, localStrongCV2_def, localWeakCV2_def]
  exact ⟨hs, hw, hc⟩

/-- `SolvesULD` form of `local_error_bounds_one`. -/
theorem SolvesULD.local_error_bounds_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {T : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hsol : SolvesULD T f γ u W x₀ v₀ x v)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ < t₁) (hh1 : t₁ - t₀ ≤ 1) (ht₁ : t₁ ≤ T) :
    let h := t₁ - t₀
    let Xh := fun ω ↦ (quicsortNext f γ u h (x t₀ ω) (v t₀ ω)
      (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).1
    let Vh := fun ω ↦ (quicsortNext f γ u h (x t₀ ω) (v t₀ ω)
      (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).2
    (MemLp (fun ω ↦ Xh ω - x t₁ ω) 2 P ∧
      lpNorm (fun ω ↦ Xh ω - x t₁ ω) 2 P ≤ localStrongCX1 γ u M₁ * Real.sqrt d * h ^ 2) ∧
    (MemLp (fun ω ↦ Vh ω - v t₁ ω) 2 P ∧
      lpNorm (fun ω ↦ Vh ω - v t₁ ω) 2 P ≤ localStrongCV1 γ u M₁ * Real.sqrt d * h ^ 2) ∧
    ‖∫ ω, (Xh ω - x t₁ ω) ∂P‖ ≤ localWeakCX1 γ u M₁ * Real.sqrt d * h ^ 2 ∧
    ‖∫ ω, (Vh ω - v t₁ ω) ∂P‖ ≤ localWeakCV1 γ u M₁ * Real.sqrt d * h ^ 2 := by
  have hsol_flow := solvesULD_uldPos_uldVel T ha2 γ u hW.continuous_path x₀ v₀
  have h0 : t₀ ∈ Icc 0 T := ⟨ht₀, hlt.le.trans ht₁⟩
  have h1 : t₁ ∈ Icc 0 T := ⟨ht₀.trans hlt.le, ht₁⟩
  have hx0 : x t₀ = uldPos f γ u W x₀ v₀ t₀ :=
    funext fun ω ↦ (eqOn_of_solvesULD ha2 γ u hsol hsol_flow ω).1 h0
  have hv0 : v t₀ = uldVel f γ u W x₀ v₀ t₀ :=
    funext fun ω ↦ (eqOn_of_solvesULD ha2 γ u hsol hsol_flow ω).2 h0
  have hx1 : x t₁ = uldPos f γ u W x₀ v₀ t₁ :=
    funext fun ω ↦ (eqOn_of_solvesULD ha2 γ u hsol hsol_flow ω).1 h1
  have hv1 : v t₁ = uldVel f γ u W x₀ v₀ t₁ :=
    funext fun ω ↦ (eqOn_of_solvesULD ha2 γ u hsol hsol_flow ω).2 h1
  simpa only [hx0, hv0, hx1, hv1] using
    Papers.arxiv_2508_16485.local_error_bounds_one ha1 ha2 hγ hu hW hz₀ hind ht₀ hlt hh1

/-- `SolvesULD` form of `local_error_bounds_two`. -/
theorem SolvesULD.local_error_bounds_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {T : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f) (ha3 : HasPotentialA3 M₂ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hsol : SolvesULD T f γ u W x₀ v₀ x v)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ < t₁) (hh1 : t₁ - t₀ ≤ 1) (ht₁ : t₁ ≤ T) :
    let h := t₁ - t₀
    let Xh := fun ω ↦ (quicsortNext f γ u h (x t₀ ω) (v t₀ ω)
      (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).1
    let Vh := fun ω ↦ (quicsortNext f γ u h (x t₀ ω) (v t₀ ω)
      (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).2
    (MemLp (fun ω ↦ Xh ω - x t₁ ω) 2 P ∧
      lpNorm (fun ω ↦ Xh ω - x t₁ ω) 2 P ≤ localStrongCX2 γ u M₁ * Real.sqrt d * h ^ 3) ∧
    (MemLp (fun ω ↦ Vh ω - v t₁ ω) 2 P ∧
      lpNorm (fun ω ↦ Vh ω - v t₁ ω) 2 P ≤ localStrongCV2 γ u M₁ M₂ * d * h ^ 3) ∧
    ‖∫ ω, (Xh ω - x t₁ ω) ∂P‖ ≤ localWeakCX2 γ u M₁ * Real.sqrt d * h ^ 3 ∧
    ‖∫ ω, (Vh ω - v t₁ ω) ∂P‖ ≤ localWeakCV2 γ u M₁ M₂ * d * h ^ 3 := by
  have hsol_flow := solvesULD_uldPos_uldVel T ha2 γ u hW.continuous_path x₀ v₀
  have h0 : t₀ ∈ Icc 0 T := ⟨ht₀, hlt.le.trans ht₁⟩
  have h1 : t₁ ∈ Icc 0 T := ⟨ht₀.trans hlt.le, ht₁⟩
  have hx0 : x t₀ = uldPos f γ u W x₀ v₀ t₀ :=
    funext fun ω ↦ (eqOn_of_solvesULD ha2 γ u hsol hsol_flow ω).1 h0
  have hv0 : v t₀ = uldVel f γ u W x₀ v₀ t₀ :=
    funext fun ω ↦ (eqOn_of_solvesULD ha2 γ u hsol hsol_flow ω).2 h0
  have hx1 : x t₁ = uldPos f γ u W x₀ v₀ t₁ :=
    funext fun ω ↦ (eqOn_of_solvesULD ha2 γ u hsol hsol_flow ω).1 h1
  have hv1 : v t₁ = uldVel f γ u W x₀ v₀ t₁ :=
    funext fun ω ↦ (eqOn_of_solvesULD ha2 γ u hsol hsol_flow ω).2 h1
  simpa only [hx0, hv0, hx1, hv1] using
    Papers.arxiv_2508_16485.local_error_bounds_two ha1 ha2 ha3 hγ hu hW hz₀ hind ht₀ hlt hh1

end LocalErrorOrdersOneTwo

end Papers.arxiv_2508_16485

end

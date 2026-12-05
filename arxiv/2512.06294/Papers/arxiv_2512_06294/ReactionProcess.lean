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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2512_06294.Defs

/-!
# Random Time Change Jump Trajectories and Stochastic Reaction Processes

Pathwise counting/compensated integrals, orderly Random Time Change (RTC) jump trajectories,
time-homogeneous and time-inhomogeneous reaction jump processes, and expected/variance output
functionals under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_06294.leftCount`, `countingJump`, `countingIntegral`,
  `compensatedIntegral`, `rtcPreJumpState`, `compensatedReactionCount`: pathwise counting and
  compensated Stieltjes integrals for discrete reaction channels.
* `Papers.arxiv_2512_06294.IsReactionTrajectory`, `IsReactionTrajectoryOn`: orderly RTC jump
  trajectories satisfying `X(t) = x₀ + ∑_k ζ_k R_k(t)`.
* `Papers.arxiv_2512_06294.IsReactionProcess`, `IsInhomogeneousReactionProcess`: stochastic
  reaction jump-process realizations with Kolmogorov backward evolution and compensated counting
  zero-mean property.
* `Papers.arxiv_2512_06294.expectedOutput`, `backwardExpectedOutput`, `varianceOutput`,
  `stationaryMean`, `ergodicAverage`: expected outputs `U`, `V`, variance `𝒲`, stationary mean
  `U(f)`, and finite-time ergodic averages `ℰ(f, t)`.

## Source correspondence

* `main_out.tex` (`arXiv:2512.06294v1`):
  Equations (`eq:kb_intro`), (`eq:reaction_count_process`), (`eq:rtc`), (`eq:koopman_def`),
  (`eq:compensated_poisson`), (`eq:variance_def`), and (`eq:x_is_methods`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_06294

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

section CountingPaths

/-- Left limit `C(s⁻) = sup_{u < s} C(u)` of a natural-valued counting path `C : ℝ → ℕ`. -/
noncomputable def leftCount (C : ℝ → ℕ) (s : ℝ) : ℕ :=
  sSup (C '' Set.Iio s)

theorem leftCount_def (C : ℝ → ℕ) (s : ℝ) :
    leftCount C s = sSup (C '' Set.Iio s) := by rfl

/-- Jump size `ΔC(s) = C(s) - C(s⁻)` of a counting path `C : ℝ → ℕ` at time `s`. -/
noncomputable def countingJump (C : ℝ → ℕ) (s : ℝ) : ℕ :=
  C s - leftCount C s

theorem countingJump_def (C : ℝ → ℕ) (s : ℝ) :
    countingJump C s = C s - leftCount C s := by rfl

@[simp]
theorem countingJump_apply (C : ℝ → ℕ) (s : ℝ) :
    countingJump C s = C s - leftCount C s := by rfl

/-- Pathwise Stieltjes counting integral `∫_{(a, b]} Φ(s) dC(s)` over `(a, b]`. -/
noncomputable def countingIntegral (C : ℝ → ℕ) (Φ : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∑ᶠ s : ℝ, (Set.Ioc a b).indicator (fun u ↦ (countingJump C u : ℝ) * Φ u) s

theorem countingIntegral_def (C : ℝ → ℕ) (Φ : ℝ → ℝ) (a b : ℝ) :
    countingIntegral C Φ a b =
      ∑ᶠ s : ℝ, (Set.Ioc a b).indicator (fun u ↦ (countingJump C u : ℝ) * Φ u) s := by rfl

@[simp]
theorem countingIntegral_apply (C : ℝ → ℕ) (Φ : ℝ → ℝ) (a b : ℝ) :
    countingIntegral C Φ a b =
      ∑ᶠ s : ℝ, (Set.Ioc a b).indicator (fun u ↦ (countingJump C u : ℝ) * Φ u) s := by rfl

/-- Pathwise compensated counting integral `∫_{(a, b]} Φ(s) dC̃(s) = ∫_{(a, b]} Φ(s) dC(s) -
∫_a^b λ(s) Φ(s) ds`. -/
noncomputable def compensatedIntegral (C : ℝ → ℕ) (lam Φ : ℝ → ℝ) (a b : ℝ) : ℝ :=
  countingIntegral C Φ a b - ∫ s in a..b, lam s * Φ s

theorem compensatedIntegral_def (C : ℝ → ℕ) (lam Φ : ℝ → ℝ) (a b : ℝ) :
    compensatedIntegral C lam Φ a b =
      countingIntegral C Φ a b - ∫ s in a..b, lam s * Φ s := by rfl

@[simp]
theorem compensatedIntegral_apply (C : ℝ → ℕ) (lam Φ : ℝ → ℝ) (a b : ℝ) :
    compensatedIntegral C lam Φ a b =
      countingIntegral C Φ a b - ∫ s in a..b, lam s * Φ s := by rfl

/-- Pre-jump state `X(s⁻)` reconstructed from initial state `x₀` and left limits `R_k(s⁻)` via the
Random Time Change representation (`eq:rtc`). -/
noncomputable def rtcPreJumpState {N M : ℕ} (net : StochasticReactionNetwork N M)
    (x₀ : Fin N → ℕ) (R : Fin M → ℝ → ℕ) (s : ℝ) : Fin N → ℕ :=
  fun i ↦ ((x₀ i : ℤ) + ∑ k : Fin M, net.stoich k i * (leftCount (R k) s : ℤ)).toNat

theorem rtcPreJumpState_def {N M : ℕ} (net : StochasticReactionNetwork N M)
    (x₀ : Fin N → ℕ) (R : Fin M → ℝ → ℕ) (s : ℝ) :
    rtcPreJumpState net x₀ R s =
      fun i ↦ ((x₀ i : ℤ) + ∑ k : Fin M, net.stoich k i * (leftCount (R k) s : ℤ)).toNat := by rfl

@[simp]
theorem rtcPreJumpState_apply {N M : ℕ} (net : StochasticReactionNetwork N M)
    (x₀ : Fin N → ℕ) (R : Fin M → ℝ → ℕ) (s : ℝ) (i : Fin N) :
    rtcPreJumpState net x₀ R s i =
      ((x₀ i : ℤ) + ∑ k : Fin M, net.stoich k i * (leftCount (R k) s : ℤ)).toNat := by rfl

/-- Compensated Poisson reaction counting process `R̃_k(t) = R_k(t) - ∫_0^t λ_k(X(s)) ds`
(`eq:compensated_poisson`). -/
noncomputable def compensatedReactionCount {N M : ℕ} (net : StochasticReactionNetwork N M)
    (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (k : Fin M) (t : ℝ) : ℝ :=
  (R k t : ℝ) - ∫ s in (0 : ℝ)..t, net.propensity k (X s)

theorem compensatedReactionCount_def {N M : ℕ} (net : StochasticReactionNetwork N M)
    (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (k : Fin M) :
    compensatedReactionCount net X R k =
      fun t ↦ (R k t : ℝ) - ∫ s in (0 : ℝ)..t, net.propensity k (X s) := by rfl

@[simp]
theorem compensatedReactionCount_apply {N M : ℕ} (net : StochasticReactionNetwork N M)
    (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (k : Fin M) (t : ℝ) :
    compensatedReactionCount net X R k t =
      (R k t : ℝ) - ∫ s in (0 : ℝ)..t, net.propensity k (X s) := by rfl

/-- Orderly Random Time Change (RTC) jump trajectory `(X, R)` on `[0, T]` under time-dependent
reaction propensities `q_k(x, s)` (`eq:rtc`, `eq:x_is_methods`). -/
structure IsReactionTrajectoryOn {N M : ℕ} (net : StochasticReactionNetwork N M) (T : ℝ)
    (q : Fin M → (Fin N → ℕ) → ℝ → ℝ) (x₀ : Fin N → ℕ) (X : ℝ → (Fin N → ℕ))
    (R : Fin M → ℝ → ℕ) : Prop where
  /-- Initial state condition `X(0) = x₀` (and constant extension for `t ≤ 0`). -/
  state_nonpos : ∀ t ≤ 0, X t = x₀
  /-- Reaction counts vanish up to time `0`. -/
  count_nonpos : ∀ k t, t ≤ 0 → R k t = 0
  /-- Each reaction count `t ↦ R_k(t)` is nondecreasing. -/
  count_mono : ∀ k, Monotone (R k)
  /-- Each reaction count is right-continuous (`càdlàg`). -/
  count_right_continuous : ∀ k s, ∃ δ > 0, ∀ u, s ≤ u → u < s + δ → R k u = R k s
  /-- Reactions jump by at most one unit and never fire simultaneously across channels. -/
  unit_disjoint_jumps : ∀ s, 0 < s → s ≤ T → ∑ k : Fin M, countingJump (R k) s ≤ 1
  /-- Random Time Change evolution equation `X(t) = x₀ + ∑_{k=1}^M ζ_k R_k(t)` on `[0, T]`. -/
  rtc_eq : ∀ t, 0 ≤ t → t ≤ T → ∀ i,
    (X t i : ℤ) = (x₀ i : ℤ) + ∑ k : Fin M, net.stoich k i * (R k t : ℤ)
  /-- Reaction `k` only jumps at times `s ∈ (0, T]` where its active propensity is positive. -/
  jump_propensity_pos : ∀ k s, 0 < s → s ≤ T → 0 < countingJump (R k) s →
    0 < q k (rtcPreJumpState net x₀ R s) s

/-- Orderly time-homogeneous Random Time Change (RTC) jump trajectory `(X, R)` on `ℝ₊`
(`eq:rtc`). -/
structure IsReactionTrajectory {N M : ℕ} (net : StochasticReactionNetwork N M)
    (x₀ : Fin N → ℕ) (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) : Prop where
  /-- Initial state condition `X(t) = x₀` for `t ≤ 0`. -/
  state_nonpos : ∀ t ≤ 0, X t = x₀
  /-- Reaction counts vanish up to time `0`. -/
  count_nonpos : ∀ k t, t ≤ 0 → R k t = 0
  /-- Each reaction count `t ↦ R_k(t)` is nondecreasing. -/
  count_mono : ∀ k, Monotone (R k)
  /-- Each reaction count is right-continuous (`càdlàg`). -/
  count_right_continuous : ∀ k s, ∃ δ > 0, ∀ u, s ≤ u → u < s + δ → R k u = R k s
  /-- Reactions jump by at most one unit and never fire simultaneously across channels. -/
  unit_disjoint_jumps : ∀ s, 0 < s → ∑ k : Fin M, countingJump (R k) s ≤ 1
  /-- Random Time Change evolution equation `X(t) = x₀ + ∑_{k=1}^M ζ_k R_k(t)` for all `t ≥ 0`. -/
  rtc_eq : ∀ t, 0 ≤ t → ∀ i,
    (X t i : ℤ) = (x₀ i : ℤ) + ∑ k : Fin M, net.stoich k i * (R k t : ℤ)
  /-- Reaction `k` only jumps when its propensity `λ_k(X(s⁻))` is strictly positive. -/
  jump_propensity_pos : ∀ k s, 0 < s → 0 < countingJump (R k) s →
    0 < net.propensity k (rtcPreJumpState net x₀ R s)

/-- Every time-homogeneous `IsReactionTrajectory` restricts to `IsReactionTrajectoryOn` on `[0, T]`
for every horizon `T`. -/
theorem IsReactionTrajectory.toOn {N M : ℕ} {net : StochasticReactionNetwork N M}
    {x₀ : Fin N → ℕ} {X : ℝ → (Fin N → ℕ)} {R : Fin M → ℝ → ℕ}
    (h : IsReactionTrajectory net x₀ X R) (T : ℝ) :
    IsReactionTrajectoryOn net T (fun k y _ ↦ net.propensity k y) x₀ X R where
  state_nonpos := h.state_nonpos
  count_nonpos := h.count_nonpos
  count_mono := h.count_mono
  count_right_continuous := h.count_right_continuous
  unit_disjoint_jumps := fun s hs _ ↦ h.unit_disjoint_jumps s hs
  rtc_eq := fun t ht _ ↦ h.rtc_eq t ht
  jump_propensity_pos := fun k s hs _ hjump ↦ h.jump_propensity_pos k s hs hjump

end CountingPaths

section StochasticProcess

/-- Path-space predictability: at time `s > 0`, `H s ω` depends on `ω` strictly through the
strictly prior trajectory `(X u ω, R · u ω)_{u < s}`. -/
def IsStrictlyPastDependent {N M : ℕ} {Ω : Type*}
    (X : ℝ → Ω → (Fin N → ℕ)) (R : Fin M → ℝ → Ω → ℕ) (H : ℝ → Ω → ℝ) : Prop :=
  ∀ ⦃s : ℝ⦄ ⦃ω₁ ω₂ : Ω⦄, 0 < s →
    (∀ u < s, X u ω₁ = X u ω₂ ∧ ∀ k, R k u ω₁ = R k u ω₂) →
    H s ω₁ = H s ω₂

theorem isStrictlyPastDependent_def {N M : ℕ} {Ω : Type*}
    (X : ℝ → Ω → (Fin N → ℕ)) (R : Fin M → ℝ → Ω → ℕ) (H : ℝ → Ω → ℝ) :
    IsStrictlyPastDependent X R H =
      ∀ ⦃s : ℝ⦄ ⦃ω₁ ω₂ : Ω⦄, 0 < s →
        (∀ u < s, X u ω₁ = X u ω₂ ∧ ∀ k, R k u ω₁ = R k u ω₂) →
        H s ω₁ = H s ω₂ := by rfl

/-- Expected network output `U(x, f, t) = 𝔼_x[f(X(t))]` (`eq:koopman_def`). -/
noncomputable def expectedOutput {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : (Fin N → ℕ) → Measure Ω) (X : ℝ → Ω → (Fin N → ℕ))
    (x : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, f (X t ω) ∂(P x)

theorem expectedOutput_def {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : (Fin N → ℕ) → Measure Ω) (X : ℝ → Ω → (Fin N → ℕ))
    (x : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) (t : ℝ) :
    expectedOutput P X x f t = ∫ ω, f (X t ω) ∂(P x) := by rfl

@[simp]
theorem expectedOutput_apply {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : (Fin N → ℕ) → Measure Ω) (X : ℝ → Ω → (Fin N → ℕ))
    (x : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) (t : ℝ) :
    expectedOutput P X x f t = ∫ ω, f (X t ω) ∂(P x) := by rfl

/-- Backward expected output `V(x, f, t, T) = U(x, f, T - t)` (`eq:kb_intro`). -/
noncomputable def backwardExpectedOutput {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : (Fin N → ℕ) → Measure Ω) (X : ℝ → Ω → (Fin N → ℕ))
    (x : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) (t T : ℝ) : ℝ :=
  expectedOutput P X x f (T - t)

theorem backwardExpectedOutput_def {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : (Fin N → ℕ) → Measure Ω) (X : ℝ → Ω → (Fin N → ℕ))
    (x : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) (t T : ℝ) :
    backwardExpectedOutput P X x f t T = expectedOutput P X x f (T - t) := by rfl

@[simp]
theorem backwardExpectedOutput_apply {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : (Fin N → ℕ) → Measure Ω) (X : ℝ → Ω → (Fin N → ℕ))
    (x : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) (t T : ℝ) :
    backwardExpectedOutput P X x f t T = expectedOutput P X x f (T - t) := by rfl

theorem backwardExpectedOutput_terminal {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : (Fin N → ℕ) → Measure Ω) (X : ℝ → Ω → (Fin N → ℕ))
    (x : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) (T : ℝ) :
    backwardExpectedOutput P X x f T T = expectedOutput P X x f 0 := by
  simp [backwardExpectedOutput]

/-- Output variance `𝒲(x, f, t) = Var_x(f(X(t)))` (`eq:variance_def`). -/
noncomputable def varianceOutput {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : (Fin N → ℕ) → Measure Ω) (X : ℝ → Ω → (Fin N → ℕ))
    (x : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) (t : ℝ) : ℝ :=
  ProbabilityTheory.variance (fun ω ↦ f (X t ω)) (P x)

theorem varianceOutput_def {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : (Fin N → ℕ) → Measure Ω) (X : ℝ → Ω → (Fin N → ℕ))
    (x : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) (t : ℝ) :
    varianceOutput P X x f t = ProbabilityTheory.variance (fun ω ↦ f (X t ω)) (P x) := by rfl

@[simp]
theorem varianceOutput_apply {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : (Fin N → ℕ) → Measure Ω) (X : ℝ → Ω → (Fin N → ℕ))
    (x : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) (t : ℝ) :
    varianceOutput P X x f t = ProbabilityTheory.variance (fun ω ↦ f (X t ω)) (P x) := by rfl

/-- Stationary mean `U(f) = 𝔼_π[f]` with respect to a stationary measure `π` on `ℕ^N`. -/
noncomputable def stationaryMean {N : ℕ} (π : Measure (Fin N → ℕ))
    (f : (Fin N → ℕ) → ℝ) : ℝ :=
  ∫ x, f x ∂π

theorem stationaryMean_def {N : ℕ} (π : Measure (Fin N → ℕ)) (f : (Fin N → ℕ) → ℝ) :
    stationaryMean π f = ∫ x, f x ∂π := by rfl

@[simp]
theorem stationaryMean_apply {N : ℕ} (π : Measure (Fin N → ℕ)) (f : (Fin N → ℕ) → ℝ) :
    stationaryMean π f = ∫ x, f x ∂π := by rfl

/-- Finite-time ergodic average `ℰ(f, t) = t⁻¹ ∫_0^t f(X(s)) ds`. -/
noncomputable def ergodicAverage {N : ℕ} {Ω : Type*}
    (X : ℝ → Ω → (Fin N → ℕ)) (f : (Fin N → ℕ) → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  t⁻¹ * ∫ s in (0 : ℝ)..t, f (X s ω)

theorem ergodicAverage_def {N : ℕ} {Ω : Type*}
    (X : ℝ → Ω → (Fin N → ℕ)) (f : (Fin N → ℕ) → ℝ) (t : ℝ) (ω : Ω) :
    ergodicAverage X f t ω = t⁻¹ * ∫ s in (0 : ℝ)..t, f (X s ω) := by rfl

@[simp]
theorem ergodicAverage_apply {N : ℕ} {Ω : Type*}
    (X : ℝ → Ω → (Fin N → ℕ)) (f : (Fin N → ℕ) → ℝ) (t : ℝ) (ω : Ω) :
    ergodicAverage X f t ω = t⁻¹ * ∫ s in (0 : ℝ)..t, f (X s ω) := by rfl

/-- A time-inhomogeneous Random Time Change (RTC) jump-process realization on `[0, T]` with
time-dependent propensities `q_k(x, s)` (used for importance-sampling processes `X_η^{IS}`). -/
structure IsInhomogeneousReactionProcess {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (net : StochasticReactionNetwork N M) (T : ℝ)
    (q : Fin M → (Fin N → ℕ) → ℝ → ℝ)
    (P : (Fin N → ℕ) → Measure Ω) (X : ℝ → Ω → (Fin N → ℕ))
    (R : Fin M → ℝ → Ω → ℕ) : Prop where
  /-- Each initial-state law `P x` is a probability measure. -/
  isProbabilityMeasure : ∀ x, IsProbabilityMeasure (P x)
  /-- Joint measurability of `(t, ω) ↦ X t ω`. -/
  measurable_state : Measurable (Function.uncurry X)
  /-- Joint measurability of `(t, ω) ↦ R k t ω`. -/
  measurable_count : ∀ k, Measurable (Function.uncurry (R k))
  /-- Nonnegativity of `q_k(x, s)` on `[0, T]`. -/
  propensity_nonneg : ∀ k x s, s ∈ Set.Icc 0 T → 0 ≤ q k x s
  /-- Boundary admissibility of `q_k(x, s)` on `[0, T]`. -/
  propensity_eq_zero_of_neg : ∀ k x s i, s ∈ Set.Icc 0 T →
    (x i : ℤ) + net.stoich k i < 0 → q k x s = 0
  /-- Local integrability of `s ↦ q_k(x, s)` on `[0, T]`. -/
  integrableOn_propensity : ∀ k x, IntegrableOn (q k x) (Set.Icc 0 T) volume
  /-- Almost every path under `P x` is an orderly RTC jump trajectory on `[0, T]`. -/
  ae_trajectory : ∀ x, ∀ᵐ ω ∂(P x),
    IsReactionTrajectoryOn net T q x (X · ω) (fun k t ↦ R k t ω)
  /-- Compensated counting zero-mean (Brémaud–Watanabe intensity) property on `[0, T]`. -/
  integral_compensated_eq_zero : ∀ x k, ∀ (H : ℝ → Ω → ℝ),
    IsStrictlyPastDependent X R H →
    AEStronglyMeasurable (Function.uncurry H) ((volume.restrict (Set.Ioc 0 T)).prod (P x)) →
    Integrable (fun ω ↦ countingIntegral (R k · ω) (fun s ↦ |H s ω|) 0 T) (P x) →
    Integrable (fun ω ↦ ∫ s in (0 : ℝ)..T, q k (X s ω) s * |H s ω|) (P x) →
    ∫ ω, compensatedIntegral (R k · ω) (fun s ↦ q k (X s ω) s) (H · ω) 0 T ∂(P x) = 0

/-- A time-homogeneous Continuous-Time Markov Chain / Random Time Change realization `(P, X, R)`
of a Stochastic Reaction Network `net` (`supp_subsection:srns`). -/
structure IsReactionProcess {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (net : StochasticReactionNetwork N M)
    (P : (Fin N → ℕ) → Measure Ω) (X : ℝ → Ω → (Fin N → ℕ))
    (R : Fin M → ℝ → Ω → ℕ) : Prop where
  /-- Each initial-state law `P x` is a probability measure. -/
  isProbabilityMeasure : ∀ x, IsProbabilityMeasure (P x)
  /-- Joint measurability of `(t, ω) ↦ X t ω`. -/
  measurable_state : Measurable (Function.uncurry X)
  /-- Joint measurability of `(t, ω) ↦ R k t ω`. -/
  measurable_count : ∀ k, Measurable (Function.uncurry (R k))
  /-- Almost every sample path under `P x` is an orderly RTC jump trajectory starting at `x`. -/
  ae_trajectory : ∀ x, ∀ᵐ ω ∂(P x),
    IsReactionTrajectory net x (X · ω) (fun k t ↦ R k t ω)
  /-- Square-integrability of reaction counts `R_k(T)` on finite horizons `T ≥ 0`. -/
  memLp_count : ∀ x k T, 0 ≤ T → MemLp (fun ω ↦ (R k T ω : ℝ)) 2 (P x)
  /-- Square-integrability of integrated propensities `∫_0^T λ_k(X(s)) ds` on `T ≥ 0`. -/
  memLp_integratedPropensity : ∀ x k T, 0 ≤ T →
    MemLp (fun ω ↦ ∫ s in (0 : ℝ)..T, net.propensity k (X s ω)) 2 (P x)
  /-- Kolmogorov backward evolution of expected outputs `U(x, f, t)` for bounded observables `f`
  (`eq:kb_intro`). -/
  hasDerivWithinAt_expectedOutput : ∀ (f : (Fin N → ℕ) → ℝ),
    (∃ B : ℝ, ∀ y, |f y| ≤ B) → ∀ x t, 0 ≤ t →
      HasDerivWithinAt (fun τ ↦ expectedOutput P X x f τ)
        (net.generator (fun y ↦ expectedOutput P X y f t) x) (Set.Ici 0) t
  /-- Compensated counting zero-mean (Brémaud–Watanabe intensity) property on `[0, T]`. -/
  integral_compensated_eq_zero : ∀ x k T, 0 ≤ T → ∀ (H : ℝ → Ω → ℝ),
    IsStrictlyPastDependent X R H →
    AEStronglyMeasurable (Function.uncurry H) ((volume.restrict (Set.Ioc 0 T)).prod (P x)) →
    Integrable (fun ω ↦ countingIntegral (R k · ω) (fun s ↦ |H s ω|) 0 T) (P x) →
    Integrable (fun ω ↦ ∫ s in (0 : ℝ)..T, net.propensity k (X s ω) * |H s ω|) (P x) →
    ∫ ω, compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω)) (H · ω) 0 T ∂(P x) = 0

/-- Every time-homogeneous `IsReactionProcess` restricts to an `IsInhomogeneousReactionProcess`
on `[0, T]` with constant-in-time propensities `q_k(x, s) = λ_k(x)`. -/
theorem IsReactionProcess.toInhomogeneous {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) {T : ℝ} (hT : 0 ≤ T) :
    IsInhomogeneousReactionProcess net T (fun k y _ ↦ net.propensity k y) P X R where
  isProbabilityMeasure := hproc.isProbabilityMeasure
  measurable_state := hproc.measurable_state
  measurable_count := hproc.measurable_count
  propensity_nonneg := fun k x _ _ ↦ net.propensity_nonneg k x
  propensity_eq_zero_of_neg := fun k x _ i _ hneg ↦
    net.propensity_eq_zero_of_neg k x i
      (by simpa [StochasticReactionNetwork.stoich_apply] using hneg)
  integrableOn_propensity := fun _ _ ↦ continuousOn_const.integrableOn_Icc
  ae_trajectory := fun x ↦ (hproc.ae_trajectory x).mono fun _ hω ↦ hω.toOn T
  integral_compensated_eq_zero := fun x k H hH hm h1 h2 ↦
    hproc.integral_compensated_eq_zero x k T hT H hH hm h1 h2

theorem IsReactionProcess.measurable_state_at {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (t : ℝ) :
    Measurable (X t) :=
  hproc.measurable_state.comp (measurable_const.prodMk measurable_id)

theorem IsReactionProcess.expectedOutput_zero {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) :
    expectedOutput P X x f 0 = f x := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  have hae : (fun ω ↦ f (X 0 ω)) =ᵐ[P x] fun _ ↦ f x :=
    (hproc.ae_trajectory x).mono fun ω hω ↦ congr_arg f (hω.state_nonpos 0 le_rfl)
  rw [expectedOutput_apply, integral_congr_ae hae, integral_const, probReal_univ, one_smul]

end StochasticProcess

end Papers.arxiv_2512_06294

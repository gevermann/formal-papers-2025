module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Beilina, I. Gainova, G. Bocharov, "A
   time-adaptive optimization approach for reconstructing immune response in a mathematical
   model of acute HIV infection using clinical data", arXiv:2508.13123 (v1),
   https://arxiv.org/abs/2508.13123v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13123.ForwardSensitivity
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

import PaperLib.Analysis.Sobolev.IntervalWirtinger
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Lagrangian Optimality System and Backward Adjoint HIV ODE

This module formalizes the continuous all-at-once Lagrangian optimality system and backward adjoint
ODE for reconstructing the time-dependent CTL immune-response parameter $E(t)$ in acute HIV-1
infection in Lean under standard Lean axioms:

1. **Data-misfit and Tikhonov functionals**: physiological observation and smoothing-weight
   predicates, the state-level logarithmic misfit functional, the reduced control-to-misfit
   functional $F(E)$, and the Tikhonov regularization functional $J(E)$, with global nonnegativity
   and exact vanishing on noiseless observations.
2. **Trial and test Sobolev spaces**: the affine initial-pinned state set $H_u^1(\Omega_t)$,
   homogeneous state tangent space $H_{u,0}^1(\Omega_t)$, terminal-pinned adjoint submodule
   $H_\lambda^1(\Omega_t)$ modeled on `TauCeti.W1p` with continuous trace
   `TauCeti.W1p.intervalRepresentativeL`, and the product space $U$, with non-emptiness and lifting
   of classical forward and adjoint solutions.
3. **Backward adjoint HIV ODE**: global existence, uniqueness, backward Volterra integral
   representation, and uniform Grönwall norm bounds on $[0, T]$ via time reversal $s \mapsto T - s$.
4. **All-at-once Lagrangian and partial directional variations**: the Lagrangian $L(\lambda, u, E)$,
   reduction $L(\lambda, u(E), E) = J(E)$ along exact forward solutions, and the partial Gâteaux
   derivatives $\partial_\lambda L$, $\partial_u L$ (via integration by parts with
   $\bar{u}(0) = 0$ and $\lambda(T) = 0$), and $\partial_E L$.

## Main declarations

* `Papers.arxiv_2508_13123.IsAdmissibleObservation`,
  `Papers.arxiv_2508_13123.IsSmoothingWeight`, `Papers.arxiv_2508_13123.stateDataMisfit`,
  `Papers.arxiv_2508_13123.dataMisfitFunctional`, `Papers.arxiv_2508_13123.tikhonovFunctional`
* `Papers.arxiv_2508_13123.stateSobolevSet`, `Papers.arxiv_2508_13123.stateZeroSobolevSpace`,
  `Papers.arxiv_2508_13123.adjointSobolevSpace`, `Papers.arxiv_2508_13123.allAtOnceSobolevSet`
* `Papers.arxiv_2508_13123.hivAdjointVectorField`, `Papers.arxiv_2508_13123.IsAdjointSolution`,
  `Papers.arxiv_2508_13123.adjointTrajectory`
* `Papers.arxiv_2508_13123.allAtOnceLagrangian`,
  `Papers.arxiv_2508_13123.allAtOnceLagrangian_along_forwardTrajectory`,
  `Papers.arxiv_2508_13123.hasDerivAt_allAtOnceLagrangian_lam`,
  `Papers.arxiv_2508_13123.hasDerivAt_allAtOnceLagrangian_u`,
  `Papers.arxiv_2508_13123.hasDerivAt_allAtOnceLagrangian_E`

## Source correspondence

* Section 4, `\label{spaces}`: `stateDataMisfit`,
  `dataMisfitFunctional`, `tikhonovFunctional`, `stateSobolevSet`, `stateZeroSobolevSpace`,
  `adjointSobolevSpace`, `allAtOnceSobolevSet`.
* Section 4,
  `\label{adjointcompact}`: `hivAdjointVectorField`, `IsAdjointSolution`, `adjointTrajectory`,
  `allAtOnceLagrangian`, `hasDerivAt_allAtOnceLagrangian_lam`, `hasDerivAt_allAtOnceLagrangian_u`,
  `hasDerivAt_allAtOnceLagrangian_E`.

## Formalization Notes

* In `arXiv:2508.13123` (v1), Section 4, lines 883 and 916 (`\label{control1}` and
  `\label{adjoint}`), the third state-variation equation and the third adjoint equation write the
  viral-load misfit smoothing weight as ${z_1}_\zeta$ rather than ${z_2}_\zeta$, whereas
  `\label{Tikh_f0}` (line 789) weights $[\log_{10} u_3 - \log_{10} g_2]^2$ by ${z_2}_\zeta(t)$.
  Here `hivAdjointVectorField` uses `z₂ t` in component `2`, coinciding with the printed equations
  when `z₂ = z₁` and yielding the exact partial state derivative of `allAtOnceLagrangian` (and exact
  reduced Gâteaux derivative in `ReducedGradient.lean`) for general weights `z₁, z₂`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2508_13123

local instance instIsFiniteMeasureIooOpens {a b : ℝ} : IsFiniteMeasure (volume.restrict
    ((⟨Set.Ioo a b, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) : Set ℝ)) := ⟨by simp⟩

private lemma continuousOn_inner_stateVec {s : Set ℝ} {a b : ℝ → StateVec}
    (ha : ContinuousOn a s) (hb : ContinuousOn b s) :
    ContinuousOn (fun t ↦ ⟪a t, b t⟫_ℝ) s := by
  have hc (i : Fin 3) : ContinuousOn (fun t ↦ a t i * b t i) s :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn ha).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hb)
  refine (((hc 0).add (hc 1)).add (hc 2)).congr fun t _ ↦ ?_
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

private lemma hasDerivAt_inner_stateVec {a b : ℝ → StateVec} {a' b' : StateVec} {t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s ↦ ⟪a s, b s⟫_ℝ) (⟪a', b t⟫_ℝ + ⟪a t, b'⟫_ℝ) t := by
  have hc (i : Fin 3) : HasDerivAt (fun s ↦ a s i * b s i) (a' i * b t i + a t i * b' i) t :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t ha).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hb)
  rw [show (fun s ↦ ⟪a s, b s⟫_ℝ) =
      ((fun s ↦ a s 0 * b s 0) + fun s ↦ a s 1 * b s 1) + fun s ↦ a s 2 * b s 2 from
    funext fun _ ↦ by simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]]
  exact (((hc 0).add (hc 1)).add (hc 2)).congr_deriv
    (by simp [PiLp.inner_apply, Fin.sum_univ_three]; ring)

/-! ### 1. Data-Misfit and Tikhonov Regularization Functionals -/

/-- An observed clinical trajectory $g : \mathbb{R} \to \mathbb{R}$ is admissible on $[0, T]$ if it
is continuous and strictly positive throughout $[0, T]$. -/
def IsAdmissibleObservation (T : ℝ) (g : ℝ → ℝ) : Prop :=
  ContinuousOn g (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T, 0 < g t

theorem isAdmissibleObservation_def (T : ℝ) (g : ℝ → ℝ) : IsAdmissibleObservation T g =
    (ContinuousOn g (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T, 0 < g t) := by rfl
@[simp] theorem isAdmissibleObservation_iff (T : ℝ) (g : ℝ → ℝ) : IsAdmissibleObservation T g ↔
    ContinuousOn g (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T, 0 < g t := by rfl

/-- Any strictly positive constant defines an admissible observation on $[0, T]$. -/
theorem isAdmissibleObservation_const (T : ℝ) {c : ℝ} (hc : 0 < c) :
    IsAdmissibleObservation T (fun _ ↦ c) := ⟨continuousOn_const, fun _ _ ↦ hc⟩

/-- Continuity of $t \mapsto \log_{10}(g(t))$ on $[0, T]$ for any admissible observation $g$. -/
theorem IsAdmissibleObservation.continuousOn_log10 {T : ℝ} {g : ℝ → ℝ}
    (hg : IsAdmissibleObservation T g) : ContinuousOn (fun t ↦ log10 (g t)) (Set.Icc 0 T) :=
  Papers.arxiv_2508_13123.continuousOn_log10.comp hg.1 fun t ht ↦ hg.2 t ht

/-- A data-smoothing weight $z : \mathbb{R} \to \mathbb{R}$ on $[0, T]$ is continuous and takes
values in $[0, 1]$. -/
def IsSmoothingWeight (T : ℝ) (z : ℝ → ℝ) : Prop :=
  ContinuousOn z (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc (0 : ℝ) 1

theorem isSmoothingWeight_def (T : ℝ) (z : ℝ → ℝ) : IsSmoothingWeight T z =
    (ContinuousOn z (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc (0 : ℝ) 1) := by rfl
@[simp] theorem isSmoothingWeight_iff (T : ℝ) (z : ℝ → ℝ) : IsSmoothingWeight T z ↔
    ContinuousOn z (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- Strict `(0, 1)`-valued smoothing weight predicate on $[0, T]$. -/
def IsStrictSmoothingWeight (T : ℝ) (z : ℝ → ℝ) : Prop :=
  ContinuousOn z (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Ioo (0 : ℝ) 1

theorem isStrictSmoothingWeight_def (T : ℝ) (z : ℝ → ℝ) :
    IsStrictSmoothingWeight T z =
      (ContinuousOn z (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Ioo (0 : ℝ) 1) := by rfl
@[simp] theorem isStrictSmoothingWeight_iff (T : ℝ) (z : ℝ → ℝ) :
    IsStrictSmoothingWeight T z ↔
      ContinuousOn z (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Ioo (0 : ℝ) 1 := by rfl

/-- Every strict `(0, 1)` smoothing weight is a `[0, 1]` smoothing weight. -/
theorem IsStrictSmoothingWeight.isSmoothingWeight {T : ℝ} {z : ℝ → ℝ}
    (hz : IsStrictSmoothingWeight T z) : IsSmoothingWeight T z :=
  ⟨hz.1, fun t ht ↦ Set.Ioo_subset_Icc_self (hz.2 t ht)⟩

/-- Any constant $w \in [0, 1]$ defines a smoothing weight on $[0, T]$. -/
theorem isSmoothingWeight_const (T : ℝ) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    IsSmoothingWeight T (fun _ ↦ w) := ⟨continuousOn_const, fun _ _ ↦ hw⟩

/-- Any constant $w \in (0, 1)$ defines a strict smoothing weight on $[0, T]$. -/
theorem isStrictSmoothingWeight_const (T : ℝ) {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    IsStrictSmoothingWeight T (fun _ ↦ w) := ⟨continuousOn_const, fun _ _ ↦ hw⟩

/-- State-level logarithmic data-misfit functional on $[0, T]$. -/
def stateDataMisfit (g₁ g₂ z₁ z₂ : ℝ → ℝ) (T : ℝ) (u : ℝ → StateVec) : ℝ :=
  (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, (log10 (u t 0 + u t 1) - log10 (g₁ t)) ^ 2 * z₁ t) +
    (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, (log10 (u t 2) - log10 (g₂ t)) ^ 2 * z₂ t)

theorem stateDataMisfit_def (g₁ g₂ z₁ z₂ : ℝ → ℝ) (T : ℝ) (u : ℝ → StateVec) :
    stateDataMisfit g₁ g₂ z₁ z₂ T u =
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, (log10 (u t 0 + u t 1) - log10 (g₁ t)) ^ 2 * z₁ t) +
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, (log10 (u t 2) - log10 (g₂ t)) ^ 2 * z₂ t) := by rfl

/-- Reduced control-level data-misfit functional $F(E)$ along `forwardTrajectory`. -/
def dataMisfitFunctional (P : HIVRates) (d g₁ g₂ z₁ z₂ : ℝ → ℝ) (u₀ : StateVec) (T : ℝ)
    (E : ℝ → ℝ) : ℝ := stateDataMisfit g₁ g₂ z₁ z₂ T (forwardTrajectory P d E u₀ T)

theorem dataMisfitFunctional_def (P : HIVRates) (d g₁ g₂ z₁ z₂ : ℝ → ℝ) (u₀ : StateVec)
    (T : ℝ) (E : ℝ → ℝ) : dataMisfitFunctional P d g₁ g₂ z₁ z₂ u₀ T E =
      stateDataMisfit g₁ g₂ z₁ z₂ T (forwardTrajectory P d E u₀ T) := by rfl

/-- Tikhonov functional $J(E) = F(E) + \frac{\gamma}{2}\int_0^T (E(t) - E_0(t))^2\,dt$. -/
def tikhonovFunctional (P : HIVRates) (d g₁ g₂ z₁ z₂ E₀ : ℝ → ℝ) (u₀ : StateVec) (T γ : ℝ)
    (E : ℝ → ℝ) : ℝ :=
  dataMisfitFunctional P d g₁ g₂ z₁ z₂ u₀ T E + (γ / 2) * ∫ t in (0 : ℝ)..T, (E t - E₀ t) ^ 2

theorem tikhonovFunctional_def (P : HIVRates) (d g₁ g₂ z₁ z₂ E₀ : ℝ → ℝ) (u₀ : StateVec)
    (T γ : ℝ) (E : ℝ → ℝ) : tikhonovFunctional P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E =
      dataMisfitFunctional P d g₁ g₂ z₁ z₂ u₀ T E +
        (γ / 2) * ∫ t in (0 : ℝ)..T, (E t - E₀ t) ^ 2 := by rfl

/-- Nonnegativity of `stateDataMisfit` for $T \ge 0$ and nonnegative weights $z_1, z_2$. -/
theorem stateDataMisfit_nonneg (g₁ g₂ : ℝ → ℝ) {z₁ z₂ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hz₁ : ∀ t ∈ Set.Icc 0 T, 0 ≤ z₁ t) (hz₂ : ∀ t ∈ Set.Icc 0 T, 0 ≤ z₂ t)
    (u : ℝ → StateVec) : 0 ≤ stateDataMisfit g₁ g₂ z₁ z₂ T u := by
  rw [stateDataMisfit]
  have h1 := intervalIntegral.integral_nonneg (μ := volume) hT
    fun t ht ↦ mul_nonneg (sq_nonneg (log10 (u t 0 + u t 1) - log10 (g₁ t))) (hz₁ t ht)
  have h2 := intervalIntegral.integral_nonneg (μ := volume) hT
    fun t ht ↦ mul_nonneg (sq_nonneg (log10 (u t 2) - log10 (g₂ t))) (hz₂ t ht)
  positivity

/-- Nonnegativity of `dataMisfitFunctional` for $T \ge 0$ and nonnegative weights $z_1, z_2$. -/
theorem dataMisfitFunctional_nonneg (P : HIVRates) (d g₁ g₂ : ℝ → ℝ) {z₁ z₂ : ℝ → ℝ}
    (u₀ : StateVec) {T : ℝ} (hT : 0 ≤ T) (hz₁ : ∀ t ∈ Set.Icc 0 T, 0 ≤ z₁ t)
    (hz₂ : ∀ t ∈ Set.Icc 0 T, 0 ≤ z₂ t) (E : ℝ → ℝ) :
    0 ≤ dataMisfitFunctional P d g₁ g₂ z₁ z₂ u₀ T E :=
  stateDataMisfit_nonneg g₁ g₂ hT hz₁ hz₂ _

/-- Nonnegativity of `tikhonovFunctional` for $T \ge 0$, nonnegative weights $z_1, z_2$, and
$\gamma \ge 0$. -/
theorem tikhonovFunctional_nonneg (P : HIVRates) (d g₁ g₂ : ℝ → ℝ) {z₁ z₂ : ℝ → ℝ}
    (E₀ : ℝ → ℝ) (u₀ : StateVec) {T γ : ℝ} (hT : 0 ≤ T) (hγ : 0 ≤ γ)
    (hz₁ : ∀ t ∈ Set.Icc 0 T, 0 ≤ z₁ t) (hz₂ : ∀ t ∈ Set.Icc 0 T, 0 ≤ z₂ t) (E : ℝ → ℝ) :
    0 ≤ tikhonovFunctional P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E := by
  rw [tikhonovFunctional]
  have hmis := dataMisfitFunctional_nonneg P d g₁ g₂ u₀ hT hz₁ hz₂ E
  have hreg := intervalIntegral.integral_nonneg (μ := volume) hT fun t _ ↦ sq_nonneg (E t - E₀ t)
  positivity

/-- Vanishing of `stateDataMisfit` when $g_1 = u_1 + u_2$ and $g_2 = u_3$ on $[0, T]$. -/
theorem stateDataMisfit_eq_zero_of_exact {g₁ g₂ : ℝ → ℝ} (z₁ z₂ : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → StateVec} (hg₁ : ∀ t ∈ Set.Icc 0 T, g₁ t = u t 0 + u t 1)
    (hg₂ : ∀ t ∈ Set.Icc 0 T, g₂ t = u t 2) : stateDataMisfit g₁ g₂ z₁ z₂ T u = 0 := by
  rw [stateDataMisfit]
  have h1 : (∫ t in (0 : ℝ)..T, (log10 (u t 0 + u t 1) - log10 (g₁ t)) ^ 2 * z₁ t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
      rw [Set.uIcc_of_le hT] at ht; simp [hg₁ t ht], intervalIntegral.integral_zero]
  have h2 : (∫ t in (0 : ℝ)..T, (log10 (u t 2) - log10 (g₂ t)) ^ 2 * z₂ t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
      rw [Set.uIcc_of_le hT] at ht; simp [hg₂ t ht], intervalIntegral.integral_zero]
  rw [h1, h2]; ring

/-- Vanishing of `dataMisfitFunctional` at an exact control $E^*$ on $[0, T]$. -/
theorem dataMisfitFunctional_eq_zero_of_exact (P : HIVRates) (d : ℝ → ℝ)
    {g₁ g₂ : ℝ → ℝ} (z₁ z₂ : ℝ → ℝ) (u₀ : StateVec) {T : ℝ} (hT : 0 ≤ T) {EStar : ℝ → ℝ}
    (hg₁ : ∀ t ∈ Set.Icc 0 T,
      g₁ t = forwardTrajectory P d EStar u₀ T t 0 + forwardTrajectory P d EStar u₀ T t 1)
    (hg₂ : ∀ t ∈ Set.Icc 0 T, g₂ t = forwardTrajectory P d EStar u₀ T t 2) :
    dataMisfitFunctional P d g₁ g₂ z₁ z₂ u₀ T EStar = 0 :=
  stateDataMisfit_eq_zero_of_exact z₁ z₂ hT hg₁ hg₂

/-- Exact vanishing $J(E^*) = 0$ of `tikhonovFunctional` when $E_0 = E^*$ and data are exact. -/
theorem tikhonovFunctional_eq_zero_of_exact (P : HIVRates) (d : ℝ → ℝ)
    {g₁ g₂ : ℝ → ℝ} (z₁ z₂ : ℝ → ℝ) {E₀ : ℝ → ℝ} (u₀ : StateVec) {T : ℝ} (hT : 0 ≤ T) (γ : ℝ)
    {EStar : ℝ → ℝ}
    (hg₁ : ∀ t ∈ Set.Icc 0 T,
      g₁ t = forwardTrajectory P d EStar u₀ T t 0 + forwardTrajectory P d EStar u₀ T t 1)
    (hg₂ : ∀ t ∈ Set.Icc 0 T, g₂ t = forwardTrajectory P d EStar u₀ T t 2)
    (hE₀ : ∀ t ∈ Set.Icc 0 T, E₀ t = EStar t) :
    tikhonovFunctional P d g₁ g₂ z₁ z₂ E₀ u₀ T γ EStar = 0 := by
  rw [tikhonovFunctional, dataMisfitFunctional_eq_zero_of_exact P d z₁ z₂ u₀ hT hg₁ hg₂]
  have hreg : (∫ t in (0 : ℝ)..T, (EStar t - E₀ t) ^ 2) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
      rw [Set.uIcc_of_le hT] at ht; simp [hE₀ t ht], intervalIntegral.integral_zero]
  rw [hreg]; ring

/-! ### 2. Sobolev Spaces $H_u^1(\Omega_t)$, $H_\lambda^1(\Omega_t)$, and $U$ -/

/-- Affine Sobolev trial set $H_u^1(\Omega_t) = \{u \in H^1(0, T)^3 \mid u(0) = u_0\}$ using
`TauCeti.W1p.intervalRepresentativeL`. -/
def stateSobolevSet (T : ℝ) (hT : 0 < T) (u₀ : StateVec) :
    Set (Fin 3 → TauCeti.W1p volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) :=
  { u | ∀ i : Fin 3,
      TauCeti.W1p.intervalRepresentativeL hT (u i) ⟨0, left_mem_Icc.2 hT.le⟩ = u₀ i }

theorem stateSobolevSet_def (T : ℝ) (hT : 0 < T) (u₀ : StateVec) : stateSobolevSet T hT u₀ =
    { u | ∀ i : Fin 3,
        TauCeti.W1p.intervalRepresentativeL hT (u i) ⟨0, left_mem_Icc.2 hT.le⟩ = u₀ i } := by rfl

@[simp, grind =] theorem mem_stateSobolevSet_iff {T : ℝ} (hT : 0 < T) {u₀ : StateVec}
    {u : Fin 3 → TauCeti.W1p volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2} :
    u ∈ stateSobolevSet T hT u₀ ↔ ∀ i : Fin 3,
      TauCeti.W1p.intervalRepresentativeL hT (u i) ⟨0, left_mem_Icc.2 hT.le⟩ = u₀ i := by rfl

/-- Homogeneous initial-pinned Sobolev submodule $H_{u,0}^1(\Omega_t)$ of state variations. -/
def stateZeroSobolevSpace (T : ℝ) (hT : 0 < T) :
    Submodule ℝ (Fin 3 → TauCeti.W1p volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) where
  carrier := { u | ∀ i : Fin 3,
      TauCeti.W1p.intervalRepresentativeL hT (u i) ⟨0, left_mem_Icc.2 hT.le⟩ = 0 }
  zero_mem' i := by simp
  add_mem' {u v} hu hv i := by
    change TauCeti.W1p.intervalRepresentativeL hT (u i + v i) ⟨0, left_mem_Icc.2 hT.le⟩ = 0
    rw [map_add, ContinuousMap.add_apply, hu i, hv i, add_zero]
  smul_mem' c {u} hu i := by
    change TauCeti.W1p.intervalRepresentativeL hT (c • u i) ⟨0, left_mem_Icc.2 hT.le⟩ = 0
    rw [map_smul, ContinuousMap.smul_apply, hu i, smul_zero]

@[simp, grind =] theorem mem_stateZeroSobolevSpace_iff {T : ℝ} (hT : 0 < T)
    {u : Fin 3 → TauCeti.W1p volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2} :
    u ∈ stateZeroSobolevSpace T hT ↔ ∀ i : Fin 3,
      TauCeti.W1p.intervalRepresentativeL hT (u i) ⟨0, left_mem_Icc.2 hT.le⟩ = 0 := by rfl

/-- Terminal-pinned adjoint Sobolev submodule $H_\lambda^1(\Omega_t)$. -/
def adjointSobolevSpace (T : ℝ) (hT : 0 < T) :
    Submodule ℝ (Fin 3 → TauCeti.W1p volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) where
  carrier := { lam | ∀ i : Fin 3,
      TauCeti.W1p.intervalRepresentativeL hT (lam i) ⟨T, right_mem_Icc.2 hT.le⟩ = 0 }
  zero_mem' i := by simp
  add_mem' {lam₁ lam₂} h₁ h₂ i := by
    change TauCeti.W1p.intervalRepresentativeL hT (lam₁ i + lam₂ i) ⟨T, right_mem_Icc.2 hT.le⟩ = 0
    rw [map_add, ContinuousMap.add_apply, h₁ i, h₂ i, add_zero]
  smul_mem' c {lam} h i := by
    change TauCeti.W1p.intervalRepresentativeL hT (c • lam i) ⟨T, right_mem_Icc.2 hT.le⟩ = 0
    rw [map_smul, ContinuousMap.smul_apply, h i, smul_zero]

@[simp, grind =] theorem mem_adjointSobolevSpace_iff {T : ℝ} (hT : 0 < T)
    {lam : Fin 3 → TauCeti.W1p volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2} :
    lam ∈ adjointSobolevSpace T hT ↔ ∀ i : Fin 3,
      TauCeti.W1p.intervalRepresentativeL hT (lam i) ⟨T, right_mem_Icc.2 hT.le⟩ = 0 := by rfl

/-- All-at-once product trial space $U = H_u^1(\Omega_t) \times H_\lambda^1(\Omega_t) \times
C(\Omega_t)$ on $\Omega_t = [0, T]$. -/
def allAtOnceSobolevSet (T : ℝ) (hT : 0 < T) (u₀ : StateVec) :
    Set ((Fin 3 → TauCeti.W1p volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) ×
      (Fin 3 → TauCeti.W1p volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) × (ℝ → ℝ)) :=
  { v | v.1 ∈ stateSobolevSet T hT u₀ ∧ v.2.1 ∈ adjointSobolevSpace T hT ∧
      ContinuousOn v.2.2 (Set.Icc 0 T) }

theorem allAtOnceSobolevSet_def (T : ℝ) (hT : 0 < T) (u₀ : StateVec) :
    allAtOnceSobolevSet T hT u₀ =
      { v | v.1 ∈ stateSobolevSet T hT u₀ ∧ v.2.1 ∈ adjointSobolevSpace T hT ∧
          ContinuousOn v.2.2 (Set.Icc 0 T) } := by rfl

@[simp, grind =] theorem mem_allAtOnceSobolevSet_iff {T : ℝ} (hT : 0 < T) {u₀ : StateVec}
    {v : (Fin 3 → TauCeti.W1p volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) ×
      (Fin 3 → TauCeti.W1p volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) × (ℝ → ℝ)} :
    v ∈ allAtOnceSobolevSet T hT u₀ ↔ v.1 ∈ stateSobolevSet T hT u₀ ∧
      v.2.1 ∈ adjointSobolevSpace T hT ∧ ContinuousOn v.2.2 (Set.Icc 0 T) := by rfl

/-- The constant Sobolev vector `i ↦ W1p.const (u₀ i)` belongs to `stateSobolevSet T hT u₀`. -/
theorem const_mem_stateSobolevSet {T : ℝ} (hT : 0 < T) (u₀ : StateVec) :
    (fun i : Fin 3 ↦ TauCeti.W1p.const (u₀ i)) ∈ stateSobolevSet T hT u₀ := by
  intro i; simp [TauCeti.W1p.intervalRepresentativeL_const]

/-- Affine coset characterization: $u \in H_u^1(\Omega_t) \iff u - v \in H_{u,0}^1(\Omega_t)$. -/
theorem mem_stateSobolevSet_iff_sub_mem {T : ℝ} (hT : 0 < T) {u₀ : StateVec}
    {u v : Fin 3 → TauCeti.W1p volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2}
    (hv : v ∈ stateSobolevSet T hT u₀) :
    u ∈ stateSobolevSet T hT u₀ ↔ u - v ∈ stateZeroSobolevSpace T hT := by
  simp only [mem_stateSobolevSet_iff, mem_stateZeroSobolevSpace_iff]
  refine ⟨fun hu i ↦ ?_, fun hsub i ↦ ?_⟩
  · change TauCeti.W1p.intervalRepresentativeL hT (u i - v i) ⟨0, left_mem_Icc.2 hT.le⟩ = 0
    rw [map_sub, ContinuousMap.sub_apply, hu i, hv i, sub_self]
  · have hi := hsub i
    change TauCeti.W1p.intervalRepresentativeL hT (u i - v i) ⟨0, left_mem_Icc.2 hT.le⟩ = 0 at hi
    rwa [map_sub, ContinuousMap.sub_apply, hv i, sub_eq_zero] at hi

/-- Non-emptiness of `stateSobolevSet T hT u₀`. -/
theorem nonempty_stateSobolevSet {T : ℝ} (hT : 0 < T) (u₀ : StateVec) :
    (stateSobolevSet T hT u₀).Nonempty := ⟨_, const_mem_stateSobolevSet hT u₀⟩

/-- Non-emptiness of $U = H_u^1(\Omega_t) \times H_\lambda^1(\Omega_t) \times C(\Omega_t)$. -/
theorem nonempty_allAtOnceSobolevSet {T : ℝ} (hT : 0 < T) (u₀ : StateVec) :
    (allAtOnceSobolevSet T hT u₀).Nonempty :=
  ⟨⟨fun i ↦ TauCeti.W1p.const (u₀ i), 0, fun _ ↦ 1⟩,
    const_mem_stateSobolevSet hT u₀, (adjointSobolevSpace T hT).zero_mem, continuousOn_const⟩

/-- Every classical forward solution on $[0, T]$ ($T > 0$) lifts to `stateSobolevSet T hT u₀`. -/
theorem exists_mem_stateSobolevSet_of_isForwardSolution {P : HIVRates} {T : ℝ} (hT : 0 < T)
    {d E : ℝ → ℝ} (hd : ContinuousOn d (Set.Icc 0 T)) (hE : ContinuousOn E (Set.Icc 0 T))
    {u₀ : StateVec} {u : ℝ → StateVec} (hu : IsForwardSolution P d E u₀ T u) :
    ∃ uSob : Fin 3 → TauCeti.W1p volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2,
      uSob ∈ stateSobolevSet T hT u₀ ∧
      (∀ (i : Fin 3) (t : Set.Icc 0 T),
        TauCeti.W1p.intervalRepresentativeL hT (uSob i) t = u t.1 i) ∧
      (∀ i : Fin 3, (TauCeti.W1p.gradient (uSob i) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 T)]
        fun t ↦ hivVectorField P d E t (u t) i) := by
  have hF_cont := continuousOn_hivVectorField_along P hd hE hu.continuousOn
  have hc1 (i : Fin 3) : ContDiffOn ℝ 1 (fun t ↦ u t i) (Set.Icc 0 T) := by
    refine (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hT)).2
      ⟨fun t ht ↦ (hu.hasDerivWithinAt_coord i ht).differentiableWithinAt, ?_⟩
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hF_cont).congr
      fun t ht ↦ (hu.hasDerivWithinAt_coord i ht).derivWithin (uniqueDiffOn_Icc hT t ht)
  choose uSob hu_val hu_grad using fun i ↦ TauCeti.W1p.exists_of_contDiffOn_Icc hT (hc1 i)
  have hrep (i : Fin 3) (t : Set.Icc 0 T) :
      TauCeti.W1p.intervalRepresentativeL hT (uSob i) t = u t.1 i :=
    TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn hT (uSob i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hu.continuousOn) (hu_val i) t.2
  refine ⟨uSob, fun i ↦ by rw [hrep i ⟨0, left_mem_Icc.2 hT.le⟩, hu.1], hrep, fun i ↦ ?_⟩
  refine (hu_grad i).trans ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (hu.hasDerivAt_coord i ht).deriv

/-! ### 3. Backward Adjoint HIV ODE and Global Well-Posedness -/

private def misfitChannel1 (g₁ z₁ : ℝ → ℝ) (u : ℝ → StateVec) (t : ℝ) : ℝ :=
  1 / ((u t 0 + u t 1) * Real.log 10) * (log10 (u t 0 + u t 1) - log10 (g₁ t)) * z₁ t

private def misfitChannel2 (g₂ z₂ : ℝ → ℝ) (u : ℝ → StateVec) (t : ℝ) : ℝ :=
  1 / (u t 2 * Real.log 10) * (log10 (u t 2) - log10 (g₂ t)) * z₂ t

private lemma continuousOn_misfitChannel1 {T : ℝ} {g₁ z₁ : ℝ → ℝ} {u : ℝ → StateVec}
    (hg₁ : IsAdmissibleObservation T g₁) (hz₁ : ContinuousOn z₁ (Set.Icc 0 T))
    (hu : ContinuousOn u (Set.Icc 0 T)) (hu01 : ∀ t ∈ Set.Icc 0 T, 0 < u t 0 + u t 1) :
    ContinuousOn (misfitChannel1 g₁ z₁ u) (Set.Icc 0 T) := by
  have hlog10_ne : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hu01_c : ContinuousOn (fun t ↦ u t 0 + u t 1) (Set.Icc 0 T) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp_continuousOn hu).add
      ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp_continuousOn hu)
  exact ((continuousOn_const.div (hu01_c.mul continuousOn_const)
    fun t ht ↦ mul_ne_zero (hu01 t ht).ne' hlog10_ne).mul
    ((continuousOn_log10.comp hu01_c hu01).sub hg₁.continuousOn_log10)).mul hz₁

private lemma continuousOn_misfitChannel2 {T : ℝ} {g₂ z₂ : ℝ → ℝ} {u : ℝ → StateVec}
    (hg₂ : IsAdmissibleObservation T g₂) (hz₂ : ContinuousOn z₂ (Set.Icc 0 T))
    (hu : ContinuousOn u (Set.Icc 0 T)) (hu2 : ∀ t ∈ Set.Icc 0 T, 0 < u t 2) :
    ContinuousOn (misfitChannel2 g₂ z₂ u) (Set.Icc 0 T) := by
  have hlog10_ne : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hu2_c : ContinuousOn (fun t ↦ u t 2) (Set.Icc 0 T) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp_continuousOn hu
  exact ((continuousOn_const.div (hu2_c.mul continuousOn_const)
    fun t ht ↦ mul_ne_zero (hu2 t ht).ne' hlog10_ne).mul
    ((continuousOn_log10.comp hu2_c hu2).sub hg₂.continuousOn_log10)).mul hz₂

/-- Right-hand side vector field $\tilde{f}(t, \lambda, u, E)$ of the backward adjoint HIV-1 ODE
system, with data-smoothing weights $z_1$ on the T-cell channel and $z_2$ on the virus channel. -/
def hivAdjointVectorField (P : HIVRates) (d E g₁ g₂ z₁ z₂ : ℝ → ℝ) (u : ℝ → StateVec)
    (t : ℝ) (lam : StateVec) : StateVec :=
  mkStateVec
    (lam 0 * P.β₁ * u t 2 + lam 0 * P.μ - lam 1 * P.β₁ * u t 2 + P.β₂ * lam 2 * u t 2 +
      1 / ((u t 0 + u t 1) * Real.log 10) * (log10 (u t 0 + u t 1) - log10 (g₁ t)) * z₁ t)
    (-lam 2 * P.ρ + d t * lam 1 * E t +
      1 / ((u t 0 + u t 1) * Real.log 10) * (log10 (u t 0 + u t 1) - log10 (g₁ t)) * z₁ t)
    (lam 0 * P.β₁ * u t 0 - lam 1 * P.β₁ * u t 0 + P.c * lam 2 + lam 2 * P.β₂ * u t 0 +
      1 / (u t 2 * Real.log 10) * (log10 (u t 2) - log10 (g₂ t)) * z₂ t)

theorem hivAdjointVectorField_def (P : HIVRates) (d E g₁ g₂ z₁ z₂ : ℝ → ℝ) (u : ℝ → StateVec)
    (t : ℝ) (lam : StateVec) :
    hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t lam =
      mkStateVec
        (lam 0 * P.β₁ * u t 2 + lam 0 * P.μ - lam 1 * P.β₁ * u t 2 + P.β₂ * lam 2 * u t 2 +
          1 / ((u t 0 + u t 1) * Real.log 10) * (log10 (u t 0 + u t 1) - log10 (g₁ t)) * z₁ t)
        (-lam 2 * P.ρ + d t * lam 1 * E t +
          1 / ((u t 0 + u t 1) * Real.log 10) * (log10 (u t 0 + u t 1) - log10 (g₁ t)) * z₁ t)
        (lam 0 * P.β₁ * u t 0 - lam 1 * P.β₁ * u t 0 + P.c * lam 2 + lam 2 * P.β₂ * u t 0 +
          1 / (u t 2 * Real.log 10) * (log10 (u t 2) - log10 (g₂ t)) * z₂ t) := by rfl

@[simp, grind =] theorem hivAdjointVectorField_zero (P : HIVRates) (d E g₁ g₂ z₁ z₂ : ℝ → ℝ)
    (u : ℝ → StateVec) (t : ℝ) (lam : StateVec) :
    hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t lam 0 =
      lam 0 * P.β₁ * u t 2 + lam 0 * P.μ - lam 1 * P.β₁ * u t 2 + P.β₂ * lam 2 * u t 2 +
        1 / ((u t 0 + u t 1) * Real.log 10) *
          (log10 (u t 0 + u t 1) - log10 (g₁ t)) * z₁ t := by rfl

@[simp, grind =] theorem hivAdjointVectorField_one (P : HIVRates) (d E g₁ g₂ z₁ z₂ : ℝ → ℝ)
    (u : ℝ → StateVec) (t : ℝ) (lam : StateVec) :
    hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t lam 1 =
      -lam 2 * P.ρ + d t * lam 1 * E t +
        1 / ((u t 0 + u t 1) * Real.log 10) *
          (log10 (u t 0 + u t 1) - log10 (g₁ t)) * z₁ t := by rfl

@[simp, grind =] theorem hivAdjointVectorField_two (P : HIVRates) (d E g₁ g₂ z₁ z₂ : ℝ → ℝ)
    (u : ℝ → StateVec) (t : ℝ) (lam : StateVec) :
    hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t lam 2 =
      lam 0 * P.β₁ * u t 0 - lam 1 * P.β₁ * u t 0 + P.c * lam 2 + lam 2 * P.β₂ * u t 0 +
        1 / (u t 2 * Real.log 10) * (log10 (u t 2) - log10 (g₂ t)) * z₂ t := by rfl

/-- Exact pointwise adjoint-linearization duality identity between `hivAdjointVectorField` and
`hivLinearizedField`. -/
theorem inner_hivAdjointVectorField_add_hivLinearizedField (P : HIVRates)
    (d E g₁ g₂ z₁ z₂ : ℝ → ℝ) (u : ℝ → StateVec) (EBar : ℝ → ℝ) (t : ℝ) (lam δu : StateVec) :
    ⟪hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t lam, δu⟫_ℝ +
        ⟪lam, hivLinearizedField P d E u EBar t δu⟫_ℝ =
      (1 / ((u t 0 + u t 1) * Real.log 10) *
          (log10 (u t 0 + u t 1) - log10 (g₁ t)) * z₁ t) * (δu 0 + δu 1) +
        (1 / (u t 2 * Real.log 10) * (log10 (u t 2) - log10 (g₂ t)) * z₂ t) * δu 2 -
        d t * lam 1 * u t 1 * EBar t := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, hivAdjointVectorField_zero,
    hivAdjointVectorField_one, hivAdjointVectorField_two, hivLinearizedField_zero,
    hivLinearizedField_one, hivLinearizedField_two, RCLike.inner_apply, conj_trivial]
  ring

/-- Explicit state-Lipschitz constant for `hivAdjointVectorField` with respect to `lam`. -/
def hivAdjointLipConst (P : HIVRates) (dMax eMax R : ℝ) : ℝ :=
  (4 * |P.β₁| + 2 * |P.β₂|) * max R 0 + |P.μ| + |P.ρ| + |P.c| + max dMax 0 * max eMax 0 + 1

theorem hivAdjointLipConst_def (P : HIVRates) (dMax eMax R : ℝ) :
    hivAdjointLipConst P dMax eMax R =
      (4 * |P.β₁| + 2 * |P.β₂|) * max R 0 +
        |P.μ| + |P.ρ| + |P.c| + max dMax 0 * max eMax 0 + 1 := by rfl

/-- Strict positivity of `hivAdjointLipConst`. -/
theorem hivAdjointLipConst_pos (P : HIVRates) (dMax eMax R : ℝ) :
    0 < hivAdjointLipConst P dMax eMax R := by unfold hivAdjointLipConst; positivity

private lemma abs_mul_le_mul_of_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hA : 0 ≤ A) :
    |a * b| ≤ A * B := by rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hA

/-- Uniform Lipschitz bound in `lam` for `hivAdjointVectorField`. -/
theorem norm_hivAdjointVectorField_sub_le (P : HIVRates) {d E g₁ g₂ z₁ z₂ : ℝ → ℝ}
    {u : ℝ → StateVec} {t dMax eMax R : ℝ} (hd : |d t| ≤ dMax) (hE : |E t| ≤ eMax)
    (hu : ‖u t‖ ≤ R) (x y : StateVec) :
    ‖hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t x -
        hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t y‖ ≤
      hivAdjointLipConst P dMax eMax R * ‖x - y‖ := by
  have huR : ‖u t‖ ≤ max R 0 := hu.trans (le_max_left R 0)
  have hu0 : |u t 0| ≤ max R 0 := (coord_le_norm (u t) 0).trans huR
  have hu2 : |u t 2| ≤ max R 0 := (coord_le_norm (u t) 2).trans huR
  have hx (i : Fin 3) : |x i - y i| ≤ ‖x - y‖ := coord_le_norm (x - y) i
  have hdE := abs_mul_le_mul_of_le (hd.trans (le_max_left dMax 0)) (hE.trans (le_max_left eMax 0))
    (le_max_right dMax 0)
  have hb12 (c u_i : ℝ) (hu_i : |u_i| ≤ max R 0) (j : Fin 3) :
      |(c * u_i) * (x j - y j)| ≤ (|c| * max R 0) * ‖x - y‖ :=
    abs_mul_le_mul_of_le (abs_mul_le_mul_of_le le_rfl hu_i (abs_nonneg c)) (hx j) (by positivity)
  have hc0 : |(hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t x -
      hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t y) 0| ≤
      ((2 * |P.β₁| + |P.β₂|) * max R 0 + |P.μ|) * ‖x - y‖ := by
    rw [show (hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t x -
        hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t y) 0 =
        ((P.β₁ * u t 2) * (x 0 - y 0) + P.μ * (x 0 - y 0)) - (P.β₁ * u t 2) * (x 1 - y 1) +
          (P.β₂ * u t 2) * (x 2 - y 2) by simp [PiLp.sub_apply]; ring]
    linarith [abs_add_le (((P.β₁ * u t 2) * (x 0 - y 0) + P.μ * (x 0 - y 0)) -
      (P.β₁ * u t 2) * (x 1 - y 1)) ((P.β₂ * u t 2) * (x 2 - y 2)),
      abs_sub ((P.β₁ * u t 2) * (x 0 - y 0) + P.μ * (x 0 - y 0)) ((P.β₁ * u t 2) * (x 1 - y 1)),
      abs_add_le ((P.β₁ * u t 2) * (x 0 - y 0)) (P.μ * (x 0 - y 0)),
      hb12 P.β₁ (u t 2) hu2 0, hb12 P.β₁ (u t 2) hu2 1, hb12 P.β₂ (u t 2) hu2 2,
      abs_mul_le_mul_of_le (le_rfl : |P.μ| ≤ |P.μ|) (hx 0) (abs_nonneg P.μ)]
  have hc1 : |(hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t x -
      hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t y) 1| ≤
      (|P.ρ| + max dMax 0 * max eMax 0) * ‖x - y‖ := by
    rw [show (hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t x -
        hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t y) 1 =
        (d t * E t) * (x 1 - y 1) - P.ρ * (x 2 - y 2) by simp [PiLp.sub_apply]; ring]
    linarith [abs_sub ((d t * E t) * (x 1 - y 1)) (P.ρ * (x 2 - y 2)),
      abs_mul_le_mul_of_le hdE (hx 1) (by positivity),
      abs_mul_le_mul_of_le (le_rfl : |P.ρ| ≤ |P.ρ|) (hx 2) (abs_nonneg P.ρ)]
  have hc2 : |(hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t x -
      hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t y) 2| ≤
      ((2 * |P.β₁| + |P.β₂|) * max R 0 + |P.c|) * ‖x - y‖ := by
    rw [show (hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t x -
        hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t y) 2 =
        ((P.β₁ * u t 0) * (x 0 - y 0) - (P.β₁ * u t 0) * (x 1 - y 1)) +
          P.c * (x 2 - y 2) + (P.β₂ * u t 0) * (x 2 - y 2) by simp [PiLp.sub_apply]; ring]
    linarith [abs_add_le (((P.β₁ * u t 0) * (x 0 - y 0) - (P.β₁ * u t 0) * (x 1 - y 1)) +
      (P.c * (x 2 - y 2))) ((P.β₂ * u t 0) * (x 2 - y 2)),
      abs_add_le ((P.β₁ * u t 0) * (x 0 - y 0) - (P.β₁ * u t 0) * (x 1 - y 1))
        (P.c * (x 2 - y 2)),
      abs_sub ((P.β₁ * u t 0) * (x 0 - y 0)) ((P.β₁ * u t 0) * (x 1 - y 1)),
      hb12 P.β₁ (u t 0) hu0 0, hb12 P.β₁ (u t 0) hu0 1, hb12 P.β₂ (u t 0) hu0 2,
      abs_mul_le_mul_of_le (le_rfl : |P.c| ≤ |P.c|) (hx 2) (abs_nonneg P.c)]
  have hsum := norm_le_sum_abs (hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t x -
    hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t y)
  rw [hivAdjointLipConst_def]; nlinarith [norm_nonneg (x - y)]

/-- Joint continuity of `(t, lam) ↦ hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t lam` on
$[0, T] \times \mathbb{R}^3$. -/
theorem continuousOn_hivAdjointVectorField (P : HIVRates) {T : ℝ}
    {d E g₁ g₂ z₁ z₂ : ℝ → ℝ} {u : ℝ → StateVec}
    (hd : ContinuousOn d (Set.Icc 0 T)) (hE : ContinuousOn E (Set.Icc 0 T))
    (hg₁ : IsAdmissibleObservation T g₁) (hg₂ : IsAdmissibleObservation T g₂)
    (hz₁ : ContinuousOn z₁ (Set.Icc 0 T)) (hz₂ : ContinuousOn z₂ (Set.Icc 0 T))
    (hu : ContinuousOn u (Set.Icc 0 T))
    (hu01 : ∀ t ∈ Set.Icc 0 T, 0 < u t 0 + u t 1) (hu2 : ∀ t ∈ Set.Icc 0 T, 0 < u t 2) :
    ContinuousOn (fun p : ℝ × StateVec ↦ hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u p.1 p.2)
      (Set.Icc 0 T ×ˢ Set.univ) := by
  let S : Set (ℝ × StateVec) := Set.Icc 0 T ×ˢ Set.univ
  have hpu (i : Fin 3) : ContinuousOn (fun p : ℝ × StateVec ↦ u p.1 i) S :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hu).comp
      continuous_fst.continuousOn fun _ hp ↦ hp.1
  have hpl (i : Fin 3) : ContinuousOn (fun p : ℝ × StateVec ↦ p.2 i) S :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd).continuousOn
  have hd' : ContinuousOn (fun p : ℝ × StateVec ↦ d p.1) S :=
    hd.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
  have hE' : ContinuousOn (fun p : ℝ × StateVec ↦ E p.1) S :=
    hE.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
  have hs1 : ContinuousOn (fun p : ℝ × StateVec ↦ misfitChannel1 g₁ z₁ u p.1) S :=
    (continuousOn_misfitChannel1 hg₁ hz₁ hu hu01).comp continuous_fst.continuousOn fun _ hp ↦ hp.1
  have hs2 : ContinuousOn (fun p : ℝ × StateVec ↦ misfitChannel2 g₂ z₂ u p.1) S :=
    (continuousOn_misfitChannel2 hg₂ hz₂ hu hu2).comp continuous_fst.continuousOn fun _ hp ↦ hp.1
  have h0a : ContinuousOn (fun p : ℝ × StateVec ↦ p.2 0 * P.β₁ * u p.1 2 + p.2 0 * P.μ) S :=
    (((hpl 0).mul continuousOn_const).mul (hpu 2)).add ((hpl 0).mul continuousOn_const)
  have h0b : ContinuousOn
      (fun p : ℝ × StateVec ↦ -p.2 1 * P.β₁ * u p.1 2 + P.β₂ * p.2 2 * u p.1 2) S :=
    (((hpl 1).neg.mul continuousOn_const).mul (hpu 2)).add
      ((continuousOn_const.mul (hpl 2)).mul (hpu 2))
  have h0 : ContinuousOn
      (fun p : ℝ × StateVec ↦ hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u p.1 p.2 0) S :=
    ((h0a.add h0b).add hs1).congr fun p _ ↦ by simp [misfitChannel1]; ring
  have h1 : ContinuousOn
      (fun p : ℝ × StateVec ↦ hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u p.1 p.2 1) S :=
    ((((hpl 2).neg.mul (continuousOn_const (c := P.ρ))).add ((hd'.mul (hpl 1)).mul hE')).add
      hs1).congr fun p _ ↦ by simp [misfitChannel1]
  have h2a : ContinuousOn
      (fun p : ℝ × StateVec ↦ p.2 0 * P.β₁ * u p.1 0 - p.2 1 * P.β₁ * u p.1 0) S :=
    (((hpl 0).mul continuousOn_const).mul (hpu 0)).sub
      (((hpl 1).mul continuousOn_const).mul (hpu 0))
  have h2b : ContinuousOn
      (fun p : ℝ × StateVec ↦ P.c * p.2 2 + p.2 2 * P.β₂ * u p.1 0) S :=
    (continuousOn_const.mul (hpl 2)).add (((hpl 2).mul continuousOn_const).mul (hpu 0))
  have h2 : ContinuousOn
      (fun p : ℝ × StateVec ↦ hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u p.1 p.2 2) S :=
    ((h2a.add h2b).add hs2).congr fun p _ ↦ by simp [misfitChannel2]; ring
  exact (continuousOn_mkStateVec_comp h0 h1 h2).congr fun p _ ↦ (mkStateVec_eta _).symm

/-- Continuity of `t ↦ hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t (lam t)` along continuous
curves `u` and `lam` on $[0, T]$. -/
theorem continuousOn_hivAdjointVectorField_along (P : HIVRates) {T : ℝ}
    {d E g₁ g₂ z₁ z₂ : ℝ → ℝ} {u lam : ℝ → StateVec}
    (hd : ContinuousOn d (Set.Icc 0 T)) (hE : ContinuousOn E (Set.Icc 0 T))
    (hg₁ : IsAdmissibleObservation T g₁) (hg₂ : IsAdmissibleObservation T g₂)
    (hz₁ : ContinuousOn z₁ (Set.Icc 0 T)) (hz₂ : ContinuousOn z₂ (Set.Icc 0 T))
    (hu : ContinuousOn u (Set.Icc 0 T))
    (hu01 : ∀ t ∈ Set.Icc 0 T, 0 < u t 0 + u t 1) (hu2 : ∀ t ∈ Set.Icc 0 T, 0 < u t 2)
    (hlam : ContinuousOn lam (Set.Icc 0 T)) :
    ContinuousOn (fun t ↦ hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t (lam t)) (Set.Icc 0 T) := by
  have hpu (i : Fin 3) : ContinuousOn (fun t ↦ u t i) (Set.Icc 0 T) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hu
  have hpl (i : Fin 3) : ContinuousOn (fun t ↦ lam t i) (Set.Icc 0 T) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hlam
  have hs1 := continuousOn_misfitChannel1 hg₁ hz₁ hu hu01
  have hs2 := continuousOn_misfitChannel2 hg₂ hz₂ hu hu2
  have h0 : ContinuousOn (fun t ↦ hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t (lam t) 0)
      (Set.Icc 0 T) :=
    ((((((hpl 0).mul (continuousOn_const (c := P.β₁))).mul (hpu 2)).add
      ((hpl 0).mul (continuousOn_const (c := P.μ)))).sub
      (((hpl 1).mul (continuousOn_const (c := P.β₁))).mul (hpu 2))).add
      (((continuousOn_const (c := P.β₂)).mul (hpl 2)).mul (hpu 2))).add hs1
  have h1 : ContinuousOn (fun t ↦ hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t (lam t) 1)
      (Set.Icc 0 T) :=
    (((hpl 2).neg.mul (continuousOn_const (c := P.ρ))).add ((hd.mul (hpl 1)).mul hE)).add hs1
  have h2 : ContinuousOn (fun t ↦ hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t (lam t) 2)
      (Set.Icc 0 T) :=
    ((((((hpl 0).mul (continuousOn_const (c := P.β₁))).mul (hpu 0)).sub
      (((hpl 1).mul (continuousOn_const (c := P.β₁))).mul (hpu 0))).add
      ((continuousOn_const (c := P.c)).mul (hpl 2))).add
      (((hpl 2).mul (continuousOn_const (c := P.β₂))).mul (hpu 0))).add hs2
  exact (continuousOn_mkStateVec_comp h0 h1 h2).congr fun _ _ ↦ (mkStateVec_eta _).symm

/-- Predicate stating that $\lambda : \mathbb{R} \to \mathbb{R}^3$ solves the backward adjoint HIV
terminal-value problem on $[0, T]$ with terminal condition $\lambda(T) = 0$. -/
def IsAdjointSolution (P : HIVRates) (d E g₁ g₂ z₁ z₂ : ℝ → ℝ) (u : ℝ → StateVec) (T : ℝ)
    (lam : ℝ → StateVec) : Prop :=
  lam T = 0 ∧ ∀ t ∈ Set.Icc 0 T,
    HasDerivWithinAt lam (hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t (lam t)) (Set.Icc 0 T) t

/-- Explicit definition of `IsAdjointSolution`. -/
theorem isAdjointSolution_def (P : HIVRates) (d E g₁ g₂ z₁ z₂ : ℝ → ℝ) (u : ℝ → StateVec)
    (T : ℝ) (lam : ℝ → StateVec) :
    IsAdjointSolution P d E g₁ g₂ z₁ z₂ u T lam =
      (lam T = 0 ∧ ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt lam (hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t (lam t))
          (Set.Icc 0 T) t) := by rfl

@[simp] theorem isAdjointSolution_iff (P : HIVRates) (d E g₁ g₂ z₁ z₂ : ℝ → ℝ) (u : ℝ → StateVec)
    (T : ℝ) (lam : ℝ → StateVec) :
    IsAdjointSolution P d E g₁ g₂ z₁ z₂ u T lam ↔
      lam T = 0 ∧ ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt lam (hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t (lam t))
          (Set.Icc 0 T) t := by rfl

/-- Any backward adjoint solution on $[0, T]$ is continuous on $[0, T]$. -/
theorem IsAdjointSolution.continuousOn {P : HIVRates} {d E g₁ g₂ z₁ z₂ : ℝ → ℝ}
    {u : ℝ → StateVec} {T : ℝ} {lam : ℝ → StateVec}
    (hlam : IsAdjointSolution P d E g₁ g₂ z₁ z₂ u T lam) :
    ContinuousOn lam (Set.Icc 0 T) := fun t ht ↦ (hlam.2 t ht).continuousWithinAt

/-- Any backward adjoint solution on $[0, T]$ has a two-sided derivative on $(0, T)$. -/
theorem IsAdjointSolution.hasDerivAt {P : HIVRates} {d E g₁ g₂ z₁ z₂ : ℝ → ℝ}
    {u : ℝ → StateVec} {T : ℝ} {lam : ℝ → StateVec}
    (hlam : IsAdjointSolution P d E g₁ g₂ z₁ z₂ u T lam) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt lam (hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t (lam t)) t :=
  (hlam.2 t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Coordinatewise `HasDerivWithinAt` on $[0, T]$ for an adjoint solution. -/
theorem IsAdjointSolution.hasDerivWithinAt_coord {P : HIVRates} {d E g₁ g₂ z₁ z₂ : ℝ → ℝ}
    {u : ℝ → StateVec} {T : ℝ} {lam : ℝ → StateVec}
    (hlam : IsAdjointSolution P d E g₁ g₂ z₁ z₂ u T lam) (i : Fin 3) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun r ↦ lam r i)
      (hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t (lam t) i) (Set.Icc 0 T) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t (hlam.2 t ht)

/-- Every backward adjoint solution on $[0, T]$ lifts to `adjointSobolevSpace T hT`. -/
theorem exists_mem_adjointSobolevSpace_of_isAdjointSolution {P : HIVRates} {T : ℝ} (hT : 0 < T)
    {d E g₁ g₂ z₁ z₂ : ℝ → ℝ} {u lam : ℝ → StateVec}
    (hd : ContinuousOn d (Set.Icc 0 T)) (hE : ContinuousOn E (Set.Icc 0 T))
    (hg₁ : IsAdmissibleObservation T g₁) (hg₂ : IsAdmissibleObservation T g₂)
    (hz₁ : ContinuousOn z₁ (Set.Icc 0 T)) (hz₂ : ContinuousOn z₂ (Set.Icc 0 T))
    (hu : ContinuousOn u (Set.Icc 0 T))
    (hu01 : ∀ t ∈ Set.Icc 0 T, 0 < u t 0 + u t 1) (hu2 : ∀ t ∈ Set.Icc 0 T, 0 < u t 2)
    (hlam : IsAdjointSolution P d E g₁ g₂ z₁ z₂ u T lam) :
    ∃ lamSob : Fin 3 → TauCeti.W1p volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2,
      lamSob ∈ adjointSobolevSpace T hT ∧
      (∀ (i : Fin 3) (t : Set.Icc 0 T),
        TauCeti.W1p.intervalRepresentativeL hT (lamSob i) t = lam t.1 i) ∧
      (∀ i : Fin 3, (TauCeti.W1p.gradient (lamSob i) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 T)]
        fun t ↦ hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t (lam t) i) := by
  have hF := continuousOn_hivAdjointVectorField_along P hd hE hg₁ hg₂ hz₁ hz₂ hu hu01 hu2
    hlam.continuousOn
  have hc1 (i : Fin 3) : ContDiffOn ℝ 1 (fun t ↦ lam t i) (Set.Icc 0 T) := by
    refine (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hT)).2
      ⟨fun t ht ↦ (hlam.hasDerivWithinAt_coord i ht).differentiableWithinAt, ?_⟩
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hF).congr
      fun t ht ↦ (hlam.hasDerivWithinAt_coord i ht).derivWithin (uniqueDiffOn_Icc hT t ht)
  choose lamSob hval hgrad using fun i ↦ TauCeti.W1p.exists_of_contDiffOn_Icc hT (hc1 i)
  have hrep (i : Fin 3) (t : Set.Icc 0 T) :
      TauCeti.W1p.intervalRepresentativeL hT (lamSob i) t = lam t.1 i :=
    TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn hT (lamSob i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hlam.continuousOn) (hval i) t.2
  refine ⟨lamSob, fun i ↦ by rw [hrep i ⟨T, right_mem_Icc.2 hT.le⟩, hlam.1]; rfl, hrep, fun i ↦ ?_⟩
  refine (hgrad i).trans ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hlam.hasDerivAt ht)).deriv

private lemma hasDerivWithinAt_time_reversal {T : ℝ} {f : ℝ → StateVec} {v : StateVec} {t : ℝ}
    (hf : HasDerivWithinAt f v (Set.Icc 0 T) (T - t)) :
    HasDerivWithinAt (fun r ↦ f (T - r)) (-v) (Set.Icc 0 T) t := by
  have hmaps : Set.MapsTo (fun r ↦ T - r) (Set.Icc 0 T) (Set.Icc 0 T) :=
    fun r hr ↦ ⟨sub_nonneg.2 hr.2, sub_le_self T hr.1⟩
  have hsub : HasDerivWithinAt (fun r : ℝ ↦ T - r) (-1 : ℝ) (Set.Icc 0 T) t :=
    (((hasDerivAt_const t T).sub (hasDerivAt_id t)).hasDerivWithinAt
      (s := Set.Icc 0 T)).congr_deriv (by ring)
  exact (hf.scomp t hsub hmaps).congr_deriv (by simp)

/-- Unique global solution $\lambda(t)$ of the backward adjoint HIV ODE on $[0, T]$ with terminal
condition $\lambda(T) = 0$. -/
def adjointTrajectory (P : HIVRates) (d E g₁ g₂ z₁ z₂ : ℝ → ℝ) (u : ℝ → StateVec)
    (T : ℝ) : ℝ → StateVec :=
  dite (∃ lam, IsAdjointSolution P d E g₁ g₂ z₁ z₂ u T lam) (h := Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ fun _ ↦ 0)

/-- Terminal condition `adjointTrajectory P d E g₁ g₂ z₁ z₂ u T T = 0`. -/
@[simp] theorem adjointTrajectory_terminal (P : HIVRates) (d E g₁ g₂ z₁ z₂ : ℝ → ℝ)
    (u : ℝ → StateVec) (T : ℝ) :
    adjointTrajectory P d E g₁ g₂ z₁ z₂ u T T = 0 := by
  unfold adjointTrajectory; split_ifs with h
  · exact (Classical.choose_spec h).1
  · rfl

/-- Continuity of `adjointTrajectory` on $[0, T]$. -/
theorem continuousOn_adjointTrajectory (P : HIVRates) (d E g₁ g₂ z₁ z₂ : ℝ → ℝ)
    (u : ℝ → StateVec) (T : ℝ) :
    ContinuousOn (adjointTrajectory P d E g₁ g₂ z₁ z₂ u T) (Set.Icc 0 T) := by
  unfold adjointTrajectory; split_ifs with h
  · exact (Classical.choose_spec h).continuousOn
  · exact continuousOn_const

/-- Global existence of the backward adjoint HIV trajectory on $[0, T]$ ($T \ge 0$), proved via
time reversal $s \mapsto T - s$ and `exists_global_ode_on_Icc`. -/
theorem isAdjointSolution_adjointTrajectory (P : HIVRates) {T : ℝ} (hT : 0 ≤ T)
    {d E g₁ g₂ z₁ z₂ : ℝ → ℝ} {u : ℝ → StateVec}
    (hd : ContinuousOn d (Set.Icc 0 T)) (hE : ContinuousOn E (Set.Icc 0 T))
    (hg₁ : IsAdmissibleObservation T g₁) (hg₂ : IsAdmissibleObservation T g₂)
    (hz₁ : ContinuousOn z₁ (Set.Icc 0 T)) (hz₂ : ContinuousOn z₂ (Set.Icc 0 T))
    (hu : ContinuousOn u (Set.Icc 0 T))
    (hu01 : ∀ t ∈ Set.Icc 0 T, 0 < u t 0 + u t 1) (hu2 : ∀ t ∈ Set.Icc 0 T, 0 < u t 2) :
    IsAdjointSolution P d E g₁ g₂ z₁ z₂ u T (adjointTrajectory P d E g₁ g₂ z₁ z₂ u T) := by
  obtain ⟨dMax, hdMax⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  obtain ⟨eMax, heMax⟩ := isCompact_Icc.exists_bound_of_continuousOn hE
  obtain ⟨Ru, hRu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  have hadj_cont := continuousOn_hivAdjointVectorField P hd hE hg₁ hg₂ hz₁ hz₂ hu hu01 hu2
  let vRev : ℝ → StateVec → StateVec :=
    fun s x ↦ -hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u (T - s) x
  have hrev_map : Continuous (fun p : ℝ × StateVec ↦ (T - p.1, p.2)) :=
    ((continuous_const (y := T)).sub continuous_fst).prodMk continuous_snd
  have hvRev_cont : ContinuousOn (fun p : ℝ × StateVec ↦ vRev p.1 p.2)
      (Set.Icc 0 T ×ˢ Set.univ) :=
    (hadj_cont.comp hrev_map.continuousOn
      fun p (hp : p ∈ Set.Icc 0 T ×ˢ Set.univ) ↦
        ⟨⟨sub_nonneg.2 hp.1.2, sub_le_self T hp.1.1⟩, trivial⟩).neg
  have hvRev_lip : ∀ s ∈ Set.Icc 0 T, ∀ x y : StateVec,
      ‖vRev s x - vRev s y‖ ≤ hivAdjointLipConst P dMax eMax Ru * ‖x - y‖ := by
    intro s hs x y
    have hs' : T - s ∈ Set.Icc 0 T := ⟨sub_nonneg.2 hs.2, sub_le_self T hs.1⟩
    have heq : vRev s x - vRev s y =
        -(hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u (T - s) x -
          hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u (T - s) y) := by dsimp only [vRev]; abel
    rw [heq, norm_neg]
    exact norm_hivAdjointVectorField_sub_le P
      (by simpa [Real.norm_eq_abs] using hdMax (T - s) hs')
      (by simpa [Real.norm_eq_abs] using heMax (T - s) hs') (hRu (T - s) hs') x y
  obtain ⟨w, _, hw0, hw_deriv⟩ := exists_global_ode_on_Icc hT hvRev_cont
    (hivAdjointLipConst_pos P dMax eMax Ru) hvRev_lip 0
  let lam : ℝ → StateVec := fun t ↦ w (T - t)
  have hsol : IsAdjointSolution P d E g₁ g₂ z₁ z₂ u T lam := by
    refine ⟨by simp [lam, hw0], fun t ht ↦ ?_⟩
    have hd_rev := hasDerivWithinAt_time_reversal (hw_deriv (T - t)
      ⟨sub_nonneg.2 ht.2, sub_le_self T ht.1⟩)
    have hcancel : -vRev (T - t) (w (T - t)) =
        hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t (lam t) := by simp [vRev, lam, sub_sub_cancel]
    rwa [hcancel] at hd_rev
  unfold adjointTrajectory; split_ifs with h
  · exact Classical.choose_spec h
  · exact absurd ⟨lam, hsol⟩ h

/-- Uniqueness on $[0, T]$ of any solution to the backward adjoint HIV ODE. -/
theorem eq_adjointTrajectory_of_isAdjointSolution (P : HIVRates) {T : ℝ}
    {d E g₁ g₂ z₁ z₂ : ℝ → ℝ} {u lam : ℝ → StateVec}
    (hd : ContinuousOn d (Set.Icc 0 T)) (hE : ContinuousOn E (Set.Icc 0 T))
    (hu : ContinuousOn u (Set.Icc 0 T))
    (hlam : IsAdjointSolution P d E g₁ g₂ z₁ z₂ u T lam) :
    ∀ t ∈ Set.Icc 0 T, lam t = adjointTrajectory P d E g₁ g₂ z₁ z₂ u T t := by
  intro t ht
  have hadj : IsAdjointSolution P d E g₁ g₂ z₁ z₂ u T
      (adjointTrajectory P d E g₁ g₂ z₁ z₂ u T) := by
    unfold adjointTrajectory; split_ifs with h
    · exact Classical.choose_spec h
    · exact absurd ⟨lam, hlam⟩ h
  obtain ⟨dMax, hdMax⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  obtain ⟨eMax, heMax⟩ := isCompact_Icc.exists_bound_of_continuousOn hE
  obtain ⟨Ru, hRu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  let vRev : ℝ → StateVec → StateVec :=
    fun s x ↦ -hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u (T - s) x
  let K : ℝ≥0 := Real.toNNReal (hivAdjointLipConst P dMax eMax Ru)
  have hlip : ∀ s ∈ Set.Ico 0 T, LipschitzOnWith K (vRev s) Set.univ := by
    intro s hs
    have hs' : T - s ∈ Set.Icc 0 T := ⟨sub_nonneg.2 hs.2.le, sub_le_self T hs.1⟩
    rw [lipschitzOnWith_iff_dist_le_mul]; intro x _ y _
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (hivAdjointLipConst_pos _ _ _ _).le]
    have heq : vRev s x - vRev s y =
        -(hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u (T - s) x -
          hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u (T - s) y) := by dsimp only [vRev]; abel
    rw [heq, norm_neg]
    exact norm_hivAdjointVectorField_sub_le P
      (by simpa [Real.norm_eq_abs] using hdMax (T - s) hs')
      (by simpa [Real.norm_eq_abs] using heMax (T - s) hs') (hRu (T - s) hs') x y
  let w₁ : ℝ → StateVec := fun s ↦ lam (T - s)
  let w₂ : ℝ → StateVec := fun s ↦ adjointTrajectory P d E g₁ g₂ z₁ z₂ u T (T - s)
  have hmaps : Set.MapsTo (fun s ↦ T - s) (Set.Icc 0 T) (Set.Icc 0 T) :=
    fun s hs ↦ ⟨sub_nonneg.2 hs.2, sub_le_self T hs.1⟩
  have hw₁_cont := hlam.continuousOn.comp (continuous_const.sub continuous_id).continuousOn hmaps
  have hw₂_cont := hadj.continuousOn.comp (continuous_const.sub continuous_id).continuousOn hmaps
  have hw₁_right : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt w₁ (vRev s (w₁ s)) (Set.Ici s) s :=
    fun s hs ↦ (hasDerivWithinAt_time_reversal
      (hlam.2 (T - s) (hmaps (Set.Ico_subset_Icc_self hs)))).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨Set.Iio T, isOpen_Iio, hs.2, fun r hr ↦ ⟨hs.1.trans hr.2, hr.1.le⟩⟩)
  have hw₂_right : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt w₂ (vRev s (w₂ s)) (Set.Ici s) s :=
    fun s hs ↦ (hasDerivWithinAt_time_reversal
      (hadj.2 (T - s) (hmaps (Set.Ico_subset_Icc_self hs)))).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨Set.Iio T, isOpen_Iio, hs.2, fun r hr ↦ ⟨hs.1.trans hr.2, hr.1.le⟩⟩)
  have hdist := dist_le_of_trajectories_ODE_of_mem (v := vRev)
    (s := fun _ ↦ Set.univ) (K := K) (a := 0) (b := T) (δ := 0)
    hlip hw₁_cont hw₁_right (fun _ _ ↦ trivial) hw₂_cont hw₂_right (fun _ _ ↦ trivial)
    (by change dist (lam (T - 0)) (adjointTrajectory P d E g₁ g₂ z₁ z₂ u T (T - 0)) ≤ 0
        simp [hlam.1]) (T - t) (hmaps ht)
  rw [zero_mul] at hdist
  simpa [w₁, w₂, sub_sub_cancel] using dist_le_zero.1 hdist

/-- Backward Volterra integral representation
$\lambda(t) = -\int_t^T \tilde{f}(s, \lambda(s))\,ds$ for any adjoint solution on $[0, T]$. -/
theorem IsAdjointSolution.eq_neg_integral {P : HIVRates} {T : ℝ}
    {d E g₁ g₂ z₁ z₂ : ℝ → ℝ} {u lam : ℝ → StateVec}
    (hd : ContinuousOn d (Set.Icc 0 T)) (hE : ContinuousOn E (Set.Icc 0 T))
    (hg₁ : IsAdmissibleObservation T g₁) (hg₂ : IsAdmissibleObservation T g₂)
    (hz₁ : ContinuousOn z₁ (Set.Icc 0 T)) (hz₂ : ContinuousOn z₂ (Set.Icc 0 T))
    (hu : ContinuousOn u (Set.Icc 0 T))
    (hu01 : ∀ t ∈ Set.Icc 0 T, 0 < u t 0 + u t 1) (hu2 : ∀ t ∈ Set.Icc 0 T, 0 < u t 2)
    (hlam : IsAdjointSolution P d E g₁ g₂ z₁ z₂ u T lam) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    lam t = -∫ s in t..T, hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u s (lam s) := by
  have hF := continuousOn_hivAdjointVectorField_along P hd hE hg₁ hg₂ hz₁ hz₂ hu hu01 hu2
    hlam.continuousOn
  have hsub : Set.Icc t T ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_left ht.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2
    (hlam.continuousOn.mono hsub) (fun s hs ↦ hlam.hasDerivAt ⟨ht.1.trans_lt hs.1, hs.2⟩)
    ((hF.mono hsub).intervalIntegrable_of_Icc ht.2)
  rw [hftc, hlam.1, zero_sub, neg_neg]

private lemma backward_gronwall_on_Icc {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    {g F : ℝ → StateVec} {a : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 T))
    (hF : ContinuousOn F (Set.Icc 0 T)) (ha : ContinuousOn a (Set.Icc 0 T))
    (ha_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ a s)
    (hint : ∀ t ∈ Set.Icc 0 T, g t = -∫ s in t..T, F s)
    (hpt : ∀ s ∈ Set.Icc 0 T, ‖F s‖ ≤ a s + L * ‖g s‖) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖g t‖ ≤ (∫ s in (0 : ℝ)..T, a s) * Real.exp (L * T) := by
  let φ : ℝ → ℝ := fun r ↦ ‖g (T - r)‖
  have hmaps : Set.MapsTo (fun r ↦ T - r) (Set.Icc 0 T) (Set.Icc 0 T) :=
    fun r hr ↦ ⟨sub_nonneg.2 hr.2, sub_le_self T hr.1⟩
  have hrev_c : ContinuousOn (fun r ↦ T - r) (Set.Icc 0 T) :=
    ((continuous_const (y := T)).sub continuous_id).continuousOn
  have hφ_cont : ContinuousOn φ (Set.Icc 0 T) := (hg.comp hrev_c hmaps).norm
  have hF_rev : ContinuousOn (fun s ↦ F (T - s)) (Set.Icc 0 T) := hF.comp hrev_c hmaps
  have ha_rev : ContinuousOn (fun s ↦ a (T - s)) (Set.Icc 0 T) := ha.comp hrev_c hmaps
  let A := ∫ s in (0 : ℝ)..T, a s
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg (μ := volume) hT ha_nn
  have hφ_int_le : ∀ r ∈ Set.Icc 0 T, φ r ≤ A + L * ∫ s in (0 : ℝ)..r, φ s := by
    intro r hr
    have heq := hint (T - r) ⟨sub_nonneg.2 hr.2, sub_le_self T hr.1⟩
    have hcomp := intervalIntegral.integral_comp_sub_left F T (a := 0) (b := r)
    rw [sub_zero] at hcomp
    have hsub_r : Set.Icc 0 r ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right hr.2
    have hiF := (hF_rev.norm.mono hsub_r).intervalIntegrable_of_Icc (μ := volume) hr.1
    have hia := (ha_rev.mono hsub_r).intervalIntegrable_of_Icc (μ := volume) hr.1
    have hiφ := (hφ_cont.mono hsub_r).intervalIntegrable_of_Icc (μ := volume) hr.1
    have ha_mono : (∫ s in (0 : ℝ)..r, a (T - s)) ≤ A := by
      have hc := intervalIntegral.integral_comp_sub_left a T (a := 0) (b := r)
      rw [sub_zero] at hc
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((ha.mono (Set.Icc_subset_Icc_right (sub_le_self T hr.1))).intervalIntegrable_of_Icc
          (μ := volume) (sub_nonneg.2 hr.2))
        ((ha.mono (Set.Icc_subset_Icc_left (sub_nonneg.2 hr.2))).intervalIntegrable_of_Icc
          (μ := volume) (sub_le_self T hr.1))
      have hnn := intervalIntegral.integral_nonneg (μ := volume) (sub_nonneg.2 hr.2)
        fun x hx ↦ ha_nn x ⟨hx.1, hx.2.trans (sub_le_self T hr.1)⟩
      dsimp only [A]; linarith
    calc φ r = ‖∫ s in (0 : ℝ)..r, F (T - s)‖ := by dsimp only [φ]; rw [heq, ← hcomp, norm_neg]
      _ ≤ ∫ s in (0 : ℝ)..r, ‖F (T - s)‖ := intervalIntegral.norm_integral_le_integral_norm hr.1
      _ ≤ ∫ s in (0 : ℝ)..r, (a (T - s) + L * φ s) :=
          intervalIntegral.integral_mono_on hr.1 hiF (hia.add (hiφ.const_mul L))
            fun s hs ↦ hpt (T - s) (hmaps (hsub_r hs))
      _ = (∫ s in (0 : ℝ)..r, a (T - s)) + L * ∫ s in (0 : ℝ)..r, φ s := by
          rw [intervalIntegral.integral_add hia (hiφ.const_mul L),
            intervalIntegral.integral_const_mul]
      _ ≤ A + L * ∫ s in (0 : ℝ)..r, φ s := add_le_add ha_mono le_rfl
  have hs_t : T - t ∈ Set.Icc 0 T := hmaps ht
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont hL hφ_int_le (T - t) hs_t
  rw [sub_zero] at hgron
  have hexp : Real.exp (L * (T - t)) ≤ Real.exp (L * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs_t.2 hL)
  simpa [φ, A, sub_sub_cancel] using hgron.trans (mul_le_mul_of_nonneg_left hexp hA_nn)

/-- Uniform Grönwall bound on the backward adjoint trajectory across $[0, T]$ in terms of a bound
`srcMax` on the inhomogeneous misfit source `‖hivAdjointVectorField ... 0‖`. -/
theorem norm_adjointTrajectory_le (P : HIVRates) {T dMax eMax Ru srcMax : ℝ} (hT : 0 ≤ T)
    {d E g₁ g₂ z₁ z₂ : ℝ → ℝ} {u : ℝ → StateVec}
    (hd : ContinuousOn d (Set.Icc 0 T)) (hd_le : ∀ s ∈ Set.Icc 0 T, |d s| ≤ dMax)
    (hE : ContinuousOn E (Set.Icc 0 T)) (hE_le : ∀ s ∈ Set.Icc 0 T, |E s| ≤ eMax)
    (hg₁ : IsAdmissibleObservation T g₁) (hg₂ : IsAdmissibleObservation T g₂)
    (hz₁ : ContinuousOn z₁ (Set.Icc 0 T)) (hz₂ : ContinuousOn z₂ (Set.Icc 0 T))
    (hu : ContinuousOn u (Set.Icc 0 T)) (hu_le : ∀ s ∈ Set.Icc 0 T, ‖u s‖ ≤ Ru)
    (hu01 : ∀ s ∈ Set.Icc 0 T, 0 < u s 0 + u s 1) (hu2 : ∀ s ∈ Set.Icc 0 T, 0 < u s 2)
    (hsrc_nn : 0 ≤ srcMax)
    (hsrc : ∀ s ∈ Set.Icc 0 T, ‖hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u s 0‖ ≤ srcMax)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖adjointTrajectory P d E g₁ g₂ z₁ z₂ u T t‖ ≤
      (T * srcMax) * Real.exp (hivAdjointLipConst P dMax eMax Ru * T) := by
  have hsol := isAdjointSolution_adjointTrajectory P hT hd hE hg₁ hg₂ hz₁ hz₂ hu hu01 hu2
  have hbound := backward_gronwall_on_Icc hT (hivAdjointLipConst_pos P dMax eMax Ru).le
    hsol.continuousOn
    (continuousOn_hivAdjointVectorField_along P hd hE hg₁ hg₂ hz₁ hz₂ hu hu01 hu2
      hsol.continuousOn)
    (a := fun _ ↦ srcMax) continuousOn_const (fun _ _ ↦ hsrc_nn)
    (fun s hs ↦ hsol.eq_neg_integral hd hE hg₁ hg₂ hz₁ hz₂ hu hu01 hu2 hs)
    (fun s hs ↦ by
      have hlip := norm_hivAdjointVectorField_sub_le (g₁ := g₁) (g₂ := g₂) (z₁ := z₁) (z₂ := z₂) P
        (hd_le s hs) (hE_le s hs) (hu_le s hs)
        (adjointTrajectory P d E g₁ g₂ z₁ z₂ u T s) 0
      rw [sub_zero] at hlip
      have htri : ‖hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u s
          (adjointTrajectory P d E g₁ g₂ z₁ z₂ u T s)‖ ≤
          ‖hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u s 0‖ +
            ‖hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u s
                (adjointTrajectory P d E g₁ g₂ z₁ z₂ u T s) -
              hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u s 0‖ := by
        simpa using norm_add_le (hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u s 0)
          (hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u s
            (adjointTrajectory P d E g₁ g₂ z₁ z₂ u T s) -
            hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u s 0)
      linarith [hsrc s hs]) ht
  simpa [intervalIntegral.integral_const, smul_eq_mul] using hbound

/-! ### 4. All-at-Once Lagrangian and Partial Directional Variations -/

/-- All-at-once constrained optimization Lagrangian
$L(\lambda, u, E) = J_{\mathrm{state}}(u, E) + \int_0^T \langle \lambda(t), u'(t) - f(t, u(t), E(t))
\rangle_{\mathbb{R}^3}\,dt$. -/
def allAtOnceLagrangian (P : HIVRates) (d g₁ g₂ z₁ z₂ E₀ : ℝ → ℝ) (T γ : ℝ)
    (lam u : ℝ → StateVec) (E : ℝ → ℝ) : ℝ :=
  stateDataMisfit g₁ g₂ z₁ z₂ T u +
    (γ / 2) * (∫ t in (0 : ℝ)..T, (E t - E₀ t) ^ 2) +
    ∫ t in (0 : ℝ)..T, ⟪lam t, deriv u t - hivVectorField P d E t (u t)⟫_ℝ

/-- Explicit unfolding of `allAtOnceLagrangian`. -/
theorem allAtOnceLagrangian_def (P : HIVRates) (d g₁ g₂ z₁ z₂ E₀ : ℝ → ℝ) (T γ : ℝ)
    (lam u : ℝ → StateVec) (E : ℝ → ℝ) :
    allAtOnceLagrangian P d g₁ g₂ z₁ z₂ E₀ T γ lam u E =
      stateDataMisfit g₁ g₂ z₁ z₂ T u +
        (γ / 2) * (∫ t in (0 : ℝ)..T, (E t - E₀ t) ^ 2) +
        ∫ t in (0 : ℝ)..T, ⟪lam t, deriv u t - hivVectorField P d E t (u t)⟫_ℝ := by rfl

/-- Along any exact forward trajectory $u = \mathrm{forwardTrajectory}(P, d, E, u_0, T)$ solving
`IsForwardSolution` on $[0, T]$ ($T > 0$), $L(\lambda, u(E), E) = J(E)$. -/
theorem allAtOnceLagrangian_along_forwardTrajectory (P : HIVRates) [IsPhysiologicalRates P]
    {T : ℝ} (hT : 0 < T) {d g₁ g₂ z₁ z₂ E₀ E : ℝ → ℝ} (hd : IsAdmissibleDeathRate T d)
    (hE_cont : ContinuousOn E (Set.Icc 0 T)) (hE_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ E t)
    {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀) (γ : ℝ) (lam : ℝ → StateVec) :
    allAtOnceLagrangian P d g₁ g₂ z₁ z₂ E₀ T γ lam (forwardTrajectory P d E u₀ T) E =
      tikhonovFunctional P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E := by
  have hsol := isForwardSolution_forwardTrajectory P hT.le hd hE_cont hE_nn hu₀
  have hzero : (∫ t in (0 : ℝ)..T,
      ⟪lam t, deriv (forwardTrajectory P d E u₀ T) t -
        hivVectorField P d E t (forwardTrajectory P d E u₀ T t)⟫_ℝ) = 0 := by
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    have hae : (fun t ↦ ⟪lam t, deriv (forwardTrajectory P d E u₀ T) t -
          hivVectorField P d E t (forwardTrajectory P d E u₀ T t)⟫_ℝ)
        =ᵐ[volume.restrict (Set.Ioo 0 T)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [(hsol.hasDerivAt ht).deriv, sub_self, inner_zero_right]
    rw [integral_congr_ae hae, integral_zero]
  rw [allAtOnceLagrangian, hzero, add_zero, tikhonovFunctional, dataMisfitFunctional]

private lemma abs_log10_taylor_remainder {m a b : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |(log10 b - log10 a) - (b - a) / (a * Real.log 10)| ≤
      (b - a) ^ 2 / (m ^ 2 * Real.log 10) := by
  have ha_pos : 0 < a := hm.trans_le ha; have hb_pos : 0 < b := hm.trans_le hb
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  let y := b / a; have hy_pos : 0 < y := div_pos hb_pos ha_pos
  have hup := Real.log_le_sub_one_of_pos hy_pos
  have hlow_inv := Real.log_le_sub_one_of_pos (inv_pos.2 hy_pos); rw [Real.log_inv] at hlow_inv
  have habs_log : |Real.log y - (y - 1)| ≤ (y - 1) ^ 2 / y := by
    rw [abs_of_nonpos (sub_nonpos.2 hup), neg_sub]
    have hsum : y - 1 + (y⁻¹ - 1) = (y - 1) ^ 2 / y := by field_simp [hy_pos.ne']; ring
    linarith
  have hlog_sub : Real.log b - Real.log a = Real.log y := (Real.log_div hb_pos.ne' ha_pos.ne').symm
  have hy_sub : y - 1 = (b - a) / a := by dsimp only [y]; field_simp [ha_pos.ne']
  have hquad_eq : (y - 1) ^ 2 / y = (b - a) ^ 2 / (a * b) := by
    dsimp only [y]; field_simp [ha_pos.ne', hb_pos.ne']
  have hquad_le : (b - a) ^ 2 / (a * b) ≤ (b - a) ^ 2 / m ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hm 2)
      (by rw [sq]; exact mul_le_mul ha hb hm.le ha_pos.le)
  have hlhs : (log10 b - log10 a) - (b - a) / (a * Real.log 10) =
      (Real.log y - (y - 1)) / Real.log 10 := by
    rw [log10_def, log10_def, ← sub_div, hlog_sub, hy_sub]; field_simp [ha_pos.ne', hlog10_pos.ne']
  rw [hlhs, abs_div, abs_of_pos hlog10_pos, ← div_div]
  exact div_le_div_of_nonneg_right (habs_log.trans (hquad_eq ▸ hquad_le)) hlog10_pos.le

private lemma hasDerivAt_zero_of_sq_bound {f : ℝ → ℝ} {D ε₀ K : ℝ} (hε₀ : 0 < ε₀) (hK : 0 < K)
    (hbound : ∀ ε : ℝ, |ε| ≤ ε₀ → |f ε - f 0 - ε * D| ≤ K * ε ^ 2) : HasDerivAt f D 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc_pos
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hε₀ (div_pos hc_pos hK))] with ε hε_ball
  obtain ⟨hε₁, hε₂⟩ : |ε| < ε₀ ∧ |ε| < c / K := by
    simpa [Metric.mem_ball, Real.dist_eq] using hε_ball
  have hKε : K * |ε| ≤ c := by have hle := hε₂.le; rwa [le_div_iff₀ hK, mul_comm] at hle
  simp only [zero_add, smul_eq_mul, Real.norm_eq_abs]
  exact (hbound ε hε₁.le).trans ((by rw [← sq_abs]; ring : K * ε ^ 2 = (K * |ε|) * |ε|) ▸
    mul_le_mul_of_nonneg_right hKε (abs_nonneg ε))

private lemma hasDerivAt_quad_zero (c₀ c₁ c₂ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ c₀ + ε * c₁ + ε ^ 2 * c₂) c₁ 0 := by
  refine hasDerivAt_zero_of_sq_bound zero_lt_one (K := |c₂| + 1) (by positivity) fun ε _ ↦ ?_
  rw [show (c₀ + ε * c₁ + ε ^ 2 * c₂) - (c₀ + 0 * c₁ + 0 ^ 2 * c₂) - ε * c₁ = c₂ * ε ^ 2 by ring,
    abs_mul, abs_of_nonneg (sq_nonneg ε)]; nlinarith [sq_nonneg ε, le_abs_self c₂]

private lemma hasDerivAt_half_log10_integral {T : ℝ} (hT : 0 ≤ T) {g z X W : ℝ → ℝ}
    {Xε : ℝ → ℝ → ℝ} (hg : IsAdmissibleObservation T g) (hz : ContinuousOn z (Set.Icc 0 T))
    (hX : ContinuousOn X (Set.Icc 0 T)) (hX_pos : ∀ t ∈ Set.Icc 0 T, 0 < X t)
    (hW : ContinuousOn W (Set.Icc 0 T)) (hX0 : ∀ t ∈ Set.Icc 0 T, Xε 0 t = X t)
    {ε₀ C : ℝ} (hε₀ : 0 < ε₀) (hC : 0 < C)
    (hXε_cont : ∀ ε : ℝ, |ε| ≤ ε₀ → ContinuousOn (Xε ε) (Set.Icc 0 T))
    (hXε_rem : ∀ ε : ℝ, |ε| ≤ ε₀ → ∀ t ∈ Set.Icc 0 T, |Xε ε t - X t - ε * W t| ≤ C * ε ^ 2) :
    HasDerivAt
      (fun ε : ℝ ↦ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, (log10 (Xε ε t) - log10 (g t)) ^ 2 * z t)
      (∫ t in (0 : ℝ)..T,
        (1 / (X t * Real.log 10) * (log10 (X t) - log10 (g t)) * z t) * W t) 0 := by
  obtain ⟨t₀, ht₀, hminX⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 hT⟩ hX
  let m := X t₀ / 2
  have hm_pos : 0 < m := half_pos (hX_pos t₀ ht₀)
  have h2m_le : ∀ t ∈ Set.Icc 0 T, 2 * m ≤ X t := fun t ht ↦ by
    have := isMinOn_iff.1 hminX t ht; dsimp only [m]; linarith
  obtain ⟨BW₀, hBW₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hW
  obtain ⟨Bz₀, hBz₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  have hL_cont : ContinuousOn (fun t ↦ log10 (X t) - log10 (g t)) (Set.Icc 0 T) :=
    (continuousOn_log10.comp hX hX_pos).sub hg.continuousOn_log10
  obtain ⟨BL₀, hBL₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hL_cont
  let BW := max BW₀ 1; let Bz := max Bz₀ 1; let BL := max BL₀ 1
  have hBW_pos : 0 < BW := lt_of_lt_of_le zero_lt_one (le_max_right BW₀ 1)
  have hBz_pos : 0 < Bz := lt_of_lt_of_le zero_lt_one (le_max_right Bz₀ 1)
  have hBL_pos : 0 < BL := lt_of_lt_of_le zero_lt_one (le_max_right BL₀ 1)
  let C₁ := BW + C * ε₀
  have hC₁_pos : 0 < C₁ := add_pos_of_pos_of_nonneg hBW_pos (mul_nonneg hC.le hε₀.le)
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  let K_pt := Bz * (BL * (C₁ ^ 2 / (m ^ 2 * Real.log 10)) +
    BL / (m * Real.log 10) * C + (1 / 2 : ℝ) * (C₁ / (m * Real.log 10)) ^ 2)
  have hK_pt_pos : 0 < K_pt := by dsimp only [K_pt]; positivity
  refine hasDerivAt_zero_of_sq_bound (lt_min hε₀ (div_pos hm_pos hC₁_pos))
    (K := T * K_pt + 1) (add_pos_of_nonneg_of_pos (mul_nonneg hT hK_pt_pos.le) zero_lt_one)
    fun ε hε ↦ ?_
  have hε₀_le : |ε| ≤ ε₀ := hε.trans (min_le_left _ _)
  have hXε_diff : ∀ t ∈ Set.Icc 0 T, |Xε ε t - X t| ≤ C₁ * |ε| := fun t ht ↦ by
    have hWt : |W t| ≤ BW := (Real.norm_eq_abs _ ▸ hBW₀ t ht).trans (le_max_left BW₀ 1)
    have htri : |Xε ε t - X t| ≤ |Xε ε t - X t - ε * W t| + |ε| * |W t| := by
      simpa [abs_mul] using abs_add_le (Xε ε t - X t - ε * W t) (ε * W t)
    have hsq_le : C * ε ^ 2 ≤ (C * ε₀) * |ε| := by
      rw [← sq_abs, sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε₀_le hC.le) (abs_nonneg ε)
    have hW_le : |ε| * |W t| ≤ BW * |ε| :=
      mul_comm |ε| |W t| ▸ mul_le_mul_of_nonneg_right hWt (abs_nonneg ε)
    dsimp only [C₁]; linarith [hXε_rem ε hε₀_le t ht]
  have hXε_ge_m : ∀ t ∈ Set.Icc 0 T, m ≤ Xε ε t := fun t ht ↦ by
    have hC₁ε : C₁ * |ε| ≤ m := by
      have hle : |ε| ≤ m / C₁ := hε.trans (min_le_right _ _)
      rwa [le_div_iff₀ hC₁_pos, mul_comm] at hle
    linarith [h2m_le t ht, neg_le_of_abs_le ((hXε_diff t ht).trans hC₁ε)]
  have hf0 : ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, (log10 (Xε 0 t) - log10 (g t)) ^ 2 * z t) =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, (log10 (X t) - log10 (g t)) ^ 2 * z t := by
    congr 1; refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT] at ht; rw [hX0 t ht]
  rw [hf0]
  have hi_ε : IntervalIntegrable
      (fun t ↦ (1 / 2 : ℝ) * ((log10 (Xε ε t) - log10 (g t)) ^ 2 * z t)) volume 0 T :=
    (((((continuousOn_log10.comp (hXε_cont ε hε₀_le)
      fun t ht ↦ hm_pos.trans_le (hXε_ge_m t ht)).sub hg.continuousOn_log10).pow 2).mul
      hz).const_mul _).intervalIntegrable_of_Icc hT
  have hi_0 : IntervalIntegrable
      (fun t ↦ (1 / 2 : ℝ) * ((log10 (X t) - log10 (g t)) ^ 2 * z t)) volume 0 T :=
    (((hL_cont.pow 2).mul hz).const_mul _).intervalIntegrable_of_Icc hT
  have hi_lin : IntervalIntegrable
      (fun t ↦ ε * ((1 / (X t * Real.log 10) * (log10 (X t) - log10 (g t)) * z t) * W t))
      volume 0 T :=
    (((((continuousOn_const.div (hX.mul continuousOn_const)
      fun t ht ↦ mul_ne_zero (hX_pos t ht).ne' hlog10_pos.ne').mul hL_cont).mul hz).mul
      hW).const_mul ε).intervalIntegrable_of_Icc hT
  have hcomb : (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, (log10 (Xε ε t) - log10 (g t)) ^ 2 * z t) -
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, (log10 (X t) - log10 (g t)) ^ 2 * z t) -
        ε * (∫ t in (0 : ℝ)..T,
          (1 / (X t * Real.log 10) * (log10 (X t) - log10 (g t)) * z t) * W t) =
      ∫ t in (0 : ℝ)..T,
        ((1 / 2 : ℝ) * ((log10 (Xε ε t) - log10 (g t)) ^ 2 * z t) -
          (1 / 2 : ℝ) * ((log10 (X t) - log10 (g t)) ^ 2 * z t) -
          ε * ((1 / (X t * Real.log 10) * (log10 (X t) - log10 (g t)) * z t) * W t)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi_ε hi_0,
      ← intervalIntegral.integral_sub (hi_ε.sub hi_0) hi_lin]
  rw [hcomb, ← Real.norm_eq_abs]
  have hpt : ∀ t ∈ Set.Icc 0 T,
      ‖(1 / 2 : ℝ) * ((log10 (Xε ε t) - log10 (g t)) ^ 2 * z t) -
          (1 / 2 : ℝ) * ((log10 (X t) - log10 (g t)) ^ 2 * z t) -
          ε * ((1 / (X t * Real.log 10) * (log10 (X t) - log10 (g t)) * z t) * W t)‖ ≤
        K_pt * ε ^ 2 := fun t ht ↦ by
    rw [Real.norm_eq_abs]
    have hXm : m ≤ X t := by linarith [h2m_le t ht]
    have hXεm : m ≤ Xε ε t := hXε_ge_m t ht
    have hzt : |z t| ≤ Bz := (Real.norm_eq_abs _ ▸ hBz₀ t ht).trans (le_max_left Bz₀ 1)
    have hLt : |log10 (X t) - log10 (g t)| ≤ BL :=
      (Real.norm_eq_abs _ ▸ hBL₀ t ht).trans (le_max_left BL₀ 1)
    have halg : (1 / 2 : ℝ) * ((log10 (Xε ε t) - log10 (g t)) ^ 2 * z t) -
          (1 / 2 : ℝ) * ((log10 (X t) - log10 (g t)) ^ 2 * z t) -
          ε * ((1 / (X t * Real.log 10) * (log10 (X t) - log10 (g t)) * z t) * W t) =
        z t * ((log10 (X t) - log10 (g t)) *
            ((log10 (Xε ε t) - log10 (X t)) - (Xε ε t - X t) / (X t * Real.log 10)) +
          ((log10 (X t) - log10 (g t)) / (X t * Real.log 10)) * (Xε ε t - X t - ε * W t) +
          (1 / 2 : ℝ) * (log10 (Xε ε t) - log10 (X t)) ^ 2) := by ring
    rw [halg, abs_mul]
    have hdx_sq : (Xε ε t - X t) ^ 2 ≤ C₁ ^ 2 * ε ^ 2 := by
      rw [← sq_abs, ← sq_abs ε, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hXε_diff t ht) 2
    have ht1 : |(log10 (X t) - log10 (g t)) *
        ((log10 (Xε ε t) - log10 (X t)) - (Xε ε t - X t) / (X t * Real.log 10))| ≤
        BL * (C₁ ^ 2 / (m ^ 2 * Real.log 10)) * ε ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul hLt ((abs_log10_taylor_remainder hm_pos hXm hXεm).trans
        (div_le_div_of_nonneg_right hdx_sq (by positivity))) (abs_nonneg _) hBL_pos.le).trans_eq
        (by ring)
    have ht2 : |((log10 (X t) - log10 (g t)) / (X t * Real.log 10)) *
        (Xε ε t - X t - ε * W t)| ≤ (BL / (m * Real.log 10) * C) * ε ^ 2 := by
      rw [abs_mul, abs_div, abs_of_pos (mul_pos (hm_pos.trans_le hXm) hlog10_pos)]
      exact (mul_le_mul (div_le_div₀ hBL_pos.le hLt (mul_pos hm_pos hlog10_pos)
        (mul_le_mul_of_nonneg_right hXm hlog10_pos.le)) (hXε_rem ε hε₀_le t ht) (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    have ht3 : |(1 / 2 : ℝ) * (log10 (Xε ε t) - log10 (X t)) ^ 2| ≤
        (1 / 2 : ℝ) * (C₁ / (m * Real.log 10)) ^ 2 * ε ^ 2 := by
      have hlip := (abs_log10_sub_le hm_pos hXεm hXm).trans
        (div_le_div_of_nonneg_right (hXε_diff t ht) (by positivity))
      rw [abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)), ← sq_abs]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hlip 2)
        (by norm_num)).trans_eq (by rw [← sq_abs ε]; ring)
    have hsum_abs : |(log10 (X t) - log10 (g t)) *
          ((log10 (Xε ε t) - log10 (X t)) - (Xε ε t - X t) / (X t * Real.log 10)) +
        ((log10 (X t) - log10 (g t)) / (X t * Real.log 10)) * (Xε ε t - X t - ε * W t) +
        (1 / 2 : ℝ) * (log10 (Xε ε t) - log10 (X t)) ^ 2| ≤
        (BL * (C₁ ^ 2 / (m ^ 2 * Real.log 10)) + BL / (m * Real.log 10) * C +
          (1 / 2 : ℝ) * (C₁ / (m * Real.log 10)) ^ 2) * ε ^ 2 := by
      have ha1 := abs_add_le ((log10 (X t) - log10 (g t)) *
          ((log10 (Xε ε t) - log10 (X t)) - (Xε ε t - X t) / (X t * Real.log 10)) +
        ((log10 (X t) - log10 (g t)) / (X t * Real.log 10)) * (Xε ε t - X t - ε * W t))
        ((1 / 2 : ℝ) * (log10 (Xε ε t) - log10 (X t)) ^ 2)
      have ha2 := abs_add_le ((log10 (X t) - log10 (g t)) *
          ((log10 (Xε ε t) - log10 (X t)) - (Xε ε t - X t) / (X t * Real.log 10)))
        (((log10 (X t) - log10 (g t)) / (X t * Real.log 10)) * (Xε ε t - X t - ε * W t))
      linarith
    exact (mul_le_mul hzt hsum_abs (abs_nonneg _) hBz_pos.le).trans_eq (by dsimp only [K_pt]; ring)
  exact (intervalIntegral.norm_integral_le_integral_norm hT).trans
    ((intervalIntegral.integral_mono_on hT ((hi_ε.sub hi_0).sub hi_lin).norm
      (intervalIntegrable_const (μ := volume)) hpt).trans (by simp; nlinarith [sq_nonneg ε]))

/-- Gâteaux differentiability at $\varepsilon = 0$ of `stateDataMisfit` along any state family
`uFam ε` expanding as $u(t) + \varepsilon w(t) + O(\varepsilon^2)$ uniformly on $[0, T]$. -/
theorem hasDerivAt_stateDataMisfit_of_quadratic_remainder {T : ℝ} (hT : 0 ≤ T)
    {g₁ g₂ z₁ z₂ : ℝ → ℝ} {u w : ℝ → StateVec} {uFam : ℝ → ℝ → StateVec}
    (hg₁ : IsAdmissibleObservation T g₁) (hg₂ : IsAdmissibleObservation T g₂)
    (hz₁ : ContinuousOn z₁ (Set.Icc 0 T)) (hz₂ : ContinuousOn z₂ (Set.Icc 0 T))
    (hu : ContinuousOn u (Set.Icc 0 T)) (hw : ContinuousOn w (Set.Icc 0 T))
    (hu01 : ∀ t ∈ Set.Icc 0 T, 0 < u t 0 + u t 1) (hu2 : ∀ t ∈ Set.Icc 0 T, 0 < u t 2)
    (huFam0 : ∀ t ∈ Set.Icc 0 T, uFam 0 t = u t) {ε₀ C : ℝ} (hε₀ : 0 < ε₀) (hC : 0 < C)
    (huFam_cont : ∀ ε : ℝ, |ε| ≤ ε₀ → ContinuousOn (uFam ε) (Set.Icc 0 T))
    (huFam_rem : ∀ ε : ℝ, |ε| ≤ ε₀ → ∀ t ∈ Set.Icc 0 T, ‖uFam ε t - u t - ε • w t‖ ≤ C * ε ^ 2) :
    HasDerivAt (fun ε : ℝ ↦ stateDataMisfit g₁ g₂ z₁ z₂ T (uFam ε))
      (∫ t in (0 : ℝ)..T,
        ((1 / ((u t 0 + u t 1) * Real.log 10) *
            (log10 (u t 0 + u t 1) - log10 (g₁ t)) * z₁ t) * (w t 0 + w t 1) +
          (1 / (u t 2 * Real.log 10) * (log10 (u t 2) - log10 (g₂ t)) * z₂ t) * w t 2)) 0 := by
  have hcu (i : Fin 3) : ContinuousOn (fun t ↦ u t i) (Set.Icc 0 T) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hu
  have hcw (i : Fin 3) : ContinuousOn (fun t ↦ w t i) (Set.Icc 0 T) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hw
  have hd1 := hasDerivAt_half_log10_integral (X := fun t ↦ u t 0 + u t 1)
    (W := fun t ↦ w t 0 + w t 1) (Xε := fun ε t ↦ uFam ε t 0 + uFam ε t 1)
    hT hg₁ hz₁ ((hcu 0).add (hcu 1)) hu01 ((hcw 0).add (hcw 1)) (fun t ht ↦ by rw [huFam0 t ht])
    hε₀ (mul_pos zero_lt_two hC)
    (fun ε hε ↦ (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp_continuousOn
        (huFam_cont ε hε)).add
      ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp_continuousOn (huFam_cont ε hε))))
    fun ε hε t ht ↦ by
      have heq : (uFam ε t 0 + uFam ε t 1) - (u t 0 + u t 1) - ε * (w t 0 + w t 1) =
          (uFam ε t - u t - ε • w t) 0 + (uFam ε t - u t - ε • w t) 1 := by
        simp [PiLp.sub_apply, PiLp.smul_apply]; ring
      rw [heq]
      have h0 := (coord_le_norm (uFam ε t - u t - ε • w t) 0).trans (huFam_rem ε hε t ht)
      have h1 := (coord_le_norm (uFam ε t - u t - ε • w t) 1).trans (huFam_rem ε hε t ht)
      linarith [abs_add_le ((uFam ε t - u t - ε • w t) 0) ((uFam ε t - u t - ε • w t) 1)]
  have hd2 := hasDerivAt_half_log10_integral (X := fun t ↦ u t 2) (W := fun t ↦ w t 2)
    (Xε := fun ε t ↦ uFam ε t 2) hT hg₂ hz₂ (hcu 2) hu2 (hcw 2) (fun t ht ↦ by rw [huFam0 t ht])
    hε₀ hC
    (fun ε hε ↦ (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp_continuousOn (huFam_cont ε hε))
    fun ε hε t ht ↦ by
      have heq : uFam ε t 2 - u t 2 - ε * w t 2 = (uFam ε t - u t - ε • w t) 2 := by
        simp [PiLp.sub_apply, PiLp.smul_apply]
      rw [heq]; exact (coord_le_norm (uFam ε t - u t - ε • w t) 2).trans (huFam_rem ε hε t ht)
  have hi1 : IntervalIntegrable
      (fun t ↦ misfitChannel1 g₁ z₁ u t * (w t 0 + w t 1)) volume 0 T :=
    ((continuousOn_misfitChannel1 hg₁ hz₁ hu hu01).mul
      ((hcw 0).add (hcw 1))).intervalIntegrable_of_Icc hT
  have hi2 : IntervalIntegrable (fun t ↦ misfitChannel2 g₂ z₂ u t * w t 2) volume 0 T :=
    ((continuousOn_misfitChannel2 hg₂ hz₂ hu hu2).mul (hcw 2)).intervalIntegrable_of_Icc hT
  exact (hd1.add hd2).congr_deriv (intervalIntegral.integral_add hi1 hi2).symm

/-- Partial directional derivative of `allAtOnceLagrangian` with respect to the Lagrange multiplier
$\lambda$ in direction $\bar{\lambda}$, recovering the weak form of the forward HIV ODE. -/
theorem hasDerivAt_allAtOnceLagrangian_lam (P : HIVRates) {T : ℝ} (hT : 0 < T)
    {d g₁ g₂ z₁ z₂ E₀ E : ℝ → ℝ} (γ : ℝ) {lam lamBar u u' : ℝ → StateVec}
    (hd : ContinuousOn d (Set.Icc 0 T)) (hE : ContinuousOn E (Set.Icc 0 T))
    (hlam : ContinuousOn lam (Set.Icc 0 T)) (hlamBar : ContinuousOn lamBar (Set.Icc 0 T))
    (hu : ContinuousOn u (Set.Icc 0 T)) (hu' : ContinuousOn u' (Set.Icc 0 T))
    (hu_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt u (u' t) t) :
    HasDerivAt
      (fun ε : ℝ ↦ allAtOnceLagrangian P d g₁ g₂ z₁ z₂ E₀ T γ (fun t ↦ lam t + ε • lamBar t) u E)
      (∫ t in (0 : ℝ)..T, ⟪lamBar t, deriv u t - hivVectorField P d E t (u t)⟫_ℝ) 0 := by
  have hr_cont : ContinuousOn (fun t ↦ u' t - hivVectorField P d E t (u t)) (Set.Icc 0 T) :=
    hu'.sub (continuousOn_hivVectorField_along P hd hE hu)
  have hii : ∀ a : ℝ → StateVec, ContinuousOn a (Set.Icc 0 T) →
      IntervalIntegrable
        (fun t ↦ ⟪a t, deriv u t - hivVectorField P d E t (u t)⟫_ℝ) volume 0 T := fun a ha ↦ by
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2
      (((continuousOn_inner_stateVec ha hr_cont).integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self).congr ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; rw [(hu_deriv t ht).deriv]
  have hlin : (fun ε : ℝ ↦ allAtOnceLagrangian P d g₁ g₂ z₁ z₂ E₀ T γ
        (fun t ↦ lam t + ε • lamBar t) u E) =
      fun ε : ℝ ↦ allAtOnceLagrangian P d g₁ g₂ z₁ z₂ E₀ T γ lam u E +
        ε * (∫ t in (0 : ℝ)..T, ⟪lamBar t, deriv u t - hivVectorField P d E t (u t)⟫_ℝ) +
        ε ^ 2 * 0 := by
    funext ε; simp only [allAtOnceLagrangian, mul_zero, add_zero]
    have hc : (fun t ↦ ⟪lam t + ε • lamBar t, deriv u t - hivVectorField P d E t (u t)⟫_ℝ) =
        fun t ↦ ⟪lam t, deriv u t - hivVectorField P d E t (u t)⟫_ℝ +
          ε * ⟪lamBar t, deriv u t - hivVectorField P d E t (u t)⟫_ℝ := by
      funext t; rw [inner_add_left, inner_smul_left]; simp
    rw [hc, intervalIntegral.integral_add (hii lam hlam) ((hii lamBar hlamBar).const_mul ε),
      intervalIntegral.integral_const_mul]; ring
  rw [hlin]; exact hasDerivAt_quad_zero _ _ 0

/-- Partial directional derivative of `allAtOnceLagrangian` with respect to the state $u$ along a
variation $\bar{u}$ satisfying $\bar{u}(0) = 0$, integrated by parts against $\lambda$ with
$\lambda(T) = 0$ to recover the weak form of the backward adjoint HIV ODE. -/
theorem hasDerivAt_allAtOnceLagrangian_u (P : HIVRates) {T : ℝ} (hT : 0 < T)
    {d g₁ g₂ z₁ z₂ E₀ E : ℝ → ℝ} (γ : ℝ) {lam lam' u u' uBar uBar' : ℝ → StateVec}
    (hd : ContinuousOn d (Set.Icc 0 T)) (hE : ContinuousOn E (Set.Icc 0 T))
    (hg₁ : IsAdmissibleObservation T g₁) (hg₂ : IsAdmissibleObservation T g₂)
    (hz₁ : ContinuousOn z₁ (Set.Icc 0 T)) (hz₂ : ContinuousOn z₂ (Set.Icc 0 T))
    (hlam : ContinuousOn lam (Set.Icc 0 T)) (hlam' : ContinuousOn lam' (Set.Icc 0 T))
    (hlam_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt lam (lam' t) t) (hlamT : lam T = 0)
    (hu : ContinuousOn u (Set.Icc 0 T)) (hu' : ContinuousOn u' (Set.Icc 0 T))
    (hu_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt u (u' t) t)
    (hu01 : ∀ t ∈ Set.Icc 0 T, 0 < u t 0 + u t 1) (hu2 : ∀ t ∈ Set.Icc 0 T, 0 < u t 2)
    (huBar : ContinuousOn uBar (Set.Icc 0 T)) (huBar' : ContinuousOn uBar' (Set.Icc 0 T))
    (huBar_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt uBar (uBar' t) t) (huBar0 : uBar 0 = 0) :
    HasDerivAt
      (fun ε : ℝ ↦ allAtOnceLagrangian P d g₁ g₂ z₁ z₂ E₀ T γ lam (fun t ↦ u t + ε • uBar t) E)
      (∫ t in (0 : ℝ)..T,
        ⟪hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t (lam t) - deriv lam t, uBar t⟫_ℝ) 0 := by
  have hd_mis := hasDerivAt_stateDataMisfit_of_quadratic_remainder hT.le hg₁ hg₂ hz₁ hz₂ hu huBar
    hu01 hu2 (uFam := fun ε t ↦ u t + ε • uBar t) (fun _ _ ↦ by simp) zero_lt_one zero_lt_one
    (fun ε _ ↦ hu.add (huBar.const_smul ε))
    (fun ε _ _ _ ↦ by rw [add_sub_cancel_left, sub_self, norm_zero]; positivity)
  have hi_lam' := (continuousOn_inner_stateVec hlam' huBar).intervalIntegrable_of_Icc
    (μ := volume) hT.le
  have hi_ub := (continuousOn_inner_stateVec hlam huBar').intervalIntegrable_of_Icc
    (μ := volume) hT.le
  have hibp : (∫ t in (0 : ℝ)..T, ⟪lam t, uBar' t⟫_ℝ) = -∫ t in (0 : ℝ)..T, ⟪lam' t, uBar t⟫_ℝ := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
      (continuousOn_inner_stateVec hlam huBar)
      (fun t ht ↦ hasDerivAt_inner_stateVec (hlam_deriv t ht) (huBar_deriv t ht))
      (hi_lam'.add hi_ub)
    rw [intervalIntegral.integral_add hi_lam' hi_ub, hlamT, huBar0, inner_zero_left,
      inner_zero_right, sub_self] at hftc
    linarith
  let qVec : ℝ → StateVec := fun t ↦ mkStateVec
    (-P.β₁ * uBar t 0 * uBar t 2) (P.β₁ * uBar t 0 * uBar t 2) (-P.β₂ * uBar t 0 * uBar t 2)
  have hq_cont : ContinuousOn qVec (Set.Icc 0 T) := by
    have hb (i : Fin 3) : ContinuousOn (fun t ↦ uBar t i) (Set.Icc 0 T) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn huBar
    exact continuousOn_mkStateVec_comp ((continuousOn_const.mul (hb 0)).mul (hb 2))
      ((continuousOn_const.mul (hb 0)).mul (hb 2)) ((continuousOn_const.mul (hb 0)).mul (hb 2))
  have hlin0_cont := continuousOn_hivLinearizedField_along P hd hE hu
    (continuousOn_const (c := (0 : ℝ))) huBar
  have hi0 : IntervalIntegrable
      (fun t ↦ ⟪lam t, u' t - hivVectorField P d E t (u t)⟫_ℝ) volume 0 T :=
    (continuousOn_inner_stateVec hlam (hu'.sub
      (continuousOn_hivVectorField_along P hd hE hu))).intervalIntegrable_of_Icc (μ := volume) hT.le
  have hi1 : IntervalIntegrable
      (fun t ↦ ⟪lam t, uBar' t - hivLinearizedField P d E u (fun _ ↦ 0) t (uBar t)⟫_ℝ)
      volume 0 T :=
    (continuousOn_inner_stateVec hlam (huBar'.sub hlin0_cont)).intervalIntegrable_of_Icc
      (μ := volume) hT.le
  have hi2 : IntervalIntegrable (fun t ↦ ⟪lam t, qVec t⟫_ℝ) volume 0 T :=
    (continuousOn_inner_stateVec hlam hq_cont).intervalIntegrable_of_Icc (μ := volume) hT.le
  have hlag_constraint : (fun ε : ℝ ↦ (γ / 2) * (∫ t in (0 : ℝ)..T, (E t - E₀ t) ^ 2) +
        ∫ t in (0 : ℝ)..T,
          ⟪lam t, deriv (fun s ↦ u s + ε • uBar s) t - hivVectorField P d E t (u t + ε • uBar t)⟫_ℝ)
      = fun ε : ℝ ↦ ((γ / 2) * (∫ t in (0 : ℝ)..T, (E t - E₀ t) ^ 2) +
          ∫ t in (0 : ℝ)..T, ⟪lam t, u' t - hivVectorField P d E t (u t)⟫_ℝ) +
        ε * (∫ t in (0 : ℝ)..T,
          ⟪lam t, uBar' t - hivLinearizedField P d E u (fun _ ↦ 0) t (uBar t)⟫_ℝ) +
        ε ^ 2 * (-∫ t in (0 : ℝ)..T, ⟪lam t, qVec t⟫_ℝ) := by
    funext ε
    have hae : (fun t ↦ ⟪lam t, deriv (fun s ↦ u s + ε • uBar s) t -
          hivVectorField P d E t (u t + ε • uBar t)⟫_ℝ) =ᵐ[volume.restrict (Set.Ioo 0 T)]
        fun t ↦ ⟪lam t, u' t - hivVectorField P d E t (u t)⟫_ℝ +
          ε * ⟪lam t, uBar' t - hivLinearizedField P d E u (fun _ ↦ 0) t (uBar t)⟫_ℝ -
          ε ^ 2 * ⟪lam t, qVec t⟫_ℝ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      change ⟪lam t, deriv (u + ε • uBar) t - hivVectorField P d E t (u t + ε • uBar t)⟫_ℝ = _
      rw [((hu_deriv t ht).add ((huBar_deriv t ht).const_smul ε)).deriv]
      have hsub_eq : (u' t + ε • uBar' t) - hivVectorField P d E t (u t + ε • uBar t) =
          (u' t - hivVectorField P d E t (u t)) +
            ε • (uBar' t - hivLinearizedField P d E u (fun _ ↦ 0) t (uBar t)) - ε ^ 2 • qVec t := by
        ext i; fin_cases i <;> (simp [qVec, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring)
      rw [hsub_eq, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right]
    rw [show (∫ t in (0 : ℝ)..T,
        ⟪lam t, deriv (fun s ↦ u s + ε • uBar s) t - hivVectorField P d E t (u t + ε • uBar t)⟫_ℝ) =
        ∫ t in (0 : ℝ)..T, (⟪lam t, u' t - hivVectorField P d E t (u t)⟫_ℝ +
          ε * ⟪lam t, uBar' t - hivLinearizedField P d E u (fun _ ↦ 0) t (uBar t)⟫_ℝ -
          ε ^ 2 * ⟪lam t, qVec t⟫_ℝ) from by
      rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]; exact integral_congr_ae hae,
      intervalIntegral.integral_sub (hi0.add (hi1.const_mul ε)) (hi2.const_mul (ε ^ 2)),
      intervalIntegral.integral_add hi0 (hi1.const_mul ε),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
  have hd_rest : HasDerivAt (fun ε : ℝ ↦ (γ / 2) * (∫ t in (0 : ℝ)..T, (E t - E₀ t) ^ 2) +
        ∫ t in (0 : ℝ)..T,
          ⟪lam t, deriv (fun s ↦ u s + ε • uBar s) t - hivVectorField P d E t (u t + ε • uBar t)⟫_ℝ)
      (∫ t in (0 : ℝ)..T, ⟪lam t, uBar' t - hivLinearizedField P d E u (fun _ ↦ 0) t (uBar t)⟫_ℝ)
      0 := by rw [hlag_constraint]; exact hasDerivAt_quad_zero _ _ _
  rw [show (fun ε : ℝ ↦
      allAtOnceLagrangian P d g₁ g₂ z₁ z₂ E₀ T γ lam (fun t ↦ u t + ε • uBar t) E) =
      fun ε : ℝ ↦ stateDataMisfit g₁ g₂ z₁ z₂ T (fun t ↦ u t + ε • uBar t) +
        ((γ / 2) * (∫ t in (0 : ℝ)..T, (E t - E₀ t) ^ 2) + ∫ t in (0 : ℝ)..T,
          ⟪lam t, deriv (fun s ↦ u s + ε • uBar s) t - hivVectorField P d E t (u t + ε • uBar t)⟫_ℝ)
      from funext fun _ ↦ by simp [allAtOnceLagrangian, add_assoc]]
  refine (hd_mis.add hd_rest).congr_deriv ?_
  have hi_lin := (continuousOn_inner_stateVec hlam hlin0_cont).intervalIntegrable_of_Icc
    (μ := volume) hT.le
  have hsplit : (∫ t in (0 : ℝ)..T,
      ⟪lam t, uBar' t - hivLinearizedField P d E u (fun _ ↦ 0) t (uBar t)⟫_ℝ) =
      (-∫ t in (0 : ℝ)..T, ⟪lam' t, uBar t⟫_ℝ) -
        ∫ t in (0 : ℝ)..T, ⟪lam t, hivLinearizedField P d E u (fun _ ↦ 0) t (uBar t)⟫_ℝ := by
    rw [show (fun t ↦ ⟪lam t, uBar' t - hivLinearizedField P d E u (fun _ ↦ 0) t (uBar t)⟫_ℝ) =
        fun t ↦ ⟪lam t, uBar' t⟫_ℝ - ⟪lam t, hivLinearizedField P d E u (fun _ ↦ 0) t (uBar t)⟫_ℝ
      from funext fun _ ↦ inner_sub_right _ _ _, intervalIntegral.integral_sub hi_ub hi_lin, hibp]
  have hcw (i : Fin 3) : ContinuousOn (fun t ↦ uBar t i) (Set.Icc 0 T) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn huBar
  have hi_mis : IntervalIntegrable (fun t ↦ misfitChannel1 g₁ z₁ u t * (uBar t 0 + uBar t 1) +
      misfitChannel2 g₂ z₂ u t * uBar t 2) volume 0 T :=
    (((continuousOn_misfitChannel1 hg₁ hz₁ hu hu01).mul ((hcw 0).add (hcw 1))).add
      ((continuousOn_misfitChannel2 hg₂ hz₂ hu hu2).mul (hcw 2))).intervalIntegrable_of_Icc hT.le
  rw [hsplit]
  have hlhs_eq : (∫ t in (0 : ℝ)..T, (misfitChannel1 g₁ z₁ u t * (uBar t 0 + uBar t 1) +
        misfitChannel2 g₂ z₂ u t * uBar t 2)) +
      ((-∫ t in (0 : ℝ)..T, ⟪lam' t, uBar t⟫_ℝ) -
        ∫ t in (0 : ℝ)..T, ⟪lam t, hivLinearizedField P d E u (fun _ ↦ 0) t (uBar t)⟫_ℝ) =
      ∫ t in (0 : ℝ)..T, ((misfitChannel1 g₁ z₁ u t * (uBar t 0 + uBar t 1) +
          misfitChannel2 g₂ z₂ u t * uBar t 2) - ⟪lam' t, uBar t⟫_ℝ -
        ⟪lam t, hivLinearizedField P d E u (fun _ ↦ 0) t (uBar t)⟫_ℝ) := by
    symm; rw [intervalIntegral.integral_sub (hi_mis.sub hi_lam') hi_lin,
      intervalIntegral.integral_sub hi_mis hi_lam']; ring
  change (∫ t in (0 : ℝ)..T, (misfitChannel1 g₁ z₁ u t * (uBar t 0 + uBar t 1) +
        misfitChannel2 g₂ z₂ u t * uBar t 2)) + _ = _
  rw [hlhs_eq, intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [(hlam_deriv t ht).deriv, inner_sub_left]
  have hdual := inner_hivAdjointVectorField_add_hivLinearizedField P d E g₁ g₂ z₁ z₂ u
    (fun _ ↦ 0) t (lam t) (uBar t)
  simp only [mul_zero, sub_zero] at hdual; dsimp only [misfitChannel1, misfitChannel2]; linarith

/-- Partial directional derivative of `allAtOnceLagrangian` with respect to the control $E$ in
direction $\bar{E} \in C([0, T])$, yielding
$\int_0^T (\gamma(E - E_0) + d \lambda_2 u_2)\bar{E}\,dt$. -/
theorem hasDerivAt_allAtOnceLagrangian_E (P : HIVRates) {T : ℝ} (hT : 0 < T)
    {d g₁ g₂ z₁ z₂ E₀ E EBar : ℝ → ℝ} (γ : ℝ) {lam u u' : ℝ → StateVec}
    (hd : ContinuousOn d (Set.Icc 0 T)) (hE₀ : ContinuousOn E₀ (Set.Icc 0 T))
    (hE : ContinuousOn E (Set.Icc 0 T)) (hEBar : ContinuousOn EBar (Set.Icc 0 T))
    (hlam : ContinuousOn lam (Set.Icc 0 T))
    (hu : ContinuousOn u (Set.Icc 0 T)) (hu' : ContinuousOn u' (Set.Icc 0 T))
    (hu_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt u (u' t) t) :
    HasDerivAt
      (fun ε : ℝ ↦ allAtOnceLagrangian P d g₁ g₂ z₁ z₂ E₀ T γ lam u (fun t ↦ E t + ε * EBar t))
      (∫ t in (0 : ℝ)..T, (γ * (E t - E₀ t) + d t * lam t 1 * u t 1) * EBar t) 0 := by
  have hi_reg0 : IntervalIntegrable (fun t ↦ (E t - E₀ t) ^ 2) volume 0 T :=
    ((hE.sub hE₀).pow 2).intervalIntegrable_of_Icc (μ := volume) hT.le
  have hi_reg1 : IntervalIntegrable (fun t ↦ (E t - E₀ t) * EBar t) volume 0 T :=
    ((hE.sub hE₀).mul hEBar).intervalIntegrable_of_Icc (μ := volume) hT.le
  have hi_reg2 : IntervalIntegrable (fun t ↦ EBar t ^ 2) volume 0 T :=
    (hEBar.pow 2).intervalIntegrable_of_Icc (μ := volume) hT.le
  have hcu1 : ContinuousOn (fun t ↦ u t 1) (Set.Icc 0 T) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp_continuousOn hu
  have hcl1 : ContinuousOn (fun t ↦ lam t 1) (Set.Icc 0 T) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp_continuousOn hlam
  have hi_c0 : IntervalIntegrable (fun t ↦ ⟪lam t, u' t - hivVectorField P d E t (u t)⟫_ℝ)
      volume 0 T := (continuousOn_inner_stateVec hlam (hu'.sub
    (continuousOn_hivVectorField_along P hd hE hu))).intervalIntegrable_of_Icc (μ := volume) hT.le
  have hi_c1 : IntervalIntegrable (fun t ↦ d t * lam t 1 * u t 1 * EBar t) volume 0 T :=
    (((hd.mul hcl1).mul hcu1).mul hEBar).intervalIntegrable_of_Icc (μ := volume) hT.le
  have hexp : (fun ε : ℝ ↦
        allAtOnceLagrangian P d g₁ g₂ z₁ z₂ E₀ T γ lam u (fun t ↦ E t + ε * EBar t)) =
      fun ε : ℝ ↦ (stateDataMisfit g₁ g₂ z₁ z₂ T u + (γ / 2) * (∫ t in (0 : ℝ)..T, (E t - E₀ t) ^ 2)
          + ∫ t in (0 : ℝ)..T, ⟪lam t, u' t - hivVectorField P d E t (u t)⟫_ℝ) +
        ε * (∫ t in (0 : ℝ)..T, (γ * (E t - E₀ t) + d t * lam t 1 * u t 1) * EBar t) +
        ε ^ 2 * ((γ / 2) * ∫ t in (0 : ℝ)..T, EBar t ^ 2) := by
    funext ε; simp only [allAtOnceLagrangian]
    have hreg : (∫ t in (0 : ℝ)..T, (E t + ε * EBar t - E₀ t) ^ 2) =
        (∫ t in (0 : ℝ)..T, (E t - E₀ t) ^ 2) + (2 * ε) * (∫ t in (0 : ℝ)..T, (E t - E₀ t) * EBar t)
          + ε ^ 2 * (∫ t in (0 : ℝ)..T, EBar t ^ 2) := by
      rw [show (fun t ↦ (E t + ε * EBar t - E₀ t) ^ 2) =
          fun t ↦ (E t - E₀ t) ^ 2 + (2 * ε) * ((E t - E₀ t) * EBar t) + ε ^ 2 * EBar t ^ 2 from
        by funext t; ring,
        intervalIntegral.integral_add (hi_reg0.add (hi_reg1.const_mul _)) (hi_reg2.const_mul _),
        intervalIntegral.integral_add hi_reg0 (hi_reg1.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hcons : (∫ t in (0 : ℝ)..T,
        ⟪lam t, deriv u t - hivVectorField P d (fun s ↦ E s + ε * EBar s) t (u t)⟫_ℝ) =
        (∫ t in (0 : ℝ)..T, ⟪lam t, u' t - hivVectorField P d E t (u t)⟫_ℝ) +
          ε * (∫ t in (0 : ℝ)..T, d t * lam t 1 * u t 1 * EBar t) := by
      have hae : (fun t ↦ ⟪lam t,
            deriv u t - hivVectorField P d (fun s ↦ E s + ε * EBar s) t (u t)⟫_ℝ)
          =ᵐ[volume.restrict (Set.Ioo 0 T)] fun t ↦ ⟪lam t, u' t - hivVectorField P d E t (u t)⟫_ℝ +
            ε * (d t * lam t 1 * u t 1 * EBar t) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [(hu_deriv t ht).deriv]
        have hf : u' t - hivVectorField P d (fun s ↦ E s + ε * EBar s) t (u t) =
            (u' t - hivVectorField P d E t (u t)) +
              mkStateVec 0 (ε * (d t * u t 1 * EBar t)) 0 := by
          ext i; fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            hivVectorField_zero, hivVectorField_one, hivVectorField_two, mkStateVec_zero,
            mkStateVec_one, mkStateVec_two, PiLp.add_apply, PiLp.sub_apply]; ring)
        rw [hf, inner_add_right]; conv_lhs => arg 2; rw [← mkStateVec_eta (lam t), inner_mkStateVec]
        ring
      rw [show (∫ t in (0 : ℝ)..T,
          ⟪lam t, deriv u t - hivVectorField P d (fun s ↦ E s + ε * EBar s) t (u t)⟫_ℝ) =
          ∫ t in (0 : ℝ)..T, (⟪lam t, u' t - hivVectorField P d E t (u t)⟫_ℝ +
            ε * (d t * lam t 1 * u t 1 * EBar t)) from by
        rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]; exact integral_congr_ae hae,
        intervalIntegral.integral_add hi_c0 (hi_c1.const_mul ε),
        intervalIntegral.integral_const_mul]
    have hgs : (∫ t in (0 : ℝ)..T, (γ * (E t - E₀ t) + d t * lam t 1 * u t 1) * EBar t) =
        γ * (∫ t in (0 : ℝ)..T, (E t - E₀ t) * EBar t) +
          ∫ t in (0 : ℝ)..T, d t * lam t 1 * u t 1 * EBar t := by
      rw [show (fun t ↦ (γ * (E t - E₀ t) + d t * lam t 1 * u t 1) * EBar t) =
          fun t ↦ γ * ((E t - E₀ t) * EBar t) + d t * lam t 1 * u t 1 * EBar t by funext t; ring,
        intervalIntegral.integral_add (hi_reg1.const_mul γ) hi_c1,
        intervalIntegral.integral_const_mul]
    rw [hreg, hcons, hgs]; ring
  rw [hexp]; exact hasDerivAt_quad_zero _ _ _

end Papers.arxiv_2508_13123

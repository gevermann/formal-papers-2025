module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Bechihi, Aristotelis Kapnopoulos,
   "Region of Attraction Estimate Learning and Verification for Nonlinear Systems using
   Neural-Network-based Lyapunov Functions", arXiv:2511.11026 (v1),
   https://arxiv.org/abs/2511.11026. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.ODE.LocalStability
import PaperLib.Optimization.Control.Passivity.LocalLaSalle
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Nonlinear ODE Stability, Lyapunov Direct and Indirect Methods, and Region of Attraction Estimates

This module formalizes Section II (Preliminaries and Problem Formulation) of Bechihi and
Kapnopoulos (`arXiv:2511.11026v1`) under standard Lean axioms on the canonical Euclidean state
carrier `EuclideanSpace ℝ (Fin n)`:

1. **Autonomous forward trajectories from arbitrary initial times**: `IsSolutionFrom`, time-shift
   equivalence with `ODE.IsGlobalForwardODESol`, continuity, right-hand derivatives, locally
   Lipschitz forward uniqueness, and equilibrium constant trajectories.
2. **Invariance and stability predicates**: `IsPositivelyInvariant`, `IsLyapunovStable`, and
   `IsAsymptoticallyStable` on an open state domain `D ⊆ EuclideanSpace ℝ (Fin n)`.
3. **Jacobian matrices and Lie derivatives**: `jacobianMatrix` via `Matrix.toEuclideanCLM`, its
   coordinate entry formula, `L²` operator norm identity, characteristic-polynomial Hurwitz
   characterization, and `lieDeriv` with its gradient inner-product representation and chain rule
   along trajectories.
4. **Lyapunov's indirect method**: local asymptotic stability of an equilibrium `x_e ∈ D` from
   Hurwitz stability (equivalently strictly negative real-part eigenvalues) of
   `jacobianMatrix f x_e`.
5. **Region of attraction**: `regionOfAttraction`, independence of initial time `t₀`, equilibrium
   membership, locally Lipschitz single-trajectory characterization, and neighborhood-of-origin
   openness under asymptotic stability.
6. **Lyapunov's direct method, compact sublevel inner estimates, and maximal admissible level**:
   `IsLyapunovFunction`, `sublevelSet`, `strictDecayRegion`, positive invariance and region-of-
   attraction inclusion of compact sublevel sets in `strictDecayRegion`, asymptotic stability of
   the origin under strict Lyapunov decay, and `admissibleLevelSet` / `maxAdmissibleLevel`.

## Main declarations

* `Papers.arxiv_2511_11026.IsSolutionFrom`,
  `Papers.arxiv_2511_11026.isSolutionFrom_zero_iff_isGlobalForwardODESol`,
  `Papers.arxiv_2511_11026.isSolutionFrom_shift_iff`,
  `Papers.arxiv_2511_11026.IsSolutionFrom.eqOn_Ici`,
  `Papers.arxiv_2511_11026.isSolutionFrom_const_of_eq_zero`
* `Papers.arxiv_2511_11026.IsPositivelyInvariant`,
  `Papers.arxiv_2511_11026.IsLyapunovStable`,
  `Papers.arxiv_2511_11026.IsAsymptoticallyStable`
* `Papers.arxiv_2511_11026.jacobianMatrix`,
  `Papers.arxiv_2511_11026.toEuclideanCLM_jacobianMatrix`,
  `Papers.arxiv_2511_11026.jacobianMatrix_apply`,
  `Papers.arxiv_2511_11026.l2_opNorm_jacobianMatrix`,
  `Papers.arxiv_2511_11026.isHurwitzStable_iff_charpoly_roots_re_neg`,
  `Papers.arxiv_2511_11026.lieDeriv`,
  `Papers.arxiv_2511_11026.lieDeriv_eq_inner_gradient`,
  `Papers.arxiv_2511_11026.hasDerivWithinAt_comp_solution_lieDeriv`
* `Papers.arxiv_2511_11026.lyapunov_indirect_method`,
  `Papers.arxiv_2511_11026.lyapunov_indirect_method_of_eigenvalues`
* `Papers.arxiv_2511_11026.regionOfAttraction`,
  `Papers.arxiv_2511_11026.regionOfAttraction_indep_t₀`,
  `Papers.arxiv_2511_11026.zero_mem_regionOfAttraction`,
  `Papers.arxiv_2511_11026.mem_regionOfAttraction_iff_exists_of_locallyLipschitzOn`,
  `Papers.arxiv_2511_11026.regionOfAttraction_mem_nhds_of_isAsymptoticallyStable`
* `Papers.arxiv_2511_11026.IsLyapunovFunction`,
  `Papers.arxiv_2511_11026.sublevelSet`,
  `Papers.arxiv_2511_11026.strictDecayRegion`,
  `Papers.arxiv_2511_11026.isPositivelyInvariant_sublevelSet`,
  `Papers.arxiv_2511_11026.sublevelSet_subset_regionOfAttraction`,
  `Papers.arxiv_2511_11026.sublevelSet_subset_regionOfAttraction_of_isLyapunovFunction`,
  `Papers.arxiv_2511_11026.lyapunov_direct_method`,
  `Papers.arxiv_2511_11026.admissibleLevelSet`,
  `Papers.arxiv_2511_11026.maxAdmissibleLevel`,
  `Papers.arxiv_2511_11026.admissibleLevelSet_downward`,
  `Papers.arxiv_2511_11026.maxAdmissibleLevel_pos`,
  `Papers.arxiv_2511_11026.linearDamping_roa_witness`

## Source correspondence

* Source file: `root.tex` (`arXiv:2511.11026v1`), Section II
  (lines 97–146).
* `\label{eq:system_dynamics}`: `IsSolutionFrom`, `IsPositivelyInvariant`, `IsLyapunovStable`,
  `IsAsymptoticallyStable`.
* `\label{thm:lyap_indirect}` (Theorem 1, Lyapunov's indirect method): `jacobianMatrix`,
  `isHurwitzStable_iff_charpoly_roots_re_neg`, `lyapunov_indirect_method`,
  `lyapunov_indirect_method_of_eigenvalues`.
* Definition 1 (Region of attraction): `regionOfAttraction`, `regionOfAttraction_indep_t₀`,
  `zero_mem_regionOfAttraction`, `mem_regionOfAttraction_iff_exists_of_locallyLipschitzOn`,
  `regionOfAttraction_mem_nhds_of_isAsymptoticallyStable`.
* `\label{def:LF}` (Theorem 2, Lyapunov's direct method): `lieDeriv`, `IsLyapunovFunction`,
  `lyapunov_direct_method`.
* `\label{cor:RoA_estimate}` (Corollary 1, RoA inner estimate): `sublevelSet`,
  `strictDecayRegion`, `isPositivelyInvariant_sublevelSet`,
  `sublevelSet_subset_regionOfAttraction`,
  `sublevelSet_subset_regionOfAttraction_of_isLyapunovFunction`.
* `\label{eq:c_max}` (Maximal admissible level $c_{\max}$): `admissibleLevelSet`,
  `maxAdmissibleLevel`, `admissibleLevelSet_downward`, `maxAdmissibleLevel_pos`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Metric Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2511_11026

/-! ### 1. Forward Trajectories from Arbitrary Initial Time -/

/-- A curve `φ : ℝ → EuclideanSpace ℝ (Fin n)` is a global forward trajectory of the autonomous
system $\dot{x} = f(x)$ on `[t₀, ∞)` inside `D` starting at `x₀` at initial time `t₀` if
`φ t₀ = x₀`, `φ t ∈ D` for all `t ≥ t₀`, and `φ` has right-hand derivative `f (φ t)` within
`Set.Ici t₀` at every `t ∈ Set.Ici t₀`. -/
def IsSolutionFrom {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : Set (EuclideanSpace ℝ (Fin n))) (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ)
    (φ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  φ t₀ = x₀ ∧ (∀ t ≥ t₀, φ t ∈ D) ∧
    ∀ t ∈ Set.Ici t₀, HasDerivWithinAt φ (f (φ t)) (Set.Ici t₀) t

/-- Definitional equality for `IsSolutionFrom`. -/
theorem isSolutionFrom_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : Set (EuclideanSpace ℝ (Fin n))) (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ)
    (φ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsSolutionFrom f D x₀ t₀ φ =
      (φ t₀ = x₀ ∧ (∀ t ≥ t₀, φ t ∈ D) ∧
        ∀ t ∈ Set.Ici t₀, HasDerivWithinAt φ (f (φ t)) (Set.Ici t₀) t) := rfl

/-- Characterization of `IsSolutionFrom`. -/
@[simp, grind =]
theorem isSolutionFrom_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {φ : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsSolutionFrom f D x₀ t₀ φ ↔
      φ t₀ = x₀ ∧ (∀ t ≥ t₀, φ t ∈ D) ∧
        ∀ t ∈ Set.Ici t₀, HasDerivWithinAt φ (f (φ t)) (Set.Ici t₀) t := Iff.rfl

/-- At initial time `t₀ = 0`, `IsSolutionFrom` coincides with `ODE.IsGlobalForwardODESol`. -/
theorem isSolutionFrom_zero_iff_isGlobalForwardODESol {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    {φ : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsSolutionFrom f D x₀ 0 φ ↔ ODE.IsGlobalForwardODESol f D x₀ φ := by
  simp [IsSolutionFrom, ODE.isGlobalForwardODESol_iff]

/-- Time-shift equivalence between `IsSolutionFrom` at initial time `t₀` and
`ODE.IsGlobalForwardODESol` at initial time `0`. -/
theorem isSolutionFrom_shift_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {φ : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsSolutionFrom f D x₀ t₀ φ ↔ ODE.IsGlobalForwardODESol f D x₀ (fun s ↦ φ (s + t₀)) := by
  constructor
  · rintro ⟨h0, hmem, hderiv⟩
    have hmaps : MapsTo (fun u : ℝ ↦ u + t₀) (Set.Ici 0) (Set.Ici t₀) :=
      fun u (hu : 0 ≤ u) ↦ by change t₀ ≤ u + t₀; linarith
    refine ⟨by simpa using h0, fun s (hs : 0 ≤ s) ↦ hmem (s + t₀) (by linarith),
      fun s hs ↦ ?_⟩
    simpa only [one_smul, Function.comp_def] using
      (hderiv (s + t₀) (hmaps hs)).scomp s ((hasDerivAt_id' s).add_const t₀).hasDerivWithinAt hmaps
  · intro hsol
    have hmaps : MapsTo (fun u : ℝ ↦ u - t₀) (Set.Ici t₀) (Set.Ici 0) :=
      fun u (hu : t₀ ≤ u) ↦ sub_nonneg.mpr hu
    refine ⟨by simpa using hsol.apply_zero,
      fun t ht ↦ by simpa [sub_add_cancel] using hsol.mem_domain (sub_nonneg.mpr ht),
      fun t ht ↦ ?_⟩
    have hd := (hsol.hasDerivWithinAt (sub_nonneg.mpr ht)).scomp t
      ((hasDerivAt_id' t).sub_const t₀).hasDerivWithinAt hmaps
    simpa only [one_smul, Function.comp_def, sub_add_cancel] using hd

/-- Any trajectory satisfying `IsSolutionFrom` is continuous on `[t₀, ∞)`. -/
theorem IsSolutionFrom.continuousOn {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {φ : ℝ → EuclideanSpace ℝ (Fin n)} (hφ : IsSolutionFrom f D x₀ t₀ φ) :
    ContinuousOn φ (Set.Ici t₀) :=
  fun _ ht ↦ (hφ.2.2 _ ht).continuousWithinAt

/-- Right-hand derivative of a trajectory satisfying `IsSolutionFrom` at any `t ≥ t₀`. -/
theorem IsSolutionFrom.hasDerivWithinAt_Ici {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ t : ℝ}
    {φ : ℝ → EuclideanSpace ℝ (Fin n)} (hφ : IsSolutionFrom f D x₀ t₀ φ) (ht : t₀ ≤ t) :
    HasDerivWithinAt φ (f (φ t)) (Set.Ici t) t :=
  (hφ.2.2 t ht).mono (Set.Ici_subset_Ici.mpr ht)

/-- Forward uniqueness on `[t₀, ∞)` for locally Lipschitz vector fields on `D`. -/
theorem IsSolutionFrom.eqOn_Ici {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {φ₁ φ₂ : ℝ → EuclideanSpace ℝ (Fin n)} (hφ₁ : IsSolutionFrom f D x₀ t₀ φ₁)
    (hφ₂ : IsSolutionFrom f D x₀ t₀ φ₂) (hlip : LocallyLipschitzOn D f) :
    Set.EqOn φ₁ φ₂ (Set.Ici t₀) := fun t ht ↦ by
  simpa only [sub_add_cancel] using
    ODE.eqOn_Ici_of_locallyLipschitzOn hlip
      (isSolutionFrom_shift_iff.mp hφ₁) (isSolutionFrom_shift_iff.mp hφ₂) (sub_nonneg.mpr ht)

/-- Any equilibrium point `x_e ∈ D` with `f x_e = 0` generates a constant forward solution from
every initial time `t₀`. -/
theorem isSolutionFrom_const_of_eq_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x_e : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    (hxe : x_e ∈ D) (heq : f x_e = 0) :
    IsSolutionFrom f D x_e t₀ (fun _ ↦ x_e) :=
  ⟨rfl, fun _ _ ↦ hxe, fun t _ ↦ by
    simpa only [heq] using (hasDerivAt_const t x_e).hasDerivWithinAt⟩

/-! ### 2. Positive Invariance, Lyapunov Stability, and Asymptotic Stability -/

/-- A subset `S ⊆ D` is positively invariant under $\dot{x} = f(x)$ on `D` if every initial state
`x₀ ∈ S` and initial time `t₀` admit a global forward solution in `D` and every such solution stays
in `S` for all `t ≥ t₀`. -/
def IsPositivelyInvariant {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  S ⊆ D ∧ ∀ x₀ ∈ S, ∀ t₀ : ℝ,
    (∃ φ, IsSolutionFrom f D x₀ t₀ φ) ∧
      ∀ φ, IsSolutionFrom f D x₀ t₀ φ → ∀ t ≥ t₀, φ t ∈ S

/-- Definitional equality for `IsPositivelyInvariant`. -/
theorem isPositivelyInvariant_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D S : Set (EuclideanSpace ℝ (Fin n))) :
    IsPositivelyInvariant f D S =
      (S ⊆ D ∧ ∀ x₀ ∈ S, ∀ t₀ : ℝ,
        (∃ φ, IsSolutionFrom f D x₀ t₀ φ) ∧
          ∀ φ, IsSolutionFrom f D x₀ t₀ φ → ∀ t ≥ t₀, φ t ∈ S) := rfl

/-- Characterization of `IsPositivelyInvariant`. -/
@[simp, grind =]
theorem isPositivelyInvariant_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D S : Set (EuclideanSpace ℝ (Fin n))} :
    IsPositivelyInvariant f D S ↔
      S ⊆ D ∧ ∀ x₀ ∈ S, ∀ t₀ : ℝ,
        (∃ φ, IsSolutionFrom f D x₀ t₀ φ) ∧
          ∀ φ, IsSolutionFrom f D x₀ t₀ φ → ∀ t ≥ t₀, φ t ∈ S := Iff.rfl

/-- Lyapunov stability of an equilibrium `x_e` of $\dot{x} = f(x)$ on `D`: `x_e ∈ D`, `f x_e = 0`,
and for every `ε > 0` there exists `δ > 0` such that every initial state `x₀` with `‖x₀ - x_e‖ < δ`
lies in `D`, admits a global forward solution from any `t₀`, and satisfies `‖φ t - x_e‖ < ε` along
every such solution for all `t ≥ t₀`. -/
def IsLyapunovStable {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : Set (EuclideanSpace ℝ (Fin n))) (x_e : EuclideanSpace ℝ (Fin n)) : Prop :=
  x_e ∈ D ∧ f x_e = 0 ∧ ∀ ε > 0, ∃ δ > 0, ∀ x₀, ‖x₀ - x_e‖ < δ →
    x₀ ∈ D ∧ ∀ t₀ : ℝ, (∃ φ, IsSolutionFrom f D x₀ t₀ φ) ∧
      ∀ φ, IsSolutionFrom f D x₀ t₀ φ → ∀ t ≥ t₀, ‖φ t - x_e‖ < ε

/-- Definitional equality for `IsLyapunovStable`. -/
theorem isLyapunovStable_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : Set (EuclideanSpace ℝ (Fin n))) (x_e : EuclideanSpace ℝ (Fin n)) :
    IsLyapunovStable f D x_e =
      (x_e ∈ D ∧ f x_e = 0 ∧ ∀ ε > 0, ∃ δ > 0, ∀ x₀, ‖x₀ - x_e‖ < δ →
        x₀ ∈ D ∧ ∀ t₀ : ℝ, (∃ φ, IsSolutionFrom f D x₀ t₀ φ) ∧
          ∀ φ, IsSolutionFrom f D x₀ t₀ φ → ∀ t ≥ t₀, ‖φ t - x_e‖ < ε) := rfl

/-- Characterization of `IsLyapunovStable`. -/
@[simp, grind =]
theorem isLyapunovStable_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x_e : EuclideanSpace ℝ (Fin n)} :
    IsLyapunovStable f D x_e ↔
      x_e ∈ D ∧ f x_e = 0 ∧ ∀ ε > 0, ∃ δ > 0, ∀ x₀, ‖x₀ - x_e‖ < δ →
        x₀ ∈ D ∧ ∀ t₀ : ℝ, (∃ φ, IsSolutionFrom f D x₀ t₀ φ) ∧
          ∀ φ, IsSolutionFrom f D x₀ t₀ φ → ∀ t ≥ t₀, ‖φ t - x_e‖ < ε := Iff.rfl

/-- Asymptotic stability of an equilibrium `x_e` of $\dot{x} = f(x)$ on `D`: `x_e` is Lyapunov
stable and admits a radius `δ₀ > 0` such that every initial state `x₀` with `‖x₀ - x_e‖ < δ₀` lies
in `D`, admits a global forward solution from any `t₀`, and every such solution converges to `x_e`
as `t → ∞`. -/
def IsAsymptoticallyStable {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : Set (EuclideanSpace ℝ (Fin n))) (x_e : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsLyapunovStable f D x_e ∧ ∃ δ₀ > 0, ∀ x₀, ‖x₀ - x_e‖ < δ₀ →
    x₀ ∈ D ∧ ∀ t₀ : ℝ, (∃ φ, IsSolutionFrom f D x₀ t₀ φ) ∧
      ∀ φ, IsSolutionFrom f D x₀ t₀ φ → Filter.Tendsto φ Filter.atTop (nhds x_e)

/-- Definitional equality for `IsAsymptoticallyStable`. -/
theorem isAsymptoticallyStable_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : Set (EuclideanSpace ℝ (Fin n))) (x_e : EuclideanSpace ℝ (Fin n)) :
    IsAsymptoticallyStable f D x_e =
      (IsLyapunovStable f D x_e ∧ ∃ δ₀ > 0, ∀ x₀, ‖x₀ - x_e‖ < δ₀ →
        x₀ ∈ D ∧ ∀ t₀ : ℝ, (∃ φ, IsSolutionFrom f D x₀ t₀ φ) ∧
          ∀ φ, IsSolutionFrom f D x₀ t₀ φ → Filter.Tendsto φ Filter.atTop (nhds x_e)) := rfl

/-- Characterization of `IsAsymptoticallyStable`. -/
@[simp, grind =]
theorem isAsymptoticallyStable_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x_e : EuclideanSpace ℝ (Fin n)} :
    IsAsymptoticallyStable f D x_e ↔
      IsLyapunovStable f D x_e ∧ ∃ δ₀ > 0, ∀ x₀, ‖x₀ - x_e‖ < δ₀ →
        x₀ ∈ D ∧ ∀ t₀ : ℝ, (∃ φ, IsSolutionFrom f D x₀ t₀ φ) ∧
          ∀ φ, IsSolutionFrom f D x₀ t₀ φ → Filter.Tendsto φ Filter.atTop (nhds x_e) := Iff.rfl

/-- Every asymptotically stable equilibrium is Lyapunov stable. -/
theorem IsAsymptoticallyStable.isLyapunovStable {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x_e : EuclideanSpace ℝ (Fin n)}
    (h : IsAsymptoticallyStable f D x_e) : IsLyapunovStable f D x_e := h.1

/-! ### 3. Jacobian Matrix and Lie Derivative -/

/-- The Jacobian matrix $\frac{\partial f}{\partial x}(x) \in \mathbb{R}^{n \times n}$ of a vector
field `f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` at `x`, obtained from `fderiv ℝ f x`
via `Matrix.toEuclideanCLM`. -/
noncomputable def jacobianMatrix {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (fderiv ℝ f x)

/-- Definitional equality for `jacobianMatrix`. -/
theorem jacobianMatrix_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix f x = (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (fderiv ℝ f x) := rfl

/-- Applying `Matrix.toEuclideanCLM` to `jacobianMatrix f x` recovers `fderiv ℝ f x`. -/
@[simp]
theorem toEuclideanCLM_jacobianMatrix {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix f x) = fderiv ℝ f x :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).apply_symm_apply (fderiv ℝ f x)

/-- Coordinate entry formula for `jacobianMatrix`: the `(i, j)` entry is the `i`-th coordinate of
the directional derivative of `f` at `x` along the `j`-th standard basis vector. -/
theorem jacobianMatrix_apply {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    (jacobianMatrix f x) i j = (fderiv ℝ f x (EuclideanSpace.single j 1)).ofLp i := by
  simp [← toEuclideanCLM_jacobianMatrix, Matrix.mulVec_single]

/-- The `L²` operator norm of `jacobianMatrix f x` equals the operator norm of `fderiv ℝ f x`. -/
theorem l2_opNorm_jacobianMatrix {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    open scoped Matrix.Norms.L2Operator in ‖jacobianMatrix f x‖ = ‖fderiv ℝ f x‖ := by
  open scoped Matrix.Norms.L2Operator in
  rw [← Matrix.l2_opNorm_toEuclideanCLM, toEuclideanCLM_jacobianMatrix]

/-- A real `n × n` matrix is Hurwitz stable if and only if every complex root of the characteristic
polynomial of `A.map (algebraMap ℝ ℂ)` has strictly negative real part. -/
theorem isHurwitzStable_iff_charpoly_roots_re_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.IsHurwitzStable ↔ ∀ μ : ℂ, (A.map (algebraMap ℝ ℂ)).charpoly.eval μ = 0 → μ.re < 0 := by
  simp only [Matrix.isHurwitzStable_iff, Matrix.charpoly_map, Polynomial.eval_map_algebraMap]

/-- The Lie derivative (orbital derivative) $\dot{V}(x) = Df(x)\text{-orbital rate } DV(x)(f(x))$
of a scalar function `V : EuclideanSpace ℝ (Fin n) → ℝ` along a vector field `f` at `x`. -/
noncomputable def lieDeriv {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ V x (f x)

/-- Definitional equality for `lieDeriv`. -/
theorem lieDeriv_def {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    lieDeriv V f x = fderiv ℝ V x (f x) := rfl

/-- Evaluation of `lieDeriv` as `fderiv ℝ V x (f x)`. -/
@[simp, grind =]
theorem lieDeriv_apply {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    lieDeriv V f x = fderiv ℝ V x (f x) := rfl

/-- The Lie derivative vanishes at any equilibrium point `x_e` satisfying `f x_e = 0`. -/
theorem lieDeriv_eq_zero_of_eq_zero {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x_e : EuclideanSpace ℝ (Fin n)} (heq : f x_e = 0) :
    lieDeriv V f x_e = 0 := by
  simp [heq]

/-- For `V` differentiable at `x`, `lieDeriv V f x` equals the Euclidean inner product
`⟪gradient V x, f x⟫_ℝ` ($\nabla V(x)^\top f(x)$). -/
theorem lieDeriv_eq_inner_gradient {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hV : DifferentiableAt ℝ V x) :
    lieDeriv V f x = ⟪gradient V x, f x⟫_ℝ :=
  hV.hasGradientAt.fderiv_apply

/-- Chain rule for `V` composed with a curve `φ` having derivative `f (φ t)` within `s` at `t`. -/
theorem hasDerivWithinAt_comp_solution_lieDeriv {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℝ → EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ}
    (hV : DifferentiableAt ℝ V (φ t)) (hφ : HasDerivWithinAt φ (f (φ t)) s t) :
    HasDerivWithinAt (V ∘ φ) (lieDeriv V f (φ t)) s t :=
  hV.hasFDerivAt.comp_hasDerivWithinAt t hφ

/-! ### 4. Lyapunov's Indirect Method -/

/-- Level-barrier invariance on a compact interval `[0, T]`: if `g` is continuous on `[0, T]` with
`g 0 ≤ c` and has a strictly negative right-hand derivative whenever it hits `c` on `[0, T)`, then
`g t ≤ c` throughout `[0, T]`. -/
private lemma le_on_Icc_of_neg_deriv_at_level {g : ℝ → ℝ} {T c : ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) (hg0 : g 0 ≤ c)
    (hneg : ∀ s ∈ Set.Ico 0 T, g s = c → ∃ d < 0, HasDerivWithinAt g d (Set.Ici s) s) :
    ∀ t ∈ Set.Icc 0 T, g t ≤ c := fun t₁ ht₁ ↦ by
  by_contra hnot
  have hgt₁ : c < g t₁ := not_le.mp hnot
  let S : Set ℝ := {s ∈ Set.Icc 0 t₁ | g s ≤ c}
  have hg₁ : ContinuousOn g (Set.Icc 0 t₁) :=
    hg.mono fun _ hs ↦ ⟨hs.1, hs.2.trans ht₁.2⟩
  have hS_closed : IsClosed S := hg₁.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hbdd : BddAbove S := ⟨t₁, fun _ hs ↦ hs.1.2⟩
  let tstar := sSup S
  have hmem : tstar ∈ S := hS_closed.csSup_mem ⟨0, ⟨le_rfl, ht₁.1⟩, hg0⟩ hbdd
  have hlt : tstar < t₁ := lt_of_le_of_ne hmem.1.2 fun h ↦ by linarith [h ▸ hmem.2]
  have hgt_after : ∀ s ∈ Set.Ioc tstar t₁, c < g s := fun s hs ↦ by
    by_contra hle
    exact not_le_of_gt hs.1
      (le_csSup hbdd ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hle⟩)
  have hc_le : c ≤ g tstar := by
    have hcwa : ContinuousWithinAt g (Set.Ioc tstar t₁) tstar :=
      (hg₁ tstar hmem.1).mono fun _ hs ↦ ⟨hmem.1.1.trans hs.1.le, hs.2⟩
    have hne : (𝓝[Set.Ioc tstar t₁] tstar).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT hlt]; infer_instance
    exact ge_of_tendsto hcwa (eventually_nhdsWithin_of_forall fun s hs ↦ (hgt_after s hs).le)
  have heq_c : g tstar = c := le_antisymm hmem.2 hc_le
  obtain ⟨d, hd_neg, hd⟩ := hneg tstar ⟨hmem.1.1, hlt.trans_le ht₁.2⟩ heq_c
  have hslope : Tendsto (slope g tstar) (𝓝[>] tstar) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono tstar fun _ (hs : tstar < _) ↦ ⟨hs.le, hs.ne'⟩)
  obtain ⟨s, hs_neg, hs_ioo⟩ :=
    ((hslope.eventually (Iio_mem_nhds hd_neg)).and (Ioo_mem_nhdsGT hlt)).exists
  have hs_div : (g s - g tstar) / (s - tstar) < 0 := by simpa [slope_def_field] using hs_neg
  have hgs_lt : g s < c := by
    rcases div_neg_iff.mp hs_div with ⟨_, hden⟩ | ⟨hnum, _⟩
    · linarith [hs_ioo.1]
    · linarith
  exact not_lt_of_ge hgs_lt.le (hgt_after s ⟨hs_ioo.1, hs_ioo.2.le⟩)

/-- Uniform small-ball global forward existence, confinement, and exponential decay around a
linearly Hurwitz-stable equilibrium `x_e ∈ D`. -/
private lemma exists_ball_global_expDecay_of_hurwitz {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x_e : EuclideanSpace ℝ (Fin n)}
    (hD : IsOpen D) (hxe : x_e ∈ D) (hlip : LocallyLipschitzOn D f)
    (heq : f x_e = 0) (hdiff : DifferentiableAt ℝ f x_e)
    (hHurwitz : (jacobianMatrix f x_e).IsHurwitzStable) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x₀, ‖x₀ - x_e‖ < δ → x₀ ∈ D ∧
      ∃ ψ : ℝ → EuclideanSpace ℝ (Fin n),
        ODE.IsGlobalForwardODESol f D x₀ ψ ∧
        (∀ y, ODE.IsGlobalForwardODESol f D x₀ y → Set.EqOn y ψ (Set.Ici 0)) ∧
        (∀ s ≥ 0, ‖ψ s - x_e‖ < ε) ∧
        Filter.Tendsto ψ Filter.atTop (nhds x_e) := by
  let B := Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix f x_e)
  have hB : B.IsHurwitzStable := (Matrix.isHurwitzStable_toEuclideanCLM_iff _).mpr hHurwitz
  have hfderiv : HasFDerivAt f B x_e := by
    simpa only [B, toEuclideanCLM_jacobianMatrix] using hdiff.hasFDerivAt
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hD.mem_nhds hxe)
  let c₁ : ℝ := 1 / (2 * (‖B‖ + 1))
  have hc₁ : 0 < c₁ := by positivity
  have hlow : ∀ u, c₁ * ‖u‖ ^ 2 ≤ B.lyapunovQuadratic u := hB.le_lyapunovQuadratic
  obtain ⟨c₂, hc₂, hub⟩ := hB.exists_abs_lyapunovBilinForm_le
  have hup : ∀ u, B.lyapunovQuadratic u ≤ c₂ * ‖u‖ ^ 2 := fun u ↦ by
    calc B.lyapunovQuadratic u ≤ |B.lyapunovBilinForm u u| := le_abs_self _
      _ ≤ c₂ * ‖u‖ * ‖u‖ := hub u u
      _ = c₂ * ‖u‖ ^ 2 := by ring
  obtain ⟨ρ₁, hρ₁, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hfderiv.isLittleO (by positivity : (0 : ℝ) < 1 / (4 * c₂)))
  let ρ : ℝ := min ε (min r₀ ρ₁)
  have hρ : 0 < ρ := lt_min hε (lt_min hr₀ hρ₁)
  have hρ_ε : ρ ≤ ε := min_le_left _ _
  have hρ_r₀ : ρ ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ_ρ₁ : ρ ≤ ρ₁ := (min_le_right _ _).trans (min_le_right _ _)
  let Bbar : ℝ := c₁ * (ρ / 2) ^ 2
  have hBbar : 0 < Bbar := by positivity
  let μ : ℝ := 1 / (2 * c₂)
  have hμ : 0 < μ := by positivity
  let δ : ℝ := min (ρ / 2) (Real.sqrt (Bbar / c₂))
  have hδ : 0 < δ := lt_min (half_pos hρ) (Real.sqrt_pos.mpr (div_pos hBbar hc₂))
  have hbelow_norm : ∀ u, B.lyapunovQuadratic u ≤ Bbar → ‖u‖ ≤ ρ / 2 := fun u hu ↦
    le_of_sq_le_sq (le_of_mul_le_mul_left ((hlow u).trans hu) hc₁) (by positivity)
  have hrate : ∀ z, B.lyapunovQuadratic (z - x_e) ≤ Bbar →
      2 * B.lyapunovBilinForm (z - x_e) (f z) ≤ -μ * B.lyapunovQuadratic (z - x_e) :=
    fun z hz ↦ by
      set u := z - x_e
      have hu_lt : dist z x_e < ρ₁ := by
        rw [dist_eq_norm]
        exact (hbelow_norm u hz).trans_lt ((half_lt_self hρ).trans_le hρ_ρ₁)
      have hrem_z : ‖f z - B u‖ ≤ (1 / (4 * c₂)) * ‖u‖ := by
        simpa only [heq, sub_zero, u] using hrem hu_lt
      set w := f z - B u
      have hsplit : 2 * B.lyapunovBilinForm u (f z) =
          -(‖u‖ ^ 2) + 2 * B.lyapunovBilinForm u w := by
        rw [show f z = B u + w by simp [w], hB.lyapunovBilinForm_add_right, mul_add,
          hB.two_mul_lyapunovBilinForm_apply]
      have hpert : 2 * B.lyapunovBilinForm u w ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
        have h1 : B.lyapunovBilinForm u w ≤ c₂ * ‖u‖ * ‖w‖ := (le_abs_self _).trans (hub u w)
        have h2 : c₂ * ‖u‖ * ‖w‖ ≤ c₂ * ‖u‖ * ((1 / (4 * c₂)) * ‖u‖) :=
          mul_le_mul_of_nonneg_left hrem_z (by positivity)
        have h3 : c₂ * ‖u‖ * ((1 / (4 * c₂)) * ‖u‖) = (1 / 4 : ℝ) * ‖u‖ ^ 2 := by
          field_simp [hc₂.ne']
        linarith
      have hdiv : B.lyapunovQuadratic u / c₂ ≤ ‖u‖ ^ 2 :=
        (div_le_iff₀ hc₂).mpr (by rw [mul_comm]; exact hup u)
      calc 2 * B.lyapunovBilinForm u (f z)
          ≤ -(1 / 2 : ℝ) * ‖u‖ ^ 2 := by linarith
        _ ≤ -(1 / 2 : ℝ) * (B.lyapunovQuadratic u / c₂) :=
            mul_le_mul_of_nonpos_left hdiv (by norm_num)
        _ = -μ * B.lyapunovQuadratic u := by dsimp [μ]; ring
  let K : Set (EuclideanSpace ℝ (Fin n)) :=
    Metric.closedBall x_e (ρ / 2) ∩ {y | B.lyapunovQuadratic (y - x_e) ≤ Bbar}
  have hQ_cont : Continuous (fun y ↦ B.lyapunovQuadratic (y - x_e)) :=
    hB.continuous_lyapunovQuadratic.comp (continuous_id.sub continuous_const)
  have hK_comp : IsCompact K :=
    (isCompact_closedBall x_e (ρ / 2)).of_isClosed_subset
      (Metric.isClosed_closedBall.inter (isClosed_le hQ_cont continuous_const)) inter_subset_left
  have hK_sub : K ⊆ D := inter_subset_left.trans
    ((Metric.closedBall_subset_closedBall ((half_le_self hρ.le).trans hρ_r₀)).trans hr₀_sub)
  refine ⟨δ, hδ, fun x₀ hx₀ ↦ ?_⟩
  have hx₀_cb : x₀ ∈ Metric.closedBall x_e (ρ / 2) :=
    Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hx₀.le.trans (min_le_left _ _))
  have hx₀_Q : B.lyapunovQuadratic (x₀ - x_e) ≤ Bbar := by
    have hsq : ‖x₀ - x_e‖ ^ 2 ≤ Bbar / c₂ := by
      have := pow_le_pow_left₀ (norm_nonneg _) (hx₀.le.trans (min_le_right _ _)) 2
      rwa [Real.sq_sqrt (div_pos hBbar hc₂).le] at this
    calc B.lyapunovQuadratic (x₀ - x_e) ≤ c₂ * ‖x₀ - x_e‖ ^ 2 := hup _
      _ ≤ c₂ * (Bbar / c₂) := mul_le_mul_of_nonneg_left hsq hc₂.le
      _ = Bbar := mul_div_cancel₀ Bbar hc₂.ne'
  have hx₀_K : x₀ ∈ K := ⟨hx₀_cb, hx₀_Q⟩
  have htrap : ∀ T ≥ 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
      ODE.IsLocalForwardODESol f D x₀ T x → ∀ t ∈ Set.Icc 0 T, x t ∈ K := by
    intro T _ x hx t ht
    have hg_le : ∀ τ ∈ Set.Icc 0 T, B.lyapunovQuadratic (x τ - x_e) ≤ Bbar :=
      le_on_Icc_of_neg_deriv_at_level
        (hQ_cont.comp_continuousOn hx.continuousOn)
        (by rw [hx.apply_zero]; exact hx₀_Q)
        (fun s hs hgs ↦ by
          have hgs' : B.lyapunovQuadratic (x s - x_e) = Bbar := hgs
          have hr := hrate (x s) hgs'.le
          rw [hgs'] at hr
          exact ⟨2 * B.lyapunovBilinForm (x s - x_e) (f (x s)),
            by linarith [mul_pos hμ hBbar],
            hB.hasDerivWithinAt_lyapunovQuadratic_comp
              ((hx.hasDerivWithinAt_Ici hs).sub_const x_e)⟩)
    have hqt := hg_le t ht
    exact ⟨Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hbelow_norm _ hqt), hqt⟩
  obtain ⟨ψ, hψ, hψK, huniq⟩ :=
    ODE.existsUnique_globalForwardODESol_of_compact_trap hD hlip hK_comp hK_sub hx₀_K htrap
  refine ⟨hK_sub hx₀_K, ψ, hψ, huniq, fun s hs ↦ ?_, ?_⟩
  · have hcb : dist (ψ s) x_e ≤ ρ / 2 := Metric.mem_closedBall.mp (hψK s hs).1
    rw [← dist_eq_norm]
    exact hcb.trans_lt ((half_lt_self hρ).trans_le hρ_ε)
  · let g : ℝ → ℝ := fun s ↦ B.lyapunovQuadratic (ψ s - x_e)
    have hg_exp : ∀ s ≥ 0, g s ≤ g 0 * Real.exp (-μ * (s - 0)) := fun s hs ↦
      ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
        (hQ_cont.comp_continuousOn hψ.continuousOn)
        (fun τ hτ ↦ hB.hasDerivWithinAt_lyapunovQuadratic_comp
          ((hψ.hasDerivWithinAt_Ici hτ).sub_const x_e))
        (fun τ hτ ↦ hrate (ψ τ) (hψK τ hτ).2) hs
    have hnorm_sq_tend : Tendsto (fun s ↦ ‖ψ s - x_e‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero' (g := fun s ↦ (g 0 / c₁) * Real.exp (-μ * s))
        (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
        have h1 : c₁ * ‖ψ s - x_e‖ ^ 2 ≤ g 0 * Real.exp (-μ * s) :=
          (hlow _).trans (by simpa only [sub_zero] using hg_exp s hs)
        rw [div_mul_eq_mul_div, le_div_iff₀ hc₁]
        linarith
      · have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-μ * s)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ))
        simpa only [mul_zero] using hexp.const_mul (g 0 / c₁)
    have hnorm_tend : Tendsto (fun s ↦ ‖ψ s - x_e‖) atTop (𝓝 0) := by
      have hrt : Tendsto (fun s ↦ Real.sqrt (‖ψ s - x_e‖ ^ 2)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using
          Real.continuous_sqrt.continuousAt.tendsto.comp hnorm_sq_tend
      exact hrt.congr fun s ↦ Real.sqrt_sq (norm_nonneg _)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tend

/-- **Lyapunov's indirect method**: if `x_e ∈ D` is an equilibrium of $\dot{x} = f(x)$ on an open
domain `D` with `LocallyLipschitzOn D f`, `f` is differentiable at `x_e`, and `jacobianMatrix f x_e`
is Hurwitz stable, then `x_e` is asymptotically stable. -/
theorem lyapunov_indirect_method {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x_e : EuclideanSpace ℝ (Fin n)}
    (hD : IsOpen D) (hxe : x_e ∈ D) (hlip : LocallyLipschitzOn D f)
    (heq : f x_e = 0) (hdiff : DifferentiableAt ℝ f x_e)
    (hHurwitz : (jacobianMatrix f x_e).IsHurwitzStable) :
    IsAsymptoticallyStable f D x_e := by
  refine ⟨⟨hxe, heq, fun ε hε ↦ ?_⟩, ?_⟩
  · obtain ⟨δ, hδ, hball⟩ :=
      exists_ball_global_expDecay_of_hurwitz hD hxe hlip heq hdiff hHurwitz hε
    refine ⟨δ, hδ, fun x₀ hx₀ ↦ ?_⟩
    obtain ⟨hx₀D, ψ, hψ, huniq, hbound, _⟩ := hball x₀ hx₀
    refine ⟨hx₀D, fun t₀ ↦ ⟨⟨fun t ↦ ψ (t - t₀), ?_⟩, fun φ hφ t ht ↦ ?_⟩⟩
    · rw [isSolutionFrom_shift_iff]
      simpa only [add_sub_cancel_right] using hψ
    · have hφt : φ t = ψ (t - t₀) := by
        simpa only [sub_add_cancel] using
          huniq _ (isSolutionFrom_shift_iff.mp hφ) (sub_nonneg.mpr ht)
      rw [hφt]
      exact hbound (t - t₀) (sub_nonneg.mpr ht)
  · obtain ⟨δ₀, hδ₀, hball⟩ :=
      exists_ball_global_expDecay_of_hurwitz hD hxe hlip heq hdiff hHurwitz one_pos
    refine ⟨δ₀, hδ₀, fun x₀ hx₀ ↦ ?_⟩
    obtain ⟨hx₀D, ψ, hψ, huniq, _, htend⟩ := hball x₀ hx₀
    refine ⟨hx₀D, fun t₀ ↦ ⟨⟨fun t ↦ ψ (t - t₀), ?_⟩, fun φ hφ ↦ ?_⟩⟩
    · rw [isSolutionFrom_shift_iff]
      simpa only [add_sub_cancel_right] using hψ
    · have hshift : Tendsto (fun t ↦ ψ (t - t₀)) atTop (nhds x_e) :=
        htend.comp (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)
      refine hshift.congr' (eventually_atTop.mpr ⟨t₀, fun t ht ↦ ?_⟩)
      simpa only [sub_add_cancel] using
        (huniq _ (isSolutionFrom_shift_iff.mp hφ) (sub_nonneg.mpr ht)).symm

/-- Eigenvalue formulation of Lyapunov's indirect method: `x_e` is asymptotically stable whenever
every complex root of the characteristic polynomial of `jacobianMatrix f x_e` has strictly negative
real part. -/
theorem lyapunov_indirect_method_of_eigenvalues {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x_e : EuclideanSpace ℝ (Fin n)}
    (hD : IsOpen D) (hxe : x_e ∈ D) (hlip : LocallyLipschitzOn D f)
    (heq : f x_e = 0) (hdiff : DifferentiableAt ℝ f x_e)
    (heig : ∀ μ : ℂ, ((jacobianMatrix f x_e).map (algebraMap ℝ ℂ)).charpoly.eval μ = 0 →
      μ.re < 0) :
    IsAsymptoticallyStable f D x_e :=
  lyapunov_indirect_method hD hxe hlip heq hdiff
    ((isHurwitzStable_iff_charpoly_roots_re_neg (jacobianMatrix f x_e)).mpr heig)

/-! ### 5. Region of Attraction -/

/-- The region of attraction $\mathcal{R}$ of the origin `x_e = 0` for $\dot{x} = f(x)$ on `D`
starting at initial time `t₀`, consisting of all `x ∈ D` admitting a global forward trajectory on
`[t₀, ∞)` in `D` such that every such trajectory converges to `0` as `t → ∞`. -/
def regionOfAttraction {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : Set (EuclideanSpace ℝ (Fin n))) (t₀ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ D | (∃ φ, IsSolutionFrom f D x t₀ φ) ∧
    ∀ φ, IsSolutionFrom f D x t₀ φ → Filter.Tendsto φ Filter.atTop (nhds 0)}

/-- Definitional equality for `regionOfAttraction`. -/
theorem regionOfAttraction_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : Set (EuclideanSpace ℝ (Fin n))) (t₀ : ℝ) :
    regionOfAttraction f D t₀ =
      {x ∈ D | (∃ φ, IsSolutionFrom f D x t₀ φ) ∧
        ∀ φ, IsSolutionFrom f D x t₀ φ → Filter.Tendsto φ Filter.atTop (nhds 0)} := rfl

/-- Membership characterization for `regionOfAttraction`. -/
@[simp, grind =]
theorem mem_regionOfAttraction_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {t₀ : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ regionOfAttraction f D t₀ ↔
      x ∈ D ∧ (∃ φ, IsSolutionFrom f D x t₀ φ) ∧
        ∀ φ, IsSolutionFrom f D x t₀ φ → Filter.Tendsto φ Filter.atTop (nhds 0) := Iff.rfl

/-- The region of attraction is contained in the state domain `D`. -/
theorem regionOfAttraction_subset_domain {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : Set (EuclideanSpace ℝ (Fin n))) (t₀ : ℝ) :
    regionOfAttraction f D t₀ ⊆ D :=
  fun _ hx ↦ hx.1

/-- For an autonomous system $\dot{x} = f(x)$, `regionOfAttraction f D t₀` is independent of the
initial time `t₀`. -/
theorem regionOfAttraction_indep_t₀ {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : Set (EuclideanSpace ℝ (Fin n))) (t₀ t₁ : ℝ) :
    regionOfAttraction f D t₀ = regionOfAttraction f D t₁ := by
  have hsub : ∀ a b : ℝ, regionOfAttraction f D a ⊆ regionOfAttraction f D b := by
    rintro a b x ⟨hxD, ⟨φ₀, hφ₀⟩, hconv⟩
    have hψ₀ := isSolutionFrom_shift_iff.mp hφ₀
    refine ⟨hxD, ⟨fun t ↦ φ₀ (t - b + a), ?_⟩, fun φ hφ ↦ ?_⟩
    · rw [isSolutionFrom_shift_iff]
      simpa only [add_sub_cancel_right] using hψ₀
    · have hφ_shift : IsSolutionFrom f D x a (fun t ↦ φ (t - a + b)) := by
        rw [isSolutionFrom_shift_iff]
        simpa only [add_sub_cancel_right] using isSolutionFrom_shift_iff.mp hφ
      have htend := (hconv _ hφ_shift).comp
        (tendsto_atTop_add_const_right atTop (a - b) tendsto_id)
      exact htend.congr fun t ↦ by dsimp; ring_nf
  exact Set.Subset.antisymm (hsub t₀ t₁) (hsub t₁ t₀)

/-- Single-trajectory characterization of `regionOfAttraction` when `f` is locally Lipschitz on
`D`. -/
theorem mem_regionOfAttraction_iff_exists_of_locallyLipschitzOn {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {t₀ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hlip : LocallyLipschitzOn D f) :
    x ∈ regionOfAttraction f D t₀ ↔
      x ∈ D ∧ ∃ φ, IsSolutionFrom f D x t₀ φ ∧ Filter.Tendsto φ Filter.atTop (nhds 0) := by
  refine ⟨fun ⟨hxD, ⟨φ, hφ⟩, hconv⟩ ↦ ⟨hxD, φ, hφ, hconv φ hφ⟩,
    fun ⟨hxD, φ, hφ, htend⟩ ↦ ⟨hxD, ⟨φ, hφ⟩, fun ψ hψ ↦ ?_⟩⟩
  exact htend.congr' (eventually_atTop.mpr ⟨t₀, fun t ht ↦ hφ.eqOn_Ici hψ hlip ht⟩)

/-- For a locally Lipschitz system on `D` with equilibrium at the origin, `0` belongs to
`regionOfAttraction f D t₀`. -/
theorem zero_mem_regionOfAttraction {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {t₀ : ℝ}
    (hlip : LocallyLipschitzOn D f) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ D) (heq : f 0 = 0) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ regionOfAttraction f D t₀ :=
  (mem_regionOfAttraction_iff_exists_of_locallyLipschitzOn hlip).mpr
    ⟨h0, fun _ ↦ 0, isSolutionFrom_const_of_eq_zero h0 heq, tendsto_const_nhds⟩

/-- If the origin is asymptotically stable, `regionOfAttraction f D t₀` is a neighborhood of `0`. -/
theorem regionOfAttraction_mem_nhds_of_isAsymptoticallyStable {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {t₀ : ℝ}
    (hasymp : IsAsymptoticallyStable f D 0) :
    regionOfAttraction f D t₀ ∈ nhds 0 := by
  obtain ⟨_, δ₀, hδ₀, hconv⟩ := hasymp
  refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 hδ₀) fun x hx ↦ ?_
  have hnorm : ‖x - 0‖ < δ₀ := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
  obtain ⟨hxD, hall⟩ := hconv x hnorm
  exact ⟨hxD, hall t₀⟩

/-! ### 6. Lyapunov's Direct Method, Compact Sublevel RoA Estimates, and `maxAdmissibleLevel` -/

/-- A function `V : EuclideanSpace ℝ (Fin n) → ℝ` is a strict Lyapunov function for $\dot{x} = f(x)$
on `D` relative to the origin if `V` is $C^1$ on `D`, `V 0 = 0`, `V x > 0` for all `x ∈ D \ {0}`,
and `lieDeriv V f x < 0` for all `x ∈ D \ {0}`. -/
def IsLyapunovFunction {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ContDiffOn ℝ 1 V D ∧ V 0 = 0 ∧ (∀ x ∈ D, x ≠ 0 → 0 < V x) ∧
    (∀ x ∈ D, x ≠ 0 → lieDeriv V f x < 0)

/-- Definitional equality for `IsLyapunovFunction`. -/
theorem isLyapunovFunction_def {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : Set (EuclideanSpace ℝ (Fin n))) :
    IsLyapunovFunction V f D =
      (ContDiffOn ℝ 1 V D ∧ V 0 = 0 ∧ (∀ x ∈ D, x ≠ 0 → 0 < V x) ∧
        (∀ x ∈ D, x ≠ 0 → lieDeriv V f x < 0)) := rfl

/-- Characterization of `IsLyapunovFunction`. -/
@[simp, grind =]
theorem isLyapunovFunction_iff {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} :
    IsLyapunovFunction V f D ↔
      ContDiffOn ℝ 1 V D ∧ V 0 = 0 ∧ (∀ x ∈ D, x ≠ 0 → 0 < V x) ∧
        (∀ x ∈ D, x ≠ 0 → lieDeriv V f x < 0) := Iff.rfl

/-- Domain-restricted sublevel set $\Omega_c = \{x \in D \mid V(x) \le c\}$. -/
def sublevelSet {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ D | V x ≤ c}

/-- Definitional equality for `sublevelSet`. -/
theorem sublevelSet_def {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) :
    sublevelSet D V c = {x ∈ D | V x ≤ c} := rfl

/-- Membership characterization for `sublevelSet`. -/
@[simp, grind =]
theorem mem_sublevelSet_iff {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ sublevelSet D V c ↔ x ∈ D ∧ V x ≤ c := Iff.rfl

/-- Every `sublevelSet D V c` is contained in `D`. -/
theorem sublevelSet_subset_domain {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) :
    sublevelSet D V c ⊆ D :=
  fun _ hx ↦ hx.1

/-- Monotonicity of `sublevelSet D V c` with respect to the level `c`. -/
theorem sublevelSet_mono {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    sublevelSet D V c₁ ⊆ sublevelSet D V c₂ :=
  fun _ hx ↦ ⟨hx.1, hx.2.trans hc⟩

/-- The strict decay region $\mathcal{H} = \{x \in D \mid \dot{V}(x) < 0\} \cup \{0\}$. -/
def strictDecayRegion {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ D | lieDeriv V f x < 0} ∪ {0}

/-- Definitional equality for `strictDecayRegion`. -/
theorem strictDecayRegion_def {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    strictDecayRegion D V f = {x ∈ D | lieDeriv V f x < 0} ∪ {0} := rfl

/-- Membership characterization for `strictDecayRegion`. -/
@[simp, grind =]
theorem mem_strictDecayRegion_iff {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ strictDecayRegion D V f ↔ (x ∈ D ∧ lieDeriv V f x < 0) ∨ x = 0 := by
  simp only [strictDecayRegion, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]

/-- Any strict Lyapunov function on `D` satisfies `sublevelSet D V c ⊆ strictDecayRegion D V f` for
every level `c`. -/
theorem IsLyapunovFunction.sublevelSet_subset_strictDecayRegion {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hLF : IsLyapunovFunction V f D) (c : ℝ) :
    sublevelSet D V c ⊆ strictDecayRegion D V f := fun x hx ↦ by
  by_cases hx0 : x = 0
  · exact mem_strictDecayRegion_iff.mpr (Or.inr hx0)
  · exact mem_strictDecayRegion_iff.mpr (Or.inl ⟨hx.1, hLF.2.2.2 x hx.1 hx0⟩)

/-- Local Lipschitz continuity implies continuity on `D`. -/
private lemma continuousOn_of_locallyLipschitzOn {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hlip : LocallyLipschitzOn D f) :
    ContinuousOn f D := fun x hx ↦ by
  obtain ⟨K, s, hs, hlipK⟩ := hlip hx
  have hc : ContinuousOn f s := LipschitzOnWith.continuousOn hlipK
  exact (hc x (mem_of_mem_nhdsWithin hx hs)).mono_of_mem_nhdsWithin hs

/-- Autonomous LaSalle convergence to `0` on any compact subset `M ⊆ D` where `V` is positive
definite and `lieDeriv V f < 0` away from `0`. -/
private lemma tendsto_zero_of_trapped_in_compact {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D M : Set (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {ψ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hD : IsOpen D) (hlip : LocallyLipschitzOn D f) (heq : f 0 = 0)
    (hV : ContDiffOn ℝ 1 V D) (hV0 : V 0 = 0) (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x)
    (hM : IsCompact M) (hMD : M ⊆ D)
    (hMdot : ∀ x ∈ M, x ≠ 0 → lieDeriv V f x < 0)
    (hψ : ODE.IsGlobalForwardODESol f D x₀ ψ) (hψM : ∀ s ≥ 0, ψ s ∈ M) :
    Filter.Tendsto ψ Filter.atTop (nhds 0) := by
  have hdiffV : ∀ x ∈ D, DifferentiableAt ℝ V x :=
    fun x hx ↦ hV.differentiableOn_one.differentiableAt (hD.mem_nhds hx)
  have hanti : AntitoneOn (V ∘ ψ) (Set.Ici 0) :=
    PaperLib.Dynamics.antitoneOn_Ici_of_hasDerivWithinAt_nonpos
      (g' := fun s ↦ lieDeriv V f (ψ s))
      (hV.continuousOn.comp hψ.continuousOn fun s hs ↦ hψ.mem_domain hs)
      (fun s hs ↦ hasDerivWithinAt_comp_solution_lieDeriv
        (hdiffV _ (hψ.mem_domain hs)) (hψ.hasDerivWithinAt_Ici hs))
      (fun s hs ↦ by
        by_cases h0s : ψ s = 0
        · simp [h0s, heq]
        · exact (hMdot (ψ s) (hψM s hs) h0s).le)
  refine PaperLib.Dynamics.tendsto_of_local_lasalle hM
    ((continuousOn_of_locallyLipschitzOn hlip).mono hMD) hψM
    (fun t ht ↦ hψ.hasDerivWithinAt ht) (hV.continuousOn.mono hMD) hV0
    (fun p hp hp0 ↦ hVpos p (hMD hp) hp0) hanti fun z_tilde hztM hzd hconst ↦ ?_
  have hd1 : HasDerivWithinAt (V ∘ z_tilde) (lieDeriv V f (z_tilde 0)) (Set.Ici 0) 0 :=
    hasDerivWithinAt_comp_solution_lieDeriv (hdiffV _ (hMD (hztM 0 le_rfl)))
      (hzd 0 le_rfl).hasDerivWithinAt
  have hd2 : HasDerivWithinAt (V ∘ z_tilde) 0 (Set.Ici 0) 0 :=
    ((hasDerivAt_const (0 : ℝ) (V (z_tilde 0))).hasDerivWithinAt).congr
      (fun s hs ↦ hconst s hs) rfl
  have hlie0 : lieDeriv V f (z_tilde 0) = 0 :=
    (hd1.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hd2.derivWithin (uniqueDiffWithinAt_Ici 0))
  have hz0 : z_tilde 0 = 0 :=
    by_contra fun hne ↦ (hMdot (z_tilde 0) (hztM 0 le_rfl) hne).ne hlie0
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩)
  have hVt0 : V (z_tilde t) = 0 := (hconst t ht).trans (hz0 ▸ hV0)
  exact (by_contra fun hne ↦ (hVpos (z_tilde t) (hMD (hztM t ht)) hne).ne' hVt0).symm

/-- Global forward existence, uniqueness, confinement in `sublevelSet D V c`, and convergence to `0`
for any compact sublevel set contained in `strictDecayRegion D V f` (for `c > 0`). -/
private lemma existsUnique_global_trapped_sublevelSet_of_pos {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hc : 0 < c)
    (hD : IsOpen D) (hlip : LocallyLipschitzOn D f) (heq : f 0 = 0)
    (hV : ContDiffOn ℝ 1 V D) (hV0 : V 0 = 0) (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x)
    (hcomp : IsCompact (sublevelSet D V c)) (hH : sublevelSet D V c ⊆ strictDecayRegion D V f)
    (hx₀ : x₀ ∈ sublevelSet D V c) :
    ∃ ψ : ℝ → EuclideanSpace ℝ (Fin n),
      ODE.IsGlobalForwardODESol f D x₀ ψ ∧
      (∀ s ≥ 0, ψ s ∈ sublevelSet D V c) ∧
      (∀ y, ODE.IsGlobalForwardODESol f D x₀ y → Set.EqOn y ψ (Set.Ici 0)) ∧
      Filter.Tendsto ψ Filter.atTop (nhds 0) := by
  have hdiffV : ∀ x ∈ D, DifferentiableAt ℝ V x :=
    fun x hx ↦ hV.differentiableOn_one.differentiableAt (hD.mem_nhds hx)
  have hdot : ∀ x ∈ sublevelSet D V c, x ≠ 0 → lieDeriv V f x < 0 := fun x hx hx0 ↦ by
    rcases mem_strictDecayRegion_iff.mp (hH hx) with ⟨_, hlt⟩ | rfl
    · exact hlt
    · exact (hx0 rfl).elim
  have htrap : ∀ T ≥ 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
      ODE.IsLocalForwardODESol f D x₀ T x → ∀ t ∈ Set.Icc 0 T, x t ∈ sublevelSet D V c := by
    intro T _ x hx t ht
    refine ⟨hx.mem_domain ht, le_on_Icc_of_neg_deriv_at_level
      (hV.continuousOn.comp hx.continuousOn fun s hs ↦ hx.mem_domain hs)
      (by change V (x 0) ≤ c; rw [hx.apply_zero]; exact hx₀.2)
      (fun s hs hVs ↦ ?_) t ht⟩
    have hVs' : V (x s) = c := hVs
    have hxs_sub : x s ∈ sublevelSet D V c :=
      ⟨hx.mem_domain (Set.Ico_subset_Icc_self hs), hVs'.le⟩
    have hxs_ne : x s ≠ 0 := fun h0s ↦ by rw [h0s, hV0] at hVs'; linarith
    exact ⟨lieDeriv V f (x s), hdot (x s) hxs_sub hxs_ne,
      hasDerivWithinAt_comp_solution_lieDeriv
        (hdiffV _ (hx.mem_domain (Set.Ico_subset_Icc_self hs))) (hx.hasDerivWithinAt_Ici hs)⟩
  obtain ⟨ψ, hψ, hψ_sub, huniq⟩ :=
    ODE.existsUnique_globalForwardODESol_of_compact_trap hD hlip hcomp
      (sublevelSet_subset_domain D V c) hx₀ htrap
  exact ⟨ψ, hψ, hψ_sub, huniq,
    tendsto_zero_of_trapped_in_compact hD hlip heq hV hV0 hVpos hcomp
      (sublevelSet_subset_domain D V c) hdot hψ hψ_sub⟩

/-- Every compact sublevel set `sublevelSet D V c` contained in `strictDecayRegion D V f` is
positively invariant under $\dot{x} = f(x)$ on `D`. -/
theorem isPositivelyInvariant_sublevelSet {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (hD : IsOpen D) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ D)
    (hlip : LocallyLipschitzOn D f) (heq : f 0 = 0)
    (hV : ContDiffOn ℝ 1 V D) (hV0 : V 0 = 0) (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x)
    (hcomp : IsCompact (sublevelSet D V c)) (hH : sublevelSet D V c ⊆ strictDecayRegion D V f) :
    IsPositivelyInvariant f D (sublevelSet D V c) := by
  refine ⟨sublevelSet_subset_domain D V c, fun x₀ hx₀ t₀ ↦ ?_⟩
  rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
  · exfalso
    by_cases hx0 : x₀ = 0
    · linarith [hx0 ▸ hx₀.2, hV0]
    · linarith [hx₀.2, hVpos x₀ hx₀.1 hx0]
  · have hx0 : x₀ = 0 := by_contra fun hne ↦ by linarith [hx₀.2, hVpos x₀ hx₀.1 hne]
    subst hx0
    have hconst := isSolutionFrom_const_of_eq_zero (t₀ := t₀) h0 heq
    refine ⟨⟨fun _ ↦ 0, hconst⟩, fun φ hφ t ht ↦ ?_⟩
    rw [hφ.eqOn_Ici hconst hlip ht]
    exact ⟨h0, hV0.le⟩
  · obtain ⟨ψ, hψ, hψ_sub, huniq, _⟩ :=
      existsUnique_global_trapped_sublevelSet_of_pos hc_pos hD hlip heq hV hV0 hVpos hcomp hH hx₀
    refine ⟨⟨fun t ↦ ψ (t - t₀), ?_⟩, fun φ hφ t ht ↦ ?_⟩
    · rw [isSolutionFrom_shift_iff]
      simpa only [add_sub_cancel_right] using hψ
    · have hφt : φ t = ψ (t - t₀) := by
        simpa only [sub_add_cancel] using
          huniq _ (isSolutionFrom_shift_iff.mp hφ) (sub_nonneg.mpr ht)
      rw [hφt]
      exact hψ_sub (t - t₀) (sub_nonneg.mpr ht)

/-- **Region-of-attraction inner estimate**: every compact sublevel set `sublevelSet D V c`
satisfying `sublevelSet D V c ⊆ strictDecayRegion D V f` is contained in
`regionOfAttraction f D t₀`, with `regionOfAttraction f D t₀ ⊆ D`. -/
theorem sublevelSet_subset_regionOfAttraction {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (hD : IsOpen D) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ D)
    (hlip : LocallyLipschitzOn D f) (heq : f 0 = 0)
    (hV : ContDiffOn ℝ 1 V D) (hV0 : V 0 = 0) (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x)
    (hcomp : IsCompact (sublevelSet D V c)) (hH : sublevelSet D V c ⊆ strictDecayRegion D V f)
    (t₀ : ℝ) :
    sublevelSet D V c ⊆ regionOfAttraction f D t₀ ∧ regionOfAttraction f D t₀ ⊆ D := by
  refine ⟨fun x₀ hx₀ ↦ ?_, regionOfAttraction_subset_domain f D t₀⟩
  rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
  · exfalso
    by_cases hx0 : x₀ = 0
    · linarith [hx0 ▸ hx₀.2, hV0]
    · linarith [hx₀.2, hVpos x₀ hx₀.1 hx0]
  · have hx0 : x₀ = 0 := by_contra fun hne ↦ by linarith [hx₀.2, hVpos x₀ hx₀.1 hne]
    subst hx0
    exact zero_mem_regionOfAttraction hlip h0 heq
  · obtain ⟨ψ, hψ, _, _, htend⟩ :=
      existsUnique_global_trapped_sublevelSet_of_pos hc_pos hD hlip heq hV hV0 hVpos hcomp hH hx₀
    rw [mem_regionOfAttraction_iff_exists_of_locallyLipschitzOn hlip]
    refine ⟨hx₀.1, fun t ↦ ψ (t - t₀), ?_,
      htend.comp (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)⟩
    rw [isSolutionFrom_shift_iff]
    simpa only [add_sub_cancel_right] using hψ

/-- Specialization of `sublevelSet_subset_regionOfAttraction` when `V` is a strict Lyapunov
function on all of `D`. -/
theorem sublevelSet_subset_regionOfAttraction_of_isLyapunovFunction {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (hD : IsOpen D) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ D)
    (hlip : LocallyLipschitzOn D f) (heq : f 0 = 0)
    (hLF : IsLyapunovFunction V f D) (hcomp : IsCompact (sublevelSet D V c)) (t₀ : ℝ) :
    sublevelSet D V c ⊆ regionOfAttraction f D t₀ ∧ regionOfAttraction f D t₀ ⊆ D :=
  sublevelSet_subset_regionOfAttraction hD h0 hlip heq hLF.1 hLF.2.1 hLF.2.2.1 hcomp
    (hLF.sublevelSet_subset_strictDecayRegion c) t₀

/-- Localized compact sublevel trapping and convergence near the origin under the hypotheses of
Lyapunov's direct method. -/
private lemma exists_local_global_trapped_of_lyapunov {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hD : IsOpen D) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ D)
    (hlip : LocallyLipschitzOn D f) (heq : f 0 = 0)
    (hV : ContDiffOn ℝ 1 V D) (hV0 : V 0 = 0)
    (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x) (hVdot : ∀ x ∈ D, x ≠ 0 → lieDeriv V f x < 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ x₀, ‖x₀ - 0‖ < δ → x₀ ∈ D ∧
      ∃ ψ : ℝ → EuclideanSpace ℝ (Fin n),
        ODE.IsGlobalForwardODESol f D x₀ ψ ∧
        (∀ y, ODE.IsGlobalForwardODESol f D x₀ y → Set.EqOn y ψ (Set.Ici 0)) ∧
        (∀ s ≥ 0, ‖ψ s - 0‖ < η) ∧
        Filter.Tendsto ψ Filter.atTop (nhds 0) := by
  have hdiffV : ∀ x ∈ D, DifferentiableAt ℝ V x :=
    fun x hx ↦ hV.differentiableOn_one.differentiableAt (hD.mem_nhds hx)
  obtain ⟨r, hr, c, _, hopen, h0_mem, hU_sub, hcb_sub, hM_comp, hsphere⟩ :=
    PaperLib.Dynamics.exists_local_invariant_sublevel (zStar := (0 : EuclideanSpace ℝ (Fin n)))
      (Metric.ball_mem_nhds 0 hη) hD h0 hV.continuousOn hV0 hVpos
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds h0_mem)
  let M := PaperLib.Dynamics.localSublevelSet (0 : EuclideanSpace ℝ (Fin n)) V r c
  have hcb_D : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ D :=
    hcb_sub.trans inter_subset_right
  have hM_D : M ⊆ D := PaperLib.Dynamics.localSublevelSet_subset_closedBall.trans hcb_D
  refine ⟨δ, hδ, fun x₀ hx₀ ↦ ?_⟩
  have hx₀_M : x₀ ∈ M :=
    hU_sub (hδ_sub (by simpa only [Metric.mem_ball, dist_eq_norm] using hx₀))
  have htrap : ∀ T ≥ 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
      ODE.IsLocalForwardODESol f D x₀ T x → ∀ t ∈ Set.Icc 0 T, x t ∈ M := by
    intro T hT x hx t ht
    let z : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ if s ≤ T then x s else x T
    have hz_left : Set.EqOn z x (Set.Icc 0 T) := fun s hs ↦ ite_eq_left hs.2
    have hz_right : Set.EqOn z (fun _ ↦ x T) (Set.Ici T) := fun s (hs : T ≤ s) ↦ by
      rcases hs.eq_or_lt with rfl | hgt
      · exact ite_eq_left le_rfl
      · exact ite_eq_right (not_le.mpr hgt)
    have hz_cont : ContinuousOn z (Set.Ici 0) := by
      have hunion : Set.Icc 0 T ∪ Set.Ici T = Set.Ici 0 := by
        ext s; simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
        exact ⟨fun h ↦ h.elim (·.1) (hT.trans ·), fun hs ↦
          (le_total s T).elim (fun h ↦ Or.inl ⟨hs, h⟩) Or.inr⟩
      rw [← hunion]
      exact (hx.continuousOn.congr hz_left).union_of_isClosed
        (continuousOn_const.congr hz_right) isClosed_Icc isClosed_Ici
    have hz0 : z 0 ∈ M := by simpa only [z, ite_eq_left hT, hx.apply_zero] using hx₀_M
    have hdec : ∀ s ≥ 0, z s ∈ Metric.ball 0 r →
        ∃ dL ≤ 0, HasDerivWithinAt (V ∘ z) dL (Set.Ici s) s := by
      intro s hs _
      rcases lt_or_ge s T with hlt | hge
      · refine ⟨lieDeriv V f (x s), ?_, ?_⟩
        · by_cases hx0s : x s = 0
          · simp [hx0s, heq]
          · exact (hVdot (x s) (hx.mem_domain ⟨hs, hlt.le⟩) hx0s).le
        · have hd_x : HasDerivWithinAt (V ∘ x) (lieDeriv V f (x s)) (Set.Ici s) s :=
            hasDerivWithinAt_comp_solution_lieDeriv
              (hdiffV _ (hx.mem_domain ⟨hs, hlt.le⟩)) (hx.hasDerivWithinAt_Ici ⟨hs, hlt⟩)
          have hev : (V ∘ z) =ᶠ[𝓝[Set.Ici s] s] (V ∘ x) :=
            Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici s) (Iio_mem_nhds hlt))
              fun u hu ↦ by change V (z u) = V (x u); simp only [z, ite_eq_left hu.2.le]
          exact hd_x.congr_of_eventuallyEq hev
            (by change V (z s) = V (x s); simp only [z, ite_eq_left hlt.le])
      · refine ⟨0, le_rfl, ?_⟩
        exact ((hasDerivAt_const s (V (x T))).hasDerivWithinAt).congr
          (fun u (hu : s ≤ u) ↦ by change V (z u) = V (x T); rw [hz_right (hge.trans hu)])
          (by change V (z s) = V (x T); rw [hz_right hge])
    have ⟨hinv_ball, _⟩ :=
      PaperLib.Dynamics.localSublevel_forwardInvariant
        (hV.continuousOn.mono hcb_D) hsphere hz_cont hz0 hdec
    have hzt := hinv_ball t ht.1
    rw [hz_left ht] at hzt
    exact PaperLib.Dynamics.mem_localSublevelSet_iff.mpr ⟨(Metric.mem_ball.mp hzt.1).le, hzt.2⟩
  obtain ⟨ψ, hψ, hψM, huniq⟩ :=
    ODE.existsUnique_globalForwardODESol_of_compact_trap hD hlip hM_comp hM_D hx₀_M htrap
  refine ⟨hM_D hx₀_M, ψ, hψ, huniq, fun s hs ↦ ?_,
    tendsto_zero_of_trapped_in_compact hD hlip heq hV hV0 hVpos hM_comp hM_D
      (fun x hx hx0 ↦ hVdot x (hM_D hx) hx0) hψ hψM⟩
  have hcb : ψ s ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r :=
    PaperLib.Dynamics.localSublevelSet_subset_closedBall (hψM s hs)
  simpa only [Metric.mem_ball, dist_eq_norm] using (hcb_sub hcb).1

/-- **Lyapunov's direct method**: if `0 ∈ D` is an equilibrium of $\dot{x} = f(x)$ on an open
domain `D` with `LocallyLipschitzOn D f`, and `V` is $C^1$ on `D` with `V 0 = 0`, `0 < V x` on
`D \ {0}`, and `lieDeriv V f x < 0` on `D \ {0}`, then `0` is asymptotically stable. -/
theorem lyapunov_direct_method {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hD : IsOpen D) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ D)
    (hlip : LocallyLipschitzOn D f) (heq : f 0 = 0)
    (hV : ContDiffOn ℝ 1 V D) (hV0 : V 0 = 0)
    (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x)
    (hVdot : ∀ x ∈ D, x ≠ 0 → lieDeriv V f x < 0) :
    IsAsymptoticallyStable f D 0 := by
  refine ⟨⟨h0, heq, fun ε hε ↦ ?_⟩, ?_⟩
  · obtain ⟨δ, hδ, hball⟩ :=
      exists_local_global_trapped_of_lyapunov hD h0 hlip heq hV hV0 hVpos hVdot hε
    refine ⟨δ, hδ, fun x₀ hx₀ ↦ ?_⟩
    obtain ⟨hx₀D, ψ, hψ, huniq, hbound, _⟩ := hball x₀ hx₀
    refine ⟨hx₀D, fun t₀ ↦ ⟨⟨fun t ↦ ψ (t - t₀), ?_⟩, fun φ hφ t ht ↦ ?_⟩⟩
    · rw [isSolutionFrom_shift_iff]
      simpa only [add_sub_cancel_right] using hψ
    · have hφt : φ t = ψ (t - t₀) := by
        simpa only [sub_add_cancel] using
          huniq _ (isSolutionFrom_shift_iff.mp hφ) (sub_nonneg.mpr ht)
      rw [hφt]
      exact hbound (t - t₀) (sub_nonneg.mpr ht)
  · obtain ⟨δ₀, hδ₀, hball⟩ :=
      exists_local_global_trapped_of_lyapunov hD h0 hlip heq hV hV0 hVpos hVdot one_pos
    refine ⟨δ₀, hδ₀, fun x₀ hx₀ ↦ ?_⟩
    obtain ⟨hx₀D, ψ, hψ, huniq, _, htend⟩ := hball x₀ hx₀
    refine ⟨hx₀D, fun t₀ ↦ ⟨⟨fun t ↦ ψ (t - t₀), ?_⟩, fun φ hφ ↦ ?_⟩⟩
    · rw [isSolutionFrom_shift_iff]
      simpa only [add_sub_cancel_right] using hψ
    · have hshift : Tendsto (fun t ↦ ψ (t - t₀)) atTop (nhds 0) :=
        htend.comp (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)
      refine hshift.congr' (eventually_atTop.mpr ⟨t₀, fun t ht ↦ ?_⟩)
      simpa only [sub_add_cancel] using
        (huniq _ (isSolutionFrom_shift_iff.mp hφ) (sub_nonneg.mpr ht)).symm

/-- Bundled `IsLyapunovFunction` wrapper for `lyapunov_direct_method`. -/
theorem IsLyapunovFunction.isAsymptoticallyStable {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hLF : IsLyapunovFunction V f D)
    (hD : IsOpen D) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ D)
    (hlip : LocallyLipschitzOn D f) (heq : f 0 = 0) :
    IsAsymptoticallyStable f D 0 :=
  lyapunov_direct_method hD h0 hlip heq hLF.1 hLF.2.1 hLF.2.2.1 hLF.2.2.2

/-- The set of positive levels `c > 0` for which `lieDeriv V f x < 0` holds on
`sublevelSet D V c \ {0}`. -/
def admissibleLevelSet {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  {c : ℝ | 0 < c ∧ ∀ x ∈ sublevelSet D V c, x ≠ 0 → lieDeriv V f x < 0}

/-- Definitional equality for `admissibleLevelSet`. -/
theorem admissibleLevelSet_def {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    admissibleLevelSet D V f =
      {c : ℝ | 0 < c ∧ ∀ x ∈ sublevelSet D V c, x ≠ 0 → lieDeriv V f x < 0} := rfl

/-- Membership characterization for `admissibleLevelSet`. -/
@[simp, grind =]
theorem mem_admissibleLevelSet_iff {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {c : ℝ} :
    c ∈ admissibleLevelSet D V f ↔
      0 < c ∧ ∀ x ∈ sublevelSet D V c, x ≠ 0 → lieDeriv V f x < 0 := Iff.rfl

/-- Bridge between `admissibleLevelSet` membership and inclusion of `sublevelSet D V c` in
`strictDecayRegion D V f`. -/
theorem mem_admissibleLevelSet_iff_subset_strictDecayRegion {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {c : ℝ} :
    c ∈ admissibleLevelSet D V f ↔ 0 < c ∧ sublevelSet D V c ⊆ strictDecayRegion D V f := by
  refine ⟨fun ⟨hc, hdot⟩ ↦ ⟨hc, fun x hx ↦ ?_⟩, fun ⟨hc, hH⟩ ↦ ⟨hc, fun x hx hx0 ↦ ?_⟩⟩
  · by_cases hx0 : x = 0
    · exact mem_strictDecayRegion_iff.mpr (Or.inr hx0)
    · exact mem_strictDecayRegion_iff.mpr (Or.inl ⟨hx.1, hdot x hx hx0⟩)
  · rcases mem_strictDecayRegion_iff.mp (hH hx) with ⟨_, hlt⟩ | rfl
    · exact hlt
    · exact (hx0 rfl).elim

/-- `admissibleLevelSet D V f` is downward-closed on `(0, ∞)`. -/
theorem admissibleLevelSet_downward {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hle : c₁ ≤ c₂) (hc₂ : c₂ ∈ admissibleLevelSet D V f) :
    c₁ ∈ admissibleLevelSet D V f :=
  ⟨hc₁, fun x hx hx0 ↦ hc₂.2 x (sublevelSet_mono hle hx) hx0⟩

/-- The maximal admissible Lyapunov sublevel $c_{\max} = \sup \{c > 0 \mid \forall x \in
\Omega_c \setminus \{0\},\, \dot{V}(x) < 0\}$. -/
noncomputable def maxAdmissibleLevel {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup (admissibleLevelSet D V f)

/-- Definitional equality for `maxAdmissibleLevel`. -/
theorem maxAdmissibleLevel_def {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    maxAdmissibleLevel D V f = sSup (admissibleLevelSet D V f) := rfl

/-- Every admissible level is bounded above by `maxAdmissibleLevel D V f` when
`admissibleLevelSet D V f` is bounded above. -/
theorem le_maxAdmissibleLevel {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hc : c ∈ admissibleLevelSet D V f) (hbdd : BddAbove (admissibleLevelSet D V f)) :
    c ≤ maxAdmissibleLevel D V f :=
  le_csSup hbdd hc

/-- When `admissibleLevelSet D V f` is nonempty and bounded above,
`0 < maxAdmissibleLevel D V f`. -/
theorem maxAdmissibleLevel_pos {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hne : (admissibleLevelSet D V f).Nonempty)
    (hbdd : BddAbove (admissibleLevelSet D V f)) :
    0 < maxAdmissibleLevel D V f := by
  obtain ⟨c, hc⟩ := hne
  exact hc.1.trans_le (le_csSup hbdd hc)

/-! ### 7. Canonical Euclidean Benchmark Witness -/

/-- Non-vacuity benchmark on `EuclideanSpace ℝ (Fin n)`: for linear damping `f(x) = -x` and
quadratic energy `V(x) = ‖x‖ ^ 2` on `Set.univ`, `jacobianMatrix f 0` is Hurwitz stable, `V` is a
strict Lyapunov function on `Set.univ`, `0` is asymptotically stable, and every positive sublevel
`c > 0` lies in `admissibleLevelSet`, is compact and positively invariant, and is contained in
`regionOfAttraction`. -/
theorem linearDamping_roa_witness (n : ℕ) :
    let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ -x
    let V : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖x‖ ^ 2
    (jacobianMatrix f 0).IsHurwitzStable ∧
      IsLyapunovFunction V f Set.univ ∧
      IsAsymptoticallyStable f Set.univ 0 ∧
      ∀ c > 0, c ∈ admissibleLevelSet Set.univ V f ∧
        IsPositivelyInvariant f Set.univ (sublevelSet Set.univ V c) ∧
        sublevelSet Set.univ V c ⊆ regionOfAttraction f Set.univ 0 := by
  intro f V
  have hf_fderiv : ∀ x,
      HasFDerivAt f (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) x :=
    fun x ↦ (hasFDerivAt_id x).neg
  have hHurwitz : (jacobianMatrix f 0).IsHurwitzStable := by
    rw [← Matrix.isHurwitzStable_toEuclideanCLM_iff, toEuclideanCLM_jacobianMatrix,
      (hf_fderiv 0).fderiv]
    exact ContinuousLinearMap.isHurwitzStable_neg_id
  have hlip : LocallyLipschitzOn Set.univ f :=
    LipschitzWith.id.neg.locallyLipschitz.locallyLipschitzOn
  have hV_eq : V = fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, x⟫_ℝ :=
    funext fun x ↦ (real_inner_self_eq_norm_sq x).symm
  have hV_contDiff : ContDiffOn ℝ 1 V Set.univ := by
    rw [hV_eq]
    exact ((isBoundedBilinearMap_inner (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin n))).contDiff.comp
      (contDiff_id.prodMk contDiff_id)).contDiffOn
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin n), HasGradientAt V ((2 : ℝ) • x) x := fun x ↦ by
    rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hε] with h hh
    have hnorm : ‖h‖ < ε := by simpa only [Metric.mem_ball, dist_zero_right] using hh
    have hid : V (x + h) - V x - ⟪(2 : ℝ) • x, h⟫_ℝ = ‖h‖ ^ 2 := by
      dsimp only [V]
      rw [norm_add_sq_real, real_inner_smul_left]
      ring
    rw [hid, Real.norm_of_nonneg (sq_nonneg ‖h‖), sq]
    exact mul_le_mul_of_nonneg_right hnorm.le (norm_nonneg h)
  have hLF : IsLyapunovFunction V f Set.univ := by
    refine ⟨hV_contDiff, by simp [V], fun x _ hx ↦ sq_pos_of_pos (norm_pos_iff.mpr hx),
      fun x _ hx ↦ ?_⟩
    rw [lieDeriv_apply, (hgrad x).fderiv_apply]
    have hval : ⟪(2 : ℝ) • x, f x⟫_ℝ = -2 * ‖x‖ ^ 2 := by
      simp only [f, inner_neg_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
      ring
    have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    linarith
  have hasymp : IsAsymptoticallyStable f Set.univ 0 :=
    hLF.isAsymptoticallyStable isOpen_univ (Set.mem_univ 0) hlip neg_zero
  refine ⟨hHurwitz, hLF, hasymp, fun c hc ↦ ?_⟩
  have hsub_eq : sublevelSet Set.univ V c = Metric.closedBall 0 (Real.sqrt c) := by
    ext x
    simp only [mem_sublevelSet_iff, Set.mem_univ, true_and, Metric.mem_closedBall, dist_zero_right,
      V]
    exact ⟨Real.le_sqrt_of_sq_le, fun h ↦ by
      have hsq := pow_le_pow_left₀ (norm_nonneg x) h 2
      rwa [Real.sq_sqrt hc.le] at hsq⟩
  have hcomp : IsCompact (sublevelSet Set.univ V c) := by
    rw [hsub_eq]; exact isCompact_closedBall 0 (Real.sqrt c)
  exact ⟨⟨hc, fun x hx hx0 ↦ hLF.2.2.2 x hx.1 hx0⟩,
    isPositivelyInvariant_sublevelSet isOpen_univ (Set.mem_univ 0) hlip neg_zero hLF.1 hLF.2.1
      hLF.2.2.1 hcomp (hLF.sublevelSet_subset_strictDecayRegion c),
    (sublevelSet_subset_regionOfAttraction_of_isLyapunovFunction isOpen_univ (Set.mem_univ 0)
      hlip neg_zero hLF hcomp 0).1⟩

end Papers.arxiv_2511_11026

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irene Gómez-Bueno, Manuel Jesús Castro
   Díaz, Carlos Parés, "High-order well-balanced methods for systems of balance laws: a
   control-based approach", arXiv:2505.02047, https://arxiv.org/abs/2505.02047, DOI:
   https://doi.org/10.1016/j.amc.2020.125820. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Systems of Balance Laws, Stationary ODEs, and Well-Balanced Semidiscrete Schemes

Formalization of Section 1 (`lines 72–177` strictly before `\end{document}` of
`2019_wbcontrol.tex`) of Irene Gómez-Bueno, Manuel Jesús Castro
Díaz, and Carlos Parés, *High-order well-balanced methods for systems of balance laws: a
control-based approach* (`arXiv:2505.02047`):

1. **Strict hyperbolicity, non-resonance, and stationary balance law ODEs**:
   `IsStrictlyHyperbolicOn`, `IsNonResonantHyperbolicOn`, invertibility of the non-resonant flux
   Jacobian (`bijective_fderiv_of_nonResonant`, `isUnit_fderiv_of_nonResonant`,
   `isInvertible_fderiv_of_nonResonant`), stationary balance-law predicates
   `IsBalanceStationaryOn` and `IsBalanceStationary`, and the equivalence with the explicit ODE
   `U_x = D_f(U)^{-1} S(U) H_x` (`isBalanceStationaryOn_iff_ode`, `isBalanceStationary_iff_ode`).
2. **Semidiscrete finite-volume scheme and flux-balanced reformulation**:
   `semidiscreteFVRHS` and `semidiscreteBalancedFVRHS`, together with their Fundamental Theorem of
   Calculus equivalence `semidiscreteFVRHS_eq_semidiscreteBalancedFVRHS` on non-degenerate cells
   `dx > 0`.
3. **Well-balanced definitions and soundness**:
   `IsConsistentNumFlux` (with `isConsistentNumFlux_laxFriedrichsFlux`), `IsWellBalancedReconFor`,
   `IsWellBalancedSemidiscreteFor`, `IsWellBalancedSemidiscreteBalancedFor`, and the soundness
   theorems `isWellBalancedSemidiscreteFor_of_recon` and
   `isWellBalancedSemidiscreteBalancedFor_of_recon`.
4. **Three-step Castro–Parés reconstruction operator**:
   `wbReconstruct`, exact preservation of stationary states (`wbReconstruct_wellBalanced`,
   `wbReconstruct_wellBalanced_of_unique`), and cell-average conservation
   (`wbReconstruct_conservative`).
5. **Non-vacuous two-dimensional intended-domain witness**:
   diagonal non-resonant hyperbolic balance law on `EuclideanSpace ℝ (Fin 2)` with explicit
   stationary trajectory `x ↦ (exp x, exp (2 * x))`, closed-form cellwise Step-1 solver
   `witnessUstar`, conservative well-balanced reconstruction, and vanishing semidiscrete residual
   with `laxFriedrichsFlux`.

## Main declarations

- `Papers.arxiv_2505_02047.IsStrictlyHyperbolicOn`,
  `Papers.arxiv_2505_02047.IsNonResonantHyperbolicOn`,
  `Papers.arxiv_2505_02047.bijective_fderiv_of_nonResonant`,
  `Papers.arxiv_2505_02047.isUnit_fderiv_of_nonResonant`,
  `Papers.arxiv_2505_02047.isInvertible_fderiv_of_nonResonant`,
  `Papers.arxiv_2505_02047.IsBalanceStationaryOn`,
  `Papers.arxiv_2505_02047.IsBalanceStationary`,
  `Papers.arxiv_2505_02047.isBalanceStationaryOn_iff_ode`,
  `Papers.arxiv_2505_02047.isBalanceStationary_iff_ode`.
- `Papers.arxiv_2505_02047.semidiscreteFVRHS`,
  `Papers.arxiv_2505_02047.semidiscreteBalancedFVRHS`,
  `Papers.arxiv_2505_02047.semidiscreteFVRHS_eq_semidiscreteBalancedFVRHS`.
- `Papers.arxiv_2505_02047.IsConsistentNumFlux`,
  `Papers.arxiv_2505_02047.isConsistentNumFlux_laxFriedrichsFlux`,
  `Papers.arxiv_2505_02047.IsWellBalancedReconFor`,
  `Papers.arxiv_2505_02047.IsWellBalancedSemidiscreteFor`,
  `Papers.arxiv_2505_02047.IsWellBalancedSemidiscreteBalancedFor`,
  `Papers.arxiv_2505_02047.isWellBalancedSemidiscreteFor_of_recon`,
  `Papers.arxiv_2505_02047.isWellBalancedSemidiscreteFor_of_isBalanceStationary`,
  `Papers.arxiv_2505_02047.isWellBalancedSemidiscreteBalancedFor_of_recon`.
- `Papers.arxiv_2505_02047.wbReconstruct`,
  `Papers.arxiv_2505_02047.wbReconstruct_wellBalanced`,
  `Papers.arxiv_2505_02047.wbReconstruct_wellBalanced_of_unique`,
  `Papers.arxiv_2505_02047.wbReconstruct_conservative`.
- `Papers.arxiv_2505_02047.witnessFlux_isNonResonantHyperbolicOn`,
  `Papers.arxiv_2505_02047.witnessStationary_isBalanceStationary`,
  `Papers.arxiv_2505_02047.witnessUstar_isBalanceStationary`,
  `Papers.arxiv_2505_02047.witnessUstar_cellAverageInt`,
  `Papers.arxiv_2505_02047.witnessRecon_conservative`,
  `Papers.arxiv_2505_02047.witnessRecon_isWellBalanced`,
  `Papers.arxiv_2505_02047.witnessSemidiscrete_isWellBalanced`,
  `Papers.arxiv_2505_02047.witnessSemidiscreteBalanced_isWellBalanced`.

## Source correspondence

- `2019_wbcontrol.tex`, Section 1 (`lines 72–177`):
  - `\label{sle}`, `\label{sblst}`, `\label{state_equation}`: `IsStrictlyHyperbolicOn`,
    `IsNonResonantHyperbolicOn`, `bijective_fderiv_of_nonResonant`,
    `isUnit_fderiv_of_nonResonant`, `IsBalanceStationaryOn`, `IsBalanceStationary`,
    `isBalanceStationaryOn_iff_ode`, `isBalanceStationary_iff_ode`.
  - `\label{met_num}`: `semidiscreteFVRHS`.
  - `\label{defi}` (`lines 123–133`): `IsConsistentNumFlux`, `IsWellBalancedReconFor`,
    `IsWellBalancedSemidiscreteFor`, `isWellBalancedSemidiscreteFor_of_recon`.
  - `\label{step1}`–`\label{step3}` (`lines 136–161`): `wbReconstruct`,
    `wbReconstruct_wellBalanced`, `wbReconstruct_wellBalanced_of_unique`,
    `wbReconstruct_conservative`.
  - `\label{met_num2}` (`lines 163–170`): `semidiscreteBalancedFVRHS`,
    `semidiscreteFVRHS_eq_semidiscreteBalancedFVRHS`,
    `isWellBalancedSemidiscreteBalancedFor_of_recon`.
-/

@[expose] public section

open NumericalAnalysis NumericalAnalysis.FiniteVolume

namespace Papers.arxiv_2505_02047

/-! ### 1. Strict Hyperbolicity, Non-Resonance, and Stationary Balance Law ODEs -/

section HyperbolicityAndStationary

/-- A flux map `f : ℝ^N → ℝ^N` is strictly hyperbolic on `Ω` if at every `U ∈ Ω`, `f` is Fréchet
differentiable at `U` and its flux Jacobian `fderiv ℝ f U` admits `N` distinct real eigenvalues
`μ : Fin N → ℝ` with associated nonzero eigenvectors `v : Fin N → ℝ^N`. -/
def IsStrictlyHyperbolicOn {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (Ω : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  ∀ U ∈ Ω, DifferentiableAt ℝ f U ∧ ∃ (μ : Fin N → ℝ) (v : Fin N → EuclideanSpace ℝ (Fin N)),
    Function.Injective μ ∧ ∀ i, v i ≠ 0 ∧ (fderiv ℝ f U) (v i) = μ i • v i

theorem isStrictlyHyperbolicOn_def {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (Ω : Set (EuclideanSpace ℝ (Fin N))) :
    IsStrictlyHyperbolicOn f Ω ↔
      ∀ U ∈ Ω, DifferentiableAt ℝ f U ∧ ∃ (μ : Fin N → ℝ) (v : Fin N → EuclideanSpace ℝ (Fin N)),
        Function.Injective μ ∧ ∀ i, v i ≠ 0 ∧ (fderiv ℝ f U) (v i) = μ i • v i :=
  Iff.rfl

@[grind =]
theorem isStrictlyHyperbolicOn_iff {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (Ω : Set (EuclideanSpace ℝ (Fin N))) :
    IsStrictlyHyperbolicOn f Ω ↔
      ∀ U ∈ Ω, DifferentiableAt ℝ f U ∧ ∃ (μ : Fin N → ℝ) (v : Fin N → EuclideanSpace ℝ (Fin N)),
        Function.Injective μ ∧ ∀ i, v i ≠ 0 ∧ (fderiv ℝ f U) (v i) = μ i • v i :=
  Iff.rfl

/-- A flux map `f : ℝ^N → ℝ^N` is non-resonant strictly hyperbolic on `Ω` if at every `U ∈ Ω`,
`fderiv ℝ f U` has `N` distinct nonzero real eigenvalues `μ : Fin N → ℝ` with nonzero eigenvectors
`v : Fin N → ℝ^N`. -/
def IsNonResonantHyperbolicOn {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (Ω : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  ∀ U ∈ Ω, ∃ (μ : Fin N → ℝ) (v : Fin N → EuclideanSpace ℝ (Fin N)),
    Function.Injective μ ∧ (∀ i, μ i ≠ 0) ∧
      ∀ i, v i ≠ 0 ∧ (fderiv ℝ f U) (v i) = μ i • v i

theorem isNonResonantHyperbolicOn_def {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (Ω : Set (EuclideanSpace ℝ (Fin N))) :
    IsNonResonantHyperbolicOn f Ω ↔
      ∀ U ∈ Ω, ∃ (μ : Fin N → ℝ) (v : Fin N → EuclideanSpace ℝ (Fin N)),
        Function.Injective μ ∧ (∀ i, μ i ≠ 0) ∧
          ∀ i, v i ≠ 0 ∧ (fderiv ℝ f U) (v i) = μ i • v i :=
  Iff.rfl

@[grind =]
theorem isNonResonantHyperbolicOn_iff {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (Ω : Set (EuclideanSpace ℝ (Fin N))) :
    IsNonResonantHyperbolicOn f Ω ↔
      ∀ U ∈ Ω, ∃ (μ : Fin N → ℝ) (v : Fin N → EuclideanSpace ℝ (Fin N)),
        Function.Injective μ ∧ (∀ i, μ i ≠ 0) ∧
          ∀ i, v i ≠ 0 ∧ (fderiv ℝ f U) (v i) = μ i • v i :=
  Iff.rfl

/-- At any point `U ∈ Ω` of a non-resonant hyperbolic flux `f`, `f` is Fréchet differentiable at
`U`. -/
theorem differentiableAt_of_nonResonant {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hf : IsNonResonantHyperbolicOn f Ω)
    {U : EuclideanSpace ℝ (Fin N)} (hU : U ∈ Ω) :
    DifferentiableAt ℝ f U := by
  by_cases hN : N = 0
  · subst hN
    refine ⟨0, HasFDerivAt.of_isLittleO ?_⟩
    exact (Asymptotics.isLittleO_zero _ _).congr_left fun y ↦ Subsingleton.elim _ _
  · obtain ⟨μ, v, _, hμ0, hv⟩ := hf U hU
    let i0 : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
    have hne : fderiv ℝ f U ≠ 0 := by
      intro h0
      have hvec : (fderiv ℝ f U) (v i0) = 0 := by simp [h0]
      rw [(hv i0).2] at hvec
      exact (smul_ne_zero (hμ0 i0) (hv i0).1) hvec
    by_contra hnd
    rw [fderiv_zero_of_not_differentiableAt hnd] at hne
    exact hne rfl

/-- Non-resonant strict hyperbolicity implies strict hyperbolicity. -/
theorem IsNonResonantHyperbolicOn.isStrictlyHyperbolicOn {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hf : IsNonResonantHyperbolicOn f Ω) :
    IsStrictlyHyperbolicOn f Ω := by
  intro U hU
  obtain ⟨μ, v, hμ, _, hv⟩ := hf U hU
  exact ⟨differentiableAt_of_nonResonant hf hU, μ, v, hμ, hv⟩

/-- At any point `U ∈ Ω` of a non-resonant hyperbolic flux `f`, the Jacobian `fderiv ℝ f U` is
bijective: linearly independent eigenvectors for the `N` distinct eigenvalues span `ℝ^N`, nonzero
eigenvalues place each eigenvector in the range, and finite-dimensional rank-nullity yields
injectivity. -/
theorem bijective_fderiv_of_nonResonant {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hf : IsNonResonantHyperbolicOn f Ω)
    {U : EuclideanSpace ℝ (Fin N)} (hU : U ∈ Ω) :
    Function.Bijective (fderiv ℝ f U) := by
  obtain ⟨μ, v, hμ, hμ0, hv⟩ := hf U hU
  let T : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) := fderiv ℝ f U
  have heig : ∀ i, Module.End.HasEigenvector T.toLinearMap (μ i) (v i) := fun i ↦
    ⟨Module.End.mem_eigenspace_iff.mpr (hv i).2, (hv i).1⟩
  have hv_indep : LinearIndependent ℝ v :=
    Module.End.eigenvectors_linearIndependent' T.toLinearMap μ hμ v heig
  have hcard : Fintype.card (Fin N) = Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin]
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ :=
    hv_indep.span_eq_top_of_card_eq_finrank' hcard
  have hrange : LinearMap.range T.toLinearMap = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨(μ i)⁻¹ • v i, ?_⟩
    change T ((μ i)⁻¹ • v i) = v i
    rw [map_smul, (hv i).2, smul_smul, inv_mul_cancel₀ (hμ0 i), one_smul]
  have hsurj : Function.Surjective T.toLinearMap := LinearMap.range_eq_top.mp hrange
  have hinj : Function.Injective T.toLinearMap := LinearMap.injective_iff_surjective.mpr hsurj
  exact ⟨hinj, hsurj⟩

/-- At any point `U ∈ Ω` of a non-resonant hyperbolic flux `f`, `fderiv ℝ f U` is a unit in the
Banach algebra of bounded linear endomorphisms. -/
theorem isUnit_fderiv_of_nonResonant {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hf : IsNonResonantHyperbolicOn f Ω)
    {U : EuclideanSpace ℝ (Fin N)} (hU : U ∈ Ω) :
    IsUnit (fderiv ℝ f U) :=
  ContinuousLinearMap.isUnit_iff_bijective.mpr (bijective_fderiv_of_nonResonant hf hU)

/-- At any point `U ∈ Ω` of a non-resonant hyperbolic flux `f`, `fderiv ℝ f U` satisfies
`ContinuousLinearMap.IsInvertible`. -/
theorem isInvertible_fderiv_of_nonResonant {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hf : IsNonResonantHyperbolicOn f Ω)
    {U : EuclideanSpace ℝ (Fin N)} (hU : U ∈ Ω) :
    (fderiv ℝ f U).IsInvertible := by
  have hbij := bijective_fderiv_of_nonResonant hf hU
  exact ⟨ContinuousLinearEquiv.ofBijective (fderiv ℝ f U)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2), rfl⟩

/-- A continuous linear endomorphism on a Banach space is `IsInvertible` iff it is bijective. -/
theorem isInvertible_iff_bijective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) :
    T.IsInvertible ↔ Function.Bijective T := by
  constructor
  · exact fun h ↦ h.bijective
  · intro hbij
    exact ⟨ContinuousLinearEquiv.ofBijective T
      (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2), rfl⟩

/-- Stationary balance-law solution predicate on a spatial domain `s : Set ℝ`:
`U x ∈ Ω` and `HasDerivWithinAt (fun y ↦ f (U y)) (H' x • S (U x)) s x` for all `x ∈ s`. -/
def IsBalanceStationaryOn {N : ℕ}
    (f S : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (H' : ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (s : Set ℝ)
    (U : ℝ → EuclideanSpace ℝ (Fin N)) : Prop :=
  (∀ x ∈ s, U x ∈ Ω) ∧
    ∀ x ∈ s, HasDerivWithinAt (fun y ↦ f (U y)) (H' x • S (U x)) s x

theorem isBalanceStationaryOn_def {N : ℕ}
    (f S : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (H' : ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (s : Set ℝ)
    (U : ℝ → EuclideanSpace ℝ (Fin N)) :
    IsBalanceStationaryOn f S H' Ω s U ↔
      (∀ x ∈ s, U x ∈ Ω) ∧
        ∀ x ∈ s, HasDerivWithinAt (fun y ↦ f (U y)) (H' x • S (U x)) s x :=
  Iff.rfl

@[simp, grind =]
theorem isBalanceStationaryOn_iff {N : ℕ}
    (f S : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (H' : ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (s : Set ℝ)
    (U : ℝ → EuclideanSpace ℝ (Fin N)) :
    IsBalanceStationaryOn f S H' Ω s U ↔
      (∀ x ∈ s, U x ∈ Ω) ∧
        ∀ x ∈ s, HasDerivWithinAt (fun y ↦ f (U y)) (H' x • S (U x)) s x :=
  Iff.rfl

/-- Global stationary balance-law solution predicate on `ℝ`: `U x ∈ Ω` and
`HasDerivAt (fun y ↦ f (U y)) (H' x • S (U x)) x` for all `x : ℝ`. -/
def IsBalanceStationary {N : ℕ}
    (f S : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (H' : ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (U : ℝ → EuclideanSpace ℝ (Fin N)) : Prop :=
  (∀ x, U x ∈ Ω) ∧ ∀ x, HasDerivAt (fun y ↦ f (U y)) (H' x • S (U x)) x

theorem isBalanceStationary_def {N : ℕ}
    (f S : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (H' : ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (U : ℝ → EuclideanSpace ℝ (Fin N)) :
    IsBalanceStationary f S H' Ω U ↔
      (∀ x, U x ∈ Ω) ∧ ∀ x, HasDerivAt (fun y ↦ f (U y)) (H' x • S (U x)) x :=
  Iff.rfl

@[simp, grind =]
theorem isBalanceStationary_iff {N : ℕ}
    (f S : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (H' : ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (U : ℝ → EuclideanSpace ℝ (Fin N)) :
    IsBalanceStationary f S H' Ω U ↔
      (∀ x, U x ∈ Ω) ∧ ∀ x, HasDerivAt (fun y ↦ f (U y)) (H' x • S (U x)) x :=
  Iff.rfl

/-- Global stationarity coincides with `IsBalanceStationaryOn` on `Set.univ`. -/
theorem isBalanceStationary_iff_isBalanceStationaryOn_univ {N : ℕ}
    (f S : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (H' : ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (U : ℝ → EuclideanSpace ℝ (Fin N)) :
    IsBalanceStationary f S H' Ω U ↔ IsBalanceStationaryOn f S H' Ω Set.univ U := by
  simp [hasDerivWithinAt_univ]

/-- Restriction of a global stationary balance-law solution to any subset `s : Set ℝ`. -/
theorem IsBalanceStationary.isBalanceStationaryOn {N : ℕ}
    {f S : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {H' : ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {U : ℝ → EuclideanSpace ℝ (Fin N)}
    (hU : IsBalanceStationary f S H' Ω U) (s : Set ℝ) :
    IsBalanceStationaryOn f S H' Ω s U :=
  ⟨fun x _ ↦ hU.1 x, fun x _ ↦ (hU.2 x).hasDerivWithinAt⟩

/-- Monotonicity of `IsBalanceStationaryOn` under subset inclusion. -/
theorem IsBalanceStationaryOn.mono {N : ℕ}
    {f S : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {H' : ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {s t : Set ℝ}
    {U : ℝ → EuclideanSpace ℝ (Fin N)}
    (hts : t ⊆ s) (hU : IsBalanceStationaryOn f S H' Ω s U) :
    IsBalanceStationaryOn f S H' Ω t U :=
  ⟨fun x hx ↦ hU.1 x (hts hx), fun x hx ↦ (hU.2 x (hts hx)).mono hts⟩

/-- Pointwise equivalence between the conservative stationary balance law `f(U)_x = S(U) H_x` and
the explicit ODE `U_x = D_f(U)^{-1} S(U) H_x` within a set `s : Set ℝ`. -/
theorem isBalanceStationaryOn_iff_ode {N : ℕ}
    {f S : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {H' : ℝ → ℝ}
    {s : Set ℝ} {U : ℝ → EuclideanSpace ℝ (Fin N)} {x : ℝ}
    (hU : DifferentiableWithinAt ℝ U s x)
    (hf : HasFDerivAt f (fderiv ℝ f (U x)) (U x))
    (hbij : Function.Bijective (fderiv ℝ f (U x))) :
    HasDerivWithinAt (f ∘ U) (H' x • S (U x)) s x ↔
      HasDerivWithinAt U ((fderiv ℝ f (U x)).inverse (H' x • S (U x))) s x := by
  have hinv : (fderiv ℝ f (U x)).IsInvertible :=
    (isInvertible_iff_bijective (fderiv ℝ f (U x))).mpr hbij
  constructor
  · intro hLHS
    by_cases hsx : UniqueDiffWithinAt ℝ s x
    · have hU' : HasDerivWithinAt U (derivWithin U s x) s x := hU.hasDerivWithinAt
      have hcomp : HasDerivWithinAt (f ∘ U) ((fderiv ℝ f (U x)) (derivWithin U s x)) s x :=
        hf.comp_hasDerivWithinAt x hU'
      have heq : (fderiv ℝ f (U x)) (derivWithin U s x) = H' x • S (U x) :=
        hsx.eq_deriv s hcomp hLHS
      have hderiv_eq :
          derivWithin U s x = (fderiv ℝ f (U x)).inverse (H' x • S (U x)) := by
        calc
          derivWithin U s x = (fderiv ℝ f (U x)).inverse ((fderiv ℝ f (U x)) (derivWithin U s x)) :=
            (hinv.inverse_apply_self _).symm
          _ = (fderiv ℝ f (U x)).inverse (H' x • S (U x)) := by rw [heq]
      rwa [← hderiv_eq]
    · have hnotacc : ¬ AccPt x (Filter.principal s) := mt AccPt.uniqueDiffWithinAt hsx
      have hbot : nhdsWithin x (s \ {x}) = ⊥ := by
        rw [accPt_principal_iff_nhdsWithin, Filter.neBot_iff, not_not] at hnotacc
        exact hnotacc
      rw [← hasDerivWithinAt_sdiff_singleton, hasDerivWithinAt_iff_isLittleO, hbot]
      apply Asymptotics.isLittleO_bot
  · intro hRHS
    have hcomp : HasDerivWithinAt (f ∘ U)
        ((fderiv ℝ f (U x)) ((fderiv ℝ f (U x)).inverse (H' x • S (U x)))) s x :=
      hf.comp_hasDerivWithinAt x hRHS
    simpa only [hinv.self_apply_inverse] using hcomp

/-- Global pointwise equivalence between `f(U)_x = S(U) H_x` and `U_x = D_f(U)^{-1} S(U) H_x`. -/
theorem isBalanceStationary_iff_ode {N : ℕ}
    {f S : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {H' : ℝ → ℝ}
    {U : ℝ → EuclideanSpace ℝ (Fin N)} {x : ℝ}
    (hU : DifferentiableAt ℝ U x)
    (hf : HasFDerivAt f (fderiv ℝ f (U x)) (U x))
    (hbij : Function.Bijective (fderiv ℝ f (U x))) :
    HasDerivAt (f ∘ U) (H' x • S (U x)) x ↔
      HasDerivAt U ((fderiv ℝ f (U x)).inverse (H' x • S (U x))) x := by
  rw [← hasDerivWithinAt_univ, ← hasDerivWithinAt_univ]
  exact isBalanceStationaryOn_iff_ode hU.differentiableWithinAt hf hbij

/-- Under non-resonant hyperbolicity on `Ω`, a differentiable trajectory `U` on `s` satisfies
`IsBalanceStationaryOn f S H' Ω s U` iff it remains in `Ω` and solves
`U_x = D_f(U)^{-1} S(U) H_x` within `s`. -/
theorem isBalanceStationaryOn_iff_forall_ode_of_nonResonant {N : ℕ}
    {f S : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {H' : ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {s : Set ℝ}
    {U : ℝ → EuclideanSpace ℝ (Fin N)}
    (hf : IsNonResonantHyperbolicOn f Ω) (hU : DifferentiableOn ℝ U s) :
    IsBalanceStationaryOn f S H' Ω s U ↔
      (∀ x ∈ s, U x ∈ Ω) ∧
        ∀ x ∈ s, HasDerivWithinAt U ((fderiv ℝ f (U x)).inverse (H' x • S (U x))) s x := by
  constructor
  · rintro ⟨hΩ, hstat⟩
    refine ⟨hΩ, fun x hx ↦ ?_⟩
    exact (isBalanceStationaryOn_iff_ode (hU x hx)
      (differentiableAt_of_nonResonant hf (hΩ x hx)).hasFDerivAt
      (bijective_fderiv_of_nonResonant hf (hΩ x hx))).mp (hstat x hx)
  · rintro ⟨hΩ, hode⟩
    refine ⟨hΩ, fun x hx ↦ ?_⟩
    exact (isBalanceStationaryOn_iff_ode (hU x hx)
      (differentiableAt_of_nonResonant hf (hΩ x hx)).hasFDerivAt
      (bijective_fderiv_of_nonResonant hf (hΩ x hx))).mpr (hode x hx)

/-- Under non-resonant hyperbolicity on `Ω`, a differentiable trajectory `U : ℝ → ℝ^N` satisfies
`IsBalanceStationary f S H' Ω U` iff it remains in `Ω` and solves `U_x = D_f(U)^{-1} S(U) H_x` on
`ℝ`. -/
theorem isBalanceStationary_iff_forall_ode_of_nonResonant {N : ℕ}
    {f S : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {H' : ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {U : ℝ → EuclideanSpace ℝ (Fin N)}
    (hf : IsNonResonantHyperbolicOn f Ω) (hU : Differentiable ℝ U) :
    IsBalanceStationary f S H' Ω U ↔
      (∀ x, U x ∈ Ω) ∧
        ∀ x, HasDerivAt U ((fderiv ℝ f (U x)).inverse (H' x • S (U x))) x := by
  rw [isBalanceStationary_iff_isBalanceStationaryOn_univ]
  simpa [hasDerivWithinAt_univ] using
    isBalanceStationaryOn_iff_forall_ode_of_nonResonant (H' := H') (S := S) (s := Set.univ)
      hf hU.differentiableOn

end HyperbolicityAndStationary

/-! ### 2. Semidiscrete Finite-Volume Scheme and Flux-Balanced Reformulation -/

section SemidiscreteScheme

section SchemeDefinitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Semidiscrete finite-volume right-hand side on uniform cell `i` of width `dx`:
$$-\frac{1}{\Delta x}\bigl(F_{i+1/2} - F_{i-1/2}\bigr)
  + \frac{1}{\Delta x}\int_{x_{i-1/2}}^{x_{i+1/2}} S(P_i(x)) H_x(x)\,dx,$$
with $F_{i+1/2} = \mathrm{numFlux}(P_i(x_{i+1/2}), P_{i+1}(x_{i+1/2}))$ and
$F_{i-1/2} = \mathrm{numFlux}(P_{i-1}(x_{i-1/2}), P_i(x_{i-1/2}))$. -/
noncomputable def semidiscreteFVRHS (dx : ℝ) (S : E → E) (H' : ℝ → ℝ) (numFlux : E → E → E)
    (P : (ℤ → E) → ℤ → ℝ → E) (Ubar : ℤ → E) (i : ℤ) : E :=
  -(dx⁻¹ • (numFlux (P Ubar i (cellRightEdge dx i)) (P Ubar (i + 1) (cellRightEdge dx i)) -
      numFlux (P Ubar (i - 1) (cellLeftEdge dx i)) (P Ubar i (cellLeftEdge dx i)))) +
    dx⁻¹ • ∫ x in cellLeftEdge dx i..cellRightEdge dx i, H' x • S (P Ubar i x)

theorem semidiscreteFVRHS_def (dx : ℝ) (S : E → E) (H' : ℝ → ℝ) (numFlux : E → E → E)
    (P : (ℤ → E) → ℤ → ℝ → E) (Ubar : ℤ → E) (i : ℤ) :
    semidiscreteFVRHS dx S H' numFlux P Ubar i =
      -(dx⁻¹ • (numFlux (P Ubar i (cellRightEdge dx i)) (P Ubar (i + 1) (cellRightEdge dx i)) -
          numFlux (P Ubar (i - 1) (cellLeftEdge dx i)) (P Ubar i (cellLeftEdge dx i)))) +
        dx⁻¹ • ∫ x in cellLeftEdge dx i..cellRightEdge dx i, H' x • S (P Ubar i x) :=
  rfl

/-- Flux-balanced reformulation of the semidiscrete finite-volume right-hand side using a local
stationary reference profile `Ustar Ubar i`:
$$-\frac{1}{\Delta x}\bigl((F_{i+1/2} - f(U_i^*(x_{i+1/2})))
  - (F_{i-1/2} - f(U_i^*(x_{i-1/2})))\bigr)
  + \frac{1}{\Delta x}\int_{x_{i-1/2}}^{x_{i+1/2}}
      \bigl(S(P_i(x)) - S(U_i^*(x))\bigr) H_x(x)\,dx.$$ -/
noncomputable def semidiscreteBalancedFVRHS (dx : ℝ) (f S : E → E) (H' : ℝ → ℝ)
    (numFlux : E → E → E) (P Ustar : (ℤ → E) → ℤ → ℝ → E) (Ubar : ℤ → E) (i : ℤ) : E :=
  -(dx⁻¹ • ((numFlux (P Ubar i (cellRightEdge dx i)) (P Ubar (i + 1) (cellRightEdge dx i)) -
        f (Ustar Ubar i (cellRightEdge dx i))) -
      (numFlux (P Ubar (i - 1) (cellLeftEdge dx i)) (P Ubar i (cellLeftEdge dx i)) -
        f (Ustar Ubar i (cellLeftEdge dx i))))) +
    dx⁻¹ • ∫ x in cellLeftEdge dx i..cellRightEdge dx i,
      H' x • (S (P Ubar i x) - S (Ustar Ubar i x))

theorem semidiscreteBalancedFVRHS_def (dx : ℝ) (f S : E → E) (H' : ℝ → ℝ)
    (numFlux : E → E → E) (P Ustar : (ℤ → E) → ℤ → ℝ → E) (Ubar : ℤ → E) (i : ℤ) :
    semidiscreteBalancedFVRHS dx f S H' numFlux P Ustar Ubar i =
      -(dx⁻¹ • ((numFlux (P Ubar i (cellRightEdge dx i)) (P Ubar (i + 1) (cellRightEdge dx i)) -
            f (Ustar Ubar i (cellRightEdge dx i))) -
          (numFlux (P Ubar (i - 1) (cellLeftEdge dx i)) (P Ubar i (cellLeftEdge dx i)) -
            f (Ustar Ubar i (cellLeftEdge dx i))))) +
        dx⁻¹ • ∫ x in cellLeftEdge dx i..cellRightEdge dx i,
          H' x • (S (P Ubar i x) - S (Ustar Ubar i x)) :=
  rfl

end SchemeDefinitions

private lemma intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a < b) {g g' : ℝ → E}
    (hg : ∀ x ∈ Set.Icc a b, HasDerivWithinAt g (g' x) (Set.Icc a b) x)
    (hg_int : IntervalIntegrable g' MeasureTheory.volume a b) :
    ∫ x in a..b, g' x = g b - g a := by
  have hcont : ContinuousOn g (Set.Icc a b) := fun x hx ↦ (hg x hx).continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt g (g' x) x := fun x hx ↦
    (hg x (Set.Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hcont hderiv hg_int

/-- Fundamental Theorem of Calculus equivalence between the standard semidiscrete finite-volume
scheme and its flux-balanced reformulation on a cell of positive width `dx > 0`. -/
theorem semidiscreteFVRHS_eq_semidiscreteBalancedFVRHS_of_hasDerivWithinAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {dx : ℝ} (hdx : 0 < dx) (f S : E → E) (H' : ℝ → ℝ) (numFlux : E → E → E)
    (P Ustar : (ℤ → E) → ℤ → ℝ → E) (Ubar : ℤ → E) (i : ℤ)
    (hUstar_stat : ∀ x ∈ Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i),
      HasDerivWithinAt (fun y ↦ f (Ustar Ubar i y)) (H' x • S (Ustar Ubar i x))
        (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i)) x)
    (hP_int : IntervalIntegrable (fun x ↦ H' x • S (P Ubar i x)) MeasureTheory.volume
      (cellLeftEdge dx i) (cellRightEdge dx i))
    (hUstar_int : IntervalIntegrable (fun x ↦ H' x • S (Ustar Ubar i x)) MeasureTheory.volume
      (cellLeftEdge dx i) (cellRightEdge dx i)) :
    semidiscreteFVRHS dx S H' numFlux P Ubar i =
      semidiscreteBalancedFVRHS dx f S H' numFlux P Ustar Ubar i := by
  have hftc :
      ∫ x in cellLeftEdge dx i..cellRightEdge dx i, H' x • S (Ustar Ubar i x) =
        f (Ustar Ubar i (cellRightEdge dx i)) - f (Ustar Ubar i (cellLeftEdge dx i)) :=
    intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc
      (cellLeftEdge_lt_cellRightEdge hdx i) hUstar_stat hUstar_int
  have hsub_int :
      (∫ x in cellLeftEdge dx i..cellRightEdge dx i,
          H' x • (S (P Ubar i x) - S (Ustar Ubar i x))) =
        (∫ x in cellLeftEdge dx i..cellRightEdge dx i, H' x • S (P Ubar i x)) -
          (f (Ustar Ubar i (cellRightEdge dx i)) - f (Ustar Ubar i (cellLeftEdge dx i))) := by
    simp_rw [smul_sub]
    rw [intervalIntegral.integral_sub hP_int hUstar_int, hftc]
  rw [semidiscreteFVRHS_def, semidiscreteBalancedFVRHS_def, hsub_int]
  simp only [smul_sub]
  abel

/-- Fundamental Theorem of Calculus equivalence between `semidiscreteFVRHS` and
`semidiscreteBalancedFVRHS` when `Ustar Ubar i` satisfies `IsBalanceStationaryOn` on cell
`[cellLeftEdge dx i, cellRightEdge dx i]` (`dx > 0`). -/
theorem semidiscreteFVRHS_eq_semidiscreteBalancedFVRHS {N : ℕ}
    {dx : ℝ} (hdx : 0 < dx)
    (f S : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (H' : ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (numFlux : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (P Ustar : (ℤ → EuclideanSpace ℝ (Fin N)) → ℤ → ℝ → EuclideanSpace ℝ (Fin N))
    (Ubar : ℤ → EuclideanSpace ℝ (Fin N)) (i : ℤ)
    (hUstar_stat : IsBalanceStationaryOn f S H' Ω
      (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i)) (Ustar Ubar i))
    (hP_int : IntervalIntegrable (fun x ↦ H' x • S (P Ubar i x)) MeasureTheory.volume
      (cellLeftEdge dx i) (cellRightEdge dx i))
    (hUstar_int : IntervalIntegrable (fun x ↦ H' x • S (Ustar Ubar i x)) MeasureTheory.volume
      (cellLeftEdge dx i) (cellRightEdge dx i)) :
    semidiscreteFVRHS dx S H' numFlux P Ubar i =
      semidiscreteBalancedFVRHS dx f S H' numFlux P Ustar Ubar i :=
  semidiscreteFVRHS_eq_semidiscreteBalancedFVRHS_of_hasDerivWithinAt
    hdx f S H' numFlux P Ustar Ubar i hUstar_stat.2 hP_int hUstar_int

end SemidiscreteScheme

/-! ### 3. Well-Balanced Definitions and Soundness Theorems -/

section WellBalancedDefinitions

/-- Consistency of a two-point numerical flux `numFlux` with the physical flux `f`:
`numFlux u u = f u` for all states `u`. -/
def IsConsistentNumFlux {E : Type*} (f : E → E) (numFlux : E → E → E) : Prop :=
  ∀ u : E, numFlux u u = f u

theorem isConsistentNumFlux_def {E : Type*} (f : E → E) (numFlux : E → E → E) :
    IsConsistentNumFlux f numFlux ↔ ∀ u : E, numFlux u u = f u :=
  Iff.rfl

@[simp, grind =]
theorem isConsistentNumFlux_iff {E : Type*} (f : E → E) (numFlux : E → E → E) :
    IsConsistentNumFlux f numFlux ↔ ∀ u : E, numFlux u u = f u :=
  Iff.rfl

/-- The global Lax–Friedrichs numerical flux is consistent with `f`. -/
theorem isConsistentNumFlux_laxFriedrichsFlux {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (L : ℝ) : IsConsistentNumFlux f (laxFriedrichsFlux f L) :=
  fun u ↦ laxFriedrichsFlux_self f L u

section ReconAndMethod

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A reconstruction operator `P` is well-balanced for `U` on grid width `dx` if applying `P` to
the cell averages `cellAverageInt dx U` reproduces `U x` on every cell `[x_{i-1/2}, x_{i+1/2}]`.
-/
def IsWellBalancedReconFor (dx : ℝ) (P : (ℤ → E) → ℤ → ℝ → E) (U : ℝ → E) : Prop :=
  ∀ i : ℤ, ∀ x ∈ Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i),
    P (cellAverageInt dx U) i x = U x

theorem isWellBalancedReconFor_def (dx : ℝ) (P : (ℤ → E) → ℤ → ℝ → E) (U : ℝ → E) :
    IsWellBalancedReconFor dx P U ↔
      ∀ i : ℤ, ∀ x ∈ Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i),
        P (cellAverageInt dx U) i x = U x :=
  Iff.rfl

@[simp, grind =]
theorem isWellBalancedReconFor_iff (dx : ℝ) (P : (ℤ → E) → ℤ → ℝ → E) (U : ℝ → E) :
    IsWellBalancedReconFor dx P U ↔
      ∀ i : ℤ, ∀ x ∈ Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i),
        P (cellAverageInt dx U) i x = U x :=
  Iff.rfl

/-- The semidiscrete finite-volume method is well-balanced for `U` on grid width `dx` if the
cell averages of `U` form an equilibrium of `semidiscreteFVRHS`. -/
def IsWellBalancedSemidiscreteFor (dx : ℝ) (S : E → E) (H' : ℝ → ℝ) (numFlux : E → E → E)
    (P : (ℤ → E) → ℤ → ℝ → E) (U : ℝ → E) : Prop :=
  ∀ i : ℤ, semidiscreteFVRHS dx S H' numFlux P (cellAverageInt dx U) i = 0

theorem isWellBalancedSemidiscreteFor_def (dx : ℝ) (S : E → E) (H' : ℝ → ℝ)
    (numFlux : E → E → E) (P : (ℤ → E) → ℤ → ℝ → E) (U : ℝ → E) :
    IsWellBalancedSemidiscreteFor dx S H' numFlux P U ↔
      ∀ i : ℤ, semidiscreteFVRHS dx S H' numFlux P (cellAverageInt dx U) i = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isWellBalancedSemidiscreteFor_iff (dx : ℝ) (S : E → E) (H' : ℝ → ℝ)
    (numFlux : E → E → E) (P : (ℤ → E) → ℤ → ℝ → E) (U : ℝ → E) :
    IsWellBalancedSemidiscreteFor dx S H' numFlux P U ↔
      ∀ i : ℤ, semidiscreteFVRHS dx S H' numFlux P (cellAverageInt dx U) i = 0 :=
  Iff.rfl

/-- The flux-balanced semidiscrete finite-volume method is well-balanced for `U` on grid width
`dx` if the cell averages of `U` form an equilibrium of `semidiscreteBalancedFVRHS`. -/
def IsWellBalancedSemidiscreteBalancedFor (dx : ℝ) (f S : E → E) (H' : ℝ → ℝ)
    (numFlux : E → E → E) (P Ustar : (ℤ → E) → ℤ → ℝ → E) (U : ℝ → E) : Prop :=
  ∀ i : ℤ, semidiscreteBalancedFVRHS dx f S H' numFlux P Ustar (cellAverageInt dx U) i = 0

theorem isWellBalancedSemidiscreteBalancedFor_def (dx : ℝ) (f S : E → E) (H' : ℝ → ℝ)
    (numFlux : E → E → E) (P Ustar : (ℤ → E) → ℤ → ℝ → E) (U : ℝ → E) :
    IsWellBalancedSemidiscreteBalancedFor dx f S H' numFlux P Ustar U ↔
      ∀ i : ℤ, semidiscreteBalancedFVRHS dx f S H' numFlux P Ustar (cellAverageInt dx U) i = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isWellBalancedSemidiscreteBalancedFor_iff (dx : ℝ) (f S : E → E) (H' : ℝ → ℝ)
    (numFlux : E → E → E) (P Ustar : (ℤ → E) → ℤ → ℝ → E) (U : ℝ → E) :
    IsWellBalancedSemidiscreteBalancedFor dx f S H' numFlux P Ustar U ↔
      ∀ i : ℤ, semidiscreteBalancedFVRHS dx f S H' numFlux P Ustar (cellAverageInt dx U) i = 0 :=
  Iff.rfl

private lemma leftEdge_mem_Icc_self {dx : ℝ} (hdx : 0 < dx) (i : ℤ) :
    cellLeftEdge dx i ∈ Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) :=
  ⟨le_rfl, (cellLeftEdge_lt_cellRightEdge hdx i).le⟩

private lemma rightEdge_mem_Icc_self {dx : ℝ} (hdx : 0 < dx) (i : ℤ) :
    cellRightEdge dx i ∈ Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) :=
  ⟨(cellLeftEdge_lt_cellRightEdge hdx i).le, le_rfl⟩

private lemma rightEdge_mem_Icc_succ {dx : ℝ} (hdx : 0 < dx) (i : ℤ) :
    cellRightEdge dx i ∈ Set.Icc (cellLeftEdge dx (i + 1)) (cellRightEdge dx (i + 1)) := by
  rw [cellRightEdge_eq_succ_cellLeftEdge dx i]
  exact leftEdge_mem_Icc_self hdx (i + 1)

private lemma leftEdge_mem_Icc_pred {dx : ℝ} (hdx : 0 < dx) (i : ℤ) :
    cellLeftEdge dx i ∈ Set.Icc (cellLeftEdge dx (i - 1)) (cellRightEdge dx (i - 1)) := by
  have h : cellLeftEdge dx i = cellRightEdge dx (i - 1) := by
    rw [cellRightEdge_eq_succ_cellLeftEdge, sub_add_cancel]
  rw [h]
  exact rightEdge_mem_Icc_self hdx (i - 1)

/-- If `numFlux` is consistent with `f`, `U` satisfies the stationary balance law on each cell
`[x_{i-1/2}, x_{i+1/2}]` (`dx > 0`), and `P` is well-balanced for `U`, then `semidiscreteFVRHS`
is well-balanced for `U`. -/
theorem isWellBalancedSemidiscreteFor_of_recon [CompleteSpace E]
    {dx : ℝ} (hdx : 0 < dx) {f S : E → E} {H' : ℝ → ℝ} {numFlux : E → E → E}
    {P : (ℤ → E) → ℤ → ℝ → E} {U : ℝ → E}
    (hF : IsConsistentNumFlux f numFlux)
    (hU_stat : ∀ i : ℤ, ∀ x ∈ Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i),
      HasDerivWithinAt (fun y ↦ f (U y)) (H' x • S (U x))
        (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i)) x)
    (hU_int : ∀ i : ℤ, IntervalIntegrable (fun x ↦ H' x • S (U x)) MeasureTheory.volume
      (cellLeftEdge dx i) (cellRightEdge dx i))
    (hP : IsWellBalancedReconFor dx P U) :
    IsWellBalancedSemidiscreteFor dx S H' numFlux P U := by
  intro i
  have hle : cellLeftEdge dx i ≤ cellRightEdge dx i := (cellLeftEdge_lt_cellRightEdge hdx i).le
  have hR_i : P (cellAverageInt dx U) i (cellRightEdge dx i) = U (cellRightEdge dx i) :=
    hP i _ (rightEdge_mem_Icc_self hdx i)
  have hR_succ : P (cellAverageInt dx U) (i + 1) (cellRightEdge dx i) = U (cellRightEdge dx i) :=
    hP (i + 1) _ (rightEdge_mem_Icc_succ hdx i)
  have hL_pred : P (cellAverageInt dx U) (i - 1) (cellLeftEdge dx i) = U (cellLeftEdge dx i) :=
    hP (i - 1) _ (leftEdge_mem_Icc_pred hdx i)
  have hL_i : P (cellAverageInt dx U) i (cellLeftEdge dx i) = U (cellLeftEdge dx i) :=
    hP i _ (leftEdge_mem_Icc_self hdx i)
  have hint_eq :
      (∫ x in cellLeftEdge dx i..cellRightEdge dx i, H' x • S (P (cellAverageInt dx U) i x)) =
        ∫ x in cellLeftEdge dx i..cellRightEdge dx i, H' x • S (U x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hle] at hx
    rw [hP i x hx]
  have hftc :
      ∫ x in cellLeftEdge dx i..cellRightEdge dx i, H' x • S (U x) =
        f (U (cellRightEdge dx i)) - f (U (cellLeftEdge dx i)) :=
    intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc
      (cellLeftEdge_lt_cellRightEdge hdx i) (hU_stat i) (hU_int i)
  rw [semidiscreteFVRHS_def, hR_i, hR_succ, hL_pred, hL_i, hF, hF, hint_eq, hftc, neg_add_cancel]

/-- Specialization of `isWellBalancedSemidiscreteFor_of_recon` for global stationary solutions
satisfying `IsBalanceStationary f S H' Ω U`. -/
theorem isWellBalancedSemidiscreteFor_of_isBalanceStationary {N : ℕ}
    {dx : ℝ} (hdx : 0 < dx)
    {f S : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {H' : ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {numFlux : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {P : (ℤ → EuclideanSpace ℝ (Fin N)) → ℤ → ℝ → EuclideanSpace ℝ (Fin N)}
    {U : ℝ → EuclideanSpace ℝ (Fin N)}
    (hF : IsConsistentNumFlux f numFlux)
    (hU_stat : IsBalanceStationary f S H' Ω U)
    (hU_int : ∀ i : ℤ, IntervalIntegrable (fun x ↦ H' x • S (U x)) MeasureTheory.volume
      (cellLeftEdge dx i) (cellRightEdge dx i))
    (hP : IsWellBalancedReconFor dx P U) :
    IsWellBalancedSemidiscreteFor dx S H' numFlux P U :=
  isWellBalancedSemidiscreteFor_of_recon hdx hF
    (fun i ↦ (hU_stat.isBalanceStationaryOn (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i))).2)
    hU_int hP

/-- Direct vanishing of the flux-balanced semidiscrete scheme `semidiscreteBalancedFVRHS`: if
`dx > 0`, `numFlux` is consistent with `f`, and both `P` and `Ustar` reproduce `U` on every cell
when applied to `cellAverageInt dx U`, then `semidiscreteBalancedFVRHS` vanishes identically. -/
theorem isWellBalancedSemidiscreteBalancedFor_of_recon
    {dx : ℝ} (hdx : 0 < dx) {f S : E → E} {H' : ℝ → ℝ} {numFlux : E → E → E}
    {P Ustar : (ℤ → E) → ℤ → ℝ → E} {U : ℝ → E}
    (hF : IsConsistentNumFlux f numFlux)
    (hP : IsWellBalancedReconFor dx P U)
    (hUstar : IsWellBalancedReconFor dx Ustar U) :
    IsWellBalancedSemidiscreteBalancedFor dx f S H' numFlux P Ustar U := by
  intro i
  have hle : cellLeftEdge dx i ≤ cellRightEdge dx i := (cellLeftEdge_lt_cellRightEdge hdx i).le
  have hR_i : P (cellAverageInt dx U) i (cellRightEdge dx i) = U (cellRightEdge dx i) :=
    hP i _ (rightEdge_mem_Icc_self hdx i)
  have hR_succ : P (cellAverageInt dx U) (i + 1) (cellRightEdge dx i) = U (cellRightEdge dx i) :=
    hP (i + 1) _ (rightEdge_mem_Icc_succ hdx i)
  have hL_pred : P (cellAverageInt dx U) (i - 1) (cellLeftEdge dx i) = U (cellLeftEdge dx i) :=
    hP (i - 1) _ (leftEdge_mem_Icc_pred hdx i)
  have hL_i : P (cellAverageInt dx U) i (cellLeftEdge dx i) = U (cellLeftEdge dx i) :=
    hP i _ (leftEdge_mem_Icc_self hdx i)
  have hRs : Ustar (cellAverageInt dx U) i (cellRightEdge dx i) = U (cellRightEdge dx i) :=
    hUstar i _ (rightEdge_mem_Icc_self hdx i)
  have hLs : Ustar (cellAverageInt dx U) i (cellLeftEdge dx i) = U (cellLeftEdge dx i) :=
    hUstar i _ (leftEdge_mem_Icc_self hdx i)
  have hint0 :
      (∫ x in cellLeftEdge dx i..cellRightEdge dx i,
          H' x • (S (P (cellAverageInt dx U) i x) - S (Ustar (cellAverageInt dx U) i x))) = 0 := by
    rw [← intervalIntegral.integral_zero (a := cellLeftEdge dx i) (b := cellRightEdge dx i)]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hle] at hx
    rw [hP i x hx, hUstar i x hx, sub_self, smul_zero]
  rw [semidiscreteBalancedFVRHS_def, hR_i, hR_succ, hL_pred, hL_i, hRs, hLs, hF, hF, hint0]
  simp

end ReconAndMethod

end WellBalancedDefinitions

/-! ### 4. Three-Step Castro–Parés Well-Balanced Reconstruction Operator -/

section WellBalancedReconstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Three-step Castro–Parés well-balanced reconstruction operator built from a cellwise stationary
reference selector `Ustar` and a standard fluctuation reconstruction `Q`:
$$P_i(x) = U_i^*(x) + Q_i\bigl(x; \{U_j - \overline{U_i^*}_j\}_j\bigr).$$ -/
noncomputable def wbReconstruct (dx : ℝ) (Ustar Q : (ℤ → E) → ℤ → ℝ → E)
    (Ubar : ℤ → E) (i : ℤ) (x : ℝ) : E :=
  Ustar Ubar i x + Q (fun j ↦ Ubar j - cellAverageInt dx (Ustar Ubar i) j) i x

theorem wbReconstruct_def (dx : ℝ) (Ustar Q : (ℤ → E) → ℤ → ℝ → E)
    (Ubar : ℤ → E) (i : ℤ) (x : ℝ) :
    wbReconstruct dx Ustar Q Ubar i x =
      Ustar Ubar i x + Q (fun j ↦ Ubar j - cellAverageInt dx (Ustar Ubar i) j) i x :=
  rfl

/-- Well-balancedness of `wbReconstruct` for `U`: if `dx ≥ 0`, `Q` vanishes on the zero sequence on
each cell, and `Ustar (cellAverageInt dx U) i` agrees with `U` on every cell
`[x_{j-1/2}, x_{j+1/2}]`, then `wbReconstruct dx Ustar Q` is well-balanced for `U`. -/
theorem wbReconstruct_wellBalanced {dx : ℝ} (hdx : 0 ≤ dx)
    (Ustar Q : (ℤ → E) → ℤ → ℝ → E) (U : ℝ → E)
    (hQ : ∀ i : ℤ, ∀ x ∈ Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i), Q 0 i x = 0)
    (hUstar : ∀ i j : ℤ, ∀ x ∈ Set.Icc (cellLeftEdge dx j) (cellRightEdge dx j),
      Ustar (cellAverageInt dx U) i x = U x) :
    IsWellBalancedReconFor dx (wbReconstruct dx Ustar Q) U := by
  intro i x hx
  have hle : ∀ j : ℤ, cellLeftEdge dx j ≤ cellRightEdge dx j := fun j ↦ by
    rw [← sub_nonneg, cellRightEdge_sub_cellLeftEdge]
    exact hdx
  have hfluct :
      (fun j ↦ cellAverageInt dx U j - cellAverageInt dx (Ustar (cellAverageInt dx U) i) j) =
        0 := by
    ext j
    have havg : cellAverageInt dx (Ustar (cellAverageInt dx U) i) j = cellAverageInt dx U j := by
      rw [cellAverageInt_def, cellAverageInt_def]
      congr 1
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le (hle j)] at hy
      exact hUstar i j y hy
    simp [havg]
  rw [wbReconstruct_def, hfluct, hQ i x hx, add_zero, hUstar i i x hx]

/-- Well-balancedness of `wbReconstruct` under Step-1 uniqueness of stationary solutions: if `U` is
a stationary solution, `Q` vanishes on the zero sequence, `Ustar` selects a stationary solution
matching the cell average on cell `i`, and stationary solutions sharing that cell average agree
globally with `U`, then `wbReconstruct dx Ustar Q` is well-balanced for `U`. -/
theorem wbReconstruct_wellBalanced_of_unique {N : ℕ}
    {dx : ℝ} {f S : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {H' : ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (Ustar Q : (ℤ → EuclideanSpace ℝ (Fin N)) → ℤ → ℝ → EuclideanSpace ℝ (Fin N))
    (U : ℝ → EuclideanSpace ℝ (Fin N))
    (hQ : ∀ i : ℤ, ∀ x ∈ Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i), Q 0 i x = 0)
    (hUstar_stat : ∀ i : ℤ, IsBalanceStationary f S H' Ω (Ustar (cellAverageInt dx U) i))
    (hUstar_avg : ∀ i : ℤ,
      cellAverageInt dx (Ustar (cellAverageInt dx U) i) i = cellAverageInt dx U i)
    (huniq : ∀ i : ℤ, ∀ V : ℝ → EuclideanSpace ℝ (Fin N),
      IsBalanceStationary f S H' Ω V →
        cellAverageInt dx V i = cellAverageInt dx U i → ∀ x : ℝ, V x = U x) :
    IsWellBalancedReconFor dx (wbReconstruct dx Ustar Q) U := by
  intro i x hx
  have hUstar_eq : ∀ y : ℝ, Ustar (cellAverageInt dx U) i y = U y :=
    huniq i (Ustar (cellAverageInt dx U) i) (hUstar_stat i) (hUstar_avg i)
  have hfun : Ustar (cellAverageInt dx U) i = U := funext hUstar_eq
  rw [wbReconstruct_def, hfun]
  have hfluct : (fun j ↦ cellAverageInt dx U j - cellAverageInt dx U j) = 0 := by
    ext j; simp
  rw [hfluct, hQ i x hx, add_zero]

/-- Conservation of `wbReconstruct`: if `dx ≠ 0`, `Ustar` satisfies the Step-1 cell-average
condition on cell `i`, `Q` is conservative on cell `i`, and both pieces are interval-integrable on
cell `i`, then `wbReconstruct dx Ustar Q Ubar i` has cell average `Ubar i`. -/
theorem wbReconstruct_conservative {dx : ℝ} (hdx : dx ≠ 0)
    (Ustar Q : (ℤ → E) → ℤ → ℝ → E) (Ubar : ℤ → E) (i : ℤ)
    (hUstar : cellAverageInt dx (Ustar Ubar i) i = Ubar i)
    (hQ : ∀ V : ℤ → E, cellAverageInt dx (Q V i) i = V i)
    (hUstar_int : IntervalIntegrable (Ustar Ubar i) MeasureTheory.volume
      (cellLeftEdge dx i) (cellRightEdge dx i))
    (hQ_int : IntervalIntegrable (Q (fun j ↦ Ubar j - cellAverageInt dx (Ustar Ubar i) j) i)
      MeasureTheory.volume (cellLeftEdge dx i) (cellRightEdge dx i)) :
    cellAverageInt dx (wbReconstruct dx Ustar Q Ubar i) i = Ubar i := by
  apply smul_right_injective E hdx
  dsimp only
  rw [dx_smul_cellAverageInt hdx]
  simp only [wbReconstruct_def]
  rw [intervalIntegral.integral_add hUstar_int hQ_int,
    ← dx_smul_cellAverageInt hdx (Ustar Ubar i) i,
    ← dx_smul_cellAverageInt hdx _ i, hQ, hUstar]
  simp

end WellBalancedReconstruction

/-! ### 5. Non-Vacuous Two-Dimensional Intended-Domain Witness -/

section Witness

/-- Continuous linear flux operator on `EuclideanSpace ℝ (Fin 2)` given by `(u₀, u₁) ↦ (2u₀, 3u₁)`.
-/
noncomputable def witnessFluxL : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (2 : ℝ) • (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 0 1) +
    (3 : ℝ) • (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 1 1)

/-- Concrete diagonal flux `f U = (2 U₀, 3 U₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def witnessFlux (U : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  witnessFluxL U

@[simp]
theorem witnessFlux_apply_zero (U : EuclideanSpace ℝ (Fin 2)) :
    witnessFlux U 0 = 2 * U 0 := by
  simp [witnessFlux, witnessFluxL]

@[simp]
theorem witnessFlux_apply_one (U : EuclideanSpace ℝ (Fin 2)) :
    witnessFlux U 1 = 3 * U 1 := by
  simp [witnessFlux, witnessFluxL]

/-- Concrete source `S U = (2 U₀, 6 U₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def witnessSource (U : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 2 * U 0 else 6 * U 1)

@[simp]
theorem witnessSource_apply_zero (U : EuclideanSpace ℝ (Fin 2)) :
    witnessSource U 0 = 2 * U 0 := rfl

@[simp]
theorem witnessSource_apply_one (U : EuclideanSpace ℝ (Fin 2)) :
    witnessSource U 1 = 6 * U 1 := rfl

/-- Constant topography slope `H'(x) = 1` for the witness balance law. -/
def witnessH' : ℝ → ℝ := fun _ ↦ 1

@[simp]
theorem witnessH'_apply (x : ℝ) : witnessH' x = 1 := rfl

/-- Explicit stationary balance-law trajectory `U(x) = (exp x, exp (2x))` for `(witnessFlux,
witnessSource, witnessH')`. -/
noncomputable def witnessStationary (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then Real.exp x else Real.exp (2 * x))

@[simp]
theorem witnessStationary_apply_zero (x : ℝ) :
    witnessStationary x 0 = Real.exp x := rfl

@[simp]
theorem witnessStationary_apply_one (x : ℝ) :
    witnessStationary x 1 = Real.exp (2 * x) := rfl

/-- The diagonal 2-component flux `witnessFlux` is non-resonant strictly hyperbolic on `Set.univ`
with eigenvalues `2` and `3`. -/
theorem witnessFlux_isNonResonantHyperbolicOn :
    IsNonResonantHyperbolicOn witnessFlux Set.univ := by
  intro U _
  let μ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 3
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i 1
  refine ⟨μ, v, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [μ]
  · intro i
    fin_cases i <;> norm_num [μ]
  · intro i
    have hvne : v i ≠ 0 := by
      intro h0
      have hcoord : v i i = 0 := by simp [h0]
      simp [v] at hcoord
    refine ⟨hvne, ?_⟩
    have hfderiv : fderiv ℝ witnessFlux U = witnessFluxL := witnessFluxL.hasFDerivAt.fderiv
    rw [hfderiv]
    ext k
    fin_cases i <;> fin_cases k <;> simp [v, μ, witnessFluxL]

private lemma hasDerivAt_euclidean_iff_coord {N : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin N)}
    {g' : EuclideanSpace ℝ (Fin N)} {x : ℝ} :
    HasDerivAt g g' x ↔ ∀ k : Fin N, HasDerivAt (fun y ↦ g y k) (g' k) x := by
  rw [hasDerivAt_iff_hasFDerivAt, ← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  refine forall_congr' fun k ↦ ?_
  have hlin :
      PiLp.proj 2 (fun _ : Fin N ↦ ℝ) k ∘L ContinuousLinearMap.toSpanSingleton ℝ g' =
        ContinuousLinearMap.toSpanSingleton ℝ (g' k) := by
    ext; simp
  rw [hasFDerivWithinAt_univ]
  change HasFDerivAt (fun x ↦ g x k)
    (PiLp.proj 2 (fun _ : Fin N ↦ ℝ) k ∘L ContinuousLinearMap.toSpanSingleton ℝ g') x ↔ _
  rw [hlin, ← hasDerivAt_iff_hasFDerivAt]

private lemma witness_stationary_ode_check {c0 c1 : ℝ} :
    IsBalanceStationary witnessFlux witnessSource witnessH' Set.univ
      (fun x ↦ WithLp.toLp 2 (fun k : Fin 2 ↦
        if k = 0 then c0 * Real.exp x else c1 * Real.exp (2 * x))) := by
  refine ⟨fun _ ↦ Set.mem_univ _, fun x ↦ ?_⟩
  rw [hasDerivAt_euclidean_iff_coord, Fin.forall_fin_two]
  constructor
  · have h0 : HasDerivAt (fun y : ℝ ↦ 2 * (c0 * Real.exp y)) (2 * (c0 * Real.exp x)) x :=
      (Real.hasDerivAt_exp x).const_mul c0 |>.const_mul 2
    simpa [witnessH'] using h0
  · have h2x : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have hexp2 : HasDerivAt (fun y : ℝ ↦ Real.exp (2 * y)) (Real.exp (2 * x) * 2) x :=
      (Real.hasDerivAt_exp (2 * x)).comp x h2x
    have h1 : HasDerivAt (fun y : ℝ ↦ 3 * (c1 * Real.exp (2 * y)))
        (1 * (6 * (c1 * Real.exp (2 * x)))) x :=
      ((hexp2.const_mul c1).const_mul 3).congr_deriv (by ring)
    simpa [witnessH'] using h1

/-- `witnessStationary` is a global stationary balance-law solution for `(witnessFlux,
witnessSource, witnessH')`. -/
theorem witnessStationary_isBalanceStationary :
    IsBalanceStationary witnessFlux witnessSource witnessH' Set.univ witnessStationary := by
  simpa [witnessStationary] using witness_stationary_ode_check (c0 := 1) (c1 := 1)

/-- Closed-form Step-1 stationary solution selector `U_i^*` on cell `i` matching the prescribed
cell average `Ubar i` for `dx > 0`. -/
noncomputable def witnessUstar (dx : ℝ) (Ubar : ℤ → EuclideanSpace ℝ (Fin 2)) (i : ℤ)
    (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun k : Fin 2 ↦
    if k = 0 then
      (dx * Ubar i 0 /
        (Real.exp (cellRightEdge dx i) - Real.exp (cellLeftEdge dx i))) * Real.exp x
    else
      (2 * dx * Ubar i 1 /
        (Real.exp (2 * cellRightEdge dx i) - Real.exp (2 * cellLeftEdge dx i))) *
          Real.exp (2 * x))

/-- For any cell averages `Ubar`, `witnessUstar dx Ubar i` is a global stationary solution of the
witness balance law. -/
theorem witnessUstar_isBalanceStationary (dx : ℝ)
    (Ubar : ℤ → EuclideanSpace ℝ (Fin 2)) (i : ℤ) :
    IsBalanceStationary witnessFlux witnessSource witnessH' Set.univ
      (witnessUstar dx Ubar i) := by
  simpa [witnessUstar] using witness_stationary_ode_check

private lemma integral_exp_two_mul (a b : ℝ) :
    ∫ x in a..b, Real.exp (2 * x) = (Real.exp (2 * b) - Real.exp (2 * a)) / 2 := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y : ℝ ↦ Real.exp (2 * y) / 2) (Real.exp (2 * x)) x := by
    intro x _
    have h2x : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have hexp2 : HasDerivAt (fun y : ℝ ↦ Real.exp (2 * y)) (Real.exp (2 * x) * 2) x :=
      (Real.hasDerivAt_exp (2 * x)).comp x h2x
    simpa using (hexp2.div_const (2 : ℝ)).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.exp (2 * x)) MeasureTheory.volume a b :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma intervalIntegrable_expPair (c0 c1 a b : ℝ) :
    IntervalIntegrable
      (fun x ↦ WithLp.toLp 2 (fun k : Fin 2 ↦
        if k = 0 then c0 * Real.exp x else c1 * Real.exp (2 * x)))
      MeasureTheory.volume a b := by
  refine Continuous.intervalIntegrable ?_ a b
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun k ↦ ?_)
  fin_cases k
  · exact continuous_const.mul Real.continuous_exp
  · exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))

private lemma cellAverageInt_euclidean_coord {N : ℕ} (dx : ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hu : ∀ a b : ℝ, IntervalIntegrable u MeasureTheory.volume a b)
    (j : ℤ) (k : Fin N) :
    cellAverageInt dx u j k = dx⁻¹ * ∫ x in cellLeftEdge dx j..cellRightEdge dx j, u x k := by
  rw [cellAverageInt_def]
  change (dx⁻¹ • ∫ x in cellLeftEdge dx j..cellRightEdge dx j, u x) k = _
  rw [PiLp.smul_apply, smul_eq_mul]
  congr 1
  exact ((EuclideanSpace.proj k).intervalIntegral_comp_comm
    (hu (cellLeftEdge dx j) (cellRightEdge dx j))).symm

/-- For `dx > 0`, `witnessUstar dx Ubar i` satisfies the Step-1 cell-average condition: its cell
average on cell `i` equals `Ubar i`. -/
theorem witnessUstar_cellAverageInt {dx : ℝ} (hdx : 0 < dx)
    (Ubar : ℤ → EuclideanSpace ℝ (Fin 2)) (i : ℤ) :
    cellAverageInt dx (witnessUstar dx Ubar i) i = Ubar i := by
  have hlt : cellLeftEdge dx i < cellRightEdge dx i := cellLeftEdge_lt_cellRightEdge hdx i
  have h2lt : 2 * cellLeftEdge dx i < 2 * cellRightEdge dx i := by linarith
  have hd0 : Real.exp (cellRightEdge dx i) - Real.exp (cellLeftEdge dx i) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_exp.mpr hlt).ne'
  have hd1 : Real.exp (2 * cellRightEdge dx i) - Real.exp (2 * cellLeftEdge dx i) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_exp.mpr h2lt).ne'
  have hint : ∀ a b : ℝ,
      IntervalIntegrable (witnessUstar dx Ubar i) MeasureTheory.volume a b := fun a b ↦
    intervalIntegrable_expPair _ _ a b
  refine PiLp.ext fun k ↦ ?_
  rw [cellAverageInt_euclidean_coord dx hint i k]
  revert k
  rw [Fin.forall_fin_two]
  constructor
  · simp only [witnessUstar, ↓reduceIte, intervalIntegral.integral_const_mul, integral_exp]
    field_simp [hdx.ne', hd0]
  · simp only [witnessUstar, one_ne_zero, ↓reduceIte,
      intervalIntegral.integral_const_mul, integral_exp_two_mul]
    field_simp [hdx.ne', hd1]

/-- Evaluating `witnessUstar dx` on the cell averages of `witnessStationary` recovers
`witnessStationary` identically on `ℝ` for every `dx > 0`. -/
theorem witnessUstar_eq_witnessStationary {dx : ℝ} (hdx : 0 < dx) (i : ℤ) (x : ℝ) :
    witnessUstar dx (cellAverageInt dx witnessStationary) i x = witnessStationary x := by
  have hlt : cellLeftEdge dx i < cellRightEdge dx i := cellLeftEdge_lt_cellRightEdge hdx i
  have h2lt : 2 * cellLeftEdge dx i < 2 * cellRightEdge dx i := by linarith
  have hd0 : Real.exp (cellRightEdge dx i) - Real.exp (cellLeftEdge dx i) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_exp.mpr hlt).ne'
  have hd1 : Real.exp (2 * cellRightEdge dx i) - Real.exp (2 * cellLeftEdge dx i) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_exp.mpr h2lt).ne'
  have hws_eq : witnessStationary = fun y ↦ WithLp.toLp 2 (fun k : Fin 2 ↦
      if k = 0 then 1 * Real.exp y else 1 * Real.exp (2 * y)) := by
    ext y k; fin_cases k <;> simp
  have hint : ∀ a b : ℝ, IntervalIntegrable witnessStationary MeasureTheory.volume a b :=
    fun a b ↦ by
      rw [hws_eq]
      exact intervalIntegrable_expPair 1 1 a b
  refine PiLp.ext fun k ↦ ?_
  revert k
  rw [Fin.forall_fin_two]
  constructor
  · have hc0 : cellAverageInt dx witnessStationary i 0 =
        dx⁻¹ * (Real.exp (cellRightEdge dx i) - Real.exp (cellLeftEdge dx i)) := by
      rw [cellAverageInt_euclidean_coord dx hint i 0]
      simp only [witnessStationary_apply_zero, integral_exp]
    simp only [witnessUstar, witnessStationary, ↓reduceIte, hc0]
    field_simp [hdx.ne', hd0]
  · have hc1 : cellAverageInt dx witnessStationary i 1 =
        dx⁻¹ * ((Real.exp (2 * cellRightEdge dx i) - Real.exp (2 * cellLeftEdge dx i)) / 2) := by
      rw [cellAverageInt_euclidean_coord dx hint i 1]
      simp only [witnessStationary_apply_one, integral_exp_two_mul]
    simp only [witnessUstar, witnessStationary, one_ne_zero, ↓reduceIte, hc1]
    field_simp [hdx.ne', hd1]

/-- Exact conservation of the 3-step reconstruction `wbReconstruct` paired with `witnessUstar` and
piecewise-constant fluctuation reconstruction `fun V i _ ↦ V i`. -/
theorem witnessRecon_conservative {dx : ℝ} (hdx : 0 < dx)
    (Ubar : ℤ → EuclideanSpace ℝ (Fin 2)) (i : ℤ) :
    cellAverageInt dx
      (wbReconstruct dx (witnessUstar dx) (fun V j _ ↦ V j) Ubar i) i = Ubar i := by
  refine wbReconstruct_conservative hdx.ne' (witnessUstar dx) (fun V j _ ↦ V j) Ubar i
    (witnessUstar_cellAverageInt hdx Ubar i)
    (fun V ↦ cellAverageInt_const hdx.ne' (V i) i) ?_ ?_
  · exact intervalIntegrable_expPair _ _ _ _
  · exact continuous_const.intervalIntegrable _ _

/-- Exact well-balancedness of the 3-step reconstruction `wbReconstruct` for `witnessStationary`.
-/
theorem witnessRecon_isWellBalanced {dx : ℝ} (hdx : 0 < dx) :
    IsWellBalancedReconFor dx
      (wbReconstruct dx (witnessUstar dx) (fun V j _ ↦ V j)) witnessStationary :=
  wbReconstruct_wellBalanced hdx.le (witnessUstar dx) (fun V j _ ↦ V j) witnessStationary
    (fun _ _ _ ↦ rfl) (fun i _ _ _ ↦ witnessUstar_eq_witnessStationary hdx i _)

/-- Exact vanishing of the semidiscrete finite-volume RHS `semidiscreteFVRHS` on the stationary
state `witnessStationary` with global Lax–Friedrichs numerical flux and the 3-step reconstruction.
-/
theorem witnessSemidiscrete_isWellBalanced {dx : ℝ} (hdx : 0 < dx) (L : ℝ) :
    IsWellBalancedSemidiscreteFor dx witnessSource witnessH' (laxFriedrichsFlux witnessFlux L)
      (wbReconstruct dx (witnessUstar dx) (fun V j _ ↦ V j)) witnessStationary := by
  refine isWellBalancedSemidiscreteFor_of_isBalanceStationary hdx
    (isConsistentNumFlux_laxFriedrichsFlux witnessFlux L)
    witnessStationary_isBalanceStationary ?_ (witnessRecon_isWellBalanced hdx)
  intro i
  simpa [witnessH', witnessSource, witnessStationary] using
    intervalIntegrable_expPair 2 6 (cellLeftEdge dx i) (cellRightEdge dx i)

/-- Exact vanishing of the flux-balanced semidiscrete scheme `semidiscreteBalancedFVRHS` on
`witnessStationary`. -/
theorem witnessSemidiscreteBalanced_isWellBalanced {dx : ℝ} (hdx : 0 < dx) (L : ℝ) :
    IsWellBalancedSemidiscreteBalancedFor dx witnessFlux witnessSource witnessH'
      (laxFriedrichsFlux witnessFlux L)
      (wbReconstruct dx (witnessUstar dx) (fun V j _ ↦ V j))
      (witnessUstar dx) witnessStationary :=
  isWellBalancedSemidiscreteBalancedFor_of_recon hdx
    (isConsistentNumFlux_laxFriedrichsFlux witnessFlux L)
    (witnessRecon_isWellBalanced hdx)
    (fun i _ _ ↦ witnessUstar_eq_witnessStationary hdx i _)

end Witness

end Papers.arxiv_2505_02047

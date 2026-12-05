module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thomas Le Corre, Adrien Séguret, Ana Bušić, "Mean Field Control of Thermostatically Controlled
Loads as Piecewise Deterministic Markov Processes", arXiv:2511.01500 (2025-11-03),
https://arxiv.org/abs/2511.01500. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2511_01500.CostFunctionals
public import Papers.arxiv_2511_01500.HJBDuality

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Constrained Formulation (`\eqref{e:minJv}`), Lagrangian (`\eqref{e:WL1L2}`), and Verification

Formalization of the constrained primal equivalence, Lagrangian weak duality, and smooth HJB
trajectory verification in Section III.D (`\label{s:Prob}`, lines 251–312) of
`main.tex` (with standard Lean axioms):

1. **Constrained formulation (`\eqref{e:minJv}`) & equivalence with (`\eqref{e:minJ}`)**:
   `MeanFieldPDMP.constrainedMeanFieldCost`,
   `MeanFieldPDMP.constrainedMeanFieldCost_eq_meanFieldCost`, and
   `MeanFieldPDMP.constrainedMeanFieldCost_eq_meanFieldCost_of_ae`.
2. **Lagrangian (`\eqref{e:WL1L2}`) & weak duality**: `MeanFieldPDMP.trajDualCost`,
   `MeanFieldPDMP.trajDualCost_eq_integral`, `MeanFieldPDMP.meanFieldLagrangian`,
   `MeanFieldPDMP.meanFieldLagrangian_eq_constrainedMeanFieldCost_of_eq`,
   `MeanFieldPDMP.meanFieldLagrangian_eq_meanFieldCost_of_eq`, and
   `MeanFieldPDMP.weak_duality_lagrangian_le_meanFieldCost`.
3. **Smooth HJB trajectory verification**: `MeanFieldPDMP.IsSmoothHJBVerifier`,
   `MeanFieldPDMP.expectHJBInit`, `MeanFieldPDMP.trajDualCost_sub_expectHJBInit_ge_quad_gap`,
   `MeanFieldPDMP.trajDualCost_ge_expectHJBInit`, and
   `MeanFieldPDMP.trajDualCost_eq_expectHJBInit_of_dualOptControl`.

## Source correspondence

- `main.tex`, Section III.D (`\label{s:Prob}`, lines 251–312):
  constrained problem `\eqref{e:minJv}`, Lagrangian `\eqref{e:WL1L2}`, and HJB optimality
  characterization `\eqref{e:alpha}`–`\eqref{e:PhiInt}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2511_01500.MeanFieldPDMP

/-! ### 1. Constrained Problem (`\eqref{e:minJv}`) and Equivalence with (`\eqref{e:minJ}`) -/

section ConstrainedProblem

/-- Constrained mean-field cost functional `\bar{J}(α, v) = F(v) + 𝒥_indiv(α, m)`
(`main.tex`, Section III.D, `\eqref{e:minJv}`). -/
def constrainedMeanFieldCost {I : Type*} [Fintype I] [DecidableEq I]
    (T : ℝ) (f : ℝ → ℝ → ℝ) (l : ℝ → ℝ) (c : ℝ → I → ℝ → ℝ) (g : I → ℝ → ℝ)
    (α : ControlMap I T) (v : L2Interval T) (m : FlowLawPath I T) : ℝ :=
  aggCost T f v + indivLawCost T l c g α m

/-- Defining formula for `constrainedMeanFieldCost`. -/
theorem constrainedMeanFieldCost_def {I : Type*} [Fintype I] [DecidableEq I]
    (T : ℝ) (f : ℝ → ℝ → ℝ) (l : ℝ → ℝ) (c : ℝ → I → ℝ → ℝ) (g : I → ℝ → ℝ)
    (α : ControlMap I T) (v : L2Interval T) (m : FlowLawPath I T) :
    constrainedMeanFieldCost T f l c g α v m =
      aggCost T f v + indivLawCost T l c g α m := by rfl

/-- Evaluation lemma for `constrainedMeanFieldCost`. -/
@[simp, grind =]
theorem constrainedMeanFieldCost_apply {I : Type*} [Fintype I] [DecidableEq I]
    (T : ℝ) (f : ℝ → ℝ → ℝ) (l : ℝ → ℝ) (c : ℝ → I → ℝ → ℝ) (g : I → ℝ → ℝ)
    (α : ControlMap I T) (v : L2Interval T) (m : FlowLawPath I T) :
    constrainedMeanFieldCost T f l c g α v m =
      aggCost T f v + indivLawCost T l c g α m := by rfl

/-- Equivalence between `\bar{J}(α, v)` (`\eqref{e:minJv}`) and `J(α)` (`\eqref{e:J}`) when
`v = aggConsumptionProfile T p m` in `L²([0, T])`. -/
theorem constrainedMeanFieldCost_eq_meanFieldCost {I : Type*} [Fintype I] [DecidableEq I]
    (T : ℝ) (f : ℝ → ℝ → ℝ) (p : ℝ → I → ℝ → ℝ) (l : ℝ → ℝ)
    (c : ℝ → I → ℝ → ℝ) (g : I → ℝ → ℝ) (α : ControlMap I T)
    {v : L2Interval T} {m : FlowLawPath I T}
    (hv : v = aggConsumptionProfile T p m) :
    constrainedMeanFieldCost T f l c g α v m = meanFieldCost T f p l c g α m := by
  rw [hv, constrainedMeanFieldCost_apply, meanFieldCost_def]

/-- Equivalence between `\bar{J}(α, v)` (`\eqref{e:minJv}`) and `J(α)` (`\eqref{e:J}`) under the
almost-everywhere constraint `𝔼[p(t, X_t)] - v(t) = 0` on `[0, T]`. -/
theorem constrainedMeanFieldCost_eq_meanFieldCost_of_ae {I : Type*} [Fintype I] [DecidableEq I]
    {T C_p : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ → ℝ) {p : ℝ → I → ℝ → ℝ}
    (hp_cont : ∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2))
    (hp_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C_p)
    (l : ℝ → ℝ) (c : ℝ → I → ℝ → ℝ) (g : I → ℝ → ℝ) (α : ControlMap I T)
    {v : L2Interval T} {m : FlowLawPath I T}
    (hv : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)),
      v t = aggConsumptionRaw T p m t) :
    constrainedMeanFieldCost T f l c g α v m = meanFieldCost T f p l c g α m := by
  have heq : v = aggConsumptionProfile T p m := by
    ext1
    filter_upwards [hv, aggConsumptionProfile_ae_eq hT hp_cont hp_bdd m] with t ht1 ht2
    rw [ht1, ht2, aggConsumptionRaw_def, dite_eq_left hT]
  exact constrainedMeanFieldCost_eq_meanFieldCost T f p l c g α heq

end ConstrainedProblem

/-! ### 2. Lagrangian (`\eqref{e:WL1L2}`) and Weak Duality -/

section Lagrangian

/-- Individual trajectory dual objective
`𝒥_indiv(α, m) + ⟪aggConsumptionProfile T p m, λ⟫_{L²([0, T])}` appearing in `\eqref{e:WL1L2}` and
`\eqref{e:alpha}`. -/
def trajDualCost {I : Type*} [Fintype I] [DecidableEq I]
    (T : ℝ) (p : ℝ → I → ℝ → ℝ) (l : ℝ → ℝ) (c : ℝ → I → ℝ → ℝ) (g : I → ℝ → ℝ)
    (α : ControlMap I T) (m : FlowLawPath I T) (lam : L2Interval T) : ℝ :=
  indivLawCost T l c g α m + inner ℝ (aggConsumptionProfile T p m) lam

/-- Defining formula for `trajDualCost`. -/
theorem trajDualCost_def {I : Type*} [Fintype I] [DecidableEq I]
    (T : ℝ) (p : ℝ → I → ℝ → ℝ) (l : ℝ → ℝ) (c : ℝ → I → ℝ → ℝ) (g : I → ℝ → ℝ)
    (α : ControlMap I T) (m : FlowLawPath I T) (lam : L2Interval T) :
    trajDualCost T p l c g α m lam =
      indivLawCost T l c g α m + inner ℝ (aggConsumptionProfile T p m) lam := by rfl

/-- Evaluation lemma for `trajDualCost`. -/
@[simp, grind =]
theorem trajDualCost_apply {I : Type*} [Fintype I] [DecidableEq I]
    (T : ℝ) (p : ℝ → I → ℝ → ℝ) (l : ℝ → ℝ) (c : ℝ → I → ℝ → ℝ) (g : I → ℝ → ℝ)
    (α : ControlMap I T) (m : FlowLawPath I T) (lam : L2Interval T) :
    trajDualCost T p l c g α m lam =
      indivLawCost T l c g α m + inner ℝ (aggConsumptionProfile T p m) lam := by rfl

/-- Integral representation of the inner product term in `trajDualCost` on `[0, T]`. -/
theorem trajDualCost_eq_integral {I : Type*} [Fintype I] [DecidableEq I]
    {T C_p : ℝ} (hT : 0 ≤ T) {p : ℝ → I → ℝ → ℝ}
    (hp_cont : ∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2))
    (hp_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C_p)
    (l : ℝ → ℝ) (c : ℝ → I → ℝ → ℝ) (g : I → ℝ → ℝ)
    (α : ControlMap I T) (m : FlowLawPath I T) (lam : L2Interval T) :
    trajDualCost T p l c g α m lam =
      indivLawCost T l c g α m +
        ∫ t in Set.Icc (0 : ℝ) T, aggConsumptionRaw T p m t * lam t := by
  rw [trajDualCost_apply, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [aggConsumptionProfile_ae_eq hT hp_cont hp_bdd m] with t ht
  rw [ht, Real.inner_apply, aggConsumptionRaw_def, dite_eq_left hT, mul_comm]

/-- Mean-field Lagrangian (`\eqref{e:WL1L2}`):
`ℒ(α, v, λ) = trajDualCost(α, m, λ) + (F(v) - ⟪v, λ⟫_{L²([0, T])})`. -/
def meanFieldLagrangian {I : Type*} [Fintype I] [DecidableEq I]
    (T : ℝ) (f : ℝ → ℝ → ℝ) (p : ℝ → I → ℝ → ℝ) (l : ℝ → ℝ)
    (c : ℝ → I → ℝ → ℝ) (g : I → ℝ → ℝ) (α : ControlMap I T)
    (v : L2Interval T) (m : FlowLawPath I T) (lam : L2Interval T) : ℝ :=
  trajDualCost T p l c g α m lam + (aggCost T f v - inner ℝ v lam)

/-- Defining formula for `meanFieldLagrangian`. -/
theorem meanFieldLagrangian_def {I : Type*} [Fintype I] [DecidableEq I]
    (T : ℝ) (f : ℝ → ℝ → ℝ) (p : ℝ → I → ℝ → ℝ) (l : ℝ → ℝ)
    (c : ℝ → I → ℝ → ℝ) (g : I → ℝ → ℝ) (α : ControlMap I T)
    (v : L2Interval T) (m : FlowLawPath I T) (lam : L2Interval T) :
    meanFieldLagrangian T f p l c g α v m lam =
      trajDualCost T p l c g α m lam + (aggCost T f v - inner ℝ v lam) := by rfl

/-- Evaluation lemma for `meanFieldLagrangian`. -/
@[simp, grind =]
theorem meanFieldLagrangian_apply {I : Type*} [Fintype I] [DecidableEq I]
    (T : ℝ) (f : ℝ → ℝ → ℝ) (p : ℝ → I → ℝ → ℝ) (l : ℝ → ℝ)
    (c : ℝ → I → ℝ → ℝ) (g : I → ℝ → ℝ) (α : ControlMap I T)
    (v : L2Interval T) (m : FlowLawPath I T) (lam : L2Interval T) :
    meanFieldLagrangian T f p l c g α v m lam =
      trajDualCost T p l c g α m lam + (aggCost T f v - inner ℝ v lam) := by rfl

/-- On the constraint manifold `v = aggConsumptionProfile T p m`, `meanFieldLagrangian` coincides
with `constrainedMeanFieldCost`. -/
theorem meanFieldLagrangian_eq_constrainedMeanFieldCost_of_eq
    {I : Type*} [Fintype I] [DecidableEq I]
    (T : ℝ) (f : ℝ → ℝ → ℝ) (p : ℝ → I → ℝ → ℝ) (l : ℝ → ℝ)
    (c : ℝ → I → ℝ → ℝ) (g : I → ℝ → ℝ) (α : ControlMap I T)
    {v : L2Interval T} {m : FlowLawPath I T} (hv : v = aggConsumptionProfile T p m)
    (lam : L2Interval T) :
    meanFieldLagrangian T f p l c g α v m lam =
      constrainedMeanFieldCost T f l c g α v m := by
  rw [hv, meanFieldLagrangian_apply, trajDualCost_apply, constrainedMeanFieldCost_apply]
  ring

/-- On the constraint manifold `v = aggConsumptionProfile T p m`, `meanFieldLagrangian` equals
`meanFieldCost`. -/
theorem meanFieldLagrangian_eq_meanFieldCost_of_eq {I : Type*} [Fintype I] [DecidableEq I]
    (T : ℝ) (f : ℝ → ℝ → ℝ) (p : ℝ → I → ℝ → ℝ) (l : ℝ → ℝ)
    (c : ℝ → I → ℝ → ℝ) (g : I → ℝ → ℝ) (α : ControlMap I T)
    {v : L2Interval T} {m : FlowLawPath I T} (hv : v = aggConsumptionProfile T p m)
    (lam : L2Interval T) :
    meanFieldLagrangian T f p l c g α v m lam = meanFieldCost T f p l c g α m := by
  rw [meanFieldLagrangian_eq_constrainedMeanFieldCost_of_eq T f p l c g α hv lam,
    constrainedMeanFieldCost_eq_meanFieldCost T f p l c g α hv]

/-- Weak duality inequality: evaluating the Lagrangian at the dual-optimal consumption
`v[λ] = dualOptConsumption T f lam` lower-bounds `meanFieldCost`. -/
theorem weak_duality_lagrangian_le_meanFieldCost {I : Type*} [Fintype I] [DecidableEq I]
    {T μ_f L_f : ℝ} {f : ℝ → ℝ → ℝ} (hf : IsCouplingCost T μ_f L_f f)
    (p : ℝ → I → ℝ → ℝ) (l : ℝ → ℝ) (c : ℝ → I → ℝ → ℝ) (g : I → ℝ → ℝ)
    (α : ControlMap I T) (m : FlowLawPath I T) (lam : L2Interval T) :
    meanFieldLagrangian T f p l c g α (dualOptConsumption T f lam) m lam ≤
      meanFieldCost T f p l c g α m := by
  have hmin : aggCost T f (dualOptConsumption T f lam) - inner ℝ (dualOptConsumption T f lam) lam ≤
      aggCost T f (aggConsumptionProfile T p m) - inner ℝ (aggConsumptionProfile T p m) lam :=
    isMinOn_aggCost_sub_inner_dualOptConsumption hf lam
      (Set.mem_univ (aggConsumptionProfile T p m))
  rw [← meanFieldLagrangian_eq_meanFieldCost_of_eq T f p l c g α rfl lam,
    meanFieldLagrangian_apply, meanFieldLagrangian_apply]
  linarith

end Lagrangian

/-! ### 3. Smooth HJB Trajectory Verification and Attainment at `dualOptControl` -/

section TrajectoryVerification

/-- Smooth HJB PDE verification predicate for a test function `ψ : ℝ → I → ℝ → ℝ` at multiplier
`lam : L2Interval T`: `ψ` is `C¹` in space-time, agrees with `hjbValueFn h lam` on
`[0, T] × I × [θ₀, θ₁]`, and solves the HJB PDE almost everywhere on `(0, T)`. -/
def IsSmoothHJBVerifier {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    (lam : L2Interval T) (ψ : ℝ → I → ℝ → ℝ) : Prop :=
  IsSmoothSpaceTimeTest T ψ ∧
  (∀ (t : ℝ) (ht : t ∈ Set.Icc 0 T) (k : I) (θ : ℝ) (hθ : θ ∈ Set.Icc θ₀ θ₁),
    ψ t k θ = hjbValueFn h lam (hjbStatePt ht k hθ)) ∧
  (∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
    ∀ (i : I) (θ : ℝ), θ ∈ Set.Icc θ₀ θ₁ →
      deriv (fun r ↦ ψ r i θ) t + b t i θ * deriv (fun x ↦ ψ t i x) θ +
        (c t i θ + p t i θ * lam t +
          ∑ j ∈ Finset.univ.erase i,
            (-jumpHamiltonian l (ψ t i θ - ψ t j θ) -
              αHat (Set.projIcc 0 T h.nonneg_T t, θ) i j * (ψ t i θ - ψ t j θ))) = 0)

/-- Defining equivalence for `IsSmoothHJBVerifier`. -/
theorem isSmoothHJBVerifier_def {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    (lam : L2Interval T) (ψ : ℝ → I → ℝ → ℝ) :
    IsSmoothHJBVerifier h lam ψ ↔
      IsSmoothSpaceTimeTest T ψ ∧
      (∀ (t : ℝ) (ht : t ∈ Set.Icc 0 T) (k : I) (θ : ℝ) (hθ : θ ∈ Set.Icc θ₀ θ₁),
        ψ t k θ = hjbValueFn h lam (hjbStatePt ht k hθ)) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
        ∀ (i : I) (θ : ℝ), θ ∈ Set.Icc θ₀ θ₁ →
          deriv (fun r ↦ ψ r i θ) t + b t i θ * deriv (fun x ↦ ψ t i x) θ +
            (c t i θ + p t i θ * lam t +
              ∑ j ∈ Finset.univ.erase i,
                (-jumpHamiltonian l (ψ t i θ - ψ t j θ) -
                  αHat (Set.projIcc 0 T h.nonneg_T t, θ) i j * (ψ t i θ - ψ t j θ))) = 0) :=
  Iff.rfl

/-- Simp characterization of `IsSmoothHJBVerifier`. -/
@[simp, grind =]
theorem isSmoothHJBVerifier_iff {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    (lam : L2Interval T) (ψ : ℝ → I → ℝ → ℝ) :
    IsSmoothHJBVerifier h lam ψ ↔
      IsSmoothSpaceTimeTest T ψ ∧
      (∀ (t : ℝ) (ht : t ∈ Set.Icc 0 T) (k : I) (θ : ℝ) (hθ : θ ∈ Set.Icc θ₀ θ₁),
        ψ t k θ = hjbValueFn h lam (hjbStatePt ht k hθ)) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
        ∀ (i : I) (θ : ℝ), θ ∈ Set.Icc θ₀ θ₁ →
          deriv (fun r ↦ ψ r i θ) t + b t i θ * deriv (fun x ↦ ψ t i x) θ +
            (c t i θ + p t i θ * lam t +
              ∑ j ∈ Finset.univ.erase i,
                (-jumpHamiltonian l (ψ t i θ - ψ t j θ) -
                  αHat (Set.projIcc 0 T h.nonneg_T t, θ) i j * (ψ t i θ - ψ t j θ))) = 0) :=
  Iff.rfl

/-- Initial expected HJB value `𝔼_{m₀}[φ[λ](0, X₀)]`. -/
def expectHJBInit {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    (m₀ : WassersteinState I) (lam : L2Interval T) : ℝ :=
  ∫ x, extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam) 0
      ((equivDiscreteIdx I).symm x.1) x.2
    ∂((m₀ : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
      MeasureTheory.Measure (DiscreteIdx I × ℝ))

/-- Defining formula for `expectHJBInit`. -/
theorem expectHJBInit_def {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    (m₀ : WassersteinState I) (lam : L2Interval T) :
    expectHJBInit h m₀ lam =
      ∫ x, extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam) 0
          ((equivDiscreteIdx I).symm x.1) x.2
        ∂((m₀ : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ)) := by rfl

/-- Evaluation lemma for `expectHJBInit`. -/
@[simp, grind =]
theorem expectHJBInit_apply {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    (m₀ : WassersteinState I) (lam : L2Interval T) :
    expectHJBInit h m₀ lam =
      ∫ x, extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam) 0
          ((equivDiscreteIdx I).symm x.1) x.2
        ∂((m₀ : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ)) := by rfl

private lemma continuous_discrete_prod_local {I : Type*} {F : DiscreteIdx I → ℝ → ℝ}
    (hF : ∀ d : DiscreteIdx I, Continuous (F d)) :
    Continuous (fun x : DiscreteIdx I × ℝ ↦ F x.1 x.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨d, θ⟩
  have hnhds : ({d} ×ˢ (Set.univ : Set ℝ)) ∈ 𝓝 (d, θ) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod ((isOpen_discrete _).mem_nhds rfl) Filter.univ_mem
  have hres : ContinuousOn (fun z : DiscreteIdx I × ℝ ↦ F z.1 z.2)
      ({d} ×ˢ (Set.univ : Set ℝ)) := by
    refine ((hF d).comp continuous_snd).continuousOn.congr fun z hz ↦ ?_
    have hd : z.1 = d := hz.1
    simp [hd]
  exact hres.continuousAt hnhds

private lemma integrable_of_continuousOn_Icc_supp {I : Type*} {θ₀ θ₁ M : ℝ} (hθ : θ₀ ≤ θ₁)
    {μ : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)}
    {F : DiscreteIdx I × ℝ → ℝ}
    (hF_cont : ∀ d : DiscreteIdx I, ContinuousOn (fun θ ↦ F (d, θ)) (Set.Icc θ₀ θ₁))
    (hF_bdd : ∀ d : DiscreteIdx I, ∀ θ ∈ Set.Icc θ₀ θ₁, |F (d, θ)| ≤ M)
    (hsupp : ∀ᵐ x ∂(μ : MeasureTheory.Measure (DiscreteIdx I × ℝ)), x.2 ∈ Set.Icc θ₀ θ₁) :
    Integrable F (μ : MeasureTheory.Measure (DiscreteIdx I × ℝ)) := by
  let F_clamp : DiscreteIdx I × ℝ → ℝ := fun x ↦ F (x.1, (Set.projIcc θ₀ θ₁ hθ x.2 : ℝ))
  have hproj_cont : Continuous (fun θ : ℝ ↦ (Set.projIcc θ₀ θ₁ hθ θ : ℝ)) :=
    continuous_subtype_val.comp (continuous_projIcc (a := θ₀) (b := θ₁) (h := hθ))
  have hcont : Continuous F_clamp :=
    continuous_discrete_prod_local
      (F := fun d θ ↦ F (d, (Set.projIcc θ₀ θ₁ hθ θ : ℝ))) fun d ↦
      (hF_cont d).comp_continuous hproj_cont fun θ ↦ (Set.projIcc θ₀ θ₁ hθ θ).2
  have hint_clamp : Integrable F_clamp (μ : MeasureTheory.Measure (DiscreteIdx I × ℝ)) :=
    Integrable.of_bound hcont.aestronglyMeasurable M
      (Eventually.of_forall fun x ↦ by
        simpa only [Real.norm_eq_abs] using hF_bdd x.1 _ (Set.projIcc θ₀ θ₁ hθ x.2).2)
  refine hint_clamp.congr ?_
  filter_upwards [hsupp] with x hx
  have hproj : Set.projIcc θ₀ θ₁ hθ x.2 = ⟨x.2, hx⟩ := Set.projIcc_of_mem hθ hx
  simp only [F_clamp, hproj]

private lemma continuousOn_integral_flowLawPath {I : Type*} [Finite I] [DecidableEq I]
    {T θ₀ θ₁ M : ℝ} (hT : 0 ≤ T) (hθ : θ₀ ≤ θ₁)
    {F : ℝ → DiscreteIdx I × ℝ → ℝ}
    (hF_cont : ∀ d : DiscreteIdx I,
      ContinuousOn (fun q : ℝ × ℝ ↦ F q.1 (d, q.2)) (Set.Icc 0 T ×ˢ Set.Icc θ₀ θ₁))
    (hF_bdd : ∀ t ∈ Set.Icc 0 T, ∀ d : DiscreteIdx I, ∀ θ ∈ Set.Icc θ₀ θ₁,
      |F t (d, θ)| ≤ M)
    {m : FlowLawPath I T}
    (hm_supp : ∀ t : Set.Icc (0 : ℝ) T,
      ∀ᵐ x ∂((m t : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
        MeasureTheory.Measure (DiscreteIdx I × ℝ)), x.2 ∈ Set.Icc θ₀ θ₁) :
    ContinuousOn (fun t ↦ ∫ x, F t x
      ∂((m (Set.projIcc 0 T hT t) :
        MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
        MeasureTheory.Measure (DiscreteIdx I × ℝ))) (Set.Icc 0 T) := by
  have : Finite (DiscreteIdx I) := inferInstanceAs (Finite I)
  have hproj_cont : Continuous (fun θ : ℝ ↦ (Set.projIcc θ₀ θ₁ hθ θ : ℝ)) :=
    continuous_subtype_val.comp (continuous_projIcc (a := θ₀) (b := θ₁) (h := hθ))
  let G : ℝ → BoundedContinuousFunction (DiscreteIdx I × ℝ) ℝ := fun t ↦
    { toFun := fun x ↦ F (Set.projIcc 0 T hT t : ℝ) (x.1, (Set.projIcc θ₀ θ₁ hθ x.2 : ℝ))
      continuous_toFun := continuous_discrete_prod_local
        (F := fun d θ ↦ F (Set.projIcc 0 T hT t : ℝ) (d, (Set.projIcc θ₀ θ₁ hθ θ : ℝ)))
        fun d ↦ (hF_cont d).comp_continuous
          ((continuous_const (y := (Set.projIcc 0 T hT t : ℝ))).prodMk hproj_cont)
          fun θ ↦ ⟨(Set.projIcc 0 T hT t).2, (Set.projIcc θ₀ θ₁ hθ θ).2⟩
      map_bounded' := ⟨2 * M, fun x y ↦ by
        rw [Real.dist_eq]
        have h1 := hF_bdd _ (Set.projIcc 0 T hT t).2 x.1 _ (Set.projIcc θ₀ θ₁ hθ x.2).2
        have h2 := hF_bdd _ (Set.projIcc 0 T hT t).2 y.1 _ (Set.projIcc θ₀ θ₁ hθ y.2).2
        have htri := abs_sub_le (F (Set.projIcc 0 T hT t) (x.1, Set.projIcc θ₀ θ₁ hθ x.2)) 0
          (F (Set.projIcc 0 T hT t) (y.1, Set.projIcc θ₀ θ₁ hθ y.2))
        simp only [sub_zero, zero_sub, abs_neg] at htri
        linarith⟩ }
  let Φ : (Set.Icc (0 : ℝ) T × DiscreteIdx I × Set.Icc θ₀ θ₁) → ℝ := fun q ↦
    F q.1 (q.2.1, q.2.2)
  have hΦ_cont : Continuous Φ := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t, d, θ⟩
    have hnhds : Set.univ ×ˢ ({d} ×ˢ (Set.univ : Set (Set.Icc θ₀ θ₁))) ∈ 𝓝 (t, d, θ) := by
      rw [nhds_prod_eq]
      refine Filter.prod_mem_prod Filter.univ_mem ?_
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod ((isOpen_discrete _).mem_nhds rfl) Filter.univ_mem
    have hmap : Continuous
        (fun q : Set.Icc (0 : ℝ) T × DiscreteIdx I × Set.Icc θ₀ θ₁ ↦
          ((q.1 : ℝ), (q.2.2 : ℝ))) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    have hres : ContinuousOn Φ (Set.univ ×ˢ ({d} ×ˢ (Set.univ : Set (Set.Icc θ₀ θ₁)))) := by
      refine ((hF_cont d).comp hmap.continuousOn fun q _ ↦ ⟨q.1.2, q.2.2.2⟩).congr fun q hq ↦ ?_
      have hd : q.2.1 = d := hq.2.1
      simp only [Φ, Function.comp_apply, hd]
    have hmem : (t, d, θ) ∈ Set.univ ×ˢ ({d} ×ˢ (Set.univ : Set (Set.Icc θ₀ θ₁))) :=
      ⟨Set.mem_univ _, Set.mem_singleton d, Set.mem_univ _⟩
    exact (hres.continuousWithinAt hmem).continuousAt hnhds
  have hG_cont : Continuous G := by
    rw [Metric.continuous_iff]
    intro t₀ ε hε
    obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous hΦ_cont) (ε / 2) (half_pos hε)
    obtain ⟨δ_p, hδ_p, hproj_near⟩ := Metric.tendsto_nhds_nhds.1
      ((continuous_projIcc (a := 0) (b := T) (h := hT)).tendsto t₀) δ hδ
    refine ⟨δ_p, hδ_p, fun t ht ↦ ?_⟩
    have hle : dist (G t) (G t₀) ≤ ε / 2 := by
      refine (BoundedContinuousFunction.dist_le (half_pos hε).le).2 fun x ↦ ?_
      let z₁ : Set.Icc (0 : ℝ) T × DiscreteIdx I × Set.Icc θ₀ θ₁ :=
        (Set.projIcc 0 T hT t, x.1, Set.projIcc θ₀ θ₁ hθ x.2)
      let z₀ : Set.Icc (0 : ℝ) T × DiscreteIdx I × Set.Icc θ₀ θ₁ :=
        (Set.projIcc 0 T hT t₀, x.1, Set.projIcc θ₀ θ₁ hθ x.2)
      have hdz : dist z₁ z₀ < δ := by
        have h1 : dist z₁ z₀ = dist (Set.projIcc 0 T hT t) (Set.projIcc 0 T hT t₀) := by
          simp [z₁, z₀, Prod.dist_eq]
        rw [h1]
        exact hproj_near ht
      exact (hunif hdz).le
    exact hle.trans_lt (half_lt_self hε)
  let μ : ℝ → MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ) := fun t ↦
    m (Set.projIcc 0 T hT t)
  have hμ_cont : Continuous μ :=
    TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.comp
      (m.continuous.comp continuous_projIcc)
  have hpair_cont : Continuous (fun t ↦
      ∫ x, G t x ∂(μ t : MeasureTheory.Measure (DiscreteIdx I × ℝ))) := by
    rw [Metric.continuous_iff]
    intro t₀ ε hε
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.tendsto_nhds_nhds.1 (hG_cont.tendsto t₀) (ε / 2) (half_pos hε)
    have hμ_f₀ : Continuous (fun t ↦
        ∫ x, G t₀ x ∂(μ t : MeasureTheory.Measure (DiscreteIdx I × ℝ))) :=
      (MeasureTheory.ProbabilityMeasure.continuous_integral_boundedContinuousFunction (G t₀)).comp
        hμ_cont
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.tendsto_nhds_nhds.1 (hμ_f₀.tendsto t₀) (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht ↦ ?_⟩
    have hd₁ : dist (G t) (G t₀) < ε / 2 := h1 (ht.trans_le (min_le_left _ _))
    have hd₂ : dist (∫ x, G t₀ x ∂(μ t : MeasureTheory.Measure (DiscreteIdx I × ℝ)))
        (∫ x, G t₀ x ∂(μ t₀ : MeasureTheory.Measure (DiscreteIdx I × ℝ))) < ε / 2 :=
      h2 (ht.trans_le (min_le_right _ _))
    have hint1 : Integrable (fun x ↦ G t x) (μ t : MeasureTheory.Measure (DiscreteIdx I × ℝ)) :=
      Integrable.of_bound (G t).continuous.aestronglyMeasurable M
        (Eventually.of_forall fun x ↦ by
          simpa only [Real.norm_eq_abs, G, BoundedContinuousFunction.coe_mk] using
            hF_bdd _ (Set.projIcc 0 T hT t).2 x.1 _ (Set.projIcc θ₀ θ₁ hθ x.2).2)
    have hint0 : Integrable (fun x ↦ G t₀ x) (μ t : MeasureTheory.Measure (DiscreteIdx I × ℝ)) :=
      Integrable.of_bound (G t₀).continuous.aestronglyMeasurable M
        (Eventually.of_forall fun x ↦ by
          simpa only [Real.norm_eq_abs, G, BoundedContinuousFunction.coe_mk] using
            hF_bdd _ (Set.projIcc 0 T hT t₀).2 x.1 _ (Set.projIcc θ₀ θ₁ hθ x.2).2)
    have hdiff_gt : |∫ x, G t x ∂(μ t : MeasureTheory.Measure (DiscreteIdx I × ℝ)) -
        ∫ x, G t₀ x ∂(μ t : MeasureTheory.Measure (DiscreteIdx I × ℝ))| ≤ dist (G t) (G t₀) := by
      rw [← integral_sub hint1 hint0]
      calc |∫ x, (G t x - G t₀ x) ∂(μ t : MeasureTheory.Measure (DiscreteIdx I × ℝ))|
          ≤ ∫ x, |G t x - G t₀ x| ∂(μ t : MeasureTheory.Measure (DiscreteIdx I × ℝ)) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _x, dist (G t) (G t₀) ∂(μ t : MeasureTheory.Measure (DiscreteIdx I × ℝ)) :=
            integral_mono (hint1.sub hint0).norm (integrable_const _) fun x ↦ by
              simpa only [Real.dist_eq] using
                BoundedContinuousFunction.dist_coe_le_dist (f := G t) (g := G t₀) x
        _ = dist (G t) (G t₀) := by simp
    rw [Real.dist_eq] at hd₂ ⊢
    have htri := abs_sub_le
      (∫ x, G t x ∂(μ t : MeasureTheory.Measure (DiscreteIdx I × ℝ)))
      (∫ x, G t₀ x ∂(μ t : MeasureTheory.Measure (DiscreteIdx I × ℝ)))
      (∫ x, G t₀ x ∂(μ t₀ : MeasureTheory.Measure (DiscreteIdx I × ℝ)))
    linarith
  refine hpair_cont.continuousOn.congr fun t ht ↦ ?_
  have hproj_t : Set.projIcc 0 T hT t = ⟨t, ht⟩ := Set.projIcc_of_mem hT ht
  dsimp only [μ]
  rw [hproj_t]
  refine integral_congr_ae ?_
  filter_upwards [hm_supp ⟨t, ht⟩] with x hx
  have hproj_x : Set.projIcc θ₀ θ₁ hθ x.2 = ⟨x.2, hx⟩ := Set.projIcc_of_mem hθ hx
  simp only [G, BoundedContinuousFunction.coe_mk, hproj_t, hproj_x]

private lemma integrableOn_integral_flowLawPath {I : Type*} [Finite I] [DecidableEq I]
    {T θ₀ θ₁ M : ℝ} (hT : 0 ≤ T) (hθ : θ₀ ≤ θ₁)
    {F : ℝ → DiscreteIdx I × ℝ → ℝ}
    (hF_cont : ∀ d : DiscreteIdx I,
      ContinuousOn (fun q : ℝ × ℝ ↦ F q.1 (d, q.2)) (Set.Icc 0 T ×ˢ Set.Icc θ₀ θ₁))
    (hF_bdd : ∀ t ∈ Set.Icc 0 T, ∀ d : DiscreteIdx I, ∀ θ ∈ Set.Icc θ₀ θ₁,
      |F t (d, θ)| ≤ M)
    {m : FlowLawPath I T}
    (hm_supp : ∀ t : Set.Icc (0 : ℝ) T,
      ∀ᵐ x ∂((m t : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
        MeasureTheory.Measure (DiscreteIdx I × ℝ)), x.2 ∈ Set.Icc θ₀ θ₁) :
    IntegrableOn (fun t ↦ ∫ x, F t x
      ∂((m (Set.projIcc 0 T hT t) :
        MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
        MeasureTheory.Measure (DiscreteIdx I × ℝ))) (Set.Icc 0 T) volume :=
  (continuousOn_integral_flowLawPath hT hθ hF_cont hF_bdd hm_supp).integrableOn_Icc

private lemma generator_integrability {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    {ψ : ℝ → I → ℝ → ℝ} (hψ_smooth : IsSmoothSpaceTimeTest T ψ)
    (α : ControlMap I T) {m₀ : WassersteinState I} {m : FlowLawPath I T}
    (hm : IsControlledPDMPLaw b T θ₀ θ₁ m₀ (α + αHat) m) :
    IntegrableOn (fun s ↦ ∫ x,
        pdmpGenerator b (α + αHat) s ((equivDiscreteIdx I).symm x.1) x.2 ψ
        ∂((m (Set.projIcc 0 T h.nonneg_T s) :
          MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ))) (Set.Icc 0 T) volume ∧
      ∀ (s : ℝ) (hs : s ∈ Set.Icc 0 T), Integrable (fun x : DiscreteIdx I × ℝ ↦
        pdmpGenerator b (α + αHat) s ((equivDiscreteIdx I).symm x.1) x.2 ψ)
        ((m ⟨s, hs⟩ : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ)) := by
  have hT0 : 0 ≤ T := h.nonneg_T
  have hcomp_prod : IsCompact (Set.Icc (0 : ℝ) T ×ˢ Set.Icc θ₀ θ₁) :=
    isCompact_Icc.prod isCompact_Icc
  let F : ℝ → DiscreteIdx I × ℝ → ℝ := fun s x ↦
    pdmpGenerator b (α + αHat) s ((equivDiscreteIdx I).symm x.1) x.2 ψ
  have hF_cont : ∀ d : DiscreteIdx I,
      ContinuousOn (fun q : ℝ × ℝ ↦ F q.1 (d, q.2)) (Set.Icc 0 T ×ˢ Set.Icc θ₀ θ₁) := by
    intro d
    let i := (equivDiscreteIdx I).symm d
    have hdt : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun r ↦ ψ r i q.2) q.1)
        (Set.Icc 0 T ×ˢ Set.Icc θ₀ θ₁) :=
      (hψ_smooth.continuous_deriv_fst i).continuousOn
    have hdx : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun y ↦ ψ q.1 i y) q.2)
        (Set.Icc 0 T ×ˢ Set.Icc θ₀ θ₁) :=
      (hψ_smooth.continuous_deriv_snd i).continuousOn
    have hb_i : ContinuousOn (fun q : ℝ × ℝ ↦ b q.1 i q.2)
        (Set.Icc 0 T ×ˢ Set.Icc θ₀ θ₁) :=
      (h.driftField.continuousOn i).mono (Set.prod_mono_right (Set.subset_univ _))
    have hsum_j : ∀ j : I, ContinuousOn (fun q : ℝ × ℝ ↦
        (α (Set.projIcc 0 T hT0 q.1, q.2) i j + αHat (Set.projIcc 0 T hT0 q.1, q.2) i j) *
          (ψ q.1 j q.2 - ψ q.1 i q.2)) (Set.Icc 0 T ×ˢ Set.Icc θ₀ θ₁) := fun j ↦ by
      have harg : Continuous (fun q : ℝ × ℝ ↦ (Set.projIcc 0 T hT0 q.1, q.2)) :=
        (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
      have hα_j : Continuous (fun q : ℝ × ℝ ↦ α (Set.projIcc 0 T hT0 q.1, q.2) i j) :=
        (continuous_apply j).comp ((continuous_apply i).comp (α.continuous.comp harg))
      have hαh_j : Continuous (fun q : ℝ × ℝ ↦ αHat (Set.projIcc 0 T hT0 q.1, q.2) i j) :=
        (continuous_apply j).comp ((continuous_apply i).comp (αHat.continuous.comp harg))
      exact ((hα_j.add hαh_j).continuousOn).mul
        (((hψ_smooth.continuous j).sub (hψ_smooth.continuous i)).continuousOn)
    have hsum : ContinuousOn (fun q : ℝ × ℝ ↦
        ∑ j : I, (α (Set.projIcc 0 T hT0 q.1, q.2) i j +
          αHat (Set.projIcc 0 T hT0 q.1, q.2) i j) * (ψ q.1 j q.2 - ψ q.1 i q.2))
        (Set.Icc 0 T ×ˢ Set.Icc θ₀ θ₁) := by
      induction (Finset.univ : Finset I) using Finset.induction_on with
      | empty => simp [continuousOn_const]
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hsum_j a).add ih
    refine (hdt.add (hb_i.mul hdx)).add hsum |>.congr fun q hq ↦ ?_
    simp only [F, pdmpGenerator_apply_of_mem b (α + αHat) hq.1 i q.2 ψ,
      Set.projIcc_of_mem hT0 hq.1, FunLike.coe_add, Pi.add_apply, Pi.mul_apply, i]
  have hM_ex : ∃ M : ℝ,
      ∀ s ∈ Set.Icc 0 T, ∀ d : DiscreteIdx I, ∀ θ ∈ Set.Icc θ₀ θ₁, |F s (d, θ)| ≤ M := by
    have hbd_d : ∀ d : DiscreteIdx I, ∃ M_d : ℝ, 0 ≤ M_d ∧
        ∀ q ∈ Set.Icc 0 T ×ˢ Set.Icc θ₀ θ₁, |F q.1 (d, q.2)| ≤ M_d := fun d ↦ by
      obtain ⟨M₀, hM₀⟩ := hcomp_prod.exists_bound_of_continuousOn (hF_cont d)
      refine ⟨max M₀ 0, le_max_right _ _, fun q hq ↦ ?_⟩
      simpa only [Real.norm_eq_abs] using (hM₀ q hq).trans (le_max_left _ _)
    choose M_d hMd0 hMd using hbd_d
    refine ⟨∑ d : DiscreteIdx I, M_d d, fun s hs d θ hθ ↦ ?_⟩
    exact (hMd d (s, θ) ⟨hs, hθ⟩).trans
      (Finset.single_le_sum (fun d' _ ↦ hMd0 d') (Finset.mem_univ d))
  obtain ⟨M, hM⟩ := hM_ex
  refine ⟨integrableOn_integral_flowLawPath hT0 h.theta_le hF_cont hM hm.ae_mem_Icc,
    fun s hs ↦ ?_⟩
  exact integrable_of_continuousOn_Icc_supp h.theta_le
    (fun d ↦ (hF_cont d).comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ ↦ ⟨hs, hθ⟩)
    (fun d θ hθ ↦ hM s hs d θ hθ) (hm.ae_mem_Icc ⟨s, hs⟩)

private lemma runningCost_integrability {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    {α : ControlMap I T} (hα : α ∈ admissibleControlSet I T)
    {m₀ : WassersteinState I} {m : FlowLawPath I T}
    (hm : IsControlledPDMPLaw b T θ₀ θ₁ m₀ (α + αHat) m) :
    IntegrableOn (fun s ↦ ∫ x,
        (c s ((equivDiscreteIdx I).symm x.1) x.2 +
          ∑ j : I, l (α (Set.projIcc 0 T h.nonneg_T s, x.2)
            ((equivDiscreteIdx I).symm x.1) j))
        ∂((m (Set.projIcc 0 T h.nonneg_T s) :
          MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ))) (Set.Icc 0 T) volume ∧
      ∀ (s : ℝ) (hs : s ∈ Set.Icc 0 T), Integrable (fun x : DiscreteIdx I × ℝ ↦
        c s ((equivDiscreteIdx I).symm x.1) x.2 +
          ∑ j : I, l (α (Set.projIcc 0 T h.nonneg_T s, x.2)
            ((equivDiscreteIdx I).symm x.1) j))
        ((m ⟨s, hs⟩ : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ)) := by
  have hT0 : 0 ≤ T := h.nonneg_T
  obtain ⟨M_c, _, _, _, _, _, hMc, _, _⟩ := exists_hjb_bounds h
  let F : ℝ → DiscreteIdx I × ℝ → ℝ := fun s x ↦
    c s ((equivDiscreteIdx I).symm x.1) x.2 +
      ∑ j : I, l (α (Set.projIcc 0 T hT0 s, x.2) ((equivDiscreteIdx I).symm x.1) j)
  have hF_cont : ∀ d : DiscreteIdx I,
      ContinuousOn (fun q : ℝ × ℝ ↦ F q.1 (d, q.2)) (Set.Icc 0 T ×ˢ Set.Icc θ₀ θ₁) := by
    intro d
    let i := (equivDiscreteIdx I).symm d
    have hl_cont : ContinuousOn l (Set.Ici 0) :=
      fun _ hy ↦ (h.jumpCost.hasDerivWithinAt hy).continuousWithinAt
    have hl_j : ∀ j : I, Continuous (fun q : ℝ × ℝ ↦
        l (α (Set.projIcc 0 T hT0 q.1, q.2) i j)) := fun j ↦ by
      have harg : Continuous (fun q : ℝ × ℝ ↦ (Set.projIcc 0 T hT0 q.1, q.2)) :=
        (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
      have hα_j : Continuous (fun q : ℝ × ℝ ↦ α (Set.projIcc 0 T hT0 q.1, q.2) i j) :=
        (continuous_apply j).comp ((continuous_apply i).comp (α.continuous.comp harg))
      exact hl_cont.comp_continuous hα_j fun q ↦ controlMap_nonneg hα _ i j
    have hl_sum : Continuous (fun q : ℝ × ℝ ↦
        ∑ j : I, l (α (Set.projIcc 0 T hT0 q.1, q.2) i j)) := by
      induction (Finset.univ : Finset I) using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hl_j a).add ih
    exact (h.continuousOn_c i).add hl_sum.continuousOn
  let M : ℝ := M_c + (Fintype.card I : ℝ) * (C_l * (1 + ‖α‖ ^ 2))
  have hM : ∀ s ∈ Set.Icc 0 T, ∀ d : DiscreteIdx I, ∀ θ ∈ Set.Icc θ₀ θ₁, |F s (d, θ)| ≤ M := by
    intro s hs d θ hθ
    let i := (equivDiscreteIdx I).symm d
    have h1 := hMc s hs i θ hθ
    have h2 : |∑ j : I, l (α (Set.projIcc 0 T hT0 s, θ) i j)| ≤
        (Fintype.card I : ℝ) * (C_l * (1 + ‖α‖ ^ 2)) := by
      calc |∑ j : I, l (α (Set.projIcc 0 T hT0 s, θ) i j)|
          ≤ ∑ j : I, |l (α (Set.projIcc 0 T hT0 s, θ) i j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : I, C_l * (1 + ‖α‖ ^ 2) := by
            gcongr with j _
            set y : ℝ := α (Set.projIcc 0 T hT0 s, θ) i j
            have hnn : 0 ≤ y := controlMap_nonneg hα (Set.projIcc 0 T hT0 s, θ) i j
            have hlnn : 0 ≤ l y := by
              have hmono : l 0 ≤ l y :=
                h.jumpCost.strictMonoOn.monotoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hnn) hnn
              linarith [h.jumpCost.apply_zero]
            rw [abs_of_nonneg hlnn]
            refine (h.jumpCost.apply_le hnn).trans ?_
            have habs : |y| ≤ ‖α‖ := abs_controlMap_le_norm α (Set.projIcc 0 T hT0 s, θ) i j
            have hsq : y ^ 2 ≤ ‖α‖ ^ 2 := by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) habs 2
            have hCl := h.jumpCost.nonneg_C
            nlinarith
        _ = (Fintype.card I : ℝ) * (C_l * (1 + ‖α‖ ^ 2)) := by simp
    calc |F s (d, θ)|
        ≤ |c s i θ| + |∑ j : I, l (α (Set.projIcc 0 T hT0 s, θ) i j)| := abs_add_le _ _
      _ ≤ M := add_le_add h1 h2
  refine ⟨integrableOn_integral_flowLawPath hT0 h.theta_le hF_cont hM hm.ae_mem_Icc,
    fun s hs ↦ ?_⟩
  exact integrable_of_continuousOn_Icc_supp h.theta_le
    (fun d ↦ (hF_cont d).comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ ↦ ⟨hs, hθ⟩)
    (fun d θ hθ ↦ hM s hs d θ hθ) (hm.ae_mem_Icc ⟨s, hs⟩)

private lemma aggConsumption_mul_lam_integrableOn {I : Type*} [Fintype I] [DecidableEq I]
    {T C_p : ℝ} (hT0 : 0 ≤ T) {p : ℝ → I → ℝ → ℝ}
    (hp_cont : ∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2))
    (hp_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C_p)
    (m : FlowLawPath I T) (lam : L2Interval T) :
    IntegrableOn (fun s ↦ aggConsumptionRaw T p m s * lam s) (Set.Icc 0 T) volume := by
  have hcont_p : ContinuousOn (aggConsumptionRaw T p m) (Set.Icc 0 T) :=
    continuousOn_aggConsumptionRaw_of_bdd ⟨hT0, hp_cont, C_p, hp_bdd⟩ m
  have hlam_int : Integrable (fun s : ℝ ↦ (lam : ℝ → ℝ) s) (volume.restrict (Set.Icc 0 T)) :=
    (Lp.memLp lam).integrable one_le_two
  refine hlam_int.bdd_mul (c := max C_p 0) (hcont_p.aestronglyMeasurable measurableSet_Icc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [aggConsumptionRaw_def, dite_eq_left hT0, Real.norm_eq_abs]
  have hcont_x : Continuous (fun x : DiscreteIdx I × ℝ ↦
      p s ((equivDiscreteIdx I).symm x.1) x.2) :=
    continuous_discrete_prod_local fun d ↦
      (hp_cont ((equivDiscreteIdx I).symm d)).comp (continuous_const.prodMk continuous_id)
  have hint_x : Integrable (fun x : DiscreteIdx I × ℝ ↦
      p s ((equivDiscreteIdx I).symm x.1) x.2)
      ((m (Set.projIcc 0 T hT0 s) :
        MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
        MeasureTheory.Measure (DiscreteIdx I × ℝ)) :=
    Integrable.of_bound hcont_x.aestronglyMeasurable (max C_p 0)
      (Eventually.of_forall fun x ↦ by
        simpa only [Real.norm_eq_abs] using (hp_bdd s hs _ x.2).trans (le_max_left _ _))
  calc |∫ x, p s ((equivDiscreteIdx I).symm x.1) x.2
        ∂((m (Set.projIcc 0 T hT0 s) :
          MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ))|
      ≤ ∫ x, |p s ((equivDiscreteIdx I).symm x.1) x.2|
        ∂((m (Set.projIcc 0 T hT0 s) :
          MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ)) := abs_integral_le_integral_abs
    _ ≤ ∫ _x, max C_p 0
        ∂((m (Set.projIcc 0 T hT0 s) :
          MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ)) :=
        integral_mono hint_x.norm (integrable_const _) fun x ↦
          (hp_bdd s hs _ x.2).trans (le_max_left _ _)
    _ = max C_p 0 := by simp

private lemma continuous_finset_sum_real {α β : Type*} [TopologicalSpace α]
    (s : Finset β) {f : β → α → ℝ} (hf : ∀ j ∈ s, Continuous (f j)) :
    Continuous (fun x ↦ ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hf_insert : (fun x ↦ ∑ j ∈ insert a s, f j x) = fun x ↦ f a x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert ha
    rw [hf_insert]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma controlDiffSq_continuousOn {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ μ_l : ℝ} (hT0 : 0 ≤ T)
    (α αOpt : ControlMap I T) (d : DiscreteIdx I) :
    ContinuousOn (fun q : ℝ × ℝ ↦
      ∑ j ∈ Finset.univ.erase ((equivDiscreteIdx I).symm d),
        (μ_l / 2) * (α (Set.projIcc 0 T hT0 q.1, q.2) ((equivDiscreteIdx I).symm d) j -
          αOpt (Set.projIcc 0 T hT0 q.1, q.2) ((equivDiscreteIdx I).symm d) j) ^ 2)
      (Set.Icc 0 T ×ˢ Set.Icc θ₀ θ₁) := by
  let i := (equivDiscreteIdx I).symm d
  have harg : Continuous (fun q : ℝ × ℝ ↦ (Set.projIcc 0 T hT0 q.1, q.2)) :=
    (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
  refine (continuous_finset_sum_real (Finset.univ.erase i) fun j _ ↦ ?_).continuousOn
  have h1 : Continuous (fun q : ℝ × ℝ ↦ α (Set.projIcc 0 T hT0 q.1, q.2) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp (α.continuous.comp harg))
  have h2 : Continuous (fun q : ℝ × ℝ ↦ αOpt (Set.projIcc 0 T hT0 q.1, q.2) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp (αOpt.continuous.comp harg))
  exact continuous_const.mul ((h1.sub h2).pow 2)

private lemma controlDiffSq_abs_le {I : Type*} [Fintype I] [DecidableEq I]
    {T μ_l : ℝ} (hT0 : 0 ≤ T) (hμ : 0 ≤ μ_l)
    (α αOpt : ControlMap I T) (s : ℝ) (d : DiscreteIdx I) (θ : ℝ) :
    |∑ j ∈ Finset.univ.erase ((equivDiscreteIdx I).symm d),
      (μ_l / 2) * (α (Set.projIcc 0 T hT0 s, θ) ((equivDiscreteIdx I).symm d) j -
        αOpt (Set.projIcc 0 T hT0 s, θ) ((equivDiscreteIdx I).symm d) j) ^ 2| ≤
      (Fintype.card I : ℝ) * ((μ_l / 2) * (‖α‖ + ‖αOpt‖) ^ 2) := by
  let i := (equivDiscreteIdx I).symm d
  have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase i,
      (μ_l / 2) * (α (Set.projIcc 0 T hT0 s, θ) i j -
        αOpt (Set.projIcc 0 T hT0 s, θ) i j) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (sq_nonneg _)
  change |∑ j ∈ Finset.univ.erase i,
      (μ_l / 2) * (α (Set.projIcc 0 T hT0 s, θ) i j -
        αOpt (Set.projIcc 0 T hT0 s, θ) i j) ^ 2| ≤ _
  rw [abs_of_nonneg hnn]
  calc ∑ j ∈ Finset.univ.erase i,
        (μ_l / 2) * (α (Set.projIcc 0 T hT0 s, θ) i j -
          αOpt (Set.projIcc 0 T hT0 s, θ) i j) ^ 2
      ≤ ∑ _j ∈ Finset.univ.erase i, (μ_l / 2) * (‖α‖ + ‖αOpt‖) ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 := abs_controlMap_le_norm α (Set.projIcc 0 T hT0 s, θ) i j
        have h2 := abs_controlMap_le_norm αOpt (Set.projIcc 0 T hT0 s, θ) i j
        have htri := abs_sub_le (α (Set.projIcc 0 T hT0 s, θ) i j) 0
          (αOpt (Set.projIcc 0 T hT0 s, θ) i j)
        simp only [sub_zero, zero_sub, abs_neg] at htri
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [h1, h2, htri]) 2
    _ = ((Finset.univ.erase i).card : ℝ) * ((μ_l / 2) * (‖α‖ + ‖αOpt‖) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card I : ℝ) * ((μ_l / 2) * (‖α‖ + ‖αOpt‖) ^ 2) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ _)) (by positivity)

private lemma controlDiffSq_continuousOn_slice {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ μ_l : ℝ} (hT0 : 0 ≤ T)
    (α αOpt : ControlMap I T) (s : ℝ) (d : DiscreteIdx I) :
    ContinuousOn (fun θ : ℝ ↦
      ∑ j ∈ Finset.univ.erase ((equivDiscreteIdx I).symm d),
        (μ_l / 2) * (α (Set.projIcc 0 T hT0 s, θ) ((equivDiscreteIdx I).symm d) j -
          αOpt (Set.projIcc 0 T hT0 s, θ) ((equivDiscreteIdx I).symm d) j) ^ 2)
      (Set.Icc θ₀ θ₁) := by
  let i := (equivDiscreteIdx I).symm d
  have harg : Continuous (fun θ : ℝ ↦ (Set.projIcc 0 T hT0 s, θ)) :=
    continuous_const.prodMk continuous_id
  refine (continuous_finset_sum_real (Finset.univ.erase i) fun j _ ↦ ?_).continuousOn
  have h1 : Continuous (fun θ : ℝ ↦ α (Set.projIcc 0 T hT0 s, θ) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp (α.continuous.comp harg))
  have h2 : Continuous (fun θ : ℝ ↦ αOpt (Set.projIcc 0 T hT0 s, θ) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp (αOpt.continuous.comp harg))
  exact continuous_const.mul ((h1.sub h2).pow 2)

private lemma controlDiffSq_integrability {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ μ_l : ℝ} (hT0 : 0 ≤ T) (hθ : θ₀ ≤ θ₁) (hμ : 0 ≤ μ_l)
    (α αOpt : ControlMap I T) {m : FlowLawPath I T}
    (hm_supp : ∀ t : Set.Icc (0 : ℝ) T,
      ∀ᵐ x ∂((m t : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
        MeasureTheory.Measure (DiscreteIdx I × ℝ)), x.2 ∈ Set.Icc θ₀ θ₁) :
    IntegrableOn (fun s ↦ ∫ x,
        (∑ j ∈ Finset.univ.erase ((equivDiscreteIdx I).symm x.1),
          (μ_l / 2) * (α (Set.projIcc 0 T hT0 s, x.2) ((equivDiscreteIdx I).symm x.1) j -
            αOpt (Set.projIcc 0 T hT0 s, x.2) ((equivDiscreteIdx I).symm x.1) j) ^ 2)
        ∂((m (Set.projIcc 0 T hT0 s) :
          MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ))) (Set.Icc 0 T) volume ∧
      ∀ (s : ℝ) (hs : s ∈ Set.Icc 0 T), Integrable (fun x : DiscreteIdx I × ℝ ↦
        ∑ j ∈ Finset.univ.erase ((equivDiscreteIdx I).symm x.1),
          (μ_l / 2) * (α (Set.projIcc 0 T hT0 s, x.2) ((equivDiscreteIdx I).symm x.1) j -
            αOpt (Set.projIcc 0 T hT0 s, x.2) ((equivDiscreteIdx I).symm x.1) j) ^ 2)
        ((m ⟨s, hs⟩ : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ)) := by
  refine ⟨integrableOn_integral_flowLawPath hT0 hθ
      (F := fun s x ↦ ∑ j ∈ Finset.univ.erase ((equivDiscreteIdx I).symm x.1),
        (μ_l / 2) * (α (Set.projIcc 0 T hT0 s, x.2) ((equivDiscreteIdx I).symm x.1) j -
          αOpt (Set.projIcc 0 T hT0 s, x.2) ((equivDiscreteIdx I).symm x.1) j) ^ 2)
      (fun d ↦ controlDiffSq_continuousOn hT0 α αOpt d)
      (fun s _ d θ _ ↦ controlDiffSq_abs_le hT0 hμ α αOpt s d θ) hm_supp,
    fun s hs ↦ integrable_of_continuousOn_Icc_supp hθ
      (F := fun x ↦ ∑ j ∈ Finset.univ.erase ((equivDiscreteIdx I).symm x.1),
        (μ_l / 2) * (α (Set.projIcc 0 T hT0 s, x.2) ((equivDiscreteIdx I).symm x.1) j -
          αOpt (Set.projIcc 0 T hT0 s, x.2) ((equivDiscreteIdx I).symm x.1) j) ^ 2)
      (fun d ↦ controlDiffSq_continuousOn_slice hT0 α αOpt s d)
      (fun d θ _ ↦ controlDiffSq_abs_le hT0 hμ α αOpt s d θ) (hm_supp ⟨s, hs⟩)⟩

private lemma ae_hjb_smooth_verification_ge_all {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat) (lam : L2Interval T)
    {ψ : ℝ → I → ℝ → ℝ} (hver : IsSmoothHJBVerifier h lam ψ)
    {α : ControlMap I T} (hα : α ∈ admissibleControlSet I T) :
    ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      ∀ (i : I) (θ : ℝ), θ ∈ Set.Icc θ₀ θ₁ →
        ∑ j ∈ Finset.univ.erase i,
          (μ_l / 2) * (α (Set.projIcc 0 T h.nonneg_T s, θ) i j -
            dualOptControl h lam (Set.projIcc 0 T h.nonneg_T s, θ) i j) ^ 2 ≤
        pdmpGenerator b (α + αHat) s i θ ψ +
          (c s i θ + p s i θ * lam s +
            ∑ j : I, l (α (Set.projIcc 0 T h.nonneg_T s, θ) i j)) := by
  obtain ⟨_, hψ_eq, hψ_pde⟩ := hver
  filter_upwards [hψ_pde, ae_restrict_mem measurableSet_Icc] with s hs_pde hs_mem i θ hθ
  have hpde := hs_pde i θ hθ
  have hproj : Set.projIcc 0 T h.nonneg_T s = ⟨s, hs_mem⟩ := Set.projIcc_of_mem h.nonneg_T hs_mem
  have hfy := hjb_pointwise_jump_fenchel_ge h lam hα (⟨s, hs_mem⟩, θ) i
  have hφ_eq : ∀ k : I,
      extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam) s k θ = ψ s k θ := fun k ↦ by
    rw [extendHJBValue_eq_of_mem h.nonneg_T h.theta_le _ hs_mem k hθ, hψ_eq s hs_mem k θ hθ]
  dsimp only at hfy
  simp only [hφ_eq] at hfy
  rw [pdmpGenerator_apply_of_mem b (α + αHat) hs_mem i θ ψ, hproj]
  simp only [FunLike.coe_add, Pi.add_apply]
  rw [hproj] at hpde
  linarith

private lemma ae_hjb_smooth_verification_eq_all {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat) (lam : L2Interval T)
    {ψ : ℝ → I → ℝ → ℝ} (hver : IsSmoothHJBVerifier h lam ψ) :
    ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      ∀ (i : I) (θ : ℝ), θ ∈ Set.Icc θ₀ θ₁ →
        pdmpGenerator b (dualOptControl h lam + αHat) s i θ ψ +
          (c s i θ + p s i θ * lam s +
            ∑ j : I, l (dualOptControl h lam (Set.projIcc 0 T h.nonneg_T s, θ) i j)) = 0 := by
  obtain ⟨_, hψ_eq, hψ_pde⟩ := hver
  filter_upwards [hψ_pde, ae_restrict_mem measurableSet_Icc] with s hs_pde hs_mem i θ hθ
  have hpde := hs_pde i θ hθ
  have hproj : Set.projIcc 0 T h.nonneg_T s = ⟨s, hs_mem⟩ := Set.projIcc_of_mem h.nonneg_T hs_mem
  have hfy := hjb_pointwise_jump_fenchel_eq h lam (⟨s, hs_mem⟩, θ) i
  have hφ_eq : ∀ k : I,
      extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam) s k θ = ψ s k θ := fun k ↦ by
    rw [extendHJBValue_eq_of_mem h.nonneg_T h.theta_le _ hs_mem k hθ, hψ_eq s hs_mem k θ hθ]
  dsimp only at hfy
  simp only [hφ_eq] at hfy
  rw [pdmpGenerator_apply_of_mem b (dualOptControl h lam + αHat) hs_mem i θ ψ, hproj]
  simp only [FunLike.coe_add, Pi.add_apply]
  rw [hproj] at hpde
  linarith

private lemma trajDualCost_sub_expectHJBInit_eq_integral_res {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l C_p : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat) (lam : L2Interval T)
    (hp_cont : ∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2))
    (hp_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C_p)
    {ψ : ℝ → I → ℝ → ℝ} (hver : IsSmoothHJBVerifier h lam ψ)
    {α : ControlMap I T} (hα : α ∈ admissibleControlSet I T)
    {m₀ : WassersteinState I} {m : FlowLawPath I T}
    (hm : IsControlledPDMPLaw b T θ₀ θ₁ m₀ (α + αHat) m) :
    trajDualCost T p l c g α m lam - expectHJBInit h m₀ lam =
      ∫ s in Set.Icc (0 : ℝ) T,
        ∫ x, (pdmpGenerator b (α + αHat) s ((equivDiscreteIdx I).symm x.1) x.2 ψ +
          (c s ((equivDiscreteIdx I).symm x.1) x.2 +
            p s ((equivDiscreteIdx I).symm x.1) x.2 * lam s +
            ∑ j : I, l (α (Set.projIcc 0 T h.nonneg_T s, x.2)
              ((equivDiscreteIdx I).symm x.1) j)))
          ∂((m (Set.projIcc 0 T h.nonneg_T s) :
            MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
            MeasureTheory.Measure (DiscreteIdx I × ℝ)) := by
  obtain ⟨hψ_smooth, hψ_eq, _⟩ := hver
  have hT : 0 < T := hm.pos_T
  have hT0 : 0 ≤ T := hT.le
  let tT : Set.Icc (0 : ℝ) T := ⟨T, right_mem_Icc.mpr hT0⟩
  let t0 : Set.Icc (0 : ℝ) T := ⟨0, left_mem_Icc.mpr hT0⟩
  obtain ⟨_, M_p, _, _, _, _, _, hMp, _⟩ := exists_hjb_bounds h
  have hterm_eq :
      (∫ x, ψ T ((equivDiscreteIdx I).symm x.1) x.2
        ∂((m tT : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ))) =
      ∫ x, g ((equivDiscreteIdx I).symm x.1) x.2
        ∂((m tT : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ)) := by
    refine integral_congr_ae ?_
    filter_upwards [hm.ae_mem_Icc tT] with x hx
    rw [hψ_eq T tT.2 _ x.2 hx, hjbValueFn_terminal]
  have hinit_eq :
      (∫ x, ψ 0 ((equivDiscreteIdx I).symm x.1) x.2
        ∂((m₀ : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ))) = expectHJBInit h m₀ lam := by
    have hm₀_supp : ∀ᵐ x ∂((m₀ : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
        MeasureTheory.Measure (DiscreteIdx I × ℝ)), x.2 ∈ Set.Icc θ₀ θ₁ := by
      have h0 := hm.ae_mem_Icc t0
      rwa [hm.init_eq] at h0
    rw [expectHJBInit_apply]
    refine integral_congr_ae ?_
    filter_upwards [hm₀_supp] with x hx
    rw [hψ_eq 0 t0.2 _ x.2 hx, extendHJBValue_eq_of_mem h.nonneg_T h.theta_le _ t0.2 _ hx]
  have hwk := hm.weak_kolmogorov hψ_smooth tT
  change (∫ x, ψ T ((equivDiscreteIdx I).symm x.1) x.2
      ∂((m tT : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
        MeasureTheory.Measure (DiscreteIdx I × ℝ))) -
    (∫ x, ψ 0 ((equivDiscreteIdx I).symm x.1) x.2
      ∂((m₀ : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
        MeasureTheory.Measure (DiscreteIdx I × ℝ))) =
    ∫ s in Set.Icc (0 : ℝ) T,
      ∫ x, pdmpGenerator b (α + αHat) s ((equivDiscreteIdx I).symm x.1) x.2 ψ
        ∂((m (Set.projIcc 0 T hT0 s) :
          MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ)) at hwk
  rw [hterm_eq, hinit_eq] at hwk
  obtain ⟨hint_gen_s, hint_gen_x⟩ := generator_integrability h hψ_smooth α hm
  obtain ⟨hint_cost_s, hint_cost_x⟩ := runningCost_integrability h hα hm
  have hint_plam_s := aggConsumption_mul_lam_integrableOn hT0 hp_cont hp_bdd m lam
  rw [trajDualCost_eq_integral hT0 hp_cont hp_bdd l c g α m lam, indivLawCost_def, dite_eq_left hT0]
  have hsum_int :
      (∫ s in Set.Icc (0 : ℝ) T, ∫ x,
        pdmpGenerator b (α + αHat) s ((equivDiscreteIdx I).symm x.1) x.2 ψ
        ∂((m (Set.projIcc 0 T hT0 s) :
          MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ))) +
      ((∫ s in Set.Icc (0 : ℝ) T, ∫ x,
        (c s ((equivDiscreteIdx I).symm x.1) x.2 +
          ∑ j : I, l (α (Set.projIcc 0 T hT0 s, x.2) ((equivDiscreteIdx I).symm x.1) j))
        ∂((m (Set.projIcc 0 T hT0 s) :
          MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ))) +
      (∫ s in Set.Icc (0 : ℝ) T, aggConsumptionRaw T p m s * lam s)) =
      ∫ s in Set.Icc (0 : ℝ) T,
        ∫ x, (pdmpGenerator b (α + αHat) s ((equivDiscreteIdx I).symm x.1) x.2 ψ +
          (c s ((equivDiscreteIdx I).symm x.1) x.2 +
            p s ((equivDiscreteIdx I).symm x.1) x.2 * lam s +
            ∑ j : I, l (α (Set.projIcc 0 T hT0 s, x.2)
              ((equivDiscreteIdx I).symm x.1) j)))
          ∂((m (Set.projIcc 0 T hT0 s) :
            MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
            MeasureTheory.Measure (DiscreteIdx I × ℝ)) := by
    have hadd1 := integral_add hint_cost_s hint_plam_s
    have hadd2 := integral_add hint_gen_s (hint_cost_s.add hint_plam_s)
    simp only [Pi.add_apply] at hadd1 hadd2
    rw [← hadd1, ← hadd2]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hproj_s : Set.projIcc 0 T hT0 s = ⟨s, hs⟩ := Set.projIcc_of_mem hT0 hs
    have hint_x_p : Integrable (fun x : DiscreteIdx I × ℝ ↦
        p s ((equivDiscreteIdx I).symm x.1) x.2 * lam s)
        ((m ⟨s, hs⟩ : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ)) :=
      (integrable_of_continuousOn_Icc_supp h.theta_le
        (fun d ↦ (h.continuousOn_p _).comp (continuousOn_const.prodMk continuousOn_id)
          fun θ hθ ↦ ⟨hs, hθ⟩)
        (fun d θ hθ ↦ hMp s hs _ θ hθ) (hm.ae_mem_Icc ⟨s, hs⟩)).mul_const (lam s)
    have hix1 := integral_add (hint_cost_x s hs) hint_x_p
    have hix2 := integral_add (hint_gen_x s hs) ((hint_cost_x s hs).add hint_x_p)
    simp only [Pi.add_apply] at hix1 hix2
    rw [← hproj_s] at hix1 hix2
    rw [aggConsumptionRaw_def, dite_eq_left hT0, ← integral_mul_const, ← hix1, ← hix2]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    ring
  rw [← hsum_int, ← hwk]
  ring

/-- Smooth HJB trajectory verification inequality with explicit quadratic strong-convexity gap:
when `ψ` is a `C¹` space-time test function agreeing with `hjbValueFn h lam` and solving the HJB
PDE on `[0, T] × I × [θ₀, θ₁]`, and `m` solves the controlled weak Kolmogorov equation for
`α + αHat`, then `trajDualCost(α, m, λ)` dominates `expectHJBInit h m₀ lam` by at least the
integrated strong-convexity gap `(μ_l / 2) * ∫₀ᵀ ∫_𝒳 ∑_{j ≠ i} (α - α[λ])² dm_s ds`. -/
theorem trajDualCost_sub_expectHJBInit_ge_quad_gap {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l C_p : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat) (lam : L2Interval T)
    (hp_cont : ∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2))
    (hp_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C_p)
    {ψ : ℝ → I → ℝ → ℝ} (hver : IsSmoothHJBVerifier h lam ψ)
    {α : ControlMap I T} (hα : α ∈ admissibleControlSet I T)
    {m₀ : WassersteinState I} {m : FlowLawPath I T}
    (hm : IsControlledPDMPLaw b T θ₀ θ₁ m₀ (α + αHat) m) :
    expectHJBInit h m₀ lam +
        (∫ s in Set.Icc (0 : ℝ) T,
          ∫ x, (∑ j ∈ Finset.univ.erase ((equivDiscreteIdx I).symm x.1),
            (μ_l / 2) * (α (Set.projIcc 0 T h.nonneg_T s, x.2) ((equivDiscreteIdx I).symm x.1) j -
              dualOptControl h lam (Set.projIcc 0 T h.nonneg_T s, x.2)
                ((equivDiscreteIdx I).symm x.1) j) ^ 2)
            ∂((m (Set.projIcc 0 T h.nonneg_T s) :
              MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
              MeasureTheory.Measure (DiscreteIdx I × ℝ))) ≤
      trajDualCost T p l c g α m lam := by
  have hT0 : 0 ≤ T := h.nonneg_T
  obtain ⟨_, M_p, _, _, _, _, _, hMp, _⟩ := exists_hjb_bounds h
  obtain ⟨hint_gap_s, hint_gap_x⟩ :=
    controlDiffSq_integrability hT0 h.theta_le h.jumpCost.pos_mu.le
      α (dualOptControl h lam) hm.ae_mem_Icc
  obtain ⟨hint_gen_s, hint_gen_x⟩ := generator_integrability h hver.1 α hm
  obtain ⟨hint_cost_s, hint_cost_x⟩ := runningCost_integrability h hα hm
  have hint_plam_s := aggConsumption_mul_lam_integrableOn hT0 hp_cont hp_bdd m lam
  have hint_res_s : IntegrableOn (fun s ↦ ∫ x,
      (pdmpGenerator b (α + αHat) s ((equivDiscreteIdx I).symm x.1) x.2 ψ +
        (c s ((equivDiscreteIdx I).symm x.1) x.2 +
          p s ((equivDiscreteIdx I).symm x.1) x.2 * lam s +
          ∑ j : I, l (α (Set.projIcc 0 T hT0 s, x.2)
            ((equivDiscreteIdx I).symm x.1) j)))
      ∂((m (Set.projIcc 0 T hT0 s) :
        MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
        MeasureTheory.Measure (DiscreteIdx I × ℝ))) (Set.Icc 0 T) volume := by
    refine ((hint_gen_s.add hint_cost_s).add hint_plam_s).congr_fun (fun s hs ↦ ?_)
      measurableSet_Icc
    simp only [Pi.add_apply]
    have hproj_s : Set.projIcc 0 T hT0 s = ⟨s, hs⟩ := Set.projIcc_of_mem hT0 hs
    have hint_x_p : Integrable (fun x : DiscreteIdx I × ℝ ↦
        p s ((equivDiscreteIdx I).symm x.1) x.2 * lam s)
        ((m ⟨s, hs⟩ : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ)) :=
      (integrable_of_continuousOn_Icc_supp h.theta_le
        (fun d ↦ (h.continuousOn_p _).comp (continuousOn_const.prodMk continuousOn_id)
          fun θ hθ ↦ ⟨hs, hθ⟩)
        (fun d θ hθ ↦ hMp s hs _ θ hθ) (hm.ae_mem_Icc ⟨s, hs⟩)).mul_const (lam s)
    have hix1 := integral_add (hint_gen_x s hs) (hint_cost_x s hs)
    have hix2 := integral_add ((hint_gen_x s hs).add (hint_cost_x s hs)) hint_x_p
    simp only [Pi.add_apply] at hix1 hix2
    rw [← hproj_s] at hix1 hix2
    rw [aggConsumptionRaw_def, dite_eq_left hT0, ← integral_mul_const, ← hix1, ← hix2]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    ring
  have hmono_s : (fun s ↦ ∫ x,
      (∑ j ∈ Finset.univ.erase ((equivDiscreteIdx I).symm x.1),
        (μ_l / 2) * (α (Set.projIcc 0 T hT0 s, x.2) ((equivDiscreteIdx I).symm x.1) j -
          dualOptControl h lam (Set.projIcc 0 T hT0 s, x.2)
            ((equivDiscreteIdx I).symm x.1) j) ^ 2)
      ∂((m (Set.projIcc 0 T hT0 s) :
        MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
        MeasureTheory.Measure (DiscreteIdx I × ℝ))) ≤ᵐ[volume.restrict (Set.Icc 0 T)]
      fun s ↦ ∫ x,
        (pdmpGenerator b (α + αHat) s ((equivDiscreteIdx I).symm x.1) x.2 ψ +
          (c s ((equivDiscreteIdx I).symm x.1) x.2 +
            p s ((equivDiscreteIdx I).symm x.1) x.2 * lam s +
            ∑ j : I, l (α (Set.projIcc 0 T hT0 s, x.2)
              ((equivDiscreteIdx I).symm x.1) j)))
        ∂((m (Set.projIcc 0 T hT0 s) :
          MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ)) := by
    filter_upwards [ae_hjb_smooth_verification_ge_all h lam hver hα,
      ae_restrict_mem measurableSet_Icc] with s hs_ver hs
    have hproj_s : Set.projIcc 0 T hT0 s = ⟨s, hs⟩ := Set.projIcc_of_mem hT0 hs
    have hint_x_p : Integrable (fun x : DiscreteIdx I × ℝ ↦
        p s ((equivDiscreteIdx I).symm x.1) x.2 * lam s)
        ((m (Set.projIcc 0 T hT0 s) :
          MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ)) := by
      rw [hproj_s]
      exact (integrable_of_continuousOn_Icc_supp h.theta_le
        (fun d ↦ (h.continuousOn_p _).comp (continuousOn_const.prodMk continuousOn_id)
          fun θ hθ ↦ ⟨hs, hθ⟩)
        (fun d θ hθ ↦ hMp s hs _ θ hθ) (hm.ae_mem_Icc ⟨s, hs⟩)).mul_const (lam s)
    have hint_x_gap : Integrable (fun x : DiscreteIdx I × ℝ ↦
        ∑ j ∈ Finset.univ.erase ((equivDiscreteIdx I).symm x.1),
          (μ_l / 2) * (α (Set.projIcc 0 T hT0 s, x.2) ((equivDiscreteIdx I).symm x.1) j -
            dualOptControl h lam (Set.projIcc 0 T hT0 s, x.2)
              ((equivDiscreteIdx I).symm x.1) j) ^ 2)
        ((m (Set.projIcc 0 T hT0 s) :
          MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ)) := by
      have hg := hint_gap_x s hs
      rwa [← hproj_s] at hg
    have hint_x_res : Integrable (fun x : DiscreteIdx I × ℝ ↦
        pdmpGenerator b (α + αHat) s ((equivDiscreteIdx I).symm x.1) x.2 ψ +
          (c s ((equivDiscreteIdx I).symm x.1) x.2 +
            p s ((equivDiscreteIdx I).symm x.1) x.2 * lam s +
            ∑ j : I, l (α (Set.projIcc 0 T hT0 s, x.2)
              ((equivDiscreteIdx I).symm x.1) j)))
        ((m (Set.projIcc 0 T hT0 s) :
          MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ)) := by
      have hg := hint_gen_x s hs
      have hc := hint_cost_x s hs
      rw [← hproj_s] at hg hc
      exact ((hg.add hc).add hint_x_p).congr
        (Eventually.of_forall fun x ↦ by simp only [Pi.add_apply]; ring)
    refine integral_mono_ae hint_x_gap hint_x_res ?_
    have hsupp := hm.ae_mem_Icc ⟨s, hs⟩
    rw [← hproj_s] at hsupp
    filter_upwards [hsupp] with x hx
    exact hs_ver ((equivDiscreteIdx I).symm x.1) x.2 hx
  have hle := integral_mono_ae hint_gap_s hint_res_s hmono_s
  have hdiff := trajDualCost_sub_expectHJBInit_eq_integral_res h lam hp_cont hp_bdd hver hα hm
  linarith

/-- Smooth HJB trajectory verification lower bound:
`expectHJBInit h m₀ lam ≤ trajDualCost T p l c g α m lam` for every admissible control `α` and
controlled PDMP law path `m`. -/
theorem trajDualCost_ge_expectHJBInit {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l C_p : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat) (lam : L2Interval T)
    (hp_cont : ∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2))
    (hp_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C_p)
    {ψ : ℝ → I → ℝ → ℝ} (hver : IsSmoothHJBVerifier h lam ψ)
    {α : ControlMap I T} (hα : α ∈ admissibleControlSet I T)
    {m₀ : WassersteinState I} {m : FlowLawPath I T}
    (hm : IsControlledPDMPLaw b T θ₀ θ₁ m₀ (α + αHat) m) :
    expectHJBInit h m₀ lam ≤ trajDualCost T p l c g α m lam := by
  have hgap := trajDualCost_sub_expectHJBInit_ge_quad_gap h lam hp_cont hp_bdd hver hα hm
  have hμ := h.jumpCost.pos_mu
  have hnonneg : 0 ≤ ∫ s in Set.Icc (0 : ℝ) T,
      ∫ x, (∑ j ∈ Finset.univ.erase ((equivDiscreteIdx I).symm x.1),
        (μ_l / 2) * (α (Set.projIcc 0 T h.nonneg_T s, x.2) ((equivDiscreteIdx I).symm x.1) j -
          dualOptControl h lam (Set.projIcc 0 T h.nonneg_T s, x.2)
            ((equivDiscreteIdx I).symm x.1) j) ^ 2)
        ∂((m (Set.projIcc 0 T h.nonneg_T s) :
          MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ)) := by
    refine setIntegral_nonneg measurableSet_Icc fun s _ ↦ ?_
    refine integral_nonneg fun x ↦ ?_
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (sq_nonneg _)
  linarith

/-- Smooth HJB trajectory attainment at `α = dualOptControl h lam`: when `mStar` solves the
controlled weak Kolmogorov equation for `dualOptControl h lam + αHat`,
`trajDualCost T p l c g (dualOptControl h lam) mStar lam = expectHJBInit h m₀ lam`. -/
theorem trajDualCost_eq_expectHJBInit_of_dualOptControl {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l C_p : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat) (lam : L2Interval T)
    (hp_cont : ∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2))
    (hp_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C_p)
    {ψ : ℝ → I → ℝ → ℝ} (hver : IsSmoothHJBVerifier h lam ψ)
    {m₀ : WassersteinState I} {mStar : FlowLawPath I T}
    (hm : IsControlledPDMPLaw b T θ₀ θ₁ m₀ (dualOptControl h lam + αHat) mStar) :
    trajDualCost T p l c g (dualOptControl h lam) mStar lam = expectHJBInit h m₀ lam := by
  have hdiff := trajDualCost_sub_expectHJBInit_eq_integral_res h lam hp_cont hp_bdd hver
    (dualOptControl_mem_admissibleControlSet h lam) hm
  have hzero : ∫ s in Set.Icc (0 : ℝ) T,
      ∫ x, (pdmpGenerator b (dualOptControl h lam + αHat) s
          ((equivDiscreteIdx I).symm x.1) x.2 ψ +
        (c s ((equivDiscreteIdx I).symm x.1) x.2 +
          p s ((equivDiscreteIdx I).symm x.1) x.2 * lam s +
          ∑ j : I, l (dualOptControl h lam (Set.projIcc 0 T h.nonneg_T s, x.2)
            ((equivDiscreteIdx I).symm x.1) j)))
        ∂((mStar (Set.projIcc 0 T h.nonneg_T s) :
          MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ)) = 0 := by
    have hae_s : (fun s ↦ ∫ x, (pdmpGenerator b (dualOptControl h lam + αHat) s
          ((equivDiscreteIdx I).symm x.1) x.2 ψ +
        (c s ((equivDiscreteIdx I).symm x.1) x.2 +
          p s ((equivDiscreteIdx I).symm x.1) x.2 * lam s +
          ∑ j : I, l (dualOptControl h lam (Set.projIcc 0 T h.nonneg_T s, x.2)
            ((equivDiscreteIdx I).symm x.1) j)))
        ∂((mStar (Set.projIcc 0 T h.nonneg_T s) :
          MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ))) =ᵐ[volume.restrict (Set.Icc 0 T)]
        fun _ ↦ 0 := by
      filter_upwards [ae_hjb_smooth_verification_eq_all h lam hver,
        ae_restrict_mem measurableSet_Icc] with s hs_eq hs
      have hproj_s : Set.projIcc 0 T h.nonneg_T s = ⟨s, hs⟩ := Set.projIcc_of_mem h.nonneg_T hs
      have hsupp := hm.ae_mem_Icc ⟨s, hs⟩
      rw [← hproj_s] at hsupp
      have hae_x : (fun x : DiscreteIdx I × ℝ ↦
          pdmpGenerator b (dualOptControl h lam + αHat) s ((equivDiscreteIdx I).symm x.1) x.2 ψ +
            (c s ((equivDiscreteIdx I).symm x.1) x.2 +
              p s ((equivDiscreteIdx I).symm x.1) x.2 * lam s +
              ∑ j : I, l (dualOptControl h lam (Set.projIcc 0 T h.nonneg_T s, x.2)
                ((equivDiscreteIdx I).symm x.1) j))) =ᵐ[((mStar (Set.projIcc 0 T h.nonneg_T s) :
          MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ))] fun _ ↦ 0 := by
        filter_upwards [hsupp] with x hx
        exact hs_eq ((equivDiscreteIdx I).symm x.1) x.2 hx
      rw [integral_congr_ae hae_x, integral_zero]
    rw [integral_congr_ae hae_s, integral_zero]
  linarith

end TrajectoryVerification

end Papers.arxiv_2511_01500.MeanFieldPDMP

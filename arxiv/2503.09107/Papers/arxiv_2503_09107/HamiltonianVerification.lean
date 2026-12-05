module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Gokce Dayanikli, "Modeling of
   Rumor Propagation in Large Populations with Network via Graphon Games", arXiv:2503.09107,
   https://arxiv.org/abs/2503.09107. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Set.ProjIcc
public import Papers.arxiv_2503_09107.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases

/-!
# Hamiltonian Optimality and FBODE Nash Verification

This module establishes the finite-state Pontryagin/Hamilton-Jacobi-Bellman (HJB) verification
theory for the continuum SKIR graphon rumor-propagation game under standard Lean axioms,
connecting solutions of the coupled Kolmogorov-Fokker-Planck and HJB forward-backward ordinary
differential equation (FBODE) system to continuum graphon game Nash equilibria.

## Main declarations

- `hamiltonian`: individual agent Hamiltonian pairing the controlled Markov generator row with the
  costate vector plus `runningCost`, with compartment formulas `hamiltonian_S`, `hamiltonian_K`,
  `hamiltonian_I`, and `hamiltonian_R`.
- `unconstrainedOptRate`: unconstrained first-order stationary communication rate minimizing the
  quadratic Hamiltonian over `ℝ`, with square-completion `hamiltonian_sub_at_unconstrainedOptRate`,
  global minimization `unconstrainedOptRate_unique_minimizer`, and strong convexity
  `hamiltonian_strongConvex`.
- `clampedOptRate`: `[0, Abar]`-projected optimal rate `max 0 (min Abar φ)` (matching
  `Set.projIcc 0 Abar hA φ`), with global constrained strong-convexity optimality
  `hamiltonian_clampedOptRate_add_sq_le` and uniqueness `clampedOptRate_unique_minimizer_on_Icc`.
- `hjbDrift`: negated Hamiltonian giving the backward HJB ODE drift, with explicit compartment
  identities `hjbDrift_S`, `hjbDrift_K`, `hjbDrift_I`, `hjbDrift_R`, and `hjbDrift_R_at_one`.
- `unconstrainedFeedbackProfile`, `clampedFeedbackProfile`, `IsFBODESolutionWithRate`,
  `IsClampedFBODESolution`, `IsUnconstrainedFBODESolution`, and
  `isClampedFBODESolution_iff_isUnconstrainedFBODESolution_of_mem_Icc`: continuum FBODE predicates
  and their interior equivalence.
- `sum_kolmogorovDrift_mul_eq_sum_mul_transitionRate`, `hjb_cost_sub_value_eq_integral_gap`,
  `agentCostToGo`, `clampedFBODE_value_eq_sInf_costToGo`, and
  `agentExpectedCost_eq_sInf_of_clampedFBODE`: generator duality, FTC cost-gap identity, and
  dynamic-programming value characterization.
- `isGraphonNashEquilibriumWith_of_clampedFBODE`, `isGraphonNashEquilibrium_of_clampedFBODE`,
  `isGraphonNashEquilibriumWith_of_unconstrainedFBODE`,
  `isGraphonNashEquilibrium_of_unconstrainedFBODE`: FBODE Nash verification theorems.
- `exists_unconstrainedFBODE_not_admissible`,
  `exists_unconstrainedFBODE_gt_one_bound_not_admissible`,
  `exists_pos_params_unconstrainedOptRate_neg`: standing-assumption-compliant counterexamples
  showing that the unclamped stationary rate can exit `[0, Abar]`.

## Source correspondence

Formalizes Theorem `\label{the:fbode_nash}` and its dynamic-programming proof in Section
`\label{sec:theory}`, under Assumption `\label{assu:fbode_nash}`(i).

## Formalization notes

In Theorem `\label{the:fbode_nash}` of `arXiv:2503.09107`, the candidate equilibrium communication
rate displays the unconstrained stationary point of the quadratic Hamiltonian without projecting
onto `[0, Abar]`, whereas Assumption `\label{assu:fbode_nash}`(i) restricts admissible controls to
`[0, Abar]` (and `\dot{u}^x(t, R) = 0` assumes `1 ≤ Abar` so the optimal rate in `R` is `1`). We
prove both the `[0, Abar]`-projected FBODE verification theorem and the interior unconstrained case,
together with counterexamples satisfying `HasStandingBoundsI` and `HasStandingBoundsII`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal unitInterval

namespace Papers.arxiv_2503_09107

/-! ## Agent Hamiltonian and Pointwise Quadratic Minimization -/

/-- Individual agent Hamiltonian `H(t, e, (zK, zI), u, α) = ∑ e', Q(e, e', α) u(e') + f(t, e, α)`
for meeting rates `βS`, `βK`, `βI`, forgetting rates `μK`, `μI`, regulator policies `lamK`, `lamI`,
compartment `e`, aggregates `zK`, `zI`, costate vector `u`, and communication rate `α`. -/
def hamiltonian (βS βK βI μK μI : ℝ) (lamK lamI : ℝ → ℝ) (t : ℝ) (e : SKIRState)
    (zK zI : ℝ) (u : SKIRState → ℝ) (α : ℝ) : ℝ :=
  ∑ e' : SKIRState, transitionRate βS βK βI μK μI α zK zI e e' * u e' + runningCost lamK lamI t e α

/-- Defining equality for `hamiltonian`. -/
theorem hamiltonian_def (βS βK βI μK μI : ℝ) (lamK lamI : ℝ → ℝ) (t : ℝ) (e : SKIRState)
    (zK zI : ℝ) (u : SKIRState → ℝ) (α : ℝ) :
    hamiltonian βS βK βI μK μI lamK lamI t e zK zI u α =
      ∑ e' : SKIRState, transitionRate βS βK βI μK μI α zK zI e e' * u e' +
        runningCost lamK lamI t e α := rfl

/-- Explicit Hamiltonian formula in state `S`. -/
@[simp, grind =]
theorem hamiltonian_S (βS βK βI μK μI : ℝ) (lamK lamI : ℝ → ℝ) (t zK zI : ℝ)
    (u : SKIRState → ℝ) (α : ℝ) :
    hamiltonian βS βK βI μK μI lamK lamI t .S zK zI u α =
      βS * α * zK * (u .K - u .S) + βS * α * zI * (u .I - u .S) + (1 / 2 : ℝ) * (1 - α) ^ 2 := by
  rw [hamiltonian_def, SKIRState.sum_eq]; simp; ring

/-- Explicit Hamiltonian formula in state `K`. -/
@[simp, grind =]
theorem hamiltonian_K (βS βK βI μK μI : ℝ) (lamK lamI : ℝ → ℝ) (t zK zI : ℝ)
    (u : SKIRState → ℝ) (α : ℝ) :
    hamiltonian βS βK βI μK μI lamK lamI t .K zK zI u α =
      βK * α * zI * (u .I - u .K) + μK * (u .R - u .K) - lamK t + (1 / 2 : ℝ) * (1 - α) ^ 2 := by
  rw [hamiltonian_def, SKIRState.sum_eq]; simp; ring

/-- Explicit Hamiltonian formula in state `I`. -/
@[simp, grind =]
theorem hamiltonian_I (βS βK βI μK μI : ℝ) (lamK lamI : ℝ → ℝ) (t zK zI : ℝ)
    (u : SKIRState → ℝ) (α : ℝ) :
    hamiltonian βS βK βI μK μI lamK lamI t .I zK zI u α =
      βI * α * zK * (u .K - u .I) + μI * (u .R - u .I) +
        (1 / 2 : ℝ) * (lamI t - α) ^ 2 + (1 / 2 : ℝ) * (1 - α) ^ 2 := by
  rw [hamiltonian_def, SKIRState.sum_eq]; simp; ring

/-- Explicit Hamiltonian formula in absorbing state `R`. -/
@[simp, grind =]
theorem hamiltonian_R (βS βK βI μK μI : ℝ) (lamK lamI : ℝ → ℝ) (t zK zI : ℝ)
    (u : SKIRState → ℝ) (α : ℝ) :
    hamiltonian βS βK βI μK μI lamK lamI t .R zK zI u α = (1 / 2 : ℝ) * (1 - α) ^ 2 := by
  rw [hamiltonian_def, SKIRState.sum_eq]; simp

/-- Unconstrained first-order stationary communication rate minimizing `α ↦ hamiltonian ... α`
over `ℝ` in each compartment `e`. -/
def unconstrainedOptRate (βS βK βI : ℝ) (lamI : ℝ → ℝ) (t : ℝ) (e : SKIRState)
    (zK zI : ℝ) (u : SKIRState → ℝ) : ℝ :=
  match e with
  | .S => 1 + βS * zK * (u .S - u .K) + βS * zI * (u .S - u .I)
  | .K => 1 + βK * zI * (u .K - u .I)
  | .I => (1 / 2 : ℝ) * (lamI t + 1 + βI * zK * (u .I - u .K))
  | .R => 1

/-- Defining equality for `unconstrainedOptRate`. -/
theorem unconstrainedOptRate_def (βS βK βI : ℝ) (lamI : ℝ → ℝ) (t : ℝ) (e : SKIRState)
    (zK zI : ℝ) (u : SKIRState → ℝ) :
    unconstrainedOptRate βS βK βI lamI t e zK zI u =
      match e with
      | .S => 1 + βS * zK * (u .S - u .K) + βS * zI * (u .S - u .I)
      | .K => 1 + βK * zI * (u .K - u .I)
      | .I => (1 / 2 : ℝ) * (lamI t + 1 + βI * zK * (u .I - u .K))
      | .R => 1 := rfl

/-- Unconstrained stationary communication rate in state `S`. -/
@[simp, grind =]
theorem unconstrainedOptRate_S (βS βK βI : ℝ) (lamI : ℝ → ℝ) (t zK zI : ℝ) (u : SKIRState → ℝ) :
    unconstrainedOptRate βS βK βI lamI t .S zK zI u =
      1 + βS * zK * (u .S - u .K) + βS * zI * (u .S - u .I) := rfl

/-- Unconstrained stationary communication rate in state `K`. -/
@[simp, grind =]
theorem unconstrainedOptRate_K (βS βK βI : ℝ) (lamI : ℝ → ℝ) (t zK zI : ℝ) (u : SKIRState → ℝ) :
    unconstrainedOptRate βS βK βI lamI t .K zK zI u = 1 + βK * zI * (u .K - u .I) := rfl

/-- Unconstrained stationary communication rate in state `I`. -/
@[simp, grind =]
theorem unconstrainedOptRate_I (βS βK βI : ℝ) (lamI : ℝ → ℝ) (t zK zI : ℝ) (u : SKIRState → ℝ) :
    unconstrainedOptRate βS βK βI lamI t .I zK zI u =
      (1 / 2 : ℝ) * (lamI t + 1 + βI * zK * (u .I - u .K)) := rfl

/-- Unconstrained stationary communication rate in state `R`. -/
@[simp, grind =]
theorem unconstrainedOptRate_R (βS βK βI : ℝ) (lamI : ℝ → ℝ) (t zK zI : ℝ) (u : SKIRState → ℝ) :
    unconstrainedOptRate βS βK βI lamI t .R zK zI u = 1 := rfl

/-- Exact completion of the square for `hamiltonian` around `unconstrainedOptRate`, with curvature
`1` in state `I` and `1 / 2` in states `S`, `K`, and `R`. -/
theorem hamiltonian_sub_at_unconstrainedOptRate (βS βK βI μK μI : ℝ) (lamK lamI : ℝ → ℝ)
    (t : ℝ) (e : SKIRState) (zK zI : ℝ) (u : SKIRState → ℝ) (α : ℝ) :
    hamiltonian βS βK βI μK μI lamK lamI t e zK zI u α -
        hamiltonian βS βK βI μK μI lamK lamI t e zK zI u
          (unconstrainedOptRate βS βK βI lamI t e zK zI u) =
      (if e = .I then (1 : ℝ) else 1 / 2) *
        (α - unconstrainedOptRate βS βK βI lamI t e zK zI u) ^ 2 := by
  cases e <;> simp <;> ring

/-- Exact square completion in compartments `e ≠ .I` (`S`, `K`, `R`), with coefficient `1 / 2`. -/
theorem hamiltonian_sub_at_unconstrainedOptRate_of_ne_I (βS βK βI μK μI : ℝ)
    (lamK lamI : ℝ → ℝ) (t : ℝ) {e : SKIRState} (he : e ≠ .I) (zK zI : ℝ)
    (u : SKIRState → ℝ) (α : ℝ) :
    hamiltonian βS βK βI μK μI lamK lamI t e zK zI u α -
        hamiltonian βS βK βI μK μI lamK lamI t e zK zI u
          (unconstrainedOptRate βS βK βI lamI t e zK zI u) =
      (1 / 2 : ℝ) * (α - unconstrainedOptRate βS βK βI lamI t e zK zI u) ^ 2 := by
  rw [hamiltonian_sub_at_unconstrainedOptRate, ite_eq_right he]

/-- Exact square completion in compartment `I`, with coefficient `1`. -/
theorem hamiltonian_sub_at_unconstrainedOptRate_I (βS βK βI μK μI : ℝ)
    (lamK lamI : ℝ → ℝ) (t zK zI : ℝ) (u : SKIRState → ℝ) (α : ℝ) :
    hamiltonian βS βK βI μK μI lamK lamI t .I zK zI u α -
        hamiltonian βS βK βI μK μI lamK lamI t .I zK zI u
          (unconstrainedOptRate βS βK βI lamI t .I zK zI u) =
      (α - unconstrainedOptRate βS βK βI lamI t .I zK zI u) ^ 2 := by
  simpa using hamiltonian_sub_at_unconstrainedOptRate βS βK βI μK μI lamK lamI t .I zK zI u α

/-- Quantitative unconstrained optimality of `unconstrainedOptRate` with `1`-strong convexity
gap `(1 / 2) * (α - φ) ^ 2`. -/
theorem hamiltonian_unconstrainedOptRate_add_sq_le (βS βK βI μK μI : ℝ) (lamK lamI : ℝ → ℝ)
    (t : ℝ) (e : SKIRState) (zK zI : ℝ) (u : SKIRState → ℝ) (α : ℝ) :
    hamiltonian βS βK βI μK μI lamK lamI t e zK zI u
        (unconstrainedOptRate βS βK βI lamI t e zK zI u) +
      (1 / 2 : ℝ) * (α - unconstrainedOptRate βS βK βI lamI t e zK zI u) ^ 2 ≤
      hamiltonian βS βK βI μK μI lamK lamI t e zK zI u α := by
  have hsub := hamiltonian_sub_at_unconstrainedOptRate βS βK βI μK μI lamK lamI t e zK zI u α
  have hc : (1 / 2 : ℝ) ≤ if e = .I then (1 : ℝ) else 1 / 2 := by split_ifs <;> norm_num
  nlinarith [sq_nonneg (α - unconstrainedOptRate βS βK βI lamI t e zK zI u)]

/-- Global unconstrained optimality of `unconstrainedOptRate` over `ℝ`. -/
theorem hamiltonian_ge_at_unconstrainedOptRate (βS βK βI μK μI : ℝ) (lamK lamI : ℝ → ℝ)
    (t : ℝ) (e : SKIRState) (zK zI : ℝ) (u : SKIRState → ℝ) (α : ℝ) :
    hamiltonian βS βK βI μK μI lamK lamI t e zK zI u
        (unconstrainedOptRate βS βK βI lamI t e zK zI u) ≤
      hamiltonian βS βK βI μK μI lamK lamI t e zK zI u α := by
  linarith [hamiltonian_unconstrainedOptRate_add_sq_le βS βK βI μK μI lamK lamI t e zK zI u α,
    sq_nonneg (α - unconstrainedOptRate βS βK βI lamI t e zK zI u)]

/-- `unconstrainedOptRate` is the unique global minimizer of `α ↦ hamiltonian ... α` on `ℝ`. -/
theorem unconstrainedOptRate_unique_minimizer (βS βK βI μK μI : ℝ) (lamK lamI : ℝ → ℝ)
    (t : ℝ) (e : SKIRState) (zK zI : ℝ) (u : SKIRState → ℝ) (α : ℝ) :
    hamiltonian βS βK βI μK μI lamK lamI t e zK zI u α ≤
      hamiltonian βS βK βI μK μI lamK lamI t e zK zI u
        (unconstrainedOptRate βS βK βI lamI t e zK zI u) ↔
      α = unconstrainedOptRate βS βK βI lamI t e zK zI u := by
  refine ⟨fun hle ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  have h := hamiltonian_unconstrainedOptRate_add_sq_le βS βK βI μK μI lamK lamI t e zK zI u α
  have hsq : (α - unconstrainedOptRate βS βK βI lamI t e zK zI u) ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

/-- `1`-strong convexity of `α ↦ hamiltonian ... α` along any convex combination. -/
theorem hamiltonian_strongConvex (βS βK βI μK μI : ℝ) (lamK lamI : ℝ → ℝ) (t : ℝ)
    (e : SKIRState) (zK zI : ℝ) (u : SKIRState → ℝ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (α₁ α₂ : ℝ) :
    hamiltonian βS βK βI μK μI lamK lamI t e zK zI u ((1 - θ) * α₁ + θ * α₂) +
      (1 / 2 : ℝ) * θ * (1 - θ) * (α₁ - α₂) ^ 2 ≤
      (1 - θ) * hamiltonian βS βK βI μK μI lamK lamI t e zK zI u α₁ +
        θ * hamiltonian βS βK βI μK μI lamK lamI t e zK zI u α₂ := by
  let φ := unconstrainedOptRate βS βK βI lamI t e zK zI u
  let H₀ := hamiltonian βS βK βI μK μI lamK lamI t e zK zI u φ
  let c : ℝ := if e = .I then 1 else 1 / 2
  have h1 : hamiltonian βS βK βI μK μI lamK lamI t e zK zI u α₁ = H₀ + c * (α₁ - φ) ^ 2 := by
    linarith [hamiltonian_sub_at_unconstrainedOptRate βS βK βI μK μI lamK lamI t e zK zI u α₁]
  have h2 : hamiltonian βS βK βI μK μI lamK lamI t e zK zI u α₂ = H₀ + c * (α₂ - φ) ^ 2 := by
    linarith [hamiltonian_sub_at_unconstrainedOptRate βS βK βI μK μI lamK lamI t e zK zI u α₂]
  have h3 : hamiltonian βS βK βI μK μI lamK lamI t e zK zI u ((1 - θ) * α₁ + θ * α₂) =
      H₀ + c * ((1 - θ) * α₁ + θ * α₂ - φ) ^ 2 := by
    linarith [hamiltonian_sub_at_unconstrainedOptRate βS βK βI μK μI lamK lamI t e zK zI u
      ((1 - θ) * α₁ + θ * α₂)]
  have hid : (1 - θ) * (H₀ + c * (α₁ - φ) ^ 2) + θ * (H₀ + c * (α₂ - φ) ^ 2) -
      (H₀ + c * ((1 - θ) * α₁ + θ * α₂ - φ) ^ 2) = c * (θ * (1 - θ) * (α₁ - α₂) ^ 2) := by ring
  have hc : (1 / 2 : ℝ) ≤ c := by
    change (1 / 2 : ℝ) ≤ if e = .I then (1 : ℝ) else 1 / 2; split_ifs <;> norm_num
  have hnn : 0 ≤ θ * (1 - θ) * (α₁ - α₂) ^ 2 :=
    mul_nonneg (mul_nonneg hθ.1 (sub_nonneg.mpr hθ.2)) (sq_nonneg _)
  rw [h1, h2, h3]; nlinarith

/-- `[0, Abar]`-projected optimal communication rate obtained by clamping `unconstrainedOptRate`
onto the admissible control interval `[0, Abar]`. -/
def clampedOptRate (Abar βS βK βI : ℝ) (lamI : ℝ → ℝ) (t : ℝ) (e : SKIRState)
    (zK zI : ℝ) (u : SKIRState → ℝ) : ℝ :=
  max 0 (min Abar (unconstrainedOptRate βS βK βI lamI t e zK zI u))

/-- Defining equality for `clampedOptRate`. -/
theorem clampedOptRate_def (Abar βS βK βI : ℝ) (lamI : ℝ → ℝ) (t : ℝ) (e : SKIRState)
    (zK zI : ℝ) (u : SKIRState → ℝ) :
    clampedOptRate Abar βS βK βI lamI t e zK zI u =
      max 0 (min Abar (unconstrainedOptRate βS βK βI lamI t e zK zI u)) := rfl

/-- `clampedOptRate` coincides definitionally with `Set.projIcc 0 Abar hA` applied to
`unconstrainedOptRate`. -/
theorem clampedOptRate_eq_coe_projIcc {Abar : ℝ} (hA : 0 ≤ Abar) (βS βK βI : ℝ)
    (lamI : ℝ → ℝ) (t : ℝ) (e : SKIRState) (zK zI : ℝ) (u : SKIRState → ℝ) :
    clampedOptRate Abar βS βK βI lamI t e zK zI u =
      (Set.projIcc 0 Abar hA (unconstrainedOptRate βS βK βI lamI t e zK zI u) : ℝ) := rfl

/-- `clampedOptRate` is always nonnegative. -/
theorem clampedOptRate_nonneg (Abar βS βK βI : ℝ) (lamI : ℝ → ℝ) (t : ℝ) (e : SKIRState)
    (zK zI : ℝ) (u : SKIRState → ℝ) :
    0 ≤ clampedOptRate Abar βS βK βI lamI t e zK zI u :=
  le_max_left 0 _

/-- Whenever `0 ≤ Abar`, `clampedOptRate` lies in `Icc 0 Abar`. -/
theorem clampedOptRate_mem_Icc {Abar : ℝ} (hA : 0 ≤ Abar) (βS βK βI : ℝ) (lamI : ℝ → ℝ)
    (t : ℝ) (e : SKIRState) (zK zI : ℝ) (u : SKIRState → ℝ) :
    clampedOptRate Abar βS βK βI lamI t e zK zI u ∈ Icc 0 Abar :=
  ⟨le_max_left _ _, max_le hA (min_le_left _ _)⟩

/-- Whenever `0 ≤ Abar`, `clampedOptRate` equals `unconstrainedOptRate` iff `unconstrainedOptRate`
lies in `Icc 0 Abar`. -/
theorem clampedOptRate_eq_unconstrainedOptRate {Abar : ℝ} (hA : 0 ≤ Abar) (βS βK βI : ℝ)
    (lamI : ℝ → ℝ) (t : ℝ) (e : SKIRState) (zK zI : ℝ) (u : SKIRState → ℝ) :
    clampedOptRate Abar βS βK βI lamI t e zK zI u =
      unconstrainedOptRate βS βK βI lamI t e zK zI u ↔
      unconstrainedOptRate βS βK βI lamI t e zK zI u ∈ Icc 0 Abar := by
  refine ⟨fun heq ↦ heq ▸ clampedOptRate_mem_Icc hA βS βK βI lamI t e zK zI u, fun hmem ↦ ?_⟩
  rw [clampedOptRate_def, min_eq_right hmem.2, max_eq_right hmem.1]

private lemma clamp_variational_ineq {Abar φ α : ℝ} (hA : 0 ≤ Abar) (hα : α ∈ Icc 0 Abar) :
    0 ≤ (α - max 0 (min Abar φ)) * (max 0 (min Abar φ) - φ) := by
  rcases lt_or_ge φ 0 with hφ0 | hφ0
  · rw [min_eq_right (hφ0.le.trans hA), max_eq_left hφ0.le]
    exact mul_nonneg (by linarith [hα.1]) (by linarith)
  · rcases le_or_gt φ Abar with hφA | hφA
    · rw [min_eq_right hφA, max_eq_right hφ0, sub_self, mul_zero]
    · rw [min_eq_left hφA.le, max_eq_right hA]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hα.2]) (by linarith)

/-- Global constrained optimality of `clampedOptRate` on `Icc 0 Abar` with quantitative `1`-strong
convexity gap `(1 / 2) * (α - clampedOptRate ...) ^ 2`. -/
theorem hamiltonian_clampedOptRate_add_sq_le {Abar : ℝ} (hA : 0 ≤ Abar)
    (βS βK βI μK μI : ℝ) (lamK lamI : ℝ → ℝ) (t : ℝ) (e : SKIRState) (zK zI : ℝ)
    (u : SKIRState → ℝ) {α : ℝ} (hα : α ∈ Icc 0 Abar) :
    hamiltonian βS βK βI μK μI lamK lamI t e zK zI u
        (clampedOptRate Abar βS βK βI lamI t e zK zI u) +
      (1 / 2 : ℝ) * (α - clampedOptRate Abar βS βK βI lamI t e zK zI u) ^ 2 ≤
      hamiltonian βS βK βI μK μI lamK lamI t e zK zI u α := by
  let φ := unconstrainedOptRate βS βK βI lamI t e zK zI u
  let proj := clampedOptRate Abar βS βK βI lamI t e zK zI u
  let c : ℝ := if e = .I then 1 else 1 / 2
  have h1 := hamiltonian_sub_at_unconstrainedOptRate βS βK βI μK μI lamK lamI t e zK zI u α
  have h2 := hamiltonian_sub_at_unconstrainedOptRate βS βK βI μK μI lamK lamI t e zK zI u proj
  have hdiff : hamiltonian βS βK βI μK μI lamK lamI t e zK zI u α -
      hamiltonian βS βK βI μK μI lamK lamI t e zK zI u proj =
      c * ((α - φ) ^ 2 - (proj - φ) ^ 2) := by
    change _ = (if e = .I then (1 : ℝ) else 1 / 2) *
      ((α - unconstrainedOptRate βS βK βI lamI t e zK zI u) ^ 2 -
        (proj - unconstrainedOptRate βS βK βI lamI t e zK zI u) ^ 2)
    linarith
  have hvar : 0 ≤ (α - proj) * (proj - φ) := clamp_variational_ineq hA hα
  have hsq_id : (α - φ) ^ 2 - (proj - φ) ^ 2 =
      (α - proj) ^ 2 + 2 * ((α - proj) * (proj - φ)) := by ring
  have hc : (1 / 2 : ℝ) ≤ c := by
    change (1 / 2 : ℝ) ≤ if e = .I then (1 : ℝ) else 1 / 2; split_ifs <;> norm_num
  nlinarith [sq_nonneg (α - proj)]

/-- Global constrained optimality of `clampedOptRate` over all `α ∈ Icc 0 Abar`. -/
theorem hamiltonian_clampedOptRate_le {Abar : ℝ} (hA : 0 ≤ Abar)
    (βS βK βI μK μI : ℝ) (lamK lamI : ℝ → ℝ) (t : ℝ) (e : SKIRState) (zK zI : ℝ)
    (u : SKIRState → ℝ) {α : ℝ} (hα : α ∈ Icc 0 Abar) :
    hamiltonian βS βK βI μK μI lamK lamI t e zK zI u
        (clampedOptRate Abar βS βK βI lamI t e zK zI u) ≤
      hamiltonian βS βK βI μK μI lamK lamI t e zK zI u α := by
  linarith [hamiltonian_clampedOptRate_add_sq_le hA βS βK βI μK μI lamK lamI t e zK zI u hα,
    sq_nonneg (α - clampedOptRate Abar βS βK βI lamI t e zK zI u)]

/-- `clampedOptRate` is the unique minimizer of `α ↦ hamiltonian ... α` over `α ∈ Icc 0 Abar`. -/
theorem clampedOptRate_unique_minimizer_on_Icc {Abar : ℝ} (hA : 0 ≤ Abar)
    (βS βK βI μK μI : ℝ) (lamK lamI : ℝ → ℝ) (t : ℝ) (e : SKIRState) (zK zI : ℝ)
    (u : SKIRState → ℝ) {α : ℝ} (hα : α ∈ Icc 0 Abar) :
    hamiltonian βS βK βI μK μI lamK lamI t e zK zI u α ≤
      hamiltonian βS βK βI μK μI lamK lamI t e zK zI u
        (clampedOptRate Abar βS βK βI lamI t e zK zI u) ↔
      α = clampedOptRate Abar βS βK βI lamI t e zK zI u := by
  refine ⟨fun hle ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  have h := hamiltonian_clampedOptRate_add_sq_le hA βS βK βI μK μI lamK lamI t e zK zI u hα
  have hsq : (α - clampedOptRate Abar βS βK βI lamI t e zK zI u) ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

private lemma abs_clamp_sub_le (Abar a b : ℝ) :
    |max 0 (min Abar a) - max 0 (min Abar b)| ≤ |a - b| := by
  have hmin : ∀ x y : ℝ, |min Abar x - min Abar y| ≤ |x - y| := fun x y ↦ by
    rcases le_total Abar x with hx | hx <;> rcases le_total Abar y with hy | hy
    · rw [min_eq_left hx, min_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left hx, min_eq_right hy, abs_le]
      exact ⟨by linarith [abs_nonneg (x - y)], by linarith [le_abs_self (x - y)]⟩
    · rw [min_eq_right hx, min_eq_left hy, abs_le]
      exact ⟨by linarith [neg_abs_le (x - y)], by linarith [abs_nonneg (x - y)]⟩
    · rw [min_eq_right hx, min_eq_right hy]
  have hmax : ∀ x y : ℝ, |max 0 x - max 0 y| ≤ |x - y| := fun x y ↦ by
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, abs_le]
      exact ⟨by linarith [abs_nonneg (x - y)], by linarith [le_abs_self (x - y)]⟩
    · rw [max_eq_left hx, max_eq_right hy, abs_le]
      exact ⟨by linarith [neg_abs_le (x - y)], by linarith [abs_nonneg (x - y)]⟩
    · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
  exact (hmax _ _).trans (hmin a b)

/-- Clamping onto `[0, Abar]` is nonexpansive with respect to `unconstrainedOptRate`. -/
theorem abs_clampedOptRate_sub_le (Abar βS₁ βK₁ βI₁ βS₂ βK₂ βI₂ : ℝ)
    (lamI₁ lamI₂ : ℝ → ℝ) (t₁ t₂ : ℝ) (e₁ e₂ : SKIRState) (zK₁ zI₁ zK₂ zI₂ : ℝ)
    (u₁ u₂ : SKIRState → ℝ) :
    |clampedOptRate Abar βS₁ βK₁ βI₁ lamI₁ t₁ e₁ zK₁ zI₁ u₁ -
        clampedOptRate Abar βS₂ βK₂ βI₂ lamI₂ t₂ e₂ zK₂ zI₂ u₂| ≤
      |unconstrainedOptRate βS₁ βK₁ βI₁ lamI₁ t₁ e₁ zK₁ zI₁ u₁ -
        unconstrainedOptRate βS₂ βK₂ βI₂ lamI₂ t₂ e₂ zK₂ zI₂ u₂| :=
  abs_clamp_sub_le Abar _ _

/-! ## Backward HJB Drift and Compartment Identities -/

/-- Backward HJB ODE right-hand side `-H(t, e, (zK, zI), u, φ)` evaluated at candidate rate `φ`. -/
def hjbDrift (βS βK βI μK μI : ℝ) (lamK lamI : ℝ → ℝ) (t : ℝ) (e : SKIRState)
    (zK zI : ℝ) (u : SKIRState → ℝ) (φ : ℝ) : ℝ :=
  -hamiltonian βS βK βI μK μI lamK lamI t e zK zI u φ

/-- Defining equality for `hjbDrift`. -/
theorem hjbDrift_def (βS βK βI μK μI : ℝ) (lamK lamI : ℝ → ℝ) (t : ℝ) (e : SKIRState)
    (zK zI : ℝ) (u : SKIRState → ℝ) (φ : ℝ) :
    hjbDrift βS βK βI μK μI lamK lamI t e zK zI u φ =
      -hamiltonian βS βK βI μK μI lamK lamI t e zK zI u φ := rfl

/-- Explicit backward HJB drift in compartment `S`. -/
@[simp, grind =]
theorem hjbDrift_S (βS βK βI μK μI : ℝ) (lamK lamI : ℝ → ℝ) (t zK zI : ℝ)
    (u : SKIRState → ℝ) (φ : ℝ) :
    hjbDrift βS βK βI μK μI lamK lamI t .S zK zI u φ =
      βS * φ * zK * (u .S - u .K) - (1 / 2 : ℝ) * (1 - φ) ^ 2 +
        βS * φ * zI * (u .S - u .I) := by
  rw [hjbDrift_def, hamiltonian_S]; ring

/-- Explicit backward HJB drift in compartment `K`. -/
@[simp, grind =]
theorem hjbDrift_K (βS βK βI μK μI : ℝ) (lamK lamI : ℝ → ℝ) (t zK zI : ℝ)
    (u : SKIRState → ℝ) (φ : ℝ) :
    hjbDrift βS βK βI μK μI lamK lamI t .K zK zI u φ =
      βK * φ * zI * (u .K - u .I) + μK * (u .K - u .R) + lamK t -
        (1 / 2 : ℝ) * (1 - φ) ^ 2 := by
  rw [hjbDrift_def, hamiltonian_K]; ring

/-- Explicit backward HJB drift in compartment `I`. -/
@[simp, grind =]
theorem hjbDrift_I (βS βK βI μK μI : ℝ) (lamK lamI : ℝ → ℝ) (t zK zI : ℝ)
    (u : SKIRState → ℝ) (φ : ℝ) :
    hjbDrift βS βK βI μK μI lamK lamI t .I zK zI u φ =
      βI * φ * zK * (u .I - u .K) + μI * (u .I - u .R) -
        (1 / 2 : ℝ) * (1 - φ) ^ 2 - (1 / 2 : ℝ) * (lamI t - φ) ^ 2 := by
  rw [hjbDrift_def, hamiltonian_I]; ring

/-- Explicit backward HJB drift in absorbing compartment `R`. -/
@[simp, grind =]
theorem hjbDrift_R (βS βK βI μK μI : ℝ) (lamK lamI : ℝ → ℝ) (t zK zI : ℝ)
    (u : SKIRState → ℝ) (φ : ℝ) :
    hjbDrift βS βK βI μK μI lamK lamI t .R zK zI u φ = -(1 / 2 : ℝ) * (1 - φ) ^ 2 := by
  rw [hjbDrift_def, hamiltonian_R]; ring

/-- At communication rate `φ = 1`, the backward HJB drift in state `R` vanishes. -/
theorem hjbDrift_R_at_one (βS βK βI μK μI : ℝ) (lamK lamI : ℝ → ℝ) (t zK zI : ℝ)
    (u : SKIRState → ℝ) :
    hjbDrift βS βK βI μK μI lamK lamI t .R zK zI u 1 = 0 := by simp

/-- Whenever `1 ≤ Abar`, the `[0, Abar]`-clamped optimal control in state `R` equals `1` and the
HJB drift in state `R` vanishes. -/
theorem hjbDrift_R_clamped_of_one_le {Abar : ℝ} (hA : 1 ≤ Abar) (βS βK βI μK μI : ℝ)
    (lamK lamI : ℝ → ℝ) (t zK zI : ℝ) (u : SKIRState → ℝ) :
    hjbDrift βS βK βI μK μI lamK lamI t .R zK zI u
        (clampedOptRate Abar βS βK βI lamI t .R zK zI u) = 0 := by
  rw [clampedOptRate_def, unconstrainedOptRate_R, min_eq_right hA, max_eq_right zero_le_one,
    hjbDrift_R_at_one]

/-! ## Continuum Coupled FBODE System and Trajectory Congruence -/

/-- Unconstrained candidate feedback strategy profile induced by costate `u` and aggregates
`(zK, zI)` in `G`. -/
def unconstrainedFeedbackProfile (G : GraphonRumorGame) (u : I → ℝ → SKIRState → ℝ)
    (zK zI : I → ℝ → ℝ) (x : I) (t : ℝ) (e : SKIRState) : ℝ :=
  unconstrainedOptRate (G.βS x) (G.βK x) (G.βI x) G.lamI t e (zK x t) (zI x t) (u x t)

/-- Defining equality for `unconstrainedFeedbackProfile`. -/
theorem unconstrainedFeedbackProfile_def (G : GraphonRumorGame) (u : I → ℝ → SKIRState → ℝ)
    (zK zI : I → ℝ → ℝ) (x : I) (t : ℝ) (e : SKIRState) :
    unconstrainedFeedbackProfile G u zK zI x t e =
      unconstrainedOptRate (G.βS x) (G.βK x) (G.βI x) G.lamI t e (zK x t) (zI x t) (u x t) :=
  rfl

/-- `[0, G.controlBound]`-projected equilibrium feedback strategy profile induced by costate `u`
and aggregates `(zK, zI)` in `G`. -/
def clampedFeedbackProfile (G : GraphonRumorGame) (u : I → ℝ → SKIRState → ℝ)
    (zK zI : I → ℝ → ℝ) (x : I) (t : ℝ) (e : SKIRState) : ℝ :=
  clampedOptRate G.controlBound (G.βS x) (G.βK x) (G.βI x) G.lamI t e (zK x t) (zI x t) (u x t)

/-- Defining equality for `clampedFeedbackProfile`. -/
theorem clampedFeedbackProfile_def (G : GraphonRumorGame) (u : I → ℝ → SKIRState → ℝ)
    (zK zI : I → ℝ → ℝ) (x : I) (t : ℝ) (e : SKIRState) :
    clampedFeedbackProfile G u zK zI x t e =
      clampedOptRate G.controlBound (G.βS x) (G.βK x) (G.βI x) G.lamI t e
        (zK x t) (zI x t) (u x t) := rfl

/-- Continuum coupled forward-backward KFP-HJB ODE system for `G` driven by a feedback rate profile
`φ`, coupling costates `u`, simplex distributions `p`, and graphon aggregates `(zK, zI)` on
`[0, G.horizon]`. -/
def IsFBODESolutionWithRate (G : GraphonRumorGame) (φ : I → ℝ → SKIRState → ℝ)
    (u p : I → ℝ → SKIRState → ℝ) (zK zI : I → ℝ → ℝ) : Prop :=
  (∀ x e, ContinuousOn (fun t ↦ u x t e) (Icc 0 G.horizon)) ∧
  (∀ x e, ContinuousOn (fun t ↦ p x t e) (Icc 0 G.horizon)) ∧
  (∀ x, ContinuousOn (zK x) (Icc 0 G.horizon) ∧ ContinuousOn (zI x) (Icc 0 G.horizon)) ∧
  (∀ t ∈ Icc 0 G.horizon, ∀ e,
    Measurable (fun x ↦ u x t e) ∧ Measurable (fun x ↦ p x t e)) ∧
  (∀ t ∈ Icc 0 G.horizon, Measurable (fun x ↦ zK x t) ∧ Measurable (fun x ↦ zI x t)) ∧
  (∀ x, ∀ t ∈ Icc 0 G.horizon, IsStateDist (p x t)) ∧
  (∀ x, IsAgentStateTrajectory G x (zK x) (zI x) (φ x) (p x)) ∧
  (∀ x e, u x G.horizon e = terminalCost (G.terminalPenalty x) e) ∧
  (∀ x, ∀ t ∈ Ioo 0 G.horizon, ∀ e,
    HasDerivAt (fun s ↦ u x s e)
      (hjbDrift (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x) G.lamK G.lamI t e
        (zK x t) (zI x t) (u x t) (φ x t e)) t) ∧
  (∀ x, ∀ t ∈ Icc 0 G.horizon, zI x t = graphonAggregateI G.graphon φ p t x) ∧
  (∀ x, ∀ t ∈ Icc 0 G.horizon, zK x t = graphonAggregateK G.graphon φ p t x)

/-- Defining equality for `IsFBODESolutionWithRate`. -/
theorem isFBODESolutionWithRate_def (G : GraphonRumorGame) (φ : I → ℝ → SKIRState → ℝ)
    (u p : I → ℝ → SKIRState → ℝ) (zK zI : I → ℝ → ℝ) :
    IsFBODESolutionWithRate G φ u p zK zI =
      ((∀ x e, ContinuousOn (fun t ↦ u x t e) (Icc 0 G.horizon)) ∧
      (∀ x e, ContinuousOn (fun t ↦ p x t e) (Icc 0 G.horizon)) ∧
      (∀ x, ContinuousOn (zK x) (Icc 0 G.horizon) ∧ ContinuousOn (zI x) (Icc 0 G.horizon)) ∧
      (∀ t ∈ Icc 0 G.horizon, ∀ e,
        Measurable (fun x ↦ u x t e) ∧ Measurable (fun x ↦ p x t e)) ∧
      (∀ t ∈ Icc 0 G.horizon, Measurable (fun x ↦ zK x t) ∧ Measurable (fun x ↦ zI x t)) ∧
      (∀ x, ∀ t ∈ Icc 0 G.horizon, IsStateDist (p x t)) ∧
      (∀ x, IsAgentStateTrajectory G x (zK x) (zI x) (φ x) (p x)) ∧
      (∀ x e, u x G.horizon e = terminalCost (G.terminalPenalty x) e) ∧
      (∀ x, ∀ t ∈ Ioo 0 G.horizon, ∀ e,
        HasDerivAt (fun s ↦ u x s e)
          (hjbDrift (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x) G.lamK G.lamI t e
            (zK x t) (zI x t) (u x t) (φ x t e)) t) ∧
      (∀ x, ∀ t ∈ Icc 0 G.horizon, zI x t = graphonAggregateI G.graphon φ p t x) ∧
      (∀ x, ∀ t ∈ Icc 0 G.horizon, zK x t = graphonAggregateK G.graphon φ p t x)) := rfl

/-- Continuum FBODE solution driven by `clampedFeedbackProfile G u zK zI`. -/
def IsClampedFBODESolution (G : GraphonRumorGame) (u p : I → ℝ → SKIRState → ℝ)
    (zK zI : I → ℝ → ℝ) : Prop :=
  IsFBODESolutionWithRate G (clampedFeedbackProfile G u zK zI) u p zK zI

/-- Defining equality for `IsClampedFBODESolution`. -/
theorem isClampedFBODESolution_def (G : GraphonRumorGame) (u p : I → ℝ → SKIRState → ℝ)
    (zK zI : I → ℝ → ℝ) :
    IsClampedFBODESolution G u p zK zI =
      IsFBODESolutionWithRate G (clampedFeedbackProfile G u zK zI) u p zK zI := rfl

/-- Continuum FBODE solution driven by `unconstrainedFeedbackProfile G u zK zI`. -/
def IsUnconstrainedFBODESolution (G : GraphonRumorGame) (u p : I → ℝ → SKIRState → ℝ)
    (zK zI : I → ℝ → ℝ) : Prop :=
  IsFBODESolutionWithRate G (unconstrainedFeedbackProfile G u zK zI) u p zK zI

/-- Defining equality for `IsUnconstrainedFBODESolution`. -/
theorem isUnconstrainedFBODESolution_def (G : GraphonRumorGame) (u p : I → ℝ → SKIRState → ℝ)
    (zK zI : I → ℝ → ℝ) :
    IsUnconstrainedFBODESolution G u p zK zI =
      IsFBODESolutionWithRate G (unconstrainedFeedbackProfile G u zK zI) u p zK zI := rfl

/-- Measurability of `x ↦ graphonAggregateI W α p t x` whenever the `I`-compartment control and
distribution slices are measurable in the agent index. -/
theorem measurable_graphonAggregateI
    (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I))
    {α p : I → ℝ → SKIRState → ℝ} {t : ℝ}
    (hα : Measurable (fun y ↦ α y t .I)) (hp : Measurable (fun y ↦ p y t .I)) :
    Measurable (fun x ↦ graphonAggregateI W α p t x) := by
  have heq : (fun x ↦ graphonAggregateI W α p t x) =
      fun x : I ↦ ∫ y : I, W x y * α y t .I * p y t .I :=
    funext fun x ↦ graphonAggregateI_def W α p t x
  rw [heq]
  exact ((W.measurable.mul (hα.comp measurable_snd)).mul
    (hp.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

/-- Measurability of `x ↦ graphonAggregateK W α p t x` whenever the `K`-compartment control and
distribution slices are measurable in the agent index. -/
theorem measurable_graphonAggregateK
    (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I))
    {α p : I → ℝ → SKIRState → ℝ} {t : ℝ}
    (hα : Measurable (fun y ↦ α y t .K)) (hp : Measurable (fun y ↦ p y t .K)) :
    Measurable (fun x ↦ graphonAggregateK W α p t x) := by
  have heq : (fun x ↦ graphonAggregateK W α p t x) =
      fun x : I ↦ ∫ y : I, W x y * α y t .K * p y t .K :=
    funext fun x ↦ graphonAggregateK_def W α p t x
  rw [heq]
  exact ((W.measurable.mul (hα.comp measurable_snd)).mul
    (hp.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

/-- `IsFBODESolutionWithRate` depends on the feedback profile `φ` only through `Icc 0 G.horizon`.
-/
theorem isFBODESolutionWithRate_congr_on_Icc {G : GraphonRumorGame}
    {φ₁ φ₂ u p : I → ℝ → SKIRState → ℝ} {zK zI : I → ℝ → ℝ}
    (hφ : ∀ x, ∀ t ∈ Icc 0 G.horizon, ∀ e, φ₁ x t e = φ₂ x t e) :
    IsFBODESolutionWithRate G φ₁ u p zK zI ↔ IsFBODESolutionWithRate G φ₂ u p zK zI := by
  have haux : ∀ {ψ₁ ψ₂ : I → ℝ → SKIRState → ℝ},
      (∀ x, ∀ t ∈ Icc 0 G.horizon, ∀ e, ψ₁ x t e = ψ₂ x t e) →
      IsFBODESolutionWithRate G ψ₁ u p zK zI → IsFBODESolutionWithRate G ψ₂ u p zK zI := by
    intro ψ₁ ψ₂ hψ h
    rcases h with ⟨hu_c, hp_c, hz_c, hup_m, hz_m, hp_d, htraj, hu_T, hu_d, hzI, hzK⟩
    refine ⟨hu_c, hp_c, hz_c, hup_m, hz_m, hp_d, fun x ↦ ?_, hu_T,
      fun x t ht e ↦ ?_, fun x t ht ↦ ?_, fun x t ht ↦ ?_⟩
    · refine ⟨(htraj x).1, (htraj x).2.1, fun t ht e ↦ ?_⟩
      have hct : ψ₁ x t = ψ₂ x t := funext fun e' ↦ hψ x t (Ioo_subset_Icc_self ht) e'
      simpa only [hct] using (htraj x).2.2 t ht e
    · rw [← hψ x t (Ioo_subset_Icc_self ht) e]; exact hu_d x t ht e
    · rw [hzI x t ht, graphonAggregateI_def, graphonAggregateI_def]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp only; rw [hψ y t ht .I])
    · rw [hzK x t ht, graphonAggregateK_def, graphonAggregateK_def]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp only; rw [hψ y t ht .K])
  exact ⟨haux hφ, haux fun x t ht e ↦ (hφ x t ht e).symm⟩

/-- Whenever `0 ≤ G.controlBound` and `unconstrainedFeedbackProfile G u zK zI` stays in
`Icc 0 G.controlBound` on `Icc 0 G.horizon`, the clamped and unconstrained FBODE predicates are
equivalent. -/
theorem isClampedFBODESolution_iff_isUnconstrainedFBODESolution_of_mem_Icc
    {G : GraphonRumorGame} (hA : 0 ≤ G.controlBound) {u p : I → ℝ → SKIRState → ℝ}
    {zK zI : I → ℝ → ℝ}
    (hmem : ∀ x, ∀ t ∈ Icc 0 G.horizon, ∀ e,
      unconstrainedFeedbackProfile G u zK zI x t e ∈ Icc 0 G.controlBound) :
    IsClampedFBODESolution G u p zK zI ↔ IsUnconstrainedFBODESolution G u p zK zI := by
  rw [isClampedFBODESolution_def, isUnconstrainedFBODESolution_def]
  refine isFBODESolutionWithRate_congr_on_Icc fun x t ht e ↦ ?_
  rw [clampedFeedbackProfile_def, unconstrainedFeedbackProfile_def]
  exact (clampedOptRate_eq_unconstrainedOptRate hA (G.βS x) (G.βK x) (G.βI x)
    G.lamI t e (zK x t) (zI x t) (u x t)).mpr (hmem x t ht e)

/-- Two admissible controls agreeing on `Icc 0 G.horizon` induce identical state trajectories on
`Icc 0 G.horizon`. -/
theorem agentStateTrajectory_congr_on_Icc {G : GraphonRumorGame} (hG : HasStandingBoundsI G)
    (x : I) {zK zI : ℝ → ℝ} (hzK_cont : ContinuousOn zK (Icc 0 G.horizon))
    (hzI_cont : ContinuousOn zI (Icc 0 G.horizon))
    (hzK_nonneg : ∀ t ∈ Icc 0 G.horizon, 0 ≤ zK t)
    (hzI_nonneg : ∀ t ∈ Icc 0 G.horizon, 0 ≤ zI t)
    {ctrl₁ ctrl₂ : ℝ → SKIRState → ℝ} (hctrl₁ : IsAdmissibleControl G ctrl₁)
    (hctrl₂ : IsAdmissibleControl G ctrl₂)
    (heq : ∀ t ∈ Icc 0 G.horizon, ∀ e, ctrl₁ t e = ctrl₂ t e) :
    ∀ t ∈ Icc 0 G.horizon, ∀ e,
      agentStateTrajectory G x zK zI ctrl₁ t e = agentStateTrajectory G x zK zI ctrl₂ t e := by
  have hx := hG.2.2.2.2.1 x
  have hspec₁ := agentStateTrajectory_spec G x hG.1.le hx.1 hx.2.1 hx.2.2.1
    hx.2.2.2.1 hx.2.2.2.2.1 (hG.2.2.2.2.2.1 x) hzK_cont hzI_cont hzK_nonneg hzI_nonneg hctrl₁
  have htraj₂ : IsAgentStateTrajectory G x zK zI ctrl₂
      (agentStateTrajectory G x zK zI ctrl₁) := ⟨hspec₁.1.1, hspec₁.1.2.1, fun t ht e ↦ by
    have hct : ctrl₁ t = ctrl₂ t := funext fun e' ↦ heq t (Ioo_subset_Icc_self ht) e'
    simpa only [hct] using hspec₁.1.2.2 t ht e⟩
  exact agentStateTrajectory_unique G x hG.1.le hx.1 hx.2.1 hx.2.2.1
    hx.2.2.2.1 hx.2.2.2.2.1 (hG.2.2.2.2.2.1 x) hzK_cont hzI_cont hzK_nonneg hzI_nonneg hctrl₂
    htraj₂ (fun t ht ↦ hspec₁.2 t (Ioo_subset_Icc_self ht))

/-- Two admissible controls agreeing on `Icc 0 G.horizon` yield identical `agentExpectedCost`. -/
theorem agentExpectedCost_congr_on_Icc {G : GraphonRumorGame} (hG : HasStandingBoundsI G)
    (x : I) {zK zI : ℝ → ℝ} (hzK_cont : ContinuousOn zK (Icc 0 G.horizon))
    (hzI_cont : ContinuousOn zI (Icc 0 G.horizon))
    (hzK_nonneg : ∀ t ∈ Icc 0 G.horizon, 0 ≤ zK t)
    (hzI_nonneg : ∀ t ∈ Icc 0 G.horizon, 0 ≤ zI t)
    {ctrl₁ ctrl₂ : ℝ → SKIRState → ℝ} (hctrl₁ : IsAdmissibleControl G ctrl₁)
    (hctrl₂ : IsAdmissibleControl G ctrl₂)
    (heq : ∀ t ∈ Icc 0 G.horizon, ∀ e, ctrl₁ t e = ctrl₂ t e) :
    agentExpectedCost G x zK zI ctrl₁ = agentExpectedCost G x zK zI ctrl₂ := by
  have htraj := agentStateTrajectory_congr_on_Icc hG x hzK_cont hzI_cont
    hzK_nonneg hzI_nonneg hctrl₁ hctrl₂ heq
  rw [agentExpectedCost_def, agentExpectedCost_def]
  congr 1
  · refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le hG.1.le]
    exact fun t ht ↦ Finset.sum_congr rfl fun e _ ↦ by rw [htraj t ht e, heq t ht e]
  · exact Finset.sum_congr rfl fun e _ ↦ by rw [htraj G.horizon ⟨hG.1.le, le_rfl⟩ e]

/-! ## Dynamic Programming Duality, HJB Verification, and Value Function -/

/-- Algebraic generator-Hamiltonian duality: pairing `kolmogorovDrift` against a costate vector `u`
equals the expectation under `p` of `hamiltonian ... (ctrl e) - runningCost ... (ctrl e)`. -/
theorem sum_kolmogorovDrift_mul_eq_sum_mul_transitionRate (βS βK βI μK μI : ℝ)
    (lamK lamI : ℝ → ℝ) (t : ℝ) (ctrl : SKIRState → ℝ) (zK zI : ℝ) (p u : SKIRState → ℝ) :
    ∑ e : SKIRState, kolmogorovDrift βS βK βI μK μI ctrl zK zI p e * u e =
      ∑ e : SKIRState, p e *
        (hamiltonian βS βK βI μK μI lamK lamI t e zK zI u (ctrl e) -
          runningCost lamK lamI t e (ctrl e)) := by
  simp only [kolmogorovDrift_def, hamiltonian_def, add_sub_cancel_right]
  calc ∑ e : SKIRState,
        (∑ e' : SKIRState, p e' * transitionRate βS βK βI μK μI (ctrl e') zK zI e' e) * u e
    _ = ∑ e : SKIRState, ∑ e' : SKIRState,
          p e' * (transitionRate βS βK βI μK μI (ctrl e') zK zI e' e * u e) :=
        Finset.sum_congr rfl fun e _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun e' _ ↦ mul_assoc _ _ _
    _ = ∑ e' : SKIRState, ∑ e : SKIRState,
          p e' * (transitionRate βS βK βI μK μI (ctrl e') zK zI e' e * u e) := Finset.sum_comm
    _ = ∑ e' : SKIRState, p e' *
          ∑ e : SKIRState, transitionRate βS βK βI μK μI (ctrl e') zK zI e' e * u e :=
        Finset.sum_congr rfl fun e' _ ↦ (Finset.mul_sum _ _ _).symm

private lemma continuousOn_sum_skir {S : Set ℝ} {f : SKIRState → ℝ → ℝ}
    (hf : ∀ e, ContinuousOn (f e) S) : ContinuousOn (fun t ↦ ∑ e : SKIRState, f e t) S := by
  have heq : (fun t ↦ ∑ e : SKIRState, f e t) = fun t ↦ f .S t + f .K t + f .I t + f .R t :=
    funext fun t ↦ SKIRState.sum_eq fun e ↦ f e t
  rw [heq]; exact (((hf .S).add (hf .K)).add (hf .I)).add (hf .R)

private lemma hasDerivAt_sum_skir {f : SKIRState → ℝ → ℝ} {f' : SKIRState → ℝ} {t : ℝ}
    (hf : ∀ e, HasDerivAt (f e) (f' e) t) :
    HasDerivAt (fun s ↦ ∑ e : SKIRState, f e s) (∑ e : SKIRState, f' e) t := by
  have heq : (fun s ↦ ∑ e : SKIRState, f e s) = fun s ↦ f .S s + f .K s + f .I s + f .R s :=
    funext fun s ↦ SKIRState.sum_eq fun e ↦ f e s
  rw [heq, SKIRState.sum_eq]; exact (((hf .S).add (hf .K)).add (hf .I)).add (hf .R)

private lemma continuousOn_runningCost_comp {S : Set ℝ} {lamK lamI : ℝ → ℝ}
    (hlamK : ContinuousOn lamK S) (hlamI : ContinuousOn lamI S)
    {α : ℝ → ℝ} (hα : ContinuousOn α S) (e : SKIRState) :
    ContinuousOn (fun t ↦ runningCost lamK lamI t e (α t)) S := by
  have h1 : ContinuousOn (fun t ↦ (1 / 2 : ℝ) * (1 - α t) ^ 2) S :=
    continuousOn_const.mul ((continuousOn_const.sub hα).pow 2)
  cases e
  · rw [funext fun t ↦ runningCost_S lamK lamI t (α t)]; exact h1
  · rw [funext fun t ↦ runningCost_K lamK lamI t (α t)]; exact hlamK.neg.add h1
  · rw [funext fun t ↦ runningCost_I lamK lamI t (α t)]
    exact (continuousOn_const.mul ((hlamI.sub hα).pow 2)).add h1
  · rw [funext fun t ↦ runningCost_R lamK lamI t (α t)]; exact h1

private lemma continuousOn_hamiltonian_comp {S : Set ℝ} {βS βK βI μK μI : ℝ}
    {lamK lamI : ℝ → ℝ} (hlamK : ContinuousOn lamK S) (hlamI : ContinuousOn lamI S)
    {zK zI : ℝ → ℝ} (hzK : ContinuousOn zK S) (hzI : ContinuousOn zI S)
    {u : ℝ → SKIRState → ℝ} (hu : ∀ e, ContinuousOn (fun t ↦ u t e) S)
    {α : ℝ → ℝ} (hα : ContinuousOn α S) (e : SKIRState) :
    ContinuousOn
      (fun t ↦ hamiltonian βS βK βI μK μI lamK lamI t e (zK t) (zI t) (u t) (α t)) S := by
  have heq : (fun t ↦ hamiltonian βS βK βI μK μI lamK lamI t e (zK t) (zI t) (u t) (α t)) =
      fun t ↦ ∑ e' : SKIRState,
        transitionRate βS βK βI μK μI (α t) (zK t) (zI t) e e' * u t e' +
          runningCost lamK lamI t e (α t) :=
    funext fun t ↦ hamiltonian_def _ _ _ _ _ _ _ t e _ _ _ _
  rw [heq]
  refine (continuousOn_sum_skir fun e' ↦ ContinuousOn.mul ?_ (hu e')).add
    (continuousOn_runningCost_comp hlamK hlamI hα e)
  cases e <;> cases e' <;> simp only [
    transitionRate_S_S, transitionRate_S_K, transitionRate_S_I, transitionRate_S_R,
    transitionRate_K_S, transitionRate_K_K, transitionRate_K_I, transitionRate_K_R,
    transitionRate_I_S, transitionRate_I_K, transitionRate_I_I, transitionRate_I_R,
    transitionRate_R]
  all_goals first
    | exact continuousOn_const
    | exact (continuousOn_const.mul hα).mul hzK
    | exact (continuousOn_const.mul hα).mul hzI
    | exact (((continuousOn_const.mul hα).mul hzK).add
        ((continuousOn_const.mul hα).mul hzI)).neg
    | exact (((continuousOn_const.mul hα).mul hzI).add continuousOn_const).neg
    | exact (((continuousOn_const.mul hα).mul hzK).add continuousOn_const).neg

/-- Instantaneous pairing derivative identity along a forward KFP trajectory `p` driven by `ctrl`
and a backward HJB trajectory `u` driven by `φ`. -/
theorem hasDerivAt_state_value_pairing {βS βK βI μK μI : ℝ} {lamK lamI : ℝ → ℝ} {t : ℝ}
    {zK zI : ℝ → ℝ} {ctrl φ p u : ℝ → SKIRState → ℝ}
    (hp : ∀ e, HasDerivAt (fun s ↦ p s e)
      (kolmogorovDrift βS βK βI μK μI (ctrl t) (zK t) (zI t) (p t) e) t)
    (hu : ∀ e, HasDerivAt (fun s ↦ u s e)
      (hjbDrift βS βK βI μK μI lamK lamI t e (zK t) (zI t) (u t) (φ t e)) t) :
    HasDerivAt (fun s ↦ ∑ e : SKIRState, p s e * u s e)
      ((∑ e : SKIRState, p t e *
          (hamiltonian βS βK βI μK μI lamK lamI t e (zK t) (zI t) (u t) (ctrl t e) -
            hamiltonian βS βK βI μK μI lamK lamI t e (zK t) (zI t) (u t) (φ t e))) -
        ∑ e : SKIRState, p t e * runningCost lamK lamI t e (ctrl t e)) t := by
  convert hasDerivAt_sum_skir fun e ↦ (hp e).mul (hu e) using 1
  rw [Finset.sum_add_distrib,
    sum_kolmogorovDrift_mul_eq_sum_mul_transitionRate βS βK βI μK μI lamK lamI t]
  simp only [hjbDrift_def, mul_neg, mul_sub, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

/-- Fundamental HJB cost-difference identity on `[t₀, T]`: the expected cost-to-go of `ctrl` minus
the pairing `∑ e, p t₀ e * u t₀ e` equals the integrated Hamiltonian optimality gap. -/
theorem hjb_cost_sub_value_eq_integral_gap {t₀ T βS βK βI μK μI c : ℝ} (ht₀T : t₀ ≤ T)
    {lamK lamI zK zI : ℝ → ℝ} {ctrl φ p u : ℝ → SKIRState → ℝ}
    (hlamK : ContinuousOn lamK (Icc t₀ T)) (hlamI : ContinuousOn lamI (Icc t₀ T))
    (hzK : ContinuousOn zK (Icc t₀ T)) (hzI : ContinuousOn zI (Icc t₀ T))
    (hu_cont : ∀ e, ContinuousOn (fun t ↦ u t e) (Icc t₀ T))
    (hp_cont : ∀ e, ContinuousOn (fun t ↦ p t e) (Icc t₀ T))
    (hφ_cont : ∀ e, ContinuousOn (fun t ↦ φ t e) (Icc t₀ T))
    (hctrl_cont : ∀ e, ContinuousOn (fun t ↦ ctrl t e) (Icc t₀ T))
    (hu_T : ∀ e, u T e = terminalCost c e)
    (hp_deriv : ∀ t ∈ Ioo t₀ T, ∀ e, HasDerivAt (fun s ↦ p s e)
      (kolmogorovDrift βS βK βI μK μI (ctrl t) (zK t) (zI t) (p t) e) t)
    (hu_deriv : ∀ t ∈ Ioo t₀ T, ∀ e, HasDerivAt (fun s ↦ u s e)
      (hjbDrift βS βK βI μK μI lamK lamI t e (zK t) (zI t) (u t) (φ t e)) t) :
    ((∫ t in t₀..T, ∑ e : SKIRState, p t e * runningCost lamK lamI t e (ctrl t e)) +
        ∑ e : SKIRState, p T e * terminalCost c e) -
      ∑ e : SKIRState, p t₀ e * u t₀ e =
      ∫ t in t₀..T, ∑ e : SKIRState, p t e *
        (hamiltonian βS βK βI μK μI lamK lamI t e (zK t) (zI t) (u t) (ctrl t e) -
          hamiltonian βS βK βI μK μI lamK lamI t e (zK t) (zI t) (u t) (φ t e)) := by
  let V : ℝ → ℝ := fun t ↦ ∑ e : SKIRState, p t e * u t e
  let R : ℝ → ℝ := fun t ↦ ∑ e : SKIRState, p t e * runningCost lamK lamI t e (ctrl t e)
  let G : ℝ → ℝ := fun t ↦ ∑ e : SKIRState, p t e *
    (hamiltonian βS βK βI μK μI lamK lamI t e (zK t) (zI t) (u t) (ctrl t e) -
      hamiltonian βS βK βI μK μI lamK lamI t e (zK t) (zI t) (u t) (φ t e))
  have hV_cont : ContinuousOn V (Icc t₀ T) :=
    continuousOn_sum_skir fun e ↦ (hp_cont e).mul (hu_cont e)
  have hR_int : IntervalIntegrable R volume t₀ T :=
    (continuousOn_sum_skir fun e ↦ (hp_cont e).mul
      (continuousOn_runningCost_comp hlamK hlamI (hctrl_cont e) e)).intervalIntegrable_of_Icc ht₀T
  have hG_int : IntervalIntegrable G volume t₀ T :=
    (continuousOn_sum_skir fun e ↦ (hp_cont e).mul
      ((continuousOn_hamiltonian_comp hlamK hlamI hzK hzI hu_cont (hctrl_cont e) e).sub
        (continuousOn_hamiltonian_comp hlamK hlamI hzK hzI hu_cont (hφ_cont e)
          e))).intervalIntegrable_of_Icc ht₀T
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := V)
    (f' := fun t ↦ G t - R t) ht₀T hV_cont
    (fun t ht ↦ hasDerivAt_state_value_pairing (hp_deriv t ht) (hu_deriv t ht))
    (hG_int.sub hR_int)
  rw [intervalIntegral.integral_sub hG_int hR_int] at hftc
  have hVT : V T = ∑ e : SKIRState, p T e * terminalCost c e :=
    Finset.sum_congr rfl fun e _ ↦ by rw [hu_T e]
  rw [hVT] at hftc
  linarith

/-- When `ctrl` agrees with `φ` on `[t₀, T]`, `∑ e, p t₀ e * u t₀ e` equals the exact expected cost
on `[t₀, T]`. -/
theorem hjb_value_eq_cost_of_eq {t₀ T βS βK βI μK μI c : ℝ} (ht₀T : t₀ ≤ T)
    {lamK lamI zK zI : ℝ → ℝ} {ctrl φ p u : ℝ → SKIRState → ℝ}
    (hlamK : ContinuousOn lamK (Icc t₀ T)) (hlamI : ContinuousOn lamI (Icc t₀ T))
    (hzK : ContinuousOn zK (Icc t₀ T)) (hzI : ContinuousOn zI (Icc t₀ T))
    (hu_cont : ∀ e, ContinuousOn (fun t ↦ u t e) (Icc t₀ T))
    (hp_cont : ∀ e, ContinuousOn (fun t ↦ p t e) (Icc t₀ T))
    (hφ_cont : ∀ e, ContinuousOn (fun t ↦ φ t e) (Icc t₀ T))
    (hctrl_cont : ∀ e, ContinuousOn (fun t ↦ ctrl t e) (Icc t₀ T))
    (hu_T : ∀ e, u T e = terminalCost c e)
    (hp_deriv : ∀ t ∈ Ioo t₀ T, ∀ e, HasDerivAt (fun s ↦ p s e)
      (kolmogorovDrift βS βK βI μK μI (ctrl t) (zK t) (zI t) (p t) e) t)
    (hu_deriv : ∀ t ∈ Ioo t₀ T, ∀ e, HasDerivAt (fun s ↦ u s e)
      (hjbDrift βS βK βI μK μI lamK lamI t e (zK t) (zI t) (u t) (φ t e)) t)
    (heq : ∀ t ∈ Icc t₀ T, ∀ e, ctrl t e = φ t e) :
    ∑ e : SKIRState, p t₀ e * u t₀ e =
      (∫ t in t₀..T, ∑ e : SKIRState, p t e * runningCost lamK lamI t e (ctrl t e)) +
        ∑ e : SKIRState, p T e * terminalCost c e := by
  have hgap := hjb_cost_sub_value_eq_integral_gap ht₀T hlamK hlamI hzK hzI hu_cont hp_cont
    hφ_cont hctrl_cont hu_T hp_deriv hu_deriv
  have hcongr : EqOn (fun t ↦ ∑ e : SKIRState, p t e *
      (hamiltonian βS βK βI μK μI lamK lamI t e (zK t) (zI t) (u t) (ctrl t e) -
        hamiltonian βS βK βI μK μI lamK lamI t e (zK t) (zI t) (u t) (φ t e)))
      (fun _ ↦ 0) (uIcc t₀ T) := by
    rw [uIcc_of_le ht₀T]
    exact fun t ht ↦ Finset.sum_eq_zero fun e _ ↦ by rw [heq t ht e, sub_self, mul_zero]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero] at hgap
  linarith

/-- Quantitative HJB verification inequality on `[t₀, T]`: when `φ` is the `[0, Abar]`-clamped
optimal rate and `ctrl` takes values in `[0, Abar]` along a nonnegative trajectory `p`, the cost
exceeds `∑ e, p t₀ e * u t₀ e` by at least `(1 / 2) * ∫ ∑ e, p t e * (ctrl t e - φ t e) ^ 2`. -/
theorem hjb_value_add_sq_gap_le_cost {t₀ T Abar βS βK βI μK μI c : ℝ}
    (ht₀T : t₀ ≤ T) (hA : 0 ≤ Abar)
    {lamK lamI zK zI : ℝ → ℝ} {ctrl φ p u : ℝ → SKIRState → ℝ}
    (hlamK : ContinuousOn lamK (Icc t₀ T)) (hlamI : ContinuousOn lamI (Icc t₀ T))
    (hzK : ContinuousOn zK (Icc t₀ T)) (hzI : ContinuousOn zI (Icc t₀ T))
    (hu_cont : ∀ e, ContinuousOn (fun t ↦ u t e) (Icc t₀ T))
    (hp_cont : ∀ e, ContinuousOn (fun t ↦ p t e) (Icc t₀ T))
    (hφ_cont : ∀ e, ContinuousOn (fun t ↦ φ t e) (Icc t₀ T))
    (hctrl_cont : ∀ e, ContinuousOn (fun t ↦ ctrl t e) (Icc t₀ T))
    (hu_T : ∀ e, u T e = terminalCost c e)
    (hp_nonneg : ∀ t ∈ Icc t₀ T, ∀ e, 0 ≤ p t e)
    (hp_deriv : ∀ t ∈ Ioo t₀ T, ∀ e, HasDerivAt (fun s ↦ p s e)
      (kolmogorovDrift βS βK βI μK μI (ctrl t) (zK t) (zI t) (p t) e) t)
    (hu_deriv : ∀ t ∈ Ioo t₀ T, ∀ e, HasDerivAt (fun s ↦ u s e)
      (hjbDrift βS βK βI μK μI lamK lamI t e (zK t) (zI t) (u t) (φ t e)) t)
    (hφ_opt : ∀ t ∈ Icc t₀ T, ∀ e,
      φ t e = clampedOptRate Abar βS βK βI lamI t e (zK t) (zI t) (u t))
    (hctrl_mem : ∀ t ∈ Icc t₀ T, ∀ e, ctrl t e ∈ Icc 0 Abar) :
    ∑ e : SKIRState, p t₀ e * u t₀ e +
      (1 / 2 : ℝ) * (∫ t in t₀..T, ∑ e : SKIRState, p t e * (ctrl t e - φ t e) ^ 2) ≤
      (∫ t in t₀..T, ∑ e : SKIRState, p t e * runningCost lamK lamI t e (ctrl t e)) +
        ∑ e : SKIRState, p T e * terminalCost c e := by
  have hgap := hjb_cost_sub_value_eq_integral_gap ht₀T hlamK hlamI hzK hzI hu_cont hp_cont
    hφ_cont hctrl_cont hu_T hp_deriv hu_deriv
  let sqF : ℝ → ℝ := fun t ↦ ∑ e : SKIRState, p t e * ((1 / 2 : ℝ) * (ctrl t e - φ t e) ^ 2)
  let gapF : ℝ → ℝ := fun t ↦ ∑ e : SKIRState, p t e *
    (hamiltonian βS βK βI μK μI lamK lamI t e (zK t) (zI t) (u t) (ctrl t e) -
      hamiltonian βS βK βI μK μI lamK lamI t e (zK t) (zI t) (u t) (φ t e))
  have hsq_int : IntervalIntegrable sqF volume t₀ T :=
    (continuousOn_sum_skir fun e ↦ (hp_cont e).mul
      (continuousOn_const.mul (((hctrl_cont e).sub (hφ_cont e)).pow
        2))).intervalIntegrable_of_Icc ht₀T
  have hgap_int : IntervalIntegrable gapF volume t₀ T :=
    (continuousOn_sum_skir fun e ↦ (hp_cont e).mul
      ((continuousOn_hamiltonian_comp hlamK hlamI hzK hzI hu_cont (hctrl_cont e) e).sub
        (continuousOn_hamiltonian_comp hlamK hlamI hzK hzI hu_cont (hφ_cont e)
          e))).intervalIntegrable_of_Icc ht₀T
  have hmono : ∫ t in t₀..T, sqF t ≤ ∫ t in t₀..T, gapF t :=
    intervalIntegral.integral_mono_on ht₀T hsq_int hgap_int fun t ht ↦
      Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left (by
        rw [hφ_opt t ht e]
        linarith [hamiltonian_clampedOptRate_add_sq_le hA βS βK βI μK μI lamK lamI t e
          (zK t) (zI t) (u t) (hctrl_mem t ht e)]) (hp_nonneg t ht e)
  have hpull : ∫ t in t₀..T, sqF t =
      (1 / 2 : ℝ) * ∫ t in t₀..T, ∑ e : SKIRState, p t e * (ctrl t e - φ t e) ^ 2 := by
    have heq : sqF = fun t ↦ (1 / 2 : ℝ) * ∑ e : SKIRState, p t e * (ctrl t e - φ t e) ^ 2 := by
      ext t; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq, intervalIntegral.integral_const_mul]
  linarith

/-- Dirac probability distribution concentrated on state `e₀`. -/
def diracStateDist (e₀ : SKIRState) : SKIRState → ℝ := fun e ↦ if e = e₀ then 1 else 0

/-- Defining equality for `diracStateDist`. -/
theorem diracStateDist_def (e₀ e : SKIRState) :
    diracStateDist e₀ e = if e = e₀ then 1 else 0 := rfl

/-- `diracStateDist e₀` lies in the probability simplex `IsStateDist`. -/
theorem diracStateDist_isStateDist (e₀ : SKIRState) : IsStateDist (diracStateDist e₀) := by
  rw [isStateDist_iff, SKIRState.sum_eq]
  exact ⟨fun e ↦ by rw [diracStateDist_def]; split_ifs <;> norm_num,
    by cases e₀ <;> simp [diracStateDist_def]⟩

/-- Forward Kolmogorov ODE on `[t₀, G.horizon]` starting from `init` at time `t₀`. -/
def IsAgentStateTrajectoryFrom (G : GraphonRumorGame) (x : I) (t₀ : ℝ)
    (init : SKIRState → ℝ) (zK zI : ℝ → ℝ) (ctrl p : ℝ → SKIRState → ℝ) : Prop :=
  (∀ e, ContinuousOn (fun t ↦ p t e) (Icc t₀ G.horizon)) ∧
  (∀ e, p t₀ e = init e) ∧
  (∀ t ∈ Ioo t₀ G.horizon, ∀ e,
    HasDerivAt (fun s ↦ p s e)
      (kolmogorovDrift (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x) (ctrl t) (zK t) (zI t)
        (p t) e) t)

/-- Canonical forward Kolmogorov trajectory on `[t₀, G.horizon]` starting from `init` at `t₀`. -/
def agentStateTrajectoryFrom (G : GraphonRumorGame) (x : I) (t₀ : ℝ)
    (init : SKIRState → ℝ) (zK zI : ℝ → ℝ) (ctrl : ℝ → SKIRState → ℝ) :
    ℝ → SKIRState → ℝ := by
  classical
  exact if h : ∃ p, IsAgentStateTrajectoryFrom G x t₀ init zK zI ctrl p ∧
      ∀ t ∈ Icc t₀ G.horizon, IsStateDist (p t)
  then Classical.choose h
  else fun _ ↦ init

/-- Well-posedness specification of `agentStateTrajectoryFrom` on `[t₀, G.horizon]`, obtained by
time-shifting `agentStateTrajectory_spec` from `[0, G.horizon - t₀]`. -/
theorem agentStateTrajectoryFrom_spec {G : GraphonRumorGame} (hG : HasStandingBoundsI G)
    (x : I) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon) {init : SKIRState → ℝ}
    (hinit : IsStateDist init) {zK zI : ℝ → ℝ}
    (hzK_cont : ContinuousOn zK (Icc 0 G.horizon))
    (hzI_cont : ContinuousOn zI (Icc 0 G.horizon))
    (hzK_nonneg : ∀ t ∈ Icc 0 G.horizon, 0 ≤ zK t)
    (hzI_nonneg : ∀ t ∈ Icc 0 G.horizon, 0 ≤ zI t)
    {ctrl : ℝ → SKIRState → ℝ} (hctrl : IsAdmissibleControl G ctrl) :
    IsAgentStateTrajectoryFrom G x t₀ init zK zI ctrl
        (agentStateTrajectoryFrom G x t₀ init zK zI ctrl) ∧
      ∀ t ∈ Icc t₀ G.horizon,
        IsStateDist (agentStateTrajectoryFrom G x t₀ init zK zI ctrl t) := by
  classical
  let G' : GraphonRumorGame := { G with horizon := G.horizon - t₀, initDist := fun _ ↦ init }
  have hmaps : MapsTo (fun s ↦ t₀ + s) (Icc 0 G'.horizon) (Icc 0 G.horizon) :=
    fun s hs ↦ ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2]⟩
  have hshift_cont : ContinuousOn (fun s ↦ t₀ + s) (Icc 0 G'.horizon) :=
    (continuous_const.add continuous_id).continuousOn
  have hctrl' : IsAdmissibleControl G' (fun s ↦ ctrl (t₀ + s)) :=
    ⟨fun e ↦ (hctrl.1 e).comp hshift_cont hmaps, fun s hs e ↦ hctrl.2 (t₀ + s) (hmaps hs) e⟩
  have hx := hG.2.2.2.2.1 x
  have hspec' := agentStateTrajectory_spec G' x (sub_nonneg.mpr ht₀.2)
    hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 hinit
    (hzK_cont.comp hshift_cont hmaps) (hzI_cont.comp hshift_cont hmaps)
    (fun s hs ↦ hzK_nonneg (t₀ + s) (hmaps hs)) (fun s hs ↦ hzI_nonneg (t₀ + s) (hmaps hs)) hctrl'
  let q := agentStateTrajectory G' x (fun s ↦ zK (t₀ + s)) (fun s ↦ zI (t₀ + s))
    (fun s ↦ ctrl (t₀ + s))
  have hmaps_back : MapsTo (fun t ↦ t - t₀) (Icc t₀ G.horizon) (Icc 0 G'.horizon) :=
    fun t ht ↦ ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 t₀⟩
  have hex : ∃ p, IsAgentStateTrajectoryFrom G x t₀ init zK zI ctrl p ∧
      ∀ t ∈ Icc t₀ G.horizon, IsStateDist (p t) := by
    refine ⟨fun t e ↦ q (t - t₀) e, ⟨fun e ↦ (hspec'.1.1 e).comp
      (continuous_id.sub continuous_const).continuousOn hmaps_back,
      fun e ↦ by change q (t₀ - t₀) e = init e; rw [sub_self]; exact hspec'.1.2.1 e,
      fun t ht e ↦ ?_⟩, fun t ht ↦ hspec'.2 (t - t₀) (hmaps_back ht)⟩
    have hd := (hspec'.1.2.2 (t - t₀) ⟨sub_pos.mpr ht.1, sub_lt_sub_right ht.2 t₀⟩
      e).comp t ((hasDerivAt_id t).sub_const t₀)
    convert hd using 1
    · rfl
    · dsimp only [G', q, Function.comp_apply]
      rw [add_sub_cancel, mul_one]; rfl
  have hdef : agentStateTrajectoryFrom G x t₀ init zK zI ctrl = Classical.choose hex := by
    rw [agentStateTrajectoryFrom, dite_eq_left hex]
  rw [hdef]; exact Classical.choose_spec hex

/-- Expected cost-to-go of agent `x` on `[t₀, G.horizon]` conditioned on starting in state `e₀` at
time `t₀`, facing aggregate curves `(zK, zI)` and using individual feedback control `ctrl`. -/
def agentCostToGo (G : GraphonRumorGame) (x : I) (zK zI : ℝ → ℝ) (t₀ : ℝ) (e₀ : SKIRState)
    (ctrl : ℝ → SKIRState → ℝ) : ℝ :=
  let p := agentStateTrajectoryFrom G x t₀ (diracStateDist e₀) zK zI ctrl
  (∫ t in t₀..G.horizon, ∑ e : SKIRState, p t e * runningCost G.lamK G.lamI t e (ctrl t e)) +
    ∑ e : SKIRState, p G.horizon e * terminalCost (G.terminalPenalty x) e

/-- Defining equality for `agentCostToGo`. -/
theorem agentCostToGo_def (G : GraphonRumorGame) (x : I) (zK zI : ℝ → ℝ) (t₀ : ℝ)
    (e₀ : SKIRState) (ctrl : ℝ → SKIRState → ℝ) :
    agentCostToGo G x zK zI t₀ e₀ ctrl =
      (∫ t in t₀..G.horizon, ∑ e : SKIRState,
        agentStateTrajectoryFrom G x t₀ (diracStateDist e₀) zK zI ctrl t e *
          runningCost G.lamK G.lamI t e (ctrl t e)) +
        ∑ e : SKIRState,
          agentStateTrajectoryFrom G x t₀ (diracStateDist e₀) zK zI ctrl G.horizon e *
            terminalCost (G.terminalPenalty x) e := rfl

/-! ## Continuum FBODE Nash Verification Theorems -/

/-- Under `HasStandingBoundsI` and `IsClampedFBODESolution`, `clampedFeedbackProfile G u zK zI` is
an admissible population strategy profile. -/
theorem clampedFeedbackProfile_isAdmissibleProfile {G : GraphonRumorGame}
    (hG : HasStandingBoundsI G) {u p : I → ℝ → SKIRState → ℝ} {zK zI : I → ℝ → ℝ}
    (hsol : IsClampedFBODESolution G u p zK zI) :
    IsAdmissibleProfile G (clampedFeedbackProfile G u zK zI) := by
  rw [isClampedFBODESolution_def, isFBODESolutionWithRate_def] at hsol
  rcases hsol with ⟨hu_c, _, hz_c, hup_m, hz_m, _, _, _, _, _, _⟩
  refine ⟨fun x ↦ ⟨fun e ↦ ?_, fun _ _ _ ↦ clampedOptRate_mem_Icc hG.2.1 _ _ _ _ _ _ _ _ _⟩,
    fun t ht e ↦ ?_⟩
  · have hunc : ContinuousOn
        (fun t ↦ unconstrainedFeedbackProfile G u zK zI x t e) (Icc 0 G.horizon) := by
      cases e <;> simp only [unconstrainedFeedbackProfile_def, unconstrainedOptRate_S,
        unconstrainedOptRate_K, unconstrainedOptRate_I, unconstrainedOptRate_R]
      · exact (continuousOn_const.add
          ((continuousOn_const.mul (hz_c x).1).mul ((hu_c x .S).sub (hu_c x .K)))).add
          ((continuousOn_const.mul (hz_c x).2).mul ((hu_c x .S).sub (hu_c x .I)))
      · exact continuousOn_const.add
          ((continuousOn_const.mul (hz_c x).2).mul ((hu_c x .K).sub (hu_c x .I)))
      · exact continuousOn_const.mul ((hG.2.2.1.add continuousOn_const).add
          ((continuousOn_const.mul (hz_c x).1).mul ((hu_c x .I).sub (hu_c x .K))))
      · exact continuousOn_const
    exact (continuous_const.max (continuous_const.min continuous_id)).comp_continuousOn hunc
  · have hβS := hG.2.2.2.2.2.2.1
    have hβK := hG.2.2.2.2.2.2.2.1
    have hβI := hG.2.2.2.2.2.2.2.2.1
    have hunc : Measurable (fun x ↦ unconstrainedFeedbackProfile G u zK zI x t e) := by
      cases e <;> simp only [unconstrainedFeedbackProfile_def, unconstrainedOptRate_S,
        unconstrainedOptRate_K, unconstrainedOptRate_I, unconstrainedOptRate_R]
      · exact (measurable_const.add
          ((hβS.mul (hz_m t ht).1).mul ((hup_m t ht .S).1.sub (hup_m t ht .K).1))).add
          ((hβS.mul (hz_m t ht).2).mul ((hup_m t ht .S).1.sub (hup_m t ht .I).1))
      · exact measurable_const.add
          ((hβK.mul (hz_m t ht).2).mul ((hup_m t ht .K).1.sub (hup_m t ht .I).1))
      · exact measurable_const.mul (measurable_const.add
          ((hβI.mul (hz_m t ht).1).mul ((hup_m t ht .I).1.sub (hup_m t ht .K).1)))
      · exact measurable_const
    exact measurable_const.max (measurable_const.min hunc)

/-- Every `IsClampedFBODESolution` has nonnegative aggregate curves `zK` and `zI` on
`Icc 0 G.horizon`. -/
theorem clampedFBODE_aggregates_nonneg {G : GraphonRumorGame}
    {u p : I → ℝ → SKIRState → ℝ} {zK zI : I → ℝ → ℝ}
    (hsol : IsClampedFBODESolution G u p zK zI) (x : I) {t : ℝ} (ht : t ∈ Icc 0 G.horizon) :
    0 ≤ zK x t ∧ 0 ≤ zI x t := by
  rw [isClampedFBODESolution_def, isFBODESolutionWithRate_def] at hsol
  rcases hsol with ⟨_, _, _, _, _, hp_d, _, _, _, hzI, hzK⟩
  exact ⟨hzK x t ht ▸ graphonAggregateK_def _ _ _ _ _ ▸ integral_nonneg fun y ↦ mul_nonneg
      (mul_nonneg (G.graphon.nonneg x y) (clampedOptRate_nonneg _ _ _ _ _ _ _ _ _ _))
      ((hp_d y t ht).nonneg .K),
    hzI x t ht ▸ graphonAggregateI_def _ _ _ _ _ ▸ integral_nonneg fun y ↦ mul_nonneg
      (mul_nonneg (G.graphon.nonneg x y) (clampedOptRate_nonneg _ _ _ _ _ _ _ _ _ _))
      ((hp_d y t ht).nonneg .I)⟩

/-- Value function characterization on `[t₀, G.horizon]`: for any `IsClampedFBODESolution`,
`u x t₀ e₀` equals the `clampedFeedbackProfile` cost-to-go and is the greatest lower bound (`sInf`)
over all admissible controls starting at `(t₀, e₀)`. -/
theorem clampedFBODE_value_eq_sInf_costToGo {G : GraphonRumorGame} (hG : HasStandingBoundsI G)
    {u p : I → ℝ → SKIRState → ℝ} {zK zI : I → ℝ → ℝ}
    (hsol : IsClampedFBODESolution G u p zK zI) (x : I) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 G.horizon)
    (e₀ : SKIRState) :
    agentCostToGo G x (zK x) (zI x) t₀ e₀ (clampedFeedbackProfile G u zK zI x) = u x t₀ e₀ ∧
      (∀ ctrl : ℝ → SKIRState → ℝ, IsAdmissibleControl G ctrl →
        u x t₀ e₀ ≤ agentCostToGo G x (zK x) (zI x) t₀ e₀ ctrl) ∧
      u x t₀ e₀ =
        sInf (agentCostToGo G x (zK x) (zI x) t₀ e₀ '' {ctrl | IsAdmissibleControl G ctrl}) := by
  have hadm := clampedFeedbackProfile_isAdmissibleProfile hG hsol
  have hz_nn : ∀ t ∈ Icc 0 G.horizon, 0 ≤ zK x t ∧ 0 ≤ zI x t :=
    fun t ht ↦ clampedFBODE_aggregates_nonneg hsol x ht
  rw [isClampedFBODESolution_def, isFBODESolutionWithRate_def] at hsol
  rcases hsol with ⟨hu_c, _, hz_c, _, _, _, _, hu_T, hu_d, _, _⟩
  have hsub : Icc t₀ G.horizon ⊆ Icc 0 G.horizon := Icc_subset_Icc_left ht₀.1
  have hsub_oo : Ioo t₀ G.horizon ⊆ Ioo 0 G.horizon := Ioo_subset_Ioo_left ht₀.1
  let φ := clampedFeedbackProfile G u zK zI x
  have hdirac : ∀ q : ℝ → SKIRState → ℝ, (∀ e, q t₀ e = diracStateDist e₀ e) →
      ∑ e : SKIRState, q t₀ e * u x t₀ e = u x t₀ e₀ := fun q hq ↦ by
    have hc : ∀ e, q t₀ e * u x t₀ e = diracStateDist e₀ e * u x t₀ e := fun e ↦ by rw [hq e]
    simp_rw [hc, SKIRState.sum_eq]; cases e₀ <;> simp [diracStateDist_def]
  have heq_opt : agentCostToGo G x (zK x) (zI x) t₀ e₀ φ = u x t₀ e₀ := by
    have hspec := agentStateTrajectoryFrom_spec hG x ht₀ (diracStateDist_isStateDist e₀)
      (hz_c x).1 (hz_c x).2 (fun t ht ↦ (hz_nn t ht).1) (fun t ht ↦ (hz_nn t ht).2) (hadm.1 x)
    have hval := hjb_value_eq_cost_of_eq ht₀.2 (hG.2.2.2.1.mono hsub) (hG.2.2.1.mono hsub)
      ((hz_c x).1.mono hsub) ((hz_c x).2.mono hsub) (fun e ↦ (hu_c x e).mono hsub)
      hspec.1.1 (fun e ↦ ((hadm.1 x).1 e).mono hsub) (fun e ↦ ((hadm.1 x).1 e).mono hsub)
      (hu_T x) hspec.1.2.2 (fun t ht e ↦ hu_d x t (hsub_oo ht) e) (fun _ _ _ ↦ rfl)
    rw [agentCostToGo_def, ← hval, hdirac _ hspec.1.2.1]
  have hle_all : ∀ ctrl : ℝ → SKIRState → ℝ, IsAdmissibleControl G ctrl →
      u x t₀ e₀ ≤ agentCostToGo G x (zK x) (zI x) t₀ e₀ ctrl := fun ctrl hctrl ↦ by
    have hspec := agentStateTrajectoryFrom_spec hG x ht₀ (diracStateDist_isStateDist e₀)
      (hz_c x).1 (hz_c x).2 (fun t ht ↦ (hz_nn t ht).1) (fun t ht ↦ (hz_nn t ht).2) hctrl
    have hineq := hjb_value_add_sq_gap_le_cost ht₀.2 hG.2.1
      (hG.2.2.2.1.mono hsub) (hG.2.2.1.mono hsub)
      ((hz_c x).1.mono hsub) ((hz_c x).2.mono hsub) (fun e ↦ (hu_c x e).mono hsub)
      hspec.1.1 (fun e ↦ ((hadm.1 x).1 e).mono hsub) (fun e ↦ (hctrl.1 e).mono hsub)
      (hu_T x) (fun t ht e ↦ (hspec.2 t ht).nonneg e) hspec.1.2.2
      (fun t ht e ↦ hu_d x t (hsub_oo ht) e) (fun _ _ _ ↦ rfl)
      (fun t ht e ↦ hctrl.2 t (hsub ht) e)
    have hnn_int : 0 ≤ ∫ t in t₀..G.horizon, ∑ e : SKIRState,
        agentStateTrajectoryFrom G x t₀ (diracStateDist e₀) (zK x) (zI x) ctrl t e *
          (ctrl t e - φ t e) ^ 2 :=
      intervalIntegral.integral_nonneg ht₀.2 fun t ht ↦
        Finset.sum_nonneg fun e _ ↦ mul_nonneg ((hspec.2 t ht).nonneg e) (sq_nonneg _)
    rw [agentCostToGo_def]; linarith [hdirac _ hspec.1.2.1]
  refine ⟨heq_opt, hle_all, ?_⟩
  symm
  refine IsLeast.csInf_eq ⟨⟨φ, hadm.1 x, heq_opt⟩, ?_⟩
  rintro _ ⟨ctrl, hctrl, rfl⟩; exact hle_all ctrl hctrl

/-- Initial-time value pairing and `sInf` characterization of `agentExpectedCost` under an
`IsClampedFBODESolution`, together with the quantitative strong-convexity optimality gap. -/
theorem agentExpectedCost_eq_sInf_of_clampedFBODE {G : GraphonRumorGame}
    (hG : HasStandingBoundsI G) {u p : I → ℝ → SKIRState → ℝ} {zK zI : I → ℝ → ℝ}
    (hsol : IsClampedFBODESolution G u p zK zI) (x : I) :
    agentExpectedCost G x (zK x) (zI x) (clampedFeedbackProfile G u zK zI x) =
        ∑ e : SKIRState, G.initDist x e * u x 0 e ∧
      (∀ ctrl : ℝ → SKIRState → ℝ, IsAdmissibleControl G ctrl →
        ∑ e : SKIRState, G.initDist x e * u x 0 e +
          (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..G.horizon, ∑ e : SKIRState,
            agentStateTrajectory G x (zK x) (zI x) ctrl t e *
              (ctrl t e - clampedFeedbackProfile G u zK zI x t e) ^ 2) ≤
          agentExpectedCost G x (zK x) (zI x) ctrl) ∧
      ∑ e : SKIRState, G.initDist x e * u x 0 e =
        sInf (agentExpectedCost G x (zK x) (zI x) '' {ctrl | IsAdmissibleControl G ctrl}) := by
  have hadm := clampedFeedbackProfile_isAdmissibleProfile hG hsol
  have hz_nn : ∀ t ∈ Icc 0 G.horizon, 0 ≤ zK x t ∧ 0 ≤ zI x t :=
    fun t ht ↦ clampedFBODE_aggregates_nonneg hsol x ht
  rw [isClampedFBODESolution_def, isFBODESolutionWithRate_def] at hsol
  rcases hsol with ⟨hu_c, hp_c, hz_c, _, _, hp_d, htraj, hu_T, hu_d, _, _⟩
  let φ := clampedFeedbackProfile G u zK zI x
  have hx := hG.2.2.2.2.1 x
  have hp_eq := agentStateTrajectory_unique G x hG.1.le hx.1 hx.2.1 hx.2.2.1
    hx.2.2.2.1 hx.2.2.2.2.1 (hG.2.2.2.2.2.1 x) (hz_c x).1 (hz_c x).2
    (fun t ht ↦ (hz_nn t ht).1) (fun t ht ↦ (hz_nn t ht).2) (hadm.1 x) (htraj x)
    (fun t ht ↦ hp_d x t (Ioo_subset_Icc_self ht))
  have heq_opt : agentExpectedCost G x (zK x) (zI x) φ =
      ∑ e : SKIRState, G.initDist x e * u x 0 e := by
    have hval := hjb_value_eq_cost_of_eq hG.1.le hG.2.2.2.1 hG.2.2.1
      (hz_c x).1 (hz_c x).2 (hu_c x) (hp_c x) (hadm.1 x).1 (hadm.1 x).1
      (hu_T x) (htraj x).2.2 (hu_d x) (fun _ _ _ ↦ rfl)
    have hlhs : ∑ e : SKIRState, p x 0 e * u x 0 e = ∑ e : SKIRState, G.initDist x e * u x 0 e :=
      Finset.sum_congr rfl fun e _ ↦ by rw [(htraj x).2.1 e]
    have hrhs : (∫ t in (0 : ℝ)..G.horizon, ∑ e : SKIRState,
        p x t e * runningCost G.lamK G.lamI t e (φ t e)) +
        ∑ e : SKIRState, p x G.horizon e * terminalCost (G.terminalPenalty x) e =
        agentExpectedCost G x (zK x) (zI x) φ := by
      rw [agentExpectedCost_def]; congr 1
      · refine intervalIntegral.integral_congr ?_
        rw [uIcc_of_le hG.1.le]
        exact fun t ht ↦ Finset.sum_congr rfl fun e _ ↦ by rw [hp_eq t ht e]
      · exact Finset.sum_congr rfl fun e _ ↦ by rw [hp_eq G.horizon ⟨hG.1.le, le_rfl⟩ e]
    linarith
  have hineq_all : ∀ ctrl : ℝ → SKIRState → ℝ, IsAdmissibleControl G ctrl →
      ∑ e : SKIRState, G.initDist x e * u x 0 e +
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..G.horizon, ∑ e : SKIRState,
          agentStateTrajectory G x (zK x) (zI x) ctrl t e * (ctrl t e - φ t e) ^ 2) ≤
        agentExpectedCost G x (zK x) (zI x) ctrl := fun ctrl hctrl ↦ by
    have hspec := agentStateTrajectory_spec G x hG.1.le hx.1 hx.2.1 hx.2.2.1
      hx.2.2.2.1 hx.2.2.2.2.1 (hG.2.2.2.2.2.1 x) (hz_c x).1 (hz_c x).2
      (fun t ht ↦ (hz_nn t ht).1) (fun t ht ↦ (hz_nn t ht).2) hctrl
    have hineq := hjb_value_add_sq_gap_le_cost hG.1.le hG.2.1 hG.2.2.2.1 hG.2.2.1
      (hz_c x).1 (hz_c x).2 (hu_c x) hspec.1.1 (hadm.1 x).1 hctrl.1 (hu_T x)
      (fun t ht e ↦ (hspec.2 t ht).nonneg e) hspec.1.2.2 (hu_d x) (fun _ _ _ ↦ rfl) hctrl.2
    have hlhs : ∑ e : SKIRState, agentStateTrajectory G x (zK x) (zI x) ctrl 0 e * u x 0 e =
        ∑ e : SKIRState, G.initDist x e * u x 0 e :=
      Finset.sum_congr rfl fun e _ ↦ by rw [hspec.1.2.1 e]
    rw [agentExpectedCost_def, ← hlhs]; exact hineq
  refine ⟨heq_opt, hineq_all, ?_⟩
  symm
  refine IsLeast.csInf_eq ⟨⟨φ, hadm.1 x, heq_opt⟩, ?_⟩
  rintro _ ⟨ctrl, hctrl, rfl⟩
  have hspec := agentStateTrajectory_spec G x hG.1.le hx.1 hx.2.1 hx.2.2.1
    hx.2.2.2.1 hx.2.2.2.2.1 (hG.2.2.2.2.2.1 x) (hz_c x).1 (hz_c x).2
    (fun t ht ↦ (hz_nn t ht).1) (fun t ht ↦ (hz_nn t ht).2) hctrl
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..G.horizon, ∑ e : SKIRState,
      agentStateTrajectory G x (zK x) (zI x) ctrl t e * (ctrl t e - φ t e) ^ 2 :=
    intervalIntegral.integral_nonneg hG.1.le fun t ht ↦
      Finset.sum_nonneg fun e _ ↦ mul_nonneg ((hspec.2 t ht).nonneg e) (sq_nonneg _)
  linarith [hineq_all ctrl hctrl]

/-- `[0, Abar]`-projected FBODE Nash verification theorem: under `HasStandingBoundsI G`, any
solution `(u, p, zK, zI)` of `IsClampedFBODESolution` induces a witnessed continuum graphon game
Nash equilibrium via `clampedFeedbackProfile G u zK zI`. -/
theorem isGraphonNashEquilibriumWith_of_clampedFBODE {G : GraphonRumorGame}
    (hG : HasStandingBoundsI G) {u p : I → ℝ → SKIRState → ℝ} {zK zI : I → ℝ → ℝ}
    (hsol : IsClampedFBODESolution G u p zK zI) :
    IsGraphonNashEquilibriumWith G (clampedFeedbackProfile G u zK zI) p zK zI := by
  have hadm := clampedFeedbackProfile_isAdmissibleProfile hG hsol
  have hsol' := hsol
  rw [isClampedFBODESolution_def, isFBODESolutionWithRate_def] at hsol'
  rcases hsol' with ⟨_, _, hz_c, hup_m, _, hp_d, htraj, _, _, hzI, hzK⟩
  refine ⟨⟨hadm, fun t ht e ↦ (hup_m t ht e).2, hp_d, htraj, hzI, hzK⟩, fun x ctrl hctrl ↦ ?_⟩
  obtain ⟨heq_opt, hineq_all, -⟩ := agentExpectedCost_eq_sInf_of_clampedFBODE hG hsol x
  have hz_nn : ∀ t ∈ Icc 0 G.horizon, 0 ≤ zK x t ∧ 0 ≤ zI x t :=
    fun t ht ↦ clampedFBODE_aggregates_nonneg hsol x ht
  have hx := hG.2.2.2.2.1 x
  have hspec := agentStateTrajectory_spec G x hG.1.le hx.1 hx.2.1 hx.2.2.1
    hx.2.2.2.1 hx.2.2.2.2.1 (hG.2.2.2.2.2.1 x) (hz_c x).1 (hz_c x).2
    (fun t ht ↦ (hz_nn t ht).1) (fun t ht ↦ (hz_nn t ht).2) hctrl
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..G.horizon, ∑ e : SKIRState,
      agentStateTrajectory G x (zK x) (zI x) ctrl t e *
        (ctrl t e - clampedFeedbackProfile G u zK zI x t e) ^ 2 :=
    intervalIntegral.integral_nonneg hG.1.le fun t ht ↦
      Finset.sum_nonneg fun e _ ↦ mul_nonneg ((hspec.2 t ht).nonneg e) (sq_nonneg _)
  linarith [hineq_all ctrl hctrl]

/-- `[0, Abar]`-projected FBODE Nash verification theorem: `clampedFeedbackProfile G u zK zI` is a
continuum graphon game Nash equilibrium whenever `(u, p, zK, zI)` solves `IsClampedFBODESolution`.
-/
theorem isGraphonNashEquilibrium_of_clampedFBODE {G : GraphonRumorGame}
    (hG : HasStandingBoundsI G) {u p : I → ℝ → SKIRState → ℝ} {zK zI : I → ℝ → ℝ}
    (hsol : IsClampedFBODESolution G u p zK zI) :
    IsGraphonNashEquilibrium G (clampedFeedbackProfile G u zK zI) :=
  (isGraphonNashEquilibriumWith_of_clampedFBODE hG hsol).isGraphonNashEquilibrium

/-- Interior unconstrained FBODE Nash verification theorem: under `HasStandingBoundsI G`, if
`(u, p, zK, zI)` solves `IsUnconstrainedFBODESolution` and `unconstrainedFeedbackProfile` stays in
`Icc 0 G.controlBound` on `Icc 0 G.horizon`, then `unconstrainedFeedbackProfile` is a witnessed
continuum graphon game Nash equilibrium. -/
theorem isGraphonNashEquilibriumWith_of_unconstrainedFBODE {G : GraphonRumorGame}
    (hG : HasStandingBoundsI G) {u p : I → ℝ → SKIRState → ℝ} {zK zI : I → ℝ → ℝ}
    (hsol : IsUnconstrainedFBODESolution G u p zK zI)
    (hmem : ∀ x, ∀ t ∈ Icc 0 G.horizon, ∀ e,
      unconstrainedFeedbackProfile G u zK zI x t e ∈ Icc 0 G.controlBound) :
    IsGraphonNashEquilibriumWith G (unconstrainedFeedbackProfile G u zK zI) p zK zI := by
  have hcl_sol : IsClampedFBODESolution G u p zK zI :=
    (isClampedFBODESolution_iff_isUnconstrainedFBODESolution_of_mem_Icc hG.2.1 hmem).mpr hsol
  have hcl_nash := isGraphonNashEquilibriumWith_of_clampedFBODE hG hcl_sol
  have heq : ∀ x, ∀ t ∈ Icc 0 G.horizon, ∀ e,
      unconstrainedFeedbackProfile G u zK zI x t e =
        clampedFeedbackProfile G u zK zI x t e := fun x t ht e ↦
    ((clampedOptRate_eq_unconstrainedOptRate hG.2.1 (G.βS x) (G.βK x) (G.βI x)
      G.lamI t e (zK x t) (zI x t) (u x t)).mpr (hmem x t ht e)).symm
  have hadm_u : IsAdmissibleProfile G (unconstrainedFeedbackProfile G u zK zI) :=
    ⟨fun x ↦ ⟨fun e ↦ ((hcl_nash.1.1.1 x).1 e).congr fun t ht ↦ heq x t ht e,
      fun t ht e ↦ hmem x t ht e⟩,
      fun t ht e ↦ (funext fun x ↦ heq x t ht e) ▸ hcl_nash.1.1.2 t ht e⟩
  have hsol' := hsol
  rw [isUnconstrainedFBODESolution_def, isFBODESolutionWithRate_def] at hsol'
  rcases hsol' with ⟨_, _, hz_c, hup_m, _, hp_d, htraj, _, _, hzI, hzK⟩
  refine ⟨⟨hadm_u, fun t ht e ↦ (hup_m t ht e).2, hp_d, htraj, hzI, hzK⟩, fun x ctrl hctrl ↦ ?_⟩
  have hz_nn : ∀ t ∈ Icc 0 G.horizon, 0 ≤ zK x t ∧ 0 ≤ zI x t :=
    fun t ht ↦ clampedFBODE_aggregates_nonneg hcl_sol x ht
  rw [agentExpectedCost_congr_on_Icc hG x (hz_c x).1 (hz_c x).2
    (fun t ht ↦ (hz_nn t ht).1) (fun t ht ↦ (hz_nn t ht).2)
    (hadm_u.1 x) (hcl_nash.1.1.1 x) (heq x)]
  exact hcl_nash.2 x ctrl hctrl

/-- Interior unconstrained FBODE Nash verification theorem yielding `IsGraphonNashEquilibrium`. -/
theorem isGraphonNashEquilibrium_of_unconstrainedFBODE {G : GraphonRumorGame}
    (hG : HasStandingBoundsI G) {u p : I → ℝ → SKIRState → ℝ} {zK zI : I → ℝ → ℝ}
    (hsol : IsUnconstrainedFBODESolution G u p zK zI)
    (hmem : ∀ x, ∀ t ∈ Icc 0 G.horizon, ∀ e,
      unconstrainedFeedbackProfile G u zK zI x t e ∈ Icc 0 G.controlBound) :
    IsGraphonNashEquilibrium G (unconstrainedFeedbackProfile G u zK zI) :=
  (isGraphonNashEquilibriumWith_of_unconstrainedFBODE hG hsol hmem).isGraphonNashEquilibrium

/-! ## Standing-Assumption-Compliant Counterexamples to Unclamped Optimality -/

private def counterexampleGame (Abar lamIVal : ℝ) : GraphonRumorGame :=
  GraphonRumorGame.ofConstRates 1 Abar
    (TauCeti.DenseGraphLimits.Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num⟩)
    0 0 0 0 0 (fun _ ↦ 0) (fun _ ↦ lamIVal) (fun _ ↦ 0) (fun _ ↦ diracStateDist .S)

private lemma counterexampleGame_standingBounds {Abar lamIVal lamIBar : ℝ}
    (hA : 0 ≤ Abar) (hlamIBar : 0 < lamIBar) (hlamI : |lamIVal| ≤ lamIBar) :
    HasStandingBoundsI (counterexampleGame Abar lamIVal) ∧
      HasStandingBoundsII (counterexampleGame Abar lamIVal) 0 1 lamIBar 1 1 1 := by
  have hI : HasStandingBoundsI (counterexampleGame Abar lamIVal) :=
    ⟨by norm_num [counterexampleGame, GraphonRumorGame.ofConstRates_def],
      by simpa [counterexampleGame, GraphonRumorGame.ofConstRates_def] using hA,
      continuousOn_const, continuousOn_const,
      fun _ ↦ by norm_num [counterexampleGame, GraphonRumorGame.ofConstRates_def],
      fun _ ↦ diracStateDist_isStateDist .S,
      measurable_const, measurable_const, measurable_const, measurable_const, measurable_const,
      measurable_const, fun _ ↦ measurable_const⟩
  refine ⟨hI, hI, le_rfl, zero_lt_one, hlamIBar, zero_lt_one, zero_lt_one, zero_lt_one,
    fun _ _ _ _ ↦ by simp [counterexampleGame, GraphonRumorGame.ofConstRates_def],
    fun _ _ ↦ ⟨by simp [counterexampleGame, GraphonRumorGame.ofConstRates_def],
      by simpa [counterexampleGame, GraphonRumorGame.ofConstRates_def] using hlamI⟩,
    fun _ ↦ by norm_num [counterexampleGame, GraphonRumorGame.ofConstRates_def],
    fun _ ↦ by norm_num [counterexampleGame, GraphonRumorGame.ofConstRates_def],
    fun _ ↦ by norm_num [counterexampleGame, GraphonRumorGame.ofConstRates_def]⟩

/-- There exists a continuum graphon rumor game `G` with `0 < G.controlBound` satisfying both
`HasStandingBoundsI G` and `HasStandingBoundsII G 0 1 1 1 1 1` and an exact solution
`(u, p, zK, zI)` of `IsUnconstrainedFBODESolution G u p zK zI` whose unconstrained feedback
profile exits `[0, G.controlBound]`, failing `IsAdmissibleProfile` and
`IsGraphonNashEquilibrium`. -/
theorem exists_unconstrainedFBODE_not_admissible :
    ∃ (G : GraphonRumorGame) (u p : I → ℝ → SKIRState → ℝ) (zK zI : I → ℝ → ℝ),
      0 < G.controlBound ∧ HasStandingBoundsI G ∧ HasStandingBoundsII G 0 1 1 1 1 1 ∧
      IsUnconstrainedFBODESolution G u p zK zI ∧
      ¬ IsAdmissibleProfile G (unconstrainedFeedbackProfile G u zK zI) ∧
      ¬ IsGraphonNashEquilibrium G (unconstrainedFeedbackProfile G u zK zI) := by
  let G := counterexampleGame (1 / 2) 1
  let u : I → ℝ → SKIRState → ℝ := fun _ _ _ ↦ 0
  let p : I → ℝ → SKIRState → ℝ := fun _ _ ↦ diracStateDist .S
  let zK : I → ℝ → ℝ := fun _ _ ↦ 0
  let zI : I → ℝ → ℝ := fun _ _ ↦ 0
  obtain ⟨hI, hII⟩ := counterexampleGame_standingBounds (Abar := 1 / 2) (lamIVal := 1)
    (lamIBar := 1) (by norm_num) zero_lt_one (by norm_num)
  have hφ_one : ∀ x t e, unconstrainedFeedbackProfile G u zK zI x t e = 1 := fun x t e ↦ by
    cases e
    · simp [unconstrainedFeedbackProfile_def, G, counterexampleGame,
        GraphonRumorGame.ofConstRates_def, u, zK, zI]
    · simp [unconstrainedFeedbackProfile_def, G, counterexampleGame,
        GraphonRumorGame.ofConstRates_def, u, zI]
    · simp [unconstrainedFeedbackProfile_def, G, counterexampleGame,
        GraphonRumorGame.ofConstRates_def, u, zK]; norm_num
    · simp [unconstrainedFeedbackProfile_def]
  have hsol : IsUnconstrainedFBODESolution G u p zK zI := by
    rw [isUnconstrainedFBODESolution_def, isFBODESolutionWithRate_def]
    refine ⟨fun _ _ ↦ continuousOn_const, fun _ _ ↦ continuousOn_const,
      fun _ ↦ ⟨continuousOn_const, continuousOn_const⟩,
      fun _ _ _ ↦ ⟨measurable_const, measurable_const⟩,
      fun _ _ ↦ ⟨measurable_const, measurable_const⟩,
      fun _ _ _ ↦ diracStateDist_isStateDist .S, fun x ↦ ?_, fun _ e ↦ ?_,
      fun x t _ e ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_⟩
    · refine ⟨fun _ ↦ continuousOn_const, fun _ ↦ rfl, fun t _ e ↦ ?_⟩
      have hd : kolmogorovDrift (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x)
          (unconstrainedFeedbackProfile G u zK zI x t) (zK x t) (zI x t) (p x t) e = 0 := by
        rw [kolmogorovDrift_def, SKIRState.sum_eq]
        cases e <;> simp [G, counterexampleGame, GraphonRumorGame.ofConstRates_def]
      rw [hd]; exact hasDerivAt_const t _
    · cases e <;> simp [G, counterexampleGame, GraphonRumorGame.ofConstRates_def, u]
    · have hd : hjbDrift (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x) G.lamK G.lamI t e
          (zK x t) (zI x t) (u x t) (unconstrainedFeedbackProfile G u zK zI x t e) = 0 := by
        rw [hφ_one x t e]
        cases e <;> simp [G, counterexampleGame, GraphonRumorGame.ofConstRates_def]
      rw [hd]; exact hasDerivAt_const t 0
    · simp [graphonAggregateI_def, p, diracStateDist_def, zI]
    · simp [graphonAggregateK_def, p, diracStateDist_def, zK]
  have hnot_adm : ¬ IsAdmissibleProfile G (unconstrainedFeedbackProfile G u zK zI) := fun hadm ↦ by
    have hmem := (hadm.1 0).2 0
      ⟨le_rfl, by norm_num [G, counterexampleGame, GraphonRumorGame.ofConstRates_def]⟩ .S
    rw [hφ_one 0 0 .S] at hmem
    have hb : G.controlBound = 1 / 2 := rfl
    linarith [hb ▸ hmem.2]
  exact ⟨G, u, p, zK, zI,
    by norm_num [G, counterexampleGame, GraphonRumorGame.ofConstRates_def],
    hI, hII, hsol, hnot_adm, fun ⟨_, _, _, hW⟩ ↦ hnot_adm hW.1.1⟩

/-- Even when `1 < G.controlBound`, there exists a continuum graphon rumor game `G` satisfying
both `HasStandingBoundsI G` and `HasStandingBoundsII G 0 1 2 1 1 1` and an exact solution of
`IsUnconstrainedFBODESolution` whose unconstrained rate becomes strictly negative, violating
admissibility. -/
theorem exists_unconstrainedFBODE_gt_one_bound_not_admissible :
    ∃ (G : GraphonRumorGame) (u p : I → ℝ → SKIRState → ℝ) (zK zI : I → ℝ → ℝ),
      1 < G.controlBound ∧ HasStandingBoundsI G ∧ HasStandingBoundsII G 0 1 2 1 1 1 ∧
      IsUnconstrainedFBODESolution G u p zK zI ∧
      ¬ IsAdmissibleProfile G (unconstrainedFeedbackProfile G u zK zI) ∧
      ¬ IsGraphonNashEquilibrium G (unconstrainedFeedbackProfile G u zK zI) := by
  let G := counterexampleGame 2 (-2)
  let u : I → ℝ → SKIRState → ℝ :=
    fun _ t e ↦ match e with | .I => (9 / 4 : ℝ) * (1 - t) | _ => 0
  let p : I → ℝ → SKIRState → ℝ := fun _ _ ↦ diracStateDist .S
  let zK : I → ℝ → ℝ := fun _ _ ↦ 0
  let zI : I → ℝ → ℝ := fun _ _ ↦ 0
  obtain ⟨hI, hII⟩ := counterexampleGame_standingBounds (Abar := 2) (lamIVal := -2)
    (lamIBar := 2) (by norm_num) (by norm_num) (by norm_num)
  have hsol : IsUnconstrainedFBODESolution G u p zK zI := by
    rw [isUnconstrainedFBODESolution_def, isFBODESolutionWithRate_def]
    refine ⟨fun _ e ↦ ?_, fun _ _ ↦ continuousOn_const,
      fun _ ↦ ⟨continuousOn_const, continuousOn_const⟩,
      fun _ _ _ ↦ ⟨measurable_const, measurable_const⟩,
      fun _ _ ↦ ⟨measurable_const, measurable_const⟩,
      fun _ _ _ ↦ diracStateDist_isStateDist .S, fun x ↦ ?_, fun _ e ↦ ?_,
      fun x t _ e ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_⟩
    · cases e <;> first
        | exact continuousOn_const
        | exact continuousOn_const.mul (continuousOn_const.sub continuousOn_id)
    · refine ⟨fun _ ↦ continuousOn_const, fun _ ↦ rfl, fun t _ e ↦ ?_⟩
      have hd : kolmogorovDrift (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x)
          (unconstrainedFeedbackProfile G u zK zI x t) (zK x t) (zI x t) (p x t) e = 0 := by
        rw [kolmogorovDrift_def, SKIRState.sum_eq]
        cases e <;> simp [G, counterexampleGame, GraphonRumorGame.ofConstRates_def]
      rw [hd]; exact hasDerivAt_const t _
    · cases e <;> simp [G, counterexampleGame, GraphonRumorGame.ofConstRates_def, u]
    · cases e
      · simpa [unconstrainedFeedbackProfile_def, G, counterexampleGame,
          GraphonRumorGame.ofConstRates_def, u, zK, zI] using hasDerivAt_const t (0 : ℝ)
      · simpa [unconstrainedFeedbackProfile_def, G, counterexampleGame,
          GraphonRumorGame.ofConstRates_def, u, zK, zI] using hasDerivAt_const t (0 : ℝ)
      · have hd : hjbDrift (G.βS x) (G.βK x) (G.βI x) (G.μK x) (G.μI x) G.lamK G.lamI t .I
            (zK x t) (zI x t) (u x t) (unconstrainedFeedbackProfile G u zK zI x t .I) =
            -(9 / 4 : ℝ) := by
          simp [unconstrainedFeedbackProfile_def, G, counterexampleGame,
            GraphonRumorGame.ofConstRates_def, u, zK, zI]; norm_num
        rw [hd]; dsimp only [u]
        have hid : HasDerivAt (fun s : ℝ ↦ (9 / 4 : ℝ) * (1 - s))
            ((9 / 4 : ℝ) * (0 - 1)) t :=
          HasDerivAt.const_mul (9 / 4 : ℝ) ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
        convert hid using 1; norm_num
      · simpa [unconstrainedFeedbackProfile_def, G, counterexampleGame,
          GraphonRumorGame.ofConstRates_def, u, zK, zI] using hasDerivAt_const t (0 : ℝ)
    · simp [graphonAggregateI_def, p, diracStateDist_def, zI]
    · simp [graphonAggregateK_def, p, diracStateDist_def, zK]
  have hnot_adm : ¬ IsAdmissibleProfile G (unconstrainedFeedbackProfile G u zK zI) := fun hadm ↦ by
    have hmem := (hadm.1 0).2 0
      ⟨le_rfl, by norm_num [G, counterexampleGame, GraphonRumorGame.ofConstRates_def]⟩ .I
    have hval : unconstrainedFeedbackProfile G u zK zI 0 0 .I = -(1 / 2 : ℝ) := by
      simp [unconstrainedFeedbackProfile_def, G, counterexampleGame,
        GraphonRumorGame.ofConstRates_def, u, zK]; norm_num
    rw [hval] at hmem; linarith [hmem.1]
  exact ⟨G, u, p, zK, zI,
    by norm_num [G, counterexampleGame, GraphonRumorGame.ofConstRates_def],
    hI, hII, hsol, hnot_adm, fun ⟨_, _, _, hW⟩ ↦ hnot_adm hW.1.1⟩

/-- Even when `1 < Abar` and all rate parameters, regulator target `lamI`, terminal penalty `c`,
and rumor aggregate `zI` are strictly positive, evaluating `unconstrainedOptRate` in state `S` at
terminal costates `u = terminalCost c` can yield a strictly negative rate outside `Icc 0 Abar`. -/
theorem exists_pos_params_unconstrainedOptRate_neg :
    ∃ (Abar βS βK βI c zK zI : ℝ) (lamI : ℝ → ℝ),
      1 < Abar ∧ 0 < βS ∧ 0 < βK ∧ 0 < βI ∧ 0 < c ∧ 0 ≤ zK ∧ 0 < zI ∧
      (∀ t, 0 < lamI t) ∧
      unconstrainedOptRate βS βK βI lamI 0 .S zK zI (terminalCost c) < 0 ∧
      unconstrainedOptRate βS βK βI lamI 0 .S zK zI (terminalCost c) ∉ Icc 0 Abar := by
  refine ⟨2, 2, 1, 1, 10, 0, 1, fun _ ↦ 1 / 4,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, by norm_num,
    fun _ ↦ by norm_num, by simp; norm_num, fun hmem ↦ ?_⟩
  have hlt : unconstrainedOptRate 2 1 1 (fun _ ↦ (1 / 4 : ℝ)) 0 .S 0 1 (terminalCost 10) = -19 := by
    simp; norm_num
  rw [hlt] at hmem; linarith [hmem.1]

end Papers.arxiv_2503_09107

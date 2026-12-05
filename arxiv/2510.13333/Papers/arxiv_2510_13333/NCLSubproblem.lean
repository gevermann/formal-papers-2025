module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Pacaud, Armin Nurkanović, Anton
   Pozharskiy, Alexis Montoison, and Sungho Shin, "An Augmented Lagrangian Method on GPU for
   Security-Constrained AC Optimal Power Flow", arXiv:2510.13333 (v1, 2025-10-15),
   https://arxiv.org/abs/2510.13333v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13333.MPCC

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm NCL Subproblem, Classical Augmented Lagrangian Equivalence, and Feasibility Fallback

This module formalizes the Nonlinearly Constrained Lagrangian (Algorithm NCL) subproblem, its
exact global and local minimizer equivalences with the classical Powell–Hestenes–Rockafellar
augmented Lagrangian, and the feasibility fallback problem as $\rho \to +\infty$:

1. **NCL Augmented Lagrangian subproblem (`NCL.SubproblemSpace`, `NCL.nclObjective`,
   `NCL.IsSubproblemFeasible`, `NCL.subproblemFeasibleSet`, `NCL.subproblemNLP`)**: regularized
   objective `φ(w) + λᵀ r + ν₀ᵀ t + (ρ/2)(‖r‖² + ‖t‖²)`, unconditional feasibility `(0, c(0), 0)`,
   and equivalence with original MPCC feasibility at `(r, t) = (0, 0)`.
2. **Exact equivalence with the classical Augmented Lagrangian (`NCL.optimalT`,
   `NCL.classicalAugLag`, `NCL.isMinOn_nclSubproblem_iff_classicalAugLag`,
   `NCL.isLocalMinOn_nclSubproblem_iff_classicalAugLag`)**: unique inner minimizer
   `t*(w) = max (w₁ * w₂) (-(ν₀ / ρ))`, tight lower bound, and 1-to-1 correspondence between both
   global and local minimizers `(w, r, t)` of the NCL subproblem and minimizers `w` of the
   classical augmented Lagrangian on `{w ≥ 0}`.
3. **Feasibility problem and $\rho \to +\infty$ fallback (`NCL.feasibilityObjective`,
   `NCL.feasibilityNLP`, `NCL.isMin_feasibility_of_tendsto_nclMin_atTop`)**: exact infeasibility
   detection, `Optimization.NonlinearProgram` formulation `feasibilityNLP`, rescaled objective
   convergence `ℒ_ρ / (ρ/2) → ‖r‖² + ‖t‖²`, and global-minimizer fallback to the feasibility
   problem as `ρ_n → +∞` when `lamBar_n / ρ_n → 0` and `nu0Bar_n / ρ_n → 0`.

## Main declarations

- `NCL.SubproblemSpace`, `NCL.nclObjective`, `NCL.IsSubproblemFeasible`,
  `NCL.subproblemFeasibleSet`, `NCL.exists_isSubproblemFeasible`,
  `NCL.isSubproblemFeasible_of_nonneg`, `NCL.isSubproblemFeasible_zero_iff`,
  `NCL.subproblemNLP`, `NCL.isFeasible_subproblemNLP_iff`.
- `NCL.optimalT`, `NCL.classicalAugLag`, `NCL.nclObjective_optimalT_eq_classicalAugLag`,
  `NCL.classicalAugLag_le_nclObjective`, `NCL.isMinOn_nclSubproblem_iff_classicalAugLag`,
  `NCL.isLocalMinOn_nclSubproblem_iff_classicalAugLag`.
- `NCL.feasibilityObjective`, `NCL.feasibilityObjective_nonneg`,
  `NCL.feasibilityObjective_eq_zero_iff`, `NCL.feasibilityNLP`, `NCL.isFeasible_feasibilityNLP_iff`,
  `NCL.exists_isFeasible_iff_exists_feasibilityObjective_eq_zero`,
  `NCL.tendsto_nclObjective_div_half_rho_atTop`,
  `NCL.isMin_feasibility_of_tendsto_nclMin_atTop`.

## Source correspondence

- `arxiv.tex` (`arXiv:2510.13333v1`):
  - Section IV-A (`\label{sec:ncl:ncl}`, `\label{eq:nclsubpb}` Eq. 12, `\label{eq:feaspb}` Eq. 13)
    and Section V-B (lines 845–854).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_13333

open Set Filter
open scoped BigOperators Topology

namespace NCL

/-! ### 1. NCL Augmented Lagrangian Subproblem -/

section Subproblem

variable {ι₀ ιₚ ιEq : Type*}

/-- Ambient normed product space `VarSpace ι₀ ιₚ × (ιEq → ℝ) × (ιₚ → ℝ)` for NCL subproblem
variables `(w, r, t)`. -/
abbrev SubproblemSpace (ι₀ ιₚ ιEq : Type*) :=
  MPCC.VarSpace ι₀ ιₚ × (ιEq → ℝ) × (ιₚ → ℝ)

/-- NCL Augmented Lagrangian subproblem objective:
`φ(w) + λᵀ r + ν₀ᵀ t + (ρ / 2) * (‖r‖₂² + ‖t‖₂²)`. -/
noncomputable def nclObjective [Fintype ιEq] [Fintype ιₚ]
    (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq) (lam : ιEq → ℝ) (nu0 : ιₚ → ℝ) (ρ : ℝ)
    (w : MPCC.VarSpace ι₀ ιₚ) (r : ιEq → ℝ) (t : ιₚ → ℝ) : ℝ :=
  P.obj w + (lam ⬝ᵥ r) + (nu0 ⬝ᵥ t) + (ρ / 2) * ((r ⬝ᵥ r) + (t ⬝ᵥ t))

/-- Definitional unfolding of `NCL.nclObjective`. -/
theorem nclObjective_def [Fintype ιEq] [Fintype ιₚ]
    (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq) (lam : ιEq → ℝ) (nu0 : ιₚ → ℝ) (ρ : ℝ)
    (w : MPCC.VarSpace ι₀ ιₚ) (r : ιEq → ℝ) (t : ιₚ → ℝ) :
    nclObjective P lam nu0 ρ w r t =
      P.obj w + (lam ⬝ᵥ r) + (nu0 ⬝ᵥ t) + (ρ / 2) * ((r ⬝ᵥ r) + (t ⬝ᵥ t)) := rfl

/-- Feasibility of `(w, r, t)` for the NCL subproblem (and feasibility problem):
`c(w) - r = 0`, `w₁ * w₂ ≤ t`, `w₀ ≥ 0`, `w₁ ≥ 0`, `w₂ ≥ 0`. -/
def IsSubproblemFeasible (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq)
    (w : MPCC.VarSpace ι₀ ιₚ) (r : ιEq → ℝ) (t : ιₚ → ℝ) : Prop :=
  (∀ i, P.eqCon i w - r i = 0) ∧
    (∀ k, MPCC.vecW1 w k * MPCC.vecW2 w k ≤ t k) ∧
    (∀ j, 0 ≤ MPCC.vecW0 w j) ∧
    (∀ k, 0 ≤ MPCC.vecW1 w k) ∧
    (∀ k, 0 ≤ MPCC.vecW2 w k)

/-- Definitional unfolding of `NCL.IsSubproblemFeasible`. -/
theorem isSubproblemFeasible_def (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq)
    (w : MPCC.VarSpace ι₀ ιₚ) (r : ιEq → ℝ) (t : ιₚ → ℝ) :
    IsSubproblemFeasible P w r t =
      ((∀ i, P.eqCon i w - r i = 0) ∧
        (∀ k, MPCC.vecW1 w k * MPCC.vecW2 w k ≤ t k) ∧
        (∀ j, 0 ≤ MPCC.vecW0 w j) ∧
        (∀ k, 0 ≤ MPCC.vecW1 w k) ∧
        (∀ k, 0 ≤ MPCC.vecW2 w k)) := rfl

@[simp, grind =] theorem isSubproblemFeasible_iff (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq)
    (w : MPCC.VarSpace ι₀ ιₚ) (r : ιEq → ℝ) (t : ιₚ → ℝ) :
    IsSubproblemFeasible P w r t ↔
      (∀ i, P.eqCon i w - r i = 0) ∧
        (∀ k, MPCC.vecW1 w k * MPCC.vecW2 w k ≤ t k) ∧
        (∀ j, 0 ≤ MPCC.vecW0 w j) ∧
        (∀ k, 0 ≤ MPCC.vecW1 w k) ∧
        (∀ k, 0 ≤ MPCC.vecW2 w k) := Iff.rfl

/-- Subproblem feasible set `{(w, r, t) | IsSubproblemFeasible P w r t}`. -/
def subproblemFeasibleSet (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq) :
    Set (SubproblemSpace ι₀ ιₚ ιEq) :=
  {z | IsSubproblemFeasible P z.1 z.2.1 z.2.2}

/-- Definitional unfolding of `NCL.subproblemFeasibleSet`. -/
theorem subproblemFeasibleSet_def (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq) :
    subproblemFeasibleSet P = {z | IsSubproblemFeasible P z.1 z.2.1 z.2.2} := rfl

@[simp, grind =] theorem mem_subproblemFeasibleSet_iff (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq)
    (z : SubproblemSpace ι₀ ιₚ ιEq) :
    z ∈ subproblemFeasibleSet P ↔ IsSubproblemFeasible P z.1 z.2.1 z.2.2 := Iff.rfl

/-- Unconditional NCL subproblem feasibility: `(0, c(0), 0)` satisfies `IsSubproblemFeasible`. -/
theorem exists_isSubproblemFeasible (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq) :
    ∃ w r t, IsSubproblemFeasible P w r t :=
  ⟨0, fun i ↦ P.eqCon i 0, 0, fun i ↦ sub_self _, fun _ ↦ by change (0 : ℝ) * 0 ≤ 0; norm_num,
    fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩

/-- Every `w ≥ 0` lifts to a feasible triple `(w, c(w), w₁ * w₂)` of the NCL subproblem. -/
theorem isSubproblemFeasible_of_nonneg (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq) {w : MPCC.VarSpace ι₀ ιₚ}
    (hw0 : ∀ j, 0 ≤ MPCC.vecW0 w j) (hw1 : ∀ k, 0 ≤ MPCC.vecW1 w k)
    (hw2 : ∀ k, 0 ≤ MPCC.vecW2 w k) :
    IsSubproblemFeasible P w (fun i ↦ P.eqCon i w) (fun k ↦ MPCC.vecW1 w k * MPCC.vecW2 w k) :=
  ⟨fun _ ↦ sub_self _, fun _ ↦ le_rfl, hw0, hw1, hw2⟩

/-- At `(r, t) = (0, 0)`, NCL subproblem feasibility is equivalent to `P.IsFeasible w`. -/
theorem isSubproblemFeasible_zero_iff (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq)
    (w : MPCC.VarSpace ι₀ ιₚ) : IsSubproblemFeasible P w 0 0 ↔ P.IsFeasible w := by
  rw [isSubproblemFeasible_iff, MPCC.VerticalMPCC.isFeasible_iff,
    SCOPF.vecComplements_iff_mul_nonpos]
  simp only [Pi.zero_apply, sub_zero]; tauto

/-- Canonical `Optimization.NonlinearProgram` representation of the NCL subproblem over
`SubproblemSpace ι₀ ιₚ ιEq` with inequality index type `MPCC.VerticalMPCC.NLPIneqIdx ι₀ ιₚ`. -/
noncomputable def subproblemNLP [Fintype ιEq] [Fintype ιₚ]
    (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq) (lamBar : ιEq → ℝ) (nu0Bar : ιₚ → ℝ) (ρ : ℝ) :
    Optimization.NonlinearProgram (SubproblemSpace ι₀ ιₚ ιEq) ιEq
      (MPCC.VerticalMPCC.NLPIneqIdx ι₀ ιₚ) where
  obj z := nclObjective P lamBar nu0Bar ρ z.1 z.2.1 z.2.2
  eqCon i z := P.eqCon i z.1 - z.2.1 i
  ineqCon
    | .inl j => fun z ↦ MPCC.vecW0 z.1 j
    | .inr (.inl k) => fun z ↦ MPCC.vecW1 z.1 k
    | .inr (.inr (.inl k)) => fun z ↦ MPCC.vecW2 z.1 k
    | .inr (.inr (.inr k)) => fun z ↦ z.2.2 k - MPCC.vecW1 z.1 k * MPCC.vecW2 z.1 k

@[simp, grind =] theorem subproblemNLP_obj [Fintype ιEq] [Fintype ιₚ]
    (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq) (lamBar : ιEq → ℝ) (nu0Bar : ιₚ → ℝ) (ρ : ℝ)
    (z : SubproblemSpace ι₀ ιₚ ιEq) :
    (subproblemNLP P lamBar nu0Bar ρ).obj z =
      nclObjective P lamBar nu0Bar ρ z.1 z.2.1 z.2.2 := rfl

@[simp, grind =] theorem subproblemNLP_eqCon [Fintype ιEq] [Fintype ιₚ]
    (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq) (lamBar : ιEq → ℝ) (nu0Bar : ιₚ → ℝ) (ρ : ℝ)
    (i : ιEq) (z : SubproblemSpace ι₀ ιₚ ιEq) :
    (subproblemNLP P lamBar nu0Bar ρ).eqCon i z = P.eqCon i z.1 - z.2.1 i := rfl

@[simp, grind =] theorem subproblemNLP_ineqCon_w0 [Fintype ιEq] [Fintype ιₚ]
    (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq) (lamBar : ιEq → ℝ) (nu0Bar : ιₚ → ℝ) (ρ : ℝ)
    (j : ι₀) (z : SubproblemSpace ι₀ ιₚ ιEq) :
    (subproblemNLP P lamBar nu0Bar ρ).ineqCon (.inl j) z = MPCC.vecW0 z.1 j := rfl

@[simp, grind =] theorem subproblemNLP_ineqCon_w1 [Fintype ιEq] [Fintype ιₚ]
    (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq) (lamBar : ιEq → ℝ) (nu0Bar : ιₚ → ℝ) (ρ : ℝ)
    (k : ιₚ) (z : SubproblemSpace ι₀ ιₚ ιEq) :
    (subproblemNLP P lamBar nu0Bar ρ).ineqCon (.inr (.inl k)) z = MPCC.vecW1 z.1 k := rfl

@[simp, grind =] theorem subproblemNLP_ineqCon_w2 [Fintype ιEq] [Fintype ιₚ]
    (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq) (lamBar : ιEq → ℝ) (nu0Bar : ιₚ → ℝ) (ρ : ℝ)
    (k : ιₚ) (z : SubproblemSpace ι₀ ιₚ ιEq) :
    (subproblemNLP P lamBar nu0Bar ρ).ineqCon (.inr (.inr (.inl k))) z = MPCC.vecW2 z.1 k := rfl

@[simp, grind =] theorem subproblemNLP_ineqCon_t [Fintype ιEq] [Fintype ιₚ]
    (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq) (lamBar : ιEq → ℝ) (nu0Bar : ιₚ → ℝ) (ρ : ℝ)
    (k : ιₚ) (z : SubproblemSpace ι₀ ιₚ ιEq) :
    (subproblemNLP P lamBar nu0Bar ρ).ineqCon (.inr (.inr (.inr k))) z =
      z.2.2 k - MPCC.vecW1 z.1 k * MPCC.vecW2 z.1 k := rfl

/-- Exact feasibility equivalence between `(subproblemNLP P lamBar nu0Bar ρ).IsFeasible (w, r, t)`
and `IsSubproblemFeasible P w r t`. -/
@[grind =] theorem isFeasible_subproblemNLP_iff [Fintype ιEq] [Fintype ιₚ]
    (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq) (lamBar : ιEq → ℝ) (nu0Bar : ιₚ → ℝ) (ρ : ℝ)
    (w : MPCC.VarSpace ι₀ ιₚ) (r : ιEq → ℝ) (t : ιₚ → ℝ) :
    (subproblemNLP P lamBar nu0Bar ρ).IsFeasible (w, r, t) ↔ IsSubproblemFeasible P w r t := by
  rw [Optimization.NonlinearProgram.isFeasible_iff, isSubproblemFeasible_iff]
  refine ⟨fun ⟨heq, hineq⟩ ↦ ⟨heq, fun k ↦ ?_, fun j ↦ hineq (.inl j),
      fun k ↦ hineq (.inr (.inl k)), fun k ↦ hineq (.inr (.inr (.inl k)))⟩,
    fun ⟨heq, ht, hw0, hw1, hw2⟩ ↦ ⟨heq, ?_⟩⟩
  · have hk : 0 ≤ t k - MPCC.vecW1 w k * MPCC.vecW2 w k := hineq (.inr (.inr (.inr k)))
    linarith
  · rintro (j | k | k | k)
    · exact hw0 j
    · exact hw1 k
    · exact hw2 k
    · change 0 ≤ t k - MPCC.vecW1 w k * MPCC.vecW2 w k; linarith [ht k]

end Subproblem

/-! ### 2. Exact Equivalence with the Classical Augmented Lagrangian -/

section ClassicalEquivalence

variable {ι₀ ιₚ ιEq : Type*}

/-- Closed-form optimal regularization variable `t*(w)` for fixed `w` and `ρ > 0`:
`t*(w)_k = max (w₁ k * w₂ k) (-(ν₀ k / ρ))`. -/
noncomputable def optimalT (nu0 : ιₚ → ℝ) (ρ : ℝ) (w : MPCC.VarSpace ι₀ ιₚ) : ιₚ → ℝ :=
  fun k ↦ max (MPCC.vecW1 w k * MPCC.vecW2 w k) (-(nu0 k / ρ))

/-- Definitional unfolding of `NCL.optimalT`. -/
theorem optimalT_def (nu0 : ιₚ → ℝ) (ρ : ℝ) (w : MPCC.VarSpace ι₀ ιₚ) :
    optimalT nu0 ρ w = fun k ↦ max (MPCC.vecW1 w k * MPCC.vecW2 w k) (-(nu0 k / ρ)) := rfl

@[simp, grind =] theorem optimalT_apply (nu0 : ιₚ → ℝ) (ρ : ℝ)
    (w : MPCC.VarSpace ι₀ ιₚ) (k : ιₚ) :
    optimalT nu0 ρ w k = max (MPCC.vecW1 w k * MPCC.vecW2 w k) (-(nu0 k / ρ)) := rfl

private lemma optimalT_grad_mul_nonneg (nu0 : ιₚ → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {w : MPCC.VarSpace ι₀ ιₚ} {t : ιₚ → ℝ}
    (ht : ∀ k, MPCC.vecW1 w k * MPCC.vecW2 w k ≤ t k) (k : ιₚ) :
    0 ≤ (nu0 k + ρ * optimalT nu0 ρ w k) * (t k - optimalT nu0 ρ w k) := by
  rw [optimalT_apply]
  rcases le_total (MPCC.vecW1 w k * MPCC.vecW2 w k) (-(nu0 k / ρ)) with h | h
  · rw [max_eq_right h]
    have hzero : nu0 k + ρ * (-(nu0 k / ρ)) = 0 := by field_simp [hρ.ne']; ring
    rw [hzero, zero_mul]
  · rw [max_eq_left h]
    have h1 : 0 ≤ nu0 k + ρ * (MPCC.vecW1 w k * MPCC.vecW2 w k) := by
      have h' : -(MPCC.vecW1 w k * MPCC.vecW2 w k) ≤ nu0 k / ρ := neg_le.mp h
      rw [le_div_iff₀ hρ] at h'; linarith
    exact mul_nonneg h1 (sub_nonneg.mpr (ht k))

section ClassicalEquivalenceFin

variable [Fintype ιEq] [Fintype ιₚ]

/-- Classical Powell–Hestenes–Rockafellar augmented Lagrangian on `{w ≥ 0}`:
`φ(w) + λᵀ c(w) + (ρ/2) ‖c(w)‖² + (1/(2ρ)) ∑_k (max(0, ν₀ k + ρ w₁ k w₂ k)² - (ν₀ k)²)`. -/
noncomputable def classicalAugLag (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq)
    (lam : ιEq → ℝ) (nu0 : ιₚ → ℝ) (ρ : ℝ) (w : MPCC.VarSpace ι₀ ιₚ) : ℝ :=
  P.obj w + (lam ⬝ᵥ fun i ↦ P.eqCon i w) +
    (ρ / 2) * ((fun i ↦ P.eqCon i w) ⬝ᵥ (fun i ↦ P.eqCon i w)) +
    (1 / (2 * ρ)) * ∑ k : ιₚ,
      (max 0 (nu0 k + ρ * (MPCC.vecW1 w k * MPCC.vecW2 w k)) ^ 2 - nu0 k ^ 2)

/-- Definitional unfolding of `NCL.classicalAugLag`. -/
theorem classicalAugLag_def (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq)
    (lam : ιEq → ℝ) (nu0 : ιₚ → ℝ) (ρ : ℝ) (w : MPCC.VarSpace ι₀ ιₚ) :
    classicalAugLag P lam nu0 ρ w =
      P.obj w + (lam ⬝ᵥ fun i ↦ P.eqCon i w) +
        (ρ / 2) * ((fun i ↦ P.eqCon i w) ⬝ᵥ (fun i ↦ P.eqCon i w)) +
        (1 / (2 * ρ)) * ∑ k : ιₚ,
          (max 0 (nu0 k + ρ * (MPCC.vecW1 w k * MPCC.vecW2 w k)) ^ 2 - nu0 k ^ 2) := rfl

private lemma scalar_t_quad_identity {a ν ρ t : ℝ} (hρ : 0 < ρ) :
    ν * t + (ρ / 2) * t ^ 2 =
      (ρ / 2) * (t + ν / ρ) ^ 2 - ν ^ 2 / (2 * ρ) ∧
    (max a (-(ν / ρ)) + ν / ρ = max (ν + ρ * a) 0 / ρ) := by
  have hρne : ρ ≠ 0 := hρ.ne'
  refine ⟨by field_simp [hρne]; ring, ?_⟩
  rcases le_total (ν + ρ * a) 0 with h | h
  · have ha : a ≤ -(ν / ρ) := by rw [le_neg, div_le_iff₀ hρ]; linarith
    rw [max_eq_right ha, max_eq_right h]; field_simp [hρne]; ring
  · have ha : -(ν / ρ) ≤ a := by rw [neg_le, le_div_iff₀ hρ]; linarith
    rw [max_eq_left ha, max_eq_left h]; field_simp [hρne]; ring

/-- **Exact evaluation of `nclObjective` at `(r, t) = (c(w), optimalT nu0 ρ w)`**:
when `ρ > 0`, `nclObjective P lam nu0 ρ w (c w) (optimalT nu0 ρ w)` equals
`classicalAugLag P lam nu0 ρ w`. -/
theorem nclObjective_optimalT_eq_classicalAugLag
    (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq) (lam : ιEq → ℝ) (nu0 : ιₚ → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (w : MPCC.VarSpace ι₀ ιₚ) :
    nclObjective P lam nu0 ρ w (fun i ↦ P.eqCon i w) (optimalT nu0 ρ w) =
      classicalAugLag P lam nu0 ρ w := by
  have hρne : ρ ≠ 0 := hρ.ne'
  rw [nclObjective_def, classicalAugLag_def]
  have hsum :
      (nu0 ⬝ᵥ optimalT nu0 ρ w) + (ρ / 2) * (optimalT nu0 ρ w ⬝ᵥ optimalT nu0 ρ w) =
        (1 / (2 * ρ)) * ∑ k : ιₚ,
          (max 0 (nu0 k + ρ * (MPCC.vecW1 w k * MPCC.vecW2 w k)) ^ 2 - nu0 k ^ 2) := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 := (scalar_t_quad_identity (a := MPCC.vecW1 w k * MPCC.vecW2 w k)
      (ν := nu0 k) (t := optimalT nu0 ρ w k) hρ).1
    have h2 := (scalar_t_quad_identity (a := MPCC.vecW1 w k * MPCC.vecW2 w k)
      (ν := nu0 k) (t := optimalT nu0 ρ w k) hρ).2
    rw [show optimalT nu0 ρ w k * optimalT nu0 ρ w k = optimalT nu0 ρ w k ^ 2 by ring, h1]
    rw [optimalT_apply, h2, max_comm (nu0 k + ρ * (MPCC.vecW1 w k * MPCC.vecW2 w k)) 0]
    field_simp [hρne]
  linarith

/-- **Lower bound and exact attainment (`NCL` = Classical Augmented Lagrangian)**:
for any `ρ > 0` and any NCL-feasible `(w, r, t)`:
1. `classicalAugLag P lam nu0 ρ w ≤ nclObjective P lam nu0 ρ w r t`, and
2. equality holds if and only if `t = optimalT nu0 ρ w`. -/
theorem classicalAugLag_le_nclObjective
    (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq) (lam : ιEq → ℝ) (nu0 : ιₚ → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {w : MPCC.VarSpace ι₀ ιₚ} {r : ιEq → ℝ} {t : ιₚ → ℝ}
    (hfeas : IsSubproblemFeasible P w r t) :
    classicalAugLag P lam nu0 ρ w ≤ nclObjective P lam nu0 ρ w r t ∧
      (nclObjective P lam nu0 ρ w r t = classicalAugLag P lam nu0 ρ w ↔
        t = optimalT nu0 ρ w) := by
  have hr : r = fun i ↦ P.eqCon i w := funext fun i ↦ by linarith [hfeas.1 i]
  subst hr
  rw [← nclObjective_optimalT_eq_classicalAugLag P lam nu0 hρ w]
  have hdiff :
      nclObjective P lam nu0 ρ w (fun i ↦ P.eqCon i w) t -
        nclObjective P lam nu0 ρ w (fun i ↦ P.eqCon i w) (optimalT nu0 ρ w) =
      ∑ k : ιₚ, ((ρ / 2) * (t k - optimalT nu0 ρ w k) ^ 2 +
        (nu0 k + ρ * optimalT nu0 ρ w k) * (t k - optimalT nu0 ρ w k)) := by
    rw [nclObjective_def, nclObjective_def]
    simp only [dotProduct]
    have hsplit :
        (P.obj w + ∑ x, lam x * P.eqCon x w + ∑ x, nu0 x * t x +
          ρ / 2 * (∑ x, P.eqCon x w * P.eqCon x w + ∑ x, t x * t x)) -
        (P.obj w + ∑ x, lam x * P.eqCon x w + ∑ x, nu0 x * optimalT nu0 ρ w x +
          ρ / 2 * (∑ x, P.eqCon x w * P.eqCon x w +
            ∑ x, optimalT nu0 ρ w x * optimalT nu0 ρ w x)) =
        (∑ x, nu0 x * t x - ∑ x, nu0 x * optimalT nu0 ρ w x) +
          (ρ / 2 * ∑ x, t x * t x - ρ / 2 * ∑ x, optimalT nu0 ρ w x * optimalT nu0 ρ w x) := by
      ring
    rw [hsplit, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hlin_nonneg := optimalT_grad_mul_nonneg nu0 hρ hfeas.2.1
  have hterm_nonneg : ∀ k : ιₚ,
      0 ≤ (ρ / 2) * (t k - optimalT nu0 ρ w k) ^ 2 +
        (nu0 k + ρ * optimalT nu0 ρ w k) * (t k - optimalT nu0 ρ w k) := fun k ↦
    add_nonneg (by positivity) (hlin_nonneg k)
  have hsum_nonneg :
      0 ≤ nclObjective P lam nu0 ρ w (fun i ↦ P.eqCon i w) t -
        nclObjective P lam nu0 ρ w (fun i ↦ P.eqCon i w) (optimalT nu0 ρ w) := by
    rw [hdiff]; exact Finset.sum_nonneg fun k _ ↦ hterm_nonneg k
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩⟩
  have hsum0 : ∑ k : ιₚ, ((ρ / 2) * (t k - optimalT nu0 ρ w k) ^ 2 +
      (nu0 k + ρ * optimalT nu0 ρ w k) * (t k - optimalT nu0 ρ w k)) = 0 := by linarith [hdiff]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_nonneg k).mp hsum0
  exact funext fun k ↦ by
    have hk := hall k (Finset.mem_univ k)
    linarith [sq_eq_zero_iff.mp (by nlinarith [hρ, hlin_nonneg k] :
      (t k - optimalT nu0 ρ w k) ^ 2 = 0)]

/-- **Global optimality equivalence between the NCL subproblem and the classical augmented
Lagrangian**: for `ρ > 0`, `(w*, r*, t*)` is a global minimizer of the NCL subproblem iff
`r* = c(w*)`, `t* = optimalT nu0 ρ w*`, and `w*` globally minimizes `classicalAugLag P lam nu0 ρ`
over `{w | w₀ ≥ 0 ∧ w₁ ≥ 0 ∧ w₂ ≥ 0}`. -/
theorem isMinOn_nclSubproblem_iff_classicalAugLag
    (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq) (lam : ιEq → ℝ) (nu0 : ιₚ → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (w : MPCC.VarSpace ι₀ ιₚ) (r : ιEq → ℝ) (t : ιₚ → ℝ) :
    (IsSubproblemFeasible P w r t ∧
      ∀ w' r' t', IsSubproblemFeasible P w' r' t' →
        nclObjective P lam nu0 ρ w r t ≤ nclObjective P lam nu0 ρ w' r' t') ↔
      (r = (fun i ↦ P.eqCon i w) ∧ t = optimalT nu0 ρ w ∧
        (∀ j, 0 ≤ MPCC.vecW0 w j) ∧ (∀ k, 0 ≤ MPCC.vecW1 w k) ∧ (∀ k, 0 ≤ MPCC.vecW2 w k) ∧
        ∀ w', (∀ j, 0 ≤ MPCC.vecW0 w' j) → (∀ k, 0 ≤ MPCC.vecW1 w' k) →
          (∀ k, 0 ≤ MPCC.vecW2 w' k) →
          classicalAugLag P lam nu0 ρ w ≤ classicalAugLag P lam nu0 ρ w') := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    have hr : r = fun i ↦ P.eqCon i w := funext fun i ↦ by linarith [hfeas.1 i]
    have hopt_feas : IsSubproblemFeasible P w (fun i ↦ P.eqCon i w) (optimalT nu0 ρ w) :=
      ⟨fun _ ↦ sub_self _, fun k ↦ le_max_left _ _, hfeas.2.2.1, hfeas.2.2.2.1, hfeas.2.2.2.2⟩
    have hle := hmin w (fun i ↦ P.eqCon i w) (optimalT nu0 ρ w) hopt_feas
    rw [nclObjective_optimalT_eq_classicalAugLag P lam nu0 hρ w] at hle
    have heq := le_antisymm hle (classicalAugLag_le_nclObjective P lam nu0 hρ hfeas).1
    refine ⟨hr, (classicalAugLag_le_nclObjective P lam nu0 hρ hfeas).2.mp heq,
      hfeas.2.2.1, hfeas.2.2.2.1, hfeas.2.2.2.2, fun w' hw0' hw1' hw2' ↦ ?_⟩
    have hfeas' : IsSubproblemFeasible P w' (fun i ↦ P.eqCon i w') (optimalT nu0 ρ w') :=
      ⟨fun _ ↦ sub_self _, fun k ↦ le_max_left _ _, hw0', hw1', hw2'⟩
    calc classicalAugLag P lam nu0 ρ w
        = nclObjective P lam nu0 ρ w r t := heq.symm
      _ ≤ nclObjective P lam nu0 ρ w' (fun i ↦ P.eqCon i w') (optimalT nu0 ρ w') :=
          hmin w' _ _ hfeas'
      _ = classicalAugLag P lam nu0 ρ w' := nclObjective_optimalT_eq_classicalAugLag P lam nu0 hρ w'
  · rintro ⟨rfl, rfl, hw0, hw1, hw2, hmin⟩
    refine ⟨⟨fun _ ↦ sub_self _, fun k ↦ le_max_left _ _, hw0, hw1, hw2⟩, fun w' r' t' hfeas' ↦ ?_⟩
    calc nclObjective P lam nu0 ρ w (fun i ↦ P.eqCon i w) (optimalT nu0 ρ w)
        = classicalAugLag P lam nu0 ρ w := nclObjective_optimalT_eq_classicalAugLag P lam nu0 hρ w
      _ ≤ classicalAugLag P lam nu0 ρ w' := hmin w' hfeas'.2.2.1 hfeas'.2.2.2.1 hfeas'.2.2.2.2
      _ ≤ nclObjective P lam nu0 ρ w' r' t' :=
          (classicalAugLag_le_nclObjective P lam nu0 hρ hfeas').1

/-- **Local optimality equivalence between the NCL subproblem and the classical augmented
Lagrangian**: for `ρ > 0` and `P.eqCon` continuous at `w*`, `(w*, r*, t*)` is a local minimizer
of `nclObjective P lam nu0 ρ` on `subproblemFeasibleSet P` iff `r* = c(w*)`,
`t* = optimalT nu0 ρ w*`, and `w*` locally minimizes `classicalAugLag P lam nu0 ρ` on
`{w' | w₀' ≥ 0 ∧ w₁' ≥ 0 ∧ w₂' ≥ 0}`. -/
theorem isLocalMinOn_nclSubproblem_iff_classicalAugLag
    (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq) (lam : ιEq → ℝ) (nu0 : ιₚ → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (w : MPCC.VarSpace ι₀ ιₚ) (r : ιEq → ℝ) (t : ιₚ → ℝ)
    (hEq : ∀ i, ContinuousAt (P.eqCon i) w) :
    (IsSubproblemFeasible P w r t ∧
      IsLocalMinOn (fun z : SubproblemSpace ι₀ ιₚ ιEq ↦
          nclObjective P lam nu0 ρ z.1 z.2.1 z.2.2)
        (subproblemFeasibleSet P) (w, r, t)) ↔
      (r = (fun i ↦ P.eqCon i w) ∧ t = optimalT nu0 ρ w ∧
        (∀ j, 0 ≤ MPCC.vecW0 w j) ∧ (∀ k, 0 ≤ MPCC.vecW1 w k) ∧
        (∀ k, 0 ≤ MPCC.vecW2 w k) ∧
        IsLocalMinOn (classicalAugLag P lam nu0 ρ)
          {w' | (∀ j, 0 ≤ MPCC.vecW0 w' j) ∧ (∀ k, 0 ≤ MPCC.vecW1 w' k) ∧
            (∀ k, 0 ≤ MPCC.vecW2 w' k)} w) := by
  let S_w : Set (MPCC.VarSpace ι₀ ιₚ) :=
    {w' | (∀ j, 0 ≤ MPCC.vecW0 w' j) ∧ (∀ k, 0 ≤ MPCC.vecW1 w' k) ∧
      (∀ k, 0 ≤ MPCC.vecW2 w' k)}
  constructor
  · rintro ⟨hfeas, hloc⟩
    have hr : r = fun i ↦ P.eqCon i w := funext fun i ↦ by linarith [hfeas.1 i]
    have ht_eq : t = optimalT nu0 ρ w := by
      by_contra hne
      obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hne
      let tStar : ιₚ → ℝ := optimalT nu0 ρ w
      let γ : ℝ → SubproblemSpace ι₀ ιₚ ιEq := fun s ↦ (w, r, (1 - s) • t + s • tStar)
      have hγ_cont : Continuous γ :=
        continuous_const.prodMk (continuous_const.prodMk
          (((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)))
      have hγ0 : γ 0 = (w, r, t) := by simp [γ]
      have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[subproblemFeasibleSet P] (w, r, t)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ ?_ ?_
        · rw [← hγ0]
          exact hγ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
        refine ⟨hfeas.1, fun k ↦ ?_, hfeas.2.2.1, hfeas.2.2.2.1, hfeas.2.2.2.2⟩
        have h1 : (1 - s) * (MPCC.vecW1 w k * MPCC.vecW2 w k) ≤ (1 - s) * t k :=
          mul_le_mul_of_nonneg_left (hfeas.2.1 k) (sub_nonneg.mpr hs.2.le)
        have h2 : s * (MPCC.vecW1 w k * MPCC.vecW2 w k) ≤ s * tStar k :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) hs.1.le
        simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      have hev_le : ∀ᶠ s in 𝓝[>] (0 : ℝ),
          nclObjective P lam nu0 ρ w r t ≤
            nclObjective P lam nu0 ρ w r ((1 - s) • t + s • tStar) :=
        hγ_tend.eventually hloc
      obtain ⟨s, hle_s, hs_mem⟩ := (hev_le.and (Ioo_mem_nhdsGT zero_lt_one)).exists
      have hs0 : 0 < s := hs_mem.1
      have hs1 : s < 1 := hs_mem.2
      have h2s : 0 < 2 - s := by linarith
      let δ : ιₚ → ℝ := fun k ↦ t k - tStar k
      have hlin_nn := optimalT_grad_mul_nonneg nu0 hρ hfeas.2.1
      have hdiff_s :
          nclObjective P lam nu0 ρ w r t -
            nclObjective P lam nu0 ρ w r ((1 - s) • t + s • tStar) =
          ∑ k : ιₚ, (s * ((nu0 k + ρ * tStar k) * δ k) +
            (ρ / 2) * s * (2 - s) * (δ k) ^ 2) := by
        rw [nclObjective_def, nclObjective_def]
        simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hsplit :
            (P.obj w + ∑ i, lam i * r i + ∑ k, nu0 k * t k +
              ρ / 2 * (∑ i, r i * r i + ∑ k, t k * t k)) -
            (P.obj w + ∑ i, lam i * r i + ∑ k, nu0 k * ((1 - s) * t k + s * tStar k) +
              ρ / 2 * (∑ i, r i * r i +
                ∑ k, ((1 - s) * t k + s * tStar k) * ((1 - s) * t k + s * tStar k))) =
            (∑ k, nu0 k * t k - ∑ k, nu0 k * ((1 - s) * t k + s * tStar k)) +
              (ρ / 2 * ∑ k, t k * t k -
                ρ / 2 * ∑ k, ((1 - s) * t k + s * tStar k) * ((1 - s) * t k + s * tStar k)) := by
          ring
        rw [hsplit, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [δ]; ring
      have hterm_nn : ∀ k : ιₚ,
          0 ≤ s * ((nu0 k + ρ * tStar k) * δ k) + (ρ / 2) * s * (2 - s) * (δ k) ^ 2 :=
        fun k ↦ add_nonneg (mul_nonneg hs0.le (hlin_nn k)) (by positivity)
      have hterm_pos :
          0 < s * ((nu0 k₀ + ρ * tStar k₀) * δ k₀) + (ρ / 2) * s * (2 - s) * (δ k₀) ^ 2 := by
        have hsq : 0 < (δ k₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hk₀)
        have hquad : 0 < (ρ / 2) * s * (2 - s) * (δ k₀) ^ 2 := by positivity
        have hlin : 0 ≤ s * ((nu0 k₀ + ρ * tStar k₀) * δ k₀) := mul_nonneg hs0.le (hlin_nn k₀)
        linarith
      have hsum_pos :
          0 < ∑ k : ιₚ, (s * ((nu0 k + ρ * tStar k) * δ k) +
            (ρ / 2) * s * (2 - s) * (δ k) ^ 2) :=
        Finset.sum_pos' (fun k _ ↦ hterm_nn k) ⟨k₀, Finset.mem_univ k₀, hterm_pos⟩
      linarith
    refine ⟨hr, ht_eq, hfeas.2.2.1, hfeas.2.2.2.1, hfeas.2.2.2.2, ?_⟩
    subst hr; subst ht_eq
    let g : MPCC.VarSpace ι₀ ιₚ → SubproblemSpace ι₀ ιₚ ιEq :=
      fun w' ↦ (w', (fun i ↦ P.eqCon i w'), optimalT nu0 ρ w')
    have hg_cont : ContinuousAt g w := by
      refine continuousAt_id.prodMk
        ((continuousAt_pi.mpr hEq).prodMk (continuousAt_pi.mpr fun k ↦ ?_))
      have hc1 : ContinuousAt (fun w' : MPCC.VarSpace ι₀ ιₚ ↦ MPCC.vecW1 w' k) w :=
        (PiLp.continuous_apply 2 (fun _ : MPCC.VarIdx ι₀ ιₚ ↦ ℝ) (.inr (.inl k))).continuousAt
      have hc2 : ContinuousAt (fun w' : MPCC.VarSpace ι₀ ιₚ ↦ MPCC.vecW2 w' k) w :=
        (PiLp.continuous_apply 2 (fun _ : MPCC.VarIdx ι₀ ιₚ ↦ ℝ) (.inr (.inr k))).continuousAt
      exact (hc1.mul hc2).max continuousAt_const
    have hg_tend : Tendsto g (𝓝[S_w] w)
        (𝓝[subproblemFeasibleSet P] (w, (fun i ↦ P.eqCon i w), optimalT nu0 ρ w)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g
        (hg_cont.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with w' hw'
      exact ⟨fun _ ↦ sub_self _, fun k ↦ le_max_left _ _, hw'.1, hw'.2.1, hw'.2.2⟩
    have hpull := hg_tend.eventually hloc
    rw [IsLocalMinOn, IsMinFilter]
    filter_upwards [hpull] with w' hw'
    simpa only [g, nclObjective_optimalT_eq_classicalAugLag P lam nu0 hρ] using hw'
  · rintro ⟨rfl, rfl, hw0, hw1, hw2, hloc⟩
    refine ⟨⟨fun _ ↦ sub_self _, fun k ↦ le_max_left _ _, hw0, hw1, hw2⟩, ?_⟩
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Filter.eventually_iff_exists_mem]
      at hloc ⊢
    obtain ⟨U, hU, hle⟩ := hloc
    refine ⟨U ×ˢ Set.univ, prod_mem_nhds hU Filter.univ_mem, ?_⟩
    rintro ⟨w', r', t'⟩ ⟨hw'U, _⟩ hfeas'
    calc nclObjective P lam nu0 ρ w (fun i ↦ P.eqCon i w) (optimalT nu0 ρ w)
        = classicalAugLag P lam nu0 ρ w := nclObjective_optimalT_eq_classicalAugLag P lam nu0 hρ w
      _ ≤ classicalAugLag P lam nu0 ρ w' :=
          hle w' hw'U ⟨hfeas'.2.2.1, hfeas'.2.2.2.1, hfeas'.2.2.2.2⟩
      _ ≤ nclObjective P lam nu0 ρ w' r' t' :=
          (classicalAugLag_le_nclObjective P lam nu0 hρ hfeas').1

end ClassicalEquivalenceFin

end ClassicalEquivalence

/-! ### 3. Feasibility Problem and Infinite-Penalty Global Fallback -/

section FeasibilityProblem

variable {ι₀ ιₚ ιEq : Type*} [Fintype ιEq] [Fintype ιₚ]

/-- Objective of the NCL feasibility problem: `‖r‖₂² + ‖t‖₂²`. -/
def feasibilityObjective (r : ιEq → ℝ) (t : ιₚ → ℝ) : ℝ :=
  (r ⬝ᵥ r) + (t ⬝ᵥ t)

/-- Definitional unfolding of `NCL.feasibilityObjective`. -/
theorem feasibilityObjective_def (r : ιEq → ℝ) (t : ιₚ → ℝ) :
    feasibilityObjective r t = (r ⬝ᵥ r) + (t ⬝ᵥ t) := rfl

/-- The feasibility objective `‖r‖₂² + ‖t‖₂²` is always nonnegative. -/
theorem feasibilityObjective_nonneg (r : ιEq → ℝ) (t : ιₚ → ℝ) :
    0 ≤ feasibilityObjective r t :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

/-- `feasibilityObjective r t = 0` iff `r = 0 ∧ t = 0`. -/
theorem feasibilityObjective_eq_zero_iff (r : ιEq → ℝ) (t : ιₚ → ℝ) :
    feasibilityObjective r t = 0 ↔ r = 0 ∧ t = 0 := by
  rw [feasibilityObjective_def, dotProduct, dotProduct]
  have h1 : 0 ≤ ∑ i : ιEq, r i * r i := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have h2 : 0 ≤ ∑ k : ιₚ, t k * t k := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  refine ⟨fun h ↦ ⟨funext fun i ↦ mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (r j)).mp (by linarith)
        i (Finset.mem_univ i)),
    funext fun k ↦ mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (t j)).mp (by linarith)
        k (Finset.mem_univ k))⟩, by rintro ⟨rfl, rfl⟩; simp⟩

/-- Canonical `Optimization.NonlinearProgram` representation of the NCL feasibility problem
`min ‖r‖₂² + ‖t‖₂²` over `IsSubproblemFeasible P w r t`. -/
def feasibilityNLP (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq) :
    Optimization.NonlinearProgram (SubproblemSpace ι₀ ιₚ ιEq) ιEq
      (MPCC.VerticalMPCC.NLPIneqIdx ι₀ ιₚ) where
  obj z := feasibilityObjective z.2.1 z.2.2
  eqCon i z := P.eqCon i z.1 - z.2.1 i
  ineqCon
    | .inl j => fun z ↦ MPCC.vecW0 z.1 j
    | .inr (.inl k) => fun z ↦ MPCC.vecW1 z.1 k
    | .inr (.inr (.inl k)) => fun z ↦ MPCC.vecW2 z.1 k
    | .inr (.inr (.inr k)) => fun z ↦ z.2.2 k - MPCC.vecW1 z.1 k * MPCC.vecW2 z.1 k

@[simp, grind =] theorem feasibilityNLP_obj (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq)
    (z : SubproblemSpace ι₀ ιₚ ιEq) :
    (feasibilityNLP P).obj z = feasibilityObjective z.2.1 z.2.2 := rfl

@[simp, grind =] theorem feasibilityNLP_eqCon (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq)
    (i : ιEq) (z : SubproblemSpace ι₀ ιₚ ιEq) :
    (feasibilityNLP P).eqCon i z = P.eqCon i z.1 - z.2.1 i := rfl

@[simp, grind =] theorem feasibilityNLP_ineqCon_w0 (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq)
    (j : ι₀) (z : SubproblemSpace ι₀ ιₚ ιEq) :
    (feasibilityNLP P).ineqCon (.inl j) z = MPCC.vecW0 z.1 j := rfl

@[simp, grind =] theorem feasibilityNLP_ineqCon_w1 (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq)
    (k : ιₚ) (z : SubproblemSpace ι₀ ιₚ ιEq) :
    (feasibilityNLP P).ineqCon (.inr (.inl k)) z = MPCC.vecW1 z.1 k := rfl

@[simp, grind =] theorem feasibilityNLP_ineqCon_w2 (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq)
    (k : ιₚ) (z : SubproblemSpace ι₀ ιₚ ιEq) :
    (feasibilityNLP P).ineqCon (.inr (.inr (.inl k))) z = MPCC.vecW2 z.1 k := rfl

@[simp, grind =] theorem feasibilityNLP_ineqCon_t (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq)
    (k : ιₚ) (z : SubproblemSpace ι₀ ιₚ ιEq) :
    (feasibilityNLP P).ineqCon (.inr (.inr (.inr k))) z =
      z.2.2 k - MPCC.vecW1 z.1 k * MPCC.vecW2 z.1 k := rfl

/-- Exact feasibility equivalence between `(feasibilityNLP P).IsFeasible (w, r, t)` and
`IsSubproblemFeasible P w r t`. -/
@[grind =] theorem isFeasible_feasibilityNLP_iff (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq)
    (w : MPCC.VarSpace ι₀ ιₚ) (r : ιEq → ℝ) (t : ιₚ → ℝ) :
    (feasibilityNLP P).IsFeasible (w, r, t) ↔ IsSubproblemFeasible P w r t :=
  isFeasible_subproblemNLP_iff P 0 0 0 w r t

/-- **Exact infeasibility detection via the feasibility problem**:
the vertical MPCC `P` is feasible iff the feasibility problem attains objective value `0`. -/
theorem exists_isFeasible_iff_exists_feasibilityObjective_eq_zero
    (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq) :
    (∃ w, P.IsFeasible w) ↔
      ∃ w r t, IsSubproblemFeasible P w r t ∧ feasibilityObjective r t = 0 :=
  ⟨fun ⟨w, hw⟩ ↦ ⟨w, 0, 0, (isSubproblemFeasible_zero_iff P w).mpr hw,
      (feasibilityObjective_eq_zero_iff 0 0).mpr ⟨rfl, rfl⟩⟩,
   fun ⟨w, r, t, hfeas, h0⟩ ↦ by
      rcases (feasibilityObjective_eq_zero_iff r t).mp h0 with ⟨rfl, rfl⟩
      exact ⟨w, (isSubproblemFeasible_zero_iff P w).mp hfeas⟩⟩

/-- Pointwise rescaled limit: `nclObjective P lam nu0 ρ w r t / (ρ / 2) → feasibilityObjective r t`
as `ρ → +∞`. -/
theorem tendsto_nclObjective_div_half_rho_atTop
    (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq) (lam : ιEq → ℝ) (nu0 : ιₚ → ℝ)
    (w : MPCC.VarSpace ι₀ ιₚ) (r : ιEq → ℝ) (t : ιₚ → ℝ) :
    Tendsto (fun ρ : ℝ ↦ nclObjective P lam nu0 ρ w r t / (ρ / 2)) atTop
      (𝓝 (feasibilityObjective r t)) := by
  set c₀ : ℝ := P.obj w + (lam ⬝ᵥ r) + (nu0 ⬝ᵥ t)
  have hev : (fun ρ : ℝ ↦ nclObjective P lam nu0 ρ w r t / (ρ / 2)) =ᶠ[atTop]
      (fun ρ : ℝ ↦ (2 * c₀) * ρ⁻¹ + feasibilityObjective r t) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    rw [nclObjective_def, feasibilityObjective_def]
    have hρne : ρ ≠ 0 := hρ.ne'; dsimp [c₀]; field_simp [hρne]
  rw [tendsto_congr' hev]
  simpa [zero_add] using
    (by simpa [mul_zero] using (tendsto_inv_atTop_zero.const_mul (2 * c₀)) :
      Tendsto (fun ρ : ℝ ↦ (2 * c₀) * ρ⁻¹) atTop (𝓝 0)).add_const (feasibilityObjective r t)

/-- **Global-minimizer fallback to the feasibility problem as `ρ_n → +∞`**:
if `(w n, r n, t n) → (wStar, rStar, tStar)` is a converging sequence of global minimizers of the
NCL subproblem with `ρ n → +∞`, `(lamBar n) / ρ n → 0`, `(nu0Bar n) / ρ n → 0`, and `P.obj` and
`P.eqCon` are continuous at `wStar`, then `(wStar, rStar, tStar)` is a global minimizer of
`feasibilityObjective` over `IsSubproblemFeasible P`. -/
theorem isMin_feasibility_of_tendsto_nclMin_atTop [Finite ι₀]
    (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq)
    {lamBar : ℕ → ιEq → ℝ} {nu0Bar : ℕ → ιₚ → ℝ} {ρ : ℕ → ℝ}
    {w : ℕ → MPCC.VarSpace ι₀ ιₚ} {r : ℕ → ιEq → ℝ} {t : ℕ → ιₚ → ℝ}
    {wStar : MPCC.VarSpace ι₀ ιₚ} {rStar : ιEq → ℝ} {tStar : ιₚ → ℝ}
    (hρ : Tendsto ρ atTop atTop)
    (hlam : Tendsto (fun n i ↦ lamBar n i / ρ n) atTop (𝓝 0))
    (hnu0 : Tendsto (fun n k ↦ nu0Bar n k / ρ n) atTop (𝓝 0))
    (hw : Tendsto w atTop (𝓝 wStar)) (hr : Tendsto r atTop (𝓝 rStar))
    (ht : Tendsto t atTop (𝓝 tStar))
    (hObj : ContinuousAt P.obj wStar) (hEq : ∀ i, ContinuousAt (P.eqCon i) wStar)
    (hfeas : ∀ n, IsSubproblemFeasible P (w n) (r n) (t n))
    (hmin : ∀ n w' r' t', IsSubproblemFeasible P w' r' t' →
      nclObjective P (lamBar n) (nu0Bar n) (ρ n) (w n) (r n) (t n) ≤
        nclObjective P (lamBar n) (nu0Bar n) (ρ n) w' r' t') :
    IsSubproblemFeasible P wStar rStar tStar ∧
      ∀ w' r' t', IsSubproblemFeasible P w' r' t' →
        feasibilityObjective rStar tStar ≤ feasibilityObjective r' t' := by
  let _ : Fintype ι₀ := Fintype.ofFinite ι₀
  have hw0_c : ∀ j, Tendsto (fun n ↦ MPCC.vecW0 (w n) j) atTop (𝓝 (MPCC.vecW0 wStar j)) :=
    fun j ↦ ((MPCC.coordCLM (.inl j)).continuous.tendsto wStar).comp hw
  have hw1_c : ∀ k, Tendsto (fun n ↦ MPCC.vecW1 (w n) k) atTop (𝓝 (MPCC.vecW1 wStar k)) :=
    fun k ↦ ((MPCC.coordCLM (.inr (.inl k))).continuous.tendsto wStar).comp hw
  have hw2_c : ∀ k, Tendsto (fun n ↦ MPCC.vecW2 (w n) k) atTop (𝓝 (MPCC.vecW2 wStar k)) :=
    fun k ↦ ((MPCC.coordCLM (.inr (.inr k))).continuous.tendsto wStar).comp hw
  have hr_c : ∀ i, Tendsto (fun n ↦ r n i) atTop (𝓝 (rStar i)) :=
    fun i ↦ ((continuous_apply i).tendsto rStar).comp hr
  have ht_c : ∀ k, Tendsto (fun n ↦ t n k) atTop (𝓝 (tStar k)) :=
    fun k ↦ ((continuous_apply k).tendsto tStar).comp ht
  have hfeas_star : IsSubproblemFeasible P wStar rStar tStar :=
    ⟨fun i ↦ tendsto_nhds_unique (((hEq i).tendsto.comp hw).sub (hr_c i))
        (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ((hfeas n).1 i).symm)),
     fun k ↦ le_of_tendsto_of_tendsto ((hw1_c k).mul (hw2_c k)) (ht_c k)
        (Eventually.of_forall fun n ↦ (hfeas n).2.1 k),
     fun j ↦ ge_of_tendsto (hw0_c j) (Eventually.of_forall fun n ↦ (hfeas n).2.2.1 j),
     fun k ↦ ge_of_tendsto (hw1_c k) (Eventually.of_forall fun n ↦ (hfeas n).2.2.2.1 k),
     fun k ↦ ge_of_tendsto (hw2_c k) (Eventually.of_forall fun n ↦ (hfeas n).2.2.2.2 k)⟩
  refine ⟨hfeas_star, fun w' r' t' hfeas' ↦ ?_⟩
  have hresc_lim : ∀ (u : ℕ → MPCC.VarSpace ι₀ ιₚ) (ru : ℕ → ιEq → ℝ) (tu : ℕ → ιₚ → ℝ)
      (u0 : MPCC.VarSpace ι₀ ιₚ) (ru0 : ιEq → ℝ) (tu0 : ιₚ → ℝ),
      Tendsto (fun n ↦ P.obj (u n)) atTop (𝓝 (P.obj u0)) →
      Tendsto ru atTop (𝓝 ru0) → Tendsto tu atTop (𝓝 tu0) →
      Tendsto (fun n ↦ nclObjective P (lamBar n) (nu0Bar n) (ρ n) (u n) (ru n) (tu n) / (ρ n / 2))
        atTop (𝓝 (feasibilityObjective ru0 tu0)) := by
    intro u ru tu u0 ru0 tu0 hu hru htu
    have hρ_inv : Tendsto (fun n ↦ (ρ n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hρ
    have hev : (fun n ↦ nclObjective P (lamBar n) (nu0Bar n) (ρ n) (u n) (ru n) (tu n) / (ρ n / 2))
        =ᶠ[atTop] fun n ↦ 2 * P.obj (u n) * (ρ n)⁻¹ +
          2 * (∑ i : ιEq, (lamBar n i / ρ n) * ru n i) +
          2 * (∑ k : ιₚ, (nu0Bar n k / ρ n) * tu n k) +
          ((∑ i : ιEq, ru n i * ru n i) + (∑ k : ιₚ, tu n k * tu n k)) := by
      filter_upwards [hρ.eventually (eventually_gt_atTop 0)] with n hρn
      rw [nclObjective_def]; simp only [dotProduct]
      have hne : ρ n ≠ 0 := hρn.ne'
      have h1 : (∑ i : ιEq, (lamBar n i / ρ n) * ru n i) =
          (∑ i : ιEq, lamBar n i * ru n i) / ρ n := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ div_mul_eq_mul_div ..
      have h2 : (∑ k : ιₚ, (nu0Bar n k / ρ n) * tu n k) =
          (∑ k : ιₚ, nu0Bar n k * tu n k) / ρ n := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ div_mul_eq_mul_div ..
      rw [h1, h2]; field_simp [hne]
    rw [tendsto_congr' hev]
    have ht1 : Tendsto (fun n ↦ 2 * P.obj (u n) * (ρ n)⁻¹) atTop (𝓝 0) := by
      simpa using (hu.const_mul 2).mul hρ_inv
    have ht2 : Tendsto (fun n ↦ 2 * ∑ i : ιEq, (lamBar n i / ρ n) * ru n i) atTop (𝓝 0) := by
      simpa using (tendsto_finsetSum Finset.univ fun i _ ↦
        ((((continuous_apply i).tendsto 0).comp hlam).mul
          (((continuous_apply i).tendsto ru0).comp hru))).const_mul 2
    have ht3 : Tendsto (fun n ↦ 2 * ∑ k : ιₚ, (nu0Bar n k / ρ n) * tu n k) atTop (𝓝 0) := by
      simpa using (tendsto_finsetSum Finset.univ fun k _ ↦
        ((((continuous_apply k).tendsto 0).comp hnu0).mul
          (((continuous_apply k).tendsto tu0).comp htu))).const_mul 2
    have ht4 : Tendsto (fun n ↦ (∑ i : ιEq, ru n i * ru n i) + (∑ k : ιₚ, tu n k * tu n k))
        atTop (𝓝 (feasibilityObjective ru0 tu0)) := by
      rw [feasibilityObjective_def, dotProduct, dotProduct]
      exact (tendsto_finsetSum Finset.univ fun i _ ↦
        ((((continuous_apply i).tendsto ru0).comp hru).mul
          (((continuous_apply i).tendsto ru0).comp hru))).add
        (tendsto_finsetSum Finset.univ fun k _ ↦
          ((((continuous_apply k).tendsto tu0).comp htu).mul
            (((continuous_apply k).tendsto tu0).comp htu)))
    simpa using (((ht1.add ht2).add ht3).add ht4)
  refine le_of_tendsto_of_tendsto
    (hresc_lim w r t wStar rStar tStar (hObj.tendsto.comp hw) hr ht)
    (hresc_lim (fun _ ↦ w') (fun _ ↦ r') (fun _ ↦ t') w' r' t'
      tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds) ?_
  filter_upwards [hρ.eventually (eventually_gt_atTop 0)] with n hρn
  exact div_le_div_of_nonneg_right (hmin n w' r' t' hfeas') (half_pos hρn).le

end FeasibilityProblem

end NCL

end Papers.arxiv_2510_13333

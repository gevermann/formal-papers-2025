/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Blanco, Miguel A. Pozo, Justo
   Puerto, Alberto Torrejon, "Linear, nested, and quadratic ordered measures: Computation and
   incorporation into optimization problems", arXiv:2503.18097,
   https://arxiv.org/abs/2503.18097. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Papers.arxiv_2503_18097.NestedMeasures
public import Papers.arxiv_2503_18097.QuadraticMeasures

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Scenario Analysis in Linear Programming with Ordered Measures

Formalization of Section 6.1 (`\label{sec:polyhedron}`, `\label{fig:polyhedron}`) of
`arXiv:2503.18097`, embedding `lMeasure`, `nestedMeasure`, `meanAD`, `qMeasure`, and
`combinedQMeasure` over `nonnegHalfspacePolyhedron A b`:

1. **General LP scenario embeddings**: single-level LP/MILP/KKT reformulations matching optimal
   values over `nonnegHalfspacePolyhedron A b` (`isLeast_lpScenario_*_iff`).
2. **Planar pentagon H/V equivalence**: `pentagonPolyhedron_eq_convexHull`, proving exact equality
   between `{z ∈ ℝ² | z ≥ 0 ∧ pentagonA *ᵥ z ≤ pentagonB}` and the convex hull of the five
   vertices `(2, 3), (5, 1), (7, 4), (4, 8), (1, 6)`.
3. **Exact global optima & criterion separation**: exact `IsLeast` characterizations over
   `pentagonPolyhedron` for `ℓ-mean` (`-(96 / 5)` at `(4, 8)`), `ℓ-max` (`18` at `(2, 3)`), and
   `ℓ-median` (`-(1520 / 53)` at `(320 / 53, 280 / 53)`), together with strict criterion separation
   and negative infeasibility witness (`pentagon_criterion_separation`).

## Main declarations

- **Nonnegative halfspace polyhedron**: `nonnegHalfspacePolyhedron`,
  `nonnegHalfspacePolyhedron_def`, `mem_nonnegHalfspacePolyhedron_iff`,
  `convex_nonnegHalfspacePolyhedron`, `isClosed_nonnegHalfspacePolyhedron`.
- **Single-level LP scenario embeddings**: `isLeast_lpScenario_l1_iff`,
  `isLeast_lpScenario_l2_iff`, `isLeast_lpScenario_l3Repaired_iff`,
  `isLeast_lpScenario_n1Repaired_iff`, `isLeast_lpScenario_n2Repaired_iff`,
  `isLeast_lpScenario_meanAD_n1_iff`, `isLeast_lpScenario_q0_iff`,
  `isLeast_lpScenario_qLinearized_iff`, `isLeast_lpScenario_combinedQ_iff`,
  `isLeast_lpScenario_combinedQLinearized_iff`.
- **Planar pentagon (`\label{sec:polyhedron}`, `\label{fig:polyhedron}`)**: `pentagonA`,
  `pentagonB`, `pentagonCostMatrix`, `pentagonPolyhedron`, `pentagonPolyhedron_eq_convexHull`,
  `isLeast_pentagon_lMean`, `isLeast_pentagon_lMax`, `isLeast_pentagon_lMedian`,
  `pentagon_criterion_separation`.

## Source correspondence

Formalized from Victor Blanco, Miguel A. Pozo, Justo Puerto, Alberto Torrejon,
*Linear, nested, and quadratic ordered measures: Computation and incorporation into optimization
problems* (`arXiv:2503.18097`), Section 6.1 (`\label{sec:polyhedron}`, `\label{fig:polyhedron}`),
inside `namespace Papers.«arxiv-2503.18097»`.
-/

@[expose] public section

namespace Papers.arxiv_2503_18097

open Finset
open scoped Matrix

/-! ### 1. Nonnegative Half-Space Polyhedra and Single-Level LP Embeddings -/

section LinearProgrammingScenarios

/-- Nonnegative half-space polyhedron `{z : d → ℝ | A *ᵥ z ≤ b ∧ ∀ j, 0 ≤ z j}`
(`\label{sec:polyhedron}`). -/
def nonnegHalfspacePolyhedron {m d : Type*} [Fintype d] (A : Matrix m d ℝ) (b : m → ℝ) :
    Set (d → ℝ) :=
  A.halfspacePolyhedron b ∩ {z | ∀ j, 0 ≤ z j}

theorem nonnegHalfspacePolyhedron_def {m d : Type*} [Fintype d] (A : Matrix m d ℝ) (b : m → ℝ) :
    nonnegHalfspacePolyhedron A b = A.halfspacePolyhedron b ∩ {z | ∀ j, 0 ≤ z j} :=
  rfl

@[simp, grind =]
theorem mem_nonnegHalfspacePolyhedron_iff {m d : Type*} [Fintype d] {A : Matrix m d ℝ}
    {b : m → ℝ} {z : d → ℝ} :
    z ∈ nonnegHalfspacePolyhedron A b ↔ A *ᵥ z ≤ b ∧ ∀ j, 0 ≤ z j :=
  Iff.rfl

/-- Every `nonnegHalfspacePolyhedron` is convex. -/
theorem convex_nonnegHalfspacePolyhedron {m d : Type*} [Fintype d] (A : Matrix m d ℝ)
    (b : m → ℝ) : Convex ℝ (nonnegHalfspacePolyhedron A b) := by
  refine (A.convex_halfspacePolyhedron b).inter ?_
  intro x hx y hy a b' ha hb' _ j
  exact add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb' (hy j))

/-- Every `nonnegHalfspacePolyhedron` is closed in the product topology on `d → ℝ`. -/
theorem isClosed_nonnegHalfspacePolyhedron {m d : Type*} [Fintype d] (A : Matrix m d ℝ)
    (b : m → ℝ) : IsClosed (nonnegHalfspacePolyhedron A b) := by
  refine (A.isClosed_halfspacePolyhedron b).inter ?_
  have hpi : {z : d → ℝ | ∀ j, 0 ≤ z j} = ⋂ j : d, {z : d → ℝ | (0 : ℝ) ≤ z j} := by
    ext z; simp
  rw [hpi]
  exact isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)

section Embeddings

variable {m d n : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
  (C : Matrix (Fin n) (Fin d) ℝ) (lam : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
  (ρ : (Fin n → ℝ) → ℝ → ℝ) (μ : ℝ)

/-- Assignment LP (`l1Obj`) embedding of `lMeasure` over `nonnegHalfspacePolyhedron A b`. -/
theorem isLeast_lpScenario_l1_iff :
    IsLeast {r | ∃ z ∈ nonnegHalfspacePolyhedron A b, r = lMeasure (C *ᵥ z) lam} μ ↔
      IsLeast {r | ∃ z ∈ nonnegHalfspacePolyhedron A b, ∃ Z,
        IsOrderAssignment (C *ᵥ z) Z ∧ r = l1Obj (C *ᵥ z) lam Z} μ :=
  isLeast_embedded_measure_iff (nonnegHalfspacePolyhedron A b) (fun z ↦ C *ᵥ z)
    (fun x ↦ lMeasure x lam) IsOrderAssignment (fun x Z ↦ l1Obj x lam Z)
    (fun x ↦ isLeast_l1Obj x lam) μ

/-- `k`-sum LP (`l2Obj`) embedding of `lMeasure` over `nonnegHalfspacePolyhedron A b`. -/
theorem isLeast_lpScenario_l2_iff :
    IsLeast {r | ∃ z ∈ nonnegHalfspacePolyhedron A b, r = lMeasure (C *ᵥ z) lam} μ ↔
      IsLeast {r | ∃ z ∈ nonnegHalfspacePolyhedron A b,
        ∃ w : (Fin n → ℝ) × (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ),
          IsL2Feasible (C *ᵥ z) lam w.1 w.2.1 w.2.2 ∧
            r = l2Obj (C *ᵥ z) lam w.1 w.2.1 w.2.2} μ :=
  isLeast_embedded_measure_iff (nonnegHalfspacePolyhedron A b) (fun z ↦ C *ᵥ z)
    (fun x ↦ lMeasure x lam)
    (fun x (w : (Fin n → ℝ) × (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) ↦
      IsL2Feasible x lam w.1 w.2.1 w.2.2)
    (fun x (w : (Fin n → ℝ) × (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) ↦
      l2Obj x lam w.1 w.2.1 w.2.2)
    (fun x ↦ by
      rcases isLeast_l2Obj x lam with ⟨⟨t, v, d, hfeas, heq⟩, hlb⟩
      exact ⟨⟨(t, v, d), hfeas, heq⟩, fun _ ⟨w, hw, hr⟩ ↦ hlb ⟨w.1, w.2.1, w.2.2, hw, hr⟩⟩) μ

/-- Repaired quantile LP (`l3RepairedObj`) embedding of `lMeasure` over
`nonnegHalfspacePolyhedron A b`. -/
theorem isLeast_lpScenario_l3Repaired_iff :
    IsLeast {r | ∃ z ∈ nonnegHalfspacePolyhedron A b, r = lMeasure (C *ᵥ z) lam} μ ↔
      IsLeast {r | ∃ z ∈ nonnegHalfspacePolyhedron A b,
        ∃ w : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) × (Fin n → ℝ),
          IsL3RepairedFeasible (C *ᵥ z) lam w.1 w.2.1 w.2.2.1 w.2.2.2 ∧
            r = l3RepairedObj (C *ᵥ z) lam w.1 w.2.1 w.2.2.1} μ :=
  isLeast_embedded_measure_iff (nonnegHalfspacePolyhedron A b) (fun z ↦ C *ᵥ z)
    (fun x ↦ lMeasure x lam)
    (fun x (w : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) ×
        (Fin n → Fin n → ℝ) × (Fin n → ℝ)) ↦
      IsL3RepairedFeasible x lam w.1 w.2.1 w.2.2.1 w.2.2.2)
    (fun x (w : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) ×
        (Fin n → Fin n → ℝ) × (Fin n → ℝ)) ↦
      l3RepairedObj x lam w.1 w.2.1 w.2.2.1)
    (fun x ↦ by
      rcases isLeast_l3RepairedObj x lam with ⟨⟨u, v, γ, α, hfeas, heq⟩, hlb⟩
      exact ⟨⟨(u, v, α, γ), hfeas, heq⟩,
        fun _ ⟨w, hw, hr⟩ ↦ hlb ⟨w.1, w.2.1, w.2.2.2, w.2.2.1, hw, hr⟩⟩) μ

/-- Single-level `N_1` KKT embedding of `nestedMeasure` over `nonnegHalfspacePolyhedron`. -/
theorem isLeast_lpScenario_n1Repaired_iff :
    IsLeast {r | ∃ z ∈ nonnegHalfspacePolyhedron A b, r = nestedMeasure (C *ᵥ z) lam ρ} μ ↔
      IsLeast {r | ∃ z ∈ nonnegHalfspacePolyhedron A b,
        ∃ w : ℝ × (Fin n → ℝ) × (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ),
          IsN1RepairedFeasible (C *ᵥ z) lam w.1 w.2.1 w.2.2.1 w.2.2.2 ∧ r = ρ (C *ᵥ z) w.1} μ :=
  isLeast_embedded_measure_iff (nonnegHalfspacePolyhedron A b) (fun z ↦ C *ᵥ z)
    (fun x ↦ nestedMeasure x lam ρ)
    (fun x (w : ℝ × (Fin n → ℝ) × (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) ↦
      IsN1RepairedFeasible x lam w.1 w.2.1 w.2.2.1 w.2.2.2)
    (fun x (w : ℝ × (Fin n → ℝ) × (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) ↦ ρ x w.1)
    (fun x ↦ by
      rcases isLeast_n1Repaired x lam ρ with ⟨⟨θ, t, v, d, hfeas, heq⟩, hlb⟩
      exact ⟨⟨(θ, t, v, d), hfeas, heq⟩,
        fun _ ⟨w, hw, hr⟩ ↦ hlb ⟨w.1, w.2.1, w.2.2.1, w.2.2.2, hw, hr⟩⟩) μ

/-- Single-level `N_2` KKT embedding of `nestedMeasure` over `nonnegHalfspacePolyhedron`. -/
theorem isLeast_lpScenario_n2Repaired_iff :
    IsLeast {r | ∃ z ∈ nonnegHalfspacePolyhedron A b, r = nestedMeasure (C *ᵥ z) lam ρ} μ ↔
      IsLeast {r | ∃ z ∈ nonnegHalfspacePolyhedron A b,
        ∃ w : ℝ × (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) ×
          (Fin n → ℝ) × (Fin n → Fin n → ℝ),
          IsN2RepairedFeasible (C *ᵥ z) lam w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2 ∧
            r = ρ (C *ᵥ z) w.1} μ :=
  isLeast_embedded_measure_iff (nonnegHalfspacePolyhedron A b) (fun z ↦ C *ᵥ z)
    (fun x ↦ nestedMeasure x lam ρ)
    (fun x (w : ℝ × (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) ×
        (Fin n → ℝ) × (Fin n → Fin n → ℝ)) ↦
      IsN2RepairedFeasible x lam w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2)
    (fun x (w : ℝ × (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) ×
        (Fin n → ℝ) × (Fin n → Fin n → ℝ)) ↦ ρ x w.1)
    (fun x ↦ by
      rcases isLeast_n2Repaired x lam ρ with ⟨⟨θ, u, v, γ, α, hfeas, heq⟩, hlb⟩
      exact ⟨⟨(θ, u, v, γ, α), hfeas, heq⟩,
        fun _ ⟨w, hw, hr⟩ ↦ hlb ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2, hw, hr⟩⟩) μ

/-- Single-level `N_1 + SOS1` embedding of `meanAD` over `nonnegHalfspacePolyhedron`. -/
theorem isLeast_lpScenario_meanAD_n1_iff :
    IsLeast {r | ∃ z ∈ nonnegHalfspacePolyhedron A b, r = meanAD (C *ᵥ z) lam} μ ↔
      IsLeast {r | ∃ z ∈ nonnegHalfspacePolyhedron A b,
        ∃ w : ℝ × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ×
          (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ),
          IsMeanADSOS1Feasible (C *ᵥ z) w.1 w.2.1 w.2.2.1 ∧
            IsN1RepairedFeasible (C *ᵥ z) lam w.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2 ∧
            r = meanADSOS1Obj w.2.1 w.2.2.1} μ :=
  isLeast_embedded_measure_iff₂ (nonnegHalfspacePolyhedron A b) (fun z ↦ C *ᵥ z)
    (fun x ↦ meanAD x lam)
    (fun x (w : ℝ × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ×
        (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) ↦
      IsMeanADSOS1Feasible x w.1 w.2.1 w.2.2.1)
    (fun x (w : ℝ × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ×
        (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) ↦
      IsN1RepairedFeasible x lam w.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2)
    (fun _ (w : ℝ × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ×
        (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) ↦
      meanADSOS1Obj w.2.1 w.2.2.1)
    (fun x ↦ by
      rcases isLeast_meanADSOS1_n1 x lam with ⟨⟨θ, rp, rn, t, v, d, h1, h2, heq⟩, hlb⟩
      exact ⟨⟨(θ, rp, rn, t, v, d), h1, h2, heq⟩, fun _ ⟨w, h1', h2', hr⟩ ↦
        hlb ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2, h1', h2', hr⟩⟩) μ

/-- Quadratic assignment (`q0Obj`) embedding of `qMeasure` over `nonnegHalfspacePolyhedron`. -/
theorem isLeast_lpScenario_q0_iff :
    IsLeast {r | ∃ z ∈ nonnegHalfspacePolyhedron A b, r = qMeasure (C *ᵥ z) M} μ ↔
      IsLeast {r | ∃ z ∈ nonnegHalfspacePolyhedron A b, ∃ Z,
        IsOrderAssignment (C *ᵥ z) Z ∧ r = q0Obj (C *ᵥ z) M Z} μ :=
  isLeast_embedded_measure_iff (nonnegHalfspacePolyhedron A b) (fun z ↦ C *ᵥ z)
    (fun x ↦ qMeasure x M) IsOrderAssignment (fun x Z ↦ q0Obj x M Z)
    (fun x ↦ isLeast_q0Obj x M) μ

/-- McCormick-linearized (`qLinearizedObj`) embedding of `qMeasure` over
`nonnegHalfspacePolyhedron`. -/
theorem isLeast_lpScenario_qLinearized_iff :
    IsLeast {r | ∃ z ∈ nonnegHalfspacePolyhedron A b, r = qMeasure (C *ᵥ z) M} μ ↔
      IsLeast {r | ∃ z ∈ nonnegHalfspacePolyhedron A b,
        ∃ w : Matrix (Fin n) (Fin n) ℝ × (Fin n → Fin n → Fin n → Fin n → ℝ),
          IsQLinearizedFeasible (C *ᵥ z) w.1 w.2 ∧ r = qLinearizedObj (C *ᵥ z) M w.2} μ :=
  isLeast_embedded_measure_iff (nonnegHalfspacePolyhedron A b) (fun z ↦ C *ᵥ z)
    (fun x ↦ qMeasure x M)
    (fun x (w : Matrix (Fin n) (Fin n) ℝ × (Fin n → Fin n → Fin n → Fin n → ℝ)) ↦
      IsQLinearizedFeasible x w.1 w.2)
    (fun x (w : Matrix (Fin n) (Fin n) ℝ × (Fin n → Fin n → Fin n → Fin n → ℝ)) ↦
      qLinearizedObj x M w.2)
    (fun x ↦ by
      rcases isLeast_qLinearizedObj x M with ⟨⟨Z, Y, hzy, heq⟩, hlb⟩
      exact ⟨⟨(Z, Y), hzy, heq⟩, fun _ ⟨w, hw, hr⟩ ↦ hlb ⟨w.1, w.2, hw, hr⟩⟩) μ

/-- Combined linear–quadratic (`combinedQObj`) embedding over `nonnegHalfspacePolyhedron`. -/
theorem isLeast_lpScenario_combinedQ_iff :
    IsLeast {r | ∃ z ∈ nonnegHalfspacePolyhedron A b, r = combinedQMeasure (C *ᵥ z) lam M} μ ↔
      IsLeast {r | ∃ z ∈ nonnegHalfspacePolyhedron A b, ∃ Z,
        IsOrderAssignment (C *ᵥ z) Z ∧ r = combinedQObj (C *ᵥ z) lam M Z} μ :=
  isLeast_embedded_measure_iff (nonnegHalfspacePolyhedron A b) (fun z ↦ C *ᵥ z)
    (fun x ↦ combinedQMeasure x lam M) IsOrderAssignment (fun x Z ↦ combinedQObj x lam M Z)
    (fun x ↦ isLeast_combinedQObj x lam M) μ

/-- Combined McCormick-linearized (`combinedQLinearizedObj`) embedding over
`nonnegHalfspacePolyhedron`. -/
theorem isLeast_lpScenario_combinedQLinearized_iff :
    IsLeast {r | ∃ z ∈ nonnegHalfspacePolyhedron A b, r = combinedQMeasure (C *ᵥ z) lam M} μ ↔
      IsLeast {r | ∃ z ∈ nonnegHalfspacePolyhedron A b,
        ∃ w : Matrix (Fin n) (Fin n) ℝ × (Fin n → Fin n → Fin n → Fin n → ℝ),
          IsQLinearizedFeasible (C *ᵥ z) w.1 w.2 ∧
            r = combinedQLinearizedObj (C *ᵥ z) lam M w.1 w.2} μ :=
  isLeast_embedded_measure_iff (nonnegHalfspacePolyhedron A b) (fun z ↦ C *ᵥ z)
    (fun x ↦ combinedQMeasure x lam M)
    (fun x (w : Matrix (Fin n) (Fin n) ℝ × (Fin n → Fin n → Fin n → Fin n → ℝ)) ↦
      IsQLinearizedFeasible x w.1 w.2)
    (fun x (w : Matrix (Fin n) (Fin n) ℝ × (Fin n → Fin n → Fin n → Fin n → ℝ)) ↦
      combinedQLinearizedObj x lam M w.1 w.2)
    (fun x ↦ by
      rcases isLeast_combinedQLinearizedObj x lam M with ⟨⟨Z, Y, hzy, heq⟩, hlb⟩
      exact ⟨⟨(Z, Y), hzy, heq⟩, fun _ ⟨w, hw, hr⟩ ↦ hlb ⟨w.1, w.2, hw, hr⟩⟩) μ

end Embeddings

/-! ### 2. Planar Pentagon Example (`\label{sec:polyhedron}`, `\label{fig:polyhedron}`) -/

section PlanarPentagon

/-- Constraint matrix for the planar pentagon in Section 6.1 (`\label{sec:polyhedron}`):
vertices `(2, 3), (5, 1), (7, 4), (4, 8), (1, 6)`. -/
def pentagonA : Matrix (Fin 5) (Fin 2) ℝ :=
  Matrix.of ![![-2, -3], ![3, -2], ![4, 3], ![-2, 3], ![-3, -1]]

theorem pentagonA_def :
    pentagonA = Matrix.of ![![-2, -3], ![3, -2], ![4, 3], ![-2, 3], ![-3, -1]] :=
  rfl

/-- Right-hand side vector for the planar pentagon in Section 6.1 (`\label{sec:polyhedron}`). -/
def pentagonB : Fin 5 → ℝ := ![-13, 13, 40, 16, -9]

theorem pentagonB_def : pentagonB = ![-13, 13, 40, 16, -9] :=
  rfl

/-- Scenario cost matrix `C : Matrix (Fin 5) (Fin 2) ℝ` in Section 6.1
(`\label{sec:polyhedron}`). -/
def pentagonCostMatrix : Matrix (Fin 5) (Fin 2) ℝ :=
  Matrix.of ![![3, 4], ![2, 0], ![-3, -2], ![-2, -6], ![4, -10]]

theorem pentagonCostMatrix_def :
    pentagonCostMatrix = Matrix.of ![![3, 4], ![2, 0], ![-3, -2], ![-2, -6], ![4, -10]] :=
  rfl

/-- Half-space feasible polyhedron `P = {z ∈ ℝ² | z ≥ 0 ∧ pentagonA *ᵥ z ≤ pentagonB}`. -/
def pentagonPolyhedron : Set (Fin 2 → ℝ) :=
  nonnegHalfspacePolyhedron pentagonA pentagonB

theorem pentagonPolyhedron_def :
    pentagonPolyhedron = nonnegHalfspacePolyhedron pentagonA pentagonB :=
  rfl

private lemma convexHull_triple_mem {S : Set (Fin 2 → ℝ)} {p q r z : Fin 2 → ℝ}
    (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = 1)
    (hz : a • p + b • q + c • r = z) : z ∈ convexHull ℝ S := by
  have hp' : p ∈ convexHull ℝ S := subset_convexHull ℝ S hp
  have hq' : q ∈ convexHull ℝ S := subset_convexHull ℝ S hq
  have hr' : r ∈ convexHull ℝ S := subset_convexHull ℝ S hr
  rw [← hz]
  by_cases hc1 : c = 1
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simpa [ha0, hb0, hc1] using hr'
  · have hc_lt : c < 1 := lt_of_le_of_ne (by linarith) hc1
    have h1c_pos : 0 < 1 - c := sub_pos.mpr hc_lt
    have hab : a + b = 1 - c := by linarith
    have hpq : (a / (1 - c)) • p + (b / (1 - c)) • q ∈ convexHull ℝ S :=
      (convex_convexHull ℝ S) hp' hq' (div_nonneg ha h1c_pos.le) (div_nonneg hb h1c_pos.le)
        (by rw [← add_div, hab, div_self h1c_pos.ne'])
    have hcomb := (convex_convexHull ℝ S) hpq hr' h1c_pos.le hc (by linarith)
    have heq : (1 - c) • ((a / (1 - c)) • p + (b / (1 - c)) • q) + c • r =
        a • p + b • q + c • r := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [h1c_pos.ne']
    rwa [heq] at hcomb

private lemma mem_pentagon_ineqs {z : Fin 2 → ℝ} (hz : z ∈ pentagonPolyhedron) :
    13 ≤ 2 * z 0 + 3 * z 1 ∧ 3 * z 0 - 2 * z 1 ≤ 13 ∧ 4 * z 0 + 3 * z 1 ≤ 40 ∧
      -2 * z 0 + 3 * z 1 ≤ 16 ∧ 9 ≤ 3 * z 0 + z 1 := by
  rw [pentagonPolyhedron_def, mem_nonnegHalfspacePolyhedron_iff] at hz
  have hrow : ∀ i : Fin 5, (pentagonA *ᵥ z) i ≤ pentagonB i := hz.1
  have h0 := hrow 0; have h1 := hrow 1; have h2 := hrow 2; have h3 := hrow 3; have h4 := hrow 4
  simp only [pentagonA, pentagonB, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at h0 h1 h2 h3 h4
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- H-representation equals V-representation (`convexHull ℝ {(2,3), (5,1), (7,4), (4,8), (1,6)}`)
for the planar pentagon (`\label{sec:polyhedron}`). -/
theorem pentagonPolyhedron_eq_convexHull :
    pentagonPolyhedron =
      convexHull ℝ ({![2, 3], ![5, 1], ![7, 4], ![4, 8], ![1, 6]} : Set (Fin 2 → ℝ)) := by
  let vA : Fin 2 → ℝ := ![2, 3]; let vB : Fin 2 → ℝ := ![5, 1]; let vC : Fin 2 → ℝ := ![7, 4]
  let vD : Fin 2 → ℝ := ![4, 8]; let vE : Fin 2 → ℝ := ![1, 6]
  let S : Set (Fin 2 → ℝ) := {vA, vB, vC, vD, vE}
  apply le_antisymm
  · intro z hz
    rcases mem_pentagon_ineqs hz with ⟨h0, h1, h2, h3, h4⟩
    by_cases hAC : 0 ≤ z 0 - 5 * z 1 + 13
    · refine convexHull_triple_mem (p := vA) (q := vB) (r := vC)
        (a := (13 - 3 * z 0 + 2 * z 1) / 13) (b := (z 0 - 5 * z 1 + 13) / 13)
        (c := (2 * z 0 + 3 * z 1 - 13) / 13)
        (by dsimp [S, vA]; simp) (by dsimp [S, vB]; simp) (by dsimp [S, vC]; simp)
        (div_nonneg (by linarith) (by norm_num)) (div_nonneg hAC (by norm_num))
        (div_nonneg (by linarith) (by norm_num)) (by ring) ?_
      ext j; fin_cases j <;> dsimp <;> simp [vA, vB, vC] <;> ring
    · by_cases hAD : 0 ≤ 5 * z 0 - 2 * z 1 - 4
      · refine convexHull_triple_mem (p := vA) (q := vC) (r := vD)
          (a := (40 - 4 * z 0 - 3 * z 1) / 23) (b := (5 * z 0 - 2 * z 1 - 4) / 23)
          (c := (-(z 0 - 5 * z 1 + 13)) / 23)
          (by dsimp [S, vA]; simp) (by dsimp [S, vC]; simp) (by dsimp [S, vD]; simp)
          (div_nonneg (by linarith) (by norm_num)) (div_nonneg hAD (by norm_num))
          (div_nonneg (by linarith) (by norm_num)) (by ring) ?_
        ext j; fin_cases j <;> dsimp <;> simp [vA, vC, vD] <;> ring
      · refine convexHull_triple_mem (p := vA) (q := vD) (r := vE)
          (a := (16 + 2 * z 0 - 3 * z 1) / 11) (b := (3 * z 0 + z 1 - 9) / 11)
          (c := (-(5 * z 0 - 2 * z 1 - 4)) / 11)
          (by dsimp [S, vA]; simp) (by dsimp [S, vD]; simp) (by dsimp [S, vE]; simp)
          (div_nonneg (by linarith) (by norm_num)) (div_nonneg (by linarith) (by norm_num))
          (div_nonneg (by linarith) (by norm_num)) (by ring) ?_
        ext j; fin_cases j <;> dsimp <;> simp [vA, vD, vE] <;> ring
  · refine convexHull_min ?_ (convex_nonnegHalfspacePolyhedron _ _)
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;>
      · rw [pentagonPolyhedron_def, mem_nonnegHalfspacePolyhedron_iff]
        refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
        · fin_cases i <;> dsimp <;>
            simp [pentagonA, pentagonB, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
        · fin_cases j <;> dsimp <;> norm_num

private lemma pentagonCost_fin5 (z : Fin 2 → ℝ) :
    (pentagonCostMatrix *ᵥ z) 0 = 3 * z 0 + 4 * z 1 ∧
    (pentagonCostMatrix *ᵥ z) 1 = 2 * z 0 ∧
    (pentagonCostMatrix *ᵥ z) 2 = -3 * z 0 - 2 * z 1 ∧
    (pentagonCostMatrix *ᵥ z) 3 = -2 * z 0 - 6 * z 1 ∧
    (pentagonCostMatrix *ᵥ z) 4 = 4 * z 0 - 10 * z 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [pentagonCostMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue]
  all_goals ring

private lemma mem_pentagon_check {z0 z1 : ℝ}
    (h0 : 13 ≤ 2 * z0 + 3 * z1) (h1 : 3 * z0 - 2 * z1 ≤ 13) (h2 : 4 * z0 + 3 * z1 ≤ 40)
    (h3 : -2 * z0 + 3 * z1 ≤ 16) (h4 : 9 ≤ 3 * z0 + z1) (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1) :
    ![z0, z1] ∈ pentagonPolyhedron := by
  rw [pentagonPolyhedron_def, mem_nonnegHalfspacePolyhedron_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> dsimp <;> simp only [pentagonA, pentagonB, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue] <;> linarith
  · fin_cases j <;> assumption

private lemma orderStatistic_ge_of_three {x : Fin 5 → ℝ} {t : ℝ}
    {S : Finset (Fin 5)} (hS : 3 ≤ S.card) (hx : ∀ i ∈ S, t ≤ x i) :
    t ≤ TauCeti.orderStatistic ⟨2, by omega⟩ x := by
  by_contra hlt
  push Not at hlt
  rw [TauCeti.orderStatistic_lt_iff] at hlt
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin 5 ↦ x i < t) S :=
    Finset.disjoint_left.mpr fun i hi1 hi2 ↦
      not_le_of_gt (Finset.mem_filter.mp hi1).2 (hx i hi2)
  have hle5 : (Finset.univ.filter fun i : Fin 5 ↦ x i < t).card + S.card ≤ 5 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 5)
  dsimp at hlt; omega

private lemma lMeasure_median_fin5_of_perm (x y : Fin 5 → ℝ) (σ : Equiv.Perm (Fin 5))
    (hm : Monotone y) (hcomp : y ∘ σ = x) :
    lMeasure x (medianWeights 5) = y 2 := by
  rw [lMeasure_medianWeights_odd (n := 5) (m := 2) rfl, ← hcomp,
    TauCeti.orderStatistic_comp_perm, orderStatistic_eq_of_monotone hm]
  rfl

private lemma pentagon_median_point_orderStat :
    let z : Fin 2 → ℝ := ![320 / 53, 280 / 53]
    lMeasure (pentagonCostMatrix *ᵥ z) (medianWeights 5) = -(1520 / 53) := by
  intro z
  let y : Fin 5 → ℝ := ![-(2320 / 53), -(1520 / 53), -(1520 / 53), 640 / 53, 2080 / 53]
  let f : Fin 5 → Fin 5 := ![4, 3, 1, 0, 2]
  let g : Fin 5 → Fin 5 := ![3, 2, 4, 1, 0]
  let σ : Equiv.Perm (Fin 5) :=
    ⟨f, g, fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  have hm : Monotone y :=
    Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i <;> norm_num [y]
  have hcomp : y ∘ σ = pentagonCostMatrix *ᵥ z := by
    ext i; rcases pentagonCost_fin5 z with ⟨c0, c1, c2, c3, c4⟩
    fin_cases i <;> dsimp
    · rw [c0]; norm_num [z, σ, f, y]
    · rw [c1]; norm_num [z, σ, f, y]
    · rw [c2]; norm_num [z, σ, f, y]
    · rw [c3]; norm_num [z, σ, f, y]
    · rw [c4]; norm_num [z, σ, f, y]
  exact lMeasure_median_fin5_of_perm (pentagonCostMatrix *ᵥ z) y σ hm hcomp

/-- Exact global minimum of `ℓ-mean` over `pentagonPolyhedron` is `-(96 / 5)`, attained at vertex
`![4, 8]` (`\label{fig:polyhedron}`). -/
theorem isLeast_pentagon_lMean :
    IsLeast {r | ∃ z ∈ pentagonPolyhedron,
      r = lMeasure (pentagonCostMatrix *ᵥ z) (meanWeights 5)} (-(96 / 5)) := by
  refine ⟨⟨![4, 8], mem_pentagon_check (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), ?_⟩, ?_⟩
  · rw [lMeasure_meanWeights, Fin.sum_univ_five]
    rcases pentagonCost_fin5 ![4, 8] with ⟨c0, c1, c2, c3, c4⟩
    rw [c0, c1, c2, c3, c4]; norm_num
  · rintro r ⟨z, hz, rfl⟩
    rcases mem_pentagon_ineqs hz with ⟨_, _, h2, h3, _⟩
    rcases pentagonCost_fin5 z with ⟨c0, c1, c2, c3, c4⟩
    rw [lMeasure_meanWeights, Fin.sum_univ_five, c0, c1, c2, c3, c4]
    linarith

/-- Exact global minimum of `ℓ-max` over `pentagonPolyhedron` is `18`, attained at vertex
`![2, 3]` (`\label{fig:polyhedron}`). -/
theorem isLeast_pentagon_lMax :
    IsLeast {r | ∃ z ∈ pentagonPolyhedron,
      r = lMeasure (pentagonCostMatrix *ᵥ z) (maxWeights 5)} 18 := by
  refine ⟨⟨![2, 3], mem_pentagon_check (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), ?_⟩, ?_⟩
  · rw [lMeasure_maxWeights]
    rcases pentagonCost_fin5 ![2, 3] with ⟨c0, c1, c2, c3, c4⟩
    refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ ?_)
    · have hle : (pentagonCostMatrix *ᵥ ![2, 3]) 0 ≤
          Finset.univ.sup' Finset.univ_nonempty (pentagonCostMatrix *ᵥ ![2, 3]) :=
        Finset.le_sup' (pentagonCostMatrix *ᵥ ![2, 3]) (Finset.mem_univ 0)
      have hc0' : (pentagonCostMatrix *ᵥ ![2, 3]) 0 = 18 := by rw [c0]; norm_num
      exact hc0' ▸ hle
    · fin_cases i <;> dsimp <;> [rw [c0]; rw [c1]; rw [c2]; rw [c3]; rw [c4]] <;> norm_num
  · rintro r ⟨z, hz, rfl⟩
    rcases mem_pentagon_ineqs hz with ⟨h0, _, _, _, h4⟩
    have h0' := (pentagonCost_fin5 z).1
    have hle : (pentagonCostMatrix *ᵥ z) 0 ≤
        Finset.univ.sup' Finset.univ_nonempty (pentagonCostMatrix *ᵥ z) :=
      Finset.le_sup' (pentagonCostMatrix *ᵥ z) (Finset.mem_univ 0)
    rw [lMeasure_maxWeights]; linarith

/-- Exact global minimum of `ℓ-median` over `pentagonPolyhedron` is `-(1520 / 53)`, attained at
the non-vertex boundary point `![320 / 53, 280 / 53]` (`\label{fig:polyhedron}`). -/
theorem isLeast_pentagon_lMedian :
    IsLeast {r | ∃ z ∈ pentagonPolyhedron,
      r = lMeasure (pentagonCostMatrix *ᵥ z) (medianWeights 5)} (-(1520 / 53)) := by
  refine ⟨⟨![320 / 53, 280 / 53], mem_pentagon_check (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩, ?_⟩
  · exact pentagon_median_point_orderStat.symm
  · rintro r ⟨z, hz, rfl⟩
    rw [lMeasure_medianWeights_odd (n := 5) (m := 2) rfl]
    rcases mem_pentagon_ineqs hz with ⟨h0, _, h2, h3, h4⟩
    rcases pentagonCost_fin5 z with ⟨c0, c1, c2, c3, c4⟩
    have hc0 : -(1520 / 53 : ℝ) ≤ (pentagonCostMatrix *ᵥ z) 0 := by linarith
    have hc1 : -(1520 / 53 : ℝ) ≤ (pentagonCostMatrix *ᵥ z) 1 := by linarith
    have hcombo : -(1520 / 53 : ℝ) ≤
        (52 / 53 : ℝ) * (pentagonCostMatrix *ᵥ z) 2 +
          (1 / 53 : ℝ) * (pentagonCostMatrix *ᵥ z) 4 := by
      linarith
    by_cases hc2 : -(1520 / 53 : ℝ) ≤ (pentagonCostMatrix *ᵥ z) 2
    · exact orderStatistic_ge_of_three (S := {0, 1, 2}) (by decide) fun i hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> assumption
    · have hc4 : -(1520 / 53 : ℝ) ≤ (pentagonCostMatrix *ᵥ z) 4 := by linarith
      exact orderStatistic_ge_of_three (S := {0, 1, 4}) (by decide) fun i hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> assumption

/-- Criterion separation and negative infeasibility witness on `pentagonPolyhedron`
(`\label{fig:polyhedron}`): vertex `![4, 8]` minimizes `ℓ-mean`, `![2, 3]` minimizes `ℓ-max`,
`![320 / 53, 280 / 53]` minimizes `ℓ-median`, while `![5, 1]`, `![91 / 20, 13 / 10]`, and
`![65 / 16, 13 / 8]` strictly improve nested mean/squared-deviation criteria over the `ℓ`-optima;
and `(0, 0) ∉ pentagonPolyhedron`. -/
theorem pentagon_criterion_separation :
    let vA : Fin 2 → ℝ := ![2, 3]
    let vB : Fin 2 → ℝ := ![5, 1]
    let vD : Fin 2 → ℝ := ![4, 8]
    let zMed : Fin 2 → ℝ := ![320 / 53, 280 / 53]
    let zBMean : Fin 2 → ℝ := ![91 / 20, 13 / 10]
    let zBMed : Fin 2 → ℝ := ![65 / 16, 13 / 8]
    vB ∈ pentagonPolyhedron ∧ zBMean ∈ pentagonPolyhedron ∧ zBMed ∈ pentagonPolyhedron ∧
      (∀ z ∈ ({vA, vB, ![7, 4], vD, ![1, 6]} : Set (Fin 2 → ℝ)), z ≠ zMed) ∧
      qMeasure (pentagonCostMatrix *ᵥ vB) (sqDevMatrix (maxWeights 5)) <
        qMeasure (pentagonCostMatrix *ᵥ vA) (sqDevMatrix (maxWeights 5)) ∧
      qMeasure (pentagonCostMatrix *ᵥ zBMean) (sqDevMatrix (meanWeights 5)) <
        qMeasure (pentagonCostMatrix *ᵥ vD) (sqDevMatrix (meanWeights 5)) ∧
      qMeasure (pentagonCostMatrix *ᵥ zBMed) (sqDevMatrix (medianWeights 5)) <
        qMeasure (pentagonCostMatrix *ᵥ zMed) (sqDevMatrix (medianWeights 5)) ∧
      meanAD (pentagonCostMatrix *ᵥ zBMean) (meanWeights 5) <
        meanAD (pentagonCostMatrix *ᵥ vD) (meanWeights 5) ∧
      meanAD (pentagonCostMatrix *ᵥ vB) (maxWeights 5) <
        meanAD (pentagonCostMatrix *ᵥ vA) (maxWeights 5) ∧
      meanAD (pentagonCostMatrix *ᵥ zBMed) (medianWeights 5) <
        meanAD (pentagonCostMatrix *ᵥ zMed) (medianWeights 5) ∧
      (0 : Fin 2 → ℝ) ∉ pentagonPolyhedron := by
  intro vA vB vD zMed zBMean zBMed
  have hvB : vB ∈ pentagonPolyhedron := mem_pentagon_check (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hzbm : zBMean ∈ pentagonPolyhedron := mem_pentagon_check (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hzbmd : zBMed ∈ pentagonPolyhedron := mem_pentagon_check (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnot : ∀ z ∈ ({vA, vB, ![7, 4], vD, ![1, 6]} : Set (Fin 2 → ℝ)), z ≠ zMed := by
    intro z hz hEq
    have h0 := congrFun hEq 0
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> norm_num [vA, vB, vD, zMed] at h0
  have hmax : ∀ {z : Fin 2 → ℝ} (c : ℝ), (∀ i, (pentagonCostMatrix *ᵥ z) i ≤ c) →
      (∃ i, (pentagonCostMatrix *ᵥ z) i = c) →
      lMeasure (pentagonCostMatrix *ᵥ z) (maxWeights 5) = c := fun {z} c hle ⟨i, hi⟩ ↦ by
    rw [lMeasure_maxWeights]
    exact le_antisymm (Finset.sup'_le _ _ fun j _ ↦ hle j)
      (hi ▸ Finset.le_sup' (pentagonCostMatrix *ᵥ z) (Finset.mem_univ i))
  have hmaxA : lMeasure (pentagonCostMatrix *ᵥ vA) (maxWeights 5) = 18 :=
    hmax 18 (fun i ↦ by fin_cases i <;> dsimp <;> simp [(pentagonCost_fin5 vA).1,
      (pentagonCost_fin5 vA).2.1, (pentagonCost_fin5 vA).2.2.1,
      (pentagonCost_fin5 vA).2.2.2.1, (pentagonCost_fin5 vA).2.2.2.2, vA] <;> norm_num)
      ⟨0, by rw [(pentagonCost_fin5 vA).1]; norm_num [vA]⟩
  have hmaxB : lMeasure (pentagonCostMatrix *ᵥ vB) (maxWeights 5) = 19 :=
    hmax 19 (fun i ↦ by fin_cases i <;> dsimp <;> simp [(pentagonCost_fin5 vB).1,
      (pentagonCost_fin5 vB).2.1, (pentagonCost_fin5 vB).2.2.1,
      (pentagonCost_fin5 vB).2.2.2.1, (pentagonCost_fin5 vB).2.2.2.2, vB] <;> norm_num)
      ⟨0, by rw [(pentagonCost_fin5 vB).1]; norm_num [vB]⟩
  have hmeanD : lMeasure (pentagonCostMatrix *ᵥ vD) (meanWeights 5) = -(96 / 5) := by
    rw [lMeasure_meanWeights, Fin.sum_univ_five]
    rcases pentagonCost_fin5 vD with ⟨c0, c1, c2, c3, c4⟩
    rw [c0, c1, c2, c3, c4]; norm_num [vD]
  have hmeanBM : lMeasure (pentagonCostMatrix *ᵥ zBMean) (meanWeights 5) = 0 := by
    rw [lMeasure_meanWeights, Fin.sum_univ_five]
    rcases pentagonCost_fin5 zBMean with ⟨c0, c1, c2, c3, c4⟩
    rw [c0, c1, c2, c3, c4]; norm_num [zBMean]
  have hmedZMed : lMeasure (pentagonCostMatrix *ᵥ zMed) (medianWeights 5) = -(1520 / 53) :=
    pentagon_median_point_orderStat
  have hmedBM : lMeasure (pentagonCostMatrix *ᵥ zBMed) (medianWeights 5) = 0 := by
    let y : Fin 5 → ℝ := ![-(143 / 8), -(247 / 16), 0, 65 / 8, 299 / 16]
    let σ : Equiv.Perm (Fin 5) := ⟨![4, 3, 1, 0, 2], ![3, 2, 4, 1, 0],
      fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
    have hm : Monotone y := Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i <;> norm_num [y]
    have hcomp : y ∘ σ = pentagonCostMatrix *ᵥ zBMed := by
      ext i; rcases pentagonCost_fin5 zBMed with ⟨c0, c1, c2, c3, c4⟩
      fin_cases i <;> dsimp
      · rw [c0]; norm_num [zBMed, σ, y]
      · rw [c1]; norm_num [zBMed, σ, y]
      · rw [c2]; norm_num [zBMed, σ, y]
      · rw [c3]; norm_num [zBMed, σ, y]
      · rw [c4]; norm_num [zBMed, σ, y]
    exact lMeasure_median_fin5_of_perm (pentagonCostMatrix *ᵥ zBMed) y σ hm hcomp
  have hneg0 : (0 : Fin 2 → ℝ) ∉ pentagonPolyhedron := fun h ↦ by
    have h0 := (mem_pentagon_ineqs h).1; norm_num at h0
  refine ⟨hvB, hzbm, hzbmd, hnot, ?_, ?_, ?_, ?_, ?_, ?_, hneg0⟩
  · rw [← sum_sub_lMeasure_sq_eq_qMeasure, ← sum_sub_lMeasure_sq_eq_qMeasure,
      Fin.sum_univ_five, Fin.sum_univ_five, hmaxA, hmaxB]
    rcases pentagonCost_fin5 vB with ⟨b0, b1, b2, b3, b4⟩
    rcases pentagonCost_fin5 vA with ⟨a0, a1, a2, a3, a4⟩
    rw [b0, b1, b2, b3, b4, a0, a1, a2, a3, a4]; norm_num [vB, vA]
  · rw [← sum_sub_lMeasure_sq_eq_qMeasure, ← sum_sub_lMeasure_sq_eq_qMeasure,
      Fin.sum_univ_five, Fin.sum_univ_five, hmeanBM, hmeanD]
    rcases pentagonCost_fin5 zBMean with ⟨b0, b1, b2, b3, b4⟩
    rcases pentagonCost_fin5 vD with ⟨d0, d1, d2, d3, d4⟩
    rw [b0, b1, b2, b3, b4, d0, d1, d2, d3, d4]; norm_num [zBMean, vD]
  · rw [← sum_sub_lMeasure_sq_eq_qMeasure, ← sum_sub_lMeasure_sq_eq_qMeasure,
      Fin.sum_univ_five, Fin.sum_univ_five, hmedBM, hmedZMed]
    rcases pentagonCost_fin5 zBMed with ⟨b0, b1, b2, b3, b4⟩
    rcases pentagonCost_fin5 zMed with ⟨a0, a1, a2, a3, a4⟩
    rw [b0, b1, b2, b3, b4, a0, a1, a2, a3, a4]; norm_num [zBMed, zMed]
  · rw [meanAD_def, meanAD_def, Fin.sum_univ_five, Fin.sum_univ_five, hmeanBM, hmeanD]
    rcases pentagonCost_fin5 zBMean with ⟨b0, b1, b2, b3, b4⟩
    rcases pentagonCost_fin5 vD with ⟨d0, d1, d2, d3, d4⟩
    rw [b0, b1, b2, b3, b4, d0, d1, d2, d3, d4]; norm_num [zBMean, vD]
  · rw [meanAD_def, meanAD_def, Fin.sum_univ_five, Fin.sum_univ_five, hmaxB, hmaxA]
    rcases pentagonCost_fin5 vB with ⟨b0, b1, b2, b3, b4⟩
    rcases pentagonCost_fin5 vA with ⟨a0, a1, a2, a3, a4⟩
    rw [b0, b1, b2, b3, b4, a0, a1, a2, a3, a4]; norm_num [vB, vA]
  · rw [meanAD_def, meanAD_def, Fin.sum_univ_five, Fin.sum_univ_five, hmedBM, hmedZMed]
    rcases pentagonCost_fin5 zBMed with ⟨b0, b1, b2, b3, b4⟩
    rcases pentagonCost_fin5 zMed with ⟨a0, a1, a2, a3, a4⟩
    rw [b0, b1, b2, b3, b4, a0, a1, a2, a3, a4]; norm_num [zBMed, zMed]

end PlanarPentagon

end LinearProgrammingScenarios

end Papers.arxiv_2503_18097

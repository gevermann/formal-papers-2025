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

public import Papers.arxiv_2503_18097.NestedMeasures
public import Papers.arxiv_2503_18097.QuadraticMeasures

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Ordered Weighted Multicover Set Problem

Formalization of Section 6.3 (`\label{sec:6}`, `\label{fig:scp0}`) of `arXiv:2503.18097`,
embedding `lMeasure`, `nestedMeasure`, `meanAD`, `qMeasure`, and `combinedQMeasure` into the
Weighted Multicover Set Problem (WMCSP):

1. **Covering polytope & set-family characterization**: `IsWMCSPFeasible`, `wmcspItemCost`, and
   exact covering-family equivalence `isWMCSPFeasible_iff_exists_finset`.
2. **Single-level ordered WMCSP embeddings**: exact `IsLeast` reformulations for `l1Obj`, `l2Obj`,
   `l3RepairedObj`, `IsN1RepairedFeasible`, `IsN2RepairedFeasible`, `meanADSOS1Obj`, `q0Obj`,
   `qLinearizedObj`, `combinedQObj`, and `combinedQLinearizedObj` (`isLeast_wmcsp_*_iff`).
3. **Section 6.3 6-item, 6-set covering instance (`\label{fig:scp0}`, `\label{fig:scp_sols}`)**:
   exact global `IsLeast` minimum `35 / 2` for `ℓ-mean` attained at `{3, 4, 5}`, combined
   objective `685 / 12` at `{0, 3, 4}`, strict variance reduction `350 / 9 < 475 / 12` at
   `{0, 1, 3, 4}`, and negative infeasibility witness for `{3, 4}` (`wmcm_criterion_separation`).

## Main declarations

- **WMCSP predicates & equivalence**: `IsWMCSPFeasible`, `isWMCSPFeasible_def`,
  `isWMCSPFeasible_iff`, `wmcspItemCost`, `wmcspItemCost_def`, `wmcspItemCost_apply`,
  `isWMCSPFeasible_iff_exists_finset`.
- **Single-level WMCSP embeddings**: `isLeast_wmcsp_l1_iff`, `isLeast_wmcsp_l2_iff`,
  `isLeast_wmcsp_l3Repaired_iff`, `isLeast_wmcsp_n1Repaired_iff`, `isLeast_wmcsp_n2Repaired_iff`,
  `isLeast_wmcsp_meanAD_n1_iff`, `isLeast_wmcsp_q0_iff`, `isLeast_wmcsp_qLinearized_iff`,
  `isLeast_wmcsp_combinedQ_iff`, `isLeast_wmcsp_combinedQLinearized_iff`.
- **Section 6.3 instance (`\label{fig:scp0}`)**: `wmcmWeights`, `wmcmWeights_def`, `wmcmSets`,
  `wmcmSets_def`, `isLeast_wmcm_lMean`, `wmcm_criterion_separation`.

## Source correspondence

Formalized from Victor Blanco, Miguel A. Pozo, Justo Puerto, Alberto Torrejon,
*Linear, nested, and quadratic ordered measures: Computation and incorporation into optimization
problems* (`arXiv:2503.18097`), Section 6.3 (`\label{fig:scp0}`, `\label{fig:scp_sols}`), inside
`namespace Papers.«arxiv-2503.18097»`.
-/

@[expose] public section

namespace Papers.arxiv_2503_18097

open Finset

/-! ### 1. Weighted Multicover Set Problem (`\label{sec:6}`, Section 6.3) -/

section WeightedMulticover

/-- Feasibility predicate for the Weighted Multicover Set Problem (`\label{sec:6}`, Section 6.3):
binary selection `y i ∈ {0, 1}` for subsets `sets : Fin n → Finset (Fin m)` covering every item
`j : Fin m` at least once. -/
def IsWMCSPFeasible {m n : ℕ} (sets : Fin n → Finset (Fin m)) (y : Fin n → ℝ) : Prop :=
  (∀ i, Optimization.IsBinary (y i)) ∧
    ∀ j : Fin m, 1 ≤ ∑ i : Fin n with j ∈ sets i, y i

theorem isWMCSPFeasible_def {m n : ℕ} (sets : Fin n → Finset (Fin m)) (y : Fin n → ℝ) :
    IsWMCSPFeasible sets y =
      ((∀ i, Optimization.IsBinary (y i)) ∧
        ∀ j : Fin m, 1 ≤ ∑ i : Fin n with j ∈ sets i, y i) :=
  rfl

@[simp, grind =]
theorem isWMCSPFeasible_iff {m n : ℕ} (sets : Fin n → Finset (Fin m)) (y : Fin n → ℝ) :
    IsWMCSPFeasible sets y ↔
      (∀ i, Optimization.IsBinary (y i)) ∧
        ∀ j : Fin m, 1 ≤ ∑ i : Fin n with j ∈ sets i, y i :=
  Iff.rfl

/-- Total weighted coverage cost `x_j = w_j * ∑_{i : j ∈ S_i} y_i` on item `j : Fin m`
(Section 6.3). -/
def wmcspItemCost {m n : ℕ} (sets : Fin n → Finset (Fin m)) (w : Fin m → ℝ)
    (y : Fin n → ℝ) : Fin m → ℝ :=
  fun j ↦ w j * ∑ i : Fin n with j ∈ sets i, y i

theorem wmcspItemCost_def {m n : ℕ} (sets : Fin n → Finset (Fin m)) (w : Fin m → ℝ)
    (y : Fin n → ℝ) :
    wmcspItemCost sets w y = fun j ↦ w j * ∑ i : Fin n with j ∈ sets i, y i :=
  rfl

@[simp, grind =]
theorem wmcspItemCost_apply {m n : ℕ} (sets : Fin n → Finset (Fin m)) (w : Fin m → ℝ)
    (y : Fin n → ℝ) (j : Fin m) :
    wmcspItemCost sets w y j = w j * ∑ i : Fin n with j ∈ sets i, y i :=
  rfl

/-- Equivalence between binary covering vectors `IsWMCSPFeasible sets y` and covering families
`T : Finset (Fin n)`. -/
theorem isWMCSPFeasible_iff_exists_finset {m n : ℕ} (sets : Fin n → Finset (Fin m))
    (y : Fin n → ℝ) :
    IsWMCSPFeasible sets y ↔
      ∃ T : Finset (Fin n), (∀ j : Fin m, ∃ i ∈ T, j ∈ sets i) ∧
        ∀ i, y i = if i ∈ T then 1 else 0 := by
  constructor
  · intro ⟨hbin, hcov⟩
    let T : Finset (Fin n) := Finset.univ.filter fun i ↦ y i = 1
    have hyT : ∀ i, y i = if i ∈ T then 1 else 0 := fun i ↦ by
      by_cases hi : i ∈ T
      · simp only [hi, ↓reduceIte]; exact (Finset.mem_filter.mp hi).2
      · simp only [hi, ↓reduceIte]
        exact (hbin i).eq_zero_of_ne_one fun h1 ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
    refine ⟨T, fun j ↦ ?_, hyT⟩
    by_contra hnone
    push Not at hnone
    have hzero : ∑ i : Fin n with j ∈ sets i, y i = 0 := Finset.sum_eq_zero fun i hi ↦ by
      have hiT : i ∉ T := fun hmem ↦ hnone i hmem (Finset.mem_filter.mp hi).2
      simp [hyT, hiT]
    linarith [hcov j]
  · rintro ⟨T, hcov, hyT⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [hyT]; exact Optimization.isBinary_ite _
    · obtain ⟨i₀, hi₀T, hi₀S⟩ := hcov j
      have hmem : i₀ ∈ Finset.univ.filter fun i ↦ j ∈ sets i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀S⟩
      have hle : y i₀ ≤ ∑ i : Fin n with j ∈ sets i, y i :=
        Finset.single_le_sum (fun i _ ↦ by rw [hyT]; split_ifs <;> norm_num) hmem
      have hy0 : y i₀ = 1 := by simp [hyT, hi₀T]
      linarith

section WMCSPEmbeddings

variable {m n : ℕ} (sets : Fin n → Finset (Fin m)) (w : Fin m → ℝ)
  (lam : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ) (ρ : (Fin m → ℝ) → ℝ → ℝ) (μ : ℝ)

/-- Assignment LP (`l1Obj`) embedding of ordered WMCSP (`lMeasure`). -/
theorem isLeast_wmcsp_l1_iff :
    IsLeast {r | ∃ y, IsWMCSPFeasible sets y ∧ r = lMeasure (wmcspItemCost sets w y) lam} μ ↔
      IsLeast {r | ∃ y, IsWMCSPFeasible sets y ∧ ∃ Z,
        IsOrderAssignment (wmcspItemCost sets w y) Z ∧
          r = l1Obj (wmcspItemCost sets w y) lam Z} μ :=
  isLeast_embedded_measure_iff {y | IsWMCSPFeasible sets y} (wmcspItemCost sets w)
    (fun x ↦ lMeasure x lam) IsOrderAssignment (fun x Z ↦ l1Obj x lam Z)
    (fun x ↦ isLeast_l1Obj x lam) μ

/-- `k`-sum LP (`l2Obj`) embedding of ordered WMCSP (`lMeasure`). -/
theorem isLeast_wmcsp_l2_iff :
    IsLeast {r | ∃ y, IsWMCSPFeasible sets y ∧ r = lMeasure (wmcspItemCost sets w y) lam} μ ↔
      IsLeast {r | ∃ y, IsWMCSPFeasible sets y ∧
        ∃ v : (Fin m → ℝ) × (Fin m → Fin m → ℝ) × (Fin m → Fin m → ℝ),
          IsL2Feasible (wmcspItemCost sets w y) lam v.1 v.2.1 v.2.2 ∧
            r = l2Obj (wmcspItemCost sets w y) lam v.1 v.2.1 v.2.2} μ :=
  isLeast_embedded_measure_iff {y | IsWMCSPFeasible sets y} (wmcspItemCost sets w)
    (fun x ↦ lMeasure x lam)
    (fun x (v : (Fin m → ℝ) × (Fin m → Fin m → ℝ) × (Fin m → Fin m → ℝ)) ↦
      IsL2Feasible x lam v.1 v.2.1 v.2.2)
    (fun x (v : (Fin m → ℝ) × (Fin m → Fin m → ℝ) × (Fin m → Fin m → ℝ)) ↦
      l2Obj x lam v.1 v.2.1 v.2.2)
    (fun x ↦ by
      rcases isLeast_l2Obj x lam with ⟨⟨t, u, d, hfeas, heq⟩, hlb⟩
      exact ⟨⟨(t, u, d), hfeas, heq⟩, fun _ ⟨v, hv, hr⟩ ↦ hlb ⟨v.1, v.2.1, v.2.2, hv, hr⟩⟩) μ

/-- Repaired quantile LP (`l3RepairedObj`) embedding of ordered WMCSP (`lMeasure`). -/
theorem isLeast_wmcsp_l3Repaired_iff :
    IsLeast {r | ∃ y, IsWMCSPFeasible sets y ∧ r = lMeasure (wmcspItemCost sets w y) lam} μ ↔
      IsLeast {r | ∃ y, IsWMCSPFeasible sets y ∧
        ∃ v : (Fin m → Fin m → ℝ) × (Fin m → Fin m → ℝ) × (Fin m → Fin m → ℝ) × (Fin m → ℝ),
          IsL3RepairedFeasible (wmcspItemCost sets w y) lam v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
            r = l3RepairedObj (wmcspItemCost sets w y) lam v.1 v.2.1 v.2.2.1} μ :=
  isLeast_embedded_measure_iff {y | IsWMCSPFeasible sets y} (wmcspItemCost sets w)
    (fun x ↦ lMeasure x lam)
    (fun x (v : (Fin m → Fin m → ℝ) × (Fin m → Fin m → ℝ) ×
        (Fin m → Fin m → ℝ) × (Fin m → ℝ)) ↦
      IsL3RepairedFeasible x lam v.1 v.2.1 v.2.2.1 v.2.2.2)
    (fun x (v : (Fin m → Fin m → ℝ) × (Fin m → Fin m → ℝ) ×
        (Fin m → Fin m → ℝ) × (Fin m → ℝ)) ↦
      l3RepairedObj x lam v.1 v.2.1 v.2.2.1)
    (fun x ↦ by
      rcases isLeast_l3RepairedObj x lam with ⟨⟨u, v', γ, α, hfeas, heq⟩, hlb⟩
      exact ⟨⟨(u, v', α, γ), hfeas, heq⟩,
        fun _ ⟨v, hv, hr⟩ ↦ hlb ⟨v.1, v.2.1, v.2.2.2, v.2.2.1, hv, hr⟩⟩) μ

/-- Single-level `N_1` KKT embedding of nested ordered WMCSP (`nestedMeasure`). -/
theorem isLeast_wmcsp_n1Repaired_iff :
    IsLeast {r | ∃ y, IsWMCSPFeasible sets y ∧
      r = nestedMeasure (wmcspItemCost sets w y) lam ρ} μ ↔
      IsLeast {r | ∃ y, IsWMCSPFeasible sets y ∧
        ∃ v : ℝ × (Fin m → ℝ) × (Fin m → Fin m → ℝ) × (Fin m → Fin m → ℝ),
          IsN1RepairedFeasible (wmcspItemCost sets w y) lam v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
            r = ρ (wmcspItemCost sets w y) v.1} μ :=
  isLeast_embedded_measure_iff {y | IsWMCSPFeasible sets y} (wmcspItemCost sets w)
    (fun x ↦ nestedMeasure x lam ρ)
    (fun x (v : ℝ × (Fin m → ℝ) × (Fin m → Fin m → ℝ) × (Fin m → Fin m → ℝ)) ↦
      IsN1RepairedFeasible x lam v.1 v.2.1 v.2.2.1 v.2.2.2)
    (fun x (v : ℝ × (Fin m → ℝ) × (Fin m → Fin m → ℝ) × (Fin m → Fin m → ℝ)) ↦ ρ x v.1)
    (fun x ↦ by
      rcases isLeast_n1Repaired x lam ρ with ⟨⟨θ, t, u, d, hfeas, heq⟩, hlb⟩
      exact ⟨⟨(θ, t, u, d), hfeas, heq⟩,
        fun _ ⟨v, hv, hr⟩ ↦ hlb ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, hv, hr⟩⟩) μ

/-- Single-level `N_2` KKT embedding of nested ordered WMCSP (`nestedMeasure`). -/
theorem isLeast_wmcsp_n2Repaired_iff :
    IsLeast {r | ∃ y, IsWMCSPFeasible sets y ∧
      r = nestedMeasure (wmcspItemCost sets w y) lam ρ} μ ↔
      IsLeast {r | ∃ y, IsWMCSPFeasible sets y ∧
        ∃ v : ℝ × (Fin m → Fin m → ℝ) × (Fin m → Fin m → ℝ) ×
          (Fin m → ℝ) × (Fin m → Fin m → ℝ),
          IsN2RepairedFeasible (wmcspItemCost sets w y) lam
            v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2 ∧
            r = ρ (wmcspItemCost sets w y) v.1} μ :=
  isLeast_embedded_measure_iff {y | IsWMCSPFeasible sets y} (wmcspItemCost sets w)
    (fun x ↦ nestedMeasure x lam ρ)
    (fun x (v : ℝ × (Fin m → Fin m → ℝ) × (Fin m → Fin m → ℝ) ×
        (Fin m → ℝ) × (Fin m → Fin m → ℝ)) ↦
      IsN2RepairedFeasible x lam v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2)
    (fun x (v : ℝ × (Fin m → Fin m → ℝ) × (Fin m → Fin m → ℝ) ×
        (Fin m → ℝ) × (Fin m → Fin m → ℝ)) ↦ ρ x v.1)
    (fun x ↦ by
      rcases isLeast_n2Repaired x lam ρ with ⟨⟨θ, u, v', γ, α, hfeas, heq⟩, hlb⟩
      exact ⟨⟨(θ, u, v', γ, α), hfeas, heq⟩,
        fun _ ⟨v, hv, hr⟩ ↦ hlb ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2, hv, hr⟩⟩) μ

/-- Single-level `N_1 + SOS1` embedding of `meanAD` WMCSP. -/
theorem isLeast_wmcsp_meanAD_n1_iff :
    IsLeast {r | ∃ y, IsWMCSPFeasible sets y ∧ r = meanAD (wmcspItemCost sets w y) lam} μ ↔
      IsLeast {r | ∃ y, IsWMCSPFeasible sets y ∧
        ∃ v : ℝ × (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) ×
          (Fin m → Fin m → ℝ) × (Fin m → Fin m → ℝ),
          IsMeanADSOS1Feasible (wmcspItemCost sets w y) v.1 v.2.1 v.2.2.1 ∧
            IsN1RepairedFeasible (wmcspItemCost sets w y) lam
              v.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2 ∧
            r = meanADSOS1Obj v.2.1 v.2.2.1} μ :=
  isLeast_embedded_measure_iff₂ {y | IsWMCSPFeasible sets y} (wmcspItemCost sets w)
    (fun x ↦ meanAD x lam)
    (fun x (v : ℝ × (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) ×
        (Fin m → Fin m → ℝ) × (Fin m → Fin m → ℝ)) ↦
      IsMeanADSOS1Feasible x v.1 v.2.1 v.2.2.1)
    (fun x (v : ℝ × (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) ×
        (Fin m → Fin m → ℝ) × (Fin m → Fin m → ℝ)) ↦
      IsN1RepairedFeasible x lam v.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2)
    (fun _ (v : ℝ × (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) ×
        (Fin m → Fin m → ℝ) × (Fin m → Fin m → ℝ)) ↦
      meanADSOS1Obj v.2.1 v.2.2.1)
    (fun x ↦ by
      rcases isLeast_meanADSOS1_n1 x lam with ⟨⟨θ, rp, rn, t, u, d, h1, h2, heq⟩, hlb⟩
      exact ⟨⟨(θ, rp, rn, t, u, d), h1, h2, heq⟩, fun _ ⟨v, h1', h2', hr⟩ ↦
        hlb ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2, h1', h2', hr⟩⟩) μ

/-- Quadratic (`q0Obj`) embedding of `qMeasure` WMCSP. -/
theorem isLeast_wmcsp_q0_iff :
    IsLeast {r | ∃ y, IsWMCSPFeasible sets y ∧ r = qMeasure (wmcspItemCost sets w y) M} μ ↔
      IsLeast {r | ∃ y, IsWMCSPFeasible sets y ∧ ∃ Z,
        IsOrderAssignment (wmcspItemCost sets w y) Z ∧
          r = q0Obj (wmcspItemCost sets w y) M Z} μ :=
  isLeast_embedded_measure_iff {y | IsWMCSPFeasible sets y} (wmcspItemCost sets w)
    (fun x ↦ qMeasure x M) IsOrderAssignment (fun x Z ↦ q0Obj x M Z)
    (fun x ↦ isLeast_q0Obj x M) μ

/-- McCormick-linearized (`qLinearizedObj`) MILP embedding of `qMeasure` WMCSP. -/
theorem isLeast_wmcsp_qLinearized_iff :
    IsLeast {r | ∃ y, IsWMCSPFeasible sets y ∧ r = qMeasure (wmcspItemCost sets w y) M} μ ↔
      IsLeast {r | ∃ y, IsWMCSPFeasible sets y ∧
        ∃ v : Matrix (Fin m) (Fin m) ℝ × (Fin m → Fin m → Fin m → Fin m → ℝ),
          IsQLinearizedFeasible (wmcspItemCost sets w y) v.1 v.2 ∧
            r = qLinearizedObj (wmcspItemCost sets w y) M v.2} μ :=
  isLeast_embedded_measure_iff {y | IsWMCSPFeasible sets y} (wmcspItemCost sets w)
    (fun x ↦ qMeasure x M)
    (fun x (v : Matrix (Fin m) (Fin m) ℝ × (Fin m → Fin m → Fin m → Fin m → ℝ)) ↦
      IsQLinearizedFeasible x v.1 v.2)
    (fun x (v : Matrix (Fin m) (Fin m) ℝ × (Fin m → Fin m → Fin m → Fin m → ℝ)) ↦
      qLinearizedObj x M v.2)
    (fun x ↦ by
      rcases isLeast_qLinearizedObj x M with ⟨⟨Z, Y, hzy, heq⟩, hlb⟩
      exact ⟨⟨(Z, Y), hzy, heq⟩, fun _ ⟨v, hv, hr⟩ ↦ hlb ⟨v.1, v.2, hv, hr⟩⟩) μ

/-- Combined linear–quadratic (`combinedQObj`) embedding of ordered WMCSP. -/
theorem isLeast_wmcsp_combinedQ_iff :
    IsLeast {r | ∃ y, IsWMCSPFeasible sets y ∧
      r = combinedQMeasure (wmcspItemCost sets w y) lam M} μ ↔
      IsLeast {r | ∃ y, IsWMCSPFeasible sets y ∧ ∃ Z,
        IsOrderAssignment (wmcspItemCost sets w y) Z ∧
          r = combinedQObj (wmcspItemCost sets w y) lam M Z} μ :=
  isLeast_embedded_measure_iff {y | IsWMCSPFeasible sets y} (wmcspItemCost sets w)
    (fun x ↦ combinedQMeasure x lam M) IsOrderAssignment (fun x Z ↦ combinedQObj x lam M Z)
    (fun x ↦ isLeast_combinedQObj x lam M) μ

/-- Combined linear–quadratic (`combinedQLinearizedObj`) MILP embedding of ordered WMCSP. -/
theorem isLeast_wmcsp_combinedQLinearized_iff :
    IsLeast {r | ∃ y, IsWMCSPFeasible sets y ∧
      r = combinedQMeasure (wmcspItemCost sets w y) lam M} μ ↔
      IsLeast {r | ∃ y, IsWMCSPFeasible sets y ∧
        ∃ v : Matrix (Fin m) (Fin m) ℝ × (Fin m → Fin m → Fin m → Fin m → ℝ),
          IsQLinearizedFeasible (wmcspItemCost sets w y) v.1 v.2 ∧
            r = combinedQLinearizedObj (wmcspItemCost sets w y) lam M v.1 v.2} μ :=
  isLeast_embedded_measure_iff {y | IsWMCSPFeasible sets y} (wmcspItemCost sets w)
    (fun x ↦ combinedQMeasure x lam M)
    (fun x (v : Matrix (Fin m) (Fin m) ℝ × (Fin m → Fin m → Fin m → Fin m → ℝ)) ↦
      IsQLinearizedFeasible x v.1 v.2)
    (fun x (v : Matrix (Fin m) (Fin m) ℝ × (Fin m → Fin m → Fin m → Fin m → ℝ)) ↦
      combinedQLinearizedObj x lam M v.1 v.2)
    (fun x ↦ by
      rcases isLeast_combinedQLinearizedObj x lam M with ⟨⟨Z, Y, hzy, heq⟩, hlb⟩
      exact ⟨⟨(Z, Y), hzy, heq⟩, fun _ ⟨v, hv, hr⟩ ↦ hlb ⟨v.1, v.2, hv, hr⟩⟩) μ

end WMCSPEmbeddings

section WMCMInstance

/-- Item weights `[15, 15, 10, 20, 15, 15]` in the Section 6.3 WMCSP instance
(`\label{fig:scp0}`). -/
def wmcmWeights : Fin 6 → ℝ := ![15, 15, 10, 20, 15, 15]

theorem wmcmWeights_def : wmcmWeights = ![15, 15, 10, 20, 15, 15] :=
  rfl

/-- Covering sets `S₁,…,S₆` (0-indexed `0,…,5`) in the Section 6.3 WMCSP diagram
(`\label{fig:scp0}`): `{2,5}, {0,2}, {0}, {3,4,5}, {0,1}, {0,2}`. -/
def wmcmSets : Fin 6 → Finset (Fin 6) :=
  ![{2, 5}, {0, 2}, {0}, {3, 4, 5}, {0, 1}, {0, 2}]

theorem wmcmSets_def :
    wmcmSets = ![{2, 5}, {0, 2}, {0}, {3, 4, 5}, {0, 1}, {0, 2}] :=
  rfl

private lemma wmcspItemCost_indicator_eq {m n : ℕ} (sets : Fin n → Finset (Fin m))
    (w : Fin m → ℝ) (T : Finset (Fin n)) (j : Fin m) :
    wmcspItemCost sets w (fun i ↦ if i ∈ T then 1 else 0) j =
      w j * ∑ i ∈ T with j ∈ sets i, (1 : ℝ) := by
  rw [wmcspItemCost_apply]
  congr 1
  calc ∑ i : Fin n with j ∈ sets i, (if i ∈ T then (1 : ℝ) else 0)
      = ∑ i ∈ (Finset.univ.filter fun i ↦ j ∈ sets i).filter fun i ↦ i ∈ T, (1 : ℝ) := by
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
    _ = ∑ i ∈ T with j ∈ sets i, (1 : ℝ) := by
        congr 1; ext i; simp [and_comm]

private lemma wmcm_finset_feasible {T : Finset (Fin 6)} (h1 : (4 : Fin 6) ∈ T)
    (h3 : (3 : Fin 6) ∈ T) (h2 : (0 : Fin 6) ∈ T ∨ (1 : Fin 6) ∈ T ∨ (5 : Fin 6) ∈ T) :
    IsWMCSPFeasible wmcmSets (fun i ↦ if i ∈ T then 1 else 0) := by
  rw [isWMCSPFeasible_iff_exists_finset]
  refine ⟨T, fun j ↦ ?_, fun _ ↦ rfl⟩
  fin_cases j
  · exact ⟨4, h1, by decide⟩
  · exact ⟨4, h1, by decide⟩
  · rcases h2 with h0 | h1' | h5
    · exact ⟨0, h0, by decide⟩
    · exact ⟨1, h1', by decide⟩
    · exact ⟨5, h5, by decide⟩
  · exact ⟨3, h3, by decide⟩
  · exact ⟨3, h3, by decide⟩
  · exact ⟨3, h3, by decide⟩

private lemma wmcm_sum_ge_105 {T : Finset (Fin 6)}
    (hcov : ∀ j : Fin 6, ∃ i ∈ T, j ∈ wmcmSets i) :
    105 ≤ ∑ j : Fin 6,
      wmcspItemCost wmcmSets wmcmWeights (fun i ↦ if i ∈ T then 1 else 0) j := by
  have h1 : (4 : Fin 6) ∈ T := by
    obtain ⟨i, hiT, hi⟩ := hcov 1
    fin_cases i <;> simp [wmcmSets] at hi; exact hiT
  have h3 : (3 : Fin 6) ∈ T := by
    obtain ⟨i, hiT, hi⟩ := hcov 3
    fin_cases i <;> simp [wmcmSets] at hi; exact hiT
  have h2 : (0 : Fin 6) ∈ T ∨ (1 : Fin 6) ∈ T ∨ (5 : Fin 6) ∈ T := by
    obtain ⟨i, hiT, hi⟩ := hcov 2
    fin_cases i <;> simp [wmcmSets] at hi
    · exact .inl hiT
    · exact .inr (.inl hiT)
    · exact .inr (.inr hiT)
  have hsum_eq :
      ∑ j : Fin 6, wmcspItemCost wmcmSets wmcmWeights (fun i ↦ if i ∈ T then 1 else 0) j =
        ∑ j : Fin 6, wmcmWeights j * (T.filter (fun i ↦ j ∈ wmcmSets i)).card := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [wmcspItemCost_indicator_eq]; simp
  have hcard_ge : ∀ j i : Fin 6, i ∈ T → j ∈ wmcmSets i →
      (1 : ℝ) ≤ (T.filter (fun k ↦ j ∈ wmcmSets k)).card := fun j i hi hj ↦ by
    exact_mod_cast Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hj⟩⟩
  have hcard_ge2 : ∀ j i₁ i₂ : Fin 6, i₁ ≠ i₂ → i₁ ∈ T → i₂ ∈ T →
      j ∈ wmcmSets i₁ → j ∈ wmcmSets i₂ →
      (2 : ℝ) ≤ (T.filter (fun k ↦ j ∈ wmcmSets k)).card := fun j i₁ i₂ hne h1' h2' hj1 hj2 ↦ by
    have hsub : {i₁, i₂} ⊆ T.filter (fun k ↦ j ∈ wmcmSets k) := fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hle
    exact_mod_cast hle
  rw [hsum_eq, Fin.sum_univ_six]
  have hc0 := hcard_ge 0 4 h1 (by decide)
  have hc1 := hcard_ge 1 4 h1 (by decide)
  have hc3 := hcard_ge 3 3 h3 (by decide)
  have hc4 := hcard_ge 4 3 h3 (by decide)
  rcases h2 with h0 | h1' | h5
  · have hc2 := hcard_ge 2 0 h0 (by decide)
    have hc5 := hcard_ge2 5 0 3 (by decide) h0 h3 (by decide) (by decide)
    simp only [wmcmWeights, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    nlinarith
  · have hc0' := hcard_ge2 0 1 4 (by decide) h1' h1 (by decide) (by decide)
    have hc2 := hcard_ge 2 1 h1' (by decide)
    have hc5 := hcard_ge 5 3 h3 (by decide)
    simp only [wmcmWeights, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    nlinarith
  · have hc0' := hcard_ge2 0 5 4 (by decide) h5 h1 (by decide) (by decide)
    have hc2 := hcard_ge 2 5 h5 (by decide)
    have hc5 := hcard_ge 5 3 h3 (by decide)
    simp only [wmcmWeights, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    nlinarith

private lemma wmcm_cost_yMean :
    wmcspItemCost wmcmSets wmcmWeights
      (fun i ↦ if i ∈ ({3, 4, 5} : Finset (Fin 6)) then 1 else 0) =
      ![30, 15, 10, 20, 15, 15] := by
  ext j; rw [wmcspItemCost_apply, Finset.sum_filter, Fin.sum_univ_six]
  fin_cases j <;> simp [wmcmSets, wmcmWeights]; norm_num

private lemma wmcm_cost_yComb :
    wmcspItemCost wmcmSets wmcmWeights
      (fun i ↦ if i ∈ ({0, 3, 4} : Finset (Fin 6)) then 1 else 0) =
      ![15, 15, 10, 20, 15, 30] := by
  ext j; rw [wmcspItemCost_apply, Finset.sum_filter, Fin.sum_univ_six]
  fin_cases j <;> simp [wmcmSets, wmcmWeights]; norm_num

private lemma wmcm_cost_yVar :
    wmcspItemCost wmcmSets wmcmWeights
      (fun i ↦ if i ∈ ({0, 1, 3, 4} : Finset (Fin 6)) then 1 else 0) =
      ![30, 15, 20, 20, 15, 30] := by
  ext j; rw [wmcspItemCost_apply, Finset.sum_filter, Fin.sum_univ_six]
  fin_cases j <;> simp [wmcmSets, wmcmWeights] <;> norm_num

/-- Global minimum of `ℓ-mean` (`35 / 2`) over all feasible covers of `wmcmSets`, attained by
`{3, 4, 5}` (`S₄, S₅, S₆`, `\label{fig:scp_sols}`). -/
theorem isLeast_wmcm_lMean :
    IsLeast {r | ∃ y, IsWMCSPFeasible wmcmSets y ∧
      r = lMeasure (wmcspItemCost wmcmSets wmcmWeights y) (meanWeights 6)} (35 / 2) := by
  let yOpt : Fin 6 → ℝ := fun i ↦ if i ∈ ({3, 4, 5} : Finset (Fin 6)) then 1 else 0
  refine ⟨⟨yOpt, wmcm_finset_feasible (by decide) (by decide) (.inr (.inr (by decide))), ?_⟩, ?_⟩
  · rw [lMeasure_meanWeights, wmcm_cost_yMean, Fin.sum_univ_six]; norm_num
  · rintro r ⟨y, hy, rfl⟩
    obtain ⟨T, hcov, hyT⟩ := (isWMCSPFeasible_iff_exists_finset wmcmSets y).mp hy
    have hyfun : y = fun i ↦ if i ∈ T then 1 else 0 := funext hyT
    rw [hyfun, lMeasure_meanWeights]
    linarith [wmcm_sum_ge_105 hcov]

/-- Criterion separation and negative infeasibility witness on the Section 6.3 WMCSP instance
(`\label{fig:scp0}`): `{3, 4, 5}` minimizes `ℓ-mean` (`35 / 2`) with variance `475 / 12` and
`meanAD = 5`, `{0, 3, 4}` attains combined objective `685 / 12`, while `{0, 1, 3, 4}` achieves
strictly lower variance `350 / 9 < 475 / 12`; and `{3, 4}` is infeasible. -/
theorem wmcm_criterion_separation :
    let yMean : Fin 6 → ℝ := fun i ↦ if i ∈ ({3, 4, 5} : Finset (Fin 6)) then 1 else 0
    let yComb : Fin 6 → ℝ := fun i ↦ if i ∈ ({0, 3, 4} : Finset (Fin 6)) then 1 else 0
    let yVar : Fin 6 → ℝ := fun i ↦ if i ∈ ({0, 1, 3, 4} : Finset (Fin 6)) then 1 else 0
    let yBad : Fin 6 → ℝ := fun i ↦ if i ∈ ({3, 4} : Finset (Fin 6)) then 1 else 0
    IsWMCSPFeasible wmcmSets yComb ∧ IsWMCSPFeasible wmcmSets yVar ∧
      combinedQMeasure (wmcspItemCost wmcmSets wmcmWeights yComb) (meanWeights 6)
        (varianceMatrix 6) = 685 / 12 ∧
      qMeasure (wmcspItemCost wmcmSets wmcmWeights yVar) (varianceMatrix 6) <
        qMeasure (wmcspItemCost wmcmSets wmcmWeights yMean) (varianceMatrix 6) ∧
      lMeasure (wmcspItemCost wmcmSets wmcmWeights yMean) (meanWeights 6) <
        lMeasure (wmcspItemCost wmcmSets wmcmWeights yVar) (meanWeights 6) ∧
      meanAD (wmcspItemCost wmcmSets wmcmWeights yMean) (meanWeights 6) <
        meanAD (wmcspItemCost wmcmSets wmcmWeights yVar) (meanWeights 6) ∧
      ¬ IsWMCSPFeasible wmcmSets yBad := by
  intro yMean yComb yVar yBad
  have hc1 : IsWMCSPFeasible wmcmSets yComb :=
    wmcm_finset_feasible (by decide) (by decide) (.inl (by decide))
  have hc2 : IsWMCSPFeasible wmcmSets yVar :=
    wmcm_finset_feasible (by decide) (by decide) (.inl (by decide))
  have hmean_mean :
      lMeasure (wmcspItemCost wmcmSets wmcmWeights yMean) (meanWeights 6) = 35 / 2 := by
    rw [lMeasure_meanWeights, wmcm_cost_yMean, Fin.sum_univ_six]; norm_num
  have hmean_var :
      lMeasure (wmcspItemCost wmcmSets wmcmWeights yVar) (meanWeights 6) = 65 / 3 := by
    rw [lMeasure_meanWeights, wmcm_cost_yVar, Fin.sum_univ_six]; norm_num
  have hvar_opt :
      qMeasure (wmcspItemCost wmcmSets wmcmWeights yVar) (varianceMatrix 6) = 350 / 9 := by
    rw [← variance_eq_qMeasure, wmcm_cost_yVar]
    simp only [Fin.sum_univ_six]; norm_num
  have hvar_mean :
      qMeasure (wmcspItemCost wmcmSets wmcmWeights yMean) (varianceMatrix 6) = 475 / 12 := by
    rw [← variance_eq_qMeasure, wmcm_cost_yMean]
    simp only [Fin.sum_univ_six]; norm_num
  have hcomb : combinedQMeasure (wmcspItemCost wmcmSets wmcmWeights yComb) (meanWeights 6)
      (varianceMatrix 6) = 685 / 12 := by
    rw [combinedQMeasure_def, lMeasure_meanWeights, ← variance_eq_qMeasure, wmcm_cost_yComb]
    simp only [Fin.sum_univ_six]; norm_num
  have hmad_mean : meanAD (wmcspItemCost wmcmSets wmcmWeights yMean) (meanWeights 6) = 5 := by
    rw [meanAD_def, hmean_mean, wmcm_cost_yMean, Fin.sum_univ_six]; norm_num
  have hmad_var : meanAD (wmcspItemCost wmcmSets wmcmWeights yVar) (meanWeights 6) = 50 / 9 := by
    rw [meanAD_def, hmean_var, wmcm_cost_yVar, Fin.sum_univ_six]; norm_num
  have hbad : ¬ IsWMCSPFeasible wmcmSets yBad := fun h ↦ by
    have hitem2 := h.2 2
    simp only [yBad, Finset.sum_filter, Fin.sum_univ_six] at hitem2
    norm_num [wmcmSets] at hitem2
  exact ⟨hc1, hc2, hcomb, by linarith, by linarith, by linarith, hbad⟩

end WMCMInstance

end WeightedMulticover

end Papers.arxiv_2503_18097

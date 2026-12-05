module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Legault, Filipe Cabral, Xu Andy Sun,
   "Bus Fleet Electrification Planning Through Logic-Based Benders Decomposition and Restriction
   Heuristics", arXiv:2508.05863, https://arxiv.org/abs/2508.05863v3. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Papers.arxiv_2508_05863.CompactModelDefs
public import Papers.arxiv_2508_05863.CompactModelMatrices
public import Papers.arxiv_2508_05863.CompactModelRoute

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compact Matrix-Vector Operational Formulation for BFEP

Formalizes the compact matrix-vector reformulation (3) of the operational subproblem (2) from
Section 3.3 of Legault, Cabral, and Sun (`arXiv:2508.05863v3`), proving exact equivalence with
`LinearProgramming.IsIneqPrimalFeasible` (for the LP relaxation) and integer operational
feasibility, and re-exporting the index, matrix, and route-level modules (`CompactModelDefs`,
`CompactModelMatrices`, `CompactModelRoute`).

## Main declarations

- `BFEPInstance.isOperationalLPFeasible_iff_compact`,
  `BFEPInstance.isOperationalFeasible_iff_compact`.

## Source correspondence

- `main_revision_arxiv.tex:338-350`: compact matrix-vector
  operational formulation with linking charger constraints `(3b)` and route-separable
  constraints `(3c)`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2508_05863

open scoped Papers.arxiv_2508_05863

namespace BFEPInstance

section CompactForm

variable {R B I J K : Type*} [Fintype R] [Fintype B] [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq R] [DecidableEq B] [DecidableEq I] [DecidableEq J] [DecidableEq K]
  (inst : BFEPInstance R B I J K)

/-- Equivalence between detailed LP-relaxation operational feasibility `IsOperationalLPFeasible`
and standard inequality LP feasibility `LinearProgramming.IsIneqPrimalFeasible` of the compact
matrix formulation (3). -/
theorem isOperationalLPFeasible_iff_compact (p : Fin inst.numPeriods)
    (xp : StrategicState R B I J K)
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) :
    inst.IsOperationalLPFeasible p xp y ↔
      LinearProgramming.IsIneqPrimalFeasible inst.compactNegMat (inst.compactNegRHS p xp)
        (fun ⟨r, idx⟩ ↦ y.routeVec inst r idx) := by
  rw [isOperationalLPFeasible_iff, isOperationalConstraints_def,
    LinearProgramming.isIneqPrimalFeasible_iff]
  have hNonneg : OperationalVars.Nonneg inst y ↔
      ∀ col : OpTotalCol R B I J K inst.batteryCap inst.numIntervals,
        0 ≤ y.routeVec inst col.1 col.2 := by
    constructor
    · intro h ⟨r, col⟩
      rw [operationalVars_nonneg_iff] at h
      cases col with
      | w b s t => rw [OperationalVars.routeVec_w]; exact h.1 r b s t
      | v b s t => rw [OperationalVars.routeVec_v]; exact h.2.1 r b s t
      | z b i k s t => rw [OperationalVars.routeVec_z]; exact h.2.2.1 r b i k s t
      | wTilde j t => rw [OperationalVars.routeVec_wTilde]; exact h.2.2.2.1 r j t
      | wHat t => rw [OperationalVars.routeVec_wHat]; exact h.2.2.2.2 r t
    · intro h
      rw [operationalVars_nonneg_iff]
      refine ⟨fun r b s t ↦ ?_, fun r b s t ↦ ?_, fun r b i k s t ↦ ?_,
        fun r j t ↦ ?_, fun r t ↦ ?_⟩
      · have h' := h (r, .w b s t); rwa [OperationalVars.routeVec_w] at h'
      · have h' := h (r, .v b s t); rwa [OperationalVars.routeVec_v] at h'
      · have h' := h (r, .z b i k s t); rwa [OperationalVars.routeVec_z] at h'
      · have h' := h (r, .wTilde j t); rwa [OperationalVars.routeVec_wTilde] at h'
      · have h' := h (r, .wHat t); rwa [OperationalVars.routeVec_wHat] at h'
  have hLink : (∀ lrow, (∑ r : R, (inst.linkingMat r *ᵥ y.routeVec inst r) lrow) ≤
      inst.linkingRHS xp lrow) ↔
      (∀ i k t, ∑ b : B, ∑ r : R, ∑ s : Fin (inst.batteryCap b),
        ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
          y.z r b i k s (t - ((l : ℕ) : ZMod inst.numIntervals)) ≤ (xp.depotCharger i k : ℝ)) ∧
      (∀ j t, ∑ r ∈ inst.routesOf j, y.wTilde r j t ≤
        inst.fastSharing * (xp.termCharger j : ℝ)) := by
    constructor
    · intro h
      refine ⟨fun i k t ↦ ?_, fun j t ↦ ?_⟩
      · simpa [linkingMat_mulVec_depot] using h (.depotCap i k t)
      · simpa [linkingMat_mulVec_term] using h (.termCap j t)
    · rintro ⟨h1, h2⟩ lrow
      cases lrow with
      | depotCap i k t => simpa [linkingMat_mulVec_depot] using h1 i k t
      | termCap j t => simpa [linkingMat_mulVec_term] using h2 j t
  have hRows : (∀ row, inst.compactNegRHS p xp row ≤
      (inst.compactNegMat *ᵥ (fun ⟨r, idx⟩ ↦ y.routeVec inst r idx)) row) ↔
      (∀ lrow, (∑ r : R, (inst.linkingMat r *ᵥ y.routeVec inst r) lrow) ≤
        inst.linkingRHS xp lrow) ∧
      (∀ r rrow, (inst.routeMat r *ᵥ y.routeVec inst r) rrow ≤ inst.routeRHS p xp r rrow) := by
    have hL : ∀ lrow,
        (inst.compactNegMat *ᵥ (fun ⟨r, idx⟩ ↦ y.routeVec inst r idx)) (.inl lrow) =
          -(∑ r : R, (inst.linkingMat r *ᵥ y.routeVec inst r) lrow) := fun lrow ↦ by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [compactNegMat_def]; ring
    have hR : ∀ r rrow,
        (inst.compactNegMat *ᵥ (fun ⟨r', idx⟩ ↦ y.routeVec inst r' idx)) (.inr (r, rrow)) =
          -(inst.routeMat r *ᵥ y.routeVec inst r) rrow := fun r rrow ↦ by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      have hcol : ∀ r', ∑ idx, inst.compactNegMat (.inr (r, rrow)) (r', idx) *
          y.routeVec inst r' idx =
          if r' = r then -(∑ idx, inst.routeMat r rrow idx * y.routeVec inst r idx) else 0 := by
        intro r'
        by_cases hrr : r' = r
        · subst hrr
          simp [compactNegMat_def, ← Finset.sum_neg_distrib]
        · simp [compactNegMat_def, hrr]
      simp only [hcol, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mulVec, dotProduct]
    constructor
    · intro h
      refine ⟨fun lrow ↦ ?_, fun r rrow ↦ ?_⟩
      · have := h (.inl lrow)
        rw [hL, compactNegRHS_def] at this
        linarith
      · have := h (.inr (r, rrow))
        rw [hR, compactNegRHS_def] at this
        linarith
    · rintro ⟨h1, h2⟩ (lrow | ⟨r, rrow⟩)
      · rw [hL, compactNegRHS_def]; linarith [h1 lrow]
      · rw [hR, compactNegRHS_def]; linarith [h2 r rrow]
  constructor
  · rintro ⟨hn, hc⟩
    refine ⟨hRows.mpr ⟨hLink.mpr ⟨hc.1, hc.2.1⟩,
      (routeMat_mulVec_le_iff inst p xp y).mpr hc.2.2⟩, hNonneg.mp hn⟩
  · rintro ⟨hr, hn⟩
    obtain ⟨hL, hR⟩ := hRows.mp hr
    obtain ⟨h1, h2⟩ := hLink.mp hL
    have hrest := (routeMat_mulVec_le_iff inst p xp y).mp hR
    exact ⟨hNonneg.mpr hn, h1, h2, hrest⟩

/-- Equivalence between integer operational feasibility `IsOperationalFeasible` and the compact
matrix formulation (3) over `ℕ`. -/
theorem isOperationalFeasible_iff_compact (p : Fin inst.numPeriods)
    (xp : StrategicState R B I J K)
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ) :
    inst.IsOperationalFeasible p xp y ↔
      LinearProgramming.IsIneqPrimalFeasible inst.compactNegMat (inst.compactNegRHS p xp)
        (fun ⟨r, idx⟩ ↦ y.toReal.routeVec inst r idx) := by
  constructor
  · intro hy
    exact (inst.isOperationalLPFeasible_iff_compact p xp y.toReal).mp hy.toLP
  · intro h
    exact inst.isOperationalFeasible_iff.mpr
      (inst.isOperationalLPFeasible_iff.mp
        ((inst.isOperationalLPFeasible_iff_compact p xp y.toReal).mpr h)).2

end CompactForm

end BFEPInstance

end Papers.arxiv_2508_05863

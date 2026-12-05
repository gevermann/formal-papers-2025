module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helen Thomas, Tarun Rambha, "A
   Branch-and-Cut Algorithm for the Optimal Design of Parking Lots with One-way and Two-way
   Lanes", arXiv:2506.09961v3, https://arxiv.org/abs/2506.09961, DOI:
   https://doi.org/10.1016/j.trb.2026.103587. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_09961.OneWayFlow
public import Papers.arxiv_2506_09961.TwoWayIntegrality
public import TauCeti.Combinatorics.Network.Excess

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Way Flow Polyhedral Integrality and Hoffman Cut Equivalence

This module formalizes directed incidence total unimodularity, Hoffman–Kruskal extreme-point and
integer-hull exactness, and Hoffman cut characterizations for the single-lane one-way parking-lot
two-commodity flow formulation from Section 3.2 of Thomas and Rambha (2026), *A Branch-and-Cut
Algorithm for the Optimal Design of Parking Lots with One-way and Two-way Lanes*
(`arXiv:2506.09961v3`):

- `Papers.arxiv_2506_09961.GridLot.oneWayExitMatrix` and
  `Papers.arxiv_2506_09961.GridLot.oneWayExitMatrix_isTotallyUnimodular`: total unimodularity of
  the negated exit-commodity conservation matrix for `(16)`–`(17)`.
- `Papers.arxiv_2506_09961.GridLot.oneWayFlowDirPolyhedron`,
  `Papers.arxiv_2506_09961.GridLot.oneWayExitDirPolyhedron`,
  `Papers.arxiv_2506_09961.GridLot.oneWayFlowDir_iff_mem_polyhedron`, and
  `Papers.arxiv_2506_09961.GridLot.oneWayExitDir_iff_mem_polyhedron`: polyhedral
  representations of the fixed-`(x, y, z)` entry-flow `(6)–(7), (15), (22)` and exit-flow
  `(16)–(17), (20), (23)` systems.
- `Papers.arxiv_2506_09961.GridLot.extremePoints_oneWayFlowDirPolyhedron_subset_intPoints`,
  `Papers.arxiv_2506_09961.GridLot.integerHull_oneWayFlowDirPolyhedron_eq`,
  `Papers.arxiv_2506_09961.GridLot.extremePoints_oneWayExitDirPolyhedron_subset_intPoints`,
  `Papers.arxiv_2506_09961.GridLot.integerHull_oneWayExitDirPolyhedron_eq`,
  `Papers.arxiv_2506_09961.GridLot.exists_integral_oneWayConnectivity_of_exists`,
  `Papers.arxiv_2506_09961.GridLot.exists_integral_optimal_oneWayMIP`, and
  `Papers.arxiv_2506_09961.GridLot.exists_integral_optimal_oneWayMIPLit`: Hoffman–Kruskal
  extreme-point integrality, integer-hull exactness, and existence of integral optimal one-way
  MIP flows.
- `Papers.arxiv_2506_09961.GridLot.oneWayFlow_exists_iff_forall_cut`,
  `Papers.arxiv_2506_09961.GridLot.oneWayExit_exists_iff_forall_cut`,
  `Papers.arxiv_2506_09961.GridLot.oneWayConnectivity_exists_iff_forall_cut`, and
  `Papers.arxiv_2506_09961.GridLot.oneWayConnectivity_exists_iff_exists_integral`: exact Hoffman
  cut conditions characterizing existence of real and integral one-way flows `(f, g)`.

## Source correspondence

- Section 3.2 prose (`main_v3.tex:578–590`): `GridLot.oneWayExitMatrix_isTotallyUnimodular`,
  `GridLot.extremePoints_oneWayFlowDirPolyhedron_subset_intPoints`,
  `GridLot.integerHull_oneWayFlowDirPolyhedron_eq`,
  `GridLot.extremePoints_oneWayExitDirPolyhedron_subset_intPoints`,
  `GridLot.integerHull_oneWayExitDirPolyhedron_eq`,
  `GridLot.exists_integral_oneWayConnectivity_of_exists`,
  `GridLot.exists_integral_optimal_oneWayMIP`,
  `GridLot.exists_integral_optimal_oneWayMIPLit`,
  `GridLot.oneWayFlow_exists_iff_forall_cut`, `GridLot.oneWayExit_exists_iff_forall_cut`,
  `GridLot.oneWayConnectivity_exists_iff_forall_cut`,
  `GridLot.oneWayConnectivity_exists_iff_exists_integral`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_09961

open Finset Matrix TauCeti

namespace GridLot

/-! ### Polyhedral total unimodularity and Hoffman cut equivalence -/

section PolyhedralAndHoffman

variable {μ ν : ℕ} (L : GridLot μ ν)

/-- Integer direction-vector `z` over `L.gridArcs` (`1` when `z_{e} = 1`, `0` otherwise). -/
noncomputable def oneWayDirLoVec (z : DirectionAssignment μ ν) (e : L.gridArcs) : ℤ :=
  by classical exact if z.dir e.1 = 1 then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.oneWayDirLoVec`. -/
lemma oneWayDirLoVec_def (z : DirectionAssignment μ ν) (e : L.gridArcs) :
    L.oneWayDirLoVec z e = by classical exact if z.dir e.1 = 1 then 1 else 0 := by
  unfold oneWayDirLoVec; rfl

/-- Integer direction-scaled upper bound `M z` over `L.gridArcs`. -/
noncomputable def oneWayDirHiVec (z : DirectionAssignment μ ν) (M : ℤ) (e : L.gridArcs) : ℤ :=
  M * L.oneWayDirLoVec z e

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.oneWayDirHiVec`. -/
lemma oneWayDirHiVec_def (z : DirectionAssignment μ ν) (M : ℤ) (e : L.gridArcs) :
    L.oneWayDirHiVec z M e = M * L.oneWayDirLoVec z e := by
  unfold oneWayDirHiVec; rfl

/-- Node-arc incidence matrix for the negated exit-flow constraints `-`(16) and `(17)`: row
`L.exit` captures `- ∑_{v ∈ D_{rs}} g_{(r, s), v}` and row `u ≠ L.exit` captures
`inflow_{g}(u) - outflow_{g}(u)`. Every column has at most one `+1` and at most one `-1`. -/
@[expose] def oneWayExitMatrix : Matrix L.validDrive L.gridArcs ℤ :=
  Matrix.of fun u e ↦
    if u.1 = L.exit then
      (if e.1.1 = L.exit then -1 else 0)
    else
      (if e.1.2 = u.1 then 1 else 0) - (if e.1.1 = u.1 then 1 else 0)

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.oneWayExitMatrix`. -/
lemma oneWayExitMatrix_apply (u : L.validDrive) (e : L.gridArcs) :
    L.oneWayExitMatrix u e =
      if u.1 = L.exit then (if e.1.1 = L.exit then -1 else 0)
      else (if e.1.2 = u.1 then 1 else 0) - (if e.1.1 = u.1 then 1 else 0) := rfl

/-- Integer right-hand side vector for the negated exit-flow constraints `(16)–(17)` for fixed
binary `(x, y)`. -/
noncomputable def oneWayExitRHS (vars : LayoutAssignment μ ν) (u : L.validDrive) : ℤ := by
  classical
  exact if u.1 = L.exit then 1 - ((L.activeDriveSet vars).card : ℤ)
    else if u.1 ∈ L.activeDriveSet vars then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.oneWayExitRHS`. -/
lemma oneWayExitRHS_def (vars : LayoutAssignment μ ν) (u : L.validDrive) :
    L.oneWayExitRHS vars u =
      by classical exact if u.1 = L.exit then 1 - ((L.activeDriveSet vars).card : ℤ)
        else if u.1 ∈ L.activeDriveSet vars then 1 else 0 := by
  unfold oneWayExitRHS; rfl

/-- Total unimodularity of the fixed-`(x, y, z)` one-way exit-flow incidence matrix
`L.oneWayExitMatrix`. -/
theorem oneWayExitMatrix_isTotallyUnimodular :
    L.oneWayExitMatrix.IsTotallyUnimodular := by
  classical
  refine isTotallyUnimodular_incidenceMatrix L.oneWayExitMatrix fun e ↦ ?_
  have he_arc : L.driveDigraph.Adj e.1.1 e.1.2 := mem_gridArcs.mp e.2
  have h1D : e.1.1 ∈ L.validDrive := (driveDigraph_adj.mp he_arc).1
  have h2D : e.1.2 ∈ L.validDrive := (driveDigraph_adj.mp he_arc).2.1
  have hne : e.1.1 ≠ e.1.2 := ne_of_mem_gridArcs e.2
  let rPos : Option L.validDrive :=
    if e.1.2 = L.exit then none else some ⟨e.1.2, h2D⟩
  let rNeg : Option L.validDrive := some ⟨e.1.1, h1D⟩
  refine ⟨rPos, rNeg, fun i ↦ ?_⟩
  by_cases hi_exit : i.1 = L.exit
  · have hpos_ne : rPos ≠ some i := by
      dsimp [rPos]; split_ifs with he2
      · exact not_false
      · intro h; exact he2 ((congrArg Subtype.val (Option.some.inj h)).trans hi_exit)
    have hneg_iff : rNeg = some i ↔ e.1.1 = L.exit := by
      dsimp [rNeg]; rw [Option.some_inj, Subtype.ext_iff, hi_exit]
    have hval : L.oneWayExitMatrix i e = if e.1.1 = L.exit then (-1 : ℤ) else 0 := by
      rw [oneWayExitMatrix_apply, ite_eq_left hi_exit]
    rw [hval]
    refine ⟨fun h ↦ absurd h hpos_ne, fun h _ ↦ ?_, fun hiff ↦ ?_⟩
    · rw [ite_eq_left (hneg_iff.mp h)]
    · have hn2 : rNeg ≠ some i := fun h ↦ hpos_ne (hiff.mpr h)
      rw [ite_eq_right fun h ↦ hn2 (hneg_iff.mpr h)]
  · have hpos_iff : rPos = some i ↔ e.1.2 = i.1 := by
      dsimp [rPos]; split_ifs with he2
      · exact ⟨False.elim, fun h ↦ absurd (h ▸ he2) hi_exit⟩
      · simp [Subtype.ext_iff]
    have hneg_iff : rNeg = some i ↔ e.1.1 = i.1 := by dsimp [rNeg]; simp [Subtype.ext_iff]
    have hval : L.oneWayExitMatrix i e =
        (if e.1.2 = i.1 then (1 : ℤ) else 0) - (if e.1.1 = i.1 then 1 else 0) := by
      rw [oneWayExitMatrix_apply, ite_eq_right hi_exit]
    rw [hval]
    refine ⟨fun hp hn ↦ ?_, fun hn hp ↦ ?_, fun hiff ↦ ?_⟩
    · have he2 : e.1.2 = i.1 := hpos_iff.mp hp
      have he1 : e.1.1 ≠ i.1 := fun h ↦ hn (hneg_iff.mpr h)
      rw [ite_eq_left he2, ite_eq_right he1, sub_zero]
    · have he1 : e.1.1 = i.1 := hneg_iff.mp hn
      have he2 : e.1.2 ≠ i.1 := fun h ↦ hp (hpos_iff.mpr h)
      rw [ite_eq_right he2, ite_eq_left he1, zero_sub]
    · by_cases he2 : e.1.2 = i.1
      · exact absurd (he2.trans (hneg_iff.mp (hiff.mp (hpos_iff.mpr he2))).symm) hne.symm
      · have he1 : e.1.1 ≠ i.1 := fun h ↦ he2 (hpos_iff.mp (hiff.mpr (hneg_iff.mpr h)))
        rw [ite_eq_right he2, ite_eq_right he1, sub_self]

/-- Continuous polyhedron for fixed binary `(vars, z)` and integer `M` modeling entry flow `f`
under `(6)–(7)` and `(22)`. -/
def oneWayFlowDirPolyhedron (vars : LayoutAssignment μ ν) (z : DirectionAssignment μ ν)
    (M : ℤ) : Set (L.gridArcs → ℝ) :=
  {x | (fun e ↦ (L.oneWayDirLoVec z e : ℝ)) ≤ x ∧
    x ≤ (fun e ↦ (L.oneWayDirHiVec z M e : ℝ)) ∧
    (fun u ↦ (L.twoWayFlowRHS vars u : ℝ)) ≤
      (L.twoWayFlowMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ x ∧
    (L.twoWayFlowMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ x ≤
      (fun u ↦ (L.twoWayFlowRHS vars u : ℝ))}

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.oneWayFlowDirPolyhedron`. -/
lemma oneWayFlowDirPolyhedron_def (vars : LayoutAssignment μ ν) (z : DirectionAssignment μ ν)
    (M : ℤ) :
    L.oneWayFlowDirPolyhedron vars z M =
      {x | (fun e ↦ (L.oneWayDirLoVec z e : ℝ)) ≤ x ∧
        x ≤ (fun e ↦ (L.oneWayDirHiVec z M e : ℝ)) ∧
        (fun u ↦ (L.twoWayFlowRHS vars u : ℝ)) ≤
          (L.twoWayFlowMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ x ∧
        (L.twoWayFlowMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ x ≤
          (fun u ↦ (L.twoWayFlowRHS vars u : ℝ))} := by
  unfold oneWayFlowDirPolyhedron; rfl

/-- Continuous polyhedron for fixed binary `(vars, z)` and integer `M` modeling exit flow `g`
under `(16)–(17)` and `(23)`. -/
def oneWayExitDirPolyhedron (vars : LayoutAssignment μ ν) (z : DirectionAssignment μ ν)
    (M : ℤ) : Set (L.gridArcs → ℝ) :=
  {x | (fun e ↦ (L.oneWayDirLoVec z e : ℝ)) ≤ x ∧
    x ≤ (fun e ↦ (L.oneWayDirHiVec z M e : ℝ)) ∧
    (fun u ↦ (L.oneWayExitRHS vars u : ℝ)) ≤
      (L.oneWayExitMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ x ∧
    (L.oneWayExitMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ x ≤
      (fun u ↦ (L.oneWayExitRHS vars u : ℝ))}

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.oneWayExitDirPolyhedron`. -/
lemma oneWayExitDirPolyhedron_def (vars : LayoutAssignment μ ν) (z : DirectionAssignment μ ν)
    (M : ℤ) :
    L.oneWayExitDirPolyhedron vars z M =
      {x | (fun e ↦ (L.oneWayDirLoVec z e : ℝ)) ≤ x ∧
        x ≤ (fun e ↦ (L.oneWayDirHiVec z M e : ℝ)) ∧
        (fun u ↦ (L.oneWayExitRHS vars u : ℝ)) ≤
          (L.oneWayExitMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ x ∧
        (L.oneWayExitMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ x ≤
          (fun u ↦ (L.oneWayExitRHS vars u : ℝ))} := by
  unfold oneWayExitDirPolyhedron; rfl

private lemma sum_driveInAdj_eq_sum_gridArcs (f : FlowAssignment μ ν) (w : Fin μ × Fin ν) :
    ∑ v ∈ L.driveInAdjSet w, f.flow (v, w) =
      ∑ e : L.gridArcs, if e.1.2 = w then L.arcVecOfFlow f e else 0 := by
  calc
    ∑ v ∈ L.driveInAdjSet w, f.flow (v, w) = ∑ e ∈ L.gridArcs with e.2 = w, f.flow e := by
      refine Finset.sum_bij (fun v _ ↦ (v, w))
        (fun v hv ↦ Finset.mem_filter.mpr ⟨mem_gridArcs.mpr (mem_driveInAdjSet.mp hv), rfl⟩)
        (fun _ _ _ _ h ↦ congrArg Prod.fst h) ?_ (fun _ _ ↦ rfl)
      intro e he
      rw [Finset.mem_filter, mem_gridArcs] at he
      exact ⟨e.1, mem_driveInAdjSet.mpr (he.2 ▸ he.1), Prod.ext rfl he.2.symm⟩
    _ = ∑ e ∈ L.gridArcs, (if e.2 = w then f.flow e else 0) := by rw [Finset.sum_filter]
    _ = ∑ e : L.gridArcs, if e.1.2 = w then L.arcVecOfFlow f e else 0 := by
      rw [← Finset.sum_coe_sort L.gridArcs]; rfl

private lemma sum_driveAdj_eq_sum_gridArcs (f : FlowAssignment μ ν) (w : Fin μ × Fin ν) :
    ∑ v ∈ L.driveAdjSet w, f.flow (w, v) =
      ∑ e : L.gridArcs, if e.1.1 = w then L.arcVecOfFlow f e else 0 := by
  calc
    ∑ v ∈ L.driveAdjSet w, f.flow (w, v) = ∑ e ∈ L.gridArcs with e.1 = w, f.flow e := by
      refine Finset.sum_bij (fun v _ ↦ (w, v))
        (fun v hv ↦ Finset.mem_filter.mpr ⟨mem_gridArcs.mpr (mem_driveAdjSet.mp hv), rfl⟩)
        (fun _ _ _ _ h ↦ congrArg Prod.snd h) ?_ (fun _ _ ↦ rfl)
      intro e he
      rw [Finset.mem_filter, mem_gridArcs] at he
      exact ⟨e.2, mem_driveAdjSet.mpr (he.2 ▸ he.1), Prod.ext he.2.symm rfl⟩
    _ = ∑ e ∈ L.gridArcs, (if e.1 = w then f.flow e else 0) := by rw [Finset.sum_filter]
    _ = ∑ e : L.gridArcs, if e.1.1 = w then L.arcVecOfFlow f e else 0 := by
      rw [← Finset.sum_coe_sort L.gridArcs]; rfl

private lemma mulVec_twoWayFlowMatrix_arcVecOfFlow (f : FlowAssignment μ ν) (u : L.validDrive) :
    ((L.twoWayFlowMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ L.arcVecOfFlow f) u =
      if u.1 = L.entrance then ∑ v ∈ L.driveInAdjSet L.entrance, f.flow (v, L.entrance)
      else (∑ v ∈ L.driveAdjSet u.1, f.flow (u.1, v)) -
        ∑ v ∈ L.driveInAdjSet u.1, f.flow (v, u.1) := by
  rw [mulVec, dotProduct]
  by_cases hu : u.1 = L.entrance
  · rw [ite_eq_left hu, sum_driveInAdj_eq_sum_gridArcs]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Matrix.map_apply, twoWayFlowMatrix_def, ite_eq_left hu]
    split_ifs <;> simp
  · rw [ite_eq_right hu, sum_driveAdj_eq_sum_gridArcs, sum_driveInAdj_eq_sum_gridArcs,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Matrix.map_apply, twoWayFlowMatrix_def, ite_eq_right hu,
      Int.cast_sub, Int.cast_ite, Int.cast_ite, Int.cast_one, Int.cast_zero]
    split_ifs <;> ring

private lemma mulVec_oneWayExitMatrix_arcVecOfFlow (g : FlowAssignment μ ν) (u : L.validDrive) :
    ((L.oneWayExitMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ L.arcVecOfFlow g) u =
      if u.1 = L.exit then - ∑ v ∈ L.driveAdjSet L.exit, g.flow (L.exit, v)
      else (∑ v ∈ L.driveInAdjSet u.1, g.flow (v, u.1)) -
        ∑ v ∈ L.driveAdjSet u.1, g.flow (u.1, v) := by
  rw [mulVec, dotProduct]
  by_cases hu : u.1 = L.exit
  · rw [ite_eq_left hu, sum_driveAdj_eq_sum_gridArcs, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Matrix.map_apply, oneWayExitMatrix_apply, ite_eq_left hu]
    split_ifs <;> simp
  · rw [ite_eq_right hu, sum_driveInAdj_eq_sum_gridArcs, sum_driveAdj_eq_sum_gridArcs,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Matrix.map_apply, oneWayExitMatrix_apply, ite_eq_right hu,
      Int.cast_sub, Int.cast_ite, Int.cast_ite, Int.cast_one, Int.cast_zero]
    split_ifs <;> ring

private lemma oneWayDirLoVec_cast {L : GridLot μ ν} {z : DirectionAssignment μ ν}
    (hbz : L.BinaryDirection z) (e : L.gridArcs) :
    (L.oneWayDirLoVec z e : ℝ) = z.dir e.1 := by
  rw [oneWayDirLoVec_def]
  rcases (L.binaryDirection_def z).mp hbz e.1 e.2 with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma oneWayDirHiVec_cast {L : GridLot μ ν} {z : DirectionAssignment μ ν} (M : ℤ)
    (hbz : L.BinaryDirection z) (e : L.gridArcs) :
    (L.oneWayDirHiVec z M e : ℝ) = (M : ℝ) * z.dir e.1 := by
  rw [oneWayDirHiVec_def, Int.cast_mul, oneWayDirLoVec_cast hbz]

private lemma twoWayFlowRHS_cast {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    (hb : L.BinaryLayout vars) (u : L.validDrive) :
    (L.twoWayFlowRHS vars u : ℝ) =
      if u.1 = L.entrance then (∑ v ∈ L.validDrive, vars.y v) - 1 else vars.y u.1 := by
  have hsum_y := L.sum_validDrive_eq_card_active hb
  rw [twoWayFlowRHS_def]
  split_ifs with h1 h2
  · rw [Int.cast_sub, Int.cast_natCast, Int.cast_one, hsum_y]
  · simp [(mem_activeDriveSet.mp h2).2]
  · rcases ((L.binaryLayout_def vars).mp hb).2.2 u.1 u.2 with h0 | h1'
    · simp [h0]
    · exact absurd (mem_activeDriveSet.mpr ⟨u.2, h1'⟩) h2

private lemma oneWayExitRHS_cast {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    (hb : L.BinaryLayout vars) (u : L.validDrive) :
    (L.oneWayExitRHS vars u : ℝ) =
      if u.1 = L.exit then -((∑ v ∈ L.validDrive, vars.y v) - 1) else vars.y u.1 := by
  have hsum_y := L.sum_validDrive_eq_card_active hb
  rw [oneWayExitRHS_def]
  split_ifs with h1 h2
  · rw [Int.cast_sub, Int.cast_one, Int.cast_natCast, hsum_y]; ring
  · simp [(mem_activeDriveSet.mp h2).2]
  · rcases ((L.binaryLayout_def vars).mp hb).2.2 u.1 u.2 with h0 | h1'
    · simp [h0]
    · exact absurd (mem_activeDriveSet.mpr ⟨u.2, h1'⟩) h2

/-- Exact equivalence between entry-flow `(6)–(7), (15), (22)` and `oneWayFlowDirPolyhedron`
membership when `vars` and `z` are binary and `L.entrance ∈ D`. -/
theorem oneWayFlowDir_iff_mem_polyhedron {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {f : FlowAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℤ}
    (hent : L.entrance ∈ L.validDrive) (hb : L.BinaryLayout vars) (hbz : L.BinaryDirection z) :
    (L.TwoWayFlowOrigin vars f ∧ L.TwoWayFlowDest vars f ∧ L.FlowNonneg f ∧
        L.OneWayFlowDirectionBounds f z (M : ℝ)) ↔
      L.arcVecOfFlow f ∈ L.oneWayFlowDirPolyhedron vars z M := by
  constructor
  · rintro ⟨horig, hdest, _, hfz⟩
    rw [twoWayFlowOrigin_def] at horig
    rw [twoWayFlowDest_def] at hdest
    rw [L.oneWayFlowDirectionBounds_def f z (M : ℝ)] at hfz
    rw [oneWayFlowDirPolyhedron_def]
    refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
    · dsimp only; rw [oneWayDirLoVec_cast hbz, arcVecOfFlow_def]; exact (hfz e.1 e.2).1
    · dsimp only; rw [oneWayDirHiVec_cast M hbz, arcVecOfFlow_def]; exact (hfz e.1 e.2).2
    · dsimp only
      rw [mulVec_twoWayFlowMatrix_arcVecOfFlow, twoWayFlowRHS_cast hb]
      split_ifs with hu
      · exact le_of_eq hdest.symm
      · exact le_of_eq (horig u.1 (Finset.mem_sdiff.mpr ⟨u.2, by simpa using hu⟩)).symm
    · dsimp only
      rw [mulVec_twoWayFlowMatrix_arcVecOfFlow, twoWayFlowRHS_cast hb]
      split_ifs with hu
      · exact le_of_eq hdest
      · exact le_of_eq (horig u.1 (Finset.mem_sdiff.mpr ⟨u.2, by simpa using hu⟩))
  · intro hmem
    rw [oneWayFlowDirPolyhedron_def] at hmem
    obtain ⟨hlo, hhi, hle, hge⟩ := hmem
    have hfz : ∀ e ∈ L.gridArcs, z.dir e ≤ f.flow e ∧ f.flow e ≤ (M : ℝ) * z.dir e :=
      fun e he ↦
        ⟨by simpa [oneWayDirLoVec_cast hbz ⟨e, he⟩, arcVecOfFlow_def] using hlo ⟨e, he⟩,
         by simpa [oneWayDirHiVec_cast M hbz ⟨e, he⟩, arcVecOfFlow_def] using hhi ⟨e, he⟩⟩
    have hnn : ∀ e ∈ L.gridArcs, 0 ≤ f.flow e :=
      fun e he ↦ (hbz.bounds he).1.trans (hfz e he).1
    rw [twoWayFlowOrigin_def, twoWayFlowDest_def, flowNonneg_def,
      L.oneWayFlowDirectionBounds_def f z (M : ℝ)]
    refine ⟨fun u hu ↦ ?_, ?_, hnn, hfz⟩
    · have hu_mem : u ∈ L.validDrive := (Finset.mem_sdiff.mp hu).1
      have hu_ne : u ≠ L.entrance := fun h ↦
        (Finset.mem_sdiff.mp hu).2 (Finset.mem_singleton.mpr h)
      have heq := le_antisymm (hge ⟨u, hu_mem⟩) (hle ⟨u, hu_mem⟩)
      dsimp only at heq
      rwa [mulVec_twoWayFlowMatrix_arcVecOfFlow, twoWayFlowRHS_cast hb,
        ite_eq_right hu_ne, ite_eq_right hu_ne] at heq
    · have heq := le_antisymm (hge ⟨L.entrance, hent⟩) (hle ⟨L.entrance, hent⟩)
      dsimp only at heq
      rwa [mulVec_twoWayFlowMatrix_arcVecOfFlow, twoWayFlowRHS_cast hb,
        ite_eq_left rfl, ite_eq_left rfl] at heq

/-- Exact equivalence between exit-flow `(16)–(17), (20), (23)` and `oneWayExitDirPolyhedron`
membership when `vars` and `z` are binary and `L.exit ∈ D`. -/
theorem oneWayExitDir_iff_mem_polyhedron {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {g : FlowAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℤ}
    (hexit : L.exit ∈ L.validDrive) (hb : L.BinaryLayout vars) (hbz : L.BinaryDirection z) :
    (L.OneWayExitDest vars g ∧ L.OneWayExitOrigin vars g ∧ L.FlowNonneg g ∧
        L.OneWayExitDirectionBounds g z (M : ℝ)) ↔
      L.arcVecOfFlow g ∈ L.oneWayExitDirPolyhedron vars z M := by
  constructor
  · rintro ⟨hdest, horig, _, hgz⟩
    rw [oneWayExitDest_def] at hdest
    rw [oneWayExitOrigin_def] at horig
    rw [L.oneWayExitDirectionBounds_def g z (M : ℝ)] at hgz
    rw [oneWayExitDirPolyhedron_def]
    refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
    · dsimp only; rw [oneWayDirLoVec_cast hbz, arcVecOfFlow_def]; exact (hgz e.1 e.2).1
    · dsimp only; rw [oneWayDirHiVec_cast M hbz, arcVecOfFlow_def]; exact (hgz e.1 e.2).2
    · dsimp only
      rw [mulVec_oneWayExitMatrix_arcVecOfFlow, oneWayExitRHS_cast hb]
      split_ifs with hu
      · exact le_of_eq (congrArg Neg.neg hdest).symm
      · exact le_of_eq (horig u.1 (Finset.mem_sdiff.mpr ⟨u.2, by simpa using hu⟩)).symm
    · dsimp only
      rw [mulVec_oneWayExitMatrix_arcVecOfFlow, oneWayExitRHS_cast hb]
      split_ifs with hu
      · exact le_of_eq (congrArg Neg.neg hdest)
      · exact le_of_eq (horig u.1 (Finset.mem_sdiff.mpr ⟨u.2, by simpa using hu⟩))
  · intro hmem
    rw [oneWayExitDirPolyhedron_def] at hmem
    obtain ⟨hlo, hhi, hle, hge⟩ := hmem
    have hgz : ∀ e ∈ L.gridArcs, z.dir e ≤ g.flow e ∧ g.flow e ≤ (M : ℝ) * z.dir e :=
      fun e he ↦
        ⟨by simpa [oneWayDirLoVec_cast hbz ⟨e, he⟩, arcVecOfFlow_def] using hlo ⟨e, he⟩,
         by simpa [oneWayDirHiVec_cast M hbz ⟨e, he⟩, arcVecOfFlow_def] using hhi ⟨e, he⟩⟩
    have hnn : ∀ e ∈ L.gridArcs, 0 ≤ g.flow e :=
      fun e he ↦ (hbz.bounds he).1.trans (hgz e he).1
    rw [oneWayExitDest_def, oneWayExitOrigin_def, flowNonneg_def,
      L.oneWayExitDirectionBounds_def g z (M : ℝ)]
    refine ⟨?_, fun u hu ↦ ?_, hnn, hgz⟩
    · have heq := le_antisymm (hge ⟨L.exit, hexit⟩) (hle ⟨L.exit, hexit⟩)
      dsimp only at heq
      rw [mulVec_oneWayExitMatrix_arcVecOfFlow, oneWayExitRHS_cast hb,
        ite_eq_left rfl, ite_eq_left rfl] at heq
      exact neg_inj.mp heq
    · have hu_mem : u ∈ L.validDrive := (Finset.mem_sdiff.mp hu).1
      have hu_ne : u ≠ L.exit := fun h ↦
        (Finset.mem_sdiff.mp hu).2 (Finset.mem_singleton.mpr h)
      have heq := le_antisymm (hge ⟨u, hu_mem⟩) (hle ⟨u, hu_mem⟩)
      dsimp only at heq
      rwa [mulVec_oneWayExitMatrix_arcVecOfFlow, oneWayExitRHS_cast hb,
        ite_eq_right hu_ne, ite_eq_right hu_ne] at heq

/-- Hoffman–Kruskal extreme-point integrality for the fixed-`(x, y, z)` entry-flow polyhedron. -/
theorem extremePoints_oneWayFlowDirPolyhedron_subset_intPoints (vars : LayoutAssignment μ ν)
    (z : DirectionAssignment μ ν) (M : ℤ) :
    Set.extremePoints ℝ (L.oneWayFlowDirPolyhedron vars z M) ⊆ intPoints L.gridArcs := by
  rw [oneWayFlowDirPolyhedron_def]
  exact L.twoWayFlowMatrix_isTotallyUnimodular.extremePoints_box_inter_subset_intPoints
    (L.oneWayDirLoVec z) (L.oneWayDirHiVec z M) (L.twoWayFlowRHS vars) (L.twoWayFlowRHS vars)

/-- The fixed-`(x, y, z)` entry-flow polyhedron coincides with its integer hull. -/
theorem integerHull_oneWayFlowDirPolyhedron_eq (vars : LayoutAssignment μ ν)
    (z : DirectionAssignment μ ν) (M : ℤ) :
    integerHull (L.oneWayFlowDirPolyhedron vars z M) = L.oneWayFlowDirPolyhedron vars z M := by
  rw [oneWayFlowDirPolyhedron_def]
  exact L.twoWayFlowMatrix_isTotallyUnimodular.integerHull_box_inter_eq
    (L.oneWayDirLoVec z) (L.oneWayDirHiVec z M) (L.twoWayFlowRHS vars) (L.twoWayFlowRHS vars)

/-- Hoffman–Kruskal extreme-point integrality for the fixed-`(x, y, z)` exit-flow polyhedron. -/
theorem extremePoints_oneWayExitDirPolyhedron_subset_intPoints (vars : LayoutAssignment μ ν)
    (z : DirectionAssignment μ ν) (M : ℤ) :
    Set.extremePoints ℝ (L.oneWayExitDirPolyhedron vars z M) ⊆ intPoints L.gridArcs := by
  rw [oneWayExitDirPolyhedron_def]
  exact L.oneWayExitMatrix_isTotallyUnimodular.extremePoints_box_inter_subset_intPoints
    (L.oneWayDirLoVec z) (L.oneWayDirHiVec z M) (L.oneWayExitRHS vars) (L.oneWayExitRHS vars)

/-- The fixed-`(x, y, z)` exit-flow polyhedron coincides with its integer hull. -/
theorem integerHull_oneWayExitDirPolyhedron_eq (vars : LayoutAssignment μ ν)
    (z : DirectionAssignment μ ν) (M : ℤ) :
    integerHull (L.oneWayExitDirPolyhedron vars z M) = L.oneWayExitDirPolyhedron vars z M := by
  rw [oneWayExitDirPolyhedron_def]
  exact L.oneWayExitMatrix_isTotallyUnimodular.integerHull_box_inter_eq
    (L.oneWayDirLoVec z) (L.oneWayDirHiVec z M) (L.oneWayExitRHS vars) (L.oneWayExitRHS vars)

private lemma exists_int_mem_of_integerHull_eq {L : GridLot μ ν} {P : Set (L.gridArcs → ℝ)}
    (hhull : integerHull P = P) (hne : P.Nonempty) : (P ∩ intPoints L.gridArcs).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  rw [integerHull_def, hemp, convexHull_empty] at hhull
  exact Set.not_nonempty_empty (hhull ▸ hne)

private lemma forall_int_flowOfArcVec {x : L.gridArcs → ℝ} (hx : x ∈ intPoints L.gridArcs)
    (e : (Fin μ × Fin ν) × Fin μ × Fin ν) : ∃ n : ℤ, (L.flowOfArcVec x).flow e = n := by
  by_cases he : e ∈ L.gridArcs
  · obtain ⟨n, hn⟩ := (mem_intPoints_iff.mp hx) ⟨e, he⟩
    exact ⟨n, by rw [flowOfArcVec_apply_mem he, hn]⟩
  · exact ⟨0, by rw [flowOfArcVec_apply_notMem he, Int.cast_zero]⟩

/-- Whenever a continuous `(f, g)` satisfies one-way connectivity for fixed binary `(vars, z)` and
integer `M`, there exist integral `(fℤ, gℤ)` satisfying the same constraints. -/
theorem exists_integral_oneWayConnectivity_of_exists {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℤ}
    (hent : L.entrance ∈ L.validDrive) (hexit : L.exit ∈ L.validDrive)
    (hb : L.BinaryLayout vars) (hbz : L.BinaryDirection z)
    (hex : ∃ f g : FlowAssignment μ ν, L.OneWayConnectivity vars f g z (M : ℝ)) :
    ∃ f g : FlowAssignment μ ν,
      (∀ e, ∃ n : ℤ, f.flow e = n) ∧ (∀ e, ∃ n : ℤ, g.flow e = n) ∧
        L.OneWayConnectivity vars f g z (M : ℝ) := by
  classical
  obtain ⟨f₀, g₀, hconn₀⟩ := hex
  rw [L.oneWayConnectivity_def vars f₀ g₀ z (M : ℝ)] at hconn₀
  rcases hconn₀ with
    ⟨hf_orig, hf_dest, hf_nn, hg_dest, hg_orig, hg_nn, hfz, hgz, hzt, hzh, hanti, -⟩
  obtain ⟨xf, hxfP, hxfZ⟩ := exists_int_mem_of_integerHull_eq
    (L.integerHull_oneWayFlowDirPolyhedron_eq vars z M)
    ⟨L.arcVecOfFlow f₀,
      (oneWayFlowDir_iff_mem_polyhedron hent hb hbz).mp ⟨hf_orig, hf_dest, hf_nn, hfz⟩⟩
  obtain ⟨xg, hxgP, hxgZ⟩ := exists_int_mem_of_integerHull_eq
    (L.integerHull_oneWayExitDirPolyhedron_eq vars z M)
    ⟨L.arcVecOfFlow g₀,
      (oneWayExitDir_iff_mem_polyhedron hexit hb hbz).mp ⟨hg_dest, hg_orig, hg_nn, hgz⟩⟩
  rw [← L.arcVecOfFlow_flowOfArcVec xf, ← oneWayFlowDir_iff_mem_polyhedron hent hb hbz] at hxfP
  rw [← L.arcVecOfFlow_flowOfArcVec xg, ← oneWayExitDir_iff_mem_polyhedron hexit hb hbz] at hxgP
  exact ⟨L.flowOfArcVec xf, L.flowOfArcVec xg, forall_int_flowOfArcVec L hxfZ,
    forall_int_flowOfArcVec L hxgZ,
    (L.oneWayConnectivity_def vars (L.flowOfArcVec xf) (L.flowOfArcVec xg) z (M : ℝ)).mpr
      ⟨hxfP.1, hxfP.2.1, hxfP.2.2.1, hxgP.1, hxgP.2.1, hxgP.2.2.1,
        hxfP.2.2.2, hxgP.2.2.2, hzt, hzh, hanti, hbz⟩⟩

/-- Lower-bound `TauCeti.Assignment` encoding direction indicator `z.dir (u, v)`. -/
@[expose] def oneWayDirLoAssign (z : DirectionAssignment μ ν) :
    TauCeti.Assignment L.driveDigraph.AdjHom ℝ :=
  fun u v _ ↦ z.dir (u, v)

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.oneWayDirLoAssign`. -/
lemma oneWayDirLoAssign_def (z : DirectionAssignment μ ν) {u v : Fin μ × Fin ν}
    (e : L.driveDigraph.AdjHom u v) : L.oneWayDirLoAssign z e = z.dir (u, v) := rfl

/-- Upper-bound `TauCeti.Assignment` for entry flow `f`: `0` out of `L.entrance` and
`M * z.dir (u, v)` elsewhere. -/
@[expose] def oneWayFlowHiAssign (z : DirectionAssignment μ ν) (M : ℝ) :
    TauCeti.Assignment L.driveDigraph.AdjHom ℝ :=
  fun u v _ ↦ if u = L.entrance then 0 else M * z.dir (u, v)

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.oneWayFlowHiAssign`. -/
lemma oneWayFlowHiAssign_def (z : DirectionAssignment μ ν) (M : ℝ) {u v : Fin μ × Fin ν}
    (e : L.driveDigraph.AdjHom u v) :
    L.oneWayFlowHiAssign z M e = if u = L.entrance then 0 else M * z.dir (u, v) := rfl

/-- Upper-bound `TauCeti.Assignment` for exit flow `g`: `0` into `L.exit` and `M * z.dir (u, v)`
elsewhere. -/
@[expose] def oneWayExitHiAssign (z : DirectionAssignment μ ν) (M : ℝ) :
    TauCeti.Assignment L.driveDigraph.AdjHom ℝ :=
  fun u v _ ↦ if v = L.exit then 0 else M * z.dir (u, v)

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.oneWayExitHiAssign`. -/
lemma oneWayExitHiAssign_def (z : DirectionAssignment μ ν) (M : ℝ) {u v : Fin μ × Fin ν}
    (e : L.driveDigraph.AdjHom u v) :
    L.oneWayExitHiAssign z M e = if v = L.exit then 0 else M * z.dir (u, v) := rfl

/-- Prescribed `excessAt` target `b_f` for one-way entry flow `(6)–(7)`. -/
noncomputable def oneWayFlowSupply (vars : LayoutAssignment μ ν) (u : Fin μ × Fin ν) : ℝ :=
  if u = L.entrance then ((L.activeDriveSet vars).card : ℝ) - 1
  else if u ∈ L.activeDriveSet vars then -1 else 0

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.oneWayFlowSupply`. -/
lemma oneWayFlowSupply_def (vars : LayoutAssignment μ ν) (u : Fin μ × Fin ν) :
    L.oneWayFlowSupply vars u =
      if u = L.entrance then ((L.activeDriveSet vars).card : ℝ) - 1
      else if u ∈ L.activeDriveSet vars then -1 else 0 := by
  unfold oneWayFlowSupply; rfl

/-- Prescribed `excessAt` target `b_g` for one-way exit flow `(16)–(17)`. -/
noncomputable def oneWayExitSupply (vars : LayoutAssignment μ ν) (u : Fin μ × Fin ν) : ℝ :=
  if u = L.exit then -(((L.activeDriveSet vars).card : ℝ) - 1)
  else if u ∈ L.activeDriveSet vars then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.oneWayExitSupply`. -/
lemma oneWayExitSupply_def (vars : LayoutAssignment μ ν) (u : Fin μ × Fin ν) :
    L.oneWayExitSupply vars u =
      if u = L.exit then -(((L.activeDriveSet vars).card : ℝ) - 1)
      else if u ∈ L.activeDriveSet vars then 1 else 0 := by
  unfold oneWayExitSupply; rfl

private lemma sum_supply_eq_zero {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {root : Fin μ × Fin ν} (hroot : root ∈ L.activeDriveSet vars) (c : ℝ) :
    ∑ u : Fin μ × Fin ν, (if u = root then c * (((L.activeDriveSet vars).card : ℝ) - 1)
      else if u ∈ L.activeDriveSet vars then -c else 0) = 0 := by
  let f : Fin μ × Fin ν → ℝ := fun u ↦
    if u = root then c * (((L.activeDriveSet vars).card : ℝ) - 1)
    else if u ∈ L.activeDriveSet vars then -c else 0
  have hsplit : ∑ u : Fin μ × Fin ν, f u = ∑ u ∈ L.activeDriveSet vars, f u := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
    have hne : u ≠ root := fun h ↦ hu (h ▸ hroot)
    dsimp [f]; rw [ite_eq_right hne, ite_eq_right hu]
  rw [hsplit]
  have herase := Finset.add_sum_erase (L.activeDriveSet vars) f hroot
  have hhead : f root = c * (((L.activeDriveSet vars).card : ℝ) - 1) := by simp [f]
  have htail : ∑ u ∈ (L.activeDriveSet vars).erase root, f u =
      -c * (((L.activeDriveSet vars).card : ℝ) - 1) := by
    have hconst : ∀ u ∈ (L.activeDriveSet vars).erase root, f u = -c := by
      intro u hu
      obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hu
      dsimp [f]; rw [ite_eq_right h1, ite_eq_left h2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem hroot]
    have hpos : 1 ≤ (L.activeDriveSet vars).card := Finset.card_pos.mpr ⟨root, hroot⟩
    rw [Nat.cast_sub hpos, Nat.cast_one]; ring
  linarith

private lemma zero_inOut_of_not_validDrive {L : GridLot μ ν} (f : FlowAssignment μ ν)
    {u : Fin μ × Fin ν} (huD : u ∉ L.validDrive) :
    ∑ v ∈ L.driveInAdjSet u, f.flow (v, u) = 0 ∧ ∑ v ∈ L.driveAdjSet u, f.flow (u, v) = 0 :=
  ⟨Finset.sum_eq_zero fun _ hv ↦
      False.elim (huD (driveDigraph_adj.mp (mem_driveInAdjSet.mp hv)).2.1),
   Finset.sum_eq_zero fun _ hv ↦
      False.elim (huD (driveDigraph_adj.mp (mem_driveAdjSet.mp hv)).1)⟩

/-- Exact Hoffman cut condition characterizing existence of one-way entry flow `f` satisfying
`(6)–(7), (15), (22)` for fixed `(vars, z)` and real capacity `M ≥ 1`:
all outgoing `z`-arcs from `L.entrance` vanish and every vertex cut `S` satisfies Hoffman's
cut inequality. -/
theorem oneWayFlow_exists_iff_forall_cut {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {z : DirectionAssignment μ ν} {M : ℝ} (hent : L.entrance ∈ L.validDrive)
    (hb : L.BinaryLayout vars) (hfix : L.FixedOneWayDrive vars) (hbz : L.BinaryDirection z)
    (hM : 1 ≤ M) :
    (∃ f : FlowAssignment μ ν, L.TwoWayFlowOrigin vars f ∧ L.TwoWayFlowDest vars f ∧
        L.FlowNonneg f ∧ L.OneWayFlowDirectionBounds f z M) ↔
      (∀ v ∈ L.driveAdjSet L.entrance, z.dir (L.entrance, v) = 0) ∧
        ∀ S : Finset (Fin μ × Fin ν),
          (∑ u ∈ S, L.oneWayFlowSupply vars u) +
              TauCeti.arrowSum (L.oneWayDirLoAssign z) S Sᶜ ≤
            TauCeti.arrowSum (L.oneWayFlowHiAssign z M) Sᶜ S := by
  classical
  have hy_ent : vars.y L.entrance = 1 := (L.fixedOneWayDrive_def vars).mp hfix L.entrance
    (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
  have hent_act : L.entrance ∈ L.activeDriveSet vars := mem_activeDriveSet.mpr ⟨hent, hy_ent⟩
  have hsum_y := L.sum_validDrive_eq_card_active hb
  have hbalance : ∑ u : Fin μ × Fin ν, L.oneWayFlowSupply vars u = 0 := by
    simpa [oneWayFlowSupply_def] using sum_supply_eq_zero hent_act 1
  have hfix2 : L.FixedTwoWayDrive vars := (L.fixedTwoWayDrive_def vars).mpr fun a ha ↦ by
    apply (L.fixedOneWayDrive_def vars).mp hfix a
    rcases Finset.mem_union.mp ha with hQ | hE
    · exact Finset.mem_union_left _ hQ
    · exact Finset.mem_union_right _
        (Finset.mem_insert_self _ _ |> fun h ↦ (Finset.mem_singleton.mp hE).symm ▸ h)
  constructor
  · rintro ⟨f, horig, hdest, hnn, hfz⟩
    have hf0 := outflow_entrance_eq_zero hent hfix2 horig hdest hnn
    rw [twoWayFlowOrigin_def] at horig
    rw [twoWayFlowDest_def] at hdest
    rw [flowNonneg_def] at hnn
    rw [L.oneWayFlowDirectionBounds_def f z M] at hfz
    have hz0 : ∀ v ∈ L.driveAdjSet L.entrance, z.dir (L.entrance, v) = 0 := fun v hv ↦ by
      have he : (L.entrance, v) ∈ L.gridArcs := mem_gridArcs.mpr (mem_driveAdjSet.mp hv)
      linarith [(hbz.bounds he).1, (hfz (L.entrance, v) he).1, hf0 v hv]
    let gf : TauCeti.ExcessFlow (L.oneWayDirLoAssign z) (L.oneWayFlowHiAssign z M)
        (L.oneWayFlowSupply vars) := by
      refine ⟨L.toGridAssignment f, ⟨fun u v e ↦ (hfz (u, v) (mem_gridArcs.mpr e.down)).1,
        fun u v e ↦ ?_⟩, funext fun u ↦ ?_⟩
      · rw [oneWayFlowHiAssign_def, toGridAssignment_def]
        split_ifs with hu
        · subst hu; exact le_of_eq (hf0 v (mem_driveAdjSet.mpr e.down))
        · exact (hfz (u, v) (mem_gridArcs.mpr e.down)).2
      · rw [excessAt_toGridAssignment, oneWayFlowSupply_def]
        split_ifs with hu1 hu2
        · subst hu1; rw [Finset.sum_eq_zero hf0, sub_zero, hdest, hsum_y]
        · have huD := (mem_activeDriveSet.mp hu2).1
          have hbal := horig u (Finset.mem_sdiff.mpr ⟨huD, fun h ↦ hu1 (Finset.mem_singleton.mp h)⟩)
          linarith [(mem_activeDriveSet.mp hu2).2]
        · by_cases huD : u ∈ L.validDrive
          · have hbal := horig u (Finset.mem_sdiff.mpr
              ⟨huD, fun h ↦ hu1 (Finset.mem_singleton.mp h)⟩)
            rcases ((L.binaryLayout_def vars).mp hb).2.2 u huD with h0 | h1
            · linarith
            · exact absurd (mem_activeDriveSet.mpr ⟨huD, h1⟩) hu2
          · obtain ⟨hin0, hout0⟩ := zero_inOut_of_not_validDrive f huD
            rw [hin0, hout0, sub_zero]
    exact ⟨hz0, fun S ↦ gf.sum_add_arrowSum_le S⟩
  · rintro ⟨hz0, hcut⟩
    have hlo : L.oneWayDirLoAssign z ≤ L.oneWayFlowHiAssign z M := by
      intro u v e
      rw [oneWayDirLoAssign_def, oneWayFlowHiAssign_def]
      split_ifs with hu
      · subst hu; exact le_of_eq (hz0 v (mem_driveAdjSet.mpr e.down))
      · calc z.dir (u, v) = 1 * z.dir (u, v) := (one_mul _).symm
          _ ≤ M * z.dir (u, v) :=
            mul_le_mul_of_nonneg_right hM (hbz.bounds (mem_gridArcs.mpr e.down)).1
    obtain ⟨gf⟩ := (TauCeti.ExcessFlow.nonempty_iff hlo).mpr ⟨hbalance, hcut⟩
    let f : FlowAssignment μ ν :=
      { flow := fun e ↦ if h : L.driveDigraph.Adj e.1 e.2 then gf.val ⟨h⟩ else 0 }
    have hgrid_eq : L.toGridAssignment f = gf.val := by
      funext a c e; rw [toGridAssignment_def]; dsimp [f]; rw [dite_eq_left e.down]
    have hfz : ∀ e ∈ L.gridArcs, z.dir e ≤ f.flow e ∧ f.flow e ≤ M * z.dir e := by
      rintro ⟨u, v⟩ huv
      have hadj := mem_gridArcs.mp huv
      have hf_eq : f.flow (u, v) = gf.val ⟨hadj⟩ := by dsimp [f]; rw [dite_eq_left hadj]
      have hhi_e := gf.mem_Icc.2 _ _ ⟨hadj⟩
      rw [oneWayFlowHiAssign_def] at hhi_e
      refine ⟨by simpa [hf_eq, oneWayDirLoAssign_def] using gf.mem_Icc.1 _ _ ⟨hadj⟩, ?_⟩
      rw [hf_eq]; split_ifs at hhi_e with hu
      · subst hu; simpa [hz0 v (mem_driveAdjSet.mpr hadj)] using hhi_e
      · exact hhi_e
    have hnn : ∀ e ∈ L.gridArcs, 0 ≤ f.flow e :=
      fun e he ↦ (hbz.bounds he).1.trans (hfz e he).1
    refine ⟨f, (twoWayFlowOrigin_def L vars f).mpr fun u hu ↦ ?_,
      (twoWayFlowDest_def L vars f).mpr ?_, (flowNonneg_def L f).mpr hnn,
      (L.oneWayFlowDirectionBounds_def f z M).mpr hfz⟩
    · have huD := (Finset.mem_sdiff.mp hu).1
      have hu_ne : u ≠ L.entrance := fun h ↦
        (Finset.mem_sdiff.mp hu).2 (Finset.mem_singleton.mpr h)
      have hex_eq := gf.excessAt_eq u
      rw [← hgrid_eq, excessAt_toGridAssignment, oneWayFlowSupply_def, ite_eq_right hu_ne] at hex_eq
      by_cases hu_act : u ∈ L.activeDriveSet vars
      · rw [ite_eq_left hu_act] at hex_eq; rw [(mem_activeDriveSet.mp hu_act).2]; linarith
      · rw [ite_eq_right hu_act] at hex_eq
        rcases ((L.binaryLayout_def vars).mp hb).2.2 u huD with h0 | h1
        · rw [h0]; linarith
        · exact absurd (mem_activeDriveSet.mpr ⟨huD, h1⟩) hu_act
    · have hex_eq := gf.excessAt_eq L.entrance
      rw [← hgrid_eq, excessAt_toGridAssignment, oneWayFlowSupply_def, ite_eq_left rfl] at hex_eq
      have hout0 : ∑ v ∈ L.driveAdjSet L.entrance, f.flow (L.entrance, v) = 0 := by
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        have he : (L.entrance, v) ∈ L.gridArcs := mem_gridArcs.mpr (mem_driveAdjSet.mp hv)
        have h2 := (hfz (L.entrance, v) he).2
        rw [hz0 v hv, mul_zero] at h2
        linarith [hnn (L.entrance, v) he]
      linarith

/-- Exact Hoffman cut condition characterizing existence of one-way exit flow `g` satisfying
`(16)–(17), (20), (23)` for fixed `(vars, z)` and real capacity `M ≥ 1`:
all incoming `z`-arcs to `L.exit` vanish and every vertex cut `S` satisfies Hoffman's cut
inequality. -/
theorem oneWayExit_exists_iff_forall_cut {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {z : DirectionAssignment μ ν} {M : ℝ} (hexit : L.exit ∈ L.validDrive)
    (hb : L.BinaryLayout vars) (hfix : L.FixedOneWayDrive vars) (hbz : L.BinaryDirection z)
    (hM : 1 ≤ M) :
    (∃ g : FlowAssignment μ ν, L.OneWayExitDest vars g ∧ L.OneWayExitOrigin vars g ∧
        L.FlowNonneg g ∧ L.OneWayExitDirectionBounds g z M) ↔
      (∀ u ∈ L.driveInAdjSet L.exit, z.dir (u, L.exit) = 0) ∧
        ∀ S : Finset (Fin μ × Fin ν),
          (∑ u ∈ S, L.oneWayExitSupply vars u) +
              TauCeti.arrowSum (L.oneWayDirLoAssign z) S Sᶜ ≤
            TauCeti.arrowSum (L.oneWayExitHiAssign z M) Sᶜ S := by
  classical
  have hy_exit : vars.y L.exit = 1 := (L.fixedOneWayDrive_def vars).mp hfix L.exit
    (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hexit_act : L.exit ∈ L.activeDriveSet vars := mem_activeDriveSet.mpr ⟨hexit, hy_exit⟩
  have hsum_y := L.sum_validDrive_eq_card_active hb
  have hbalance : ∑ u : Fin μ × Fin ν, L.oneWayExitSupply vars u = 0 := by
    simpa [oneWayExitSupply_def] using sum_supply_eq_zero hexit_act (-1)
  constructor
  · rintro ⟨g, hdest, horig, hnn, hgz⟩
    have hg0 := inflow_exit_eq_zero hexit hfix horig hdest hnn
    rw [oneWayExitDest_def] at hdest
    rw [oneWayExitOrigin_def] at horig
    rw [flowNonneg_def] at hnn
    rw [L.oneWayExitDirectionBounds_def g z M] at hgz
    have hz0 : ∀ u ∈ L.driveInAdjSet L.exit, z.dir (u, L.exit) = 0 := fun u hu ↦ by
      have he : (u, L.exit) ∈ L.gridArcs := mem_gridArcs.mpr (mem_driveInAdjSet.mp hu)
      linarith [(hbz.bounds he).1, (hgz (u, L.exit) he).1, hg0 u hu]
    let gg : TauCeti.ExcessFlow (L.oneWayDirLoAssign z) (L.oneWayExitHiAssign z M)
        (L.oneWayExitSupply vars) := by
      refine ⟨L.toGridAssignment g, ⟨fun u v e ↦ (hgz (u, v) (mem_gridArcs.mpr e.down)).1,
        fun u v e ↦ ?_⟩, funext fun u ↦ ?_⟩
      · rw [oneWayExitHiAssign_def, toGridAssignment_def]
        split_ifs with hv
        · subst hv; exact le_of_eq (hg0 u (mem_driveInAdjSet.mpr e.down))
        · exact (hgz (u, v) (mem_gridArcs.mpr e.down)).2
      · rw [excessAt_toGridAssignment, oneWayExitSupply_def]
        split_ifs with hu1 hu2
        · subst hu1; rw [Finset.sum_eq_zero hg0, zero_sub, hdest, hsum_y]
        · have huD := (mem_activeDriveSet.mp hu2).1
          have hbal := horig u (Finset.mem_sdiff.mpr ⟨huD, fun h ↦ hu1 (Finset.mem_singleton.mp h)⟩)
          linarith [(mem_activeDriveSet.mp hu2).2]
        · by_cases huD : u ∈ L.validDrive
          · have hbal := horig u (Finset.mem_sdiff.mpr
              ⟨huD, fun h ↦ hu1 (Finset.mem_singleton.mp h)⟩)
            rcases ((L.binaryLayout_def vars).mp hb).2.2 u huD with h0 | h1
            · linarith
            · exact absurd (mem_activeDriveSet.mpr ⟨huD, h1⟩) hu2
          · obtain ⟨hin0, hout0⟩ := zero_inOut_of_not_validDrive g huD
            rw [hin0, hout0, sub_zero]
    exact ⟨hz0, fun S ↦ gg.sum_add_arrowSum_le S⟩
  · rintro ⟨hz0, hcut⟩
    have hlo : L.oneWayDirLoAssign z ≤ L.oneWayExitHiAssign z M := by
      intro u v e
      rw [oneWayDirLoAssign_def, oneWayExitHiAssign_def]
      split_ifs with hv
      · subst hv; exact le_of_eq (hz0 u (mem_driveInAdjSet.mpr e.down))
      · calc z.dir (u, v) = 1 * z.dir (u, v) := (one_mul _).symm
          _ ≤ M * z.dir (u, v) :=
            mul_le_mul_of_nonneg_right hM (hbz.bounds (mem_gridArcs.mpr e.down)).1
    obtain ⟨gg⟩ := (TauCeti.ExcessFlow.nonempty_iff hlo).mpr ⟨hbalance, hcut⟩
    let g : FlowAssignment μ ν :=
      { flow := fun e ↦ if h : L.driveDigraph.Adj e.1 e.2 then gg.val ⟨h⟩ else 0 }
    have hgrid_eq : L.toGridAssignment g = gg.val := by
      funext a c e; rw [toGridAssignment_def]; dsimp [g]; rw [dite_eq_left e.down]
    have hgz : ∀ e ∈ L.gridArcs, z.dir e ≤ g.flow e ∧ g.flow e ≤ M * z.dir e := by
      rintro ⟨u, v⟩ huv
      have hadj := mem_gridArcs.mp huv
      have hg_eq : g.flow (u, v) = gg.val ⟨hadj⟩ := by dsimp [g]; rw [dite_eq_left hadj]
      have hhi_e := gg.mem_Icc.2 _ _ ⟨hadj⟩
      rw [oneWayExitHiAssign_def] at hhi_e
      refine ⟨by simpa [hg_eq, oneWayDirLoAssign_def] using gg.mem_Icc.1 _ _ ⟨hadj⟩, ?_⟩
      rw [hg_eq]; split_ifs at hhi_e with hv
      · subst hv; simpa [hz0 u (mem_driveInAdjSet.mpr hadj)] using hhi_e
      · exact hhi_e
    have hnn : ∀ e ∈ L.gridArcs, 0 ≤ g.flow e :=
      fun e he ↦ (hbz.bounds he).1.trans (hgz e he).1
    refine ⟨g, (oneWayExitDest_def L vars g).mpr ?_,
      (oneWayExitOrigin_def L vars g).mpr fun u hu ↦ ?_,
      (flowNonneg_def L g).mpr hnn, (L.oneWayExitDirectionBounds_def g z M).mpr hgz⟩
    · have hex_eq := gg.excessAt_eq L.exit
      rw [← hgrid_eq, excessAt_toGridAssignment, oneWayExitSupply_def, ite_eq_left rfl] at hex_eq
      have hin0 : ∑ u ∈ L.driveInAdjSet L.exit, g.flow (u, L.exit) = 0 := by
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        have he : (u, L.exit) ∈ L.gridArcs := mem_gridArcs.mpr (mem_driveInAdjSet.mp hu)
        have h2 := (hgz (u, L.exit) he).2
        rw [hz0 u hu, mul_zero] at h2
        linarith [hnn (u, L.exit) he]
      linarith
    · have huD := (Finset.mem_sdiff.mp hu).1
      have hu_ne : u ≠ L.exit := fun h ↦
        (Finset.mem_sdiff.mp hu).2 (Finset.mem_singleton.mpr h)
      have hex_eq := gg.excessAt_eq u
      rw [← hgrid_eq, excessAt_toGridAssignment, oneWayExitSupply_def, ite_eq_right hu_ne] at hex_eq
      by_cases hu_act : u ∈ L.activeDriveSet vars
      · rw [ite_eq_left hu_act] at hex_eq; rw [(mem_activeDriveSet.mp hu_act).2]; linarith
      · rw [ite_eq_right hu_act] at hex_eq
        rcases ((L.binaryLayout_def vars).mp hb).2.2 u huD with h0 | h1
        · rw [h0]; linarith
        · exact absurd (mem_activeDriveSet.mpr ⟨huD, h1⟩) hu_act

/-- Combined Hoffman cut characterization for `OneWayConnectivity` with fixed binary `(vars, z)`
and real bound `M ≥ 1`. -/
theorem oneWayConnectivity_exists_iff_forall_cut {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {z : DirectionAssignment μ ν} {M : ℝ} (hent : L.entrance ∈ L.validDrive)
    (hexit : L.exit ∈ L.validDrive) (hb : L.BinaryLayout vars) (hfix : L.FixedOneWayDrive vars)
    (hzt : L.OneWayDirectionTail vars z) (hzh : L.OneWayDirectionHead vars z)
    (hanti : L.OneWayAntiParallel z) (hbz : L.BinaryDirection z) (hM : 1 ≤ M) :
    (∃ f g : FlowAssignment μ ν, L.OneWayConnectivity vars f g z M) ↔
      (∀ v ∈ L.driveAdjSet L.entrance, z.dir (L.entrance, v) = 0) ∧
        (∀ u ∈ L.driveInAdjSet L.exit, z.dir (u, L.exit) = 0) ∧
        (∀ S : Finset (Fin μ × Fin ν),
          (∑ u ∈ S, L.oneWayFlowSupply vars u) +
              TauCeti.arrowSum (L.oneWayDirLoAssign z) S Sᶜ ≤
            TauCeti.arrowSum (L.oneWayFlowHiAssign z M) Sᶜ S) ∧
        (∀ S : Finset (Fin μ × Fin ν),
          (∑ u ∈ S, L.oneWayExitSupply vars u) +
              TauCeti.arrowSum (L.oneWayDirLoAssign z) S Sᶜ ≤
            TauCeti.arrowSum (L.oneWayExitHiAssign z M) Sᶜ S) := by
  have h1 := oneWayFlow_exists_iff_forall_cut hent hb hfix hbz hM
  have h2 := oneWayExit_exists_iff_forall_cut hexit hb hfix hbz hM
  constructor
  · rintro ⟨f, g, hconn⟩
    rw [L.oneWayConnectivity_def vars f g z M] at hconn
    rcases hconn with ⟨hf1, hf2, hf3, hg1, hg2, hg3, hfz, hgz, -, -, -, -⟩
    obtain ⟨hzf, hcf⟩ := h1.mp ⟨f, hf1, hf2, hf3, hfz⟩
    obtain ⟨hzg, hcg⟩ := h2.mp ⟨g, hg1, hg2, hg3, hgz⟩
    exact ⟨hzf, hzg, hcf, hcg⟩
  · rintro ⟨hzf, hzg, hcf, hcg⟩
    obtain ⟨f, hf1, hf2, hf3, hfz⟩ := h1.mpr ⟨hzf, hcf⟩
    obtain ⟨g, hg1, hg2, hg3, hgz⟩ := h2.mpr ⟨hzg, hcg⟩
    exact ⟨f, g, (L.oneWayConnectivity_def vars f g z M).mpr
      ⟨hf1, hf2, hf3, hg1, hg2, hg3, hfz, hgz, hzt, hzh, hanti, hbz⟩⟩

/-- For any integer `M : ℤ` and fixed binary `(vars, z)`, existence of real one-way flows `(f, g)`
satisfying `OneWayConnectivity` is equivalent to existence of integral one-way flows satisfying
`OneWayConnectivity`. -/
theorem oneWayConnectivity_exists_iff_exists_integral {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {z : DirectionAssignment μ ν} {M : ℤ}
    (hent : L.entrance ∈ L.validDrive) (hexit : L.exit ∈ L.validDrive)
    (hb : L.BinaryLayout vars) (hbz : L.BinaryDirection z) :
    (∃ f g : FlowAssignment μ ν, L.OneWayConnectivity vars f g z (M : ℝ)) ↔
      ∃ f g : FlowAssignment μ ν,
        (∀ e, ∃ n : ℤ, f.flow e = n) ∧ (∀ e, ∃ n : ℤ, g.flow e = n) ∧
          L.OneWayConnectivity vars f g z (M : ℝ) :=
  ⟨exists_integral_oneWayConnectivity_of_exists hent hexit hb hbz,
   fun ⟨f, g, _, _, h⟩ ↦ ⟨f, g, h⟩⟩

/-- Any optimal feasible solution `(vars, f, g, z)` of the one-way MIP
`(1), (3)–(7), (12)–(17), (20), (22)–(28)` with integer big-`M` admits integral flow assignments
`(fℤ, gℤ)` preserving the binary layout `vars` (hence `L.stallCount vars`) and direction
assignment `z` (already binary by `(28)`), MIP feasibility, and optimality. -/
theorem exists_integral_optimal_oneWayMIP {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {f g : FlowAssignment μ ν} {z : DirectionAssignment μ ν}
    {M : ℤ} (hent : L.entrance ∈ L.validDrive) (hexit : L.exit ∈ L.validDrive)
    (hopt : L.OneWayMIPFeasible vars f g z (M : ℝ) ∧
      ∀ vars' f' g' z', L.OneWayMIPFeasible vars' f' g' z' (M : ℝ) →
        L.stallCount vars' ≤ L.stallCount vars) :
    ∃ fℤ gℤ : FlowAssignment μ ν,
      (∀ e, ∃ n : ℤ, fℤ.flow e = n) ∧ (∀ e, ∃ n : ℤ, gℤ.flow e = n) ∧
      L.OneWayMIPFeasible vars fℤ gℤ z (M : ℝ) ∧
      ∀ vars' f' g' z', L.OneWayMIPFeasible vars' f' g' z' (M : ℝ) →
        L.stallCount vars' ≤ L.stallCount vars := by
  obtain ⟨hfeas, hmax⟩ := hopt
  obtain ⟨hsp, hacc, hconn, hfix, hb⟩ :=
    (L.oneWayMIPFeasible_def vars f g z (M : ℝ)).mp hfeas
  have hbz : L.BinaryDirection z :=
    ((L.oneWayConnectivity_def vars f g z (M : ℝ)).mp hconn).2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨fℤ, gℤ, hfℤ_int, hgℤ_int, hconnℤ⟩ :=
    exists_integral_oneWayConnectivity_of_exists hent hexit hb hbz ⟨f, g, hconn⟩
  exact ⟨fℤ, gℤ, hfℤ_int, hgℤ_int,
    (L.oneWayMIPFeasible_def vars fℤ gℤ z (M : ℝ)).mpr ⟨hsp, hacc, hconnℤ, hfix, hb⟩, hmax⟩

/-- Literal one-way MIP optimality integrality for `(3)–(7), (12)–(17), (20), (22)–(28)`: any
optimal literal-feasible solution `(vars, f, g, z)` with integer big-`M` admits integral flows
`(fℤ, gℤ)` preserving `vars` (and `L.stallCount vars`), `z`, literal MIP feasibility, and
optimality. -/
theorem exists_integral_optimal_oneWayMIPLit {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {f g : FlowAssignment μ ν} {z : DirectionAssignment μ ν}
    {M : ℤ} (hent : L.entrance ∈ L.validDrive) (hexit : L.exit ∈ L.validDrive)
    (hopt : L.OneWayMIPFeasibleLit vars f g z (M : ℝ) ∧
      ∀ vars' f' g' z', L.OneWayMIPFeasibleLit vars' f' g' z' (M : ℝ) →
        L.stallCount vars' ≤ L.stallCount vars) :
    ∃ fℤ gℤ : FlowAssignment μ ν,
      (∀ e, ∃ n : ℤ, fℤ.flow e = n) ∧ (∀ e, ∃ n : ℤ, gℤ.flow e = n) ∧
      L.OneWayMIPFeasibleLit vars fℤ gℤ z (M : ℝ) ∧
      ∀ vars' f' g' z', L.OneWayMIPFeasibleLit vars' f' g' z' (M : ℝ) →
        L.stallCount vars' ≤ L.stallCount vars := by
  obtain ⟨hfeas, hmax⟩ := hopt
  obtain ⟨hsp, hacc, hconn, hfix, hb⟩ :=
    (L.oneWayMIPFeasibleLit_def vars f g z (M : ℝ)).mp hfeas
  have hbz : L.BinaryDirection z :=
    ((L.oneWayConnectivity_def vars f g z (M : ℝ)).mp hconn).2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨fℤ, gℤ, hfℤ_int, hgℤ_int, hconnℤ⟩ :=
    exists_integral_oneWayConnectivity_of_exists hent hexit hb hbz ⟨f, g, hconn⟩
  exact ⟨fℤ, gℤ, hfℤ_int, hgℤ_int,
    (L.oneWayMIPFeasibleLit_def vars fℤ gℤ z (M : ℝ)).mpr ⟨hsp, hacc, hconnℤ, hfix, hb⟩, hmax⟩

end PolyhedralAndHoffman

end GridLot

end Papers.arxiv_2506_09961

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

import PaperLib.Optimization.IntegerProgramming.DifferenceConstraints
public import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity
public import Papers.arxiv_2506_09961.TwoWayFlow

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Way Flow Polyhedral Total Unimodularity and Integrality

This module formalizes directed node-arc incidence total unimodularity and Hoffman–Kruskal
polyhedral integrality for the single-commodity two-way parking-lot flow formulation from Section
2.4 of Thomas and Rambha (2026), *A Branch-and-Cut Algorithm for the Optimal Design of Parking
Lots with One-way and Two-way Lanes* (`arXiv:2506.09961v3`):

- `Papers.arxiv_2506_09961.isTotallyUnimodular_incidenceMatrix`: total unimodularity of
  integer matrices whose columns each contain at most one `+1`, at most one `-1`, and all other
  entries `0`.
- `Papers.arxiv_2506_09961.GridLot.twoWayFlowMatrix` and
  `Papers.arxiv_2506_09961.GridLot.twoWayFlowMatrix_isTotallyUnimodular`: total unimodularity of
  the fixed-`(x, y)` conservation matrix for `(6)`–`(7)`.
- `Papers.arxiv_2506_09961.GridLot.twoWayArcCap`,
  `Papers.arxiv_2506_09961.GridLot.twoWayFlowRHS`,
  `Papers.arxiv_2506_09961.GridLot.flowOfArcVec`,
  `Papers.arxiv_2506_09961.GridLot.arcVecOfFlow`,
  `Papers.arxiv_2506_09961.GridLot.twoWayFlowPolyhedron`,
  `Papers.arxiv_2506_09961.GridLot.twoWayConnectivity_iff_mem_twoWayFlowPolyhedron`, and
  `Papers.arxiv_2506_09961.GridLot.mem_twoWayFlowPolyhedron_iff`: polyhedral representation of
  two-way flow constraints `(6)`–`(9)` and `(15)`.
- `Papers.arxiv_2506_09961.GridLot.extremePoints_twoWayFlowPolyhedron_subset_intPoints`,
  `Papers.arxiv_2506_09961.GridLot.integerHull_twoWayFlowPolyhedron_eq`,
  `Papers.arxiv_2506_09961.GridLot.exists_integral_twoWayConnectivity_of_exists`,
  `Papers.arxiv_2506_09961.GridLot.exists_integral_optimal_twoWayMIP`, and
  `Papers.arxiv_2506_09961.GridLot.exists_integral_optimal_twoWayMIPLit`: Hoffman–Kruskal
  extreme-point integrality, integer-hull exactness, and existence of integral optimal two-way
  MIP flows.

## Source correspondence

- Section 2.4 prose after `(15)`: `isTotallyUnimodular_incidenceMatrix`,
  `GridLot.twoWayFlowMatrix_isTotallyUnimodular`,
  `GridLot.extremePoints_twoWayFlowPolyhedron_subset_intPoints`,
  `GridLot.integerHull_twoWayFlowPolyhedron_eq`,
  `GridLot.exists_integral_twoWayConnectivity_of_exists`,
  `GridLot.exists_integral_optimal_twoWayMIP`,
  `GridLot.exists_integral_optimal_twoWayMIPLit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_09961

open Finset Matrix

/-! ### Directed incidence total unimodularity and Hoffman–Kruskal integrality -/

section TotalUnimodularity

/-- Every integer matrix whose columns each contain at most one `+1`, at most one `-1`, and all
other entries `0` is totally unimodular. -/
theorem isTotallyUnimodular_incidenceMatrix {m n : Type*} (B : Matrix m n ℤ)
    (hB : ∀ j : n, ∃ rPos rNeg : Option m,
      ∀ i : m,
        (rPos = some i → rNeg ≠ some i → B i j = 1) ∧
        (rNeg = some i → rPos ≠ some i → B i j = -1) ∧
        ((rPos = some i ↔ rNeg = some i) → B i j = 0)) :
    B.IsTotallyUnimodular := by
  classical
  choose rPos rNeg hr using hB
  have htu : (Matrix.of fun j i ↦
      Matrix.optionSingle (rPos j) (1 : ℤ) i -
        Matrix.optionSingle (rNeg j) (1 : ℤ) i).IsTotallyUnimodular :=
    Matrix.isTotallyUnimodular_of_optionSingle_sub rPos rNeg
  have heq : B = (Matrix.of fun j i ↦
      Matrix.optionSingle (rPos j) (1 : ℤ) i -
        Matrix.optionSingle (rNeg j) (1 : ℤ) i)ᵀ := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    have hcol := hr j i
    rcases hp : rPos j with _ | a <;> rcases hn : rNeg j with _ | b
    · simp only [Matrix.optionSingle_none, Pi.zero_apply, sub_self]
      exact hcol.2.2 (by simp [hp, hn])
    · simp only [Matrix.optionSingle_none, Matrix.optionSingle_some, Pi.zero_apply, zero_sub]
      by_cases hb : i = b
      · subst hb; simp only [Pi.single_eq_same]; exact hcol.2.1 hn (by simp [hp])
      · simp only [Pi.single_eq_of_ne hb, neg_zero]
        exact hcol.2.2 (by simp [hp, hn, Ne.symm hb])
    · simp only [Matrix.optionSingle_some, Matrix.optionSingle_none, Pi.zero_apply, sub_zero]
      by_cases ha : i = a
      · subst ha; simp only [Pi.single_eq_same]; exact hcol.1 hp (by simp [hn])
      · simp only [Pi.single_eq_of_ne ha]
        exact hcol.2.2 (by simp [hp, hn, Ne.symm ha])
    · simp only [Matrix.optionSingle_some]
      by_cases ha : i = a <;> by_cases hb : i = b
      · subst ha hb; simp only [Pi.single_eq_same, sub_self]
        exact hcol.2.2 (by simp [hp, hn])
      · subst ha; simp only [Pi.single_eq_same, Pi.single_eq_of_ne hb, sub_zero]
        exact hcol.1 hp (by simp [hn, Ne.symm hb])
      · subst hb; simp only [Pi.single_eq_of_ne ha, Pi.single_eq_same, zero_sub]
        exact hcol.2.1 hn (by simp [hp, Ne.symm ha])
      · simp only [Pi.single_eq_of_ne ha, Pi.single_eq_of_ne hb, sub_self]
        exact hcol.2.2 (by simp [hp, hn, Ne.symm ha, Ne.symm hb])
  rw [heq]
  exact htu.transpose

end TotalUnimodularity

namespace GridLot

section PolyhedralIntegrality

variable {μ ν : ℕ} (L : GridLot μ ν)

/-- Node-arc conservation matrix for the fixed-`(x, y)` two-way flow constraints `(6)` and `(7)`,
with rows indexed by `L.validDrive` and columns by `L.gridArcs`. Row `L.entrance` records `+1` on
incoming arcs `(u, L.entrance)` (capturing `(7)`), while each `u ∈ D \ {entrance}` has `+1` on
outgoing arcs and `-1` on incoming arcs (capturing `(6)`). -/
@[expose] def twoWayFlowMatrix : Matrix L.validDrive L.gridArcs ℤ :=
  fun u e ↦
    if u.1 = L.entrance then
      if e.1.2 = L.entrance then 1 else 0
    else
      (if e.1.1 = u.1 then 1 else 0) - (if e.1.2 = u.1 then 1 else 0)

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.twoWayFlowMatrix`. -/
lemma twoWayFlowMatrix_def (u : L.validDrive) (e : L.gridArcs) :
    L.twoWayFlowMatrix u e =
      if u.1 = L.entrance then
        if e.1.2 = L.entrance then 1 else 0
      else
        (if e.1.1 = u.1 then 1 else 0) - (if e.1.2 = u.1 then 1 else 0) := rfl

/-- Section 2.4 prose claim (after `(15)`): the fixed-`(x, y)` coefficient matrix for two-way flow
conservation `(6)–(7)` is totally unimodular. -/
theorem twoWayFlowMatrix_isTotallyUnimodular :
    L.twoWayFlowMatrix.IsTotallyUnimodular := by
  classical
  let s : L.validDrive → SignType := fun u ↦ if u.1 = L.entrance then -1 else 1
  let B : Matrix L.validDrive L.gridArcs ℤ :=
    Matrix.of fun u e ↦ (s u : ℤ) * L.twoWayFlowMatrix u e
  have hB_tu : B.IsTotallyUnimodular := by
    refine isTotallyUnimodular_incidenceMatrix B fun e ↦ ?_
    have he_arc : L.driveDigraph.Adj e.1.1 e.1.2 := mem_gridArcs.mp e.2
    have he1D : e.1.1 ∈ L.validDrive := (driveDigraph_adj.mp he_arc).1
    have he2D : e.1.2 ∈ L.validDrive := (driveDigraph_adj.mp he_arc).2.1
    have hne : e.1.1 ≠ e.1.2 := ne_of_mem_gridArcs e.2
    let u₁ : Option L.validDrive := if e.1.1 = L.entrance then none else some ⟨e.1.1, he1D⟩
    let u₂ : Option L.validDrive := some ⟨e.1.2, he2D⟩
    refine ⟨u₁, u₂, fun u ↦ ?_⟩
    by_cases hu_ent : u.1 = L.entrance
    · have hu1 : u₁ ≠ some u := by
        dsimp [u₁]
        split_ifs with he₁
        · exact not_false
        · intro h
          have : e.1.1 = u.1 := congrArg Subtype.val (Option.some.inj h)
          exact he₁ (this.trans hu_ent)
      have hu2 : u₂ = some u ↔ e.1.2 = L.entrance := by
        dsimp [u₂]
        rw [Option.some_inj, Subtype.ext_iff, hu_ent]
      have hBval : B u e = -(if e.1.2 = L.entrance then (1 : ℤ) else 0) := by
        dsimp [B, s]
        rw [ite_eq_left hu_ent, SignType.coe_neg, SignType.coe_one, twoWayFlowMatrix_def,
          ite_eq_left hu_ent]
        ring
      rw [hBval]
      refine ⟨fun h ↦ absurd h hu1, fun h _ ↦ by rw [ite_eq_left (hu2.mp h)], fun hiff ↦ ?_⟩
      have hn2 : u₂ ≠ some u := fun h ↦ hu1 (hiff.mpr h)
      rw [ite_eq_right fun h ↦ hn2 (hu2.mpr h), neg_zero]
    · have hs1 : (s u : ℤ) = 1 := by
        dsimp [s]
        rw [ite_eq_right hu_ent, SignType.coe_one]
      have hu1_iff : u₁ = some u ↔ e.1.1 = u.1 := by
        dsimp [u₁]
        split_ifs with he₁
        · exact ⟨False.elim, fun h ↦ absurd (h ▸ he₁) hu_ent⟩
        · simp [Subtype.ext_iff]
      have hu2_iff : u₂ = some u ↔ e.1.2 = u.1 := by
        dsimp [u₂]; simp [Subtype.ext_iff]
      have hBval : B u e =
          (if e.1.1 = u.1 then (1 : ℤ) else 0) - (if e.1.2 = u.1 then 1 else 0) := by
        dsimp [B]
        rw [hs1, one_mul, twoWayFlowMatrix_def, ite_eq_right hu_ent]
      rw [hBval]
      refine ⟨fun h1 h2 ↦ ?_, fun h2 h1 ↦ ?_, fun hiff ↦ ?_⟩
      · have he1 : e.1.1 = u.1 := hu1_iff.mp h1
        have he2 : e.1.2 ≠ u.1 := fun h ↦ h2 (hu2_iff.mpr h)
        rw [ite_eq_left he1, ite_eq_right he2, sub_zero]
      · have he2 : e.1.2 = u.1 := hu2_iff.mp h2
        have he1 : e.1.1 ≠ u.1 := fun h ↦ h1 (hu1_iff.mpr h)
        rw [ite_eq_right he1, ite_eq_left he2, zero_sub]
      · by_cases he1 : e.1.1 = u.1
        · exact absurd (he1.trans (hu2_iff.mp (hiff.mp (hu1_iff.mpr he1))).symm) hne
        · have he2 : e.1.2 ≠ u.1 := fun h ↦ he1 (hu1_iff.mp (hiff.mpr (hu2_iff.mpr h)))
          rw [ite_eq_right he1, ite_eq_right he2, sub_self]
  have hback : L.twoWayFlowMatrix = Matrix.of fun u e ↦ (s u : ℤ) * B u e := by
    ext u e
    dsimp [B, s]
    split_ifs <;> simp
  rw [hback]
  exact hB_tu.mul_row_sign s

/-- Integer arc capacity induced by `(8)` and `(9)` for fixed `vars` and integer bound `M`. -/
noncomputable def twoWayArcCap (vars : LayoutAssignment μ ν) (M : ℤ) (e : L.gridArcs) : ℤ :=
  if vars.y e.1.1 = 1 ∧ vars.y e.1.2 = 1 then M else 0

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.twoWayArcCap`. -/
lemma twoWayArcCap_def (vars : LayoutAssignment μ ν) (M : ℤ) (e : L.gridArcs) :
    L.twoWayArcCap vars M e = if vars.y e.1.1 = 1 ∧ vars.y e.1.2 = 1 then M else 0 := by
  unfold twoWayArcCap; rfl

/-- Integer right-hand side for `(6)` and `(7)` at fixed `vars`. -/
noncomputable def twoWayFlowRHS (vars : LayoutAssignment μ ν) (u : L.validDrive) : ℤ :=
  if u.1 = L.entrance then ((L.activeDriveSet vars).card : ℤ) - 1
  else if u.1 ∈ L.activeDriveSet vars then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.twoWayFlowRHS`. -/
lemma twoWayFlowRHS_def (vars : LayoutAssignment μ ν) (u : L.validDrive) :
    L.twoWayFlowRHS vars u =
      if u.1 = L.entrance then ((L.activeDriveSet vars).card : ℤ) - 1
      else if u.1 ∈ L.activeDriveSet vars then 1 else 0 := by
  unfold twoWayFlowRHS; rfl

/-- Embedding an arc-vector `x : L.gridArcs → ℝ` into `FlowAssignment μ ν` (zero off
`L.gridArcs`). -/
@[expose] def flowOfArcVec (x : L.gridArcs → ℝ) : FlowAssignment μ ν where
  flow e := if h : e ∈ L.gridArcs then x ⟨e, h⟩ else 0

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.flowOfArcVec`. -/
lemma flowOfArcVec_def (x : L.gridArcs → ℝ) (e : (Fin μ × Fin ν) × (Fin μ × Fin ν)) :
    (L.flowOfArcVec x).flow e = if h : e ∈ L.gridArcs then x ⟨e, h⟩ else 0 := rfl

/-- Restricting a `FlowAssignment μ ν` to `L.gridArcs`. -/
@[expose] def arcVecOfFlow (f : FlowAssignment μ ν) : L.gridArcs → ℝ :=
  fun e ↦ f.flow e.1

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.arcVecOfFlow`. -/
lemma arcVecOfFlow_def (f : FlowAssignment μ ν) (e : L.gridArcs) :
    L.arcVecOfFlow f e = f.flow e.1 := rfl

/-- Evaluating `Papers.arxiv_2506_09961.GridLot.flowOfArcVec` on an arc in `L.gridArcs`. -/
@[simp] lemma flowOfArcVec_apply_mem {L : GridLot μ ν} {x : L.gridArcs → ℝ}
    {e : (Fin μ × Fin ν) × (Fin μ × Fin ν)} (he : e ∈ L.gridArcs) :
    (L.flowOfArcVec x).flow e = x ⟨e, he⟩ := by
  rw [flowOfArcVec_def, dite_eq_left he]

/-- Evaluating `Papers.arxiv_2506_09961.GridLot.flowOfArcVec` off `L.gridArcs`. -/
@[simp] lemma flowOfArcVec_apply_notMem {L : GridLot μ ν} {x : L.gridArcs → ℝ}
    {e : (Fin μ × Fin ν) × (Fin μ × Fin ν)} (he : e ∉ L.gridArcs) :
    (L.flowOfArcVec x).flow e = 0 := by
  rw [flowOfArcVec_def, dite_eq_right he]

/-- Restricting `Papers.arxiv_2506_09961.GridLot.flowOfArcVec` back to `L.gridArcs` recovers
the arc vector. -/
@[simp] lemma arcVecOfFlow_flowOfArcVec (x : L.gridArcs → ℝ) :
    L.arcVecOfFlow (L.flowOfArcVec x) = x := by
  ext e
  rw [arcVecOfFlow_def, flowOfArcVec_apply_mem e.2]

/-- Two-way flow polyhedron over `L.gridArcs → ℝ` for fixed binary `vars` and integer `M`:
`0 ≤ x ≤ u(vars, M)` and `twoWayFlowMatrix *ᵥ x = rhs(vars)` written as two-sided bounds for
`Matrix.IsTotallyUnimodular.integerHull_box_inter_eq`. -/
def twoWayFlowPolyhedron (vars : LayoutAssignment μ ν) (M : ℤ) : Set (L.gridArcs → ℝ) :=
  {x | (fun _ ↦ ((0 : ℤ) : ℝ)) ≤ x ∧ x ≤ (fun e ↦ (L.twoWayArcCap vars M e : ℝ)) ∧
    (fun u ↦ (L.twoWayFlowRHS vars u : ℝ)) ≤
      (L.twoWayFlowMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ x ∧
    (L.twoWayFlowMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ x ≤
      (fun u ↦ (L.twoWayFlowRHS vars u : ℝ))}

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.twoWayFlowPolyhedron`. -/
lemma twoWayFlowPolyhedron_def (vars : LayoutAssignment μ ν) (M : ℤ) :
    L.twoWayFlowPolyhedron vars M =
      {x | (fun _ ↦ ((0 : ℤ) : ℝ)) ≤ x ∧ x ≤ (fun e ↦ (L.twoWayArcCap vars M e : ℝ)) ∧
        (fun u ↦ (L.twoWayFlowRHS vars u : ℝ)) ≤
          (L.twoWayFlowMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ x ∧
        (L.twoWayFlowMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ x ≤
          (fun u ↦ (L.twoWayFlowRHS vars u : ℝ))} := by
  unfold twoWayFlowPolyhedron; rfl

/-- Helper evaluating `(twoWayFlowMatrix.map Int.cast *ᵥ x)` via arbitrary `FlowAssignment`. -/
private lemma mulVec_twoWayFlowMatrix_arcVecOfFlow (f : FlowAssignment μ ν) (u : L.validDrive) :
    ((L.twoWayFlowMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ L.arcVecOfFlow f) u =
      if u.1 = L.entrance then
        ∑ v ∈ L.driveInAdjSet L.entrance, f.flow (v, L.entrance)
      else
        (∑ v ∈ L.driveAdjSet u.1, f.flow (u.1, v)) -
          ∑ v ∈ L.driveInAdjSet u.1, f.flow (v, u.1) := by
  rw [mulVec, dotProduct]
  have hrhs_in (w : Fin μ × Fin ν) :
      ∑ v ∈ L.driveInAdjSet w, f.flow (v, w) =
        ∑ e : L.gridArcs, if e.1.2 = w then L.arcVecOfFlow f e else 0 := by
    calc
      ∑ v ∈ L.driveInAdjSet w, f.flow (v, w) =
          ∑ e ∈ L.gridArcs with e.2 = w, f.flow e := by
        refine Finset.sum_bij (fun v _ ↦ (v, w)) ?_ ?_ ?_ ?_
        · intro v hv
          rw [Finset.mem_filter, mem_gridArcs]
          exact ⟨mem_driveInAdjSet.mp hv, rfl⟩
        · intro _ _ _ _ h; exact congrArg Prod.fst h
        · intro e he
          rw [Finset.mem_filter, mem_gridArcs] at he
          refine ⟨e.1, mem_driveInAdjSet.mpr (he.2 ▸ he.1), Prod.ext rfl he.2.symm⟩
        · intro v _; rfl
      _ = ∑ e ∈ L.gridArcs, (if e.2 = w then f.flow e else 0) := by
        rw [Finset.sum_filter]
      _ = ∑ e : L.gridArcs, if e.1.2 = w then L.arcVecOfFlow f e else 0 := by
        rw [← Finset.sum_coe_sort L.gridArcs]; rfl
  have hrhs_out (w : Fin μ × Fin ν) :
      ∑ v ∈ L.driveAdjSet w, f.flow (w, v) =
        ∑ e : L.gridArcs, if e.1.1 = w then L.arcVecOfFlow f e else 0 := by
    calc
      ∑ v ∈ L.driveAdjSet w, f.flow (w, v) =
          ∑ e ∈ L.gridArcs with e.1 = w, f.flow e := by
        refine Finset.sum_bij (fun v _ ↦ (w, v)) ?_ ?_ ?_ ?_
        · intro v hv
          rw [Finset.mem_filter, mem_gridArcs]
          exact ⟨mem_driveAdjSet.mp hv, rfl⟩
        · intro _ _ _ _ h; exact congrArg Prod.snd h
        · intro e he
          rw [Finset.mem_filter, mem_gridArcs] at he
          refine ⟨e.2, mem_driveAdjSet.mpr (he.2 ▸ he.1), Prod.ext he.2.symm rfl⟩
        · intro v _; rfl
      _ = ∑ e ∈ L.gridArcs, (if e.1 = w then f.flow e else 0) := by
        rw [Finset.sum_filter]
      _ = ∑ e : L.gridArcs, if e.1.1 = w then L.arcVecOfFlow f e else 0 := by
        rw [← Finset.sum_coe_sort L.gridArcs]; rfl
  by_cases hu : u.1 = L.entrance
  · rw [ite_eq_left hu, hrhs_in L.entrance]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Matrix.map_apply, twoWayFlowMatrix_def, ite_eq_left hu]
    split_ifs <;> simp
  · rw [ite_eq_right hu, hrhs_out u.1, hrhs_in u.1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Matrix.map_apply, twoWayFlowMatrix_def, ite_eq_right hu,
      Int.cast_sub, Int.cast_ite, Int.cast_ite, Int.cast_one, Int.cast_zero]
    split_ifs <;> ring

/-- Exact equivalence between `L.TwoWayConnectivity vars f (M : ℝ)` and polyhedron membership
`L.arcVecOfFlow f ∈ L.twoWayFlowPolyhedron vars M` when `L.entrance ∈ D`, `vars` is binary, and
`0 ≤ M`. -/
theorem twoWayConnectivity_iff_mem_twoWayFlowPolyhedron {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {f : FlowAssignment μ ν} {M : ℤ}
    (hent : L.entrance ∈ L.validDrive) (hb : L.BinaryLayout vars) (hM : 0 ≤ M) :
    L.TwoWayConnectivity vars f (M : ℝ) ↔ L.arcVecOfFlow f ∈ L.twoWayFlowPolyhedron vars M := by
  have hsum_y := L.sum_validDrive_eq_card_active hb
  have hrhs_val : ∀ u : L.validDrive, (L.twoWayFlowRHS vars u : ℝ) =
      if u.1 = L.entrance then (∑ v ∈ L.validDrive, vars.y v) - 1 else vars.y u.1 := by
    intro u
    rw [twoWayFlowRHS_def]
    split_ifs with h1 h2
    · rw [Int.cast_sub, Int.cast_natCast, Int.cast_one, hsum_y]
    · simp [(mem_activeDriveSet.mp h2).2]
    · rcases ((L.binaryLayout_def vars).mp hb).2.2 u.1 u.2 with h0 | h1'
      · simp [h0]
      · exact absurd (mem_activeDriveSet.mpr ⟨u.2, h1'⟩) h2
  have hcap_iff : ∀ e : L.gridArcs,
      (L.arcVecOfFlow f e ≤ (L.twoWayArcCap vars M e : ℝ)) ↔
        f.flow e.1 ≤ (M : ℝ) * vars.y e.1.1 ∧ f.flow e.1 ≤ (M : ℝ) * vars.y e.1.2 := by
    intro e
    have h1D : e.1.1 ∈ L.validDrive := (driveDigraph_adj.mp (mem_gridArcs.mp e.2)).1
    have h2D : e.1.2 ∈ L.validDrive := (driveDigraph_adj.mp (mem_gridArcs.mp e.2)).2.1
    have hM_real : (0 : ℝ) ≤ M := by exact_mod_cast hM
    rw [twoWayArcCap_def, arcVecOfFlow_def]
    rcases ((L.binaryLayout_def vars).mp hb).2.2 e.1.1 h1D with y1 | y1 <;>
      rcases ((L.binaryLayout_def vars).mp hb).2.2 e.1.2 h2D with y2 | y2
    · simp [y1, y2]
    · simp only [y1, y2, zero_ne_one, false_and, ↓reduceIte, Int.cast_zero, mul_zero, mul_one]
      exact ⟨fun h ↦ ⟨h, h.trans hM_real⟩, fun h ↦ h.1⟩
    · simp only [y1, y2, zero_ne_one, and_false, ↓reduceIte, Int.cast_zero, mul_one, mul_zero]
      exact ⟨fun h ↦ ⟨h.trans hM_real, h⟩, fun h ↦ h.2⟩
    · simp [y1, y2]
  constructor
  · intro hconn
    rw [L.twoWayConnectivity_def vars f (M : ℝ)] at hconn
    rcases hconn with ⟨horig, hdest, htail, hhead, hnn⟩
    rw [twoWayFlowOrigin_def] at horig
    rw [twoWayFlowDest_def] at hdest
    rw [L.twoWayFlowTail_def vars f (M : ℝ)] at htail
    rw [L.twoWayFlowHead_def vars f (M : ℝ)] at hhead
    rw [flowNonneg_def] at hnn
    rw [twoWayFlowPolyhedron_def]
    refine ⟨fun e ↦ by simpa [arcVecOfFlow_def] using hnn e.1 e.2,
      fun e ↦ (hcap_iff e).mpr ⟨htail e.1 e.2, hhead e.1 e.2⟩,
      fun u ↦ ?_, fun u ↦ ?_⟩
    · dsimp only
      rw [mulVec_twoWayFlowMatrix_arcVecOfFlow, hrhs_val]
      split_ifs with hu
      · exact le_of_eq hdest.symm
      · refine le_of_eq (horig u.1 (Finset.mem_sdiff.mpr ⟨u.2, ?_⟩)).symm
        simpa [Finset.mem_singleton] using hu
    · dsimp only
      rw [mulVec_twoWayFlowMatrix_arcVecOfFlow, hrhs_val]
      split_ifs with hu
      · exact le_of_eq hdest
      · refine le_of_eq (horig u.1 (Finset.mem_sdiff.mpr ⟨u.2, ?_⟩))
        simpa [Finset.mem_singleton] using hu
  · intro hmem
    rw [twoWayFlowPolyhedron_def] at hmem
    obtain ⟨hx0, hxcap, hle, hge⟩ := hmem
    rw [L.twoWayConnectivity_def vars f (M : ℝ), twoWayFlowOrigin_def, twoWayFlowDest_def,
      L.twoWayFlowTail_def vars f (M : ℝ), L.twoWayFlowHead_def vars f (M : ℝ), flowNonneg_def]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u hu
      have hu_mem : u ∈ L.validDrive := (Finset.mem_sdiff.mp hu).1
      have hu_ne : u ≠ L.entrance := by
        intro h; exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_singleton.mpr h)
      have heq : ((L.twoWayFlowMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ L.arcVecOfFlow f)
          ⟨u, hu_mem⟩ = (L.twoWayFlowRHS vars ⟨u, hu_mem⟩ : ℝ) :=
        le_antisymm (hge ⟨u, hu_mem⟩) (hle ⟨u, hu_mem⟩)
      rw [mulVec_twoWayFlowMatrix_arcVecOfFlow, hrhs_val, ite_eq_right hu_ne,
        ite_eq_right hu_ne] at heq
      exact heq
    · have heq : ((L.twoWayFlowMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ L.arcVecOfFlow f)
          ⟨L.entrance, hent⟩ = (L.twoWayFlowRHS vars ⟨L.entrance, hent⟩ : ℝ) :=
        le_antisymm (hge ⟨L.entrance, hent⟩) (hle ⟨L.entrance, hent⟩)
      rw [mulVec_twoWayFlowMatrix_arcVecOfFlow, hrhs_val, ite_eq_left rfl,
        ite_eq_left rfl] at heq
      exact heq
    · intro e he; exact ((hcap_iff ⟨e, he⟩).mp (hxcap ⟨e, he⟩)).1
    · intro e he; exact ((hcap_iff ⟨e, he⟩).mp (hxcap ⟨e, he⟩)).2
    · intro e he; simpa [arcVecOfFlow_def] using hx0 ⟨e, he⟩

/-- Arc-vector specialization of `twoWayConnectivity_iff_mem_twoWayFlowPolyhedron`. -/
theorem mem_twoWayFlowPolyhedron_iff {L : GridLot μ ν} {vars : LayoutAssignment μ ν} {M : ℤ}
    (hent : L.entrance ∈ L.validDrive) (hb : L.BinaryLayout vars) (hM : 0 ≤ M)
    (x : L.gridArcs → ℝ) :
    x ∈ L.twoWayFlowPolyhedron vars M ↔
      L.TwoWayConnectivity vars (L.flowOfArcVec x) (M : ℝ) := by
  rw [twoWayConnectivity_iff_mem_twoWayFlowPolyhedron hent hb hM, arcVecOfFlow_flowOfArcVec]

/-- Section 2.4 prose claim (after `(15)`): by Hoffman–Kruskal extreme-point integrality on
`L.twoWayFlowMatrix`, every extreme point of the continuous flow polyhedron for fixed binary
`(x, y)` is integer-valued. -/
theorem extremePoints_twoWayFlowPolyhedron_subset_intPoints {vars : LayoutAssignment μ ν} (M : ℤ) :
    Set.extremePoints ℝ (L.twoWayFlowPolyhedron vars M) ⊆ intPoints L.gridArcs := by
  rw [twoWayFlowPolyhedron_def]
  exact L.twoWayFlowMatrix_isTotallyUnimodular.extremePoints_box_inter_subset_intPoints
    0 (L.twoWayArcCap vars M) (L.twoWayFlowRHS vars) (L.twoWayFlowRHS vars)

/-- Section 2.4 prose claim (after `(15)`): the two-way flow polyhedron for fixed binary `(x, y)`
coincides with its integer hull (`integerHull P = P`). -/
theorem integerHull_twoWayFlowPolyhedron_eq {vars : LayoutAssignment μ ν} (M : ℤ) :
    integerHull (L.twoWayFlowPolyhedron vars M) = L.twoWayFlowPolyhedron vars M := by
  rw [twoWayFlowPolyhedron_def]
  exact L.twoWayFlowMatrix_isTotallyUnimodular.integerHull_box_inter_eq
    0 (L.twoWayArcCap vars M) (L.twoWayFlowRHS vars) (L.twoWayFlowRHS vars)

/-- Whenever the continuous two-way flow system is nonempty for fixed binary `vars`, there exists an
integral flow assignment satisfying the same two-way connectivity constraints `(6)–(9)` and `(15)`.
-/
theorem exists_integral_twoWayConnectivity_of_exists {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {M : ℤ} (hent : L.entrance ∈ L.validDrive)
    (hb : L.BinaryLayout vars) (hM : 0 ≤ M)
    (hex : ∃ f : FlowAssignment μ ν, L.TwoWayConnectivity vars f (M : ℝ)) :
    ∃ f : FlowAssignment μ ν, (∀ e, ∃ n : ℤ, f.flow e = n) ∧
      L.TwoWayConnectivity vars f (M : ℝ) := by
  classical
  obtain ⟨f₀, hf₀⟩ := hex
  have hx₀ : L.arcVecOfFlow f₀ ∈ L.twoWayFlowPolyhedron vars M :=
    (twoWayConnectivity_iff_mem_twoWayFlowPolyhedron hent hb hM).mp hf₀
  have hne : (L.twoWayFlowPolyhedron vars M).Nonempty := ⟨L.arcVecOfFlow f₀, hx₀⟩
  have hex_int : (L.twoWayFlowPolyhedron vars M ∩ intPoints L.gridArcs).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hzero := L.integerHull_twoWayFlowPolyhedron_eq M (vars := vars)
    rw [integerHull_def, hemp, convexHull_empty] at hzero
    exact Set.not_nonempty_empty (hzero ▸ hne)
  obtain ⟨x, hxP, hxZ⟩ := hex_int
  refine ⟨L.flowOfArcVec x, fun e ↦ ?_, (mem_twoWayFlowPolyhedron_iff hent hb hM x).mp hxP⟩
  by_cases he : e ∈ L.gridArcs
  · obtain ⟨n, hn⟩ := (mem_intPoints_iff.mp hxZ) ⟨e, he⟩
    exact ⟨n, by rw [flowOfArcVec_apply_mem he, hn]⟩
  · exact ⟨0, by rw [flowOfArcVec_apply_notMem he, Int.cast_zero]⟩

/-- Section 2.4 prose claim (`main_v3.tex:496`): any optimal feasible solution `(vars, f)` of the
two-way MIP `(1), (3)–(9), (11)–(15)` with nonnegative integer big-`M` admits an integral flow
assignment `fℤ` preserving the binary layout `vars` (hence the same objective `L.stallCount vars`),
MIP feasibility, and optimality. -/
theorem exists_integral_optimal_twoWayMIP {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {f : FlowAssignment μ ν} {M : ℤ}
    (hent : L.entrance ∈ L.validDrive) (hM : 0 ≤ M)
    (hopt : L.TwoWayMIPFeasible vars f (M : ℝ) ∧
      ∀ vars' f', L.TwoWayMIPFeasible vars' f' (M : ℝ) →
        L.stallCount vars' ≤ L.stallCount vars) :
    ∃ fℤ : FlowAssignment μ ν, (∀ e, ∃ n : ℤ, fℤ.flow e = n) ∧
      L.TwoWayMIPFeasible vars fℤ (M : ℝ) ∧
      ∀ vars' f', L.TwoWayMIPFeasible vars' f' (M : ℝ) →
        L.stallCount vars' ≤ L.stallCount vars := by
  obtain ⟨hf_feas, hmax⟩ := hopt
  obtain ⟨hsp, hacc, hconn, hfix, hb⟩ := (L.twoWayMIPFeasible_def vars f (M : ℝ)).mp hf_feas
  obtain ⟨fℤ, hfℤ_int, hconnℤ⟩ :=
    exists_integral_twoWayConnectivity_of_exists hent hb hM ⟨f, hconn⟩
  exact ⟨fℤ, hfℤ_int,
    (L.twoWayMIPFeasible_def vars fℤ (M : ℝ)).mpr ⟨hsp, hacc, hconnℤ, hfix, hb⟩, hmax⟩

/-- Section 2.4 prose claim (`main_v3.tex:496`) for literal two-way MIP feasibility
`(3)–(9), (11)–(15)`: any optimal literal-feasible solution `(vars, f)` with nonnegative integer
big-`M` admits an integral flow assignment `fℤ` preserving `vars` (and `L.stallCount vars`),
literal MIP feasibility, and optimality. -/
theorem exists_integral_optimal_twoWayMIPLit {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {f : FlowAssignment μ ν} {M : ℤ}
    (hent : L.entrance ∈ L.validDrive) (hM : 0 ≤ M)
    (hopt : L.TwoWayMIPFeasibleLit vars f (M : ℝ) ∧
      ∀ vars' f', L.TwoWayMIPFeasibleLit vars' f' (M : ℝ) →
        L.stallCount vars' ≤ L.stallCount vars) :
    ∃ fℤ : FlowAssignment μ ν, (∀ e, ∃ n : ℤ, fℤ.flow e = n) ∧
      L.TwoWayMIPFeasibleLit vars fℤ (M : ℝ) ∧
      ∀ vars' f', L.TwoWayMIPFeasibleLit vars' f' (M : ℝ) →
        L.stallCount vars' ≤ L.stallCount vars := by
  obtain ⟨hf_feas, hmax⟩ := hopt
  obtain ⟨hsp, hacc, hconn, hfix, hb⟩ := (L.twoWayMIPFeasibleLit_def vars f (M : ℝ)).mp hf_feas
  obtain ⟨fℤ, hfℤ_int, hconnℤ⟩ :=
    exists_integral_twoWayConnectivity_of_exists hent hb hM ⟨f, hconn⟩
  exact ⟨fℤ, hfℤ_int,
    (L.twoWayMIPFeasibleLit_def vars fℤ (M : ℝ)).mpr ⟨hsp, hacc, hconnℤ, hfix, hb⟩, hmax⟩

end PolyhedralIntegrality

end GridLot

end Papers.arxiv_2506_09961

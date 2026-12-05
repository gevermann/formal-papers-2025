module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Evren M. Turan, Stefano Moret, André Bardow, "ORACLE: A rigorous metric and method to explore all
near-optimal designs for energy systems", arXiv:2509.26452 (2025-11-19),
https://arxiv.org/abs/2509.26452. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_26452.FormulationDefs
public import Papers.arxiv_2509_26452.NearOptimalSpace

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Outer Polyhedral Approximations, MGA Cuts, Step 1 Bounds, and MGA Schemes

Polyhedrality, convexity, and closedness of `HalfspaceFamily.outerApprox`, MGA supporting
hyperplane cuts, Step 1 coordinate box bounds (`boxHalfspaceFamily`) and cost under-estimator
cuts (`underApproxCost`), Appendix B.1 HSJ / HSJ-rel weight recurrences and Variable Min/Max
(VMM) extreme coordinate bounds, and a concrete 2D benchmark witness.

## Main declarations

- **Outer polyhedral approximation, MGA cuts, and Step 1 initial bounds**:
  `Papers.«arxiv-2509.26452».HalfspaceFamily.isConvexPolyhedron_outerApprox`,
  `Papers.«arxiv-2509.26452».HalfspaceFamily.convex_outerApprox`,
  `Papers.«arxiv-2509.26452».HalfspaceFamily.isClosed_outerApprox`,
  `Papers.«arxiv-2509.26452».LinearProgram.isMGAOptimal_supporting_hyperplane`,
  `Papers.«arxiv-2509.26452».LinearProgram.projectedNearOptimalSet_subset_outerApprox_appendCut`,
  `Papers.«arxiv-2509.26452».boxHalfspaceFamily`,
  `Papers.«arxiv-2509.26452».outerApprox_boxHalfspaceFamily`,
  `Papers.«arxiv-2509.26452».isCompact_outerApprox_boxHalfspaceFamily`,
  `LinearProgram.projectedNearOptimalSet_subset_outerApprox_boxHalfspaceFamily`,
  `LinearProgram.underApproxCost_le_of_mem_projectedNearOptimalSet`,
  `LinearProgram.underApproxCost_sub_le_of_mem_projectedNearOptimalSet`,
  `LinearProgram.projectedNearOptimalSet_subset_outerApprox_appendCut_underApproxCost`.
- **MGA weighting schemes and VMM bounds**:
  `Papers.«arxiv-2509.26452».hsjIndicator_nonneg`,
  `Papers.«arxiv-2509.26452».hsjIndicator_le_one`,
  `Papers.«arxiv-2509.26452».hsjIndicator_eq_one_iff`,
  `Papers.«arxiv-2509.26452».hsjIndicator_eq_zero_iff`,
  `Papers.«arxiv-2509.26452».hsjWeights_eq_sum`,
  `Papers.«arxiv-2509.26452».hsjWeights_nonneg`,
  `Papers.«arxiv-2509.26452».hsjWeights_le`,
  `Papers.«arxiv-2509.26452».hsjRelWeights_eq_sum`,
  `Papers.«arxiv-2509.26452».hsjRelWeights_nonneg`,
  `Papers.«arxiv-2509.26452».hsjRelWeights_le`,
  `Papers.«arxiv-2509.26452».LinearProgram.isMGAOptimal_single_eq_sInf`,
  `Papers.«arxiv-2509.26452».LinearProgram.isMGAOptimal_neg_single_eq_sSup`,
  `Papers.«arxiv-2509.26452».LinearProgram.exists_isMGAOptimal_of_isCompact`,
  `Papers.«arxiv-2509.26452».LinearProgram.exists_vmm_bounds_of_isCompact`.
- **Non-degenerate 2D benchmark witness**:
  `Papers.«arxiv-2509.26452».benchmarkEnergyLP`,
  `Papers.«arxiv-2509.26452».benchmarkProj`,
  `Papers.«arxiv-2509.26452».benchmarkInnerPts`,
  `Papers.«arxiv-2509.26452».benchmarkOuter`,
  `Papers.«arxiv-2509.26452».benchmarkEnergyLP_isOptimal`,
  `Papers.«arxiv-2509.26452».benchmarkEnergyLP_projected_sandwich`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.26452`, 2025-11-19):
- Section 2.2 (`\label{eq:MGA}`): supporting hyperplane property of MGA solutions and VMM
  coordinate extremes.
- Section 3.2.1 & Section 3.2.2 Step 1 (`\label{eq: def-OA}`, `\label{eq:under-approx-cost}`):
  outer halfspace polyhedrality, coordinate box halfspace family, and cost under-approximation
  cut.
- Appendix B.1 (`\label{eq: elem-wise-indicator}`): closed-form sum representations and bounds for
  `hsjIndicator`, `hsjWeights`, and `hsjRelWeights`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2509_26452

/-! ### 0. Private Continuity and Affine Helpers -/

section Helpers

private def dotCLM {n : ℕ} (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ j : Fin n, v j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j

@[simp]
private lemma dotCLM_apply {n : ℕ} (v x : Fin n → ℝ) : dotCLM v x = v ⬝ᵥ x := by
  simp [dotCLM, dotProduct]

private def affineHalfspaceMap {n : ℕ} (v : Fin n → ℝ) (rhs : ℝ) : (Fin n → ℝ) →ᴬ[ℝ] ℝ :=
  (dotCLM v).toContinuousAffineMap - ContinuousAffineMap.const ℝ (Fin n → ℝ) rhs

@[simp]
private lemma affineHalfspaceMap_apply {n : ℕ} (v : Fin n → ℝ) (rhs : ℝ) (x : Fin n → ℝ) :
    affineHalfspaceMap v rhs x = v ⬝ᵥ x - rhs :=
  by simp [affineHalfspaceMap]

private lemma continuous_dotProduct_right {n : ℕ} (w : Fin n → ℝ) :
    Continuous (fun z : Fin n → ℝ ↦ w ⬝ᵥ z) := by
  have h : (fun z : Fin n → ℝ ↦ w ⬝ᵥ z) = dotCLM w := by
    ext z
    simp
  rw [h]
  exact (dotCLM w).continuous

private lemma single_dotProduct_real {n : ℕ} (j : Fin n) (a : ℝ) (v : Fin n → ℝ) :
    Pi.single j a ⬝ᵥ v = a * v j := by
  simp [dotProduct, Pi.single_apply]

end Helpers

/-! ### 1. Outer Polyhedral Approximation, MGA Cuts, and Step 1 Initial Bounds -/

namespace HalfspaceFamily

/-- Every `H.outerApprox` is a convex polyhedron in `Fin n_z → ℝ`. -/
theorem isConvexPolyhedron_outerApprox {n_O n_z : ℕ} (H : HalfspaceFamily n_O n_z) :
    TauCeti.IsConvexPolyhedron H.outerApprox := by
  let g : Fin n_O → ((Fin n_z → ℝ) →ᴬ[ℝ] ℝ) :=
    fun i ↦ affineHalfspaceMap (H.normal i) (H.normal i ⬝ᵥ H.anchor i)
  have hset : H.outerApprox = {z | ∀ i, g i z ≤ 0} := by
    ext z
    simp [g, dotProduct_sub]
  rw [hset]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- Every outer approximation `H.outerApprox` is convex. -/
theorem convex_outerApprox {n_O n_z : ℕ} (H : HalfspaceFamily n_O n_z) :
    Convex ℝ H.outerApprox :=
  H.isConvexPolyhedron_outerApprox.convex

/-- Every outer approximation `H.outerApprox` is closed. -/
theorem isClosed_outerApprox {n_O n_z : ℕ} (H : HalfspaceFamily n_O n_z) :
    IsClosed H.outerApprox :=
  H.isConvexPolyhedron_outerApprox.isClosed

end HalfspaceFamily

section MGACutsAndStep1

/-- Supporting hyperplane theorem for MGA solutions: if `z_i` minimizes `w ⬝ᵥ z` over
`P.projectedNearOptimalSet S vStar ε`, then `-w` is an outward normal at `z_i`, so
`(-w) ⬝ᵥ (z - z_i) ≤ 0` for all `z ∈ P.projectedNearOptimalSet S vStar ε`. -/
theorem LinearProgram.isMGAOptimal_supporting_hyperplane {n_x n_i n_e n_z : ℕ}
    (P : LinearProgram n_x n_i n_e) (S : Matrix (Fin n_z) (Fin n_x) ℝ)
    {vStar ε : ℝ} {w z_i : Fin n_z → ℝ} (hMGA : P.IsMGAOptimal S vStar ε w z_i)
    {z : Fin n_z → ℝ} (hz : z ∈ P.projectedNearOptimalSet S vStar ε) :
    (-w) ⬝ᵥ (z - z_i) ≤ 0 := by
  rw [LinearProgram.isMGAOptimal_iff] at hMGA
  have hle : w ⬝ᵥ z_i ≤ w ⬝ᵥ z := hMGA.2 z hz
  rw [neg_dotProduct, dotProduct_sub]
  linarith

/-- Appending the MGA supporting hyperplane `(-w) ⬝ᵥ (z - z_i) ≤ 0` preserves outer containment
of `P.projectedNearOptimalSet S vStar ε`. -/
theorem LinearProgram.projectedNearOptimalSet_subset_outerApprox_appendCut {n_x n_i n_e n_O n_z : ℕ}
    (P : LinearProgram n_x n_i n_e) (S : Matrix (Fin n_z) (Fin n_x) ℝ)
    {vStar ε : ℝ} {H : HalfspaceFamily n_O n_z}
    (hH : P.projectedNearOptimalSet S vStar ε ⊆ H.outerApprox)
    {w z_i : Fin n_z → ℝ} (hMGA : P.IsMGAOptimal S vStar ε w z_i) :
    P.projectedNearOptimalSet S vStar ε ⊆ (H.appendCut (-w) z_i).outerApprox := by
  rw [HalfspaceFamily.outerApprox_appendCut]
  refine Set.subset_inter hH fun z hz ↦ ?_
  exact P.isMGAOptimal_supporting_hyperplane S hMGA hz

/-- Explicit `HalfspaceFamily` representing coordinate box bounds `lb ≤ z ≤ ub` in `ℝ^{n_z}`
via `Fin.append`: the first `n_z` rows enforce `lb j ≤ z j` with outward normal `-e_j` and
anchor `lb`, and the remaining `n_z` rows enforce `z j ≤ ub j` with outward normal `e_j` and
anchor `ub`. -/
def boxHalfspaceFamily {n_z : ℕ} (lb ub : Fin n_z → ℝ) :
    HalfspaceFamily (n_z + n_z) n_z where
  normal := Fin.append (fun j ↦ Pi.single j (-1)) (fun j ↦ Pi.single j 1)
  anchor := Fin.append (fun _ ↦ lb) (fun _ ↦ ub)

lemma boxHalfspaceFamily_def {n_z : ℕ} (lb ub : Fin n_z → ℝ) :
    boxHalfspaceFamily lb ub =
      ⟨Fin.append (fun j ↦ Pi.single j (-1)) (fun j ↦ Pi.single j 1),
        Fin.append (fun _ ↦ lb) (fun _ ↦ ub)⟩ :=
  rfl

@[simp]
lemma boxHalfspaceFamily_normal_castAdd {n_z : ℕ} (lb ub : Fin n_z → ℝ) (j : Fin n_z) :
    (boxHalfspaceFamily lb ub).normal (Fin.castAdd n_z j) = Pi.single j (-1) :=
  Fin.append_left (fun j ↦ Pi.single j (-1)) (fun j ↦ Pi.single j 1) j

@[simp]
lemma boxHalfspaceFamily_normal_addNat {n_z : ℕ} (lb ub : Fin n_z → ℝ) (j : Fin n_z) :
    (boxHalfspaceFamily lb ub).normal (Fin.addNat j n_z) = Pi.single j 1 := by
  rw [← Fin.natAdd_eq_addNat]
  exact Fin.append_right (fun j ↦ Pi.single j (-1)) (fun j ↦ Pi.single j 1) j

lemma boxHalfspaceFamily_normal_natAdd {n_z : ℕ} (lb ub : Fin n_z → ℝ) (j : Fin n_z) :
    (boxHalfspaceFamily lb ub).normal (Fin.natAdd n_z j) = Pi.single j 1 :=
  Fin.append_right (fun j ↦ Pi.single j (-1)) (fun j ↦ Pi.single j 1) j

@[simp]
lemma boxHalfspaceFamily_anchor_castAdd {n_z : ℕ} (lb ub : Fin n_z → ℝ) (j : Fin n_z) :
    (boxHalfspaceFamily lb ub).anchor (Fin.castAdd n_z j) = lb :=
  Fin.append_left (fun _ ↦ lb) (fun _ ↦ ub) j

@[simp]
lemma boxHalfspaceFamily_anchor_addNat {n_z : ℕ} (lb ub : Fin n_z → ℝ) (j : Fin n_z) :
    (boxHalfspaceFamily lb ub).anchor (Fin.addNat j n_z) = ub := by
  rw [← Fin.natAdd_eq_addNat]
  exact Fin.append_right (fun _ ↦ lb) (fun _ ↦ ub) j

lemma boxHalfspaceFamily_anchor_natAdd {n_z : ℕ} (lb ub : Fin n_z → ℝ) (j : Fin n_z) :
    (boxHalfspaceFamily lb ub).anchor (Fin.natAdd n_z j) = ub :=
  Fin.append_right (fun _ ↦ lb) (fun _ ↦ ub) j

/-- The outer approximation cut out by `boxHalfspaceFamily lb ub` is the coordinate box
`Set.Icc lb ub`. -/
@[simp]
theorem outerApprox_boxHalfspaceFamily {n_z : ℕ} (lb ub : Fin n_z → ℝ) :
    (boxHalfspaceFamily lb ub).outerApprox = Set.Icc lb ub := by
  ext z
  rw [HalfspaceFamily.mem_outerApprox_iff, Fin.forall_fin_add]
  simp only [boxHalfspaceFamily_normal_castAdd, boxHalfspaceFamily_normal_natAdd,
    boxHalfspaceFamily_anchor_castAdd, boxHalfspaceFamily_anchor_natAdd,
    single_dotProduct_real, neg_one_mul, one_mul, Pi.sub_apply, neg_sub, sub_nonpos,
    Set.mem_Icc, Pi.le_def]

/-- Every box outer approximation `(boxHalfspaceFamily lb ub).outerApprox` is compact. -/
theorem isCompact_outerApprox_boxHalfspaceFamily {n_z : ℕ} (lb ub : Fin n_z → ℝ) :
    IsCompact (boxHalfspaceFamily lb ub).outerApprox := by
  rw [outerApprox_boxHalfspaceFamily, ← Set.pi_univ_Icc]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- If every projected near-optimal point lies within `[lb, ub]`, then
`P.projectedNearOptimalSet S vStar ε` is contained in `(boxHalfspaceFamily lb ub).outerApprox`. -/
theorem LinearProgram.projectedNearOptimalSet_subset_outerApprox_boxHalfspaceFamily
    {n_x n_i n_e n_z : ℕ} (P : LinearProgram n_x n_i n_e)
    (S : Matrix (Fin n_z) (Fin n_x) ℝ) (vStar ε : ℝ) (lb ub : Fin n_z → ℝ)
    (hbounds : ∀ z ∈ P.projectedNearOptimalSet S vStar ε, lb ≤ z ∧ z ≤ ub) :
    P.projectedNearOptimalSet S vStar ε ⊆ (boxHalfspaceFamily lb ub).outerApprox := by
  rw [outerApprox_boxHalfspaceFamily]
  exact hbounds

/-- Step 1 cost under-approximation inequality: if `c_under ⬝ᵥ (S *ᵥ x) ≤ P.cost ⬝ᵥ x` on
`P.feasibleSet`, then every `z ∈ P.projectedNearOptimalSet S vStar ε` satisfies
`c_under ⬝ᵥ z ≤ vStar * (1 + ε)`. -/
theorem LinearProgram.underApproxCost_le_of_mem_projectedNearOptimalSet
    {n_x n_i n_e n_z : ℕ} (P : LinearProgram n_x n_i n_e)
    (S : Matrix (Fin n_z) (Fin n_x) ℝ) {vStar ε : ℝ} {c_under : Fin n_z → ℝ}
    (hunder : ∀ x ∈ P.feasibleSet, c_under ⬝ᵥ (S *ᵥ x) ≤ P.cost ⬝ᵥ x)
    {z : Fin n_z → ℝ} (hz : z ∈ P.projectedNearOptimalSet S vStar ε) :
    c_under ⬝ᵥ z ≤ vStar * (1 + ε) := by
  rw [LinearProgram.mem_projectedNearOptimalSet_iff] at hz
  obtain ⟨x, rfl, hx⟩ := hz
  rw [LinearProgram.mem_nearOptimalSet_iff] at hx
  exact (hunder x ((LinearProgram.mem_feasibleSet_iff P).mpr hx.1)).trans hx.2

/-- Step 1 centered cost under-approximation bound: when `c_under ⬝ᵥ zStar = vStar`, every
`z ∈ P.projectedNearOptimalSet S vStar ε` satisfies `c_under ⬝ᵥ (z - zStar) ≤ vStar * ε`. -/
theorem LinearProgram.underApproxCost_sub_le_of_mem_projectedNearOptimalSet
    {n_x n_i n_e n_z : ℕ} (P : LinearProgram n_x n_i n_e)
    (S : Matrix (Fin n_z) (Fin n_x) ℝ) {vStar ε : ℝ} {c_under zStar : Fin n_z → ℝ}
    (hunder : ∀ x ∈ P.feasibleSet, c_under ⬝ᵥ (S *ᵥ x) ≤ P.cost ⬝ᵥ x)
    (hzStar : c_under ⬝ᵥ zStar = vStar)
    {z : Fin n_z → ℝ} (hz : z ∈ P.projectedNearOptimalSet S vStar ε) :
    c_under ⬝ᵥ (z - zStar) ≤ vStar * ε := by
  have hle := P.underApproxCost_le_of_mem_projectedNearOptimalSet S hunder hz
  rw [dotProduct_sub, hzStar]
  linarith

/-- Appending the Step 1 cost under-approximation cut anchored at `(1 + ε) • zStar` preserves
outer containment of `P.projectedNearOptimalSet S vStar ε`. -/
theorem LinearProgram.projectedNearOptimalSet_subset_outerApprox_appendCut_underApproxCost
    {n_x n_i n_e n_O n_z : ℕ} (P : LinearProgram n_x n_i n_e)
    (S : Matrix (Fin n_z) (Fin n_x) ℝ) {vStar ε : ℝ} {H : HalfspaceFamily n_O n_z}
    (hH : P.projectedNearOptimalSet S vStar ε ⊆ H.outerApprox)
    {c_under zStar : Fin n_z → ℝ}
    (hunder : ∀ x ∈ P.feasibleSet, c_under ⬝ᵥ (S *ᵥ x) ≤ P.cost ⬝ᵥ x)
    (hzStar : c_under ⬝ᵥ zStar = vStar) :
    P.projectedNearOptimalSet S vStar ε ⊆
      (H.appendCut c_under ((1 + ε) • zStar)).outerApprox := by
  rw [HalfspaceFamily.outerApprox_appendCut]
  refine Set.subset_inter hH fun z hz ↦ ?_
  have hle := P.underApproxCost_le_of_mem_projectedNearOptimalSet S hunder hz
  rw [Set.mem_ofPred_eq, dotProduct_sub, dotProduct_smul, smul_eq_mul, hzStar]
  linarith

end MGACutsAndStep1

/-! ### 2. MGA Weighting Schemes (Appendix B.1) and VMM Extreme Bounds -/

section MGAWeightsAndVMM

/-- Every coordinate of `hsjIndicator z` is nonnegative. -/
lemma hsjIndicator_nonneg {n_z : ℕ} (z : Fin n_z → ℝ) (j : Fin n_z) :
    0 ≤ hsjIndicator z j := by
  rw [hsjIndicator_apply]
  split_ifs <;> norm_num

/-- Every coordinate of `hsjIndicator z` is at most `1`. -/
lemma hsjIndicator_le_one {n_z : ℕ} (z : Fin n_z → ℝ) (j : Fin n_z) :
    hsjIndicator z j ≤ 1 := by
  rw [hsjIndicator_apply]
  split_ifs <;> norm_num

/-- `hsjIndicator z j = 1` if and only if `z j ≠ 0`. -/
lemma hsjIndicator_eq_one_iff {n_z : ℕ} (z : Fin n_z → ℝ) (j : Fin n_z) :
    hsjIndicator z j = 1 ↔ z j ≠ 0 := by
  rw [hsjIndicator_apply]
  split_ifs with h <;> simp [h]

/-- `hsjIndicator z j = 0` if and only if `z j = 0`. -/
lemma hsjIndicator_eq_zero_iff {n_z : ℕ} (z : Fin n_z → ℝ) (j : Fin n_z) :
    hsjIndicator z j = 0 ↔ z j = 0 := by
  rw [hsjIndicator_apply]
  split_ifs with h
  · simp [h]
  · simp [not_not.mp h]

/-- Closed-form sum representation of the sequential HSJ weight vector at step `k`. -/
theorem hsjWeights_eq_sum {n_z : ℕ} (zSeq : ℕ → Fin n_z → ℝ) (k : ℕ) (j : Fin n_z) :
    hsjWeights zSeq k j = ∑ t ∈ Finset.range (k + 1), hsjIndicator (zSeq t) j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hsjWeights_succ, Pi.add_apply, ih, Finset.sum_range_succ (n := k + 1)]

/-- Every coordinate of `hsjWeights zSeq k` is nonnegative. -/
theorem hsjWeights_nonneg {n_z : ℕ} (zSeq : ℕ → Fin n_z → ℝ) (k : ℕ) (j : Fin n_z) :
    0 ≤ hsjWeights zSeq k j := by
  rw [hsjWeights_eq_sum]
  exact Finset.sum_nonneg fun t _ ↦ hsjIndicator_nonneg (zSeq t) j

/-- Every coordinate of `hsjWeights zSeq k` is bounded above by `(k : ℝ) + 1`. -/
theorem hsjWeights_le {n_z : ℕ} (zSeq : ℕ → Fin n_z → ℝ) (k : ℕ) (j : Fin n_z) :
    hsjWeights zSeq k j ≤ (k : ℝ) + 1 := by
  rw [hsjWeights_eq_sum]
  calc
    ∑ t ∈ Finset.range (k + 1), hsjIndicator (zSeq t) j
        ≤ ∑ _t ∈ Finset.range (k + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun t _ ↦ hsjIndicator_le_one (zSeq t) j
    _ = (k : ℝ) + 1 := by simp

/-- Closed-form sum representation of the sequential HSJ-rel weight vector at step `k`. -/
theorem hsjRelWeights_eq_sum {n_z : ℕ} (zMax : Fin n_z → ℝ) (zSeq : ℕ → Fin n_z → ℝ)
    (k : ℕ) (j : Fin n_z) :
    hsjRelWeights zMax zSeq k j = ∑ t ∈ Finset.range (k + 1), zSeq t j / zMax j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hsjRelWeights_succ, Pi.add_apply, ih, Finset.sum_range_succ (n := k + 1)]

/-- Nonnegativity of `hsjRelWeights zMax zSeq k j` when iterates are nonnegative and
`0 < zMax j`. -/
theorem hsjRelWeights_nonneg {n_z : ℕ} {zMax : Fin n_z → ℝ} {zSeq : ℕ → Fin n_z → ℝ}
    {k : ℕ} {j : Fin n_z} (hz : ∀ t ≤ k, 0 ≤ zSeq t j) (hzMax : 0 < zMax j) :
    0 ≤ hsjRelWeights zMax zSeq k j := by
  rw [hsjRelWeights_eq_sum]
  refine Finset.sum_nonneg fun t ht ↦ ?_
  have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  exact div_nonneg (hz t htk) hzMax.le

/-- Upper bound `hsjRelWeights zMax zSeq k j ≤ k + 1` when `zSeq t j ≤ zMax j` for `t ≤ k` and
`0 < zMax j`. -/
theorem hsjRelWeights_le {n_z : ℕ} {zMax : Fin n_z → ℝ} {zSeq : ℕ → Fin n_z → ℝ}
    {k : ℕ} {j : Fin n_z} (hz : ∀ t ≤ k, zSeq t j ≤ zMax j) (hzMax : 0 < zMax j) :
    hsjRelWeights zMax zSeq k j ≤ (k : ℝ) + 1 := by
  rw [hsjRelWeights_eq_sum]
  calc
    ∑ t ∈ Finset.range (k + 1), zSeq t j / zMax j
        ≤ ∑ _t ∈ Finset.range (k + 1), (1 : ℝ) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          exact (div_le_one hzMax).mpr (hz t htk)
    _ = (k : ℝ) + 1 := by simp

/-- VMM minimization with weight `Pi.single j 1` attains the componentwise infimum of coordinate
`j` over `P.projectedNearOptimalSet S vStar ε`. -/
theorem LinearProgram.isMGAOptimal_single_eq_sInf {n_x n_i n_e n_z : ℕ}
    (P : LinearProgram n_x n_i n_e) (S : Matrix (Fin n_z) (Fin n_x) ℝ)
    {vStar ε : ℝ} (j : Fin n_z) {zMin : Fin n_z → ℝ}
    (hmin : P.IsMGAOptimal S vStar ε (Pi.single j 1) zMin) :
    zMin j = sInf ((fun z : Fin n_z → ℝ ↦ z j) '' P.projectedNearOptimalSet S vStar ε) := by
  rw [LinearProgram.isMGAOptimal_iff] at hmin
  obtain ⟨hzMin, hle⟩ := hmin
  have hcoord : ∀ z ∈ P.projectedNearOptimalSet S vStar ε, zMin j ≤ z j := by
    intro z hz
    have hdot := hle z hz
    simpa only [single_dotProduct_real, one_mul] using hdot
  apply le_antisymm
  · refine le_csInf ⟨zMin j, zMin, hzMin, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hcoord z hz
  · refine csInf_le ⟨zMin j, ?_⟩ ⟨zMin, hzMin, rfl⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hcoord z hz

/-- VMM maximization with weight `-Pi.single j 1` attains the componentwise supremum of
coordinate `j` over `P.projectedNearOptimalSet S vStar ε`. -/
theorem LinearProgram.isMGAOptimal_neg_single_eq_sSup {n_x n_i n_e n_z : ℕ}
    (P : LinearProgram n_x n_i n_e) (S : Matrix (Fin n_z) (Fin n_x) ℝ)
    {vStar ε : ℝ} (j : Fin n_z) {zMax : Fin n_z → ℝ}
    (hmax : P.IsMGAOptimal S vStar ε (-Pi.single j 1) zMax) :
    zMax j = sSup ((fun z : Fin n_z → ℝ ↦ z j) '' P.projectedNearOptimalSet S vStar ε) := by
  rw [LinearProgram.isMGAOptimal_iff] at hmax
  obtain ⟨hzMax, hle⟩ := hmax
  have hcoord : ∀ z ∈ P.projectedNearOptimalSet S vStar ε, z j ≤ zMax j := by
    intro z hz
    have hdot := hle z hz
    simp only [neg_dotProduct, single_dotProduct_real, one_mul, neg_le_neg_iff] at hdot
    exact hdot
  apply le_antisymm
  · refine le_csSup ⟨zMax j, ?_⟩ ⟨zMax, hzMax, rfl⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hcoord z hz
  · refine csSup_le ⟨zMax j, zMax, hzMax, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hcoord z hz

/-- Existence of an MGA-optimal solution for any weight vector `w` whenever
`P.projectedNearOptimalSet S vStar ε` is nonempty and compact. -/
theorem LinearProgram.exists_isMGAOptimal_of_isCompact {n_x n_i n_e n_z : ℕ}
    (P : LinearProgram n_x n_i n_e) (S : Matrix (Fin n_z) (Fin n_x) ℝ) {vStar ε : ℝ}
    (hne : (P.projectedNearOptimalSet S vStar ε).Nonempty)
    (hK : IsCompact (P.projectedNearOptimalSet S vStar ε)) (w : Fin n_z → ℝ) :
    ∃ z, P.IsMGAOptimal S vStar ε w z := by
  obtain ⟨z, hz, hmin⟩ :=
    hK.exists_isMinOn hne (continuous_dotProduct_right w).continuousOn
  refine ⟨z, ?_⟩
  rw [LinearProgram.isMGAOptimal_iff]
  exact ⟨hz, fun z' hz' ↦ hmin hz'⟩

/-- Variable Min/Max (VMM) extreme bound theorem: on any nonempty compact projected near-optimal
space, MGA optimization with `±Pi.single j 1` attains the exact componentwise `sInf` and `sSup`,
yielding the tightest coordinate box enclosing `P.projectedNearOptimalSet S vStar ε`. -/
theorem LinearProgram.exists_vmm_bounds_of_isCompact {n_x n_i n_e n_z : ℕ}
    (P : LinearProgram n_x n_i n_e) (S : Matrix (Fin n_z) (Fin n_x) ℝ) {vStar ε : ℝ}
    (hne : (P.projectedNearOptimalSet S vStar ε).Nonempty)
    (hK : IsCompact (P.projectedNearOptimalSet S vStar ε)) :
    ∃ lb ub : Fin n_z → ℝ,
      (∀ j, ∃ zMin, P.IsMGAOptimal S vStar ε (Pi.single j 1) zMin ∧ zMin j = lb j) ∧
      (∀ j, ∃ zMax, P.IsMGAOptimal S vStar ε (-Pi.single j 1) zMax ∧ zMax j = ub j) ∧
      (∀ j, lb j = sInf ((fun z : Fin n_z → ℝ ↦ z j) ''
        P.projectedNearOptimalSet S vStar ε)) ∧
      (∀ j, ub j = sSup ((fun z : Fin n_z → ℝ ↦ z j) ''
        P.projectedNearOptimalSet S vStar ε)) ∧
      P.projectedNearOptimalSet S vStar ε ⊆ (boxHalfspaceFamily lb ub).outerApprox := by
  choose zMin hzMin using
    fun j : Fin n_z ↦ P.exists_isMGAOptimal_of_isCompact S hne hK (Pi.single j 1)
  choose zMax hzMax using
    fun j : Fin n_z ↦ P.exists_isMGAOptimal_of_isCompact S hne hK (-Pi.single j 1)
  refine ⟨fun j ↦ zMin j j, fun j ↦ zMax j j,
    fun j ↦ ⟨zMin j, hzMin j, rfl⟩,
    fun j ↦ ⟨zMax j, hzMax j, rfl⟩,
    fun j ↦ P.isMGAOptimal_single_eq_sInf S j (hzMin j),
    fun j ↦ P.isMGAOptimal_neg_single_eq_sSup S j (hzMax j), ?_⟩
  refine P.projectedNearOptimalSet_subset_outerApprox_boxHalfspaceFamily S vStar ε _ _ ?_
  intro z hz
  constructor <;> intro j
  · have hminj := hzMin j
    rw [LinearProgram.isMGAOptimal_iff] at hminj
    have hdot := hminj.2 z hz
    simpa only [single_dotProduct_real, one_mul] using hdot
  · have hmaxj := hzMax j
    rw [LinearProgram.isMGAOptimal_iff] at hmaxj
    have hdot := hmaxj.2 z hz
    simp only [neg_dotProduct, single_dotProduct_real, one_mul, neg_le_neg_iff] at hdot
    exact hdot

end MGAWeightsAndVMM

/-! ### 3. Concrete Non-Degenerate 2D Benchmark Witness -/

section BenchmarkWitness

/-- Concrete 3-variable, 6-inequality, 1-equality energy-system linear program with capacities
`0 ≤ x₀ ≤ 4`, `0 ≤ x₁ ≤ 4`, dispatch `0 ≤ x₂ ≤ 2`, demand balance `x₀ + x₁ + x₂ = 4`, and
positive linear cost `2 x₀ + 3 x₁ + x₂`. -/
def benchmarkEnergyLP : LinearProgram 3 6 1 where
  ineqMat := Matrix.of fun i j ↦
    if i.val / 2 = j.val then (if i.val % 2 = 0 then -1 else 1) else 0
  ineqRhs := ![0, 4, 0, 4, 0, 2]
  eqMat := Matrix.of fun _ _ ↦ 1
  eqRhs := ![4]
  cost := ![2, 3, 1]

/-- Exploratory projection matrix `(x₀, x₁, x₂) ↦ (x₀, x₁)`. -/
def benchmarkProj : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then 1 else 0

/-- Initial 3-point inner-approximation vertices `![2, 0]`, `![4, 0]`, `![0, 2]` in `ℝ²`. -/
def benchmarkInnerPts : Fin 3 → (Fin 2 → ℝ) :=
  ![![2, 0], ![4, 0], ![0, 2]]

/-- Initial outer polyhedron combining box bounds `[0, 4] × [0, 4]` with the MGA supporting cut
`z₀ + 2 z₁ ≤ 5` at `![3, 1]`. -/
def benchmarkOuter : HalfspaceFamily 5 2 :=
  (boxHalfspaceFamily ![0, 0] ![4, 4]).appendCut ![1, 2] ![3, 1]

@[simp] theorem benchmarkEnergyLP_ineqMat :
    benchmarkEnergyLP.ineqMat = Matrix.of fun i j ↦
      if i.val / 2 = j.val then (if i.val % 2 = 0 then -1 else 1) else 0 := rfl

@[simp] theorem benchmarkEnergyLP_ineqRhs : benchmarkEnergyLP.ineqRhs = ![0, 4, 0, 4, 0, 2] := rfl

@[simp] theorem benchmarkEnergyLP_eqMat : benchmarkEnergyLP.eqMat = Matrix.of fun _ _ ↦ 1 := rfl

@[simp] theorem benchmarkEnergyLP_eqRhs : benchmarkEnergyLP.eqRhs = ![4] := rfl

@[simp] theorem benchmarkEnergyLP_cost : benchmarkEnergyLP.cost = ![2, 3, 1] := rfl

@[simp] theorem benchmarkProj_apply (i : Fin 2) (j : Fin 3) :
    benchmarkProj i j = if i.val = j.val then 1 else 0 := rfl

theorem benchmarkOuter_def :
    benchmarkOuter = (boxHalfspaceFamily ![0, 0] ![4, 4]).appendCut ![1, 2] ![3, 1] := rfl

private lemma cons3_zero (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := rfl

private lemma cons3_one (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl

private lemma cons3_two (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

private lemma cons2_zero (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 0 = a := rfl

private lemma cons2_one (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 1 = b := rfl

private lemma benchmarkEnergyLP_isFeasible_iff (x : Fin 3 → ℝ) :
    benchmarkEnergyLP.IsFeasible x ↔
      0 ≤ x 0 ∧ x 0 ≤ 4 ∧ 0 ≤ x 1 ∧ x 1 ≤ 4 ∧ 0 ≤ x 2 ∧ x 2 ≤ 2 ∧
        x 0 + x 1 + x 2 = 4 := by
  rw [LinearProgram.isFeasible_iff]
  have hineq : benchmarkEnergyLP.ineqMat *ᵥ x ≤ benchmarkEnergyLP.ineqRhs ↔
      0 ≤ x 0 ∧ x 0 ≤ 4 ∧ 0 ≤ x 1 ∧ x 1 ≤ 4 ∧ 0 ≤ x 2 ∧ x 2 ≤ 2 := by
    rw [Pi.le_def, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
      Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_zero]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      benchmarkEnergyLP, and_true]
    norm_num
  have heq : benchmarkEnergyLP.eqMat *ᵥ x = benchmarkEnergyLP.eqRhs ↔ x 0 + x 1 + x 2 = 4 := by
    rw [funext_iff, Fin.forall_fin_one]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, benchmarkEnergyLP]
    norm_num
  rw [hineq, heq]
  simp [and_assoc]

private lemma benchmarkEnergyLP_cost_apply (x : Fin 3 → ℝ) :
    benchmarkEnergyLP.cost ⬝ᵥ x = 2 * x 0 + 3 * x 1 + x 2 := by
  simp only [dotProduct, Fin.sum_univ_three, benchmarkEnergyLP]
  norm_num

private lemma benchmarkProj_mulVec (x : Fin 3 → ℝ) :
    benchmarkProj *ᵥ x = ![x 0, x 1] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, benchmarkProj]

private lemma benchmark_mem_projected_iff (z : Fin 2 → ℝ) :
    z ∈ benchmarkEnergyLP.projectedNearOptimalSet benchmarkProj 6 (1 / 2) ↔
      0 ≤ z 0 ∧ z 0 ≤ 4 ∧ 0 ≤ z 1 ∧ z 1 ≤ 4 ∧
        2 ≤ z 0 + z 1 ∧ z 0 + z 1 ≤ 4 ∧ z 0 + 2 * z 1 ≤ 5 := by
  rw [LinearProgram.mem_projectedNearOptimalSet_iff]
  constructor
  · rintro ⟨x, rfl, hx⟩
    rw [LinearProgram.mem_nearOptimalSet_iff] at hx
    obtain ⟨hx0, hx0', hx1, hx1', hx2, hx2', hsum⟩ :=
      (benchmarkEnergyLP_isFeasible_iff x).mp hx.1
    have hcost : 2 * x 0 + 3 * x 1 + x 2 ≤ 9 := by
      have hc := hx.2
      rw [benchmarkEnergyLP_cost_apply] at hc
      linarith
    have hmul : (benchmarkProj *ᵥ x) 0 = x 0 ∧ (benchmarkProj *ᵥ x) 1 = x 1 := by
      rw [benchmarkProj_mulVec]
      exact ⟨rfl, rfl⟩
    rw [hmul.1, hmul.2]
    exact ⟨hx0, hx0', hx1, hx1', by linarith, by linarith, by linarith⟩
  · rintro ⟨hz0, hz0', hz1, hz1', hsumLo, hsumHi, hbudget⟩
    refine ⟨![z 0, z 1, 4 - z 0 - z 1], ?_, ?_⟩
    · rw [benchmarkProj_mulVec]
      ext i
      fin_cases i <;> rfl
    · rw [LinearProgram.mem_nearOptimalSet_iff]
      refine ⟨(benchmarkEnergyLP_isFeasible_iff _).mpr ?_, ?_⟩
      · simp only [cons3_zero, cons3_one, cons3_two]
        exact ⟨hz0, hz0', hz1, hz1', by linarith, by linarith, by linarith⟩
      · rw [benchmarkEnergyLP_cost_apply]
        simp only [cons3_zero, cons3_one, cons3_two]
        linarith

/-- The benchmark energy-system LP attains positive optimal value `v* = 6` at `![2, 0, 2]`. -/
theorem benchmarkEnergyLP_isOptimal :
    benchmarkEnergyLP.IsOptimal ![2, 0, 2] ∧ benchmarkEnergyLP.optVal = 6 := by
  have hopt : benchmarkEnergyLP.IsOptimal ![2, 0, 2] := by
    rw [LinearProgram.isOptimal_iff]
    refine ⟨(benchmarkEnergyLP_isFeasible_iff _).mpr (by norm_num), fun x' hx' ↦ ?_⟩
    obtain ⟨_, _, hx1, _, _, hx2', hsum⟩ := (benchmarkEnergyLP_isFeasible_iff x').mp hx'
    rw [benchmarkEnergyLP_cost_apply, benchmarkEnergyLP_cost_apply]
    simp only [cons3_zero, cons3_one, cons3_two]
    linarith
  have hv : benchmarkEnergyLP.cost ⬝ᵥ ![2, 0, 2] = 6 := by
    rw [benchmarkEnergyLP_cost_apply]
    norm_num
  exact ⟨hopt, hopt.optVal_eq.trans hv⟩

/-- Non-degeneracy, compactness, convexity, nonempty interior, MGA cut, and strict sandwich
containment `innerApprox benchmarkInnerPts ⊂ projectedNearOptimalSet ⊂ benchmarkOuter.outerApprox`
for the `n_z = 2` benchmark LP at `ε = 1 / 2`. -/
theorem benchmarkEnergyLP_projected_sandwich :
    let Z := benchmarkEnergyLP.projectedNearOptimalSet benchmarkProj 6 (1 / 2)
    Z.Nonempty ∧
      IsCompact Z ∧
      Convex ℝ Z ∧
      (interior Z).Nonempty ∧
      innerApprox benchmarkInnerPts ⊆ Z ∧
      Z ⊆ benchmarkOuter.outerApprox ∧
      benchmarkEnergyLP.IsMGAOptimal benchmarkProj 6 (1 / 2) ![-1, -2] ![3, 1] ∧
      (![3, 1] ∈ Z ∧ ![3, 1] ∉ innerApprox benchmarkInnerPts) ∧
      (![0, 0] ∈ benchmarkOuter.outerApprox ∧ ![0, 0] ∉ Z) := by
  intro Z
  have hne : Z.Nonempty := ⟨![2, 0], (benchmark_mem_projected_iff _).mpr (by norm_num)⟩
  have hKFull : IsCompact (benchmarkEnergyLP.nearOptimalSet 6 (1 / 2)) := by
    refine (isCompact_univ_pi (fun i : Fin 3 ↦
      isCompact_Icc (a := (0 : ℝ)) (b := if i = 2 then 2 else 4))).of_isClosed_subset
      (benchmarkEnergyLP.isClosed_nearOptimalSet 6 (1 / 2)) ?_
    intro x hx
    rw [LinearProgram.mem_nearOptimalSet_iff] at hx
    obtain ⟨hx0, hx0', hx1, hx1', hx2, hx2', _⟩ :=
      (benchmarkEnergyLP_isFeasible_iff x).mp hx.1
    intro i _
    fin_cases i <;> simp [hx0, hx0', hx1, hx1', hx2, hx2']
  have hKZ : IsCompact Z :=
    benchmarkEnergyLP.isCompact_projectedNearOptimalSet_of_isCompact benchmarkProj hKFull
  have hconv : Convex ℝ Z :=
    benchmarkEnergyLP.convex_projectedNearOptimalSet benchmarkProj 6 (1 / 2)
  have hint : (interior Z).Nonempty := by
    let z0 : Fin 2 → ℝ := ![2, 1]
    refine ⟨z0, mem_interior.mpr ⟨Metric.ball z0 (1 / 4), ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩⟩
    intro z hz
    have hdist := (dist_pi_lt_iff (by norm_num)).mp (Metric.mem_ball.mp hz)
    have h0 : |z 0 - z0 0| < 1 / 4 := by simpa only [Real.dist_eq] using hdist 0
    have h1 : |z 1 - z0 1| < 1 / 4 := by simpa only [Real.dist_eq] using hdist 1
    obtain ⟨h0L, h0R⟩ := abs_lt.mp h0
    obtain ⟨h1L, h1R⟩ := abs_lt.mp h1
    simp only [cons2_zero, cons2_one, z0] at h0L h0R h1L h1R
    exact (benchmark_mem_projected_iff z).mpr
      ⟨by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith⟩
  have hInner : innerApprox benchmarkInnerPts ⊆ Z := by
    refine benchmarkEnergyLP.innerApprox_subset_projectedNearOptimalSet benchmarkProj 6 (1 / 2)
      fun i ↦ ?_
    fin_cases i <;> exact (benchmark_mem_projected_iff _).mpr (by norm_num [benchmarkInnerPts])
  have hMGA : benchmarkEnergyLP.IsMGAOptimal benchmarkProj 6 (1 / 2) ![-1, -2] ![3, 1] := by
    rw [LinearProgram.isMGAOptimal_iff]
    refine ⟨(benchmark_mem_projected_iff _).mpr (by norm_num), fun z hz ↦ ?_⟩
    obtain ⟨_, _, _, _, _, _, hbudget⟩ := (benchmark_mem_projected_iff z).mp hz
    simp only [dotProduct, Fin.sum_univ_two, cons2_zero, cons2_one]
    linarith
  have hOuter : Z ⊆ benchmarkOuter.outerApprox := by
    have hbox : Z ⊆ (boxHalfspaceFamily ![0, 0] ![4, 4]).outerApprox := by
      refine benchmarkEnergyLP.projectedNearOptimalSet_subset_outerApprox_boxHalfspaceFamily
        benchmarkProj 6 (1 / 2) ![0, 0] ![4, 4] fun z hz ↦ ?_
      obtain ⟨hz0, hz0', hz1, hz1', _, _, _⟩ := (benchmark_mem_projected_iff z).mp hz
      constructor <;> intro j <;> fin_cases j <;> simp [hz0, hz0', hz1, hz1']
    have hcut := benchmarkEnergyLP.projectedNearOptimalSet_subset_outerApprox_appendCut
      benchmarkProj hbox hMGA
    change Z ⊆ ((boxHalfspaceFamily ![0, 0] ![4, 4]).appendCut ![1, 2] ![3, 1]).outerApprox
    convert hcut using 3
    ext j
    fin_cases j <;> norm_num
  have h31 : ![3, 1] ∈ Z ∧ ![3, 1] ∉ innerApprox benchmarkInnerPts := by
    refine ⟨(benchmark_mem_projected_iff _).mpr (by norm_num), fun hmem ↦ ?_⟩
    rw [mem_innerApprox_iff] at hmem
    obtain ⟨lam, hnonneg, hsum, hcomb⟩ := hmem
    have h0 := congr_fun hcomb 0
    have h1 := congr_fun hcomb 1
    simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      benchmarkInnerPts] at hsum h0 h1
    change lam 0 + lam 1 + lam 2 = 1 at hsum
    change lam 0 * 2 + lam 1 * 4 + lam 2 * 0 = 3 at h0
    change lam 0 * 0 + lam 1 * 0 + lam 2 * 2 = 1 at h1
    have hl0 := hnonneg 0
    have hl1 := hnonneg 1
    have hl2 := hnonneg 2
    linarith
  have h00 : ![0, 0] ∈ benchmarkOuter.outerApprox ∧ ![0, 0] ∉ Z := by
    refine ⟨?_, fun hmem ↦ ?_⟩
    · rw [benchmarkOuter, HalfspaceFamily.outerApprox_appendCut, outerApprox_boxHalfspaceFamily]
      refine ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, ?_⟩
      · fin_cases j <;> norm_num
      · fin_cases j <;> norm_num
      · simp only [Set.mem_ofPred_eq, dotProduct, Fin.sum_univ_two]
        norm_num
    · obtain ⟨_, _, _, _, hsumLo, _, _⟩ := (benchmark_mem_projected_iff _).mp hmem
      norm_num at hsumLo
  exact ⟨hne, hKZ, hconv, hint, hInner, hOuter, hMGA, h31, h00⟩

end BenchmarkWitness

end Papers.arxiv_2509_26452

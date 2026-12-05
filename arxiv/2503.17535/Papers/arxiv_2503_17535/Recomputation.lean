module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owen Melia, Daniel Fortunato, Jeremy
   Hoskins, Rebecca Willett, "Hardware Acceleration for HPS Algorithms in Two and Three
   Dimensions", arXiv:2503.17535, https://arxiv.org/abs/2503.17535v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17535.LocalSolve

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Level HPS Execution, Memory Scaling Laws, and Recomputation Equivalence

Formalization under standard Lean axioms of the multi-level Hierarchical Poincaré--Steklov (HPS)
tree execution, memory-scaling laws, and batched leaf and complete-subtree recomputation strategies
from Sections 3.1, 3.3, 3.4, 4.1, and 4.2 of Melia, Fortunato, Hoskins, and Willett
(`arXiv:2503.17535`):

* **Uniform tree DOFs, interface sizes, and memory scaling** (Sections 3.1, 4.1, 4.2):
  `uniformLeafCount`, `uniformTotalDOFs` (`(2 ^ L * p) ^ d` and Figure 3 `4 ^ (L + 4)` benchmarks),
  2D `S`-matrix entry sum `8 * q ^ 2 * 4 ^ L * L` (`Θ(q^2 n_leaves L)`), 3D `S`-matrix entry sum
  `36 * q ^ 4 * 8 ^ L * (2 ^ L - 1)` (`Θ(q^4 n_leaves 2^L)`), and Table 1 top-level `D` sizes.
* **Multi-level HPS upward/downward passes and recomputation equivalence** (Sections 3.3–3.4, 4.1):
  `HPSLeafProblem` (supporting both DtN and ItI leaf formulations), `HPSMergeOperator`,
  `HPSSolverTree`, `upwardPass`, `downwardPass` (`alg:down_pass`), `fullHPSSolve`, global
  multi-level collocation/interface/Poincaré--Steklov exactness (`fullHPSSolve_global_exactness`)
  with concrete two-leaf DtN and ItI non-vacuity witnesses, batched leaf recomputation
  (`leafRecomputationSolve_eq_fullHPSSolve`, `alg:baseline_recomputation`), and complete-subtree
  recomputation (`subtreeRecomputationSolve_eq_fullHPSSolve`, `alg:our_recomputation`).

## Source correspondence

* `hps_algos.tex` (Sections 3.1, 3.3, 3.4; `alg:merge`,
  `alg:down_pass`).
* `appendix_2D_DtN.tex` (Appendix A.1, `alg:2D_DtN_local`).
* `appendix_2D_ItI.tex` (Appendix B.1, `alg:2D_ItI_local`).
* `hardware_acceleration.tex` (Sections 4.1–4.2;
  `alg:baseline_recomputation`, `alg:our_recomputation`, Figure 3, Table 1).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_17535

open scoped Matrix Polynomial Kronecker

/-! ### Section 1: Uniform Tree DOFs, Merge Interface Sizes, and Memory Scaling Laws -/

/-- Number of leaf elements `n_leaves = 2 ^ (d * L)` in a uniform depth-`L` spatial partition in
dimension `d` (`hps_algos.tex:53`). -/
def uniformLeafCount (d L : ℕ) : ℕ := 2 ^ (d * L)
theorem uniformLeafCount_def (d L : ℕ) : uniformLeafCount d L = 2 ^ (d * L) := rfl
@[simp, grind =] theorem uniformLeafCount_apply (d L : ℕ) :
    uniformLeafCount d L = 2 ^ (d * L) := rfl

/-- Uniform 2D quadtree (`4 ^ L`) and 3D octree (`8 ^ L`) leaf counts. -/
theorem uniformLeafCount_two (L : ℕ) : uniformLeafCount 2 L = 4 ^ L := by
  rw [uniformLeafCount_def, pow_mul]; norm_num

/-- Uniform 3D octree leaf count `8 ^ L`. -/
theorem uniformLeafCount_three (L : ℕ) : uniformLeafCount 3 L = 8 ^ L := by
  rw [uniformLeafCount_def, pow_mul]; norm_num

/-- Total CGL collocation degrees of freedom `N = n_leaves * p ^ d` on a uniform depth-`L` tree
(`hps_algos.tex:61`). -/
def uniformTotalDOFs (d p L : ℕ) : ℕ := uniformLeafCount d L * p ^ d
theorem uniformTotalDOFs_def (d p L : ℕ) : uniformTotalDOFs d p L = uniformLeafCount d L * p ^ d :=
  rfl
@[simp, grind =] theorem uniformTotalDOFs_apply (d p L : ℕ) :
    uniformTotalDOFs d p L = uniformLeafCount d L * p ^ d := rfl

/-- Exact power law `N = (2 ^ L * p) ^ d` (`hps_algos.tex:61`). -/
theorem uniformTotalDOFs_eq_pow (d p L : ℕ) : uniformTotalDOFs d p L = (2 ^ L * p) ^ d := by
  rw [uniformTotalDOFs_def, uniformLeafCount_def, mul_pow, ← pow_mul, mul_comm d L]

/-- Figure 3 (`fig:recomputation_results`, `hardware_acceleration.tex:271`) DOF formula
`N = 4 ^ (L + 4)` for `d = 2, p = 16`. -/
theorem uniformTotalDOFs_two_sixteen (L : ℕ) : uniformTotalDOFs 2 16 L = 4 ^ (L + 4) := by
  rw [uniformTotalDOFs_def, uniformLeafCount_two, pow_add]; ring

/-- Exact DOF counts from Figure 3 (`hardware_acceleration.tex:253-271`) at `L = 6, 7, 8, 9`. -/
theorem uniformTotalDOFs_fig3_benchmarks :
    uniformTotalDOFs 2 16 6 = 1048576 ∧ uniformTotalDOFs 2 16 7 = 4194304 ∧
      uniformTotalDOFs 2 16 8 = 16777216 ∧ uniformTotalDOFs 2 16 9 = 67108864 := by
  simp only [uniformTotalDOFs_two_sixteen]; norm_num

/-- Interior merge-interface size `4 * q * 2 ^ ℓ` in 2D (`hardware_acceleration.tex:285`). -/
def dtn2DInterfaceSize (q ℓ : ℕ) : ℕ := 4 * q * 2 ^ ℓ
theorem dtn2DInterfaceSize_def (q ℓ : ℕ) : dtn2DInterfaceSize q ℓ = 4 * q * 2 ^ ℓ := rfl
@[simp, grind =] theorem dtn2DInterfaceSize_apply (q ℓ : ℕ) :
    dtn2DInterfaceSize q ℓ = 4 * q * 2 ^ ℓ := rfl

/-- Exterior boundary panel size `8 * q * 2 ^ ℓ` of a 2D four-box merge at height `ℓ`. -/
def dtn2DExteriorSize (q ℓ : ℕ) : ℕ := 8 * q * 2 ^ ℓ
theorem dtn2DExteriorSize_def (q ℓ : ℕ) : dtn2DExteriorSize q ℓ = 8 * q * 2 ^ ℓ := rfl
@[simp, grind =] theorem dtn2DExteriorSize_apply (q ℓ : ℕ) :
    dtn2DExteriorSize q ℓ = 8 * q * 2 ^ ℓ := rfl

/-- Entry count of a single 2D propagation matrix `S^{(j)}` at height `ℓ` above the leaves. -/
def dtn2DMergeSEntries (q ℓ : ℕ) : ℕ := dtn2DInterfaceSize q ℓ * dtn2DExteriorSize q ℓ
theorem dtn2DMergeSEntries_def (q ℓ : ℕ) :
    dtn2DMergeSEntries q ℓ = dtn2DInterfaceSize q ℓ * dtn2DExteriorSize q ℓ := rfl
@[simp, grind =] theorem dtn2DMergeSEntries_apply (q ℓ : ℕ) :
    dtn2DMergeSEntries q ℓ = dtn2DInterfaceSize q ℓ * dtn2DExteriorSize q ℓ := rfl

/-- Each 2D `S^{(j)}` matrix at height `ℓ` has `32 * q ^ 2 * 4 ^ ℓ` entries. -/
theorem dtn2DMergeSEntries_eq (q ℓ : ℕ) : dtn2DMergeSEntries q ℓ = 32 * q ^ 2 * 4 ^ ℓ := by
  rw [dtn2DMergeSEntries_def, dtn2DInterfaceSize_def, dtn2DExteriorSize_def]
  calc (4 * q * 2 ^ ℓ) * (8 * q * 2 ^ ℓ) = 32 * q ^ 2 * (2 ^ ℓ * 2 ^ ℓ) := by ring
    _ = 32 * q ^ 2 * 4 ^ ℓ := by rw [← mul_pow]; ring

/-- Total `S^{(j)}` entries stored across all `L` merge levels of a uniform 2D quadtree. -/
def dtn2DTotalSEntries (q L : ℕ) : ℕ :=
  ∑ ℓ ∈ Finset.range L, 4 ^ (L - 1 - ℓ) * dtn2DMergeSEntries q ℓ
theorem dtn2DTotalSEntries_def (q L : ℕ) :
    dtn2DTotalSEntries q L = ∑ ℓ ∈ Finset.range L, 4 ^ (L - 1 - ℓ) * dtn2DMergeSEntries q ℓ := rfl
@[simp, grind =] theorem dtn2DTotalSEntries_apply (q L : ℕ) :
    dtn2DTotalSEntries q L = ∑ ℓ ∈ Finset.range L, 4 ^ (L - 1 - ℓ) * dtn2DMergeSEntries q ℓ := rfl

/-- **Exact 2D Merge-Stage `S`-Matrix Memory Scaling Law (`hardware_acceleration.tex:6`)**:
Total stored 2D `S^{(j)}` entries equal `8 * q ^ 2 * 4 ^ L * L = 8 * q ^ 2 * n_leaves * L`. -/
theorem dtn2DTotalSEntries_eq (q L : ℕ) :
    dtn2DTotalSEntries q L = 8 * q ^ 2 * 4 ^ L * L ∧
      (∑ ℓ ∈ Finset.range L, 4 ^ (L - 1 - ℓ) * ((4 * q * 2 ^ ℓ) * (8 * q * 2 ^ ℓ))) =
        8 * q ^ 2 * uniformLeafCount 2 L * L := by
  have hmain : dtn2DTotalSEntries q L = 8 * q ^ 2 * 4 ^ L * L := by
    cases L with
    | zero => simp
    | succ m =>
      rw [dtn2DTotalSEntries_def]
      have hterm : ∀ ℓ ∈ Finset.range (m + 1),
          4 ^ (m + 1 - 1 - ℓ) * dtn2DMergeSEntries q ℓ = 32 * q ^ 2 * 4 ^ m := fun ℓ hℓ ↦ by
        have hlt : ℓ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
        rw [dtn2DMergeSEntries_eq]
        calc 4 ^ (m + 1 - 1 - ℓ) * (32 * q ^ 2 * 4 ^ ℓ)
            = 32 * q ^ 2 * (4 ^ (m - ℓ) * 4 ^ ℓ) := by simp only [Nat.add_sub_cancel]; ring
          _ = 32 * q ^ 2 * 4 ^ m := by rw [← pow_add, Nat.sub_add_cancel hlt]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, pow_succ]
      ring
  exact ⟨hmain, by rw [uniformLeafCount_two, ← hmain, dtn2DTotalSEntries_def]; rfl⟩

/-- Interior merge-interface size `12 * q ^ 2 * 4 ^ ℓ` in 3D (`hardware_acceleration.tex:285`). -/
def dtn3DInterfaceSize (q ℓ : ℕ) : ℕ := 12 * q ^ 2 * 4 ^ ℓ
theorem dtn3DInterfaceSize_def (q ℓ : ℕ) : dtn3DInterfaceSize q ℓ = 12 * q ^ 2 * 4 ^ ℓ := rfl
@[simp, grind =] theorem dtn3DInterfaceSize_apply (q ℓ : ℕ) :
    dtn3DInterfaceSize q ℓ = 12 * q ^ 2 * 4 ^ ℓ := rfl

/-- Exterior boundary panel size `24 * q ^ 2 * 4 ^ ℓ` of a 3D eight-box merge at height `ℓ`. -/
def dtn3DExteriorSize (q ℓ : ℕ) : ℕ := 24 * q ^ 2 * 4 ^ ℓ
theorem dtn3DExteriorSize_def (q ℓ : ℕ) : dtn3DExteriorSize q ℓ = 24 * q ^ 2 * 4 ^ ℓ := rfl
@[simp, grind =] theorem dtn3DExteriorSize_apply (q ℓ : ℕ) :
    dtn3DExteriorSize q ℓ = 24 * q ^ 2 * 4 ^ ℓ := rfl

/-- Entry count of a single 3D propagation matrix `S^{(j)}` at height `ℓ` above the leaves. -/
def dtn3DMergeSEntries (q ℓ : ℕ) : ℕ := dtn3DInterfaceSize q ℓ * dtn3DExteriorSize q ℓ
theorem dtn3DMergeSEntries_def (q ℓ : ℕ) :
    dtn3DMergeSEntries q ℓ = dtn3DInterfaceSize q ℓ * dtn3DExteriorSize q ℓ := rfl
@[simp, grind =] theorem dtn3DMergeSEntries_apply (q ℓ : ℕ) :
    dtn3DMergeSEntries q ℓ = dtn3DInterfaceSize q ℓ * dtn3DExteriorSize q ℓ := rfl

/-- Each 3D `S^{(j)}` matrix at height `ℓ` has `288 * q ^ 4 * 16 ^ ℓ` entries. -/
theorem dtn3DMergeSEntries_eq (q ℓ : ℕ) : dtn3DMergeSEntries q ℓ = 288 * q ^ 4 * 16 ^ ℓ := by
  rw [dtn3DMergeSEntries_def, dtn3DInterfaceSize_def, dtn3DExteriorSize_def]
  calc (12 * q ^ 2 * 4 ^ ℓ) * (24 * q ^ 2 * 4 ^ ℓ) = 288 * q ^ 4 * (4 ^ ℓ * 4 ^ ℓ) := by ring
    _ = 288 * q ^ 4 * 16 ^ ℓ := by rw [← mul_pow]; ring

/-- Total `S^{(j)}` entries stored across all `L` merge levels of a uniform 3D octree. -/
def dtn3DTotalSEntries (q L : ℕ) : ℕ :=
  ∑ ℓ ∈ Finset.range L, 8 ^ (L - 1 - ℓ) * dtn3DMergeSEntries q ℓ
theorem dtn3DTotalSEntries_def (q L : ℕ) :
    dtn3DTotalSEntries q L = ∑ ℓ ∈ Finset.range L, 8 ^ (L - 1 - ℓ) * dtn3DMergeSEntries q ℓ := rfl
@[simp, grind =] theorem dtn3DTotalSEntries_apply (q L : ℕ) :
    dtn3DTotalSEntries q L = ∑ ℓ ∈ Finset.range L, 8 ^ (L - 1 - ℓ) * dtn3DMergeSEntries q ℓ := rfl

/-- **Exact 3D Merge-Stage `S`-Matrix Memory Scaling Law (`hardware_acceleration.tex:6`)**:
Total stored 3D `S^{(j)}` entries equal `36 * q ^ 4 * 8 ^ L * (2 ^ L - 1)`
(`Θ(q^4 n_leaves 2^L)`). -/
theorem dtn3DTotalSEntries_eq (q L : ℕ) :
    dtn3DTotalSEntries q L = 36 * q ^ 4 * 8 ^ L * (2 ^ L - 1) ∧
      dtn3DTotalSEntries q L = 36 * q ^ 4 * uniformLeafCount 3 L * (2 ^ L - 1) := by
  have hmain : dtn3DTotalSEntries q L = 36 * q ^ 4 * 8 ^ L * (2 ^ L - 1) := by
    induction L with
    | zero => simp
    | succ m ih =>
      rw [dtn3DTotalSEntries_def, Finset.sum_range_succ']
      have hshift : (∑ k ∈ Finset.range m,
          8 ^ (m + 1 - 1 - (k + 1)) * dtn3DMergeSEntries q (k + 1)) =
            16 * dtn3DTotalSEntries q m := by
        rw [dtn3DTotalSEntries_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show m + 1 - 1 - (k + 1) = m - 1 - k by omega, dtn3DMergeSEntries_eq,
          dtn3DMergeSEntries_eq, pow_succ]; ring
      rw [hshift, ih, dtn3DMergeSEntries_eq]
      obtain ⟨r, hr⟩ : ∃ r : ℕ, 2 ^ m = r + 1 :=
        ⟨2 ^ m - 1, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
      rw [show 2 ^ m - 1 = r by omega, show 2 ^ (m + 1) - 1 = 2 * r + 1 by rw [pow_succ, hr]; omega,
        pow_succ 8 m]
      simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero]; ring
  exact ⟨hmain, by rw [uniformLeafCount_three, hmain]⟩

/-- **Table 1 (`tab:merge_sizes`, `hardware_acceleration.tex:296-318`) Top-Level Uniform `D`
Sizes**: verifies leaf counts `8 ^ L` and final `D`-matrix sizes for `(L, p) = (3, 8), (3, 12),
(2, 16)`. -/
theorem table1_uniform_merge_sizes :
    (uniformLeafCount 3 3 = 512 ∧ dtn3DInterfaceSize 6 2 = 6912) ∧
      (uniformLeafCount 3 3 = 512 ∧ dtn3DInterfaceSize 10 2 = 19200) ∧
      (uniformLeafCount 3 2 = 64 ∧ dtn3DInterfaceSize 14 1 = 9408) := by
  simp only [uniformLeafCount_three, dtn3DInterfaceSize_def]; norm_num

/-! ### Section 2: Multi-Level HPS Execution and Recomputation Equivalence -/

section MultiLevelHPS

universe u v

/-- Local boundary-value problem specification on an HPS leaf patch (`alg:local_solve`,
`alg:2D_DtN_local`, `alg:2D_ItI_local`), supporting both Dirichlet-to-Neumann (DtN) and
impedance-to-impedance (ItI) formulations. -/
inductive HPSLeafProblem (𝕜 : Type v) (nColloc nE nI nB : ℕ) : Type v where
  /-- DtN leaf problem parameterized by `(splitEquiv, L, P, Q, f_I)`. -/
  | dtn (splitEquiv : Fin nE ⊕ Fin nI ≃ Fin nColloc)
      (opL : Matrix (Fin nColloc) (Fin nColloc) 𝕜)
      (interpP : Matrix (Fin nE) (Fin nB) 𝕜)
      (fluxQ : Matrix (Fin nB) (Fin nColloc) 𝕜)
      (sourceI : Fin nI → 𝕜) : HPSLeafProblem 𝕜 nColloc nE nI nB
  /-- ItI leaf problem parameterized by `(splitEquiv, G, L, P, Q, H, f_I)`. -/
  | iti {nSides : ℕ} (splitEquiv : Fin nE ⊕ Fin nI ≃ Fin nColloc)
      (matG : Matrix (Fin nE) (Fin nColloc) 𝕜)
      (opL : Matrix (Fin nColloc) (Fin nColloc) 𝕜)
      (interpP : Matrix (Fin nE) (Fin nB) 𝕜)
      (interpQ : Matrix (Fin nB) (Fin nSides) 𝕜)
      (matH : Matrix (Fin nSides) (Fin nColloc) 𝕜)
      (sourceI : Fin nI → 𝕜) : HPSLeafProblem 𝕜 nColloc nE nI nB

/-- Equivalence partitioning leaf collocation indices into boundary and interior. -/
def HPSLeafProblem.splitEquiv {𝕜 : Type v} {nColloc nE nI nB : ℕ} :
    HPSLeafProblem 𝕜 nColloc nE nI nB → Fin nE ⊕ Fin nI ≃ Fin nColloc
  | .dtn e _ _ _ _ => e
  | .iti e _ _ _ _ _ _ => e
@[simp, grind =] theorem HPSLeafProblem.splitEquiv_dtn {𝕜 : Type v} {nColloc nE nI nB : ℕ}
    (e : Fin nE ⊕ Fin nI ≃ Fin nColloc) (L : Matrix (Fin nColloc) (Fin nColloc) 𝕜)
    (P : Matrix (Fin nE) (Fin nB) 𝕜) (Q : Matrix (Fin nB) (Fin nColloc) 𝕜) (fI : Fin nI → 𝕜) :
    (HPSLeafProblem.dtn e L P Q fI).splitEquiv = e := rfl
@[simp, grind =] theorem HPSLeafProblem.splitEquiv_iti {𝕜 : Type v}
    {nColloc nE nI nB nSides : ℕ} (e : Fin nE ⊕ Fin nI ≃ Fin nColloc)
    (G : Matrix (Fin nE) (Fin nColloc) 𝕜) (L : Matrix (Fin nColloc) (Fin nColloc) 𝕜)
    (P : Matrix (Fin nE) (Fin nB) 𝕜) (Q : Matrix (Fin nB) (Fin nSides) 𝕜)
    (H : Matrix (Fin nSides) (Fin nColloc) 𝕜) (fI : Fin nI → 𝕜) :
    (HPSLeafProblem.iti e G L P Q H fI).splitEquiv = e := rfl

/-- Discretized differential operator `L^{(i)}` on leaf collocation points. -/
def HPSLeafProblem.opL {𝕜 : Type v} {nColloc nE nI nB : ℕ} :
    HPSLeafProblem 𝕜 nColloc nE nI nB → Matrix (Fin nColloc) (Fin nColloc) 𝕜
  | .dtn _ L _ _ _ => L
  | .iti _ _ L _ _ _ _ => L
@[simp, grind =] theorem HPSLeafProblem.opL_dtn {𝕜 : Type v} {nColloc nE nI nB : ℕ}
    (e : Fin nE ⊕ Fin nI ≃ Fin nColloc) (L : Matrix (Fin nColloc) (Fin nColloc) 𝕜)
    (P : Matrix (Fin nE) (Fin nB) 𝕜) (Q : Matrix (Fin nB) (Fin nColloc) 𝕜) (fI : Fin nI → 𝕜) :
    (HPSLeafProblem.dtn e L P Q fI).opL = L := rfl
@[simp, grind =] theorem HPSLeafProblem.opL_iti {𝕜 : Type v} {nColloc nE nI nB nSides : ℕ}
    (e : Fin nE ⊕ Fin nI ≃ Fin nColloc) (G : Matrix (Fin nE) (Fin nColloc) 𝕜)
    (L : Matrix (Fin nColloc) (Fin nColloc) 𝕜) (P : Matrix (Fin nE) (Fin nB) 𝕜)
    (Q : Matrix (Fin nB) (Fin nSides) 𝕜) (H : Matrix (Fin nSides) (Fin nColloc) 𝕜)
    (fI : Fin nI → 𝕜) : (HPSLeafProblem.iti e G L P Q H fI).opL = L := rfl

/-- Boundary interpolation operator `P` mapping incoming panel data to CGL boundary nodes. -/
def HPSLeafProblem.interpP {𝕜 : Type v} {nColloc nE nI nB : ℕ} :
    HPSLeafProblem 𝕜 nColloc nE nI nB → Matrix (Fin nE) (Fin nB) 𝕜
  | .dtn _ _ P _ _ => P
  | .iti _ _ _ P _ _ _ => P
@[simp, grind =] theorem HPSLeafProblem.interpP_dtn {𝕜 : Type v} {nColloc nE nI nB : ℕ}
    (e : Fin nE ⊕ Fin nI ≃ Fin nColloc) (L : Matrix (Fin nColloc) (Fin nColloc) 𝕜)
    (P : Matrix (Fin nE) (Fin nB) 𝕜) (Q : Matrix (Fin nB) (Fin nColloc) 𝕜) (fI : Fin nI → 𝕜) :
    (HPSLeafProblem.dtn e L P Q fI).interpP = P := rfl
@[simp, grind =] theorem HPSLeafProblem.interpP_iti {𝕜 : Type v} {nColloc nE nI nB nSides : ℕ}
    (e : Fin nE ⊕ Fin nI ≃ Fin nColloc) (G : Matrix (Fin nE) (Fin nColloc) 𝕜)
    (L : Matrix (Fin nColloc) (Fin nColloc) 𝕜) (P : Matrix (Fin nE) (Fin nB) 𝕜)
    (Q : Matrix (Fin nB) (Fin nSides) 𝕜) (H : Matrix (Fin nSides) (Fin nColloc) 𝕜)
    (fI : Fin nI → 𝕜) : (HPSLeafProblem.iti e G L P Q H fI).interpP = P := rfl

/-- Interior collocation source vector `f_I^{(i)}`. -/
def HPSLeafProblem.sourceI {𝕜 : Type v} {nColloc nE nI nB : ℕ} :
    HPSLeafProblem 𝕜 nColloc nE nI nB → (Fin nI → 𝕜)
  | .dtn _ _ _ _ fI => fI
  | .iti _ _ _ _ _ _ fI => fI
@[simp, grind =] theorem HPSLeafProblem.sourceI_dtn {𝕜 : Type v} {nColloc nE nI nB : ℕ}
    (e : Fin nE ⊕ Fin nI ≃ Fin nColloc) (L : Matrix (Fin nColloc) (Fin nColloc) 𝕜)
    (P : Matrix (Fin nE) (Fin nB) 𝕜) (Q : Matrix (Fin nB) (Fin nColloc) 𝕜) (fI : Fin nI → 𝕜) :
    (HPSLeafProblem.dtn e L P Q fI).sourceI = fI := rfl
@[simp, grind =] theorem HPSLeafProblem.sourceI_iti {𝕜 : Type v} {nColloc nE nI nB nSides : ℕ}
    (e : Fin nE ⊕ Fin nI ≃ Fin nColloc) (G : Matrix (Fin nE) (Fin nColloc) 𝕜)
    (L : Matrix (Fin nColloc) (Fin nColloc) 𝕜) (P : Matrix (Fin nE) (Fin nB) 𝕜)
    (Q : Matrix (Fin nB) (Fin nSides) 𝕜) (H : Matrix (Fin nSides) (Fin nColloc) 𝕜)
    (fI : Fin nI → 𝕜) : (HPSLeafProblem.iti e G L P Q H fI).sourceI = fI := rfl

section LeafOperators

variable {𝕜 : Type v} [CommRing 𝕜] {nColloc nE nI nB nSides : ℕ}

/-- Leaf homogeneous solution matrix `Y^{(i)}` (`dtnLocalY` or `itiLocalY`). -/
noncomputable def HPSLeafProblem.localY :
    HPSLeafProblem 𝕜 nColloc nE nI nB → Matrix (Fin nColloc) (Fin nB) 𝕜
  | .dtn e L P _ _ => dtnLocalY e L P
  | .iti e G L P _ _ _ => itiLocalY e G L P
@[simp, grind =] theorem HPSLeafProblem.localY_dtn (e : Fin nE ⊕ Fin nI ≃ Fin nColloc)
    (L : Matrix (Fin nColloc) (Fin nColloc) 𝕜) (P : Matrix (Fin nE) (Fin nB) 𝕜)
    (Q : Matrix (Fin nB) (Fin nColloc) 𝕜) (fI : Fin nI → 𝕜) :
    (HPSLeafProblem.dtn e L P Q fI).localY = dtnLocalY e L P := rfl
@[simp, grind =] theorem HPSLeafProblem.localY_iti (e : Fin nE ⊕ Fin nI ≃ Fin nColloc)
    (G : Matrix (Fin nE) (Fin nColloc) 𝕜) (L : Matrix (Fin nColloc) (Fin nColloc) 𝕜)
    (P : Matrix (Fin nE) (Fin nB) 𝕜) (Q : Matrix (Fin nB) (Fin nSides) 𝕜)
    (H : Matrix (Fin nSides) (Fin nColloc) 𝕜) (fI : Fin nI → 𝕜) :
    (HPSLeafProblem.iti e G L P Q H fI).localY = itiLocalY e G L P := rfl

/-- Leaf particular solution vector `v^{(i)}` (`dtnLocalV` or `itiLocalV`). -/
noncomputable def HPSLeafProblem.localV :
    HPSLeafProblem 𝕜 nColloc nE nI nB → (Fin nColloc → 𝕜)
  | .dtn e L _ _ fI => dtnLocalV e L fI
  | .iti e G L _ _ _ fI => itiLocalV e G L fI
@[simp, grind =] theorem HPSLeafProblem.localV_dtn (e : Fin nE ⊕ Fin nI ≃ Fin nColloc)
    (L : Matrix (Fin nColloc) (Fin nColloc) 𝕜) (P : Matrix (Fin nE) (Fin nB) 𝕜)
    (Q : Matrix (Fin nB) (Fin nColloc) 𝕜) (fI : Fin nI → 𝕜) :
    (HPSLeafProblem.dtn e L P Q fI).localV = dtnLocalV e L fI := rfl
@[simp, grind =] theorem HPSLeafProblem.localV_iti (e : Fin nE ⊕ Fin nI ≃ Fin nColloc)
    (G : Matrix (Fin nE) (Fin nColloc) 𝕜) (L : Matrix (Fin nColloc) (Fin nColloc) 𝕜)
    (P : Matrix (Fin nE) (Fin nB) 𝕜) (Q : Matrix (Fin nB) (Fin nSides) 𝕜)
    (H : Matrix (Fin nSides) (Fin nColloc) 𝕜) (fI : Fin nI → 𝕜) :
    (HPSLeafProblem.iti e G L P Q H fI).localV = itiLocalV e G L fI := rfl

/-- Leaf Poincaré--Steklov matrix `T^{(i)}` (`dtnLocalT` or `itiLocalT`). -/
noncomputable def HPSLeafProblem.localT :
    HPSLeafProblem 𝕜 nColloc nE nI nB → Matrix (Fin nB) (Fin nB) 𝕜
  | .dtn e L P Q _ => dtnLocalT e L P Q
  | .iti e G L P Q H _ => itiLocalT e G L P Q H
@[simp, grind =] theorem HPSLeafProblem.localT_dtn (e : Fin nE ⊕ Fin nI ≃ Fin nColloc)
    (L : Matrix (Fin nColloc) (Fin nColloc) 𝕜) (P : Matrix (Fin nE) (Fin nB) 𝕜)
    (Q : Matrix (Fin nB) (Fin nColloc) 𝕜) (fI : Fin nI → 𝕜) :
    (HPSLeafProblem.dtn e L P Q fI).localT = dtnLocalT e L P Q := rfl
@[simp, grind =] theorem HPSLeafProblem.localT_iti (e : Fin nE ⊕ Fin nI ≃ Fin nColloc)
    (G : Matrix (Fin nE) (Fin nColloc) 𝕜) (L : Matrix (Fin nColloc) (Fin nColloc) 𝕜)
    (P : Matrix (Fin nE) (Fin nB) 𝕜) (Q : Matrix (Fin nB) (Fin nSides) 𝕜)
    (H : Matrix (Fin nSides) (Fin nColloc) 𝕜) (fI : Fin nI → 𝕜) :
    (HPSLeafProblem.iti e G L P Q H fI).localT = itiLocalT e G L P Q H := rfl

/-- Leaf outgoing particular boundary vector `h^{(i)}` (`dtnLocalH` or `itiLocalH`). -/
noncomputable def HPSLeafProblem.localH :
    HPSLeafProblem 𝕜 nColloc nE nI nB → (Fin nB → 𝕜)
  | .dtn e L _ Q fI => dtnLocalH e L Q fI
  | .iti e G L _ Q H fI => itiLocalH e G L Q H fI
@[simp, grind =] theorem HPSLeafProblem.localH_dtn (e : Fin nE ⊕ Fin nI ≃ Fin nColloc)
    (L : Matrix (Fin nColloc) (Fin nColloc) 𝕜) (P : Matrix (Fin nE) (Fin nB) 𝕜)
    (Q : Matrix (Fin nB) (Fin nColloc) 𝕜) (fI : Fin nI → 𝕜) :
    (HPSLeafProblem.dtn e L P Q fI).localH = dtnLocalH e L Q fI := rfl
@[simp, grind =] theorem HPSLeafProblem.localH_iti (e : Fin nE ⊕ Fin nI ≃ Fin nColloc)
    (G : Matrix (Fin nE) (Fin nColloc) 𝕜) (L : Matrix (Fin nColloc) (Fin nColloc) 𝕜)
    (P : Matrix (Fin nE) (Fin nB) 𝕜) (Q : Matrix (Fin nB) (Fin nSides) 𝕜)
    (H : Matrix (Fin nSides) (Fin nColloc) 𝕜) (fI : Fin nI → 𝕜) :
    (HPSLeafProblem.iti e G L P Q H fI).localH = itiLocalH e G L Q H fI := rfl

/-- Local well-posedness of a leaf problem: invertibility of `L_{II}` for DtN leaves, and
invertibility of the bordered operator `B = [G ; L(I_i, :)]` for ItI leaves. -/
def HPSLeafProblem.IsWellPosed : HPSLeafProblem 𝕜 nColloc nE nI nB → Prop
  | .dtn e L _ _ _ => IsUnit (L.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr))
  | .iti e G L _ _ _ _ => IsUnit ((itiLocalB e G L).submatrix id e)
@[simp, grind =] theorem HPSLeafProblem.isWellPosed_dtn (e : Fin nE ⊕ Fin nI ≃ Fin nColloc)
    (L : Matrix (Fin nColloc) (Fin nColloc) 𝕜) (P : Matrix (Fin nE) (Fin nB) 𝕜)
    (Q : Matrix (Fin nB) (Fin nColloc) 𝕜) (fI : Fin nI → 𝕜) :
    (HPSLeafProblem.dtn e L P Q fI).IsWellPosed ↔
      IsUnit (L.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)) := Iff.rfl
@[simp, grind =] theorem HPSLeafProblem.isWellPosed_iti (e : Fin nE ⊕ Fin nI ≃ Fin nColloc)
    (G : Matrix (Fin nE) (Fin nColloc) 𝕜) (L : Matrix (Fin nColloc) (Fin nColloc) 𝕜)
    (P : Matrix (Fin nE) (Fin nB) 𝕜) (Q : Matrix (Fin nB) (Fin nSides) 𝕜)
    (H : Matrix (Fin nSides) (Fin nColloc) 𝕜) (fI : Fin nI → 𝕜) :
    (HPSLeafProblem.iti e G L P Q H fI).IsWellPosed ↔
      IsUnit ((itiLocalB e G L).submatrix id e) := Iff.rfl

/-- Incoming boundary operator evaluated on collocation solution `u`: Dirichlet restriction
`u|_{I_e}` on DtN leaves, and incoming Robin impedance `G u` on ItI leaves. -/
def HPSLeafProblem.incomingTrace :
    HPSLeafProblem 𝕜 nColloc nE nI nB → (Fin nColloc → 𝕜) → (Fin nE → 𝕜)
  | .dtn e _ _ _ _, u => u ∘ (e ∘ Sum.inl)
  | .iti _ G _ _ _ _ _, u => G *ᵥ u
@[simp, grind =] theorem HPSLeafProblem.incomingTrace_dtn (e : Fin nE ⊕ Fin nI ≃ Fin nColloc)
    (L : Matrix (Fin nColloc) (Fin nColloc) 𝕜) (P : Matrix (Fin nE) (Fin nB) 𝕜)
    (Q : Matrix (Fin nB) (Fin nColloc) 𝕜) (fI : Fin nI → 𝕜) (u : Fin nColloc → 𝕜) :
    (HPSLeafProblem.dtn e L P Q fI).incomingTrace u = u ∘ (e ∘ Sum.inl) := rfl
@[simp, grind =] theorem HPSLeafProblem.incomingTrace_iti (e : Fin nE ⊕ Fin nI ≃ Fin nColloc)
    (G : Matrix (Fin nE) (Fin nColloc) 𝕜) (L : Matrix (Fin nColloc) (Fin nColloc) 𝕜)
    (P : Matrix (Fin nE) (Fin nB) 𝕜) (Q : Matrix (Fin nB) (Fin nSides) 𝕜)
    (H : Matrix (Fin nSides) (Fin nColloc) 𝕜) (fI : Fin nI → 𝕜) (u : Fin nColloc → 𝕜) :
    (HPSLeafProblem.iti e G L P Q H fI).incomingTrace u = G *ᵥ u := rfl

/-- Outgoing boundary flux or impedance operator evaluated on collocation solution `u`: `Q u` on
DtN leaves, and `Q H u` on ItI leaves. -/
def HPSLeafProblem.outgoingFlux :
    HPSLeafProblem 𝕜 nColloc nE nI nB → (Fin nColloc → 𝕜) → (Fin nB → 𝕜)
  | .dtn _ _ _ Q _, u => Q *ᵥ u
  | .iti _ _ _ _ Q H _, u => Q *ᵥ (H *ᵥ u)
@[simp, grind =] theorem HPSLeafProblem.outgoingFlux_dtn (e : Fin nE ⊕ Fin nI ≃ Fin nColloc)
    (L : Matrix (Fin nColloc) (Fin nColloc) 𝕜) (P : Matrix (Fin nE) (Fin nB) 𝕜)
    (Q : Matrix (Fin nB) (Fin nColloc) 𝕜) (fI : Fin nI → 𝕜) (u : Fin nColloc → 𝕜) :
    (HPSLeafProblem.dtn e L P Q fI).outgoingFlux u = Q *ᵥ u := rfl
@[simp, grind =] theorem HPSLeafProblem.outgoingFlux_iti (e : Fin nE ⊕ Fin nI ≃ Fin nColloc)
    (G : Matrix (Fin nE) (Fin nColloc) 𝕜) (L : Matrix (Fin nColloc) (Fin nColloc) 𝕜)
    (P : Matrix (Fin nE) (Fin nB) 𝕜) (Q : Matrix (Fin nB) (Fin nSides) 𝕜)
    (H : Matrix (Fin nSides) (Fin nColloc) 𝕜) (fI : Fin nI → 𝕜) (u : Fin nColloc → 𝕜) :
    (HPSLeafProblem.iti e G L P Q H fI).outgoingFlux u = Q *ᵥ (H *ᵥ u) := rfl

end LeafOperators

private lemma HPSLeafProblem.localSolve_eq {𝕜 : Type v} [CommRing 𝕜] {nColloc nE nI nB : ℕ}
    (prob : HPSLeafProblem 𝕜 nColloc nE nI nB) (hwp : prob.IsWellPosed) (g : Fin nB → 𝕜) :
    let u := prob.localY *ᵥ g + prob.localV
    prob.opL.submatrix (prob.splitEquiv ∘ Sum.inr) id *ᵥ u = prob.sourceI ∧
      prob.incomingTrace u = prob.interpP *ᵥ g ∧
      prob.outgoingFlux u = prob.localT *ᵥ g + prob.localH := by
  intro u
  cases prob with
  | dtn e L P Q fI =>
    exact ⟨dtnLocalSolve_collocation_eq e L hwp P g fI,
      dtnLocalSolve_boundary_eq e L P g fI,
      dtnLocalSolve_outgoing_eq e L P Q g fI⟩
  | iti e G L P Q H fI =>
    obtain ⟨hB, hOut⟩ := itiLocalSolve_system_eq e G L hwp P Q H g fI
    exact ⟨funext fun i ↦ congrFun hB (Sum.inr i),
      funext fun j ↦ congrFun hB (Sum.inl j), hOut⟩

/-- Merge-stage block assembly, boundary restriction, and flux/impedance-continuity operators at
an internal node of an HPS tree (`alg:merge`, `eq:merge_lin_system`, `alg:down_pass`). -/
structure HPSMergeOperator (𝕜 : Type v) (nExt nInt : ℕ) (ιChild : Type u)
    (nChildB : ιChild → ℕ) where
  /-- Builds exterior block `A` from child Poincaré--Steklov matrices `{T^{(c)}}`. -/
  assembleA : (∀ c, Matrix (Fin (nChildB c)) (Fin (nChildB c)) 𝕜) → Matrix (Fin nExt) (Fin nExt) 𝕜
  /-- Builds exterior-to-interface block `B` from `{T^{(c)}}`. -/
  assembleB : (∀ c, Matrix (Fin (nChildB c)) (Fin (nChildB c)) 𝕜) → Matrix (Fin nExt) (Fin nInt) 𝕜
  /-- Builds interface-to-exterior block `C` from `{T^{(c)}}`. -/
  assembleC : (∀ c, Matrix (Fin (nChildB c)) (Fin (nChildB c)) 𝕜) → Matrix (Fin nInt) (Fin nExt) 𝕜
  /-- Builds interface-to-interface block `D` from `{T^{(c)}}`. -/
  assembleD : (∀ c, Matrix (Fin (nChildB c)) (Fin (nChildB c)) 𝕜) → Matrix (Fin nInt) (Fin nInt) 𝕜
  /-- Builds exterior particular outgoing data `h_ext^{(child)}` from `{h^{(c)}}`. -/
  assembleHExt : (∀ c, Fin (nChildB c) → 𝕜) → (Fin nExt → 𝕜)
  /-- Builds interface particular outgoing jump `h_int^{(child)}` from `{h^{(c)}}`. -/
  assembleHInt : (∀ c, Fin (nChildB c) → 𝕜) → (Fin nInt → 𝕜)
  /-- Distributes `(g_ext, g_int)` into child boundary data `{g^{(c)}}` (`alg:down_pass`). -/
  childBoundary : (Fin nExt → 𝕜) → (Fin nInt → 𝕜) → ∀ c, Fin (nChildB c) → 𝕜
  /-- Extracts merged exterior outgoing flux `u_ext` from child outgoing data `{u^{(c)}}`. -/
  extractUExt : (∀ c, Fin (nChildB c) → 𝕜) → (Fin nExt → 𝕜)
  /-- Evaluates the interface continuity residual across `Fin nInt` given `g_int` and child
  outgoing data `{u^{(c)}}` (DtN flux jump, ItI Robin impedance mismatch `u_other + g_int`, or
  coarse-projected flux jump). -/
  interfaceJump : (Fin nInt → 𝕜) → (∀ c, Fin (nChildB c) → 𝕜) → (Fin nInt → 𝕜)

/-- Multi-level hierarchical Poincaré--Steklov discretization and merge tree (`sec:hps_algos`). -/
inductive HPSSolverTree (𝕜 : Type v) : ℕ → Type (max (u + 1) v) where
  /-- Leaf element equipped with local collocation BVP data. -/
  | leaf {nColloc nE nI nB : ℕ} (prob : HPSLeafProblem 𝕜 nColloc nE nI nB) : HPSSolverTree 𝕜 nB
  /-- Internal merge node combining child subtrees `children c` across `c : ιChild`. -/
  | merge {nExt nInt : ℕ} {ιChild : Type u} {nChildB : ιChild → ℕ}
      (op : HPSMergeOperator 𝕜 nExt nInt ιChild nChildB)
      (children : ∀ c, HPSSolverTree 𝕜 (nChildB c)) : HPSSolverTree 𝕜 nExt

/-- Path indexing a leaf of an `HPSSolverTree`. -/
inductive TreeLeafIdx {𝕜 : Type v} :
    ∀ {nB : ℕ}, HPSSolverTree.{u, v} 𝕜 nB → Type (max (u + 1) v) where
  /-- Unique leaf of a single-leaf tree. -/
  | here {nColloc nE nI nB : ℕ} {prob : HPSLeafProblem 𝕜 nColloc nE nI nB} :
      TreeLeafIdx (.leaf prob)
  /-- Leaf `l` inside child subtree `c` of a merge node. -/
  | child {nExt nInt : ℕ} {ιChild : Type u} {nChildB : ιChild → ℕ}
      {op : HPSMergeOperator 𝕜 nExt nInt ιChild nChildB}
      {children : ∀ c, HPSSolverTree.{u, v} 𝕜 (nChildB c)}
      (c : ιChild) (l : TreeLeafIdx (children c)) : TreeLeafIdx (.merge op children)

/-- Number of collocation points at leaf `l` of `t`. -/
def leafCollocDim {𝕜 : Type v} : ∀ {nB : ℕ} {t : HPSSolverTree.{u, v} 𝕜 nB}, TreeLeafIdx t → ℕ
  | _, _, .here (nColloc := nColloc) => nColloc
  | _, _, .child _ l => leafCollocDim l

/-- Number of CGL boundary nodes at leaf `l` of `t`. -/
def leafBdryDim {𝕜 : Type v} : ∀ {nB : ℕ} {t : HPSSolverTree.{u, v} 𝕜 nB}, TreeLeafIdx t → ℕ
  | _, _, .here (nE := nE) => nE
  | _, _, .child _ l => leafBdryDim l

/-- Number of interior collocation nodes at leaf `l` of `t`. -/
def leafIntDim {𝕜 : Type v} : ∀ {nB : ℕ} {t : HPSSolverTree.{u, v} 𝕜 nB}, TreeLeafIdx t → ℕ
  | _, _, .here (nI := nI) => nI
  | _, _, .child _ l => leafIntDim l

/-- Number of boundary panel nodes at leaf `l` of `t`. -/
def leafPanelDim {𝕜 : Type v} : ∀ {nB : ℕ} {t : HPSSolverTree.{u, v} 𝕜 nB}, TreeLeafIdx t → ℕ
  | _, _, .here (nB := nB) => nB
  | _, _, .child _ l => leafPanelDim l

/-- Upward-pass Poincaré--Steklov matrix `T^{(node)}` at the root of `t` (`alg:local_solve`,
`alg:merge`). -/
noncomputable def nodeT {𝕜 : Type v} [CommRing 𝕜] :
    ∀ {nB : ℕ}, HPSSolverTree.{u, v} 𝕜 nB → Matrix (Fin nB) (Fin nB) 𝕜
  | _, .leaf prob => prob.localT
  | _, .merge op children =>
    let childT := fun c ↦ nodeT (children c)
    mergeT (op.assembleA childT) (op.assembleB childT) (op.assembleC childT) (op.assembleD childT)

@[simp, grind =] theorem nodeT_leaf {𝕜 : Type v} [CommRing 𝕜] {nColloc nE nI nB : ℕ}
    (prob : HPSLeafProblem 𝕜 nColloc nE nI nB) :
    nodeT (HPSSolverTree.leaf.{u, v} prob) = prob.localT := rfl
@[simp, grind =] theorem nodeT_merge {𝕜 : Type v} [CommRing 𝕜] {nExt nInt : ℕ} {ιChild : Type u}
    {nChildB : ιChild → ℕ} (op : HPSMergeOperator 𝕜 nExt nInt ιChild nChildB)
    (children : ∀ c, HPSSolverTree.{u, v} 𝕜 (nChildB c)) :
    nodeT (.merge op children) =
      mergeT (op.assembleA fun c ↦ nodeT (children c)) (op.assembleB fun c ↦ nodeT (children c))
        (op.assembleC fun c ↦ nodeT (children c)) (op.assembleD fun c ↦ nodeT (children c)) := rfl

/-- Upward-pass outgoing particular boundary vector `h^{(node)}` at the root of `t`
(`alg:local_solve`, `alg:merge`). -/
noncomputable def nodeH {𝕜 : Type v} [CommRing 𝕜] :
    ∀ {nB : ℕ}, HPSSolverTree.{u, v} 𝕜 nB → (Fin nB → 𝕜)
  | _, .leaf prob => prob.localH
  | _, .merge op children =>
    let childT := fun c ↦ nodeT (children c)
    let childH := fun c ↦ nodeH (children c)
    mergeH (op.assembleB childT) (op.assembleD childT)
      (op.assembleHExt childH) (op.assembleHInt childH)

@[simp, grind =] theorem nodeH_leaf {𝕜 : Type v} [CommRing 𝕜] {nColloc nE nI nB : ℕ}
    (prob : HPSLeafProblem 𝕜 nColloc nE nI nB) :
    nodeH (HPSSolverTree.leaf.{u, v} prob) = prob.localH := rfl
@[simp, grind =] theorem nodeH_merge {𝕜 : Type v} [CommRing 𝕜] {nExt nInt : ℕ} {ιChild : Type u}
    {nChildB : ιChild → ℕ} (op : HPSMergeOperator 𝕜 nExt nInt ιChild nChildB)
    (children : ∀ c, HPSSolverTree.{u, v} 𝕜 (nChildB c)) :
    nodeH (.merge op children) =
      mergeH (op.assembleB fun c ↦ nodeT (children c)) (op.assembleD fun c ↦ nodeT (children c))
        (op.assembleHExt fun c ↦ nodeH (children c))
        (op.assembleHInt fun c ↦ nodeH (children c)) := rfl

/-- Hierarchy of precomputed downward-pass operators (`(Y, v)` at leaves and `(S, \tilde{g})` at
internal nodes) stored when no recomputation is used (`alg:down_pass`). -/
inductive HPSStoredOperators {𝕜 : Type v} :
    ∀ {nB : ℕ}, HPSSolverTree.{u, v} 𝕜 nB → Type (max (u + 1) v) where
  /-- Leaf solution operator `(Y^{(i)}, v^{(i)})`. -/
  | leaf {nColloc nE nI nB : ℕ} (prob : HPSLeafProblem 𝕜 nColloc nE nI nB)
      (Y : Matrix (Fin nColloc) (Fin nB) 𝕜) (v : Fin nColloc → 𝕜) :
      HPSStoredOperators (.leaf prob)
  /-- Internal merge propagation operator `(S^{(j)}, \tilde{g}^{(j)})` and child operators. -/
  | merge {nExt nInt : ℕ} {ιChild : Type u} {nChildB : ιChild → ℕ}
      (op : HPSMergeOperator 𝕜 nExt nInt ιChild nChildB)
      (children : ∀ c, HPSSolverTree.{u, v} 𝕜 (nChildB c))
      (S : Matrix (Fin nInt) (Fin nExt) 𝕜) (gTilde : Fin nInt → 𝕜)
      (childOps : ∀ c, HPSStoredOperators (children c)) :
      HPSStoredOperators (.merge op children)

/-- Full upward build pass (`alg:local_solve` + `alg:merge`) precomputing `(Y, v)` at every leaf
and `(S, \tilde{g})` at every internal node. -/
noncomputable def upwardPass {𝕜 : Type v} [CommRing 𝕜] :
    ∀ {nB : ℕ} (t : HPSSolverTree.{u, v} 𝕜 nB), HPSStoredOperators t
  | _, .leaf prob => .leaf prob prob.localY prob.localV
  | _, .merge op children =>
    let childT := fun c ↦ nodeT (children c)
    let childH := fun c ↦ nodeH (children c)
    .merge op children
      (mergeS (op.assembleC childT) (op.assembleD childT))
      (mergeGTilde (op.assembleD childT) (op.assembleHInt childH))
      (fun c ↦ upwardPass (children c))

/-- Downward pass (`alg:down_pass`, `eq:downpass_propagation`): propagates root boundary data
`gRoot` via `g_int = S^{(j)} g^{(j)} + \tilde{g}^{(j)}` and evaluates `u^{(i)} = Y^{(i)} g^{(i)} +
v^{(i)}` at every leaf. -/
def downwardPass {𝕜 : Type v} [CommRing 𝕜] :
    ∀ {nB : ℕ} {t : HPSSolverTree.{u, v} 𝕜 nB},
      HPSStoredOperators t → (Fin nB → 𝕜) → ∀ l : TreeLeafIdx t, Fin (leafCollocDim l) → 𝕜
  | _, _, .leaf _ Y v, gRoot, .here => Y *ᵥ gRoot + v
  | _, _, .merge op _ S gTilde childOps, gRoot, .child c l =>
    downwardPass (childOps c) (op.childBoundary gRoot (S *ᵥ gRoot + gTilde) c) l

/-- Standard full HPS solve (`alg:local_solve` + `alg:merge` + `alg:down_pass`) without
recomputation. -/
noncomputable def fullHPSSolve {𝕜 : Type v} [CommRing 𝕜] {nB : ℕ}
    (t : HPSSolverTree.{u, v} 𝕜 nB) (gRoot : Fin nB → 𝕜) :
    ∀ l : TreeLeafIdx t, Fin (leafCollocDim l) → 𝕜 :=
  downwardPass (upwardPass t) gRoot
theorem fullHPSSolve_def {𝕜 : Type v} [CommRing 𝕜] {nB : ℕ}
    (t : HPSSolverTree.{u, v} 𝕜 nB) (gRoot : Fin nB → 𝕜) :
    fullHPSSolve t gRoot = downwardPass (upwardPass t) gRoot := rfl
@[simp, grind =] theorem fullHPSSolve_apply {𝕜 : Type v} [CommRing 𝕜] {nB : ℕ}
    (t : HPSSolverTree.{u, v} 𝕜 nB) (gRoot : Fin nB → 𝕜) (l : TreeLeafIdx t) :
    fullHPSSolve t gRoot l = downwardPass (upwardPass t) gRoot l := rfl

/-- Boundary data `g^{(leaf)}` propagated to leaf `l` from `gRoot` using only merge-level
propagation operators `(S^{(j)}, \tilde{g}^{(j)})` (zero leaf `(Y, v)` storage). -/
noncomputable def propagatedLeafBoundary {𝕜 : Type v} [CommRing 𝕜] :
    ∀ {nB : ℕ} (t : HPSSolverTree.{u, v} 𝕜 nB),
      (Fin nB → 𝕜) → ∀ l : TreeLeafIdx t, Fin (leafPanelDim l) → 𝕜
  | _, .leaf _, gRoot, .here => gRoot
  | _, .merge op children, gRoot, .child c l =>
    let childT := fun c' ↦ nodeT (children c')
    let childH := fun c' ↦ nodeH (children c')
    let gInt := mergeS (op.assembleC childT) (op.assembleD childT) *ᵥ gRoot +
      mergeGTilde (op.assembleD childT) (op.assembleHInt childH)
    propagatedLeafBoundary (children c) (op.childBoundary gRoot gInt c) l

/-- Interior PDE collocation evaluation `L(I_i, :) u^{(leaf)}` at leaf `l`. -/
def leafCollocationEval {𝕜 : Type v} [CommRing 𝕜] :
    ∀ {nB : ℕ} (t : HPSSolverTree.{u, v} 𝕜 nB),
      (∀ l : TreeLeafIdx t, Fin (leafCollocDim l) → 𝕜) →
        ∀ l : TreeLeafIdx t, Fin (leafIntDim l) → 𝕜
  | _, .leaf prob, u, .here => prob.opL.submatrix (prob.splitEquiv ∘ Sum.inr) id *ᵥ u .here
  | _, .merge _ children, u, .child c l =>
    leafCollocationEval (children c) (fun l' ↦ u (.child c l')) l

/-- Interior source vector `f_I^{(leaf)}` at leaf `l`. -/
def leafSourceVec {𝕜 : Type v} :
    ∀ {nB : ℕ} (t : HPSSolverTree.{u, v} 𝕜 nB) (l : TreeLeafIdx t), Fin (leafIntDim l) → 𝕜
  | _, .leaf prob, .here => prob.sourceI
  | _, .merge _ children, .child c l => leafSourceVec (children c) l

/-- Incoming boundary operator evaluation on leaf collocation values `u^{(leaf)}` (`u|_{I_e}` on
DtN leaves, `G u` on ItI leaves) at leaf `l`. -/
def leafBoundaryTrace {𝕜 : Type v} [CommRing 𝕜] :
    ∀ {nB : ℕ} (t : HPSSolverTree.{u, v} 𝕜 nB),
      (∀ l : TreeLeafIdx t, Fin (leafCollocDim l) → 𝕜) →
        ∀ l : TreeLeafIdx t, Fin (leafBdryDim l) → 𝕜
  | _, .leaf prob, u, .here => prob.incomingTrace (u .here)
  | _, .merge _ children, u, .child c l =>
    leafBoundaryTrace (children c) (fun l' ↦ u (.child c l')) l

@[simp, grind =] theorem leafBoundaryTrace_leaf {𝕜 : Type v} [CommRing 𝕜]
    {nColloc nE nI nB : ℕ} (prob : HPSLeafProblem 𝕜 nColloc nE nI nB)
    (u : ∀ l : TreeLeafIdx (HPSSolverTree.leaf.{u, v} prob), Fin (leafCollocDim l) → 𝕜) :
    leafBoundaryTrace (HPSSolverTree.leaf.{u, v} prob) u .here =
      prob.incomingTrace (u .here) := rfl
@[simp, grind =] theorem leafBoundaryTrace_merge {𝕜 : Type v} [CommRing 𝕜]
    {nExt nInt : ℕ} {ιChild : Type u} {nChildB : ιChild → ℕ}
    (op : HPSMergeOperator 𝕜 nExt nInt ιChild nChildB)
    (children : ∀ c, HPSSolverTree.{u, v} 𝕜 (nChildB c))
    (u : ∀ l : TreeLeafIdx (.merge op children), Fin (leafCollocDim l) → 𝕜)
    (c : ιChild) (l : TreeLeafIdx (children c)) :
    leafBoundaryTrace (.merge op children) u (.child c l) =
      leafBoundaryTrace (children c) (fun l' ↦ u (.child c l')) l := rfl

/-- Interpolated boundary condition `P g^{(leaf)}` at leaf `l`. -/
def leafInterpolatedBoundary {𝕜 : Type v} [CommRing 𝕜] :
    ∀ {nB : ℕ} (t : HPSSolverTree.{u, v} 𝕜 nB),
      (∀ l : TreeLeafIdx t, Fin (leafPanelDim l) → 𝕜) →
        ∀ l : TreeLeafIdx t, Fin (leafBdryDim l) → 𝕜
  | _, .leaf prob, gLeaf, .here => prob.interpP *ᵥ gLeaf .here
  | _, .merge _ children, gLeaf, .child c l =>
    leafInterpolatedBoundary (children c) (fun l' ↦ gLeaf (.child c l')) l

/-- Composite physical outgoing boundary flux or impedance `u_{ext}` reconstructed bottom-up from
the leaf solutions (`Q u^{(leaf)}` on DtN leaves, `Q H u^{(leaf)}` on ItI leaves). -/
noncomputable def treeOutgoingFlux {𝕜 : Type v} [CommRing 𝕜] :
    ∀ {nB : ℕ}, HPSSolverTree.{u, v} 𝕜 nB → (Fin nB → 𝕜) → (Fin nB → 𝕜)
  | _, .leaf prob, gRoot =>
    prob.outgoingFlux (fullHPSSolve (HPSSolverTree.leaf.{u, v} prob) gRoot .here)
  | _, .merge op children, gRoot =>
    let childT := fun c ↦ nodeT (children c)
    let childH := fun c ↦ nodeH (children c)
    let gInt := mergeS (op.assembleC childT) (op.assembleD childT) *ᵥ gRoot +
      mergeGTilde (op.assembleD childT) (op.assembleHInt childH)
    op.extractUExt fun c ↦ treeOutgoingFlux (children c) (op.childBoundary gRoot gInt c)

@[simp, grind =] theorem treeOutgoingFlux_leaf {𝕜 : Type v} [CommRing 𝕜]
    {nColloc nE nI nB : ℕ} (prob : HPSLeafProblem 𝕜 nColloc nE nI nB) (gRoot : Fin nB → 𝕜) :
    treeOutgoingFlux (HPSSolverTree.leaf.{u, v} prob) gRoot =
      prob.outgoingFlux (fullHPSSolve (HPSSolverTree.leaf.{u, v} prob) gRoot .here) := rfl
@[simp, grind =] theorem treeOutgoingFlux_merge {𝕜 : Type v} [CommRing 𝕜]
    {nExt nInt : ℕ} {ιChild : Type u} {nChildB : ιChild → ℕ}
    (op : HPSMergeOperator 𝕜 nExt nInt ιChild nChildB)
    (children : ∀ c, HPSSolverTree.{u, v} 𝕜 (nChildB c)) (gRoot : Fin nExt → 𝕜) :
    treeOutgoingFlux (.merge op children) gRoot =
      let childT := fun c ↦ nodeT (children c)
      let childH := fun c ↦ nodeH (children c)
      let gInt := mergeS (op.assembleC childT) (op.assembleD childT) *ᵥ gRoot +
        mergeGTilde (op.assembleD childT) (op.assembleHInt childH)
      op.extractUExt fun c ↦ treeOutgoingFlux (children c) (op.childBoundary gRoot gInt c) := rfl

/-- Well-posedness of every local solve operator (`L_{II}` on DtN leaves, bordered `B` on ItI
leaves) and every assembled merge interface matrix `D` throughout `t`. -/
def IsWellPosedTree {𝕜 : Type v} [CommRing 𝕜] : ∀ {nB : ℕ}, HPSSolverTree.{u, v} 𝕜 nB → Prop
  | _, .leaf prob => prob.IsWellPosed
  | _, .merge op children =>
    IsUnit (op.assembleD fun c ↦ nodeT (children c)) ∧ ∀ c, IsWellPosedTree (children c)

@[simp, grind =] theorem isWellPosedTree_leaf {𝕜 : Type v} [CommRing 𝕜] {nColloc nE nI nB : ℕ}
    (prob : HPSLeafProblem 𝕜 nColloc nE nI nB) :
    IsWellPosedTree (HPSSolverTree.leaf.{u, v} prob) ↔ prob.IsWellPosed := Iff.rfl
@[simp, grind =] theorem isWellPosedTree_merge {𝕜 : Type v} [CommRing 𝕜] {nExt nInt : ℕ}
    {ιChild : Type u} {nChildB : ιChild → ℕ}
    (op : HPSMergeOperator 𝕜 nExt nInt ιChild nChildB)
    (children : ∀ c, HPSSolverTree.{u, v} 𝕜 (nChildB c)) :
    IsWellPosedTree (.merge op children) ↔
      IsUnit (op.assembleD fun c ↦ nodeT (children c)) ∧
        ∀ c, IsWellPosedTree (children c) := Iff.rfl

/-- Compatibility of `extractUExt` and `interfaceJump` with the assembled merge blocks
`(A, B, C, D, h_ext, h_int)` (`eq:merge_lin_system`). -/
def IsFluxConsistentTree {𝕜 : Type v} [CommRing 𝕜] : ∀ {nB : ℕ}, HPSSolverTree.{u, v} 𝕜 nB → Prop
  | _, .leaf _ => True
  | _, .merge op children =>
    (∀ T h gExt gInt,
      op.extractUExt (fun c ↦ T c *ᵥ op.childBoundary gExt gInt c + h c) =
        op.assembleA T *ᵥ gExt + op.assembleB T *ᵥ gInt + op.assembleHExt h ∧
      op.interfaceJump gInt (fun c ↦ T c *ᵥ op.childBoundary gExt gInt c + h c) =
        op.assembleC T *ᵥ gExt + op.assembleD T *ᵥ gInt + op.assembleHInt h) ∧
    ∀ c, IsFluxConsistentTree (children c)

@[simp] theorem isFluxConsistentTree_leaf {𝕜 : Type v} [CommRing 𝕜] {nColloc nE nI nB : ℕ}
    (prob : HPSLeafProblem 𝕜 nColloc nE nI nB) :
    IsFluxConsistentTree (HPSSolverTree.leaf.{u, v} prob) := trivial
@[simp, grind =] theorem isFluxConsistentTree_merge {𝕜 : Type v} [CommRing 𝕜]
    {nExt nInt : ℕ} {ιChild : Type u} {nChildB : ιChild → ℕ}
    (op : HPSMergeOperator 𝕜 nExt nInt ιChild nChildB)
    (children : ∀ c, HPSSolverTree.{u, v} 𝕜 (nChildB c)) :
    IsFluxConsistentTree (.merge op children) ↔
      (∀ T h gExt gInt,
        op.extractUExt (fun c ↦ T c *ᵥ op.childBoundary gExt gInt c + h c) =
          op.assembleA T *ᵥ gExt + op.assembleB T *ᵥ gInt + op.assembleHExt h ∧
        op.interfaceJump gInt (fun c ↦ T c *ᵥ op.childBoundary gExt gInt c + h c) =
          op.assembleC T *ᵥ gExt + op.assembleD T *ᵥ gInt + op.assembleHInt h) ∧
      ∀ c, IsFluxConsistentTree (children c) := Iff.rfl

/-- Recursive predicate asserting that every internal merge node in `t` satisfies the coupled
interface system `A g_ext + B g_int = u_ext - h_ext ∧ C g_ext + D g_int = -h_int` and zero
interface continuity residual `interfaceJump g_int uChild = 0`. -/
def AllInternalMergeSystemsHold {𝕜 : Type v} [CommRing 𝕜] :
    ∀ {nB : ℕ}, HPSSolverTree.{u, v} 𝕜 nB → (Fin nB → 𝕜) → Prop
  | _, .leaf _, _ => True
  | _, .merge op children, gExt =>
    let childT := fun c ↦ nodeT (children c)
    let childH := fun c ↦ nodeH (children c)
    let gInt := mergeS (op.assembleC childT) (op.assembleD childT) *ᵥ gExt +
      mergeGTilde (op.assembleD childT) (op.assembleHInt childH)
    let uChild := fun c ↦ treeOutgoingFlux (children c) (op.childBoundary gExt gInt c)
    (op.assembleA childT *ᵥ gExt + op.assembleB childT *ᵥ gInt =
        op.extractUExt uChild - op.assembleHExt childH ∧
      op.assembleC childT *ᵥ gExt + op.assembleD childT *ᵥ gInt = -op.assembleHInt childH ∧
      op.interfaceJump gInt uChild = 0) ∧
      ∀ c, AllInternalMergeSystemsHold (children c) (op.childBoundary gExt gInt c)

/-- **Global Multi-Level HPS Exactness Theorem (Sections 3.2–3.4)**:
For every well-posed and flux-consistent HPS solver tree `t` (with DtN or ItI leaves) and root
boundary vector `gRoot`, the downward-pass leaf solutions `u = fullHPSSolve t gRoot` satisfy:
1. Interior collocation PDE `L(I_i, :) u^{(leaf)} = f_I^{(leaf)}` on every leaf;
2. Incoming boundary condition `u^{(leaf)}|_{I_e} = P g^{(leaf)}` (DtN) or
   `G u^{(leaf)} = P g^{(leaf)}` (ItI) on every leaf;
3. Coupled block interface constraints `A g_ext + B g_int = u_ext - h_ext`,
   `C g_ext + D g_int = -h_int`, and interface continuity `interfaceJump g_int uChild = 0` at every
   internal node;
4. Root Poincaré--Steklov identity `treeOutgoingFlux t gRoot = T^{(root)} gRoot + h^{(root)}`. -/
theorem fullHPSSolve_global_exactness {𝕜 : Type v} [CommRing 𝕜] {nB : ℕ}
    (t : HPSSolverTree.{u, v} 𝕜 nB) (hwp : IsWellPosedTree t) (hfc : IsFluxConsistentTree t)
    (gRoot : Fin nB → 𝕜) :
    (∀ l : TreeLeafIdx t, leafCollocationEval t (fullHPSSolve t gRoot) l = leafSourceVec t l) ∧
    (∀ l : TreeLeafIdx t, leafBoundaryTrace t (fullHPSSolve t gRoot) l =
        leafInterpolatedBoundary t (propagatedLeafBoundary t gRoot) l) ∧
    AllInternalMergeSystemsHold t gRoot ∧
    treeOutgoingFlux t gRoot = nodeT t *ᵥ gRoot + nodeH t := by
  induction t with
  | leaf prob =>
    obtain ⟨hCol, hBdry, hOut⟩ := prob.localSolve_eq hwp gRoot
    refine ⟨fun l ↦ ?_, fun l ↦ ?_, trivial, hOut⟩
    · cases l; exact hCol
    · cases l; exact hBdry
  | merge op children ih =>
    obtain ⟨hD, hwpChild⟩ := hwp
    obtain ⟨hAsm, hfcChild⟩ := hfc
    set childT := fun c ↦ nodeT (children c)
    set childH := fun c ↦ nodeH (children c)
    set A := op.assembleA childT; set B := op.assembleB childT
    set C := op.assembleC childT; set D := op.assembleD childT
    set hExt := op.assembleHExt childH; set hInt := op.assembleHInt childH
    set gInt := mergeS C D *ᵥ gRoot + mergeGTilde D hInt
    have hrec := fun c ↦ ih c (hwpChild c) (hfcChild c) (op.childBoundary gRoot gInt c)
    have huChild : (fun c ↦ treeOutgoingFlux (children c) (op.childBoundary gRoot gInt c)) =
        fun c ↦ childT c *ᵥ op.childBoundary gRoot gInt c + childH c :=
      funext fun c ↦ (hrec c).2.2.2
    obtain ⟨hExtEq, hJumpEq⟩ := hAsm childT childH gRoot gInt
    set uTarget := mergeT A B C D *ᵥ gRoot + mergeH B D hExt hInt
    have hSchur := (mergeSystem_iff_schurOutputs A B C D hD hExt hInt gRoot uTarget gInt).mpr
      ⟨rfl, rfl⟩
    have huExtEq : op.extractUExt
        (fun c ↦ treeOutgoingFlux (children c) (op.childBoundary gRoot gInt c)) = uTarget := by
      rw [huChild, hExtEq]
      exact (eq_add_of_sub_eq hSchur.1.symm).symm
    have hJumpZero : op.interfaceJump gInt
        (fun c ↦ treeOutgoingFlux (children c) (op.childBoundary gRoot gInt c)) = 0 := by
      rw [huChild, hJumpEq, hSchur.2, neg_add_cancel]
    refine ⟨?_, ?_, ⟨⟨by rw [huExtEq]; exact hSchur.1, hSchur.2, hJumpZero⟩,
      fun c ↦ (hrec c).2.2.1⟩, huExtEq⟩
    · intro l; cases l with | child c l' => exact (hrec c).1 l'
    · intro l; cases l with | child c l' => exact (hrec c).2.1 l'

/-- Concrete two-leaf DtN domain-decomposition tree witness establishing joint non-vacuity of
`IsWellPosedTree` and `IsFluxConsistentTree`. -/
theorem exists_wellPosed_fluxConsistent_twoLeafTree :
    ∃ t : HPSSolverTree.{0, 0} ℝ 2, IsWellPosedTree t ∧ IsFluxConsistentTree t := by
  let leafProb : ℝ → HPSLeafProblem ℝ 2 1 1 2 := fun s ↦
    .dtn finSumFinEquiv !![1, 0; 1, -2] !![1, 1] !![1, -1; 1, -1] (fun _ ↦ s)
  let mergeOp : HPSMergeOperator ℝ 2 1 Bool (fun _ ↦ 2) :=
    { assembleA := fun T ↦ !![T false 0 0, 0; 0, T true 1 1]
      assembleB := fun T ↦ !![T false 0 1; T true 1 0]
      assembleC := fun T ↦ !![T false 1 0, T true 0 1]
      assembleD := fun T ↦ !![T false 1 1 + T true 0 0]
      assembleHExt := fun h ↦ ![h false 0, h true 1]
      assembleHInt := fun h ↦ ![h false 1 + h true 0]
      childBoundary := fun gExt gInt c ↦ if c then ![gInt 0, gExt 1] else ![gExt 0, gInt 0]
      extractUExt := fun uChild ↦ ![uChild false 0, uChild true 1]
      interfaceJump := fun _ uChild ↦ ![uChild false 1 + uChild true 0] }
  refine ⟨.merge mergeOp (fun b ↦ .leaf (leafProb (if b then 2 else -4))), ?_, ?_⟩
  · simp only [isWellPosedTree_merge, isWellPosedTree_leaf]
    refine ⟨?_, fun b ↦ ?_⟩
    · have hEntry : ∀ (r c : Fin 2),
          dtnLocalT (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2) !![1, 0; 1, -2] !![1, 1]
            !![1, -1; 1, -1] r c = (1 / 2 : ℝ) := by
        intro r c
        set e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
        set L : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, -2]
        set P : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
        set Q : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 1, -1]
        set M := L.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
        have hM0 : M 0 0 = -2 := rfl
        have hInv : M⁻¹ 0 0 = (-1 / 2 : ℝ) := by
          have hdet : IsUnit M.det := by
            rw [Matrix.det_fin_one, hM0]; exact isUnit_iff_ne_zero.mpr (by norm_num)
          have hmul := congrArg (fun X ↦ X 0 0) (Matrix.mul_nonsing_inv M hdet)
          simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq, hM0] at hmul; linarith
        have hY0 : dtnLocalY e L P 0 c = 1 := by
          rw [dtnLocalY_apply, (by decide : e.symm 0 = Sum.inl 0)]; fin_cases c <;> rfl
        have hY1 : dtnLocalY e L P 1 c = (1 / 2 : ℝ) := by
          rw [dtnLocalY_apply, (by decide : e.symm 1 = Sum.inr 0)]
          simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_one]
          change -(M⁻¹ 0 0 * L 1 0 * P 0 c) = _
          rw [hInv]; fin_cases c <;> norm_num [L, P]
        rw [dtnLocalT_apply, Matrix.mul_apply, Fin.sum_univ_two, hY0, hY1]
        fin_cases r <;> norm_num [Q]
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]
      simp only [mergeOp, nodeT_leaf, leafProb, HPSLeafProblem.localT_dtn,
        Bool.false_eq_true, ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero]
      rw [hEntry 1 1, hEntry 0 0]; exact isUnit_iff_ne_zero.mpr (by norm_num)
    · rw [HPSLeafProblem.isWellPosed_dtn, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]
      have hfs : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2) (Sum.inr 0) = 1 := by decide
      dsimp [leafProb]; rw [hfs]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  · simp only [isFluxConsistentTree_merge, isFluxConsistentTree_leaf]
    refine ⟨fun T h gExt gInt ↦ ⟨?_, ?_⟩, fun _ ↦ trivial⟩
    · ext i; fin_cases i <;>
        simp [mergeOp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · ext i; fin_cases i
      simp [mergeOp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- Concrete two-leaf ItI domain-decomposition tree witness establishing joint non-vacuity of
`IsWellPosedTree` and `IsFluxConsistentTree` for `HPSLeafProblem.iti` and `gInt`-coupled
`interfaceJump`. -/
theorem exists_wellPosed_fluxConsistent_twoLeafItITree :
    ∃ t : HPSSolverTree.{0, 0} ℂ 2, IsWellPosedTree t ∧ IsFluxConsistentTree t := by
  let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
  let G : Matrix (Fin 1) (Fin 2) ℂ := !![1, 0]
  let L : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 1, -2]
  let P : Matrix (Fin 1) (Fin 2) ℂ := !![1, 1]
  let Q : Matrix (Fin 2) (Fin 2) ℂ := 1
  let H : Matrix (Fin 2) (Fin 2) ℂ := !![1, -1; 1, -1]
  let leafProb : ℂ → HPSLeafProblem ℂ 2 1 1 2 := fun s ↦ .iti e G L P Q H (fun _ ↦ s)
  let Bsub : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ := (itiLocalB e G L).submatrix id e
  let Binv : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
    Matrix.fromBlocks !![1] !![0] !![1 / 2] !![-1 / 2]
  have hBmat : Bsub = Matrix.fromBlocks !![(1 : ℂ)] !![0] !![1] !![-2] := by
    ext r c
    rcases r with r | r <;> rcases c with c | c <;> fin_cases r <;> fin_cases c <;> rfl
  have hBmul : Bsub * Binv = 1 ∧ Binv * Bsub = 1 := by
    rw [hBmat]
    constructor <;>
      (dsimp only [Binv]; rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one];
        congr 1 <;> (ext i j; fin_cases i; fin_cases j; norm_num [Matrix.mul_apply]))
  have hBunit : IsUnit Bsub := isUnit_iff_exists.mpr ⟨Binv, hBmul.1, hBmul.2⟩
  have hBinvEq : Bsub⁻¹ = Binv := Matrix.inv_eq_right_inv hBmul.1
  have hEntry : ∀ (s : ℂ) (r c : Fin 2), (leafProb s).localT r c = (1 / 2 : ℂ) := by
    intro s r c
    have hY0 : itiLocalY e G L P 0 c = 1 := by
      rw [itiLocalY_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.submatrix_apply,
        id_eq, itiLocalBInv_apply, (by decide : e.symm 0 = Sum.inl 0), hBinvEq]
      fin_cases c <;> simp [Binv, P]
    have hY1 : itiLocalY e G L P 1 c = (1 / 2 : ℂ) := by
      rw [itiLocalY_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.submatrix_apply,
        id_eq, itiLocalBInv_apply, (by decide : e.symm 1 = Sum.inr 0), hBinvEq]
      fin_cases c <;> simp [Binv, P]
    rw [HPSLeafProblem.localT_iti, itiLocalT_apply]; dsimp only [Q]
    rw [Matrix.one_mul, Matrix.mul_apply, Fin.sum_univ_two, hY0, hY1]
    fin_cases r <;> simp [H] <;> norm_num
  let mergeOp : HPSMergeOperator ℂ 2 2 Bool (fun _ ↦ 2) :=
    { assembleA := fun T ↦ !![T false 0 0, 0; 0, T true 1 1]
      assembleB := fun T ↦ !![T false 0 1, 0; 0, T true 1 0]
      assembleC := fun T ↦ !![0, T true 0 1; T false 1 0, 0]
      assembleD := fun T ↦ !![1, T true 0 0; T false 1 1, 1]
      assembleHExt := fun h ↦ ![h false 0, h true 1]
      assembleHInt := fun h ↦ ![h true 0, h false 1]
      childBoundary := fun gExt gInt c ↦ if c then ![gInt 1, gExt 1] else ![gExt 0, gInt 0]
      extractUExt := fun uChild ↦ ![uChild false 0, uChild true 1]
      interfaceJump := fun gInt uChild ↦ ![uChild true 0 + gInt 0, uChild false 1 + gInt 1] }
  refine ⟨.merge mergeOp (fun b ↦ .leaf (leafProb (if b then 2 else -4))), ?_, ?_⟩
  · simp only [isWellPosedTree_merge, isWellPosedTree_leaf]
    refine ⟨?_, fun _ ↦ hBunit⟩
    let Dinv : Matrix (Fin 2) (Fin 2) ℂ := !![4 / 3, -2 / 3; -2 / 3, 4 / 3]
    have hD_eq : mergeOp.assembleD (fun c ↦ nodeT (.leaf (leafProb (if c then 2 else -4)))) =
        !![(1 : ℂ), 1 / 2; 1 / 2, 1] := by
      ext i j; simp only [mergeOp, nodeT_leaf]
      fin_cases i <;> fin_cases j <;> simp [hEntry]
    rw [hD_eq, isUnit_iff_exists]; refine ⟨Dinv, ?_, ?_⟩ <;>
      (ext i j; fin_cases i <;> fin_cases j <;> simp [Dinv, Matrix.mul_apply] <;> norm_num)
  · simp only [isFluxConsistentTree_merge, isFluxConsistentTree_leaf]
    refine ⟨fun T h gExt gInt ↦ ⟨?_, ?_⟩, fun _ ↦ trivial⟩
    · ext i; fin_cases i <;>
        simp [mergeOp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · ext i; fin_cases i <;>
        simp [mergeOp, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Recomputes local solution `u^{(l)} = Y^{(l)} g^{(l)} + v^{(l)}` at leaf `l` from
`(L^{(l)}, f_I^{(l)}, g^{(l)})` (`alg:baseline_recomputation`, line 70). -/
noncomputable def recomputeLeafAt {𝕜 : Type v} [CommRing 𝕜] :
    ∀ {nB : ℕ} (t : HPSSolverTree.{u, v} 𝕜 nB) (l : TreeLeafIdx t),
      (Fin (leafPanelDim l) → 𝕜) → (Fin (leafCollocDim l) → 𝕜)
  | _, .leaf prob, .here, gLeaf => prob.localY *ᵥ gLeaf + prob.localV
  | _, .merge _ children, .child c l, gLeaf => recomputeLeafAt (children c) l gLeaf

/-- Batched leaf-recomputation HPS solver (`alg:baseline_recomputation`,
`hardware_acceleration.tex:48-74`): discards leaf `(Y^{(i)}, v^{(i)})` in Pass 1, propagates
`gRoot` via `propagatedLeafBoundary`, and recomputes `u^{(i)}` per batch `batchOf`. -/
noncomputable def leafRecomputationSolve {𝕜 : Type v} [CommRing 𝕜] {nB : ℕ} {BatchIdx : Type*}
    (t : HPSSolverTree.{u, v} 𝕜 nB) (batchOf : TreeLeafIdx t → BatchIdx) (gRoot : Fin nB → 𝕜)
    (l : TreeLeafIdx t) : Fin (leafCollocDim l) → 𝕜 :=
  let gLeaves := propagatedLeafBoundary t gRoot
  let solveBatch := fun (b : BatchIdx) (lb : { l' : TreeLeafIdx t // batchOf l' = b }) ↦
    recomputeLeafAt t lb.1 (gLeaves lb.1)
  solveBatch (batchOf l) ⟨l, rfl⟩
theorem leafRecomputationSolve_def {𝕜 : Type v} [CommRing 𝕜] {nB : ℕ} {BatchIdx : Type*}
    (t : HPSSolverTree.{u, v} 𝕜 nB) (batchOf : TreeLeafIdx t → BatchIdx) (gRoot : Fin nB → 𝕜)
    (l : TreeLeafIdx t) :
    leafRecomputationSolve t batchOf gRoot l =
      recomputeLeafAt t l (propagatedLeafBoundary t gRoot l) := rfl
@[simp, grind =] theorem leafRecomputationSolve_apply {𝕜 : Type v} [CommRing 𝕜] {nB : ℕ}
    {BatchIdx : Type*} (t : HPSSolverTree.{u, v} 𝕜 nB) (batchOf : TreeLeafIdx t → BatchIdx)
    (gRoot : Fin nB → 𝕜) (l : TreeLeafIdx t) :
    leafRecomputationSolve t batchOf gRoot l =
      recomputeLeafAt t l (propagatedLeafBoundary t gRoot l) := rfl

/-- **Batched Leaf Recomputation Exact Equivalence (`alg:baseline_recomputation`)**:
For every HPS solver tree `t`, every batch partition `batchOf : TreeLeafIdx t → BatchIdx`, and
every root boundary vector `gRoot`, `leafRecomputationSolve` equals `fullHPSSolve` identically. -/
theorem leafRecomputationSolve_eq_fullHPSSolve {𝕜 : Type v} [CommRing 𝕜] {nB : ℕ}
    {BatchIdx : Type*} (t : HPSSolverTree.{u, v} 𝕜 nB) (batchOf : TreeLeafIdx t → BatchIdx)
    (gRoot : Fin nB → 𝕜) :
    leafRecomputationSolve t batchOf gRoot = fullHPSSolve t gRoot := by
  induction t with
  | leaf _ => funext l; cases l; rfl
  | merge _ _ ih =>
    funext l; cases l with
    | child c l' => exact congrFun (ih c (fun l'' ↦ batchOf (.child c l'')) _) l'

/-- Cut of an `HPSSolverTree` along an arbitrary frontier of maximal complete subtrees `{m_j}`
(`alg:our_recomputation`, `fig:our_recomputation`). -/
inductive HPSSubtreeCut {𝕜 : Type v} :
    ∀ {nB : ℕ}, HPSSolverTree.{u, v} 𝕜 nB → Type (max (u + 1) v) where
  /-- Frontier complete subtree `m_j` whose internal operators are discarded in Pass 1 and
  recomputed locally in Pass 2. -/
  | subtree {nB : ℕ} (sub : HPSSolverTree.{u, v} 𝕜 nB) : HPSSubtreeCut sub
  /-- Top-level merge node above the subtree frontier. -/
  | topMerge {nExt nInt : ℕ} {ιChild : Type u} {nChildB : ιChild → ℕ}
      (op : HPSMergeOperator 𝕜 nExt nInt ιChild nChildB)
      (children : ∀ c, HPSSolverTree.{u, v} 𝕜 (nChildB c))
      (childCuts : ∀ c, HPSSubtreeCut (children c)) : HPSSubtreeCut (.merge op children)

/-- Canonical depth-`topLevels` subtree cut (`hardware_acceleration.tex:31-35,43`). -/
def subtreeCutAtTopDepth {𝕜 : Type v} :
    ℕ → ∀ {nB : ℕ} (t : HPSSolverTree.{u, v} 𝕜 nB), HPSSubtreeCut t
  | 0, _, t => .subtree t
  | _ + 1, _, .leaf prob => .subtree (.leaf prob)
  | k + 1, _, .merge op children =>
    .topMerge op children (fun c ↦ subtreeCutAtTopDepth k (children c))

/-- Top-level Poincaré--Steklov matrix `T` assembled from Pass-1 frontier subtree summaries
`(nodeT m_j, nodeH m_j)` (`alg:our_recomputation`, lines 85–93). -/
noncomputable def cutSummaryT {𝕜 : Type v} [CommRing 𝕜] :
    ∀ {nB : ℕ} {t : HPSSolverTree.{u, v} 𝕜 nB}, HPSSubtreeCut t → Matrix (Fin nB) (Fin nB) 𝕜
  | _, _, .subtree sub => nodeT sub
  | _, _, .topMerge op _ childCuts =>
    let childT := fun c ↦ cutSummaryT (childCuts c)
    mergeT (op.assembleA childT) (op.assembleB childT) (op.assembleC childT) (op.assembleD childT)

/-- Top-level outgoing vector `h` assembled from Pass-1 frontier subtree summaries
`(nodeT m_j, nodeH m_j)` (`alg:our_recomputation`, lines 85–93). -/
noncomputable def cutSummaryH {𝕜 : Type v} [CommRing 𝕜] :
    ∀ {nB : ℕ} {t : HPSSolverTree.{u, v} 𝕜 nB}, HPSSubtreeCut t → (Fin nB → 𝕜)
  | _, _, .subtree sub => nodeH sub
  | _, _, .topMerge op _ childCuts =>
    let childT := fun c ↦ cutSummaryT (childCuts c)
    let childH := fun c ↦ cutSummaryH (childCuts c)
    mergeH (op.assembleB childT) (op.assembleD childT)
      (op.assembleHExt childH) (op.assembleHInt childH)

private lemma cutSummaryT_eq_nodeT {𝕜 : Type v} [CommRing 𝕜] {nB : ℕ}
    {t : HPSSolverTree.{u, v} 𝕜 nB} (cut : HPSSubtreeCut t) : cutSummaryT cut = nodeT t := by
  induction cut with
  | subtree _ => rfl
  | topMerge _ children childCuts ih =>
    have hT : (fun c ↦ cutSummaryT (childCuts c)) = fun c ↦ nodeT (children c) := funext ih
    dsimp only [cutSummaryT, nodeT]; rw [hT]

private lemma cutSummaryH_eq_nodeH {𝕜 : Type v} [CommRing 𝕜] {nB : ℕ}
    {t : HPSSolverTree.{u, v} 𝕜 nB} (cut : HPSSubtreeCut t) : cutSummaryH cut = nodeH t := by
  induction cut with
  | subtree _ => rfl
  | topMerge _ children childCuts ih =>
    have hT : (fun c ↦ cutSummaryT (childCuts c)) = fun c ↦ nodeT (children c) :=
      funext fun c ↦ cutSummaryT_eq_nodeT (childCuts c)
    have hH : (fun c ↦ cutSummaryH (childCuts c)) = fun c ↦ nodeH (children c) := funext ih
    dsimp only [cutSummaryH, nodeH]; rw [hT, hH]

/-- Complete-subtree recomputation HPS solver (`alg:our_recomputation`,
`hardware_acceleration.tex:76-106`): propagates `gRoot` through the top tree using only frontier
summaries `(cutSummaryT, cutSummaryH)` and re-runs `fullHPSSolve` locally inside each frontier
complete subtree `m_j`. -/
noncomputable def subtreeRecomputationSolve {𝕜 : Type v} [CommRing 𝕜] :
    ∀ {nB : ℕ} {t : HPSSolverTree.{u, v} 𝕜 nB},
      HPSSubtreeCut t → (Fin nB → 𝕜) → ∀ l : TreeLeafIdx t, Fin (leafCollocDim l) → 𝕜
  | _, _, .subtree sub, gSubRoot, l => fullHPSSolve sub gSubRoot l
  | _, _, .topMerge op _ childCuts, gRoot, .child c l =>
    let childT := fun c' ↦ cutSummaryT (childCuts c')
    let childH := fun c' ↦ cutSummaryH (childCuts c')
    let gInt := mergeS (op.assembleC childT) (op.assembleD childT) *ᵥ gRoot +
      mergeGTilde (op.assembleD childT) (op.assembleHInt childH)
    subtreeRecomputationSolve (childCuts c) (op.childBoundary gRoot gInt c) l

@[simp, grind =] theorem subtreeRecomputationSolve_topMerge {𝕜 : Type v} [CommRing 𝕜]
    {nExt nInt : ℕ} {ιChild : Type u} {nChildB : ιChild → ℕ}
    (op : HPSMergeOperator 𝕜 nExt nInt ιChild nChildB)
    (children : ∀ c, HPSSolverTree.{u, v} 𝕜 (nChildB c))
    (childCuts : ∀ c, HPSSubtreeCut (children c))
    (gRoot : Fin nExt → 𝕜) (c : ιChild) (l : TreeLeafIdx (children c)) :
    subtreeRecomputationSolve (.topMerge op children childCuts) gRoot (.child c l) =
      let childT := fun c' ↦ cutSummaryT (childCuts c')
      let childH := fun c' ↦ cutSummaryH (childCuts c')
      let gInt := mergeS (op.assembleC childT) (op.assembleD childT) *ᵥ gRoot +
        mergeGTilde (op.assembleD childT) (op.assembleHInt childH)
      subtreeRecomputationSolve (childCuts c) (op.childBoundary gRoot gInt c) l := rfl

private lemma fullHPSSolve_merge_child {𝕜 : Type v} [CommRing 𝕜]
    {nExt nInt : ℕ} {ιChild : Type u} {nChildB : ιChild → ℕ}
    (op : HPSMergeOperator 𝕜 nExt nInt ιChild nChildB)
    (children : ∀ c, HPSSolverTree.{u, v} 𝕜 (nChildB c))
    (gRoot : Fin nExt → 𝕜) (c : ιChild) (l : TreeLeafIdx (children c)) :
    fullHPSSolve (.merge op children) gRoot (.child c l) =
      let childT := fun c' ↦ nodeT (children c')
      let childH := fun c' ↦ nodeH (children c')
      let gInt := mergeS (op.assembleC childT) (op.assembleD childT) *ᵥ gRoot +
        mergeGTilde (op.assembleD childT) (op.assembleHInt childH)
      fullHPSSolve (children c) (op.childBoundary gRoot gInt c) l := rfl

/-- **Complete-Subtree Recomputation Exact Equivalence (`alg:our_recomputation`)**:
For every HPS solver tree `t`, every frontier decomposition `cut : HPSSubtreeCut t` into complete
subtrees `{m_j}`, and every root boundary vector `gRoot`, `subtreeRecomputationSolve` agrees
identically with `fullHPSSolve` at every collocation point of every leaf. -/
theorem subtreeRecomputationSolve_eq_fullHPSSolve {𝕜 : Type v} [CommRing 𝕜] {nB : ℕ}
    {t : HPSSolverTree.{u, v} 𝕜 nB} (cut : HPSSubtreeCut t) (gRoot : Fin nB → 𝕜) :
    subtreeRecomputationSolve cut gRoot = fullHPSSolve t gRoot := by
  induction cut with
  | subtree _ => rfl
  | topMerge _ children childCuts ih =>
    funext l; cases l with | child c l' =>
      rw [subtreeRecomputationSolve_topMerge, fullHPSSolve_merge_child]
      have hT : (fun c' ↦ cutSummaryT (childCuts c')) = fun c' ↦ nodeT (children c') :=
        funext fun c' ↦ cutSummaryT_eq_nodeT (childCuts c')
      have hH : (fun c' ↦ cutSummaryH (childCuts c')) = fun c' ↦ nodeH (children c') :=
        funext fun c' ↦ cutSummaryH_eq_nodeH (childCuts c')
      dsimp only
      rw [hT, hH]
      exact congrFun (ih c _) l'

end MultiLevelHPS

end Papers.arxiv_2503_17535

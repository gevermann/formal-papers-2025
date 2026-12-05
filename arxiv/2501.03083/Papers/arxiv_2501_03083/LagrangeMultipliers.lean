module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Chemin, Jonathan Lambrechts,
   Nicolas Moës, Jean-François Remacle, "Solving the Porous Medium Equation with the eXtreme
   Mesh deformation approach (X-Mesh)", arXiv:2501.03083, https://arxiv.org/abs/2501.03083v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandre Chemin, Jonathan Lambrechts, Nicolas Moës, and Jean-François Remacle, "Solving the
Porous Medium Equation with the eXtreme Mesh deformation approach (X-Mesh)", arXiv:2501.03083
(2025-01-06), https://arxiv.org/abs/2501.03083v1. Original paper copyright (c) 2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2501_03083/README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Newton–Raphson with Lagrange Multipliers, Active-Set Updates, and Mass Balance

This module formalizes Section 3.2 ("Computation of solution $U^k_{n+1}$ associated to
$\mathbf{X}_{n+1}^k$") of Alexandre Chemin, Jonathan Lambrechts, Nicolas Moës, and
Jean-François Remacle, *Solving the Porous Medium Equation with the eXtreme Mesh deformation
approach (X-Mesh)* (`arXiv:2501.03083v1`).

To enforce non-negativity of the discrete Porous Medium Equation iterate while mesh vertices do not
yet resolve the sharp interface $\Gamma^h_{n+1}$, Section 3.2 augments the unconstrained
Newton–Raphson linear update with Lagrange multipliers enforcing homogeneous
Dirichlet conditions on an active vertex subset $\mathcal{D} \subset \mathcal{N}$. We develop:

1. **Unconstrained and Lagrange-modified Newton–Raphson block systems (`\label{eq:NR}`,
Algorithm `\label{alg:NRmod}`)**:
   - `nrUpdateSystem`: unconstrained Newton–Raphson step $H_j U_{j+1} = H_j U_j - G_j$.
   - `activeConstraintSet` and `nrModActiveSet`: active vertex set
     $\mathcal{D} = \{m \in \mathcal{N} \mid U_j^m < 0 \text{ or } \lambda_j^m > 0\}$ and its
     Algorithm 2 initialization ($\emptyset$ at $j = 0$).
   - Free/constrained subblocks `freeBlock`, `freeDirichletBlock`, `dirichletFreeBlock`,
     `dirichletBlock`, `extendZeroDirichlet`, the $3 \times 3$ block saddle-point system
     `nrModFullSystem`, and the condensed $2 \times 2$ block lower-triangular
     system `nrModReducedSystem`.
   - Equivalence of the full and reduced systems (`nrModFullSystem_iff_nrModReducedSystem`),
     exact multiplier formula on $\mathcal{D}$, reduction to `nrUpdateSystem` when
     $\mathcal{D} = \emptyset$ (`nrModFullSystem_empty_iff`), determinant and unit
     characterizations via `IsUnit (freeBlock H D).det`, and unique solvability
     (`existsUnique_nrModReducedSystem_of_isUnit`, `existsUnique_nrModFullSystem_of_isUnit`).

2. **Lagrange-modified discrete variational problem and residual gradient (`\label{eq:defrLag}`,
   Algorithm `\label{alg:NRmod}`)**:
   - `lagrangeResidualFunctional`, `lagrangeResidualGradient`, and `lagrangeResidualNorm`:
     discrete residual functional
     $\bar{U} \mapsto \sum_i \bar{U}^i r_i - \sum_{m \in \mathcal{D}} \bar{U}^m \lambda^m$, its
     exact Euclidean gradient on `EuclideanSpace ℝ ι`, and the Algorithm 2 stopping norm
     $\epsilon = \|\nabla_{\bar{U}} (\dots)\|_2$.
   - `LagrangeVariationalEq`: constrained discrete variational system.
   - Nodal characterization `lagrangeVariationalEq_iff`, vanishing-gradient characterization
     `lagrangeVariationalEq_iff_norm_eq_zero`, and exact recovery of the unconstrained
     variational problem when $\mathcal{D} = \emptyset$ (`lagrangeVariationalEq_empty_iff`).

3. **Mass balance under Lagrange multipliers and conservation upon convergence**:
   - `feField`: finite element expansion $u^h(x) = \sum_i U^i \phi_i(x)$ and integral mass
     expansion under nodal basis integrability.
   - `massBalance_of_lagrangeVariationalEq`: evaluating `\label{eq:defrLag}` against
     $\bar{U} \equiv 1$ yields
     $\int_\Omega u^h_{n+1} - \int_\Omega u^h_n = \sum_{m \in \mathcal{D}} \lambda^m$.
   - `massLoss_pos_of_lagrangeVariationalEq` and `massConserved_of_lagrangeVariationalEq_empty`.

4. **Concrete `Fin 3` witness**:
   - `fin3LagrangeWitness`: explicit 3-node discretization on $[0, 1]$ with $\mathcal{D} = \{2\}$,
     invertible $2 \times 2$ free block, $U_{\text{next}}(2) = 0$, and $\lambda(2) = 1/2 > 0$.

## Main declarations

* Newton–Raphson & active sets: `nrUpdateSystem`, `activeConstraintSet`, `nrModActiveSet`,
  `freeBlock`, `freeDirichletBlock`, `dirichletFreeBlock`, `dirichletBlock`,
  `extendZeroDirichlet`, `nrModFullLHS`, `nrModFullRHS`, `nrModFullSystem`,
  `nrModReducedLHS`, `nrModReducedRHS`, `nrModReducedSystem`, `nrModFullSystem_iff_blocks`,
  `nrModReducedSystem_iff_blocks`, `nrModFullSystem_iff_nrModReducedSystem`,
  `nrModFullSystem_empty_iff`, `det_nrModReducedLHS`, `isUnit_nrModReducedLHS_iff`,
  `det_nrModFullLHS`, `isUnit_nrModFullLHS_iff`, `nrModFreeSol`, `nrModMultiplierSol`,
  `existsUnique_nrModReducedSystem_of_isUnit`, `existsUnique_nrModFullSystem_of_isUnit`.
* Variational residual & gradient: `lagrangeResidualFunctional`, `lagrangeResidualGradient`,
  `lagrangeResidualNorm`, `hasGradientAt_lagrangeResidualFunctional`,
  `gradient_lagrangeResidualFunctional`, `norm_gradient_lagrangeResidualFunctional`,
  `LagrangeVariationalEq`, `lagrangeVariationalEq_iff`,
  `lagrangeVariationalEq_iff_gradient_eq_zero`, `lagrangeVariationalEq_iff_norm_eq_zero`,
  `lagrangeVariationalEq_empty_iff`.
* Mass balance & recovery: `feField`, `setIntegral_feField`, `sum_rNodal_eq_setIntegral_sub`,
  `massBalance_of_lagrangeVariationalEq`, `massLoss_pos_of_lagrangeVariationalEq`,
  `massConserved_of_lagrangeVariationalEq_empty`.
* Concrete `Fin 3` witness: `fin3ConstraintSet`, `fin3Jacobian`, `fin3PrevIter`, `fin3Residual`,
  `fin3NextIter`, `fin3Multiplier`, `fin3HatBasis`, `fin3LagrangeWitness`.

## Source correspondence

* Section 3.2 (`manuscript.tex`, lines 360–519):
  * `\label{eq:NR}` (line 366): `nrUpdateSystem`, `nrUpdateSystem_def`.
  * Active constraint set (line 432) & `\label{alg:NRmod}` (lines 471–489):
    `activeConstraintSet`, `nrModActiveSet`, `lagrangeResidualGradient`, `lagrangeResidualNorm`,
    `hasGradientAt_lagrangeResidualFunctional`, `norm_gradient_lagrangeResidualFunctional`.
  * `\label{eq:NRmod}` (lines 390–429) & `\label{eq:NRmod2}` (lines 435–469):
    `nrModFullLHS`, `nrModFullRHS`, `nrModFullSystem`, `nrModReducedLHS`, `nrModReducedRHS`,
    `nrModReducedSystem`, `nrModFullSystem_iff_nrModReducedSystem`, `nrModFullSystem_empty_iff`,
    `existsUnique_nrModReducedSystem_of_isUnit`, `existsUnique_nrModFullSystem_of_isUnit`.
  * `\label{eq:defrLag}` (lines 501–510): `LagrangeVariationalEq`, `lagrangeVariationalEq_iff`,
    `lagrangeVariationalEq_empty_iff`.
  * `\label{eq:massConsLag}` & convergence recovery (lines 511–519):
    `massBalance_of_lagrangeVariationalEq`, `massLoss_pos_of_lagrangeVariationalEq`,
    `massConserved_of_lagrangeVariationalEq_empty`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped Gradient InnerProductSpace

namespace Papers.arxiv_2501_03083

/-! ### 1. Unconstrained and Constrained Newton–Raphson Systems -/

section NewtonRaphson

variable {ι : Type*}

/-- Unconstrained Newton–Raphson linear update system `H *ᵥ Unext = H *ᵥ Uj - G`. -/
def nrUpdateSystem [Fintype ι] (H : Matrix ι ι ℝ) (G Uj Unext : ι → ℝ) : Prop :=
  H *ᵥ Unext = H *ᵥ Uj - G

/-- Definitional formula for `nrUpdateSystem`. -/
theorem nrUpdateSystem_def [Fintype ι] (H : Matrix ι ι ℝ) (G Uj Unext : ι → ℝ) :
    nrUpdateSystem H G Uj Unext ↔ H *ᵥ Unext = H *ᵥ Uj - G :=
  Iff.rfl

/-- Active Dirichlet vertex set `{m | Uj m < 0 ∨ 0 < lamj m}` where Lagrange multipliers enforce
homogeneous Dirichlet constraints (`manuscript.tex`, line 432 and Algorithm 2 line 481). -/
noncomputable def activeConstraintSet [Fintype ι] (Uj lamj : ι → ℝ) : Finset ι :=
  let _ := Classical.decPred fun m : ι ↦ Uj m < 0 ∨ 0 < lamj m
  Finset.univ.filter fun m ↦ Uj m < 0 ∨ 0 < lamj m

/-- Membership characterization for `activeConstraintSet`. -/
@[simp, grind =]
theorem mem_activeConstraintSet_iff [Fintype ι] {Uj lamj : ι → ℝ} {m : ι} :
    m ∈ activeConstraintSet Uj lamj ↔ Uj m < 0 ∨ 0 < lamj m := by
  simp [activeConstraintSet]

/-- Iteration-indexed active set update rule of Algorithm 2 (`\label{alg:NRmod}`, lines 477–482):
empty on the initial iteration `j = 0`, and `activeConstraintSet Uj lamj` for `j ≥ 1`. -/
noncomputable def nrModActiveSet [Fintype ι] (j : ℕ) (Uj lamj : ι → ℝ) : Finset ι :=
  if j = 0 then ∅ else activeConstraintSet Uj lamj

/-- Definitional formula for `nrModActiveSet`. -/
theorem nrModActiveSet_def [Fintype ι] (j : ℕ) (Uj lamj : ι → ℝ) :
    nrModActiveSet j Uj lamj = if j = 0 then ∅ else activeConstraintSet Uj lamj :=
  rfl

@[simp, grind =]
theorem nrModActiveSet_zero [Fintype ι] (Uj lamj : ι → ℝ) :
    nrModActiveSet 0 Uj lamj = ∅ :=
  rfl

@[simp, grind =]
theorem nrModActiveSet_succ [Fintype ι] (j : ℕ) (Uj lamj : ι → ℝ) :
    nrModActiveSet (j + 1) Uj lamj = activeConstraintSet Uj lamj := by
  simp [nrModActiveSet]

/-- If an iterate `Uj` is globally non-negative and the multipliers `lamj` are non-positive (in
particular zero), then `activeConstraintSet Uj lamj` is empty. -/
theorem activeConstraintSet_eq_empty_iff [Fintype ι] {Uj lamj : ι → ℝ} :
    activeConstraintSet Uj lamj = ∅ ↔ (∀ m : ι, 0 ≤ Uj m) ∧ (∀ m : ι, lamj m ≤ 0) := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simp only [mem_activeConstraintSet_iff, not_or, not_lt, forall_and]

/-- Principal submatrix `H^{\mathcal{F}\mathcal{F}}` on the free nodes `{i : ι // i ∉ D}`. -/
def freeBlock (H : Matrix ι ι ℝ) (D : Finset ι) :
    Matrix {i : ι // i ∉ D} {i : ι // i ∉ D} ℝ :=
  H.submatrix Subtype.val Subtype.val

/-- Coupling submatrix `H^{\mathcal{F}\mathcal{D}}` from constrained nodes to free nodes. -/
def freeDirichletBlock (H : Matrix ι ι ℝ) (D : Finset ι) :
    Matrix {i : ι // i ∉ D} {m : ι // m ∈ D} ℝ :=
  H.submatrix Subtype.val Subtype.val

/-- Coupling submatrix `H^{\mathcal{D}\mathcal{F}}` from free nodes to constrained nodes. -/
def dirichletFreeBlock (H : Matrix ι ι ℝ) (D : Finset ι) :
    Matrix {m : ι // m ∈ D} {i : ι // i ∉ D} ℝ :=
  H.submatrix Subtype.val Subtype.val

/-- Principal submatrix `H^{\mathcal{D}\mathcal{D}}` on the constrained nodes `{m : ι // m ∈ D}`. -/
def dirichletBlock (H : Matrix ι ι ℝ) (D : Finset ι) :
    Matrix {m : ι // m ∈ D} {m : ι // m ∈ D} ℝ :=
  H.submatrix Subtype.val Subtype.val

theorem freeBlock_def (H : Matrix ι ι ℝ) (D : Finset ι) :
    freeBlock H D = H.submatrix Subtype.val Subtype.val := rfl

theorem freeDirichletBlock_def (H : Matrix ι ι ℝ) (D : Finset ι) :
    freeDirichletBlock H D = H.submatrix Subtype.val Subtype.val := rfl

theorem dirichletFreeBlock_def (H : Matrix ι ι ℝ) (D : Finset ι) :
    dirichletFreeBlock H D = H.submatrix Subtype.val Subtype.val := rfl

theorem dirichletBlock_def (H : Matrix ι ι ℝ) (D : Finset ι) :
    dirichletBlock H D = H.submatrix Subtype.val Subtype.val := rfl

@[simp, grind =]
theorem freeBlock_apply (H : Matrix ι ι ℝ) (D : Finset ι) (i j : {k : ι // k ∉ D}) :
    freeBlock H D i j = H i.1 j.1 := rfl

@[simp, grind =]
theorem freeDirichletBlock_apply (H : Matrix ι ι ℝ) (D : Finset ι)
    (i : {k : ι // k ∉ D}) (m : {k : ι // k ∈ D}) :
    freeDirichletBlock H D i m = H i.1 m.1 := rfl

@[simp, grind =]
theorem dirichletFreeBlock_apply (H : Matrix ι ι ℝ) (D : Finset ι)
    (m : {k : ι // k ∈ D}) (i : {k : ι // k ∉ D}) :
    dirichletFreeBlock H D m i = H m.1 i.1 := rfl

@[simp, grind =]
theorem dirichletBlock_apply (H : Matrix ι ι ℝ) (D : Finset ι) (m n : {k : ι // k ∈ D}) :
    dirichletBlock H D m n = H m.1 n.1 := rfl

/-- Zero-extension of a vector defined on the free nodes `{i : ι // i ∉ D}` to all of `ι`, setting
entries in `D` to `0`. -/
def extendZeroDirichlet [DecidableEq ι] (D : Finset ι) (uF : {i : ι // i ∉ D} → ℝ) (i : ι) : ℝ :=
  if hi : i ∉ D then uF ⟨i, hi⟩ else 0

theorem extendZeroDirichlet_def [DecidableEq ι] (D : Finset ι)
    (uF : {i : ι // i ∉ D} → ℝ) (i : ι) :
    extendZeroDirichlet D uF i = if hi : i ∉ D then uF ⟨i, hi⟩ else 0 := rfl

@[simp, grind =]
theorem extendZeroDirichlet_of_notMem [DecidableEq ι] {D : Finset ι}
    (uF : {i : ι // i ∉ D} → ℝ) {i : ι} (hi : i ∉ D) :
    extendZeroDirichlet D uF i = uF ⟨i, hi⟩ := by
  simp [extendZeroDirichlet, hi]

@[simp, grind =]
theorem extendZeroDirichlet_of_mem [DecidableEq ι] {D : Finset ι}
    (uF : {i : ι // i ∉ D} → ℝ) {m : ι} (hm : m ∈ D) :
    extendZeroDirichlet D uF m = 0 := by
  simp [extendZeroDirichlet, hm]

/-- Restricting `extendZeroDirichlet D uF` to the free nodes `{i : ι // i ∉ D}` recovers `uF`. -/
theorem extendZeroDirichlet_comp_subtype [DecidableEq ι] (D : Finset ι)
    (uF : {i : ι // i ∉ D} → ℝ) :
    (fun i : {i : ι // i ∉ D} ↦ extendZeroDirichlet D uF i.1) = uF := by
  ext ⟨i, hi⟩
  exact extendZeroDirichlet_of_notMem uF hi

/-- If `U : ι → ℝ` vanishes on `D`, it equals the zero-extension of its restriction to `Dᶜ`. -/
theorem eq_extendZeroDirichlet_of_forall_mem_eq_zero [DecidableEq ι] {D : Finset ι} {U : ι → ℝ}
    (hU : ∀ m ∈ D, U m = 0) :
    U = extendZeroDirichlet D (fun i : {i : ι // i ∉ D} ↦ U i.1) := by
  ext i
  by_cases hi : i ∉ D
  · exact (extendZeroDirichlet_of_notMem (fun j : {j : ι // j ∉ D} ↦ U j.1) hi).symm
  · rw [not_not] at hi
    rw [hU i hi, extendZeroDirichlet_of_mem _ hi]

section BlockSystems

variable [Fintype ι] [DecidableEq ι]

private lemma sum_univ_split_finset (D : Finset ι) (f : ι → ℝ) :
    ∑ j : ι, f j = ∑ j : {j : ι // j ∉ D}, f j.1 + ∑ m : {m : ι // m ∈ D}, f m.1 := by
  rw [Finset.sum_coe_sort D (fun m ↦ f m)]
  have hnot : ∑ j : {j : ι // j ∉ D}, f j.1 = ∑ j ∈ Dᶜ, f j := by
    rw [← Finset.sum_coe_sort Dᶜ (fun j ↦ f j)]
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun j ↦ Finset.mem_compl.symm) _ _ ?_
    intro j
    rfl
  rw [hnot, add_comm, Finset.sum_add_sum_compl]

/-- Partitioning `H *ᵥ v` along the free nodes `{i // i ∉ D}` gives
`H^{\mathcal{F}\mathcal{F}} v^{\mathcal{F}} + H^{\mathcal{F}\mathcal{D}} v^{\mathcal{D}}`. -/
theorem mulVec_restrict_notMem (H : Matrix ι ι ℝ) (D : Finset ι) (v : ι → ℝ) :
    (fun i : {i : ι // i ∉ D} ↦ (H *ᵥ v) i.1) =
      freeBlock H D *ᵥ (fun j : {j : ι // j ∉ D} ↦ v j.1) +
        freeDirichletBlock H D *ᵥ (fun m : {m : ι // m ∈ D} ↦ v m.1) := by
  ext ⟨i, hi⟩
  simp only [mulVec, dotProduct, Pi.add_apply, freeBlock_apply, freeDirichletBlock_apply]
  exact sum_univ_split_finset D (fun j ↦ H i j * v j)

/-- Partitioning `H *ᵥ v` along the constrained nodes `{m // m ∈ D}` gives
`H^{\mathcal{D}\mathcal{F}} v^{\mathcal{F}} + H^{\mathcal{D}\mathcal{D}} v^{\mathcal{D}}`. -/
theorem mulVec_restrict_mem (H : Matrix ι ι ℝ) (D : Finset ι) (v : ι → ℝ) :
    (fun m : {m : ι // m ∈ D} ↦ (H *ᵥ v) m.1) =
      dirichletFreeBlock H D *ᵥ (fun j : {j : ι // j ∉ D} ↦ v j.1) +
        dirichletBlock H D *ᵥ (fun n : {n : ι // n ∈ D} ↦ v n.1) := by
  ext ⟨m, hm⟩
  simp only [mulVec, dotProduct, Pi.add_apply, dirichletFreeBlock_apply, dirichletBlock_apply]
  exact sum_univ_split_finset D (fun j ↦ H m j * v j)

/-- Left-hand `3 × 3` saddle-point block matrix of the Lagrange-modified Newton–Raphson system
(`\label{eq:NRmod}`, lines 391–397). -/
def nrModFullLHS (H : Matrix ι ι ℝ) (D : Finset ι) :
    Matrix (({i : ι // i ∉ D} ⊕ {m : ι // m ∈ D}) ⊕ {m : ι // m ∈ D})
      (({i : ι // i ∉ D} ⊕ {m : ι // m ∈ D}) ⊕ {m : ι // m ∈ D}) ℝ :=
  Matrix.fromBlocks3
    (freeBlock H D) (freeDirichletBlock H D) 0
    (dirichletFreeBlock H D) (dirichletBlock H D) (-1)
    0 (-1) 0

/-- Right-hand `3`-block vector of the Lagrange-modified Newton–Raphson system
(`\label{eq:NRmod}`, lines 406–427). -/
def nrModFullRHS (H : Matrix ι ι ℝ) (G Uj : ι → ℝ) (D : Finset ι) :
    ({i : ι // i ∉ D} ⊕ {m : ι // m ∈ D}) ⊕ {m : ι // m ∈ D} → ℝ :=
  Matrix.fromBlocks3
      (freeBlock H D) (freeDirichletBlock H D) 0
      (dirichletFreeBlock H D) (dirichletBlock H D) (0 : Matrix {m // m ∈ D} {m // m ∈ D} ℝ)
      0 0 0 *ᵥ
    Matrix.vec3 (fun i : {i // i ∉ D} ↦ Uj i.1) (fun m : {m // m ∈ D} ↦ Uj m.1) 0 -
  Matrix.vec3 (fun i : {i // i ∉ D} ↦ G i.1) (fun m : {m // m ∈ D} ↦ G m.1) 0

/-- Full `3 × 3` block Lagrange-modified Newton–Raphson system. -/
def nrModFullSystem (H : Matrix ι ι ℝ) (G Uj : ι → ℝ) (D : Finset ι)
    (Unext lam : ι → ℝ) : Prop :=
  nrModFullLHS H D *ᵥ
      Matrix.vec3 (fun i : {i // i ∉ D} ↦ Unext i.1)
        (fun m : {m // m ∈ D} ↦ Unext m.1)
        (fun m : {m // m ∈ D} ↦ lam m.1) =
    nrModFullRHS H G Uj D

/-- Left-hand `2 × 2` lower block-triangular matrix of the condensed Lagrange-modified
Newton–Raphson system (`\label{eq:NRmod2}`, lines 436–441). -/
def nrModReducedLHS (H : Matrix ι ι ℝ) (D : Finset ι) :
    Matrix ({i : ι // i ∉ D} ⊕ {m : ι // m ∈ D}) ({i : ι // i ∉ D} ⊕ {m : ι // m ∈ D}) ℝ :=
  Matrix.fromBlocks (freeBlock H D) 0 (dirichletFreeBlock H D) (-1)

/-- Right-hand `2`-block vector of the condensed Lagrange-modified Newton–Raphson system
(`\label{eq:NRmod2}`, lines 449–467). -/
def nrModReducedRHS (H : Matrix ι ι ℝ) (G Uj : ι → ℝ) (D : Finset ι) :
    {i : ι // i ∉ D} ⊕ {m : ι // m ∈ D} → ℝ :=
  Matrix.fromBlocks
      (freeBlock H D) (freeDirichletBlock H D)
      (dirichletFreeBlock H D) (dirichletBlock H D) *ᵥ
    Sum.elim (fun i : {i // i ∉ D} ↦ Uj i.1) (fun m : {m // m ∈ D} ↦ Uj m.1) -
  Sum.elim (fun i : {i // i ∉ D} ↦ G i.1) (fun m : {m // m ∈ D} ↦ G m.1)

/-- Condensed `2 × 2` block Lagrange-modified Newton–Raphson system. -/
def nrModReducedSystem (H : Matrix ι ι ℝ) (G Uj : ι → ℝ) (D : Finset ι)
    (UnextF : {i : ι // i ∉ D} → ℝ) (lamD : {m : ι // m ∈ D} → ℝ) : Prop :=
  nrModReducedLHS H D *ᵥ Sum.elim UnextF lamD = nrModReducedRHS H G Uj D

theorem nrModFullSystem_def (H : Matrix ι ι ℝ) (G Uj : ι → ℝ) (D : Finset ι)
    (Unext lam : ι → ℝ) :
    nrModFullSystem H G Uj D Unext lam ↔
      nrModFullLHS H D *ᵥ
          Matrix.vec3 (fun i : {i // i ∉ D} ↦ Unext i.1)
            (fun m : {m // m ∈ D} ↦ Unext m.1)
            (fun m : {m // m ∈ D} ↦ lam m.1) =
        nrModFullRHS H G Uj D :=
  Iff.rfl

theorem nrModReducedSystem_def (H : Matrix ι ι ℝ) (G Uj : ι → ℝ) (D : Finset ι)
    (UnextF : {i : ι // i ∉ D} → ℝ) (lamD : {m : ι // m ∈ D} → ℝ) :
    nrModReducedSystem H G Uj D UnextF lamD ↔
      nrModReducedLHS H D *ᵥ Sum.elim UnextF lamD = nrModReducedRHS H G Uj D :=
  Iff.rfl

/-- Explicit `vec3` form of `nrModFullRHS` in terms of `H *ᵥ Uj - G`. -/
theorem nrModFullRHS_eq_vec3 (H : Matrix ι ι ℝ) (G Uj : ι → ℝ) (D : Finset ι) :
    nrModFullRHS H G Uj D =
      Matrix.vec3
        (fun i : {i // i ∉ D} ↦ (H *ᵥ Uj - G) i.1)
        (fun m : {m // m ∈ D} ↦ (H *ᵥ Uj - G) m.1)
        0 := by
  rw [nrModFullRHS, Matrix.fromBlocks3_mulVec_vec3]
  simp only [mulVec_zero, add_zero, zero_mulVec, Matrix.vec3_sub, sub_zero,
    ← mulVec_restrict_notMem, ← mulVec_restrict_mem]
  rfl

/-- Explicit `Sum.elim` form of `nrModReducedRHS` in terms of `H *ᵥ Uj - G`. -/
theorem nrModReducedRHS_eq_sumElim (H : Matrix ι ι ℝ) (G Uj : ι → ℝ) (D : Finset ι) :
    nrModReducedRHS H G Uj D =
      Sum.elim
        (fun i : {i // i ∉ D} ↦ (H *ᵥ Uj - G) i.1)
        (fun m : {m // m ∈ D} ↦ (H *ᵥ Uj - G) m.1) := by
  rw [nrModReducedRHS, Matrix.fromBlocks_mulVec]
  ext (i | m) <;>
    simp [← mulVec_restrict_notMem, ← mulVec_restrict_mem]

/-- Block-row characterization of the `3 × 3` Lagrange-modified Newton–Raphson system. -/
theorem nrModFullSystem_iff_blocks {H : Matrix ι ι ℝ} {G Uj : ι → ℝ} {D : Finset ι}
    {Unext lam : ι → ℝ} :
    nrModFullSystem H G Uj D Unext lam ↔
      freeBlock H D *ᵥ (fun i : {i // i ∉ D} ↦ Unext i.1) +
          freeDirichletBlock H D *ᵥ (fun m : {m // m ∈ D} ↦ Unext m.1) =
        (fun i : {i // i ∉ D} ↦ (H *ᵥ Uj - G) i.1) ∧
      dirichletFreeBlock H D *ᵥ (fun i : {i // i ∉ D} ↦ Unext i.1) +
          dirichletBlock H D *ᵥ (fun m : {m // m ∈ D} ↦ Unext m.1) -
          (fun m : {m // m ∈ D} ↦ lam m.1) =
        (fun m : {m // m ∈ D} ↦ (H *ᵥ Uj - G) m.1) ∧
      (∀ m ∈ D, Unext m = 0) := by
  rw [nrModFullSystem, nrModFullLHS, Matrix.fromBlocks3_mulVec_vec3, nrModFullRHS_eq_vec3]
  simp only [zero_mulVec, add_zero, zero_add, neg_mulVec, one_mulVec, Matrix.vec3_ext_iff,
    sub_eq_add_neg]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [neg_eq_zero, funext_iff]
  exact ⟨fun h m hm ↦ h ⟨m, hm⟩, fun h ⟨m, hm⟩ ↦ h m hm⟩

/-- Nodal residual characterization of `nrModFullSystem`: `H *ᵥ Unext` agrees with
`H *ᵥ Uj - G` on `Dᶜ`, differs by `lam` on `D`, and `Unext` vanishes on `D`. -/
theorem nrModFullSystem_iff_nodal {H : Matrix ι ι ℝ} {G Uj : ι → ℝ} {D : Finset ι}
    {Unext lam : ι → ℝ} :
    nrModFullSystem H G Uj D Unext lam ↔
      (∀ i ∉ D, (H *ᵥ Unext) i = (H *ᵥ Uj - G) i) ∧
      (∀ m ∈ D, (H *ᵥ Unext) m - lam m = (H *ᵥ Uj - G) m) ∧
      (∀ m ∈ D, Unext m = 0) := by
  rw [nrModFullSystem_iff_blocks, ← mulVec_restrict_notMem, ← mulVec_restrict_mem]
  simp only [funext_iff, Pi.sub_apply]
  exact ⟨fun ⟨hF, hD, hU⟩ ↦ ⟨fun i hi ↦ hF ⟨i, hi⟩, fun m hm ↦ hD ⟨m, hm⟩, hU⟩,
    fun ⟨hF, hD, hU⟩ ↦ ⟨fun ⟨i, hi⟩ ↦ hF i hi, fun ⟨m, hm⟩ ↦ hD m hm, hU⟩⟩

/-- Block-row characterization of the condensed `2 × 2` Lagrange-modified Newton–Raphson system. -/
theorem nrModReducedSystem_iff_blocks {H : Matrix ι ι ℝ} {G Uj : ι → ℝ} {D : Finset ι}
    {UnextF : {i : ι // i ∉ D} → ℝ} {lamD : {m : ι // m ∈ D} → ℝ} :
    nrModReducedSystem H G Uj D UnextF lamD ↔
      freeBlock H D *ᵥ UnextF = (fun i : {i // i ∉ D} ↦ (H *ᵥ Uj - G) i.1) ∧
      dirichletFreeBlock H D *ᵥ UnextF - lamD = (fun m : {m // m ∈ D} ↦ (H *ᵥ Uj - G) m.1) := by
  rw [nrModReducedSystem, nrModReducedLHS, Matrix.fromBlocks_mulVec, nrModReducedRHS_eq_sumElim]
  have hinl : Sum.elim UnextF lamD ∘ Sum.inl = UnextF := rfl
  have hinr : Sum.elim UnextF lamD ∘ Sum.inr = lamD := rfl
  rw [hinl, hinr, zero_mulVec, add_zero, neg_mulVec, one_mulVec, ← sub_eq_add_neg]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i; exact congrFun h (Sum.inl i)
    · ext m; exact congrFun h (Sum.inr m)
  · rintro ⟨hF, hD⟩
    ext (i | m)
    · exact congrFun hF i
    · exact congrFun hD m

/-- Exact algebraic equivalence between the full `3 × 3` Lagrange-modified Newton–Raphson system
and the condensed `2 × 2` system together with the
homogeneous Dirichlet condition `∀ m ∈ D, Unext m = 0` (`manuscript.tex`, lines 434–469). -/
theorem nrModFullSystem_iff_nrModReducedSystem {H : Matrix ι ι ℝ} {G Uj : ι → ℝ} {D : Finset ι}
    {Unext lam : ι → ℝ} :
    nrModFullSystem H G Uj D Unext lam ↔
      nrModReducedSystem H G Uj D
        (fun i : {i // i ∉ D} ↦ Unext i.1) (fun m : {m // m ∈ D} ↦ lam m.1) ∧
      (∀ m ∈ D, Unext m = 0) := by
  rw [nrModFullSystem_iff_blocks, nrModReducedSystem_iff_blocks]
  constructor
  · rintro ⟨hF, hD, hU⟩
    have hUD : (fun m : {m : ι // m ∈ D} ↦ Unext m.1) = 0 := funext fun ⟨m, hm⟩ ↦ hU m hm
    rw [hUD, mulVec_zero, add_zero] at hF hD
    exact ⟨⟨hF, hD⟩, hU⟩
  · rintro ⟨⟨hF, hD⟩, hU⟩
    have hUD : (fun m : {m : ι // m ∈ D} ↦ Unext m.1) = 0 := funext fun ⟨m, hm⟩ ↦ hU m hm
    refine ⟨?_, ?_, hU⟩
    · rw [hUD, mulVec_zero, add_zero]
      exact hF
    · rw [hUD, mulVec_zero, add_zero]
      exact hD

/-- Explicit Lagrange multiplier identity on `D` for any solution of `nrModFullSystem`:
`lam m = (H^{\mathcal{D}\mathcal{F}} U_{j+1}^{\mathcal{F}})_m - (H U_j - G)_m`. -/
theorem lam_eq_of_nrModFullSystem {H : Matrix ι ι ℝ} {G Uj : ι → ℝ} {D : Finset ι}
    {Unext lam : ι → ℝ} (h : nrModFullSystem H G Uj D Unext lam) {m : ι} (hm : m ∈ D) :
    lam m =
      (dirichletFreeBlock H D *ᵥ (fun i : {i // i ∉ D} ↦ Unext i.1)) ⟨m, hm⟩ -
        (H *ᵥ Uj - G) m := by
  have hred := (nrModFullSystem_iff_nrModReducedSystem.mp h).1
  have hD := (nrModReducedSystem_iff_blocks.mp hred).2
  have hm' := congrFun hD ⟨m, hm⟩
  dsimp only at hm'
  rw [Pi.sub_apply] at hm'
  linarith

/-- Also expressed directly via the full iterate `Unext`: for `m ∈ D`,
`lam m = (H *ᵥ Unext) m - (H *ᵥ Uj - G) m`. -/
theorem lam_eq_mulVec_sub_of_nrModFullSystem {H : Matrix ι ι ℝ} {G Uj : ι → ℝ} {D : Finset ι}
    {Unext lam : ι → ℝ} (h : nrModFullSystem H G Uj D Unext lam) {m : ι} (hm : m ∈ D) :
    lam m = (H *ᵥ Unext) m - (H *ᵥ Uj - G) m := by
  obtain ⟨_, hD, _⟩ := nrModFullSystem_iff_nodal.mp h
  linarith [hD m hm]

/-- When the active Dirichlet set is empty (`D = ∅`, e.g., at `j = 0` or upon convergence),
`nrModFullSystem` is equivalent to the unconstrained Newton–Raphson system
`nrUpdateSystem`. -/
@[simp]
theorem nrModFullSystem_empty_iff {H : Matrix ι ι ℝ} {G Uj Unext lam : ι → ℝ} :
    nrModFullSystem H G Uj ∅ Unext lam ↔ nrUpdateSystem H G Uj Unext := by
  rw [nrModFullSystem_iff_nodal, nrUpdateSystem]
  simp [funext_iff]

/-- Determinant of the condensed `2 × 2` system matrix `nrModReducedLHS H D`. -/
theorem det_nrModReducedLHS (H : Matrix ι ι ℝ) (D : Finset ι) :
    (nrModReducedLHS H D).det = (-1 : ℝ) ^ D.card * (freeBlock H D).det := by
  rw [nrModReducedLHS, Matrix.det_fromBlocks_zero₁₂, Matrix.det_neg, Matrix.det_one, mul_one,
    Fintype.card_coe, mul_comm]

/-- The condensed `2 × 2` block matrix `nrModReducedLHS H D` is invertible if and only if the
free principal block `freeBlock H D` has invertible determinant. -/
theorem isUnit_nrModReducedLHS_iff {H : Matrix ι ι ℝ} {D : Finset ι} :
    IsUnit (nrModReducedLHS H D) ↔ IsUnit (freeBlock H D).det := by
  rw [nrModReducedLHS, Matrix.isUnit_fromBlocks_zero₁₂, (freeBlock H D).isUnit_iff_isUnit_det]
  have hneg : IsUnit (-1 : Matrix {m : ι // m ∈ D} {m : ι // m ∈ D} ℝ) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_neg, Matrix.det_one, mul_one]
    exact IsUnit.pow _ isUnit_one.neg
  exact and_iff_left hneg

/-- Determinant of the full `3 × 3` saddle-point matrix `nrModFullLHS H D`. -/
theorem det_nrModFullLHS (H : Matrix ι ι ℝ) (D : Finset ι) :
    (nrModFullLHS H D).det = (-1 : ℝ) ^ D.card * (freeBlock H D).det := by
  let Uelim :
      Matrix (({i : ι // i ∉ D} ⊕ {m : ι // m ∈ D}) ⊕ {m : ι // m ∈ D})
        (({i : ι // i ∉ D} ⊕ {m : ι // m ∈ D}) ⊕ {m : ι // m ∈ D}) ℝ :=
    Matrix.fromBlocks3 1 0 0 0 1 0 (dirichletFreeBlock H D) (dirichletBlock H D) 1
  have hU_det : Uelim.det = 1 := by
    simp only [Uelim, Matrix.det_fromBlocks3_lowerTriangular, Matrix.det_one, mul_one]
  let P₁ :
      Matrix (({i : ι // i ∉ D} ⊕ {m : ι // m ∈ D}) ⊕ {m : ι // m ∈ D})
        (({i : ι // i ∉ D} ⊕ {m : ι // m ∈ D}) ⊕ {m : ι // m ∈ D}) ℝ :=
    Matrix.fromBlocks3 1 0 0 0 1 (-1) 0 0 1
  let P₂ :
      Matrix (({i : ι // i ∉ D} ⊕ {m : ι // m ∈ D}) ⊕ {m : ι // m ∈ D})
        (({i : ι // i ∉ D} ⊕ {m : ι // m ∈ D}) ⊕ {m : ι // m ∈ D}) ℝ :=
    Matrix.fromBlocks3 1 0 0 0 1 0 0 1 1
  have hP₁_det : P₁.det = 1 := by
    simp only [P₁, Matrix.det_fromBlocks3_upperTriangular, Matrix.det_one, mul_one]
  have hP₂_det : P₂.det = 1 := by
    simp only [P₂, Matrix.det_fromBlocks3_lowerTriangular, Matrix.det_one, mul_one]
  have hprod1 :
      nrModFullLHS H D * Uelim =
        Matrix.fromBlocks3
          (freeBlock H D) (freeDirichletBlock H D) 0
          0 0 (-1)
          0 (-1) 0 := by
    rw [nrModFullLHS, Matrix.fromBlocks3_mul]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.neg_mul, Matrix.one_mul,
      add_zero, zero_add, add_neg_cancel]
  have hprod2 :
      nrModFullLHS H D * Uelim * P₂ =
        Matrix.fromBlocks3
          (freeBlock H D) (freeDirichletBlock H D) 0
          0 (-1) (-1)
          0 (-1) 0 := by
    rw [hprod1, Matrix.fromBlocks3_mul]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add]
  have hprod3 :
      nrModFullLHS H D * Uelim * P₂ * P₁ =
        Matrix.fromBlocks3
          (freeBlock H D) (freeDirichletBlock H D) (-freeDirichletBlock H D)
          0 (-1) 0
          0 (-1) 1 := by
    rw [hprod2, Matrix.fromBlocks3_mul]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.mul_neg, neg_neg,
      add_zero, zero_add, add_neg_cancel]
  have hprod4 :
      nrModFullLHS H D * Uelim * P₂ * P₁ * P₂ =
        Matrix.fromBlocks3
          (freeBlock H D) 0 (-freeDirichletBlock H D)
          0 (-1) 0
          0 0 1 := by
    rw [hprod3, Matrix.fromBlocks3_mul]
    simp only [Matrix.mul_one, Matrix.mul_zero,
      add_zero, zero_add, add_neg_cancel, neg_add_cancel]
  have htri_det :
      (Matrix.fromBlocks3
        (freeBlock H D) 0 (-freeDirichletBlock H D)
        (0 : Matrix {m // m ∈ D} {i // i ∉ D} ℝ) (-1) 0
        0 0 (1 : Matrix {m // m ∈ D} {m // m ∈ D} ℝ)).det =
      (-1 : ℝ) ^ D.card * (freeBlock H D).det := by
    rw [Matrix.det_fromBlocks3_upperTriangular, Matrix.det_neg, Matrix.det_one, mul_one, mul_one,
      Fintype.card_coe, mul_comm]
  calc (nrModFullLHS H D).det
      = (nrModFullLHS H D * Uelim * P₂ * P₁ * P₂).det := by
        simp only [Matrix.det_mul, hU_det, hP₁_det, hP₂_det, mul_one]
    _ = (-1 : ℝ) ^ D.card * (freeBlock H D).det := by rw [hprod4, htri_det]

/-- The full `3 × 3` saddle-point matrix `nrModFullLHS H D` is invertible if and only if the
free principal block `freeBlock H D` has invertible determinant. -/
theorem isUnit_nrModFullLHS_iff {H : Matrix ι ι ℝ} {D : Finset ι} :
    IsUnit (nrModFullLHS H D) ↔ IsUnit (freeBlock H D).det := by
  rw [(nrModFullLHS H D).isUnit_iff_isUnit_det, det_nrModFullLHS, IsUnit.mul_iff]
  exact and_iff_right (IsUnit.pow _ isUnit_one.neg)

/-- Closed-form free-node solution `(H^{\mathcal{F}\mathcal{F}})^{-1} (H U_j - G)^{\mathcal{F}}`
of the Lagrange-modified Newton–Raphson step. -/
noncomputable def nrModFreeSol (H : Matrix ι ι ℝ) (G Uj : ι → ℝ) (D : Finset ι) :
    {i : ι // i ∉ D} → ℝ :=
  (freeBlock H D)⁻¹ *ᵥ (fun i : {i : ι // i ∉ D} ↦ (H *ᵥ Uj - G) i.1)

/-- Closed-form Lagrange multiplier solution on `D`:
`H^{\mathcal{D}\mathcal{F}} U_{j+1}^{\mathcal{F}} - (H U_j - G)^{\mathcal{D}}`. -/
noncomputable def nrModMultiplierSol (H : Matrix ι ι ℝ) (G Uj : ι → ℝ) (D : Finset ι) :
    {m : ι // m ∈ D} → ℝ :=
  dirichletFreeBlock H D *ᵥ nrModFreeSol H G Uj D -
    (fun m : {m : ι // m ∈ D} ↦ (H *ᵥ Uj - G) m.1)

theorem nrModFreeSol_def (H : Matrix ι ι ℝ) (G Uj : ι → ℝ) (D : Finset ι) :
    nrModFreeSol H G Uj D =
      (freeBlock H D)⁻¹ *ᵥ (fun i : {i : ι // i ∉ D} ↦ (H *ᵥ Uj - G) i.1) := rfl

theorem nrModMultiplierSol_def (H : Matrix ι ι ℝ) (G Uj : ι → ℝ) (D : Finset ι) :
    nrModMultiplierSol H G Uj D =
      dirichletFreeBlock H D *ᵥ nrModFreeSol H G Uj D -
        (fun m : {m : ι // m ∈ D} ↦ (H *ᵥ Uj - G) m.1) := rfl

/-- When `freeBlock H D` is nonsingular (`IsUnit (freeBlock H D).det`), the condensed `2 × 2`
system `nrModReducedSystem` admits a unique solution
`(nrModFreeSol H G Uj D, nrModMultiplierSol H G Uj D)`. -/
theorem existsUnique_nrModReducedSystem_of_isUnit {H : Matrix ι ι ℝ} (G Uj : ι → ℝ)
    {D : Finset ι} (hH : IsUnit (freeBlock H D).det) :
    ∃! sol : ({i : ι // i ∉ D} → ℝ) × ({m : ι // m ∈ D} → ℝ),
      nrModReducedSystem H G Uj D sol.1 sol.2 := by
  have hex : nrModReducedSystem H G Uj D (nrModFreeSol H G Uj D) (nrModMultiplierSol H G Uj D) := by
    rw [nrModReducedSystem_iff_blocks]
    refine ⟨?_, ?_⟩
    · rw [nrModFreeSol_def, mulVec_mulVec, Matrix.mul_nonsing_inv _ hH, one_mulVec]
    · rw [nrModMultiplierSol_def]
      abel
  refine ⟨(nrModFreeSol H G Uj D, nrModMultiplierSol H G Uj D), hex, ?_⟩
  rintro ⟨uF, lamD⟩ hsol
  dsimp only at hsol
  rw [nrModReducedSystem_iff_blocks] at hsol
  rcases hsol with ⟨huF, hlamD⟩
  have huF_eq : uF = nrModFreeSol H G Uj D := by
    rw [nrModFreeSol_def, ← huF, mulVec_mulVec, Matrix.nonsing_inv_mul _ hH, one_mulVec]
  have hlamD_eq : lamD = nrModMultiplierSol H G Uj D := by
    rw [nrModMultiplierSol_def, ← huF_eq, ← hlamD]
    abel
  exact Prod.ext huF_eq hlamD_eq

/-- When `freeBlock H D` is nonsingular (`IsUnit (freeBlock H D).det`), the full `3 × 3`
Lagrange-modified Newton–Raphson system uniquely determines the next nodal
iterate `Unext` everywhere on `ι` and the Lagrange multipliers `lam` on `D`. -/
theorem existsUnique_nrModFullSystem_of_isUnit {H : Matrix ι ι ℝ} (G Uj : ι → ℝ)
    {D : Finset ι} (hH : IsUnit (freeBlock H D).det) :
    ∃! sol : (ι → ℝ) × ({m : ι // m ∈ D} → ℝ),
      nrModFullSystem H G Uj D sol.1 (fun i ↦ if hi : i ∈ D then sol.2 ⟨i, hi⟩ else 0) := by
  refine ⟨(extendZeroDirichlet D (nrModFreeSol H G Uj D), nrModMultiplierSol H G Uj D), ?_, ?_⟩
  · dsimp only
    rw [nrModFullSystem_iff_nrModReducedSystem]
    refine ⟨?_, fun m hm ↦ extendZeroDirichlet_of_mem _ hm⟩
    have hsubF :
        (fun i : {i : ι // i ∉ D} ↦ extendZeroDirichlet D (nrModFreeSol H G Uj D) i.1) =
          nrModFreeSol H G Uj D :=
      extendZeroDirichlet_comp_subtype D _
    have hsubD :
        (fun m : {m : ι // m ∈ D} ↦
          if hm : m.1 ∈ D then nrModMultiplierSol H G Uj D ⟨m.1, hm⟩ else 0) =
          nrModMultiplierSol H G Uj D := by
      ext ⟨m, hm⟩
      simp [hm]
    rw [hsubF, hsubD]
    rw [nrModReducedSystem_iff_blocks]
    exact ⟨by rw [nrModFreeSol_def, mulVec_mulVec, Matrix.mul_nonsing_inv _ hH, one_mulVec],
      by rw [nrModMultiplierSol_def]; abel⟩
  · rintro ⟨Unext, lamD⟩ hsol
    dsimp only at hsol
    rw [nrModFullSystem_iff_nrModReducedSystem] at hsol
    rcases hsol with ⟨hred, hUzero⟩
    have hsubD :
        (fun m : {m : ι // m ∈ D} ↦ if hm : m.1 ∈ D then lamD ⟨m.1, hm⟩ else 0) = lamD := by
      ext ⟨m, hm⟩
      simp [hm]
    rw [hsubD] at hred
    rw [nrModReducedSystem_iff_blocks] at hred
    rcases hred with ⟨huF, hlamD⟩
    have huF_eq : (fun i : {i : ι // i ∉ D} ↦ Unext i.1) = nrModFreeSol H G Uj D := by
      rw [nrModFreeSol_def, ← huF, mulVec_mulVec, Matrix.nonsing_inv_mul _ hH, one_mulVec]
    have hlamD_eq : lamD = nrModMultiplierSol H G Uj D := by
      rw [nrModMultiplierSol_def, ← huF_eq, ← hlamD]
      abel
    refine Prod.ext ?_ hlamD_eq
    rw [eq_extendZeroDirichlet_of_forall_mem_eq_zero hUzero, huF_eq]

end BlockSystems

end NewtonRaphson

/-! ### 2. Lagrange-Modified Discrete Variational Problem and Residual Gradient -/

section ResidualGradientDefs

variable {ι : Type*} [DecidableEq ι]

/-- Nodal gradient vector of `lagrangeResidualFunctional` in `EuclideanSpace ℝ ι`:
`rNodal i - lam i` for `i ∈ D`, and `rNodal i` for `i ∉ D` (Algorithm 2 line 484). -/
noncomputable def lagrangeResidualGradient (rNodal lam : ι → ℝ) (D : Finset ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ rNodal i - if i ∈ D then lam i else 0

theorem lagrangeResidualGradient_def (rNodal lam : ι → ℝ) (D : Finset ι) :
    lagrangeResidualGradient rNodal lam D =
      WithLp.toLp 2 (fun i ↦ rNodal i - if i ∈ D then lam i else 0) := rfl

@[simp, grind =]
theorem lagrangeResidualGradient_apply_of_mem (rNodal lam : ι → ℝ)
    {D : Finset ι} {m : ι} (hm : m ∈ D) :
    lagrangeResidualGradient rNodal lam D m = rNodal m - lam m := by
  simp [lagrangeResidualGradient, hm]

@[simp, grind =]
theorem lagrangeResidualGradient_apply_of_notMem (rNodal lam : ι → ℝ)
    {D : Finset ι} {i : ι} (hi : i ∉ D) :
    lagrangeResidualGradient rNodal lam D i = rNodal i := by
  simp [lagrangeResidualGradient, hi]

end ResidualGradientDefs

section VariationalProblem

variable {ι : Type*} [Fintype ι]

/-- Lagrange-modified discrete variational residual functional
`Ubar ↦ ∑ i, Ubar i * rNodal i - ∑ m ∈ D, Ubar m * lam m` (`\label{eq:defrLag}`, line 505, and
Algorithm 2 line 484). -/
def lagrangeResidualFunctional (rNodal lam : ι → ℝ) (D : Finset ι) (Ubar : ι → ℝ) : ℝ :=
  ∑ i : ι, Ubar i * rNodal i - ∑ m ∈ D, Ubar m * lam m

theorem lagrangeResidualFunctional_def (rNodal lam : ι → ℝ) (D : Finset ι) (Ubar : ι → ℝ) :
    lagrangeResidualFunctional rNodal lam D Ubar =
      ∑ i : ι, Ubar i * rNodal i - ∑ m ∈ D, Ubar m * lam m := rfl

@[simp, grind =]
theorem lagrangeResidualFunctional_empty (rNodal lam Ubar : ι → ℝ) :
    lagrangeResidualFunctional rNodal lam ∅ Ubar = ∑ i : ι, Ubar i * rNodal i := by
  simp [lagrangeResidualFunctional]

/-- Stopping criterion residual norm `ε` in Algorithm 2 (`\label{alg:NRmod}`, line 484): Euclidean
norm of the gradient of the Lagrange-modified residual with respect to the test vector `Ubar`. -/
noncomputable def lagrangeResidualNorm [DecidableEq ι] (rNodal lam : ι → ℝ) (D : Finset ι) : ℝ :=
  ‖lagrangeResidualGradient rNodal lam D‖

theorem lagrangeResidualNorm_def [DecidableEq ι] (rNodal lam : ι → ℝ) (D : Finset ι) :
    lagrangeResidualNorm rNodal lam D = ‖lagrangeResidualGradient rNodal lam D‖ := rfl

/-- Inner-product representation of `lagrangeResidualFunctional` on `EuclideanSpace ℝ ι`:
for every `Ubar : EuclideanSpace ℝ ι`, the functional equals the Euclidean inner product
`⟪lagrangeResidualGradient rNodal lam D, Ubar⟫_ℝ`. -/
theorem lagrangeResidualFunctional_eq_inner [DecidableEq ι] (rNodal lam : ι → ℝ) (D : Finset ι)
    (Ubar : EuclideanSpace ℝ ι) :
    lagrangeResidualFunctional rNodal lam D Ubar =
      ⟪lagrangeResidualGradient rNodal lam D, Ubar⟫_ℝ := by
  rw [lagrangeResidualFunctional, PiLp.inner_apply]
  have hD : ∑ m ∈ D, Ubar m * lam m = ∑ i : ι, Ubar i * (if i ∈ D then lam i else 0) := by
    have hsplit := (Finset.sum_add_sum_compl D
      (fun i ↦ Ubar i * (if i ∈ D then lam i else 0))).symm
    have hin :
        ∑ i ∈ D, Ubar i * (if i ∈ D then lam i else 0) = ∑ m ∈ D, Ubar m * lam m := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      simp [hm]
    have hout : ∑ i ∈ Dᶜ, Ubar i * (if i ∈ D then lam i else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp [Finset.mem_compl.mp hi]
    rw [hsplit, hin, hout, add_zero]
  rw [hD, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change Ubar i * rNodal i - Ubar i * (if i ∈ D then lam i else 0) =
    Ubar i * (rNodal i - if i ∈ D then lam i else 0)
  ring

/-- Exact Fréchet/Hilbert gradient of the Lagrange-modified residual with respect to the test
vector `Ubar : EuclideanSpace ℝ ι` (Algorithm 2, line 484). -/
theorem hasGradientAt_lagrangeResidualFunctional [DecidableEq ι] (rNodal lam : ι → ℝ)
    (D : Finset ι) (Ubar : EuclideanSpace ℝ ι) :
    HasGradientAt (fun V : EuclideanSpace ℝ ι ↦ lagrangeResidualFunctional rNodal lam D V)
      (lagrangeResidualGradient rNodal lam D) Ubar := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfun :
      (fun V : EuclideanSpace ℝ ι ↦ lagrangeResidualFunctional rNodal lam D V) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
          (lagrangeResidualGradient rNodal lam D) := by
    ext V
    rw [lagrangeResidualFunctional_eq_inner, InnerProductSpace.toDual_apply_apply]
  rw [hfun]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
    (lagrangeResidualGradient rNodal lam D)).hasFDerivAt

/-- Evaluating Mathlib's `∇` operator on `lagrangeResidualFunctional` yields
`lagrangeResidualGradient rNodal lam D` at every test point `Ubar`. -/
@[simp]
theorem gradient_lagrangeResidualFunctional [DecidableEq ι] (rNodal lam : ι → ℝ)
    (D : Finset ι) (Ubar : EuclideanSpace ℝ ι) :
    ∇ (fun V : EuclideanSpace ℝ ι ↦ lagrangeResidualFunctional rNodal lam D V) Ubar =
      lagrangeResidualGradient rNodal lam D :=
  (hasGradientAt_lagrangeResidualFunctional rNodal lam D Ubar).gradient

/-- The Euclidean norm of the test-vector gradient in Algorithm 2 (`\label{alg:NRmod}`, line 484)
equals `lagrangeResidualNorm rNodal lam D`. -/
theorem norm_gradient_lagrangeResidualFunctional [DecidableEq ι] (rNodal lam : ι → ℝ)
    (D : Finset ι) (Ubar : EuclideanSpace ℝ ι) :
    ‖∇ (fun V : EuclideanSpace ℝ ι ↦ lagrangeResidualFunctional rNodal lam D V) Ubar‖ =
      lagrangeResidualNorm rNodal lam D := by
  rw [gradient_lagrangeResidualFunctional, lagrangeResidualNorm_def]

/-- Lagrange-modified discrete variational system (`\label{eq:defrLag}`, lines 502–510):
`∑ i, Ubar i * rNodal i - ∑ m ∈ D, Ubar m * lam m = 0` for all `Ubar : ι → ℝ`, together with the
homogeneous Dirichlet condition `U_next m = 0` for all `m ∈ D`. -/
def LagrangeVariationalEq (rNodal U_next lam : ι → ℝ) (D : Finset ι) : Prop :=
  (∀ Ubar : ι → ℝ, ∑ i : ι, Ubar i * rNodal i - ∑ m ∈ D, Ubar m * lam m = 0) ∧
    (∀ m ∈ D, U_next m = 0)

theorem lagrangeVariationalEq_def (rNodal U_next lam : ι → ℝ) (D : Finset ι) :
    LagrangeVariationalEq rNodal U_next lam D ↔
      (∀ Ubar : ι → ℝ, ∑ i : ι, Ubar i * rNodal i - ∑ m ∈ D, Ubar m * lam m = 0) ∧
        (∀ m ∈ D, U_next m = 0) :=
  Iff.rfl

/-- Nodal characterization of `LagrangeVariationalEq`:
the variational residual vanishes on `Dᶜ`, equals the Lagrange multiplier `lam` on `D`, and
`U_next` vanishes on `D`. -/
theorem lagrangeVariationalEq_iff {rNodal U_next lam : ι → ℝ} {D : Finset ι} :
    LagrangeVariationalEq rNodal U_next lam D ↔
      (∀ i ∉ D, rNodal i = 0) ∧ (∀ m ∈ D, rNodal m = lam m) ∧ (∀ m ∈ D, U_next m = 0) := by
  classical
  rw [LagrangeVariationalEq]
  refine ⟨fun ⟨hvar, hU⟩ ↦ ⟨?_, ?_, hU⟩, fun ⟨hF, hD, hU⟩ ↦ ⟨?_, hU⟩⟩
  · intro i hi
    have h := hvar (Pi.single i (1 : ℝ))
    have hsum1 : ∑ j : ι, (Pi.single i (1 : ℝ) : ι → ℝ) j * rNodal j = rNodal i := by
      rw [Fintype.sum_eq_single i]
      · simp
      · intro j hji
        simp [Pi.single_eq_of_ne hji]
    have hsum2 : ∑ m ∈ D, (Pi.single i (1 : ℝ) : ι → ℝ) m * lam m = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmi : m ≠ i := fun h_eq ↦ hi (h_eq ▸ hm)
      simp [Pi.single_eq_of_ne hmi]
    rw [hsum1, hsum2, sub_zero] at h
    exact h
  · intro m hm
    have h := hvar (Pi.single m (1 : ℝ))
    have hsum1 : ∑ j : ι, (Pi.single m (1 : ℝ) : ι → ℝ) j * rNodal j = rNodal m := by
      rw [Fintype.sum_eq_single m]
      · simp
      · intro j hjm
        simp [Pi.single_eq_of_ne hjm]
    have hsum2 : ∑ n ∈ D, (Pi.single m (1 : ℝ) : ι → ℝ) n * lam n = lam m := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro n _ hnm
        simp [Pi.single_eq_of_ne hnm]
      · intro hm'
        exact False.elim (hm' hm)
    rw [hsum1, hsum2, sub_eq_zero] at h
    exact h
  · intro Ubar
    have hsplit :
        ∑ i : ι, Ubar i * rNodal i =
          ∑ i ∈ D, Ubar i * rNodal i + ∑ i ∈ Dᶜ, Ubar i * rNodal i :=
      (Finset.sum_add_sum_compl D (fun i ↦ Ubar i * rNodal i)).symm
    have hcompl : ∑ i ∈ Dᶜ, Ubar i * rNodal i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [hF i (Finset.mem_compl.mp hi), mul_zero]
    have hin : ∑ m ∈ D, Ubar m * rNodal m = ∑ m ∈ D, Ubar m * lam m := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [hD m hm]
    rw [hsplit, hcompl, add_zero, hin, sub_self]

/-- Equivalence between `LagrangeVariationalEq` and vanishing of the nodal residual
gradient `lagrangeResidualGradient rNodal lam D = 0` together with `∀ m ∈ D, U_next m = 0`. -/
theorem lagrangeVariationalEq_iff_gradient_eq_zero [DecidableEq ι]
    {rNodal U_next lam : ι → ℝ} {D : Finset ι} :
    LagrangeVariationalEq rNodal U_next lam D ↔
      lagrangeResidualGradient rNodal lam D = 0 ∧ (∀ m ∈ D, U_next m = 0) := by
  rw [lagrangeVariationalEq_iff]
  refine ⟨fun ⟨hF, hD, hU⟩ ↦ ⟨?_, hU⟩, fun ⟨hgrad, hU⟩ ↦ ⟨?_, ?_, hU⟩⟩
  · ext i
    by_cases hi : i ∈ D
    · simp [lagrangeResidualGradient, hi, hD i hi]
    · simp [lagrangeResidualGradient, hi, hF i hi]
  · intro i hi
    have h := congrFun (congrArg WithLp.ofLp hgrad) i
    simpa [lagrangeResidualGradient, hi] using h
  · intro m hm
    have h := congrFun (congrArg WithLp.ofLp hgrad) m
    simp only [lagrangeResidualGradient, WithLp.ofLp_toLp, WithLp.ofLp_zero, Pi.zero_apply,
      hm, ↓reduceIte, sub_eq_zero] at h
    exact h

/-- Equivalence between `LagrangeVariationalEq` and zero Algorithm 2 stopping tolerance
`lagrangeResidualNorm rNodal lam D = 0` together with `∀ m ∈ D, U_next m = 0`
(`\label{alg:NRmod}`, line 484). -/
theorem lagrangeVariationalEq_iff_norm_eq_zero [DecidableEq ι]
    {rNodal U_next lam : ι → ℝ} {D : Finset ι} :
    LagrangeVariationalEq rNodal U_next lam D ↔
      lagrangeResidualNorm rNodal lam D = 0 ∧ (∀ m ∈ D, U_next m = 0) := by
  rw [lagrangeVariationalEq_iff_gradient_eq_zero, lagrangeResidualNorm_def, norm_eq_zero]

/-- When the active constraint set is empty (`D = ∅`), `LagrangeVariationalEq` is equivalent to
the unconstrained discrete variational equation
`∀ Ubar, ∑ i, Ubar i * rNodal i = 0` (`\label{eq:defr}`, `manuscript.tex`, line 518). -/
@[simp]
theorem lagrangeVariationalEq_empty_iff {rNodal U_next lam : ι → ℝ} :
    LagrangeVariationalEq rNodal U_next lam ∅ ↔
      ∀ Ubar : ι → ℝ, ∑ i : ι, Ubar i * rNodal i = 0 := by
  simp [LagrangeVariationalEq]

/-- Nodal form of `lagrangeVariationalEq_empty_iff`: when `D = ∅`,
`LagrangeVariationalEq rNodal U_next lam ∅` holds if and only if `rNodal = 0`. -/
theorem lagrangeVariationalEq_empty_iff_eq_zero {rNodal U_next lam : ι → ℝ} :
    LagrangeVariationalEq rNodal U_next lam ∅ ↔ rNodal = 0 := by
  rw [lagrangeVariationalEq_iff]
  simp [funext_iff]

/-- Upon convergence of a Newton–Raphson step where `Unext = Uj`
(`nrModFullSystem H rNodal Uj D Uj lam`), the nodal residual `rNodal` and multipliers `lam`
satisfy `LagrangeVariationalEq rNodal Uj lam D`. -/
theorem lagrangeVariationalEq_of_nrModFullSystem_fixedPoint [DecidableEq ι]
    {H : Matrix ι ι ℝ} {rNodal Uj lam : ι → ℝ} {D : Finset ι}
    (h : nrModFullSystem H rNodal Uj D Uj lam) :
    LagrangeVariationalEq rNodal Uj lam D := by
  obtain ⟨hF, hD, hU⟩ := nrModFullSystem_iff_nodal.mp h
  rw [lagrangeVariationalEq_iff]
  refine ⟨fun i hi ↦ ?_, fun m hm ↦ ?_, hU⟩
  · have hi' := hF i hi
    simp only [Pi.sub_apply] at hi'
    linarith
  · have hm' := hD m hm
    simp only [Pi.sub_apply] at hm'
    linarith

end VariationalProblem

/-! ### 3. Mass Balance Violation and Recovery Upon Convergence -/

section FeField

variable {ι E : Type*} [Fintype ι]

/-- Finite element scalar field expansion `u^h(x) = ∑ i, U i * φ i x`. -/
def feField (U : ι → ℝ) (φ : ι → E → ℝ) (x : E) : ℝ :=
  ∑ i : ι, U i * φ i x

theorem feField_def (U : ι → ℝ) (φ : ι → E → ℝ) (x : E) :
    feField U φ x = ∑ i : ι, U i * φ i x := rfl

@[simp, grind =]
theorem feField_zero (φ : ι → E → ℝ) : feField (0 : ι → ℝ) φ = 0 := by
  ext x
  simp [feField]

/-- If the basis functions `φ i` form a partition of unity on `Ω` (`∑ i, φ i x = 1` for `x ∈ Ω`),
the constant unit nodal vector `fun _ ↦ 1` expands to `1` on `Ω`. -/
theorem feField_const_one_eq_one {φ : ι → E → ℝ} {Ω : Set E}
    (hφ : ∀ x ∈ Ω, ∑ i : ι, φ i x = 1) {x : E} (hx : x ∈ Ω) :
    feField (fun _ ↦ (1 : ℝ)) φ x = 1 := by
  simpa [feField] using hφ x hx

end FeField

section MassBalance

variable {ι E : Type*} [Fintype ι] [MeasurableSpace E]

/-- Integral of a finite element expansion `feField U φ` over `Ω` as a linear combination of nodal
basis integrals. -/
theorem setIntegral_feField {μ : Measure E} {Ω : Set E} (U : ι → ℝ) (φ : ι → E → ℝ)
    (hφ : ∀ i : ι, IntegrableOn (φ i) Ω μ) :
    ∫ x in Ω, feField U φ x ∂μ = ∑ i : ι, U i * ∫ x in Ω, φ i x ∂μ := by
  unfold feField
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hφ i).const_mul (U i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact integral_const_mul (U i) (φ i)

/-- Summing a nodal residual decomposition
`rNodal i = ∫_Ω uNext * φ_i - ∫_Ω uCurr * φ_i + fluxTerm i` over all nodes `i : ι` under a
partition of unity `∑ i, φ i x = 1` on `Ω` and zero constant-test flux/ALE sum
`∑ i, fluxTerm i = 0` yields `∫_Ω uNext - ∫_Ω uCurr`. -/
theorem sum_rNodal_eq_setIntegral_sub {μ : Measure E} {Ω : Set E} (hΩ : MeasurableSet Ω)
    {φ : ι → E → ℝ} (hPou : ∀ x ∈ Ω, ∑ i : ι, φ i x = 1)
    {uNext uCurr : E → ℝ}
    (huNext : ∀ i : ι, IntegrableOn (fun x ↦ uNext x * φ i x) Ω μ)
    (huCurr : ∀ i : ι, IntegrableOn (fun x ↦ uCurr x * φ i x) Ω μ)
    {rNodal fluxTerm : ι → ℝ}
    (hr : ∀ i : ι,
      rNodal i = ∫ x in Ω, uNext x * φ i x ∂μ - ∫ x in Ω, uCurr x * φ i x ∂μ + fluxTerm i)
    (hflux : ∑ i : ι, fluxTerm i = 0) :
    ∑ i : ι, rNodal i = ∫ x in Ω, uNext x ∂μ - ∫ x in Ω, uCurr x ∂μ := by
  have hsum_eq :
      ∑ i : ι, rNodal i =
        ∑ i : ι, ∫ x in Ω, uNext x * φ i x ∂μ -
          ∑ i : ι, ∫ x in Ω, uCurr x * φ i x ∂μ + ∑ i : ι, fluxTerm i := by
    simp_rw [hr, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hint_sum (u : E → ℝ) (hu : ∀ i : ι, IntegrableOn (fun x ↦ u x * φ i x) Ω μ) :
      ∑ i : ι, ∫ x in Ω, u x * φ i x ∂μ = ∫ x in Ω, u x ∂μ := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hu i]
    refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
    rw [← Finset.mul_sum, hPou x hx, mul_one]
  rw [hsum_eq, hint_sum uNext huNext, hint_sum uCurr huCurr, hflux, add_zero]

/-- **Mass balance under Lagrange multipliers (`\label{eq:massConsLag}`, lines 511–515)**:
evaluating the Lagrange-modified discrete variational equation `LagrangeVariationalEq` at the
constant unit test vector `Ubar = 1` under a partition-of-unity basis `φ` (`∑ i, φ i x = 1` on `Ω`)
and a nodal residual decomposition with zero constant-test flux/ALE sum (`∑ i, fluxTerm i = 0`,
which holds whenever diffusion and ALE convective terms depend linearly on `∇ φ_i` since
`∇(∑ i, φ_i) = ∇ 1 = 0`) yields
`∫ x in Ω, uNext x ∂μ - ∫ x in Ω, uCurr x ∂μ = ∑ m ∈ D, lam m`. -/
theorem massBalance_of_lagrangeVariationalEq {μ : Measure E} {Ω : Set E} (hΩ : MeasurableSet Ω)
    {φ : ι → E → ℝ} (hPou : ∀ x ∈ Ω, ∑ i : ι, φ i x = 1)
    {uNext uCurr : E → ℝ}
    (huNext : ∀ i : ι, IntegrableOn (fun x ↦ uNext x * φ i x) Ω μ)
    (huCurr : ∀ i : ι, IntegrableOn (fun x ↦ uCurr x * φ i x) Ω μ)
    {rNodal U_next lam fluxTerm : ι → ℝ} {D : Finset ι}
    (hr : ∀ i : ι,
      rNodal i = ∫ x in Ω, uNext x * φ i x ∂μ - ∫ x in Ω, uCurr x * φ i x ∂μ + fluxTerm i)
    (hflux : ∑ i : ι, fluxTerm i = 0)
    (hLag : LagrangeVariationalEq rNodal U_next lam D) :
    ∫ x in Ω, uNext x ∂μ - ∫ x in Ω, uCurr x ∂μ = ∑ m ∈ D, lam m := by
  have h1 := hLag.1 (fun _ ↦ 1)
  simp only [one_mul, sub_eq_zero] at h1
  rw [← sum_rNodal_eq_setIntegral_sub hΩ hPou huNext huCurr hr hflux, h1]

/-- **Strict mass conservation violation under active positive multipliers
(`\label{eq:massConsLag}`, line 513)**: when `D` is nonempty and every active multiplier is
strictly positive (`∀ m ∈ D, 0 < lam m`), the discrete mass strictly increases:
`0 < ∫ x in Ω, uNext x ∂μ - ∫ x in Ω, uCurr x ∂μ`. -/
theorem massLoss_pos_of_lagrangeVariationalEq {μ : Measure E} {Ω : Set E} (hΩ : MeasurableSet Ω)
    {φ : ι → E → ℝ} (hPou : ∀ x ∈ Ω, ∑ i : ι, φ i x = 1)
    {uNext uCurr : E → ℝ}
    (huNext : ∀ i : ι, IntegrableOn (fun x ↦ uNext x * φ i x) Ω μ)
    (huCurr : ∀ i : ι, IntegrableOn (fun x ↦ uCurr x * φ i x) Ω μ)
    {rNodal U_next lam fluxTerm : ι → ℝ} {D : Finset ι}
    (hr : ∀ i : ι,
      rNodal i = ∫ x in Ω, uNext x * φ i x ∂μ - ∫ x in Ω, uCurr x * φ i x ∂μ + fluxTerm i)
    (hflux : ∑ i : ι, fluxTerm i = 0)
    (hLag : LagrangeVariationalEq rNodal U_next lam D)
    (hD : D.Nonempty) (hlam : ∀ m ∈ D, 0 < lam m) :
    0 < ∫ x in Ω, uNext x ∂μ - ∫ x in Ω, uCurr x ∂μ := by
  rw [massBalance_of_lagrangeVariationalEq hΩ hPou huNext huCurr hr hflux hLag]
  exact Finset.sum_pos hlam hD

/-- **Recovery of exact discrete mass conservation upon X-Mesh convergence
(`manuscript.tex`, line 518)**: when the converged solution requires no Lagrange multipliers
(`D = ∅`), `LagrangeVariationalEq` guarantees `∫ x in Ω, uNext x ∂μ = ∫ x in Ω, uCurr x ∂μ`. -/
theorem massConserved_of_lagrangeVariationalEq_empty {μ : Measure E} {Ω : Set E}
    (hΩ : MeasurableSet Ω) {φ : ι → E → ℝ} (hPou : ∀ x ∈ Ω, ∑ i : ι, φ i x = 1)
    {uNext uCurr : E → ℝ}
    (huNext : ∀ i : ι, IntegrableOn (fun x ↦ uNext x * φ i x) Ω μ)
    (huCurr : ∀ i : ι, IntegrableOn (fun x ↦ uCurr x * φ i x) Ω μ)
    {rNodal U_next lam fluxTerm : ι → ℝ}
    (hr : ∀ i : ι,
      rNodal i = ∫ x in Ω, uNext x * φ i x ∂μ - ∫ x in Ω, uCurr x * φ i x ∂μ + fluxTerm i)
    (hflux : ∑ i : ι, fluxTerm i = 0)
    (hLag : LagrangeVariationalEq rNodal U_next lam ∅) :
    ∫ x in Ω, uNext x ∂μ = ∫ x in Ω, uCurr x ∂μ := by
  have hbal := massBalance_of_lagrangeVariationalEq hΩ hPou huNext huCurr hr hflux hLag
  rw [Finset.sum_empty, sub_eq_zero] at hbal
  exact hbal

end MassBalance

/-! ### 4. Concrete `Fin 3` Witness -/

section Fin3Witness

/-- Active Dirichlet set `D = {2}` on a `3`-node system (`Fin 3`). -/
def fin3ConstraintSet : Finset (Fin 3) := {2}

/-- Nonsingular `3 × 3` symmetric tridiagonal Jacobian matrix `H` on `Fin 3`:
entries `(2, -1, 0; -1, 2, -1; 0, -1, 2)`. Its `2 × 2` free principal block on `{0, 1}` has
determinant `3 ≠ 0`. -/
def fin3Jacobian : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 2
    else if i = 0 ∧ j = 1 then -1
    else if i = 1 ∧ j = 0 then -1
    else if i = 1 ∧ j = 1 then 2
    else if i = 1 ∧ j = 2 then -1
    else if i = 2 ∧ j = 1 then -1
    else if i = 2 ∧ j = 2 then 2
    else 0

/-- Previous Newton–Raphson iterate `Uj = (1, 1/2, -1/4)` with negative value at node `2`, so
`activeConstraintSet fin3PrevIter 0 = {2}`. -/
noncomputable def fin3PrevIter (i : Fin 3) : ℝ :=
  if i = 0 then 1 else if i = 1 then 1 / 2 else -1 / 4

/-- Nodal residual vector `G = (0, 1/4, 0)` at `fin3PrevIter`. -/
noncomputable def fin3Residual (i : Fin 3) : ℝ :=
  if i = 1 then 1 / 4 else 0

/-- Updated Newton–Raphson nodal iterate `Unext = (1, 1/2, 0)` satisfying homogeneous Dirichlet
boundary condition `Unext 2 = 0`. -/
noncomputable def fin3NextIter (i : Fin 3) : ℝ :=
  if i = 0 then 1 else if i = 1 then 1 / 2 else 0

/-- Lagrange multiplier vector `lam = (0, 0, 1/2)` with strictly positive multiplier `1/2` at
active node `2`. -/
noncomputable def fin3Multiplier (i : Fin 3) : ℝ :=
  if i = 2 then 1 / 2 else 0

/-- Three-node partition-of-unity basis on `[0, 1] ⊂ ℝ` (`1 - x`, `x / 2`, `x / 2`). -/
noncomputable def fin3HatBasis (i : Fin 3) (x : ℝ) : ℝ :=
  if i = 0 then 1 - x else x / 2

/-- The active constraint set generated by `fin3PrevIter` and zero initial multipliers equals
`{2}`. -/
theorem activeConstraintSet_fin3PrevIter :
    activeConstraintSet fin3PrevIter 0 = fin3ConstraintSet := by
  ext m
  fin_cases m <;> norm_num [fin3PrevIter, fin3ConstraintSet]

/-- The `2 × 2` free principal block `freeBlock fin3Jacobian {2}` has determinant `3` and is
therefore invertible (`IsUnit`). -/
theorem isUnit_det_freeBlock_fin3Jacobian :
    IsUnit (freeBlock fin3Jacobian fin3ConstraintSet).det := by
  let e : Fin 2 ≃ {i : Fin 3 // i ∉ fin3ConstraintSet} :=
    { toFun := fun k ↦ if k = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
      invFun := fun i ↦ if i.1 = 0 then 0 else 1
      left_inv := fun k ↦ by fin_cases k <;> rfl
      right_inv := fun ⟨i, hi⟩ ↦ by
        fin_cases i
        · rfl
        · rfl
        · exact False.elim (hi (by decide)) }
  have hdet :
      (freeBlock fin3Jacobian fin3ConstraintSet).det =
        ((freeBlock fin3Jacobian fin3ConstraintSet).submatrix e e).det :=
    (Matrix.det_reindex_self e.symm (freeBlock fin3Jacobian fin3ConstraintSet)).symm
  rw [hdet, Matrix.det_fin_two]
  norm_num [e, fin3Jacobian]

/-- Complete `Fin 3` witness verifying:
1. Active constraint selection `activeConstraintSet fin3PrevIter 0 = {2}`;
2. Invertibility of the `2 × 2` free block `freeBlock fin3Jacobian {2}`;
3. Satisfaction of both `nrModFullSystem` and `nrModReducedSystem` with `fin3NextIter 2 = 0` and
`fin3Multiplier 2 = 1 / 2 > 0`;
4. Satisfaction of `LagrangeVariationalEq` at the converged nodal residual
   and strict mass discrepancy `0 < ∫_[0,1] uNext - ∫_[0,1] uCurr = 1 / 2` via
   `massLoss_pos_of_lagrangeVariationalEq`. -/
theorem fin3LagrangeWitness :
    activeConstraintSet fin3PrevIter 0 = fin3ConstraintSet ∧
    IsUnit (freeBlock fin3Jacobian fin3ConstraintSet).det ∧
    fin3NextIter 2 = 0 ∧
    fin3Multiplier 2 = 1 / 2 ∧
    0 < fin3Multiplier 2 ∧
    nrModFullSystem fin3Jacobian fin3Residual fin3PrevIter fin3ConstraintSet
      fin3NextIter fin3Multiplier ∧
    nrModReducedSystem fin3Jacobian fin3Residual fin3PrevIter fin3ConstraintSet
      (fun i ↦ fin3NextIter i.1) (fun m ↦ fin3Multiplier m.1) ∧
    (∃ (uCurr uNext : ℝ → ℝ) (rConv fluxTerm : Fin 3 → ℝ),
      LagrangeVariationalEq rConv fin3NextIter fin3Multiplier fin3ConstraintSet ∧
      (∑ i : Fin 3, fluxTerm i = 0) ∧
      ((∫ x in Set.Icc (0 : ℝ) 1, uNext x) - (∫ x in Set.Icc (0 : ℝ) 1, uCurr x) = 1 / 2) ∧
      0 < (∫ x in Set.Icc (0 : ℝ) 1, uNext x) - (∫ x in Set.Icc (0 : ℝ) 1, uCurr x)) := by
  have hfull :
      nrModFullSystem fin3Jacobian fin3Residual fin3PrevIter fin3ConstraintSet
        fin3NextIter fin3Multiplier := by
    rw [nrModFullSystem_iff_nodal]
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      fin_cases i
      · norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          fin3Jacobian, fin3NextIter, fin3PrevIter, fin3Residual]
      · norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          fin3Jacobian, fin3NextIter, fin3PrevIter, fin3Residual]
      · exact False.elim (hi (by decide))
    · intro m hm
      fin_cases m
      · exact False.elim (by simp [fin3ConstraintSet] at hm)
      · exact False.elim (by simp [fin3ConstraintSet] at hm)
      · norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          fin3Jacobian, fin3NextIter, fin3PrevIter, fin3Residual, fin3Multiplier]
    · intro m hm
      fin_cases m
      · exact False.elim (by simp [fin3ConstraintSet] at hm)
      · exact False.elim (by simp [fin3ConstraintSet] at hm)
      · norm_num [fin3NextIter]
  have hred :
      nrModReducedSystem fin3Jacobian fin3Residual fin3PrevIter fin3ConstraintSet
        (fun i ↦ fin3NextIter i.1) (fun m ↦ fin3Multiplier m.1) :=
    (nrModFullSystem_iff_nrModReducedSystem.mp hfull).1
  refine ⟨activeConstraintSet_fin3PrevIter, isUnit_det_freeBlock_fin3Jacobian,
    by norm_num [fin3NextIter], by norm_num [fin3Multiplier], by norm_num [fin3Multiplier],
    hfull, hred, ?_⟩
  let uCurr : ℝ → ℝ := fun _ ↦ 1
  let uNext : ℝ → ℝ := fun _ ↦ 3 / 2
  let Ω : Set ℝ := Set.Icc 0 1
  have hΩ : MeasurableSet Ω := measurableSet_Icc
  have hPou : ∀ x ∈ Ω, ∑ i : Fin 3, fin3HatBasis i x = 1 := by
    intro x _
    simp only [Fin.sum_univ_three, fin3HatBasis]
    norm_num
    ring
  have hcont_hat : ∀ i : Fin 3, Continuous (fin3HatBasis i) := by
    intro i
    change Continuous (fun x : ℝ ↦ if i = 0 then 1 - x else x / 2)
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]; fun_prop
    · simp only [hi, ↓reduceIte]; fun_prop
  have huNext_int : ∀ i : Fin 3, IntegrableOn (fun x ↦ uNext x * fin3HatBasis i x) Ω volume := by
    intro i
    exact (continuous_const.mul (hcont_hat i)).continuousOn.integrableOn_compact isCompact_Icc
  have huCurr_int : ∀ i : Fin 3, IntegrableOn (fun x ↦ uCurr x * fin3HatBasis i x) Ω volume := by
    intro i
    exact (continuous_const.mul (hcont_hat i)).continuousOn.integrableOn_compact isCompact_Icc
  let massDiff : Fin 3 → ℝ := fun i ↦
    (∫ x in Ω, uNext x * fin3HatBasis i x) - (∫ x in Ω, uCurr x * fin3HatBasis i x)
  let rConv : Fin 3 → ℝ := fun i ↦ if i = 2 then 1 / 2 else 0
  let fluxTerm : Fin 3 → ℝ := fun i ↦ rConv i - massDiff i
  have hr : ∀ i : Fin 3,
      rConv i = (∫ x in Ω, uNext x * fin3HatBasis i x) -
        (∫ x in Ω, uCurr x * fin3HatBasis i x) + fluxTerm i := by
    intro i
    dsimp [fluxTerm, massDiff]
    ring
  have hLag : LagrangeVariationalEq rConv fin3NextIter fin3Multiplier fin3ConstraintSet := by
    rw [lagrangeVariationalEq_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      fin_cases i
      · norm_num [rConv]
      · norm_num [rConv]
      · exact False.elim (hi (by decide))
    · intro m hm
      fin_cases m
      · exact False.elim (by simp [fin3ConstraintSet] at hm)
      · exact False.elim (by simp [fin3ConstraintSet] at hm)
      · norm_num [rConv, fin3Multiplier]
    · intro m hm
      fin_cases m
      · exact False.elim (by simp [fin3ConstraintSet] at hm)
      · exact False.elim (by simp [fin3ConstraintSet] at hm)
      · norm_num [fin3NextIter]
  have hint_diff : (∫ x in Ω, uNext x) - (∫ x in Ω, uCurr x) = 1 / 2 := by
    have hvol : (volume.restrict Ω).real Set.univ = 1 := by
      rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
        Real.volume_Icc]
      norm_num
    simp only [uNext, uCurr, MeasureTheory.integral_const, hvol, smul_eq_mul]
    norm_num
  have hsum_massDiff : ∑ i : Fin 3, massDiff i = 1 / 2 := by
    have h0 := sum_rNodal_eq_setIntegral_sub (μ := volume) (uNext := uNext) (uCurr := uCurr)
      hΩ hPou huNext_int huCurr_int (rNodal := massDiff) (fluxTerm := 0)
      (fun i ↦ by simp [massDiff]) (by simp)
    rw [h0, hint_diff]
  have hflux : ∑ i : Fin 3, fluxTerm i = 0 := by
    have hsum_rConv : ∑ i : Fin 3, rConv i = 1 / 2 := by
      norm_num [Fin.sum_univ_three, rConv]
    simp only [fluxTerm, Finset.sum_sub_distrib, hsum_rConv, hsum_massDiff, sub_self]
  have hpos := massLoss_pos_of_lagrangeVariationalEq (μ := volume) hΩ hPou huNext_int huCurr_int
    hr hflux hLag ⟨2, by simp [fin3ConstraintSet]⟩ (by
      intro m hm
      fin_cases m
      · exact False.elim (by simp [fin3ConstraintSet] at hm)
      · exact False.elim (by simp [fin3ConstraintSet] at hm)
      · norm_num [fin3Multiplier])
  exact ⟨uCurr, uNext, rConv, fluxTerm, hLag, hflux, hint_diff, hpos⟩

end Fin3Witness

end Papers.arxiv_2501_03083

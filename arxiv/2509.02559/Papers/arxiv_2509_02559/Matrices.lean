module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aguinaldo Fraddosio, Celeste Lasorella,
   Mario Daniele Piccioni, Elio Sacco, "Limit Analysis Approach for Optimal Reinforcement Design
   of Masonry Structures: the Weak Reinforcement Concept", arXiv:2509.02559,
   https://arxiv.org/abs/2509.02559v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02559.Defs

/-!
# Global Compatibility, Reinforcement, and Flow Matrices for 2D Masonry Assemblies

This module defines and verifies (under standard Lean axioms) the global kinematic compatibility,
reinforcement opening, interface flow, and static-kinematic duality operators for two-dimensional
rigid-block masonry assemblies reinforced at interface extremities, following Sections 3 and 4 of
Fraddosio, Lasorella, Piccioni, and Sacco (*Limit Analysis Approach for Optimal Reinforcement Design
of Masonry Structures: the Weak Reinforcement Concept*, `arXiv:2509.02559`):

* **Kinematic compatibility**: `Papers.arxiv_2509_02559.rigidPointMap`,
  `Papers.arxiv_2509_02559.localCompatBlock`, `Papers.arxiv_2509_02559.compatMatrix`
  ($\mathbf{B}$), and `Papers.arxiv_2509_02559.compatMatrix_mulVec_apply`.
* **Reinforcement opening and resultant tractions**: `Papers.arxiv_2509_02559.localReinfRow`,
  `Papers.arxiv_2509_02559.reinfMatrix` ($\mathbf{C}$), `Papers.arxiv_2509_02559.reinfPullVec`
  ($\mathbf{c} = \mathbf{C}^{\mathrm{T}}\mathbf{1}$), `Papers.arxiv_2509_02559.contactBasisVec`,
  and `Papers.arxiv_2509_02559.reinfWrench` ($\mathbf{W}(\mathbf{R})$).
* **Interface Coulomb admissibility and dilatant flow**:
  `Papers.arxiv_2509_02559.localFlowMatAt`, `Papers.arxiv_2509_02559.flowMatrix` ($\mathbf{N}$),
  `Papers.arxiv_2509_02559.dilatancyMatrix` ($\widetilde{\mathbf{N}}$), and
  `Papers.arxiv_2509_02559.flowDiffMatrix` ($\Delta\mathbf{N} = \mathbf{N} -
  \widetilde{\mathbf{N}}$).
* **Duality, nonnegativity, and reinforcement-addition identities**:
  `Papers.arxiv_2509_02559.reinfMatrix_mulVec_eq_compat`,
  `Papers.arxiv_2509_02559.reinfMatrix_transpose_mulVec_eq`,
  `Papers.arxiv_2509_02559.reinfMatrix_mulVec_nonneg_of_compat`,
  `Papers.arxiv_2509_02559.flowMatrix_transpose_reinfWrench_nonneg`, and
  `Papers.arxiv_2509_02559.flowMatrix_transpose_reinfWrench_addReinforcement_le`.

## Main declarations

* `Papers.arxiv_2509_02559.rigidPointMap`, `Papers.arxiv_2509_02559.localCompatBlock`,
  `Papers.arxiv_2509_02559.compatMatrix`, `Papers.arxiv_2509_02559.localReinfRow`,
  `Papers.arxiv_2509_02559.reinfMatrix`, `Papers.arxiv_2509_02559.reinfPullVec`.
* `Papers.arxiv_2509_02559.localFlowMatAt`, `Papers.arxiv_2509_02559.flowMatrix`,
  `Papers.arxiv_2509_02559.dilatancyMatrix`, `Papers.arxiv_2509_02559.flowDiffMatrix`,
  `Papers.arxiv_2509_02559.contactBasisVec`, `Papers.arxiv_2509_02559.reinfWrench`.
* `Papers.arxiv_2509_02559.reinfMatrix_mulVec_eq_compat`,
  `Papers.arxiv_2509_02559.reinfMatrix_transpose_mulVec_eq`,
  `Papers.arxiv_2509_02559.localReinfRow_dotProduct_nonneg_of_compat`,
  `Papers.arxiv_2509_02559.reinfMatrix_mulVec_nonneg_of_compat`,
  `Papers.arxiv_2509_02559.flowMatrix_transpose_contactBasisVec_nonneg`,
  `Papers.arxiv_2509_02559.flowMatrix_transpose_reinfWrench_nonneg`,
  `Papers.arxiv_2509_02559.flowMatrix_transpose_reinfWrench_mono`,
  `Papers.arxiv_2509_02559.flowMatrix_transpose_reinfWrench_addReinforcement_le`.

## Source correspondence

* `paper_05.tex` (`arXiv:2509.02559`), Sections 3 and 4:
  - Interface compatibility: `rigidPointMap`,
    `localCompatBlock`, `compatMatrix`, `compatMatrix_mulVec_apply`.
  - Dilatant evolution law: `localFlowMatAt`, `dilatancyMatrix`,
    `dilatancyMatrix_mulVec_apply`.
  - Reinforcement compatibility: `localReinfRow`,
    `reinfMatrix`, `reinfMatrix_mulVec_eq_compat`, `reinfMatrix_mulVec_nonneg_of_compat`.
  - Static duality, Coulomb admissibility, and SLA2 wrench assembly: `flowMatrix`,
    `reinfPullVec`, `contactBasisVec`, `reinfWrench`, `reinfMatrix_transpose_mulVec_eq`,
    `flowMatrix_transpose_reinfWrench_nonneg`.

## Formalization notes

None for the matrix operators and kinematic-static duality identities in this module.
-/

public section

namespace Papers.arxiv_2509_02559

open EuclideanGeometry Matrix
open scoped EuclideanGeometry Matrix

/-! ### Global Compatibility, Reinforcement, and Flow Matrices -/

section MatrixAndDuality

variable {nb ni nr nc : ℕ}

/-- Rigid-body linearized planar displacement operator transferring `(U, V, Φ)` around centroid
`G` to the spatial point `P`. -/
def rigidPointMap (P G : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | 0, 0 => 1 | 0, 2 => -(P 1 - G 1) | 1, 1 => 1 | 1, 2 => P 0 - G 0 | 2, 2 => 1
    | _, _ => 0

/-- Definitional expansion of `rigidPointMap`. -/
theorem rigidPointMap_def (P G : EuclideanSpace ℝ (Fin 2)) :
    rigidPointMap P G = Matrix.of fun r c ↦ match r, c with
      | 0, 0 => 1 | 0, 2 => -(P 1 - G 1) | 1, 1 => 1 | 1, 2 => P 0 - G 0 | 2, 2 => 1
      | _, _ => 0 := by
  rfl

@[simp, grind =] theorem rigidPointMap_mulVec (P G : EuclideanSpace ℝ (Fin 2)) (u : Fin 3 → ℝ) :
    rigidPointMap P G *ᵥ u = ![u 0 - (P 1 - G 1) * u 2, u 1 + (P 0 - G 0) * u 2, u 2] := by
  ext r
  fin_cases r <;> simp [rigidPointMap_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

private lemma sum_block_ite_eq (blk : Fin nb) (f : Fin 3 → ℝ) (U : Fin nb × Fin 3 → ℝ) :
    (∑ j : Fin nb, ∑ k : Fin 3, (if j = blk then f k else 0) * U (j, k)) =
      ∑ k : Fin 3, f k * U (blk, k) := by
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Local $3 \times (N_b \times 3)$ compatibility block for interface `i`. -/
noncomputable def localCompatBlock (M : MasonryAssembly nb ni nr nc) (i : Fin ni) :
    Matrix (Fin 3) (Fin nb × Fin 3) ℝ :=
  let I := M.interfaces i
  let Km := -(I.rotMatrix * rigidPointMap I.midpoint (M.blocks I.minusBlock).centroid)
  let Kp := I.rotMatrix * rigidPointMap I.midpoint (M.blocks I.plusBlock).centroid
  Matrix.of fun r jc ↦
    (if jc.1 = I.minusBlock then Km r jc.2 else 0) +
      (if jc.1 = I.plusBlock then Kp r jc.2 else 0)

/-- Definitional expansion of `localCompatBlock`. -/
theorem localCompatBlock_def (M : MasonryAssembly nb ni nr nc) (i : Fin ni) :
    localCompatBlock M i =
      let I := M.interfaces i
      let Km := -(I.rotMatrix * rigidPointMap I.midpoint (M.blocks I.minusBlock).centroid)
      let Kp := I.rotMatrix * rigidPointMap I.midpoint (M.blocks I.plusBlock).centroid
      Matrix.of fun r jc ↦
        (if jc.1 = I.minusBlock then Km r jc.2 else 0) +
          (if jc.1 = I.plusBlock then Kp r jc.2 else 0) := by
  rfl

/-- Global compatibility matrix $\mathbf{B}$ mapping block centroid displacements $\mathbf{U}$ to
interface relative displacements $\boldsymbol{\eta} = \mathbf{B}\mathbf{U}$. -/
noncomputable def compatMatrix (M : MasonryAssembly nb ni nr nc) :
    Matrix (Fin ni × Fin 3) (Fin nb × Fin 3) ℝ :=
  Matrix.of fun ic jc ↦ localCompatBlock M ic.1 ic.2 jc

/-- Definitional expansion of `compatMatrix`. -/
theorem compatMatrix_def (M : MasonryAssembly nb ni nr nc) :
    compatMatrix M = Matrix.of fun ic jc ↦ localCompatBlock M ic.1 ic.2 jc := by rfl

/-- Evaluation of `(compatMatrix M *ᵥ U) (i, c)` by local block rotation and midpoint maps. -/
@[simp, grind =] theorem compatMatrix_mulVec_apply (M : MasonryAssembly nb ni nr nc)
    (U : Fin nb × Fin 3 → ℝ) (i : Fin ni) (c : Fin 3) :
    (compatMatrix M *ᵥ U) (i, c) =
      (M.interfaces i).rotMatrix.mulVec
        (rigidPointMap (M.interfaces i).midpoint
            (M.blocks (M.interfaces i).plusBlock).centroid *ᵥ
            (fun k ↦ U ((M.interfaces i).plusBlock, k)) -
          rigidPointMap (M.interfaces i).midpoint
            (M.blocks (M.interfaces i).minusBlock).centroid *ᵥ
            (fun k ↦ U ((M.interfaces i).minusBlock, k))) c := by
  classical
  let I := M.interfaces i
  change ∑ jc : Fin nb × Fin 3, localCompatBlock M i c jc * U jc = _
  simp only [localCompatBlock, Matrix.of_apply, Matrix.neg_apply, add_mul]
  rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  dsimp only
  rw [sum_block_ite_eq, sum_block_ite_eq]
  have hm : (∑ k : Fin 3,
      -(I.rotMatrix * rigidPointMap I.midpoint (M.blocks I.minusBlock).centroid) c k *
        U (I.minusBlock, k)) =
      -(I.rotMatrix *ᵥ (rigidPointMap I.midpoint (M.blocks I.minusBlock).centroid *ᵥ
          fun k ↦ U (I.minusBlock, k))) c := by
    simp only [neg_mul, Finset.sum_neg_distrib]
    change -((I.rotMatrix * rigidPointMap I.midpoint (M.blocks I.minusBlock).centroid) *ᵥ
      fun k ↦ U (I.minusBlock, k)) c = _
    rw [Matrix.mulVec_mulVec]
  have hp : (∑ k : Fin 3,
      (I.rotMatrix * rigidPointMap I.midpoint (M.blocks I.plusBlock).centroid) c k *
        U (I.plusBlock, k)) =
      (I.rotMatrix *ᵥ (rigidPointMap I.midpoint (M.blocks I.plusBlock).centroid *ᵥ
          fun k ↦ U (I.plusBlock, k))) c := by
    change ((I.rotMatrix * rigidPointMap I.midpoint (M.blocks I.plusBlock).centroid) *ᵥ
      fun k ↦ U (I.plusBlock, k)) c = _
    rw [Matrix.mulVec_mulVec]
  rw [hm, hp, Matrix.mulVec_sub, Pi.sub_apply]; ring

@[simp, grind =] theorem compatMatrix_addReinforcement (M : MasonryAssembly nb ni nr nc)
    (r : Reinforcement ni) : compatMatrix (M.addReinforcement r) = compatMatrix M := by rfl

@[simp, grind =] theorem compatMatrix_withConstraintMat {nc' : ℕ}
    (M : MasonryAssembly nb ni nr nc) (D' : Matrix (Fin nc') (Fin nb × Fin 3) ℝ) :
    compatMatrix (M.withConstraintMat D') = compatMatrix M := by rfl

@[simp, grind =] theorem compatMatrix_withDilatancyCoeff (M : MasonryAssembly nb ni nr nc)
    (muTilde' : ℝ) : compatMatrix (M.withDilatancyCoeff muTilde') = compatMatrix M := by rfl

@[simp, grind =] theorem compatMatrix_withReinforcementYield (M : MasonryAssembly nb ni nr nc)
    (Ry' : ℝ) : compatMatrix (M.withReinforcementYield Ry') = compatMatrix M := by rfl

/-- Local compatibility row $\mathbf{C}_i^{(p)}$ for interface `i` at extremity `p`. -/
noncomputable def localReinfRow (M : MasonryAssembly nb ni nr nc) (i : Fin ni) (p : Extremity) :
    Fin nb × Fin 3 → ℝ :=
  let I := M.interfaces i; let P := I.extremityPos p
  let rm := rigidPointMap P (M.blocks I.minusBlock).centroid
  let rp := rigidPointMap P (M.blocks I.plusBlock).centroid
  fun jc ↦
    (if jc.1 = I.minusBlock then -(I.normal 0 * rm 0 jc.2 + I.normal 1 * rm 1 jc.2) else 0) +
      (if jc.1 = I.plusBlock then I.normal 0 * rp 0 jc.2 + I.normal 1 * rp 1 jc.2 else 0)

/-- Definitional expansion of `localReinfRow`. -/
theorem localReinfRow_def (M : MasonryAssembly nb ni nr nc) (i : Fin ni) (p : Extremity) :
    localReinfRow M i p =
      let I := M.interfaces i; let P := I.extremityPos p
      let rm := rigidPointMap P (M.blocks I.minusBlock).centroid
      let rp := rigidPointMap P (M.blocks I.plusBlock).centroid
      fun jc ↦
        (if jc.1 = I.minusBlock then -(I.normal 0 * rm 0 jc.2 + I.normal 1 * rm 1 jc.2) else 0) +
          (if jc.1 = I.plusBlock then I.normal 0 * rp 0 jc.2 + I.normal 1 * rp 1 jc.2 else 0) := by
  rfl

/-- Global reinforcement compatibility matrix $\mathbf{C}$ mapping block displacements
$\mathbf{U}$ to relative normal openings $\mathbf{g} = \mathbf{C}\mathbf{U}$. -/
noncomputable def reinfMatrix (M : MasonryAssembly nb ni nr nc) :
    Matrix (Fin nr) (Fin nb × Fin 3) ℝ :=
  Matrix.of fun r jc ↦
    localReinfRow M (M.reinforcements r).interface (M.reinforcements r).side jc

/-- Definitional expansion of `reinfMatrix`. -/
theorem reinfMatrix_def (M : MasonryAssembly nb ni nr nc) :
    reinfMatrix M = Matrix.of fun r jc ↦
      localReinfRow M (M.reinforcements r).interface (M.reinforcements r).side jc := by rfl

@[simp, grind =] theorem reinfMatrix_withConstraintMat {nc' : ℕ}
    (M : MasonryAssembly nb ni nr nc) (D' : Matrix (Fin nc') (Fin nb × Fin 3) ℝ) :
    reinfMatrix (M.withConstraintMat D') = reinfMatrix M := by rfl

@[simp, grind =] theorem reinfMatrix_withDilatancyCoeff (M : MasonryAssembly nb ni nr nc)
    (muTilde' : ℝ) : reinfMatrix (M.withDilatancyCoeff muTilde') = reinfMatrix M := by rfl

@[simp, grind =] theorem reinfMatrix_withReinforcementYield (M : MasonryAssembly nb ni nr nc)
    (Ry' : ℝ) : reinfMatrix (M.withReinforcementYield Ry') = reinfMatrix M := by rfl

/-- Evaluation of `(reinfMatrix M *ᵥ U) r` at reinforcement `r` attached to `(i, p)`. -/
@[simp, grind =] theorem reinfMatrix_mulVec_apply (M : MasonryAssembly nb ni nr nc)
    (U : Fin nb × Fin 3 → ℝ) (r : Fin nr) :
    (reinfMatrix M *ᵥ U) r =
      (M.interfaces (M.reinforcements r).interface).normal 0 *
          ((rigidPointMap ((M.interfaces (M.reinforcements r).interface).extremityPos
              (M.reinforcements r).side)
              (M.blocks (M.interfaces (M.reinforcements r).interface).plusBlock).centroid *ᵥ
            fun k ↦ U ((M.interfaces (M.reinforcements r).interface).plusBlock, k)) 0 -
           (rigidPointMap ((M.interfaces (M.reinforcements r).interface).extremityPos
              (M.reinforcements r).side)
              (M.blocks (M.interfaces (M.reinforcements r).interface).minusBlock).centroid *ᵥ
            fun k ↦ U ((M.interfaces (M.reinforcements r).interface).minusBlock, k)) 0) +
        (M.interfaces (M.reinforcements r).interface).normal 1 *
          ((rigidPointMap ((M.interfaces (M.reinforcements r).interface).extremityPos
              (M.reinforcements r).side)
              (M.blocks (M.interfaces (M.reinforcements r).interface).plusBlock).centroid *ᵥ
            fun k ↦ U ((M.interfaces (M.reinforcements r).interface).plusBlock, k)) 1 -
           (rigidPointMap ((M.interfaces (M.reinforcements r).interface).extremityPos
              (M.reinforcements r).side)
              (M.blocks (M.interfaces (M.reinforcements r).interface).minusBlock).centroid *ᵥ
            fun k ↦ U ((M.interfaces (M.reinforcements r).interface).minusBlock, k)) 1) := by
  classical
  let I := M.interfaces (M.reinforcements r).interface
  let P := I.extremityPos (M.reinforcements r).side
  change ∑ jc : Fin nb × Fin 3, localReinfRow M (M.reinforcements r).interface
    (M.reinforcements r).side jc * U jc = _
  simp only [localReinfRow, add_mul]
  rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  dsimp only
  rw [sum_block_ite_eq, sum_block_ite_eq]
  simp only [neg_mul, Finset.sum_neg_distrib, add_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum]
  change -(I.normal 0 * (rigidPointMap P (M.blocks I.minusBlock).centroid *ᵥ
        fun k ↦ U (I.minusBlock, k)) 0 +
      I.normal 1 * (rigidPointMap P (M.blocks I.minusBlock).centroid *ᵥ
        fun k ↦ U (I.minusBlock, k)) 1) +
    (I.normal 0 * (rigidPointMap P (M.blocks I.plusBlock).centroid *ᵥ
        fun k ↦ U (I.plusBlock, k)) 0 +
      I.normal 1 * (rigidPointMap P (M.blocks I.plusBlock).centroid *ᵥ
        fun k ↦ U (I.plusBlock, k)) 1) = _
  dsimp [I, P]; ring

/-- Vector $\mathbf{c} = \mathbf{C}^{\mathrm{T}}\mathbf{1}$ aggregating unit tensile reinforcement
forces onto block centroids. -/
noncomputable def reinfPullVec (M : MasonryAssembly nb ni nr nc) : Fin nb × Fin 3 → ℝ :=
  (reinfMatrix M)ᵀ *ᵥ fun _ ↦ 1

/-- Definitional expansion of `reinfPullVec`. -/
theorem reinfPullVec_def (M : MasonryAssembly nb ni nr nc) :
    reinfPullVec M = (reinfMatrix M)ᵀ *ᵥ fun _ ↦ 1 := by rfl

@[simp, grind =] theorem reinfPullVec_withConstraintMat {nc' : ℕ}
    (M : MasonryAssembly nb ni nr nc) (D' : Matrix (Fin nc') (Fin nb × Fin 3) ℝ) :
    reinfPullVec (M.withConstraintMat D') = reinfPullVec M := by rfl

@[simp, grind =] theorem reinfPullVec_withDilatancyCoeff (M : MasonryAssembly nb ni nr nc)
    (muTilde' : ℝ) : reinfPullVec (M.withDilatancyCoeff muTilde') = reinfPullVec M := by rfl

@[simp, grind =] theorem reinfPullVec_withReinforcementYield (M : MasonryAssembly nb ni nr nc)
    (Ry' : ℝ) : reinfPullVec (M.withReinforcementYield Ry') = reinfPullVec M := by rfl

/-- Local $3 \times 5$ interface flow / admissibility matrix parameterized by friction/dilatancy
coefficient `coeff` and interface half-length `rho`. -/
@[expose] def localFlowMatAt (coeff rho : ℝ) : Matrix (Fin 3) (Fin 5) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | 0, 1 => 1 | 0, 2 => -1 | 1, 0 => 1 | 1, 1 => coeff | 1, 2 => coeff
    | 1, 3 => rho | 1, 4 => rho | 2, 3 => 1 | 2, 4 => -1 | _, _ => 0

/-- Definitional expansion of `localFlowMatAt`. -/
theorem localFlowMatAt_def (coeff rho : ℝ) :
    localFlowMatAt coeff rho = Matrix.of fun r c ↦ match r, c with
      | 0, 1 => 1 | 0, 2 => -1 | 1, 0 => 1 | 1, 1 => coeff | 1, 2 => coeff
      | 1, 3 => rho | 1, 4 => rho | 2, 3 => 1 | 2, 4 => -1 | _, _ => 0 := rfl

/-- Explicit vector action $\mathbf{N}_i(\mu)\,\boldsymbol{\beta}_i$. -/
@[simp, grind =] theorem localFlowMatAt_mulVec (coeff rho : ℝ) (b : Fin 5 → ℝ) :
    localFlowMatAt coeff rho *ᵥ b =
      ![b 1 - b 2, b 0 + coeff * (b 1 + b 2) + rho * (b 3 + b 4), b 3 - b 4] := by
  ext r; fin_cases r <;> simp [localFlowMatAt_def, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  all_goals ring

/-- Explicit transpose action $\mathbf{N}_i(\mu)^{\mathrm{T}}\,\mathbf{X}_i$. -/
@[simp, grind =] theorem localFlowMatAt_transpose_mulVec (coeff rho : ℝ) (x : Fin 3 → ℝ) :
    (localFlowMatAt coeff rho)ᵀ *ᵥ x =
      ![x 1, x 0 + coeff * x 1, -x 0 + coeff * x 1, rho * x 1 + x 2, rho * x 1 - x 2] := by
  ext c; fin_cases c <;> simp [localFlowMatAt_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Global interface admissibility matrix $\mathbf{N}$ with `M.frictionCoeff`. -/
noncomputable def flowMatrix (M : MasonryAssembly nb ni nr nc) :
    Matrix (Fin ni × Fin 3) (Fin ni × Fin 5) ℝ :=
  Matrix.of fun ic ik ↦
    if ic.1 = ik.1 then localFlowMatAt M.frictionCoeff (M.interfaces ic.1).halfLength ic.2 ik.2
    else 0

/-- Definitional expansion of `flowMatrix`. -/
theorem flowMatrix_def (M : MasonryAssembly nb ni nr nc) :
    flowMatrix M = Matrix.of fun ic ik ↦
      if ic.1 = ik.1 then localFlowMatAt M.frictionCoeff (M.interfaces ic.1).halfLength ic.2 ik.2
      else 0 := by rfl

/-- Global dilatancy flow matrix $\widetilde{\mathbf{N}}$ with `M.dilatancyCoeff`. -/
noncomputable def dilatancyMatrix (M : MasonryAssembly nb ni nr nc) :
    Matrix (Fin ni × Fin 3) (Fin ni × Fin 5) ℝ :=
  Matrix.of fun ic ik ↦
    if ic.1 = ik.1 then localFlowMatAt M.dilatancyCoeff (M.interfaces ic.1).halfLength ic.2 ik.2
    else 0

/-- Definitional expansion of `dilatancyMatrix`. -/
theorem dilatancyMatrix_def (M : MasonryAssembly nb ni nr nc) :
    dilatancyMatrix M = Matrix.of fun ic ik ↦
      if ic.1 = ik.1 then localFlowMatAt M.dilatancyCoeff (M.interfaces ic.1).halfLength ic.2 ik.2
      else 0 := by rfl

/-- Non-associativity discrepancy matrix
$\Delta\mathbf{N} = \mathbf{N} - \widetilde{\mathbf{N}}$. -/
noncomputable def flowDiffMatrix (M : MasonryAssembly nb ni nr nc) :
    Matrix (Fin ni × Fin 3) (Fin ni × Fin 5) ℝ :=
  flowMatrix M - dilatancyMatrix M

/-- Definitional expansion of `flowDiffMatrix`. -/
theorem flowDiffMatrix_def (M : MasonryAssembly nb ni nr nc) :
    flowDiffMatrix M = flowMatrix M - dilatancyMatrix M := by rfl

/-- Decomposition $\mathbf{N} = \widetilde{\mathbf{N}} + \Delta\mathbf{N}$. -/
theorem flowMatrix_eq_dilatancyMatrix_add_flowDiffMatrix (M : MasonryAssembly nb ni nr nc) :
    flowMatrix M = dilatancyMatrix M + flowDiffMatrix M := by
  rw [flowDiffMatrix_def M, add_sub_cancel]

@[simp, grind =] theorem flowMatrix_addReinforcement (M : MasonryAssembly nb ni nr nc)
    (r : Reinforcement ni) : flowMatrix (M.addReinforcement r) = flowMatrix M := by rfl
@[simp, grind =] theorem dilatancyMatrix_addReinforcement (M : MasonryAssembly nb ni nr nc)
    (r : Reinforcement ni) : dilatancyMatrix (M.addReinforcement r) = dilatancyMatrix M := by rfl
@[simp, grind =] theorem flowDiffMatrix_addReinforcement (M : MasonryAssembly nb ni nr nc)
    (r : Reinforcement ni) : flowDiffMatrix (M.addReinforcement r) = flowDiffMatrix M := by rfl

@[simp, grind =] theorem flowMatrix_withConstraintMat {nc' : ℕ}
    (M : MasonryAssembly nb ni nr nc) (D' : Matrix (Fin nc') (Fin nb × Fin 3) ℝ) :
    flowMatrix (M.withConstraintMat D') = flowMatrix M := by rfl
@[simp, grind =] theorem dilatancyMatrix_withConstraintMat {nc' : ℕ}
    (M : MasonryAssembly nb ni nr nc) (D' : Matrix (Fin nc') (Fin nb × Fin 3) ℝ) :
    dilatancyMatrix (M.withConstraintMat D') = dilatancyMatrix M := by rfl
@[simp, grind =] theorem flowDiffMatrix_withConstraintMat {nc' : ℕ}
    (M : MasonryAssembly nb ni nr nc) (D' : Matrix (Fin nc') (Fin nb × Fin 3) ℝ) :
    flowDiffMatrix (M.withConstraintMat D') = flowDiffMatrix M := by rfl

@[simp, grind =] theorem flowMatrix_withDilatancyCoeff (M : MasonryAssembly nb ni nr nc)
    (muTilde' : ℝ) : flowMatrix (M.withDilatancyCoeff muTilde') = flowMatrix M := by rfl
@[simp, grind =] theorem dilatancyMatrix_withDilatancyCoeff_self
    (M : MasonryAssembly nb ni nr nc) :
    dilatancyMatrix (M.withDilatancyCoeff M.frictionCoeff) = flowMatrix M := by rfl
@[simp, grind =] theorem flowDiffMatrix_withDilatancyCoeff_self
    (M : MasonryAssembly nb ni nr nc) :
    flowDiffMatrix (M.withDilatancyCoeff M.frictionCoeff) = 0 := by
  rw [flowDiffMatrix_def, flowMatrix_withDilatancyCoeff, dilatancyMatrix_withDilatancyCoeff_self,
    sub_self]

@[simp, grind =] theorem flowMatrix_withReinforcementYield (M : MasonryAssembly nb ni nr nc)
    (Ry' : ℝ) : flowMatrix (M.withReinforcementYield Ry') = flowMatrix M := by rfl
@[simp, grind =] theorem dilatancyMatrix_withReinforcementYield
    (M : MasonryAssembly nb ni nr nc) (Ry' : ℝ) :
    dilatancyMatrix (M.withReinforcementYield Ry') = dilatancyMatrix M := by rfl
@[simp, grind =] theorem flowDiffMatrix_withReinforcementYield
    (M : MasonryAssembly nb ni nr nc) (Ry' : ℝ) :
    flowDiffMatrix (M.withReinforcementYield Ry') = flowDiffMatrix M := by rfl

private lemma blockDiagFlow_mulVec_apply (M : MasonryAssembly nb ni nr nc) (coeff : ℝ)
    (b : Fin ni × Fin 5 → ℝ) (i : Fin ni) (c : Fin 3) :
    ((Matrix.of fun (ic : Fin ni × Fin 3) (ik : Fin ni × Fin 5) ↦
        if ic.1 = ik.1 then localFlowMatAt coeff (M.interfaces ic.1).halfLength ic.2 ik.2
        else 0) *ᵥ b) (i, c) =
      (localFlowMatAt coeff (M.interfaces i).halfLength *ᵥ fun k ↦ b (i, k)) c := by
  classical
  change ∑ ik : Fin ni × Fin 5,
    (if i = ik.1 then localFlowMatAt coeff (M.interfaces i).halfLength c ik.2 else 0) * b ik = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; rfl

private lemma blockDiagFlow_transpose_mulVec_apply (M : MasonryAssembly nb ni nr nc) (coeff : ℝ)
    (X : Fin ni × Fin 3 → ℝ) (i : Fin ni) (k : Fin 5) :
    ((Matrix.of fun (ic : Fin ni × Fin 3) (ik : Fin ni × Fin 5) ↦
        if ic.1 = ik.1 then localFlowMatAt coeff (M.interfaces ic.1).halfLength ic.2 ik.2
        else 0)ᵀ *ᵥ X) (i, k) =
      ((localFlowMatAt coeff (M.interfaces i).halfLength)ᵀ *ᵥ fun c ↦ X (i, c)) k := by
  classical
  change ∑ ic : Fin ni × Fin 3,
    (if ic.1 = i then localFlowMatAt coeff (M.interfaces ic.1).halfLength ic.2 k else 0) * X ic = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hf : ∀ c : Fin 3,
      (∑ x : Fin ni, (if x = i then localFlowMatAt coeff (M.interfaces x).halfLength c k else 0) *
        X (x, c)) = localFlowMatAt coeff (M.interfaces i).halfLength c k * X (i, c) := by
    intro c; simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [hf]; rfl

@[simp, grind =] theorem flowMatrix_mulVec_apply (M : MasonryAssembly nb ni nr nc)
    (b : Fin ni × Fin 5 → ℝ) (i : Fin ni) (c : Fin 3) :
    (flowMatrix M *ᵥ b) (i, c) =
      (localFlowMatAt M.frictionCoeff (M.interfaces i).halfLength *ᵥ fun k ↦ b (i, k)) c :=
  blockDiagFlow_mulVec_apply M M.frictionCoeff b i c

@[simp, grind =] theorem dilatancyMatrix_mulVec_apply (M : MasonryAssembly nb ni nr nc)
    (b : Fin ni × Fin 5 → ℝ) (i : Fin ni) (c : Fin 3) :
    (dilatancyMatrix M *ᵥ b) (i, c) =
      (localFlowMatAt M.dilatancyCoeff (M.interfaces i).halfLength *ᵥ fun k ↦ b (i, k)) c :=
  blockDiagFlow_mulVec_apply M M.dilatancyCoeff b i c

@[simp, grind =] theorem flowDiffMatrix_mulVec_apply (M : MasonryAssembly nb ni nr nc)
    (b : Fin ni × Fin 5 → ℝ) (i : Fin ni) (c : Fin 3) :
    (flowDiffMatrix M *ᵥ b) (i, c) =
      (flowMatrix M *ᵥ b) (i, c) - (dilatancyMatrix M *ᵥ b) (i, c) := by
  rw [flowDiffMatrix_def, Matrix.sub_mulVec, Pi.sub_apply]

@[simp, grind =] theorem flowMatrix_transpose_mulVec_apply (M : MasonryAssembly nb ni nr nc)
    (X : Fin ni × Fin 3 → ℝ) (i : Fin ni) (k : Fin 5) :
    ((flowMatrix M)ᵀ *ᵥ X) (i, k) =
      ((localFlowMatAt M.frictionCoeff (M.interfaces i).halfLength)ᵀ *ᵥ fun c ↦ X (i, c)) k :=
  blockDiagFlow_transpose_mulVec_apply M M.frictionCoeff X i k

@[simp, grind =] theorem dilatancyMatrix_transpose_mulVec_apply (M : MasonryAssembly nb ni nr nc)
    (X : Fin ni × Fin 3 → ℝ) (i : Fin ni) (k : Fin 5) :
    ((dilatancyMatrix M)ᵀ *ᵥ X) (i, k) =
      ((localFlowMatAt M.dilatancyCoeff (M.interfaces i).halfLength)ᵀ *ᵥ
        fun c ↦ X (i, c)) k :=
  blockDiagFlow_transpose_mulVec_apply M M.dilatancyCoeff X i k

@[simp, grind =] theorem flowDiffMatrix_transpose_mulVec_apply (M : MasonryAssembly nb ni nr nc)
    (X : Fin ni × Fin 3 → ℝ) (i : Fin ni) (k : Fin 5) :
    ((flowDiffMatrix M)ᵀ *ᵥ X) (i, k) =
      ((flowMatrix M)ᵀ *ᵥ X) (i, k) - ((dilatancyMatrix M)ᵀ *ᵥ X) (i, k) := by
  rw [flowDiffMatrix_def, Matrix.transpose_sub, Matrix.sub_mulVec, Pi.sub_apply]

/-- Associative friction law ($\widetilde{\mu} = \mu$) collapses $\widetilde{\mathbf{N}} =
\mathbf{N}$ and $\Delta\mathbf{N} = 0$. -/
theorem flowDiffMatrix_eq_zero_of_eq (M : MasonryAssembly nb ni nr nc)
    (hassoc : M.dilatancyCoeff = M.frictionCoeff) :
    dilatancyMatrix M = flowMatrix M ∧ flowDiffMatrix M = 0 := by
  have hN : dilatancyMatrix M = flowMatrix M := by rw [dilatancyMatrix_def, flowMatrix_def, hassoc]
  exact ⟨hN, by rw [flowDiffMatrix_def, hN, sub_self]⟩

/-! ### Geometric Compatibility and Static Duality Identities -/

/-- Local interface wrench `(0, 1, p.sign * ρ)` for unit tensile reinforcement force at `p`. -/
@[expose] def contactBasisVec (p : Extremity) (rho : ℝ) : Fin 3 → ℝ := ![0, 1, p.sign * rho]

/-- Definitional expansion of `contactBasisVec`. -/
theorem contactBasisVec_def (p : Extremity) (rho : ℝ) :
    contactBasisVec p rho = ![0, 1, p.sign * rho] := rfl

@[simp, grind =] theorem contactBasisVec_zero (p : Extremity) (rho : ℝ) :
    contactBasisVec p rho 0 = 0 := rfl
@[simp, grind =] theorem contactBasisVec_one (p : Extremity) (rho : ℝ) :
    contactBasisVec p rho 1 = 1 := rfl
@[simp, grind =] theorem contactBasisVec_two (p : Extremity) (rho : ℝ) :
    contactBasisVec p rho 2 = p.sign * rho := rfl

/-- Geometric extremity-opening identity relating `reinfMatrix` and `compatMatrix`. -/
theorem reinfMatrix_mulVec_eq_compat (M : MasonryAssembly nb ni nr nc) (U : Fin nb × Fin 3 → ℝ)
    (r : Fin nr) :
    (reinfMatrix M *ᵥ U) r =
      let i := (M.reinforcements r).interface
      let p := (M.reinforcements r).side
      (compatMatrix M *ᵥ U) (i, 1) +
        p.sign * (M.interfaces i).halfLength * (compatMatrix M *ᵥ U) (i, 2) := by
  let i := (M.reinforcements r).interface; let p := (M.reinforcements r).side
  let I := M.interfaces i; let P := I.extremityPos p; let C := I.midpoint
  let Gp := (M.blocks I.plusBlock).centroid; let Gm := (M.blocks I.minusBlock).centroid
  let up : Fin 3 → ℝ := fun k ↦ U (I.plusBlock, k)
  let um : Fin 3 → ℝ := fun k ↦ U (I.minusBlock, k)
  have hP := I.extremityPos_eq_midpoint_add p
  have hP0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hP
  have hP1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hP
  dsimp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hP0 hP1
  dsimp only
  rw [reinfMatrix_mulVec_apply, compatMatrix_mulVec_apply, compatMatrix_mulVec_apply]
  dsimp only [i, p, I, P, C, Gp, Gm, up, um]
  simp only [rigidPointMap_mulVec]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.sub_apply,
    MasonryInterface.rotMatrix_10, MasonryInterface.rotMatrix_11, MasonryInterface.rotMatrix_12,
    MasonryInterface.rotMatrix_20, MasonryInterface.rotMatrix_21, MasonryInterface.rotMatrix_22,
    MasonryInterface.normal_zero, MasonryInterface.normal_one, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [show P 0 - Gm 0 = (C 0 - Gm 0) + (p.sign * I.halfLength) * I.tangent 0 by linarith,
    show P 1 - Gm 1 = (C 1 - Gm 1) + (p.sign * I.halfLength) * I.tangent 1 by linarith,
    show P 0 - Gp 0 = (C 0 - Gp 0) + (p.sign * I.halfLength) * I.tangent 0 by linarith,
    show P 1 - Gp 1 = (C 1 - Gp 1) + (p.sign * I.halfLength) * I.tangent 1 by linarith]
  linear_combination (up 2 - um 2) * p.sign * I.halfLength * I.tangent_sq_sum

/-- Equivalent `contactBasisVec` inner-product expression for `(reinfMatrix M *ᵥ U) r`. -/
theorem reinfMatrix_mulVec_eq_dot_contactBasisVec (M : MasonryAssembly nb ni nr nc)
    (U : Fin nb × Fin 3 → ℝ) (r : Fin nr) :
    (reinfMatrix M *ᵥ U) r =
      let i := (M.reinforcements r).interface
      let p := (M.reinforcements r).side
      contactBasisVec p (M.interfaces i).halfLength ⬝ᵥ
        fun c ↦ (compatMatrix M *ᵥ U) (i, c) := by
  rw [reinfMatrix_mulVec_eq_compat]
  simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, contactBasisVec_zero,
    contactBasisVec_one, contactBasisVec_two]; ring

/-- Global interface wrench vector $\mathbf{W}(\mathbf{R})$ assembled by summing
$R_r \mathbf{e}_{p_r}(\rho_{i_r})$ over all reinforcements attached to interface `i`. -/
noncomputable def reinfWrench (M : MasonryAssembly nb ni nr nc) (R : Fin nr → ℝ) :
    Fin ni × Fin 3 → ℝ :=
  fun ic ↦ ∑ r : Fin nr,
    if (M.reinforcements r).interface = ic.1 then
      R r * contactBasisVec (M.reinforcements r).side (M.interfaces ic.1).halfLength ic.2
    else 0

/-- Definitional expansion of `reinfWrench`. -/
theorem reinfWrench_def (M : MasonryAssembly nb ni nr nc) (R : Fin nr → ℝ) :
    reinfWrench M R = fun ic ↦ ∑ r : Fin nr,
      if (M.reinforcements r).interface = ic.1 then
        R r * contactBasisVec (M.reinforcements r).side (M.interfaces ic.1).halfLength ic.2
      else 0 := by rfl

/-- Component evaluation of `reinfWrench`. -/
theorem reinfWrench_apply (M : MasonryAssembly nb ni nr nc) (R : Fin nr → ℝ)
    (ic : Fin ni × Fin 3) :
    reinfWrench M R ic = ∑ r : Fin nr,
      if (M.reinforcements r).interface = ic.1 then
        R r * contactBasisVec (M.reinforcements r).side (M.interfaces ic.1).halfLength ic.2
      else 0 := by rfl

@[simp, grind =] theorem reinfWrench_withConstraintMat {nc' : ℕ} (M : MasonryAssembly nb ni nr nc)
    (D' : Matrix (Fin nc') (Fin nb × Fin 3) ℝ) (R : Fin nr → ℝ) :
    reinfWrench (M.withConstraintMat D') R = reinfWrench M R := by rfl

@[simp, grind =] theorem reinfWrench_withDilatancyCoeff (M : MasonryAssembly nb ni nr nc)
    (muTilde' : ℝ) (R : Fin nr → ℝ) :
    reinfWrench (M.withDilatancyCoeff muTilde') R = reinfWrench M R := by rfl

@[simp, grind =] theorem reinfWrench_withReinforcementYield (M : MasonryAssembly nb ni nr nc)
    (Ry' : ℝ) (R : Fin nr → ℝ) :
    reinfWrench (M.withReinforcementYield Ry') R = reinfWrench M R := by rfl

@[simp, grind =] theorem reinfWrench_smul (M : MasonryAssembly nb ni nr nc) (a : ℝ)
    (R : Fin nr → ℝ) : reinfWrench M (a • R) = a • reinfWrench M R := by
  ext ic; simp only [reinfWrench_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; split_ifs <;> ring

@[simp, grind =] theorem reinfWrench_add (M : MasonryAssembly nb ni nr nc) (R₁ R₂ : Fin nr → ℝ) :
    reinfWrench M (R₁ + R₂) = reinfWrench M R₁ + reinfWrench M R₂ := by
  ext ic; simp only [reinfWrench_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; split_ifs <;> ring

/-- Exact duality between reinforcement tractions $\mathbf{C}^{\mathrm{T}}\mathbf{R}$ and
interface resultant tractions $\mathbf{B}^{\mathrm{T}}\mathbf{W}(\mathbf{R})$. -/
theorem reinfMatrix_transpose_mulVec_eq (M : MasonryAssembly nb ni nr nc) (R : Fin nr → ℝ) :
    (reinfMatrix M)ᵀ *ᵥ R = (compatMatrix M)ᵀ *ᵥ reinfWrench M R := by
  classical
  have hinner : ∀ U : Fin nb × Fin 3 → ℝ,
      U ⬝ᵥ ((reinfMatrix M)ᵀ *ᵥ R) = U ⬝ᵥ ((compatMatrix M)ᵀ *ᵥ reinfWrench M R) := by
    intro U
    rw [Matrix.dotProduct_transpose_mulVec, Matrix.dotProduct_transpose_mulVec]
    have hL : reinfWrench M R ⬝ᵥ (compatMatrix M *ᵥ U) =
        ∑ r : Fin nr, R r *
          (contactBasisVec (M.reinforcements r).side
              (M.interfaces (M.reinforcements r).interface).halfLength ⬝ᵥ
            fun c ↦ (compatMatrix M *ᵥ U) ((M.reinforcements r).interface, c)) := by
      rw [dotProduct_comm]
      simp only [reinfWrench_def, dotProduct]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Fin.sum_univ_three]
      ring
    have hR : R ⬝ᵥ (reinfMatrix M *ᵥ U) =
        ∑ r : Fin nr, R r *
          (contactBasisVec (M.reinforcements r).side
              (M.interfaces (M.reinforcements r).interface).halfLength ⬝ᵥ
            fun c ↦ (compatMatrix M *ᵥ U) ((M.reinforcements r).interface, c)) := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [reinfMatrix_mulVec_eq_dot_contactBasisVec]; dsimp only; rfl
    rw [hL, hR]
  ext jc
  simpa only [single_dotProduct, one_mul] using hinner (Pi.single jc 1)

/-- Single-reinforcement specialization of `reinfMatrix_transpose_mulVec_eq`. -/
theorem localReinfRow_eq_compat_transpose_contactBasisVec (M : MasonryAssembly nb ni nr nc)
    (i : Fin ni) (p : Extremity) :
    localReinfRow M i p =
      (compatMatrix M)ᵀ *ᵥ fun ic ↦
        if ic.1 = i then contactBasisVec p (M.interfaces i).halfLength ic.2 else 0 := by
  let M' : MasonryAssembly nb ni 1 nc :=
    { blocks := M.blocks, interfaces := M.interfaces, reinforcements := fun _ ↦ ⟨i, p⟩
      constraintMat := M.constraintMat, frictionCoeff := M.frictionCoeff
      dilatancyCoeff := M.dilatancyCoeff, reinforcementYield := M.reinforcementYield }
  have h := congrFun (reinfMatrix_transpose_mulVec_eq M' (fun _ ↦ 1))
  ext jc; have h' := h jc
  have hC : ((reinfMatrix M')ᵀ *ᵥ fun _ ↦ (1 : ℝ)) jc = localReinfRow M i p jc := by
    simp [M', reinfMatrix_def, localReinfRow, Matrix.mulVec, dotProduct]
  have hW : reinfWrench M' (fun _ ↦ (1 : ℝ)) = fun ic ↦
      if ic.1 = i then contactBasisVec p (M.interfaces i).halfLength ic.2 else 0 := by
    ext ic
    simp only [reinfWrench_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, M']
    by_cases h : ic.1 = i
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hC, show compatMatrix M' = compatMatrix M from rfl, hW] at h'; exact h'

/-- Inner-product identity relating a local reinforcement row to interface compatibility. -/
theorem localReinfRow_dotProduct_eq_compat (M : MasonryAssembly nb ni nr nc)
    (i : Fin ni) (p : Extremity) (U : Fin nb × Fin 3 → ℝ) :
    localReinfRow M i p ⬝ᵥ U =
      contactBasisVec p (M.interfaces i).halfLength ⬝ᵥ
        fun c ↦ (compatMatrix M *ᵥ U) (i, c) := by
  classical
  rw [localReinfRow_eq_compat_transpose_contactBasisVec M, dotProduct_comm,
    Matrix.dotProduct_transpose_mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl

/-- Explicit algebraic formula for `(localFlowMatAt coeff rho)ᵀ *ᵥ contactBasisVec p rho`. -/
theorem localFlowMatAt_transpose_contactBasisVec (coeff rho : ℝ) (p : Extremity) :
    (localFlowMatAt coeff rho)ᵀ *ᵥ contactBasisVec p rho =
      ![1, coeff, coeff, rho * (1 + p.sign), rho * (1 - p.sign)] := by
  ext k; fin_cases k <;>
    simp [localFlowMatAt_transpose_mulVec, contactBasisVec_zero, contactBasisVec_one,
      contactBasisVec_two]
  all_goals ring

/-- Every entry of `Nᵢᵀ [0, 1, p.sign * ρᵢ]ᵀ` is nonnegative whenever `0 ≤ μ` and `0 ≤ ρᵢ`. -/
theorem flowMatrix_transpose_contactBasisVec_nonneg (μ rho : ℝ) (hμ : 0 ≤ μ) (hrho : 0 ≤ rho)
    (p : Extremity) (k : Fin 5) :
    0 ≤ ((localFlowMatAt μ rho)ᵀ *ᵥ contactBasisVec p rho) k := by
  rw [localFlowMatAt_transpose_contactBasisVec]
  fin_cases k <;>
    first | exact zero_le_one | exact hμ | exact mul_nonneg hrho (by cases p <;> norm_num)

/-- Local extremity nonnegativity under unilateral dilatant joint kinematics at interface `i`. -/
theorem localReinfRow_dotProduct_nonneg_of_compat (M : MasonryAssembly nb ni nr nc)
    (i : Fin ni) (p : Extremity) (U : Fin nb × Fin 3 → ℝ) (del : Fin ni × Fin 3 → ℝ)
    (b : Fin ni × Fin 5 → ℝ) (hkin : compatMatrix M *ᵥ U = del + dilatancyMatrix M *ᵥ b)
    (hb : ∀ ik, 0 ≤ b ik) (hmu : 0 ≤ M.dilatancyCoeff)
    (hdel : ∀ c : Fin 3, del (i, c) = 0) :
    0 ≤ localReinfRow M i p ⬝ᵥ U := by
  rw [localReinfRow_dotProduct_eq_compat]
  have hrow : (fun c ↦ (compatMatrix M *ᵥ U) (i, c)) =
      localFlowMatAt M.dilatancyCoeff (M.interfaces i).halfLength *ᵥ fun k ↦ b (i, k) := by
    ext c; have h := congrFun hkin (i, c)
    rw [Pi.add_apply, hdel c, zero_add, dilatancyMatrix_mulVec_apply] at h; exact h
  rw [hrow, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hb (i, k))
    (flowMatrix_transpose_contactBasisVec_nonneg M.dilatancyCoeff (M.interfaces i).halfLength
      hmu (M.interfaces i).halfLength_pos.le p k)

/-- Implicit reinforcement nonnegativity: if
$\mathbf{B}\mathbf{U} = \boldsymbol{\delta} + \widetilde{\mathbf{N}}\boldsymbol{\beta}$
with $\boldsymbol{\beta} \ge \mathbf{0}$, $\widetilde{\mu} \ge 0$, and
$\boldsymbol{\delta}_i = \mathbf{0}$ at every reinforced interface $i$, then automatically
$\mathbf{C}\mathbf{U} \ge \mathbf{0}$. -/
theorem reinfMatrix_mulVec_nonneg_of_compat (M : MasonryAssembly nb ni nr nc)
    (U : Fin nb × Fin 3 → ℝ) (del : Fin ni × Fin 3 → ℝ) (b : Fin ni × Fin 5 → ℝ)
    (hkin : compatMatrix M *ᵥ U = del + dilatancyMatrix M *ᵥ b)
    (hb : ∀ ik, 0 ≤ b ik) (hmu : 0 ≤ M.dilatancyCoeff)
    (hdel : ∀ r : Fin nr, ∀ c : Fin 3, del ((M.reinforcements r).interface, c) = 0) :
    ∀ r : Fin nr, 0 ≤ (reinfMatrix M *ᵥ U) r := by
  intro r
  change localReinfRow M (M.reinforcements r).interface (M.reinforcements r).side ⬝ᵥ U ≥ 0
  exact localReinfRow_dotProduct_nonneg_of_compat M (M.reinforcements r).interface
    (M.reinforcements r).side U del b hkin hb hmu (hdel r)

/-- Evaluation of `reinfMatrix (M.addReinforcement r) *ᵥ U` on existing reinforcement indices. -/
theorem reinfMatrix_addReinforcement_castSucc (M : MasonryAssembly nb ni nr nc)
    (r : Reinforcement ni) (U : Fin nb × Fin 3 → ℝ) (k : Fin nr) :
    (reinfMatrix (M.addReinforcement r) *ᵥ U) k.castSucc = (reinfMatrix M *ᵥ U) k := by
  simp only [reinfMatrix_def, Matrix.mulVec, dotProduct, Matrix.of_apply,
    MasonryAssembly.addReinforcement_reinforcements_castSucc, localReinfRow,
    MasonryAssembly.addReinforcement_interfaces, MasonryAssembly.addReinforcement_blocks]

/-- Evaluation of `reinfMatrix (M.addReinforcement r) *ᵥ U` at the appended reinforcement. -/
theorem reinfMatrix_addReinforcement_last (M : MasonryAssembly nb ni nr nc) (r : Reinforcement ni)
    (U : Fin nb × Fin 3 → ℝ) :
    (reinfMatrix (M.addReinforcement r) *ᵥ U) (Fin.last nr) =
      localReinfRow M r.interface r.side ⬝ᵥ U := by
  simp only [reinfMatrix_def, Matrix.mulVec, dotProduct, Matrix.of_apply,
    MasonryAssembly.addReinforcement_reinforcements_last, localReinfRow,
    MasonryAssembly.addReinforcement_interfaces, MasonryAssembly.addReinforcement_blocks]

/-- Transpose action of `reinfMatrix (M.addReinforcement r)` on an extended force vector. -/
theorem reinfMatrix_addReinforcement_transpose_mulVec (M : MasonryAssembly nb ni nr nc)
    (r : Reinforcement ni) (R : Fin nr → ℝ) (Rnew : ℝ) :
    (reinfMatrix (M.addReinforcement r))ᵀ *ᵥ Fin.snoc (α := fun _ ↦ ℝ) R Rnew =
      (reinfMatrix M)ᵀ *ᵥ R + Rnew • localReinfRow M r.interface r.side := by
  ext jc
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Fin.sum_univ_castSucc, reinfMatrix_def, Matrix.of_apply,
    MasonryAssembly.addReinforcement_reinforcements_castSucc,
    MasonryAssembly.addReinforcement_reinforcements_last, localReinfRow,
    MasonryAssembly.addReinforcement_interfaces, MasonryAssembly.addReinforcement_blocks,
    Fin.snoc_castSucc, Fin.snoc_last]; ring

@[simp, grind =] theorem reinfPullVec_addReinforcement (M : MasonryAssembly nb ni nr nc)
    (r : Reinforcement ni) :
    reinfPullVec (M.addReinforcement r) = reinfPullVec M + localReinfRow M r.interface r.side := by
  have hsnoc : (fun _ : Fin (nr + 1) ↦ (1 : ℝ)) =
      Fin.snoc (α := fun _ ↦ ℝ) (fun _ : Fin nr ↦ (1 : ℝ)) 1 := by
    ext k; cases k using Fin.lastCases <;> simp
  rw [reinfPullVec_def, reinfPullVec_def, hsnoc,
    reinfMatrix_addReinforcement_transpose_mulVec, one_smul]

/-- Reinforcement wrench update upon appending a single reinforcement at constant force `Ry`. -/
theorem reinfWrench_addReinforcement_const (M : MasonryAssembly nb ni nr nc) (r : Reinforcement ni)
    (Ry : ℝ) (ic : Fin ni × Fin 3) :
    reinfWrench (M.addReinforcement r) (fun _ ↦ Ry) ic =
      reinfWrench M (fun _ ↦ Ry) ic +
        if r.interface = ic.1 then
          Ry * contactBasisVec r.side (M.interfaces r.interface).halfLength ic.2
        else 0 := by
  rw [reinfWrench_apply, reinfWrench_apply, Fin.sum_univ_castSucc]
  congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [MasonryAssembly.addReinforcement_reinforcements_castSucc,
        MasonryAssembly.addReinforcement_interfaces]
  · simp only [MasonryAssembly.addReinforcement_reinforcements_last,
      MasonryAssembly.addReinforcement_interfaces]
    split_ifs with h <;> simp [h]

/-- Nonnegativity of `flowMatrixᵀ *ᵥ reinfWrench M R` when `0 ≤ μ` and `0 ≤ R`. -/
theorem flowMatrix_transpose_reinfWrench_nonneg (M : MasonryAssembly nb ni nr nc)
    (hμ : 0 ≤ M.frictionCoeff) {R : Fin nr → ℝ} (hR : ∀ r, 0 ≤ R r) :
    ∀ ik, 0 ≤ ((flowMatrix M)ᵀ *ᵥ reinfWrench M R) ik := by
  rintro ⟨i, k⟩
  rw [flowMatrix_transpose_mulVec_apply]
  have hw : (fun c ↦ reinfWrench M R (i, c)) = ∑ r : Fin nr,
      if (M.reinforcements r).interface = i then
        R r • contactBasisVec (M.reinforcements r).side (M.interfaces i).halfLength
      else 0 := by
    ext c; rw [reinfWrench_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; split_ifs <;> simp [Pi.smul_apply, smul_eq_mul]
  rw [hw, Matrix.mulVec_sum, Finset.sum_apply]
  refine Finset.sum_nonneg fun r _ ↦ ?_
  split_ifs
  · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (hR r) (flowMatrix_transpose_contactBasisVec_nonneg M.frictionCoeff
      (M.interfaces i).halfLength hμ (M.interfaces i).halfLength_pos.le
      (M.reinforcements r).side k)
  · simp

/-- Componentwise monotonicity of `flowMatrixᵀ *ᵥ reinfWrench M R` in `R` when `0 ≤ μ`. -/
theorem flowMatrix_transpose_reinfWrench_mono (M : MasonryAssembly nb ni nr nc)
    (hμ : 0 ≤ M.frictionCoeff) {R₁ R₂ : Fin nr → ℝ} (hR : ∀ r, R₁ r ≤ R₂ r) :
    ∀ ik, ((flowMatrix M)ᵀ *ᵥ reinfWrench M R₁) ik ≤
      ((flowMatrix M)ᵀ *ᵥ reinfWrench M R₂) ik := by
  intro ik
  rw [show R₂ = R₁ + (R₂ - R₁) from (add_sub_cancel R₁ R₂).symm,
    reinfWrench_add, Matrix.mulVec_add, Pi.add_apply]
  exact le_add_of_nonneg_right
    (flowMatrix_transpose_reinfWrench_nonneg M hμ (fun r ↦ sub_nonneg.mpr (hR r)) ik)

/-- Appending a reinforcement at constant force `Ry ≥ 0` increases `flowMatrixᵀ *ᵥ reinfWrench`
componentwise whenever `0 ≤ M.frictionCoeff`. -/
theorem flowMatrix_transpose_reinfWrench_addReinforcement_le (M : MasonryAssembly nb ni nr nc)
    (r : Reinforcement ni) (hμ : 0 ≤ M.frictionCoeff) {Ry : ℝ} (hRy : 0 ≤ Ry) :
    ∀ ik, ((flowMatrix M)ᵀ *ᵥ reinfWrench M (fun _ ↦ Ry)) ik ≤
      ((flowMatrix (M.addReinforcement r))ᵀ *ᵥ
        reinfWrench (M.addReinforcement r) (fun _ ↦ Ry)) ik := by
  rintro ⟨i, k⟩
  rw [flowMatrix_addReinforcement, flowMatrix_transpose_mulVec_apply,
    flowMatrix_transpose_mulVec_apply]
  have hrow : (fun c ↦ reinfWrench (M.addReinforcement r) (fun _ ↦ Ry) (i, c)) =
      (fun c ↦ reinfWrench M (fun _ ↦ Ry) (i, c)) +
        if r.interface = i then
          Ry • contactBasisVec r.side (M.interfaces r.interface).halfLength
        else 0 := by
    ext c; rw [Pi.add_apply, reinfWrench_addReinforcement_const]
    split_ifs <;> simp [Pi.smul_apply, smul_eq_mul]
  rw [hrow, Matrix.mulVec_add, Pi.add_apply]
  refine le_add_of_nonneg_right ?_
  split_ifs with hr
  · subst hr; rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hRy (flowMatrix_transpose_contactBasisVec_nonneg M.frictionCoeff
      (M.interfaces r.interface).halfLength hμ (M.interfaces r.interface).halfLength_pos.le
      r.side k)
  · simp

end MatrixAndDuality

end Papers.arxiv_2509_02559

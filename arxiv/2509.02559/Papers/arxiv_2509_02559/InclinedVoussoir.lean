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

public import Papers.arxiv_2509_02559.LimitAnalysis

/-!
# Inclined Quadrilateral Masonry Voussoir Pair (`3-4-5` Joint)

This module constructs and verifies (under standard Lean axioms) a non-axis-aligned polygonal
masonry assembly `Papers.arxiv_2509_02559.inclinedVoussoirPair` of two parallelogram voussoirs
(`MasonryBlock.quad`) meeting across an inclined `3-4-5` interface from `(0, 0)` to `(3, 4)`,
following Sections 2–4 of Fraddosio, Lasorella, Piccioni, and Sacco (*Limit Analysis Approach for
Optimal Reinforcement Design of Masonry Structures: the Weak Reinforcement Concept*,
`arXiv:2509.02559`):

* **Quadrilateral voussoir assembly**: `Papers.arxiv_2509_02559.inclinedVoussoirPair` with
  clamped base block `0`, upper block `1`, `3-4-5` sloped joint (`length = 5`, `halfLength = 5 / 2`,
  `tangent = !₂[3 / 5, 4 / 5]`, `normal = !₂[-4 / 5, 3 / 5]`, nontrivial rotation matrix
  `rotMatrix ≠ 1`), and arbitrary extremity reinforcements `reinfs : Fin nr → Reinforcement 1`.
* **Closed-form geometry and operator evaluations**:
  `Papers.arxiv_2509_02559.inclinedVoussoirPair_blocks`,
  `Papers.arxiv_2509_02559.inclinedVoussoirPair_interfaces`,
  `Papers.arxiv_2509_02559.inclinedVoussoirPair_constraintMat`,
  `Papers.arxiv_2509_02559.inclinedVoussoirPair_compatMatrix_mulVec`,
  `Papers.arxiv_2509_02559.inclinedVoussoirPair_compatMatrix_transpose_mulVec`,
  `Papers.arxiv_2509_02559.inclinedVoussoirPair_reinfMatrix_mulVec`,
  `Papers.arxiv_2509_02559.inclinedVoussoirPair_reinfMatrix_transpose_mulVec`,
  `Papers.arxiv_2509_02559.inclinedVoussoirPair_flowMatrix_transpose_mulVec`, and
  `Papers.arxiv_2509_02559.inclinedVoussoirPair_dilatancyMatrix_mulVec`.
* **Non-associative MCP solution witnesses**:
  `Papers.arxiv_2509_02559.inclinedVoussoirPair_unilateralMCPSolution` and
  `Papers.arxiv_2509_02559.exists_inclinedVoussoirPair_unilateralMCPSolution` exhibiting combined
  sliding-rocking collapse with active tension reinforcement (`nr = 1`, `muTilde = 0 < μ = 1`,
  `0 < Ry`).

## Main declarations

* `Papers.arxiv_2509_02559.inclinedVoussoirPair`,
  `Papers.arxiv_2509_02559.inclinedVoussoirPair_def`.
* `Papers.arxiv_2509_02559.inclinedVoussoirPair_blocks`,
  `Papers.arxiv_2509_02559.inclinedVoussoirPair_interfaces`,
  `Papers.arxiv_2509_02559.inclinedVoussoirPair_constraintMat`,
  `Papers.arxiv_2509_02559.inclinedVoussoirPair_frictionCoeff`,
  `Papers.arxiv_2509_02559.inclinedVoussoirPair_dilatancyCoeff`,
  `Papers.arxiv_2509_02559.inclinedVoussoirPair_reinforcementYield`,
  `Papers.arxiv_2509_02559.inclinedVoussoirPair_reinforcements`.
* `Papers.arxiv_2509_02559.inclinedVoussoirPair_blocks_0_area`,
  `Papers.arxiv_2509_02559.inclinedVoussoirPair_blocks_1_area`,
  `Papers.arxiv_2509_02559.inclinedVoussoirPair_blocks_0_centroid`,
  `Papers.arxiv_2509_02559.inclinedVoussoirPair_blocks_1_centroid`.
* `Papers.arxiv_2509_02559.inclinedVoussoirPair_interface_length`,
  `Papers.arxiv_2509_02559.inclinedVoussoirPair_interface_halfLength`,
  `Papers.arxiv_2509_02559.inclinedVoussoirPair_interface_midpoint`,
  `Papers.arxiv_2509_02559.inclinedVoussoirPair_interface_tangent`,
  `Papers.arxiv_2509_02559.inclinedVoussoirPair_interface_normal`,
  `Papers.arxiv_2509_02559.inclinedVoussoirPair_interface_rotMatrix`,
  `Papers.arxiv_2509_02559.inclinedVoussoirPair_interface_rotMatrix_ne_one`.
* `Papers.arxiv_2509_02559.inclinedVoussoirPair_constraintMat_mulVec`,
  `Papers.arxiv_2509_02559.inclinedVoussoirPair_constraintMat_transpose_mulVec`.
* `Papers.arxiv_2509_02559.inclinedVoussoirPair_compatMatrix_mulVec`,
  `Papers.arxiv_2509_02559.inclinedVoussoirPair_compatMatrix_transpose_mulVec`,
  `Papers.arxiv_2509_02559.inclinedVoussoirPair_reinfMatrix_mulVec`,
  `Papers.arxiv_2509_02559.inclinedVoussoirPair_reinfMatrix_transpose_mulVec`,
  `Papers.arxiv_2509_02559.inclinedVoussoirPair_flowMatrix_transpose_mulVec`,
  `Papers.arxiv_2509_02559.inclinedVoussoirPair_dilatancyMatrix_mulVec`.
* `Papers.arxiv_2509_02559.inclinedVoussoirPair_unilateralMCPSolution`,
  `Papers.arxiv_2509_02559.exists_inclinedVoussoirPair_unilateralMCPSolution`.

## Source correspondence

* `paper_05.tex` (`arXiv:2509.02559`), Sections 2–4:
  `\label{eq:Bi}`, `\label{eq:MCPkin}`–`\label{eq:MCPcomp}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_02559

open EuclideanGeometry Matrix
open scoped EuclideanGeometry Matrix

/-! ### Inclined Quadrilateral Masonry Voussoir Pair (`3-4-5` Joint) -/

section InclinedVoussoirPair

/-- Two-block masonry assembly of parallelogram voussoirs (`MasonryBlock.quad`) meeting across a
`3-4-5` inclined interface from `(0, 0)` to `(3, 4)`, with block `0` clamped by `constraintMat`. -/
noncomputable def inclinedVoussoirPair (μ muTilde Ry : ℝ) {nr : ℕ}
    (reinfs : Fin nr → Reinforcement 1) : MasonryAssembly 2 1 nr 3 where
  blocks := ![
    MasonryBlock.quad !₂[0, 0] !₂[5, 0] !₂[8, 4] !₂[3, 4]
      (by rw [signedArea_quadPolygon]; norm_num),
    MasonryBlock.quad !₂[-5, 0] !₂[0, 0] !₂[3, 4] !₂[-2, 4]
      (by rw [signedArea_quadPolygon]; norm_num)]
  interfaces := fun _ ↦
    { minusBlock := 0, plusBlock := 1, blocks_ne := by decide, p1 := !₂[0, 0], p2 := !₂[3, 4]
      p1_ne_p2 := fun heq ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq; norm_num at h0 }
  reinforcements := reinfs
  constraintMat := Matrix.of fun c jc ↦ if jc.1 = 0 ∧ jc.2 = c then 1 else 0
  frictionCoeff := μ; dilatancyCoeff := muTilde; reinforcementYield := Ry

variable (μ muTilde Ry : ℝ) {nr : ℕ} (reinfs : Fin nr → Reinforcement 1)

/-- Definitional expansion of `inclinedVoussoirPair`. -/
theorem inclinedVoussoirPair_def :
    inclinedVoussoirPair μ muTilde Ry reinfs =
      { blocks := ![
          MasonryBlock.quad !₂[0, 0] !₂[5, 0] !₂[8, 4] !₂[3, 4]
            (by rw [signedArea_quadPolygon]; norm_num),
          MasonryBlock.quad !₂[-5, 0] !₂[0, 0] !₂[3, 4] !₂[-2, 4]
            (by rw [signedArea_quadPolygon]; norm_num)]
        interfaces := fun _ ↦
          { minusBlock := 0, plusBlock := 1, blocks_ne := by decide
            p1 := !₂[0, 0], p2 := !₂[3, 4]
            p1_ne_p2 := fun heq ↦ by
              have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq; norm_num at h0 }
        reinforcements := reinfs
        constraintMat := Matrix.of fun c jc ↦ if jc.1 = 0 ∧ jc.2 = c then 1 else 0
        frictionCoeff := μ, dilatancyCoeff := muTilde, reinforcementYield := Ry } := by
  rfl

@[grind =] theorem inclinedVoussoirPair_blocks :
    (inclinedVoussoirPair μ muTilde Ry reinfs).blocks =
      ![MasonryBlock.quad !₂[0, 0] !₂[5, 0] !₂[8, 4] !₂[3, 4]
          (by rw [signedArea_quadPolygon]; norm_num),
        MasonryBlock.quad !₂[-5, 0] !₂[0, 0] !₂[3, 4] !₂[-2, 4]
          (by rw [signedArea_quadPolygon]; norm_num)] := by
  rfl

@[grind =] theorem inclinedVoussoirPair_interfaces :
    (inclinedVoussoirPair μ muTilde Ry reinfs).interfaces = fun _ ↦
      { minusBlock := 0, plusBlock := 1, blocks_ne := by decide
        p1 := !₂[0, 0], p2 := !₂[3, 4]
        p1_ne_p2 := fun heq ↦ by
          have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq; norm_num at h0 } := by
  rfl

@[grind =] theorem inclinedVoussoirPair_constraintMat :
    (inclinedVoussoirPair μ muTilde Ry reinfs).constraintMat =
      Matrix.of fun c jc ↦ if jc.1 = 0 ∧ jc.2 = c then 1 else 0 := by
  rfl

@[simp, grind =] theorem inclinedVoussoirPair_frictionCoeff :
    (inclinedVoussoirPair μ muTilde Ry reinfs).frictionCoeff = μ := by
  rfl

@[simp, grind =] theorem inclinedVoussoirPair_dilatancyCoeff :
    (inclinedVoussoirPair μ muTilde Ry reinfs).dilatancyCoeff = muTilde := by
  rfl

@[simp, grind =] theorem inclinedVoussoirPair_reinforcementYield :
    (inclinedVoussoirPair μ muTilde Ry reinfs).reinforcementYield = Ry := by
  rfl

@[simp, grind =] theorem inclinedVoussoirPair_reinforcements :
    (inclinedVoussoirPair μ muTilde Ry reinfs).reinforcements = reinfs := by
  rfl

@[simp, grind =] theorem inclinedVoussoirPair_blocks_0_area :
    ((inclinedVoussoirPair μ muTilde Ry reinfs).blocks 0).area = 20 := by
  dsimp [inclinedVoussoirPair]; rw [MasonryBlock.quad_area]; norm_num

@[simp, grind =] theorem inclinedVoussoirPair_blocks_1_area :
    ((inclinedVoussoirPair μ muTilde Ry reinfs).blocks 1).area = 20 := by
  dsimp [inclinedVoussoirPair]; rw [MasonryBlock.quad_area]; norm_num

@[simp, grind =] theorem inclinedVoussoirPair_blocks_0_centroid :
    ((inclinedVoussoirPair μ muTilde Ry reinfs).blocks 0).centroid = !₂[4, 2] := by
  dsimp [inclinedVoussoirPair]; rw [MasonryBlock.quad_centroid]; ext c
  rw [areaCentroid_apply, signedArea_quadPolygon, Fin.sum_univ_four]
  fin_cases c <;> simp [finRotate_apply, Fin.reduceAdd] <;> norm_num

@[simp, grind =] theorem inclinedVoussoirPair_blocks_1_centroid :
    ((inclinedVoussoirPair μ muTilde Ry reinfs).blocks 1).centroid = !₂[-1, 2] := by
  dsimp [inclinedVoussoirPair]; rw [MasonryBlock.quad_centroid]; ext c
  rw [areaCentroid_apply, signedArea_quadPolygon, Fin.sum_univ_four]
  fin_cases c <;> simp [finRotate_apply, Fin.reduceAdd] <;> norm_num

@[simp, grind =] theorem inclinedVoussoirPair_interface_length :
    ((inclinedVoussoirPair μ muTilde Ry reinfs).interfaces 0).length = 5 := by
  rw [MasonryInterface.length_def, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  have h5 : dist (((inclinedVoussoirPair μ muTilde Ry reinfs).interfaces 0).p1 0)
        (((inclinedVoussoirPair μ muTilde Ry reinfs).interfaces 0).p2 0) ^ 2 +
      dist (((inclinedVoussoirPair μ muTilde Ry reinfs).interfaces 0).p1 1)
        (((inclinedVoussoirPair μ muTilde Ry reinfs).interfaces 0).p2 1) ^ 2 = 5 ^ 2 := by
    dsimp [inclinedVoussoirPair]; norm_num
  rw [h5, Real.sqrt_sq (by norm_num)]

@[simp, grind =] theorem inclinedVoussoirPair_interface_halfLength :
    ((inclinedVoussoirPair μ muTilde Ry reinfs).interfaces 0).halfLength = 5 / 2 := by
  rw [MasonryInterface.halfLength_def, inclinedVoussoirPair_interface_length]

@[simp, grind =] theorem inclinedVoussoirPair_interface_midpoint :
    ((inclinedVoussoirPair μ muTilde Ry reinfs).interfaces 0).midpoint = !₂[3 / 2, 2] := by
  ext c; fin_cases c <;> simp [inclinedVoussoirPair]; norm_num

@[simp, grind =] theorem inclinedVoussoirPair_interface_tangent :
    ((inclinedVoussoirPair μ muTilde Ry reinfs).interfaces 0).tangent = !₂[3 / 5, 4 / 5] := by
  ext c; rw [MasonryInterface.tangent_apply, inclinedVoussoirPair_interface_length]
  fin_cases c <;> dsimp [inclinedVoussoirPair] <;> norm_num

@[simp, grind =] theorem inclinedVoussoirPair_interface_normal :
    ((inclinedVoussoirPair μ muTilde Ry reinfs).interfaces 0).normal = !₂[-4 / 5, 3 / 5] := by
  ext c; rw [MasonryInterface.normal_def]
  fin_cases c <;> simp only [inclinedVoussoirPair_interface_tangent, Fin.isValue, Fin.zero_eta,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.mk_one]; norm_num

@[simp, grind =] theorem inclinedVoussoirPair_interface_rotMatrix :
    ((inclinedVoussoirPair μ muTilde Ry reinfs).interfaces 0).rotMatrix =
      Matrix.of fun r c ↦ match r, c with
        | 0, 0 => 3 / 5 | 0, 1 => 4 / 5 | 1, 0 => -4 / 5 | 1, 1 => 3 / 5
        | 2, 2 => 1 | _, _ => 0 := by
  ext r c
  rw [MasonryInterface.rotMatrix_def, inclinedVoussoirPair_interface_tangent,
    inclinedVoussoirPair_interface_normal]
  fin_cases r <;> fin_cases c <;> simp

/-- The `3-4-5` inclined interface rotation matrix on `inclinedVoussoirPair` is non-identity. -/
theorem inclinedVoussoirPair_interface_rotMatrix_ne_one :
    ((inclinedVoussoirPair μ muTilde Ry reinfs).interfaces 0).rotMatrix ≠ 1 := by
  intro h; have h00 := congrFun (congrFun h 0) 0
  simp only [inclinedVoussoirPair_interface_rotMatrix, Matrix.of_apply,
    Matrix.one_apply_eq] at h00
  norm_num at h00

@[simp, grind =] theorem inclinedVoussoirPair_constraintMat_mulVec (U : Fin 2 × Fin 3 → ℝ)
    (c : Fin 3) :
    ((inclinedVoussoirPair μ muTilde Ry reinfs).constraintMat *ᵥ U) c = U (0, c) := by
  classical
  change ∑ jc : Fin 2 × Fin 3, (if jc.1 = 0 ∧ jc.2 = c then (1 : ℝ) else 0) * U jc = U (0, c)
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.isValue, one_ne_zero, false_and, ↓reduceIte, zero_mul,
    Finset.sum_const_zero, add_zero, true_and, ite_mul, one_mul, Finset.sum_ite_eq',
    Finset.mem_univ]

@[simp, grind =] theorem inclinedVoussoirPair_constraintMat_transpose_mulVec (V : Fin 3 → ℝ)
    (j : Fin 2) (c : Fin 3) :
    ((inclinedVoussoirPair μ muTilde Ry reinfs).constraintMatᵀ *ᵥ V) (j, c) =
      if j = 0 then V c else 0 := by
  classical
  dsimp [inclinedVoussoirPair]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  fin_cases j <;> fin_cases c <;> simp

/-- Exact global compatibility action `(B *ᵥ U) (0, c)` on `inclinedVoussoirPair`. -/
theorem inclinedVoussoirPair_compatMatrix_mulVec (U : Fin 2 × Fin 3 → ℝ) (c : Fin 3) :
    (compatMatrix (inclinedVoussoirPair μ muTilde Ry reinfs) *ᵥ U) (0, c) = match c with
      | 0 => (3 / 5) * (U (1, 0) - U (0, 0)) + (4 / 5) * (U (1, 1) - U (0, 1)) +
          2 * (U (1, 2) + U (0, 2))
      | 1 => (-4 / 5) * (U (1, 0) - U (0, 0)) + (3 / 5) * (U (1, 1) - U (0, 1)) +
          (3 / 2) * (U (1, 2) + U (0, 2))
      | 2 => U (1, 2) - U (0, 2) := by
  have hb0 := inclinedVoussoirPair_blocks_0_centroid μ muTilde Ry reinfs
  have hb1 := inclinedVoussoirPair_blocks_1_centroid μ muTilde Ry reinfs
  have hmid := inclinedVoussoirPair_interface_midpoint μ muTilde Ry reinfs
  have hq := inclinedVoussoirPair_interface_rotMatrix μ muTilde Ry reinfs
  rw [compatMatrix_mulVec_apply]
  dsimp [inclinedVoussoirPair] at hb0 hb1 hmid hq ⊢
  rw [hq, hb0, hb1, hmid]
  fin_cases c <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Pi.sub_apply,
      rigidPointMap_mulVec, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring

/-- Exact transpose equilibrium contribution `(Bᵀ *ᵥ X) (j, c)` on `inclinedVoussoirPair`. -/
@[simp, grind =] theorem inclinedVoussoirPair_compatMatrix_transpose_mulVec
    (X : Fin 1 × Fin 3 → ℝ) (j : Fin 2) (c : Fin 3) :
    ((compatMatrix (inclinedVoussoirPair μ muTilde Ry reinfs))ᵀ *ᵥ X) (j, c) = match j, c with
      | 0, 0 => -(3 / 5) * X (0, 0) + (4 / 5) * X (0, 1)
      | 0, 1 => -(4 / 5) * X (0, 0) - (3 / 5) * X (0, 1)
      | 0, 2 => 2 * X (0, 0) + (3 / 2) * X (0, 1) - X (0, 2)
      | 1, 0 => (3 / 5) * X (0, 0) - (4 / 5) * X (0, 1)
      | 1, 1 => (4 / 5) * X (0, 0) + (3 / 5) * X (0, 1)
      | 1, 2 => 2 * X (0, 0) + (3 / 2) * X (0, 1) + X (0, 2) := by
  have hdual : ((compatMatrix (inclinedVoussoirPair μ muTilde Ry reinfs))ᵀ *ᵥ X) (j, c) =
      X ⬝ᵥ (compatMatrix (inclinedVoussoirPair μ muTilde Ry reinfs) *ᵥ Pi.single (j, c) 1) := by
    simpa only [single_dotProduct, one_mul] using Matrix.dotProduct_transpose_mulVec
      (compatMatrix (inclinedVoussoirPair μ muTilde Ry reinfs)) (Pi.single (j, c) 1) X
  rw [hdual]
  simp only [dotProduct, Fintype.sum_prod_type, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Fin.sum_univ_three, inclinedVoussoirPair_compatMatrix_mulVec,
    Fin.isValue, Pi.single_apply, Prod.mk.injEq]
  (fin_cases j <;> fin_cases c <;> simp); all_goals ring

/-- Exact reinforcement opening `(C *ᵥ U) r` on `inclinedVoussoirPair`. -/
theorem inclinedVoussoirPair_reinfMatrix_mulVec (U : Fin 2 × Fin 3 → ℝ) (r : Fin nr) :
    (reinfMatrix (inclinedVoussoirPair μ muTilde Ry reinfs) *ᵥ U) r =
      (-4 / 5) * (U (1, 0) - U (0, 0)) + (3 / 5) * (U (1, 1) - U (0, 1)) +
        (3 / 2) * (U (1, 2) + U (0, 2)) +
        (reinfs r).side.sign * (5 / 2) * (U (1, 2) - U (0, 2)) := by
  rw [reinfMatrix_mulVec_eq_compat]
  simp only [inclinedVoussoirPair_reinforcements, Fin.eq_zero,
    inclinedVoussoirPair_interface_halfLength, inclinedVoussoirPair_compatMatrix_mulVec]

/-- Exact reinforcement force `(Cᵀ *ᵥ R) (j, c)` on `inclinedVoussoirPair`. -/
@[simp, grind =] theorem inclinedVoussoirPair_reinfMatrix_transpose_mulVec (R : Fin nr → ℝ)
    (j : Fin 2) (c : Fin 3) :
    ((reinfMatrix (inclinedVoussoirPair μ muTilde Ry reinfs))ᵀ *ᵥ R) (j, c) = match j, c with
      | 0, 0 => (4 / 5) * ∑ r : Fin nr, R r | 0, 1 => -(3 / 5) * ∑ r : Fin nr, R r
      | 0, 2 => (3 / 2) * ∑ r : Fin nr, R r - (5 / 2) * ∑ r : Fin nr, (reinfs r).side.sign * R r
      | 1, 0 => -(4 / 5) * ∑ r : Fin nr, R r | 1, 1 => (3 / 5) * ∑ r : Fin nr, R r
      | 1, 2 =>
          (3 / 2) * ∑ r : Fin nr, R r + (5 / 2) * ∑ r : Fin nr, (reinfs r).side.sign * R r := by
  rw [reinfMatrix_transpose_mulVec_eq, inclinedVoussoirPair_compatMatrix_transpose_mulVec]
  have hw0 : reinfWrench (inclinedVoussoirPair μ muTilde Ry reinfs) R (0, 0) = 0 := by
    simp [reinfWrench_def, Fin.eq_zero]
  have hw1 :
      reinfWrench (inclinedVoussoirPair μ muTilde Ry reinfs) R (0, 1) = ∑ r : Fin nr, R r := by
    simp [reinfWrench_def, Fin.eq_zero]
  have hw2 : reinfWrench (inclinedVoussoirPair μ muTilde Ry reinfs) R (0, 2) =
      (5 / 2) * ∑ r : Fin nr, (reinfs r).side.sign * R r := by
    simp only [reinfWrench_def, inclinedVoussoirPair_reinforcements,
      inclinedVoussoirPair_interface_halfLength, Fin.eq_zero, ↓reduceIte, Fin.isValue,
      contactBasisVec_two, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  fin_cases j <;> fin_cases c <;> simp [hw0, hw1, hw2]

/-- Exact Coulomb admissibility functionals `(Nᵀ *ᵥ X) (0, k)` on `inclinedVoussoirPair`. -/
theorem inclinedVoussoirPair_flowMatrix_transpose_mulVec (X : Fin 1 × Fin 3 → ℝ) (k : Fin 5) :
    ((flowMatrix (inclinedVoussoirPair μ muTilde Ry reinfs))ᵀ *ᵥ X) (0, k) = match k with
      | 0 => X (0, 1) | 1 => X (0, 0) + μ * X (0, 1) | 2 => -X (0, 0) + μ * X (0, 1)
      | 3 => (5 / 2) * X (0, 1) + X (0, 2) | 4 => (5 / 2) * X (0, 1) - X (0, 2) := by
  rw [flowMatrix_transpose_mulVec_apply, inclinedVoussoirPair_interface_halfLength,
    inclinedVoussoirPair_frictionCoeff, localFlowMatAt_transpose_mulVec]; fin_cases k <;> simp

/-- Exact dilatant flow action `(Ñ *ᵥ b) (0, c)` on `inclinedVoussoirPair`. -/
theorem inclinedVoussoirPair_dilatancyMatrix_mulVec (b : Fin 1 × Fin 5 → ℝ) (c : Fin 3) :
    (dilatancyMatrix (inclinedVoussoirPair μ muTilde Ry reinfs) *ᵥ b) (0, c) = match c with
      | 0 => b (0, 1) - b (0, 2)
      | 1 => b (0, 0) + muTilde * (b (0, 1) + b (0, 2)) + (5 / 2) * (b (0, 3) + b (0, 4))
      | 2 => b (0, 3) - b (0, 4) := by
  rw [dilatancyMatrix_mulVec_apply, inclinedVoussoirPair_interface_halfLength,
    inclinedVoussoirPair_dilatancyCoeff, localFlowMatAt_mulVec]; fin_cases c <;> simp

/-- Parametric combined sliding-rocking non-associative `IsUnilateralMCPSolution` on
`inclinedVoussoirPair` (`nr = 1`, `(0, .right)` reinforcement, `muTilde = 0 < μ = 1`, `0 < Ry`). -/
theorem inclinedVoussoirPair_unilateralMCPSolution (hRy : 0 < Ry) :
    let reinfs : Fin 1 → Reinforcement 1 := fun _ ↦ ⟨0, .right⟩
    let M := inclinedVoussoirPair 1 0 Ry reinfs
    let Fd : Fin 2 × Fin 3 → ℝ := fun jc ↦ if jc = (1, 1) then -2 * Ry else 0
    let Fl : Fin 2 × Fin 3 → ℝ := fun jc ↦ if jc = (1, 1) then -1 else 0
    let U : Fin 2 × Fin 3 → ℝ := fun jc ↦ match jc with
      | (1, 0) => -13 / 5 | (1, 1) => -9 / 5 | (1, 2) => 1 | _ => 0
    let b : Fin 1 × Fin 5 → ℝ := fun ik ↦ match ik.2 with | 2 => 1 | 3 => 1 | _ => 0
    let X : Fin 1 × Fin 3 → ℝ := fun ic ↦ match ic.2 with
      | 0 => -4 * Ry | 1 => -4 * Ry | 2 => 10 * Ry
    let V : Fin 3 → ℝ := fun c ↦ match c with | 0 => 0 | 1 => -5 * Ry | 2 => 25 * Ry
    let R : Fin 1 → ℝ := fun _ ↦ Ry
    IsUnilateralMCPSolution M Fd Fl 0 0 (3 * Ry) U b X V R ∧ 0 < (reinfMatrix M *ᵥ U) 0 := by
  intro reinfs M Fd Fl U b X V R
  rw [isUnilateralMCPSolution_iff, isMCPSolution_iff]
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, fun _ ↦ hRy.le⟩, ?_⟩
  · rw [isKinematicallyCompatible_iff]
    refine ⟨?_, ?_, fun ik ↦ ?_, fun r ↦ ?_⟩
    · ext ⟨i, c⟩
      rw [Fin.eq_zero i, Pi.sub_apply, Pi.sub_apply, Pi.zero_apply, sub_zero,
        inclinedVoussoirPair_compatMatrix_mulVec, inclinedVoussoirPair_dilatancyMatrix_mulVec]
      fin_cases c <;> simp [U, b] <;> norm_num
    · ext c
      rw [Pi.sub_apply, Pi.zero_apply, sub_zero, inclinedVoussoirPair_constraintMat_mulVec]
      fin_cases c <;> simp [U]
    · rcases ik with ⟨i, k⟩; fin_cases k <;> simp [b]
    · rw [Fin.eq_zero r, inclinedVoussoirPair_reinfMatrix_mulVec]; simp [reinfs, U]; norm_num
  · rw [isStaticallyAdmissible_iff]
    refine ⟨?_, fun ik ↦ ?_, fun _ ↦ by simp [M, R]⟩
    · ext ⟨j, c⟩
      rw [Pi.sub_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        inclinedVoussoirPair_compatMatrix_transpose_mulVec,
        inclinedVoussoirPair_constraintMat_transpose_mulVec,
        inclinedVoussoirPair_reinfMatrix_transpose_mulVec]
      fin_cases j <;> fin_cases c <;> simp [Fd, Fl, X, V, R, reinfs] <;> ring
    · rcases ik with ⟨i, k⟩
      rw [Fin.eq_zero i, inclinedVoussoirPair_flowMatrix_transpose_mulVec]
      fin_cases k <;> simp [X] <;> linarith
  · dsimp [M]
    simp only [dotProduct, Fintype.sum_prod_type, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Fin.sum_univ_five, Fin.isValue, b,
      inclinedVoussoirPair_flowMatrix_transpose_mulVec, X]
    ring
  · simp [M, R]
  · rw [inclinedVoussoirPair_reinfMatrix_mulVec]; simp [reinfs, U]; norm_num

/-- Concrete non-associative `IsUnilateralMCPSolution` witness on `inclinedVoussoirPair` with
`nr = 1`, `muTilde = 0 < μ = 1`, `Ry = 10 > 0`, and `rotMatrix ≠ 1`. -/
theorem exists_inclinedVoussoirPair_unilateralMCPSolution :
    let reinfs : Fin 1 → Reinforcement 1 := fun _ ↦ ⟨0, .right⟩
    let M := inclinedVoussoirPair 1 0 10 reinfs
    let Fd : Fin 2 × Fin 3 → ℝ := fun jc ↦ if jc = (1, 1) then -20 else 0
    let Fl : Fin 2 × Fin 3 → ℝ := fun jc ↦ if jc = (1, 1) then -1 else 0
    (0 : ℕ) < 1 ∧ 0 ≤ M.dilatancyCoeff ∧ M.dilatancyCoeff < M.frictionCoeff ∧
      0 < M.reinforcementYield ∧ (M.interfaces 0).rotMatrix ≠ 1 ∧
      ∃ lam U b X V R,
        IsUnilateralMCPSolution M Fd Fl 0 0 lam U b X V R ∧
          0 < (reinfMatrix M *ᵥ U) 0 := by
  intro reinfs M Fd Fl
  refine ⟨Nat.one_pos, by simp [M], by simp [M], by simp [M],
    inclinedVoussoirPair_interface_rotMatrix_ne_one 1 0 10 reinfs, ?_⟩
  obtain ⟨hmcp, hopen⟩ := inclinedVoussoirPair_unilateralMCPSolution (Ry := 10) (by norm_num)
  have hFd : (fun jc ↦ if jc = (1, 1) then -(2 : ℝ) * 10 else 0) = Fd := by
    ext jc; dsimp [Fd]; split_ifs <;> norm_num
  rw [hFd, show (3 : ℝ) * 10 = 30 from by norm_num] at hmcp
  exact ⟨30, _, _, _, _, _, hmcp, hopen⟩

end InclinedVoussoirPair

end Papers.arxiv_2509_02559

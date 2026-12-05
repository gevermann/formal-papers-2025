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

public import Papers.arxiv_2509_02559.Matrices

/-!
# Nondegenerate Two-Block Polygonal Wall Assembly

This module constructs and verifies (under standard Lean axioms) a parametric family of
nondegenerate two-block masonry wall assemblies used to establish non-vacuity and sharpness
results for the limit-analysis formulation of Fraddosio, Lasorella, Piccioni, and Sacco
(*Limit Analysis Approach for Optimal Reinforcement Design of Masonry Structures: the Weak
Reinforcement Concept*, `arXiv:2509.02559`):

* **Parametric wall assembly**: `Papers.arxiv_2509_02559.twoBlockWall`, consisting of a fixed
  bottom block `[0, 2] × [0, 1]` and an upper block `[0, 2] × [1, 1 + h]` (`0 < h`) joined along
  the horizontal interface `y = 1, x ∈ [0, 2]` with half-length `1` and arbitrary extremity
  reinforcements `reinfs : Fin nr → Reinforcement 1`.
* **Exact geometric and operator evaluations**: `Papers.arxiv_2509_02559.twoBlockWall_blocks`,
  `Papers.arxiv_2509_02559.twoBlockWall_interfaces`,
  `Papers.arxiv_2509_02559.twoBlockWall_constraintMat`,
  `Papers.arxiv_2509_02559.twoBlockWall_compatMatrix_mulVec`,
  `Papers.arxiv_2509_02559.twoBlockWall_compatMatrix_transpose_mulVec`,
  `Papers.arxiv_2509_02559.twoBlockWall_reinfMatrix_mulVec`,
  `Papers.arxiv_2509_02559.twoBlockWall_reinfMatrix_transpose_mulVec`,
  `Papers.arxiv_2509_02559.twoBlockWall_flowMatrix_transpose_mulVec`,
  `Papers.arxiv_2509_02559.twoBlockWall_dilatancyMatrix_mulVec`, and
  `Papers.arxiv_2509_02559.twoBlockWall_reinfPullVec`.

## Main declarations

* `Papers.arxiv_2509_02559.twoBlockWall`, `Papers.arxiv_2509_02559.twoBlockWall_def`.
* `Papers.arxiv_2509_02559.twoBlockWall_blocks`,
  `Papers.arxiv_2509_02559.twoBlockWall_interfaces`,
  `Papers.arxiv_2509_02559.twoBlockWall_constraintMat`,
  `Papers.arxiv_2509_02559.twoBlockWall_frictionCoeff`,
  `Papers.arxiv_2509_02559.twoBlockWall_dilatancyCoeff`,
  `Papers.arxiv_2509_02559.twoBlockWall_reinforcementYield`,
  `Papers.arxiv_2509_02559.twoBlockWall_reinforcements`.
* `Papers.arxiv_2509_02559.twoBlockWall_blocks_zero_area`,
  `Papers.arxiv_2509_02559.twoBlockWall_blocks_one_area`,
  `Papers.arxiv_2509_02559.twoBlockWall_blocks_zero_centroid`,
  `Papers.arxiv_2509_02559.twoBlockWall_blocks_one_centroid`.
* `Papers.arxiv_2509_02559.twoBlockWall_constraintMat_mulVec`,
  `Papers.arxiv_2509_02559.twoBlockWall_constraintMat_transpose_mulVec`.
* `Papers.arxiv_2509_02559.twoBlockWall_interface_length`,
  `Papers.arxiv_2509_02559.twoBlockWall_interface_halfLength`,
  `Papers.arxiv_2509_02559.twoBlockWall_interface_midpoint`,
  `Papers.arxiv_2509_02559.twoBlockWall_interface_tangent`,
  `Papers.arxiv_2509_02559.twoBlockWall_interface_normal`,
  `Papers.arxiv_2509_02559.twoBlockWall_interface_rotMatrix`.
* `Papers.arxiv_2509_02559.twoBlockWall_compatMatrix_mulVec`,
  `Papers.arxiv_2509_02559.twoBlockWall_compatMatrix_transpose_mulVec`,
  `Papers.arxiv_2509_02559.twoBlockWall_reinfMatrix_mulVec`,
  `Papers.arxiv_2509_02559.twoBlockWall_reinfWrench`,
  `Papers.arxiv_2509_02559.twoBlockWall_reinfMatrix_transpose_mulVec`,
  `Papers.arxiv_2509_02559.twoBlockWall_flowMatrix_transpose_mulVec`,
  `Papers.arxiv_2509_02559.twoBlockWall_dilatancyMatrix_mulVec`,
  `Papers.arxiv_2509_02559.twoBlockWall_reinfPullVec`.

## Source correspondence

* `paper_05.tex` (`arXiv:2509.02559`), Sections 2–6:
  Parametric two-block rectangular masonry wall realizing non-vacuous geometric, kinematic,
  and static admissibility hypotheses across all numerical and analytical examples.

## Formalization notes

None for the two-block assembly construction and its closed-form matrix evaluations.
-/

public section

namespace Papers.arxiv_2509_02559

open EuclideanGeometry Matrix
open scoped EuclideanGeometry Matrix

/-! ### Nondegenerate Two-Block Polygonal Wall Witness -/

section TwoBlockWall

/-- Nondegenerate two-block polygonal wall: bottom block `[0, 2] × [0, 1]` fully fixed by
`constraintMat`, top block `[0, 2] × [1, 1 + h]` (`0 < h`), joined across horizontal interface
`y = 1, x ∈ [0, 2]` with half-length `1`. -/
noncomputable def twoBlockWall (h : ℝ) (hh : 0 < h) (μ muTilde Ry : ℝ) {nr : ℕ}
    (reinfs : Fin nr → Reinforcement 1) : MasonryAssembly 2 1 nr 3 where
  blocks := ![MasonryBlock.rect 0 2 0 1 (by norm_num) (by norm_num),
    MasonryBlock.rect 0 2 1 (1 + h) (by norm_num) (by linarith)]
  interfaces := fun _ ↦
    { minusBlock := 0, plusBlock := 1, blocks_ne := by decide, p1 := !₂[0, 1], p2 := !₂[2, 1]
      p1_ne_p2 := fun heq ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq; norm_num at h0 }
  reinforcements := reinfs
  constraintMat := Matrix.of fun c jc ↦ if jc.1 = 0 ∧ jc.2 = c then 1 else 0
  frictionCoeff := μ; dilatancyCoeff := muTilde; reinforcementYield := Ry

variable (h : ℝ) (hh : 0 < h) (μ muTilde Ry : ℝ) {nr : ℕ} (reinfs : Fin nr → Reinforcement 1)

/-- Definitional expansion of `twoBlockWall`. -/
theorem twoBlockWall_def :
    twoBlockWall h hh μ muTilde Ry reinfs =
      { blocks := ![MasonryBlock.rect 0 2 0 1 (by norm_num) (by norm_num),
          MasonryBlock.rect 0 2 1 (1 + h) (by norm_num) (by linarith)]
        interfaces := fun _ ↦
          { minusBlock := 0, plusBlock := 1, blocks_ne := by decide
            p1 := !₂[0, 1], p2 := !₂[2, 1]
            p1_ne_p2 := fun heq ↦ by
              have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq; norm_num at h0 }
        reinforcements := reinfs
        constraintMat := Matrix.of fun c jc ↦ if jc.1 = 0 ∧ jc.2 = c then 1 else 0
        frictionCoeff := μ, dilatancyCoeff := muTilde, reinforcementYield := Ry } := by rfl

@[grind =] theorem twoBlockWall_blocks :
    (twoBlockWall h hh μ muTilde Ry reinfs).blocks =
      ![MasonryBlock.rect 0 2 0 1 (by norm_num) (by norm_num),
        MasonryBlock.rect 0 2 1 (1 + h) (by norm_num) (by linarith)] := by rfl

@[grind =] theorem twoBlockWall_interfaces :
    (twoBlockWall h hh μ muTilde Ry reinfs).interfaces = fun _ ↦
      { minusBlock := 0, plusBlock := 1, blocks_ne := by decide
        p1 := !₂[0, 1], p2 := !₂[2, 1]
        p1_ne_p2 := fun heq ↦ by
          have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq; norm_num at h0 } := by
  rfl

@[grind =] theorem twoBlockWall_constraintMat :
    (twoBlockWall h hh μ muTilde Ry reinfs).constraintMat =
      Matrix.of fun c jc ↦ if jc.1 = 0 ∧ jc.2 = c then 1 else 0 := by rfl

@[simp, grind =] theorem twoBlockWall_frictionCoeff :
    (twoBlockWall h hh μ muTilde Ry reinfs).frictionCoeff = μ := by rfl
@[simp, grind =] theorem twoBlockWall_dilatancyCoeff :
    (twoBlockWall h hh μ muTilde Ry reinfs).dilatancyCoeff = muTilde := by rfl
@[simp, grind =] theorem twoBlockWall_reinforcementYield :
    (twoBlockWall h hh μ muTilde Ry reinfs).reinforcementYield = Ry := by rfl
@[simp, grind =] theorem twoBlockWall_reinforcements :
    (twoBlockWall h hh μ muTilde Ry reinfs).reinforcements = reinfs := by rfl

@[simp, grind =] theorem twoBlockWall_blocks_zero_area :
    ((twoBlockWall h hh μ muTilde Ry reinfs).blocks 0).area = 2 := by
  dsimp [twoBlockWall]; rw [MasonryBlock.rect_area]; norm_num
@[simp, grind =] theorem twoBlockWall_blocks_one_area :
    ((twoBlockWall h hh μ muTilde Ry reinfs).blocks 1).area = 2 * h := by
  dsimp [twoBlockWall]; rw [MasonryBlock.rect_area]; ring
@[simp, grind =] theorem twoBlockWall_blocks_zero_centroid :
    ((twoBlockWall h hh μ muTilde Ry reinfs).blocks 0).centroid = !₂[1, 1 / 2] := by
  dsimp [twoBlockWall]; rw [MasonryBlock.rect_centroid]; norm_num
@[simp, grind =] theorem twoBlockWall_blocks_one_centroid :
    ((twoBlockWall h hh μ muTilde Ry reinfs).blocks 1).centroid = !₂[1, 1 + h / 2] := by
  dsimp [twoBlockWall]; rw [MasonryBlock.rect_centroid]; ext i; fin_cases i <;> simp; ring

/-- Closed-form constraint evaluation `(D *ᵥ U) c = U (0, c)` for `twoBlockWall`. -/
@[simp, grind =] theorem twoBlockWall_constraintMat_mulVec (U : Fin 2 × Fin 3 → ℝ) (c : Fin 3) :
    ((twoBlockWall h hh μ muTilde Ry reinfs).constraintMat *ᵥ U) c = U (0, c) := by
  classical
  change ∑ jc : Fin 2 × Fin 3, (if jc.1 = 0 ∧ jc.2 = c then (1 : ℝ) else 0) * U jc = U (0, c)
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.isValue, one_ne_zero, false_and, ↓reduceIte, zero_mul,
    Finset.sum_const_zero, add_zero, true_and, ite_mul, one_mul, Finset.sum_ite_eq',
    Finset.mem_univ]

/-- Closed-form constraint transpose evaluation `(Dᵀ *ᵥ V) (j, c)` for `twoBlockWall`. -/
@[simp, grind =] theorem twoBlockWall_constraintMat_transpose_mulVec (V : Fin 3 → ℝ)
    (j : Fin 2) (c : Fin 3) :
    ((twoBlockWall h hh μ muTilde Ry reinfs).constraintMatᵀ *ᵥ V) (j, c) =
      if j = 0 then V c else 0 := by
  classical
  dsimp [twoBlockWall]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  by_cases hj : j = 0 <;> simp [hj]

@[simp, grind =] theorem twoBlockWall_interface_length :
    ((twoBlockWall h hh μ muTilde Ry reinfs).interfaces 0).length = 2 := by
  rw [MasonryInterface.length_def, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  have h4 : (dist (((twoBlockWall h hh μ muTilde Ry reinfs).interfaces 0).p1 0)
        (((twoBlockWall h hh μ muTilde Ry reinfs).interfaces 0).p2 0) ^ 2 +
      dist (((twoBlockWall h hh μ muTilde Ry reinfs).interfaces 0).p1 1)
        (((twoBlockWall h hh μ muTilde Ry reinfs).interfaces 0).p2 1) ^ 2) = 2 ^ 2 := by
    dsimp [twoBlockWall]; norm_num
  rw [h4, Real.sqrt_sq (by norm_num)]

@[simp, grind =] theorem twoBlockWall_interface_halfLength :
    ((twoBlockWall h hh μ muTilde Ry reinfs).interfaces 0).halfLength = 1 := by
  rw [MasonryInterface.halfLength_def, twoBlockWall_interface_length]; norm_num
@[simp, grind =] theorem twoBlockWall_interface_midpoint :
    ((twoBlockWall h hh μ muTilde Ry reinfs).interfaces 0).midpoint = !₂[1, 1] := by
  ext c; fin_cases c <;> simp [twoBlockWall]
@[simp, grind =] theorem twoBlockWall_interface_tangent :
    ((twoBlockWall h hh μ muTilde Ry reinfs).interfaces 0).tangent = !₂[1, 0] := by
  ext c; rw [MasonryInterface.tangent_apply, twoBlockWall_interface_length]
  fin_cases c <;> dsimp [twoBlockWall] <;> norm_num
@[simp, grind =] theorem twoBlockWall_interface_normal :
    ((twoBlockWall h hh μ muTilde Ry reinfs).interfaces 0).normal = !₂[0, 1] := by
  ext c; rw [MasonryInterface.normal_def]
  fin_cases c <;> simp only [twoBlockWall_interface_tangent, Fin.isValue, Fin.zero_eta,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_zero, Fin.mk_one]
@[simp, grind =] theorem twoBlockWall_interface_rotMatrix :
    ((twoBlockWall h hh μ muTilde Ry reinfs).interfaces 0).rotMatrix = 1 := by
  ext r c
  rw [MasonryInterface.rotMatrix_def, twoBlockWall_interface_tangent,
    twoBlockWall_interface_normal, Matrix.one_apply]
  fin_cases r <;> fin_cases c <;> simp

/-- Exact block-1 relative displacement `(B *ᵥ U) (0, c)` on `twoBlockWall`. -/
theorem twoBlockWall_compatMatrix_mulVec (U : Fin 2 × Fin 3 → ℝ) (c : Fin 3) :
    (compatMatrix (twoBlockWall h hh μ muTilde Ry reinfs) *ᵥ U) (0, c) =
      match c with
      | 0 => (U (1, 0) - U (0, 0)) + (h / 2) * U (1, 2) + (1 / 2) * U (0, 2)
      | 1 => U (1, 1) - U (0, 1) | 2 => U (1, 2) - U (0, 2) := by
  rw [compatMatrix_mulVec_apply, twoBlockWall_interface_rotMatrix, Matrix.one_mulVec,
    Pi.sub_apply, rigidPointMap_mulVec, rigidPointMap_mulVec]
  have hb0 := twoBlockWall_blocks_zero_centroid h hh μ muTilde Ry reinfs
  have hb1 := twoBlockWall_blocks_one_centroid h hh μ muTilde Ry reinfs
  have hmid := twoBlockWall_interface_midpoint h hh μ muTilde Ry reinfs
  dsimp [twoBlockWall] at hb0 hb1 hmid ⊢
  fin_cases c <;> simp [hb0, hb1, hmid]; ring

/-- Exact transpose equilibrium contribution `(Bᵀ *ᵥ X)` on `twoBlockWall`. -/
@[simp, grind =] theorem twoBlockWall_compatMatrix_transpose_mulVec (X : Fin 1 × Fin 3 → ℝ)
    (j : Fin 2) (c : Fin 3) :
    ((compatMatrix (twoBlockWall h hh μ muTilde Ry reinfs))ᵀ *ᵥ X) (j, c) =
      match j, c with
      | 0, 0 => -X (0, 0) | 0, 1 => -X (0, 1) | 0, 2 => (1 / 2) * X (0, 0) - X (0, 2)
      | 1, 0 => X (0, 0) | 1, 1 => X (0, 1) | 1, 2 => (h / 2) * X (0, 0) + X (0, 2) := by
  have hdual : ((compatMatrix (twoBlockWall h hh μ muTilde Ry reinfs))ᵀ *ᵥ X) (j, c) =
      X ⬝ᵥ (compatMatrix (twoBlockWall h hh μ muTilde Ry reinfs) *ᵥ Pi.single (j, c) 1) := by
    simpa only [single_dotProduct, one_mul] using Matrix.dotProduct_transpose_mulVec
      (compatMatrix (twoBlockWall h hh μ muTilde Ry reinfs)) (Pi.single (j, c) 1) X
  rw [hdual]
  simp only [dotProduct, Fintype.sum_prod_type, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Fin.sum_univ_three, twoBlockWall_compatMatrix_mulVec, Fin.isValue,
    Pi.single_apply, Prod.mk.injEq]
  fin_cases j <;> fin_cases c <;> norm_num <;> ring

/-- Exact reinforcement opening `(C *ᵥ U) r` on `twoBlockWall`. -/
theorem twoBlockWall_reinfMatrix_mulVec (U : Fin 2 × Fin 3 → ℝ) (r : Fin nr) :
    (reinfMatrix (twoBlockWall h hh μ muTilde Ry reinfs) *ᵥ U) r =
      (U (1, 1) - U (0, 1)) + (reinfs r).side.sign * (U (1, 2) - U (0, 2)) := by
  rw [reinfMatrix_mulVec_eq_compat]
  simp only [twoBlockWall_reinforcements, Fin.eq_zero, twoBlockWall_compatMatrix_mulVec,
    twoBlockWall_interface_halfLength, mul_one]

/-- Exact reinforcement wrench `reinfWrench (twoBlockWall ...) R (0, c)`. -/
theorem twoBlockWall_reinfWrench (R : Fin nr → ℝ) (c : Fin 3) :
    reinfWrench (twoBlockWall h hh μ muTilde Ry reinfs) R (0, c) =
      match c with
      | 0 => 0 | 1 => ∑ r : Fin nr, R r | 2 => ∑ r : Fin nr, (reinfs r).side.sign * R r := by
  fin_cases c
  · simp [reinfWrench_def, Fin.eq_zero]
  · simp [reinfWrench_def, Fin.eq_zero]
  · simp only [reinfWrench_def, twoBlockWall_interface_halfLength, twoBlockWall_reinforcements,
      Fin.eq_zero, ↓reduceIte, Fin.isValue, Fin.reduceFinMk, contactBasisVec_two, mul_one]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- Exact reinforcement force `(Cᵀ *ᵥ R)` on `twoBlockWall`. -/
@[simp, grind =] theorem twoBlockWall_reinfMatrix_transpose_mulVec (R : Fin nr → ℝ)
    (j : Fin 2) (c : Fin 3) :
    ((reinfMatrix (twoBlockWall h hh μ muTilde Ry reinfs))ᵀ *ᵥ R) (j, c) =
      match j, c with
      | 0, 0 => 0 | 0, 1 => -∑ r : Fin nr, R r
      | 0, 2 => -∑ r : Fin nr, (reinfs r).side.sign * R r
      | 1, 0 => 0 | 1, 1 => ∑ r : Fin nr, R r
      | 1, 2 => ∑ r : Fin nr, (reinfs r).side.sign * R r := by
  rw [reinfMatrix_transpose_mulVec_eq, twoBlockWall_compatMatrix_transpose_mulVec]
  simp only [twoBlockWall_reinfWrench]; fin_cases j <;> fin_cases c <;> simp

/-- Exact Coulomb admissibility functionals `(Nᵀ *ᵥ X) (0, k)` on `twoBlockWall`. -/
theorem twoBlockWall_flowMatrix_transpose_mulVec (X : Fin 1 × Fin 3 → ℝ) (k : Fin 5) :
    ((flowMatrix (twoBlockWall h hh μ muTilde Ry reinfs))ᵀ *ᵥ X) (0, k) =
      match k with
      | 0 => X (0, 1) | 1 => X (0, 0) + μ * X (0, 1) | 2 => -X (0, 0) + μ * X (0, 1)
      | 3 => X (0, 1) + X (0, 2) | 4 => X (0, 1) - X (0, 2) := by
  rw [flowMatrix_transpose_mulVec_apply, twoBlockWall_interface_halfLength,
    twoBlockWall_frictionCoeff, localFlowMatAt_transpose_mulVec]; fin_cases k <;> simp

/-- Exact dilatant flow action `(Ñ *ᵥ b) (0, c)` on `twoBlockWall`. -/
theorem twoBlockWall_dilatancyMatrix_mulVec (b : Fin 1 × Fin 5 → ℝ) (c : Fin 3) :
    (dilatancyMatrix (twoBlockWall h hh μ muTilde Ry reinfs) *ᵥ b) (0, c) =
      match c with
      | 0 => b (0, 1) - b (0, 2)
      | 1 => b (0, 0) + muTilde * (b (0, 1) + b (0, 2)) + (b (0, 3) + b (0, 4))
      | 2 => b (0, 3) - b (0, 4) := by
  rw [dilatancyMatrix_mulVec_apply, twoBlockWall_interface_halfLength,
    twoBlockWall_dilatancyCoeff, localFlowMatAt_mulVec]; fin_cases c <;> simp

/-- Exact unit reinforcement pull vector `reinfPullVec (twoBlockWall ...)` on block centroids. -/
theorem twoBlockWall_reinfPullVec (j : Fin 2) (c : Fin 3) :
    reinfPullVec (twoBlockWall h hh μ muTilde Ry reinfs) (j, c) =
      match j, c with
      | 0, 0 => 0 | 0, 1 => -(nr : ℝ) | 0, 2 => -∑ r : Fin nr, (reinfs r).side.sign
      | 1, 0 => 0 | 1, 1 => (nr : ℝ) | 1, 2 => ∑ r : Fin nr, (reinfs r).side.sign := by
  rw [reinfPullVec_def, twoBlockWall_reinfMatrix_transpose_mulVec]
  fin_cases j <;> fin_cases c <;> simp

end TwoBlockWall

end Papers.arxiv_2509_02559

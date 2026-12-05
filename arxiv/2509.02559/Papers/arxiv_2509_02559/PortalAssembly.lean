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
# Parametric 3-Block 2-Interface Masonry Portal Frame

This module constructs and verifies (under standard Lean axioms) a parametric three-block,
two-interface reinforced masonry portal frame assembly instantiating
`Papers.arxiv_2509_02559.MasonryBlock`, `Papers.arxiv_2509_02559.MasonryInterface`, and
`Papers.arxiv_2509_02559.MasonryAssembly` (the inclined voussoir benchmark
`Papers.arxiv_2509_02559.inclinedVoussoirPair` is separated into `InclinedVoussoir.lean`):

* **Parametric portal frame (`Papers.arxiv_2509_02559.portalFrame`)**: fixed piers (`0`, `1`)
  supporting a rectangular lintel (`2`) across unit-length horizontal joints (`0`, `1`), with
  closed-form geometric and matrix APIs, exact static admissibility and unilateral `SLA1`
  load-capacity equivalences, `IsUnilateralSLA1Optimal` attainment, and a non-associative
  dilatant sliding `IsUnilateralMCPSolution` witness (`0 < nr`, `0 ≤ muTilde < μ`, `0 < Ry`).

## Main declarations

* `Papers.arxiv_2509_02559.portalFrame`, `Papers.arxiv_2509_02559.portalFrame_def`.
* `Papers.arxiv_2509_02559.portalFrame_blocks`,
  `Papers.arxiv_2509_02559.portalFrame_interfaces`,
  `Papers.arxiv_2509_02559.portalFrame_constraintMat`,
  `Papers.arxiv_2509_02559.portalFrame_frictionCoeff`,
  `Papers.arxiv_2509_02559.portalFrame_dilatancyCoeff`,
  `Papers.arxiv_2509_02559.portalFrame_reinforcementYield`,
  `Papers.arxiv_2509_02559.portalFrame_reinforcements`.
* `Papers.arxiv_2509_02559.portalFrame_blocks_0_area`,
  `Papers.arxiv_2509_02559.portalFrame_blocks_1_area`,
  `Papers.arxiv_2509_02559.portalFrame_blocks_2_area`,
  `Papers.arxiv_2509_02559.portalFrame_blocks_0_centroid`,
  `Papers.arxiv_2509_02559.portalFrame_blocks_1_centroid`,
  `Papers.arxiv_2509_02559.portalFrame_blocks_2_centroid`.
* `Papers.arxiv_2509_02559.portalFrame_interface_0_length`,
  `Papers.arxiv_2509_02559.portalFrame_interface_1_length`,
  `Papers.arxiv_2509_02559.portalFrame_interface_0_halfLength`,
  `Papers.arxiv_2509_02559.portalFrame_interface_1_halfLength`,
  `Papers.arxiv_2509_02559.portalFrame_interface_0_midpoint`,
  `Papers.arxiv_2509_02559.portalFrame_interface_1_midpoint`,
  `Papers.arxiv_2509_02559.portalFrame_interface_0_tangent`,
  `Papers.arxiv_2509_02559.portalFrame_interface_1_tangent`,
  `Papers.arxiv_2509_02559.portalFrame_interface_0_normal`,
  `Papers.arxiv_2509_02559.portalFrame_interface_1_normal`,
  `Papers.arxiv_2509_02559.portalFrame_interface_0_rotMatrix`,
  `Papers.arxiv_2509_02559.portalFrame_interface_1_rotMatrix`.
* `Papers.arxiv_2509_02559.portalFrame_constraintMat_mulVec`,
  `Papers.arxiv_2509_02559.portalFrame_constraintMat_transpose_mulVec`,
  `Papers.arxiv_2509_02559.portalFrame_compatMatrix_mulVec`,
  `Papers.arxiv_2509_02559.portalFrame_compatMatrix_transpose_mulVec`,
  `Papers.arxiv_2509_02559.portalFrame_reinfMatrix_mulVec`,
  `Papers.arxiv_2509_02559.portalFrame_reinfMatrix_transpose_mulVec`,
  `Papers.arxiv_2509_02559.portalFrame_reinfPullVec`,
  `Papers.arxiv_2509_02559.portalFrame_flowMatrix_transpose_mulVec`,
  `Papers.arxiv_2509_02559.portalFrame_dilatancyMatrix_mulVec`,
  `Papers.arxiv_2509_02559.portalFrame_exactReinfAdmissibilityOffset`.
* `Papers.arxiv_2509_02559.portalFrame_exists_isStaticallyAdmissible_iff`,
  `Papers.arxiv_2509_02559.portalFrame_unilateralSLA1_lintelLoad_iff`,
  `Papers.arxiv_2509_02559.portalFrame_horizontal_collapse_load_iff`,
  `Papers.arxiv_2509_02559.portalFrame_unilateralSLA1Optimal_leftOuter`,
  `Papers.arxiv_2509_02559.portalFrame_sliding_unilateralMCPSolution`,
  `Papers.arxiv_2509_02559.exists_portalFrame_unilateralMCPSolution`.

## Source correspondence

* `paper_05.tex` (`arXiv:2509.02559`), Sections 2–4 and 7.1:
  `\label{eq:Bi}`, `\label{eq:MCPkin}`–`\label{eq:MCPcomp}`, `\label{eq:stat1}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_02559

open EuclideanGeometry Matrix
open scoped EuclideanGeometry Matrix

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

/-! ### Parametric 3-Block 2-Interface Masonry Portal Frame -/

section PortalFrame

/-- Parametric 3-block, 2-interface masonry portal frame: left pier `[0, 1] × [0, h]` (`0`),
right pier `[L + 1, L + 2] × [0, h]` (`1`), and lintel `[0, L + 2] × [h, h + t]` (`2`), joined
across unit-length horizontal joints at `y = h` with both pier centroids clamped. -/
noncomputable def portalFrame (h L t : ℝ) (hh : 0 < h) (hL : 0 < L) (ht : 0 < t)
    (μ muTilde Ry : ℝ) {nr : ℕ} (reinfs : Fin nr → Reinforcement 2) :
    MasonryAssembly 3 2 nr 6 where
  blocks := ![MasonryBlock.rect 0 1 0 h (by norm_num) hh,
    MasonryBlock.rect (L + 1) (L + 2) 0 h (by linarith) hh,
    MasonryBlock.rect 0 (L + 2) h (h + t) (by linarith) (by linarith)]
  interfaces := ![
    { minusBlock := 0, plusBlock := 2, blocks_ne := by decide, p1 := !₂[0, h], p2 := !₂[1, h]
      p1_ne_p2 := fun heq ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq; norm_num at h0 },
    { minusBlock := 1, plusBlock := 2, blocks_ne := by decide
      p1 := !₂[L + 1, h], p2 := !₂[L + 2, h], p1_ne_p2 := fun heq ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq; simp at h0 }]
  reinforcements := reinfs
  constraintMat := Matrix.of fun c jc ↦ if jc.1.val * 3 + jc.2.val = c.val then 1 else 0
  frictionCoeff := μ; dilatancyCoeff := muTilde; reinforcementYield := Ry

variable (h L t : ℝ) (hh : 0 < h) (hL : 0 < L) (ht : 0 < t)
  (μ muTilde Ry : ℝ) {nr : ℕ} (reinfs : Fin nr → Reinforcement 2)

/-- Definitional expansion of `portalFrame`. -/
theorem portalFrame_def :
    portalFrame h L t hh hL ht μ muTilde Ry reinfs =
      { blocks := ![MasonryBlock.rect 0 1 0 h (by norm_num) hh,
          MasonryBlock.rect (L + 1) (L + 2) 0 h (by linarith) hh,
          MasonryBlock.rect 0 (L + 2) h (h + t) (by linarith) (by linarith)]
        interfaces := ![
          { minusBlock := 0, plusBlock := 2, blocks_ne := by decide, p1 := !₂[0, h], p2 := !₂[1, h]
            p1_ne_p2 := fun heq ↦ by
              have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq; norm_num at h0 },
          { minusBlock := 1, plusBlock := 2, blocks_ne := by decide
            p1 := !₂[L + 1, h], p2 := !₂[L + 2, h], p1_ne_p2 := fun heq ↦ by
              have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq; simp at h0 }]
        reinforcements := reinfs
        constraintMat := Matrix.of fun c jc ↦ if jc.1.val * 3 + jc.2.val = c.val then 1 else 0
        frictionCoeff := μ, dilatancyCoeff := muTilde, reinforcementYield := Ry } := by rfl

@[grind =] theorem portalFrame_blocks :
    (portalFrame h L t hh hL ht μ muTilde Ry reinfs).blocks =
      ![MasonryBlock.rect 0 1 0 h (by norm_num) hh,
        MasonryBlock.rect (L + 1) (L + 2) 0 h (by linarith) hh,
        MasonryBlock.rect 0 (L + 2) h (h + t) (by linarith) (by linarith)] := by rfl

@[grind =] theorem portalFrame_interfaces :
    (portalFrame h L t hh hL ht μ muTilde Ry reinfs).interfaces = ![
      { minusBlock := 0, plusBlock := 2, blocks_ne := by decide, p1 := !₂[0, h], p2 := !₂[1, h]
        p1_ne_p2 := fun heq ↦ by
          have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq; norm_num at h0 },
      { minusBlock := 1, plusBlock := 2, blocks_ne := by decide
        p1 := !₂[L + 1, h], p2 := !₂[L + 2, h], p1_ne_p2 := fun heq ↦ by
          have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq; simp at h0 }] := by
  rfl

@[grind =] theorem portalFrame_constraintMat :
    (portalFrame h L t hh hL ht μ muTilde Ry reinfs).constraintMat =
      Matrix.of fun c jc ↦ if jc.1.val * 3 + jc.2.val = c.val then 1 else 0 := by rfl

@[simp, grind =] theorem portalFrame_frictionCoeff :
    (portalFrame h L t hh hL ht μ muTilde Ry reinfs).frictionCoeff = μ := by rfl
@[simp, grind =] theorem portalFrame_dilatancyCoeff :
    (portalFrame h L t hh hL ht μ muTilde Ry reinfs).dilatancyCoeff = muTilde := by rfl
@[simp, grind =] theorem portalFrame_reinforcementYield :
    (portalFrame h L t hh hL ht μ muTilde Ry reinfs).reinforcementYield = Ry := by rfl
@[simp, grind =] theorem portalFrame_reinforcements :
    (portalFrame h L t hh hL ht μ muTilde Ry reinfs).reinforcements = reinfs := by rfl
@[simp, grind =] theorem portalFrame_blocks_0_area :
    ((portalFrame h L t hh hL ht μ muTilde Ry reinfs).blocks 0).area = h := by
  dsimp [portalFrame]; rw [MasonryBlock.rect_area]; ring
@[simp, grind =] theorem portalFrame_blocks_1_area :
    ((portalFrame h L t hh hL ht μ muTilde Ry reinfs).blocks 1).area = h := by
  dsimp [portalFrame]; rw [MasonryBlock.rect_area]; ring
@[simp, grind =] theorem portalFrame_blocks_2_area :
    ((portalFrame h L t hh hL ht μ muTilde Ry reinfs).blocks 2).area = (L + 2) * t := by
  dsimp [portalFrame]; rw [MasonryBlock.rect_area]; ring
@[simp, grind =] theorem portalFrame_blocks_0_centroid :
    ((portalFrame h L t hh hL ht μ muTilde Ry reinfs).blocks 0).centroid = !₂[1 / 2, h / 2] := by
  dsimp [portalFrame]; rw [MasonryBlock.rect_centroid]; ext i; fin_cases i <;> simp
@[simp, grind =] theorem portalFrame_blocks_1_centroid :
    ((portalFrame h L t hh hL ht μ muTilde Ry reinfs).blocks 1).centroid =
      !₂[L + 3 / 2, h / 2] := by
  dsimp [portalFrame]; rw [MasonryBlock.rect_centroid]; ext i; fin_cases i <;> simp; ring
@[simp, grind =] theorem portalFrame_blocks_2_centroid :
    ((portalFrame h L t hh hL ht μ muTilde Ry reinfs).blocks 2).centroid =
      !₂[(L + 2) / 2, h + t / 2] := by
  dsimp [portalFrame]; rw [MasonryBlock.rect_centroid]; ext i; fin_cases i <;> simp; ring

private lemma portalFrame_length_one (i : Fin 2) :
    ((portalFrame h L t hh hL ht μ muTilde Ry reinfs).interfaces i).length = 1 := by
  rw [MasonryInterface.length_def, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  have h1 : dist (((portalFrame h L t hh hL ht μ muTilde Ry reinfs).interfaces i).p1 0)
        (((portalFrame h L t hh hL ht μ muTilde Ry reinfs).interfaces i).p2 0) ^ 2 +
      dist (((portalFrame h L t hh hL ht μ muTilde Ry reinfs).interfaces i).p1 1)
        (((portalFrame h L t hh hL ht μ muTilde Ry reinfs).interfaces i).p2 1) ^ 2 = 1 ^ 2 := by
    fin_cases i <;> dsimp [portalFrame] <;> simp [Real.dist_eq]; norm_num
  rw [h1, Real.sqrt_sq (by norm_num)]

@[simp, grind =] theorem portalFrame_interface_0_length :
    ((portalFrame h L t hh hL ht μ muTilde Ry reinfs).interfaces 0).length = 1 :=
  portalFrame_length_one h L t hh hL ht μ muTilde Ry reinfs 0
@[simp, grind =] theorem portalFrame_interface_1_length :
    ((portalFrame h L t hh hL ht μ muTilde Ry reinfs).interfaces 1).length = 1 :=
  portalFrame_length_one h L t hh hL ht μ muTilde Ry reinfs 1
@[simp, grind =] theorem portalFrame_interface_0_halfLength :
    ((portalFrame h L t hh hL ht μ muTilde Ry reinfs).interfaces 0).halfLength = 1 / 2 := by
  rw [MasonryInterface.halfLength_def, portalFrame_interface_0_length]
@[simp, grind =] theorem portalFrame_interface_1_halfLength :
    ((portalFrame h L t hh hL ht μ muTilde Ry reinfs).interfaces 1).halfLength = 1 / 2 := by
  rw [MasonryInterface.halfLength_def, portalFrame_interface_1_length]
private lemma portalFrame_interface_halfLength (i : Fin 2) :
    ((portalFrame h L t hh hL ht μ muTilde Ry reinfs).interfaces i).halfLength = 1 / 2 := by
  rw [MasonryInterface.halfLength_def, portalFrame_length_one]
@[simp, grind =] theorem portalFrame_interface_0_midpoint :
    ((portalFrame h L t hh hL ht μ muTilde Ry reinfs).interfaces 0).midpoint = !₂[1 / 2, h] := by
  ext c; fin_cases c <;> simp [portalFrame]
@[simp, grind =] theorem portalFrame_interface_1_midpoint :
    ((portalFrame h L t hh hL ht μ muTilde Ry reinfs).interfaces 1).midpoint =
      !₂[L + 3 / 2, h] := by
  ext c; fin_cases c <;> simp [portalFrame]; ring
@[simp, grind =] theorem portalFrame_interface_0_tangent :
    ((portalFrame h L t hh hL ht μ muTilde Ry reinfs).interfaces 0).tangent = !₂[1, 0] := by
  ext c; rw [MasonryInterface.tangent_apply, portalFrame_interface_0_length]
  fin_cases c <;> simp [portalFrame]
@[simp, grind =] theorem portalFrame_interface_1_tangent :
    ((portalFrame h L t hh hL ht μ muTilde Ry reinfs).interfaces 1).tangent = !₂[1, 0] := by
  ext c; rw [MasonryInterface.tangent_apply, portalFrame_interface_1_length]
  fin_cases c <;> simp [portalFrame]; norm_num
@[simp, grind =] theorem portalFrame_interface_0_normal :
    ((portalFrame h L t hh hL ht μ muTilde Ry reinfs).interfaces 0).normal = !₂[0, 1] := by
  ext c; rw [MasonryInterface.normal_def, portalFrame_interface_0_tangent]
  fin_cases c <;> simp
@[simp, grind =] theorem portalFrame_interface_1_normal :
    ((portalFrame h L t hh hL ht μ muTilde Ry reinfs).interfaces 1).normal = !₂[0, 1] := by
  ext c; rw [MasonryInterface.normal_def, portalFrame_interface_1_tangent]
  fin_cases c <;> simp
@[simp, grind =] theorem portalFrame_interface_0_rotMatrix :
    ((portalFrame h L t hh hL ht μ muTilde Ry reinfs).interfaces 0).rotMatrix = 1 := by
  ext r c
  rw [MasonryInterface.rotMatrix_def, portalFrame_interface_0_tangent,
    portalFrame_interface_0_normal, Matrix.one_apply]
  fin_cases r <;> fin_cases c <;> simp
@[simp, grind =] theorem portalFrame_interface_1_rotMatrix :
    ((portalFrame h L t hh hL ht μ muTilde Ry reinfs).interfaces 1).rotMatrix = 1 := by
  ext r c
  rw [MasonryInterface.rotMatrix_def, portalFrame_interface_1_tangent,
    portalFrame_interface_1_normal, Matrix.one_apply]
  fin_cases r <;> fin_cases c <;> simp

/-- Closed-form constraint selector action `(D *ᵥ U) c` clamping piers `0` and `1`. -/
@[simp, grind =] theorem portalFrame_constraintMat_mulVec (U : Fin 3 × Fin 3 → ℝ) (c : Fin 6) :
    ((portalFrame h L t hh hL ht μ muTilde Ry reinfs).constraintMat *ᵥ U) c = match c with
      | 0 => U (0, 0) | 1 => U (0, 1) | 2 => U (0, 2)
      | 3 => U (1, 0) | 4 => U (1, 1) | 5 => U (1, 2) := by
  classical
  dsimp [portalFrame]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  fin_cases c <;> simp

/-- Closed-form constraint reaction `(Dᵀ *ᵥ V) (j, c)` on `portalFrame`. -/
@[simp, grind =] theorem portalFrame_constraintMat_transpose_mulVec (V : Fin 6 → ℝ) (j c : Fin 3) :
    ((portalFrame h L t hh hL ht μ muTilde Ry reinfs).constraintMatᵀ *ᵥ V) (j, c) = match j, c with
      | 0, 0 => V 0 | 0, 1 => V 1 | 0, 2 => V 2
      | 1, 0 => V 3 | 1, 1 => V 4 | 1, 2 => V 5 | 2, _ => 0 := by
  classical
  dsimp [portalFrame]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_six]
  fin_cases j <;> fin_cases c <;> simp

/-- Exact global compatibility action `(B *ᵥ U) (i, c)` on `portalFrame`. -/
theorem portalFrame_compatMatrix_mulVec (U : Fin 3 × Fin 3 → ℝ) (i : Fin 2) (c : Fin 3) :
    (compatMatrix (portalFrame h L t hh hL ht μ muTilde Ry reinfs) *ᵥ U) (i, c) = match i, c with
      | 0, 0 => (U (2, 0) - U (0, 0)) + (t / 2) * U (2, 2) + (h / 2) * U (0, 2)
      | 0, 1 => (U (2, 1) - U (0, 1)) - ((L + 1) / 2) * U (2, 2) | 0, 2 => U (2, 2) - U (0, 2)
      | 1, 0 => (U (2, 0) - U (1, 0)) + (t / 2) * U (2, 2) + (h / 2) * U (1, 2)
      | 1, 1 => (U (2, 1) - U (1, 1)) + ((L + 1) / 2) * U (2, 2) | 1, 2 => U (2, 2) - U (1, 2) := by
  have hb0 := portalFrame_blocks_0_centroid h L t hh hL ht μ muTilde Ry reinfs
  have hb1 := portalFrame_blocks_1_centroid h L t hh hL ht μ muTilde Ry reinfs
  have hb2 := portalFrame_blocks_2_centroid h L t hh hL ht μ muTilde Ry reinfs
  have hm0 := portalFrame_interface_0_midpoint h L t hh hL ht μ muTilde Ry reinfs
  have hm1 := portalFrame_interface_1_midpoint h L t hh hL ht μ muTilde Ry reinfs
  have hq0 := portalFrame_interface_0_rotMatrix h L t hh hL ht μ muTilde Ry reinfs
  have hq1 := portalFrame_interface_1_rotMatrix h L t hh hL ht μ muTilde Ry reinfs
  rw [compatMatrix_mulVec_apply]
  rcases fin_two_cases i with rfl | rfl <;> dsimp [portalFrame] at hb0 hb1 hb2 hm0 hm1 hq0 hq1 ⊢
  · rw [hq0, Matrix.one_mulVec, Pi.sub_apply, rigidPointMap_mulVec, rigidPointMap_mulVec,
      hb0, hb2, hm0]; fin_cases c <;> simp <;> ring
  · rw [hq1, Matrix.one_mulVec, Pi.sub_apply, rigidPointMap_mulVec, rigidPointMap_mulVec,
      hb1, hb2, hm1]; fin_cases c <;> simp <;> ring

/-- Exact transpose equilibrium contribution `(Bᵀ *ᵥ X) (j, c)` on `portalFrame`. -/
@[simp, grind =] theorem portalFrame_compatMatrix_transpose_mulVec (X : Fin 2 × Fin 3 → ℝ)
    (j c : Fin 3) :
    ((compatMatrix (portalFrame h L t hh hL ht μ muTilde Ry reinfs))ᵀ *ᵥ X) (j, c) = match j, c with
      | 0, 0 => -X (0, 0) | 0, 1 => -X (0, 1) | 0, 2 => (h / 2) * X (0, 0) - X (0, 2)
      | 1, 0 => -X (1, 0) | 1, 1 => -X (1, 1) | 1, 2 => (h / 2) * X (1, 0) - X (1, 2)
      | 2, 0 => X (0, 0) + X (1, 0) | 2, 1 => X (0, 1) + X (1, 1)
      | 2, 2 => (t / 2) * (X (0, 0) + X (1, 0)) + ((L + 1) / 2) * (X (1, 1) - X (0, 1)) +
          X (0, 2) + X (1, 2) := by
  have hdual : ((compatMatrix (portalFrame h L t hh hL ht μ muTilde Ry reinfs))ᵀ *ᵥ X) (j, c) =
      X ⬝ᵥ (compatMatrix (portalFrame h L t hh hL ht μ muTilde Ry reinfs) *ᵥ
        Pi.single (j, c) 1) := by
    simpa only [single_dotProduct, one_mul] using Matrix.dotProduct_transpose_mulVec
      (compatMatrix (portalFrame h L t hh hL ht μ muTilde Ry reinfs)) (Pi.single (j, c) 1) X
  rw [hdual]; simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
    portalFrame_compatMatrix_mulVec, Fin.isValue, Pi.single_apply, Prod.mk.injEq]
  fin_cases j <;> fin_cases c <;> simp <;> ring

/-- Exact reinforcement extremity opening `(C *ᵥ U) r` on `portalFrame`. -/
theorem portalFrame_reinfMatrix_mulVec (U : Fin 3 × Fin 3 → ℝ) (r : Fin nr) :
    (reinfMatrix (portalFrame h L t hh hL ht μ muTilde Ry reinfs) *ᵥ U) r =
      match (reinfs r).interface with
      | 0 => (U (2, 1) - U (0, 1)) - ((L + 1) / 2) * U (2, 2) +
          ((reinfs r).side.sign / 2) * (U (2, 2) - U (0, 2))
      | 1 => (U (2, 1) - U (1, 1)) + ((L + 1) / 2) * U (2, 2) +
          ((reinfs r).side.sign / 2) * (U (2, 2) - U (1, 2)) := by
  rw [reinfMatrix_mulVec_eq_compat]; simp only [portalFrame_reinforcements]
  rcases fin_two_cases (reinfs r).interface with hi | hi <;>
    simp only [hi, portalFrame_interface_0_halfLength, portalFrame_interface_1_halfLength,
      portalFrame_compatMatrix_mulVec] <;> ring

private lemma portalFrame_reinfWrench (R : Fin nr → ℝ) (i : Fin 2) (c : Fin 3) :
    reinfWrench (portalFrame h L t hh hL ht μ muTilde Ry reinfs) R (i, c) = match c with
      | 0 => 0 | 1 => ∑ r : Fin nr, if (reinfs r).interface = i then R r else 0
      | 2 => ∑ r : Fin nr,
          if (reinfs r).interface = i then (reinfs r).side.sign * (1 / 2) * R r else 0 := by
  rw [reinfWrench_def]; fin_cases c
  · simp only [Fin.reduceFinMk, contactBasisVec_zero, mul_zero, ite_self, Finset.sum_const_zero]
  · simp only [Fin.reduceFinMk, portalFrame_reinforcements, contactBasisVec_one, mul_one]
  · simp only [Fin.reduceFinMk, portalFrame_reinforcements, portalFrame_interface_halfLength,
      contactBasisVec_two]; refine Finset.sum_congr rfl fun r _ ↦ ?_; split_ifs <;> ring

/-- Exact reinforcement reaction `(Cᵀ *ᵥ R) (j, c)` on `portalFrame`. -/
@[simp, grind =] theorem portalFrame_reinfMatrix_transpose_mulVec (R : Fin nr → ℝ) (j c : Fin 3) :
    ((reinfMatrix (portalFrame h L t hh hL ht μ muTilde Ry reinfs))ᵀ *ᵥ R) (j, c) = match j, c with
      | 0, 0 => 0 | 0, 1 => -∑ r : Fin nr, if (reinfs r).interface = 0 then R r else 0
      | 0, 2 => -∑ r : Fin nr,
          if (reinfs r).interface = 0 then (reinfs r).side.sign * (1 / 2) * R r else 0
      | 1, 0 => 0 | 1, 1 => -∑ r : Fin nr, if (reinfs r).interface = 1 then R r else 0
      | 1, 2 => -∑ r : Fin nr,
          if (reinfs r).interface = 1 then (reinfs r).side.sign * (1 / 2) * R r else 0
      | 2, 0 => 0 | 2, 1 => ∑ r : Fin nr, R r
      | 2, 2 => ∑ r : Fin nr,
          (if (reinfs r).interface = 0 then -((L + 1) / 2) + (reinfs r).side.sign / 2
           else (L + 1) / 2 + (reinfs r).side.sign / 2) * R r := by
  rw [reinfMatrix_transpose_mulVec_eq, portalFrame_compatMatrix_transpose_mulVec]
  fin_cases j <;> fin_cases c <;>
    simp only [Fin.isValue, portalFrame_reinfWrench, neg_zero, add_zero, mul_zero, zero_add,
      zero_sub]
  · rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rcases fin_two_cases (reinfs r).interface with hi | hi <;> simp [hi]
  · simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rcases fin_two_cases (reinfs r).interface with hi | hi <;> simp [hi] <;> ring

/-- Exact unit reinforcement pull vector `reinfPullVec (portalFrame ...)` on block centroids. -/
@[simp, grind =] theorem portalFrame_reinfPullVec (j c : Fin 3) :
    reinfPullVec (portalFrame h L t hh hL ht μ muTilde Ry reinfs) (j, c) = match j, c with
      | 0, 0 => 0 | 0, 1 => -∑ r : Fin nr, if (reinfs r).interface = 0 then (1 : ℝ) else 0
      | 0, 2 => -∑ r : Fin nr,
          if (reinfs r).interface = 0 then (reinfs r).side.sign * (1 / 2) else 0
      | 1, 0 => 0 | 1, 1 => -∑ r : Fin nr, if (reinfs r).interface = 1 then (1 : ℝ) else 0
      | 1, 2 => -∑ r : Fin nr,
          if (reinfs r).interface = 1 then (reinfs r).side.sign * (1 / 2) else 0
      | 2, 0 => 0 | 2, 1 => (nr : ℝ)
      | 2, 2 => ∑ r : Fin nr,
          if (reinfs r).interface = 0 then -((L + 1) / 2) + (reinfs r).side.sign / 2
          else (L + 1) / 2 + (reinfs r).side.sign / 2 := by
  rw [reinfPullVec_def, portalFrame_reinfMatrix_transpose_mulVec]
  fin_cases j <;> fin_cases c <;> simp

/-- Exact Coulomb admissibility functionals `(Nᵀ *ᵥ X) (i, k)` on `portalFrame`. -/
theorem portalFrame_flowMatrix_transpose_mulVec (X : Fin 2 × Fin 3 → ℝ) (i : Fin 2) (k : Fin 5) :
    ((flowMatrix (portalFrame h L t hh hL ht μ muTilde Ry reinfs))ᵀ *ᵥ X) (i, k) = match k with
      | 0 => X (i, 1) | 1 => X (i, 0) + μ * X (i, 1) | 2 => -X (i, 0) + μ * X (i, 1)
      | 3 => (1 / 2) * X (i, 1) + X (i, 2) | 4 => (1 / 2) * X (i, 1) - X (i, 2) := by
  rw [flowMatrix_transpose_mulVec_apply, portalFrame_frictionCoeff,
    portalFrame_interface_halfLength, localFlowMatAt_transpose_mulVec]; fin_cases k <;> simp

/-- Exact dilatant flow action `(Ñ *ᵥ b) (i, c)` on `portalFrame`. -/
theorem portalFrame_dilatancyMatrix_mulVec (b : Fin 2 × Fin 5 → ℝ) (i : Fin 2) (c : Fin 3) :
    (dilatancyMatrix (portalFrame h L t hh hL ht μ muTilde Ry reinfs) *ᵥ b) (i, c) = match c with
      | 0 => b (i, 1) - b (i, 2)
      | 1 => b (i, 0) + muTilde * (b (i, 1) + b (i, 2)) + (1 / 2) * (b (i, 3) + b (i, 4))
      | 2 => b (i, 3) - b (i, 4) := by
  rw [dilatancyMatrix_mulVec_apply, portalFrame_dilatancyCoeff,
    portalFrame_interface_halfLength, localFlowMatAt_mulVec]; fin_cases c <;> simp

/-- Exact SLA2 interface admissibility offset `exactReinfAdmissibilityOffset` on `portalFrame`. -/
theorem portalFrame_exactReinfAdmissibilityOffset (i : Fin 2) (k : Fin 5) :
    exactReinfAdmissibilityOffset (portalFrame h L t hh hL ht μ muTilde Ry reinfs) (i, k) =
      ∑ r : Fin nr, if (reinfs r).interface = i then Ry * match k with
        | 0 => 1 | 1 => μ | 2 => μ
        | 3 => (1 / 2) * (1 + (reinfs r).side.sign) | 4 => (1 / 2) * (1 - (reinfs r).side.sign)
      else 0 := by
  rw [exactReinfAdmissibilityOffset_apply]
  simp only [portalFrame_reinforcements, portalFrame_reinforcementYield,
    portalFrame_frictionCoeff, portalFrame_interface_halfLength]; rfl

/-! ### Static Admissibility, SLA1 Load Capacity, and Non-Associative MCP on `portalFrame` -/

private lemma portalFrame_witness_of_bounds (Fd Fl : Fin 3 × Fin 3 → ℝ) (lam : ℝ)
    (R : Fin nr → ℝ) (hA : 0 ≤ (∑ r : Fin nr, R r) - (Fd (2, 1) + lam * Fl (2, 1)))
    (hPx : |Fd (2, 0) + lam * Fl (2, 0)| ≤
      μ * ((∑ r : Fin nr, R r) - (Fd (2, 1) + lam * Fl (2, 1))))
    (hQ : |Fd (2, 2) + lam * Fl (2, 2) - (t / 2) * (Fd (2, 0) + lam * Fl (2, 0)) -
        ((reinfMatrix (portalFrame h L t hh hL ht μ muTilde Ry reinfs))ᵀ *ᵥ R) (2, 2)| ≤
      ((L + 2) / 2) * ((∑ r : Fin nr, R r) - (Fd (2, 1) + lam * Fl (2, 1))))
    (hR : ∀ r, R r ≤ Ry) :
    ∃ X V, IsStaticallyAdmissible (portalFrame h L t hh hL ht μ muTilde Ry reinfs) Fd Fl lam X V R ∧
      (Fd (2, 0) + lam * Fl (2, 0) =
          μ * ((∑ r : Fin nr, R r) - (Fd (2, 1) + lam * Fl (2, 1))) →
        ((flowMatrix (portalFrame h L t hh hL ht μ muTilde Ry reinfs))ᵀ *ᵥ X) (0, 1) = 0 ∧
        ((flowMatrix (portalFrame h L t hh hL ht μ muTilde Ry reinfs))ᵀ *ᵥ X) (1, 1) = 0) := by
  set Px := Fd (2, 0) + lam * Fl (2, 0)
  set A := (∑ r : Fin nr, R r) - (Fd (2, 1) + lam * Fl (2, 1))
  set Q := Fd (2, 2) + lam * Fl (2, 2) - (t / 2) * Px -
    ((reinfMatrix (portalFrame h L t hh hL ht μ muTilde Ry reinfs))ᵀ *ᵥ R) (2, 2)
  set s := if A = 0 then 0 else Q / (((L + 2) / 2) * A)
  let X : Fin 2 × Fin 3 → ℝ := fun ic ↦ match ic with
    | (0, 0) => ((1 + s) / 2) * Px | (0, 1) => -((1 + s) / 2) * A
    | (0, 2) => s * (((1 + s) / 2) * A) / 2 | (1, 0) => ((1 - s) / 2) * Px
    | (1, 1) => -((1 - s) / 2) * A | (1, 2) => s * (((1 - s) / 2) * A) / 2
  have hs1 : -1 ≤ s ∧ s ≤ 1 := abs_le.mp (by
    by_cases hAz : A = 0
    · simp [s, hAz]
    · have hd : 0 < ((L + 2) / 2) * A := mul_pos (by linarith) (lt_of_le_of_ne hA (Ne.symm hAz))
      simp only [s, hAz, ↓reduceIte, abs_div, abs_of_pos hd]; exact (div_le_one hd).mpr hQ)
  have hs_mul : s * (((L + 2) / 2) * A) = Q := by
    by_cases hAz : A = 0
    · have hQ0 : Q = 0 := abs_nonpos_iff.mp (by simpa only [A, hAz, mul_zero] using hQ)
      simp [s, hAz, hQ0]
    · simp only [s, hAz, ↓reduceIte]; exact div_mul_cancel₀ Q (mul_ne_zero (by linarith) hAz)
  have hw0 : 0 ≤ (1 + s) / 2 := by linarith
  have hw1 : 0 ≤ (1 - s) / 2 := by linarith
  have ha0 : 0 ≤ ((1 + s) / 2) * A := mul_nonneg hw0 hA
  have ha1 : 0 ≤ ((1 - s) / 2) * A := mul_nonneg hw1 hA
  have hPx_b : -μ * A ≤ Px ∧ Px ≤ μ * A := ⟨by linarith [(abs_le.mp hPx).1], (abs_le.mp hPx).2⟩
  let M := portalFrame h L t hh hL ht μ muTilde Ry reinfs
  let f : Fin 3 × Fin 3 → ℝ := fun jc ↦
    Fd jc + lam * Fl jc - ((compatMatrix M)ᵀ *ᵥ X) jc - ((reinfMatrix M)ᵀ *ᵥ R) jc
  refine ⟨X, ![f (0, 0), f (0, 1), f (0, 2), f (1, 0), f (1, 1), f (1, 2)], ?_, fun hEq ↦ ?_⟩
  · rw [isStaticallyAdmissible_iff]
    refine ⟨?_, fun ⟨i, k⟩ ↦ ?_,
      fun r ↦ by rw [sub_nonpos, portalFrame_reinforcementYield]; exact hR r⟩
    · ext ⟨j, c⟩
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        portalFrame_compatMatrix_transpose_mulVec, portalFrame_constraintMat_transpose_mulVec]
      fin_cases j
      · fin_cases c <;> simp [f, M] <;> ring
      · fin_cases c <;> simp [f, M] <;> ring
      · fin_cases c
        · simp [X, Px]; ring
        · simp [X, A]; ring
        · simp only [Fin.isValue, Fin.reduceFinMk, add_zero]
          have hX2 : (t / 2) * (X (0, 0) + X (1, 0)) + ((L + 1) / 2) * (X (1, 1) - X (0, 1)) +
              X (0, 2) + X (1, 2) = (t / 2) * Px + s * (((L + 2) / 2) * A) := by dsimp [X]; ring
          rw [hX2, hs_mul]; dsimp [Q, Px]; ring
    · rw [portalFrame_flowMatrix_transpose_mulVec]
      fin_cases i <;> fin_cases k <;> dsimp [X] <;> nlinarith
  · constructor <;> (rw [portalFrame_flowMatrix_transpose_mulVec]; dsimp [X]; rw [hEq]; ring)

/-- Exact closed-form static admissibility characterization on `portalFrame` for arbitrary `Fd`,
`Fl`, and `R`. -/
theorem portalFrame_exists_isStaticallyAdmissible_iff (Fd Fl : Fin 3 × Fin 3 → ℝ) (lam : ℝ)
    (R : Fin nr → ℝ) :
    (∃ X V, IsStaticallyAdmissible (portalFrame h L t hh hL ht μ muTilde Ry reinfs)
        Fd Fl lam X V R) ↔
      let Px := Fd (2, 0) + lam * Fl (2, 0); let Py := Fd (2, 1) + lam * Fl (2, 1)
      let A := (∑ r : Fin nr, R r) - Py
      let Q := Fd (2, 2) + lam * Fl (2, 2) - (t / 2) * Px -
        ((reinfMatrix (portalFrame h L t hh hL ht μ muTilde Ry reinfs))ᵀ *ᵥ R) (2, 2)
      0 ≤ A ∧ |Px| ≤ μ * A ∧ |Q| ≤ ((L + 2) / 2) * A ∧ ∀ r, R r ≤ Ry := by
  dsimp only; constructor
  · rintro ⟨X, V, hst⟩
    rw [isStaticallyAdmissible_iff] at hst
    rcases hst with ⟨heq, hNX, hR⟩
    have h20 := congrFun heq (2, 0); have h21 := congrFun heq (2, 1)
    have h22 := congrFun heq (2, 2)
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      portalFrame_compatMatrix_transpose_mulVec, portalFrame_constraintMat_transpose_mulVec,
      portalFrame_reinfMatrix_transpose_mulVec, add_zero] at h20 h21
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      portalFrame_compatMatrix_transpose_mulVec, portalFrame_constraintMat_transpose_mulVec,
      add_zero] at h22
    have hadm : ∀ i : Fin 2, 0 ≤ -X (i, 1) ∧ |X (i, 0)| ≤ μ * (-X (i, 1)) ∧
        |X (i, 2)| ≤ (1 / 2) * (-X (i, 1)) := fun i ↦ by
      have h0 := hNX (i, 0); have h1 := hNX (i, 1); have h2 := hNX (i, 2)
      have h3 := hNX (i, 3); have h4 := hNX (i, 4)
      rw [portalFrame_flowMatrix_transpose_mulVec] at h0 h1 h2 h3 h4; dsimp only at h0 h1 h2 h3 h4
      exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩,
        abs_le.mpr ⟨by linarith, by linarith⟩⟩
    obtain ⟨_, ht0, hm0⟩ := hadm 0; obtain ⟨_, ht1, hm1⟩ := hadm 1
    have hAeq : (∑ r : Fin nr, R r) - (Fd (2, 1) + lam * Fl (2, 1)) = -X (0, 1) + -X (1, 1) := by
      linarith
    have hPxeq : Fd (2, 0) + lam * Fl (2, 0) = X (0, 0) + X (1, 0) := by linarith
    rw [← hPxeq] at h22
    have hQeq : Fd (2, 2) + lam * Fl (2, 2) - (t / 2) * (Fd (2, 0) + lam * Fl (2, 0)) -
        ((reinfMatrix (portalFrame h L t hh hL ht μ muTilde Ry reinfs))ᵀ *ᵥ R) (2, 2) =
        ((L + 1) / 2) * (-X (0, 1) - -X (1, 1)) + (X (0, 2) + X (1, 2)) := by linarith
    refine ⟨by linarith, by rw [hPxeq, hAeq]; exact (abs_add_le _ _).trans (by linarith),
      ?_, fun r ↦ by simpa using hR r⟩
    rw [hQeq, hAeq]
    have hdiff : |-X (0, 1) - -X (1, 1)| ≤ -X (0, 1) + -X (1, 1) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc |((L + 1) / 2) * (-X (0, 1) - -X (1, 1)) + (X (0, 2) + X (1, 2))|
        ≤ |((L + 1) / 2) * (-X (0, 1) - -X (1, 1))| + |X (0, 2) + X (1, 2)| := abs_add_le _ _
      _ ≤ ((L + 1) / 2) * (-X (0, 1) + -X (1, 1)) +
            ((1 / 2) * (-X (0, 1)) + (1 / 2) * (-X (1, 1))) := by
          rw [abs_mul, abs_of_pos (by linarith)]
          exact add_le_add (mul_le_mul_of_nonneg_left hdiff (by linarith))
            ((abs_add_le _ _).trans (add_le_add hm0 hm1))
      _ = ((L + 2) / 2) * (-X (0, 1) + -X (1, 1)) := by ring
  · rintro ⟨hA, hPx, hQ, hR⟩
    obtain ⟨X, V, hst, _⟩ :=
      portalFrame_witness_of_bounds h L t hh hL ht μ muTilde Ry reinfs Fd Fl lam R hA hPx hQ hR
    exact ⟨X, V, hst⟩

private lemma portalFrame_reinf_arm_sums (W : ℝ) :
    let MR := Ry * ∑ r : Fin nr, (if (reinfs r).interface = 0
      then -((L + 1) / 2) + (reinfs r).side.sign / 2 else (L + 1) / 2 + (reinfs r).side.sign / 2)
    ((L + 2) / 2) * (W + (nr : ℝ) * Ry) - MR = ((L + 2) / 2) * W + Ry * ∑ r : Fin nr,
        (if (reinfs r).interface = 0 then (L + 1) + (1 - (reinfs r).side.sign) / 2
         else (1 - (reinfs r).side.sign) / 2) ∧
      ((L + 2) / 2) * (W + (nr : ℝ) * Ry) + MR = ((L + 2) / 2) * W + Ry * ∑ r : Fin nr,
        (if (reinfs r).interface = 0 then (1 + (reinfs r).side.sign) / 2
         else (L + 1) + (1 + (reinfs r).side.sign) / 2) := by
  have hnr : ((L + 2) / 2) * ((nr : ℝ) * Ry) = Ry * ∑ _r : Fin nr, ((L + 2) / 2) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  dsimp only; constructor
  · rw [mul_add, hnr, add_sub_assoc, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 2; refine Finset.sum_congr rfl fun r _ ↦ ?_; split_ifs <;> ring
  · rw [mul_add, hnr, add_assoc, ← mul_add, ← Finset.sum_add_distrib]
    congr 2; refine Finset.sum_congr rfl fun r _ ↦ ?_; split_ifs <;> ring

private lemma portalFrame_reinf_armL_nonneg (hL : 0 < L) :
    0 ≤ ∑ r : Fin nr, (if (reinfs r).interface = 0
      then (1 + (reinfs r).side.sign) / 2 else (L + 1) + (1 + (reinfs r).side.sign) / 2) := by
  refine Finset.sum_nonneg fun r _ ↦ ?_
  have hs : -1 ≤ (reinfs r).side.sign := by cases (reinfs r).side <;> norm_num
  split_ifs <;> linarith

private lemma portalFrame_reinf_moment_const :
    ((reinfMatrix (portalFrame h L t hh hL ht μ muTilde Ry reinfs))ᵀ *ᵥ fun _ ↦ Ry) (2, 2) =
      Ry * ∑ r : Fin nr, (if (reinfs r).interface = 0
        then -((L + 1) / 2) + (reinfs r).side.sign / 2
        else (L + 1) / 2 + (reinfs r).side.sign / 2) := by
  rw [portalFrame_reinfMatrix_transpose_mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- Unilateral `SLA1` feasibility equivalence on `portalFrame` under gravity `W` and live load
`(fh, fv)` on the lintel (`0 ≤ μ`, `0 ≤ Ry`). -/
theorem portalFrame_unilateralSLA1_lintelLoad_iff (Fd Fl : Fin 3 × Fin 3 → ℝ) (W fh fv lam : ℝ)
    (hmu : 0 ≤ μ) (hRy : 0 ≤ Ry)
    (hFd : Fd (2, 0) = 0 ∧ Fd (2, 1) = -W ∧ Fd (2, 2) = 0)
    (hFl : Fl (2, 0) = fh ∧ Fl (2, 1) = fv ∧ Fl (2, 2) = 0) :
    (∃ X V R, IsUnilateralSLA1Feasible
        (portalFrame h L t hh hL ht μ muTilde Ry reinfs) Fd Fl lam X V R) ↔
      0 ≤ W - lam * fv + (nr : ℝ) * Ry ∧ |lam * fh| ≤ μ * (W - lam * fv + (nr : ℝ) * Ry) ∧
      (t / 2) * (lam * fh) ≤ ((L + 2) / 2) * (W - lam * fv) + Ry * ∑ r : Fin nr,
        (if (reinfs r).interface = 0 then (L + 1) + (1 - (reinfs r).side.sign) / 2
         else (1 - (reinfs r).side.sign) / 2) ∧
      -(t / 2) * (lam * fh) ≤ ((L + 2) / 2) * (W - lam * fv) + Ry * ∑ r : Fin nr,
        (if (reinfs r).interface = 0 then (1 + (reinfs r).side.sign) / 2
         else (L + 1) + (1 + (reinfs r).side.sign) / 2) := by
  let M := portalFrame h L t hh hL ht μ muTilde Ry reinfs
  have h12 := exists_isUnilateralSLA1Feasible_iff_exists_isSLA2Feasible M Fd Fl lam
    (by simpa [M] using hmu) (by simpa [M] using hRy)
  have h2R : (∃ X V, IsSLA2Feasible M Fd Fl lam X V) ↔
      ∃ X V, IsStaticallyAdmissible M Fd Fl lam X V (fun _ ↦ Ry) := by
    constructor
    · rintro ⟨X, V, hsla⟩
      rw [isSLA2Feasible_iff] at hsla
      rcases hsla with ⟨heq, hNX⟩
      refine ⟨X - reinfWrench M (fun _ ↦ Ry), V, ?_⟩
      rw [isStaticallyAdmissible_iff]
      refine ⟨by rw [Matrix.mulVec_sub, reinfMatrix_transpose_mulVec_eq, ← heq]; abel,
        fun ik ↦ by rw [Matrix.mulVec_sub, Pi.sub_apply, ← portalFrame_reinforcementYield h L t hh
          hL ht μ muTilde Ry reinfs, ← exactReinfAdmissibilityOffset_def]; exact hNX ik,
        fun _ ↦ by simp [M]⟩
    · rintro ⟨X, V, hst⟩
      rw [isStaticallyAdmissible_iff] at hst
      rcases hst with ⟨heq, hNX, _⟩
      refine ⟨X + reinfWrench M (fun _ ↦ Ry), V, ?_⟩
      rw [isSLA2Feasible_iff]
      refine ⟨by rw [Matrix.mulVec_add, ← reinfMatrix_transpose_mulVec_eq, ← heq]; abel, fun ik ↦ by
        rw [Matrix.mulVec_add, Pi.sub_apply, Pi.add_apply, ← portalFrame_reinforcementYield h L t hh
          hL ht μ muTilde Ry reinfs, ← exactReinfAdmissibilityOffset_def]
        linarith [hNX ik, flowMatrix_transpose_reinfWrench_nonneg M (by simpa [M] using hmu)
          (fun _ ↦ hRy) ik]⟩
  rw [h12, h2R, portalFrame_exists_isStaticallyAdmissible_iff]; dsimp only
  have hA : (∑ _r : Fin nr, Ry) - (Fd (2, 1) + lam * Fl (2, 1)) = W - lam * fv + (nr : ℝ) * Ry := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hFd.2.1,
      hFl.2.1]; ring
  have hPx : Fd (2, 0) + lam * Fl (2, 0) = lam * fh := by rw [hFd.1, hFl.1]; ring
  have hQ : Fd (2, 2) + lam * Fl (2, 2) - (t / 2) * (Fd (2, 0) + lam * Fl (2, 0)) -
      ((reinfMatrix M)ᵀ *ᵥ fun _ ↦ Ry) (2, 2) = -(t / 2) * (lam * fh) - Ry * ∑ r : Fin nr,
        (if (reinfs r).interface = 0 then -((L + 1) / 2) + (reinfs r).side.sign / 2
         else (L + 1) / 2 + (reinfs r).side.sign / 2) := by
    rw [hFd.2.2, hFl.2.2, hPx, portalFrame_reinf_moment_const]; ring
  obtain ⟨_, _⟩ := portalFrame_reinf_arm_sums L Ry reinfs (W - lam * fv)
  rw [hA, hQ, hPx]; constructor
  · rintro ⟨h1, h2, h3, _⟩; obtain ⟨_, _⟩ := abs_le.mp h3; exact ⟨h1, h2, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, abs_le.mpr ⟨by linarith, by linarith⟩, fun _ ↦ le_rfl⟩

/-- Exact horizontal collapse load capacity on `portalFrame` under lintel gravity `W ≥ 0` and
unit rightward live load on the lintel for `lam ≥ 0`. -/
theorem portalFrame_horizontal_collapse_load_iff (Fd Fl : Fin 3 × Fin 3 → ℝ) (W lam : ℝ)
    (hmu : 0 ≤ μ) (hRy : 0 ≤ Ry) (hW : 0 ≤ W) (hlam : 0 ≤ lam)
    (hFd : Fd (2, 0) = 0 ∧ Fd (2, 1) = -W ∧ Fd (2, 2) = 0)
    (hFl : Fl (2, 0) = 1 ∧ Fl (2, 1) = 0 ∧ Fl (2, 2) = 0) :
    (∃ X V R, IsUnilateralSLA1Feasible
        (portalFrame h L t hh hL ht μ muTilde Ry reinfs) Fd Fl lam X V R) ↔
      lam ≤ min (μ * (W + (nr : ℝ) * Ry))
        (((L + 2) * W + 2 * Ry * ∑ r : Fin nr,
          if (reinfs r).interface = 0 then (L + 1) + (1 - (reinfs r).side.sign) / 2
          else (1 - (reinfs r).side.sign) / 2) / t) := by
  rw [portalFrame_unilateralSLA1_lintelLoad_iff h L t hh hL ht μ muTilde Ry reinfs Fd Fl W 1 0 lam
    hmu hRy hFd hFl]
  have htr : (t / 2) * lam ≤ ((L + 2) / 2) * W + Ry * ∑ r : Fin nr,
        (if (reinfs r).interface = 0 then (L + 1) + (1 - (reinfs r).side.sign) / 2
         else (1 - (reinfs r).side.sign) / 2) ↔
      lam ≤ ((L + 2) * W + 2 * Ry * ∑ r : Fin nr,
        if (reinfs r).interface = 0 then (L + 1) + (1 - (reinfs r).side.sign) / 2
        else (1 - (reinfs r).side.sign) / 2) / t := by
    rw [le_div_iff₀ ht]; constructor <;> intro h <;> linarith
  simp only [mul_one, mul_zero, sub_zero, abs_of_nonneg hlam, le_min_iff]
  constructor
  · rintro ⟨_, h2, h3, _⟩; exact ⟨h2, htr.mp h3⟩
  · rintro ⟨h2, h3⟩
    have h0 := mul_nonneg hRy (portalFrame_reinf_armL_nonneg L reinfs hL)
    exact ⟨by positivity, h2, htr.mpr h3, by nlinarith⟩

/-- Exact unilateral `SLA1` optimality attainment on `portalFrame` with one outer-left
reinforcement `(0, .left)` under lintel gravity `W ≥ 0` and unit horizontal live load. -/
theorem portalFrame_unilateralSLA1Optimal_leftOuter (W alpha : ℝ)
    (hmu : 0 < μ) (hRy : 0 < Ry) (hW : 0 ≤ W) (hpen : alpha / Ry ≤ min μ (2 * (L + 2) / t)) :
    let reinfs : Fin 1 → Reinforcement 2 := fun _ ↦ ⟨0, .left⟩
    let M := portalFrame h L t hh hL ht μ muTilde Ry reinfs
    let Fd : Fin 3 × Fin 3 → ℝ := fun jc ↦ if jc = (2, 1) then -W else 0
    let Fl : Fin 3 × Fin 3 → ℝ := fun jc ↦ if jc = (2, 0) then 1 else 0
    let lamOpt := min (μ * (W + Ry)) (((L + 2) * W + 2 * Ry * (L + 2)) / t)
    ∃ XOpt VOpt, IsUnilateralSLA1Optimal M Fd Fl alpha lamOpt XOpt VOpt (fun _ ↦ Ry) := by
  intro reinfs M Fd Fl lamOpt
  have hlam0 : 0 ≤ lamOpt := le_min (mul_nonneg hmu.le (add_nonneg hW hRy.le))
    (div_nonneg (by nlinarith) ht.le)
  have hst : ∃ XOpt VOpt, IsStaticallyAdmissible M Fd Fl lamOpt XOpt VOpt (fun _ ↦ Ry) := by
    rw [portalFrame_exists_isStaticallyAdmissible_iff]
    have hlam1 := min_le_left (μ * (W + Ry)) (((L + 2) * W + 2 * Ry * (L + 2)) / t)
    have hlam2 := min_le_right (μ * (W + Ry)) (((L + 2) * W + 2 * Ry * (L + 2)) / t)
    have h2' : (t / 2) * lamOpt ≤ ((L + 2) / 2) * W + Ry * (L + 2) := by
      rw [le_div_iff₀ ht] at hlam2; linarith
    simp only [Fd, Fl, Fin.sum_univ_one, portalFrame_reinfMatrix_transpose_mulVec, reinfs,
      Extremity.sign_left]
    refine ⟨by norm_num; linarith, by norm_num; rw [abs_of_nonneg hlam0]; linarith,
      by norm_num; rw [abs_le]; constructor <;> nlinarith, fun _ ↦ le_rfl⟩
  rcases hst with ⟨XOpt, VOpt, hOpt⟩
  refine ⟨XOpt, VOpt, ?_⟩
  rw [isUnilateralSLA1Optimal_iff, isUnilateralSLA1Feasible_iff,
    isUnilateralStaticallyAdmissible_iff]
  refine ⟨⟨hOpt, fun _ ↦ hRy.le⟩, fun lam' X' V' R' h' ↦ ?_⟩
  rw [sla1Objective_def, sla1Objective_def]
  simp only [M, portalFrame_reinforcementYield, Nat.cast_one, one_mul, Fin.sum_univ_one]
  have hsub := h'; rw [isUnilateralSLA1Feasible_iff, isUnilateralStaticallyAdmissible_iff] at hsub
  have hsl : ∃ X V, IsStaticallyAdmissible M Fd Fl lam' X V R' := ⟨X', V', hsub.1⟩
  rw [portalFrame_exists_isStaticallyAdmissible_iff] at hsl
  simp only [Fd, Fl, Fin.sum_univ_one, portalFrame_reinfMatrix_transpose_mulVec, reinfs,
    Extremity.sign_left] at hsl; norm_num at hsl
  rcases hsl with ⟨_, hPx', hQ', hRle⟩
  have h1' : lam' ≤ μ * (W + R' 0) := by linarith [(le_abs_self _).trans hPx']
  have h2' : (t / 2) * lam' ≤ ((L + 2) / 2) * W + (L + 2) * R' 0 := by
    have hlo := (abs_le.mp hQ').1; linarith
  have hdiff : 0 ≤ Ry - R' 0 := sub_nonneg.mpr hRle
  rcases le_total (μ * (W + Ry)) (((L + 2) * W + 2 * Ry * (L + 2)) / t) with hmin | hmin
  · rw [show lamOpt = μ * (W + Ry) from min_eq_left hmin]
    have hmul := mul_le_mul_of_nonneg_right (hpen.trans (min_le_left _ _)) hdiff; linarith
  · rw [show lamOpt = ((L + 2) * W + 2 * Ry * (L + 2)) / t from min_eq_right hmin]
    have hlam_b : lam' ≤ ((L + 2) * W + 2 * (L + 2) * R' 0) / t := by
      rw [le_div_iff₀ ht]; linarith
    have hmul := mul_le_mul_of_nonneg_right (hpen.trans (min_le_right _ _)) hdiff
    have hgap : ((L + 2) * W + 2 * Ry * (L + 2)) / t -
        ((L + 2) * W + 2 * (L + 2) * R' 0) / t = (2 * (L + 2) / t) * (Ry - R' 0) := by ring
    linarith

/-- Non-associative dilatant sliding `IsUnilateralMCPSolution` on `portalFrame` (`0 ≤ muTilde`,
`0 ≤ Ry`) when the overturning bound does not precede frictional sliding. -/
theorem portalFrame_sliding_unilateralMCPSolution (W : ℝ) (hmu : 0 ≤ μ) (hmuT : 0 ≤ muTilde)
    (hRy : 0 ≤ Ry) (hW : 0 ≤ W)
    (hrock : (t / 2) * (μ * (W + (nr : ℝ) * Ry)) ≤ ((L + 2) / 2) * W + Ry * ∑ r : Fin nr,
      if (reinfs r).interface = 0 then (L + 1) + (1 - (reinfs r).side.sign) / 2
      else (1 - (reinfs r).side.sign) / 2) :
    let M := portalFrame h L t hh hL ht μ muTilde Ry reinfs
    let Fd : Fin 3 × Fin 3 → ℝ := fun jc ↦ if jc = (2, 1) then -W else 0
    let Fl : Fin 3 × Fin 3 → ℝ := fun jc ↦ if jc = (2, 0) then 1 else 0
    let lam := μ * (W + (nr : ℝ) * Ry)
    let U : Fin 3 × Fin 3 → ℝ := fun jc ↦ match jc with
      | (2, 0) => 1 | (2, 1) => muTilde | _ => 0
    let b : Fin 2 × Fin 5 → ℝ := fun ik ↦ if ik.2 = 1 then 1 else 0
    ∃ X V, IsUnilateralMCPSolution M Fd Fl 0 0 lam U b X V (fun _ ↦ Ry) ∧ U ⬝ᵥ Fl = 1 := by
  intro M Fd Fl lam U b; let R : Fin nr → ℝ := fun _ ↦ Ry
  have hA_eq : (∑ r : Fin nr, R r) - (Fd (2, 1) + lam * Fl (2, 1)) = W + (nr : ℝ) * Ry := by
    simp [R, Fd, Fl]; ring
  have hPx_eq : Fd (2, 0) + lam * Fl (2, 0) = lam := by simp [Fd, Fl]
  have hA : 0 ≤ (∑ r : Fin nr, R r) - (Fd (2, 1) + lam * Fl (2, 1)) := by rw [hA_eq]; positivity
  have hPx : |Fd (2, 0) + lam * Fl (2, 0)| ≤
      μ * ((∑ r : Fin nr, R r) - (Fd (2, 1) + lam * Fl (2, 1))) := by
    rw [hPx_eq, hA_eq, abs_of_nonneg (mul_nonneg hmu (by positivity))]
  have hQ : |Fd (2, 2) + lam * Fl (2, 2) - (t / 2) * (Fd (2, 0) + lam * Fl (2, 0)) -
      ((reinfMatrix M)ᵀ *ᵥ R) (2, 2)| ≤
      ((L + 2) / 2) * ((∑ r : Fin nr, R r) - (Fd (2, 1) + lam * Fl (2, 1))) := by
    have hMR := portalFrame_reinf_moment_const h L t hh hL ht μ muTilde Ry reinfs
    obtain ⟨_, _⟩ := portalFrame_reinf_arm_sums L Ry reinfs W
    rw [show Fd (2, 2) + lam * Fl (2, 2) - (t / 2) * (Fd (2, 0) + lam * Fl (2, 0)) -
        ((reinfMatrix M)ᵀ *ᵥ R) (2, 2) = -(t / 2) * lam - ((reinfMatrix M)ᵀ *ᵥ R) (2, 2) by
      simp [Fd, Fl], hA_eq, abs_le]
    have hlam_nn : 0 ≤ lam := mul_nonneg hmu (by positivity)
    have h0 := mul_nonneg hRy (portalFrame_reinf_armL_nonneg L reinfs hL); constructor <;> nlinarith
  obtain ⟨X, V, hstat, hcomp⟩ :=
    portalFrame_witness_of_bounds h L t hh hL ht μ muTilde Ry reinfs Fd Fl lam R hA hPx hQ
      (fun _ ↦ le_rfl)
  obtain ⟨h01, h11⟩ := hcomp (by rw [hPx_eq, hA_eq])
  refine ⟨X, V, ?_, by simp [dotProduct, U, Fl]⟩
  rw [isUnilateralMCPSolution_iff, isMCPSolution_iff, isKinematicallyCompatible_iff]
  refine ⟨⟨⟨?_, ?_, fun ik ↦ ?_, fun r ↦ ?_⟩, hstat, ?_, by simp [M]⟩, fun _ ↦ hRy⟩
  · ext ⟨i, c⟩; rw [Pi.sub_apply, Pi.sub_apply, Pi.zero_apply, sub_zero,
      portalFrame_compatMatrix_mulVec, portalFrame_dilatancyMatrix_mulVec]
    fin_cases i <;> fin_cases c <;> simp [U, b]
  · ext c
    rw [Pi.sub_apply, Pi.zero_apply, sub_zero, portalFrame_constraintMat_mulVec]
    fin_cases c <;> simp [U]
  · dsimp [b]; split_ifs <;> norm_num
  · rw [portalFrame_reinfMatrix_mulVec]
    rcases fin_two_cases (reinfs r).interface with hi | hi <;> simp [hi, U, hmuT]
  · simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_five,
      Fin.isValue, b, ↓reduceIte, one_mul]
    norm_num
    rw [portalFrame_flowMatrix_transpose_mulVec] at h01 h11
    rw [portalFrame_frictionCoeff]; dsimp only at h01 h11; linarith

/-- Concrete non-associative `IsUnilateralMCPSolution` witness on `portalFrame` with `nr = 1`,
`0 ≤ muTilde < μ` (`muTilde = 1 / 2`, `μ = 1`), and `0 < Ry` (`Ry = 1`). -/
theorem exists_portalFrame_unilateralMCPSolution :
    let reinfs : Fin 1 → Reinforcement 2 := fun _ ↦ ⟨0, .left⟩
    let M := portalFrame 2 2 1 (by norm_num) (by norm_num) (by norm_num) 1 (1 / 2) 1 reinfs
    let Fd : Fin 3 × Fin 3 → ℝ := fun jc ↦ if jc = (2, 1) then -4 else 0
    let Fl : Fin 3 × Fin 3 → ℝ := fun jc ↦ if jc = (2, 0) then 1 else 0
    0 < (1 : ℕ) ∧ 0 ≤ M.dilatancyCoeff ∧ M.dilatancyCoeff < M.frictionCoeff ∧
      0 < M.reinforcementYield ∧
      ∃ lam U b X V R,
        IsUnilateralMCPSolution M Fd Fl 0 0 lam U b X V R ∧
          U ⬝ᵥ Fl = 1 ∧ R 0 = M.reinforcementYield := by
  intro reinfs M Fd Fl
  refine ⟨Nat.one_pos, by simp [M], by simp [M]; norm_num, by simp [M], ?_⟩
  obtain ⟨X, V, hmcp, hnorm⟩ := portalFrame_sliding_unilateralMCPSolution 2 2 1 (by norm_num)
    (by norm_num) (by norm_num) 1 (1 / 2) 1 reinfs 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by simp [reinfs]; norm_num)
  exact ⟨_, _, _, X, V, fun _ ↦ 1, hmcp, hnorm, rfl⟩

end PortalFrame

end Papers.arxiv_2509_02559

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Lehavi, Brian Osserman, "A polynomial
   formula for the perspective four points problem", arXiv:2501.13058v2,
   https://arxiv.org/abs/2501.13058, DOI: https://doi.org/10.1007/s11263-025-02660-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2501_13058.Coefficients
public import Papers.arxiv_2501_13058.Dimension
public import Papers.arxiv_2501_13058.Elimination
public import Papers.arxiv_2501_13058.Example
public import Papers.arxiv_2501_13058.Genericity
public import Papers.arxiv_2501_13058.Geometry
public import Papers.arxiv_2501_13058.Variety
public import TauCeti.Analysis.InnerProductSpace.SpecialOrthogonal

import all Papers.arxiv_2501_13058.Genericity
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2501_13058.EuclideanCayleyMenger

/-!
# Coordinate Identifications, Variety Open-Dense Nonvanishing, and Cayley--Menger Non-Divisibility

This module formalizes the Section 5 (`\S\ref{s:solving}`) coordinate identifications, finite-fiber
and nonvanishing loci on `W`, `V`, `perspectiveCoordSet`, and `perspectiveCanvasCoordSet`, planar
Cayley--Menger non-divisibility remarks, and the `SO(2)`/`SO(3)` invariant-slice remarks of David
Lehavi and Brian Osserman, *A polynomial formula for the perspective four points problem*
(`arXiv:2501.13058v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Coordinate identifications and graph realization of `W` (`lines 821--835`)**:
  explicit equivalences `coordSpaceEquiv` identifying `CoordVar → K` with `K⁶ × K⁶` and
  `fullSpaceEquiv` identifying `FullVar → K` with `K⁶ × K⁶ × K⁴`, together with the graph
  characterization `wSet_eq_graph` expressing `(a, c)` polynomially in `(b, d, z)`.
* **Dense open finite-fibers locus on `W` (`lines 839--841`)**: both Zariski
  (`dense_open_finite_fibers_wSet`) and Euclidean (`dense_open_finite_fibers_wSet_real`) open
  dense subsets of `wSet` above which every fiber of `projToCoord : W → V` is finite of
  cardinality at most `16`.
* **Zariski and Euclidean open-dense nonvanishing on `V` (`lines 596--597, 756--760`)**:
  openness and density of the locus where `dₘ ≠ 0`, `evalLinearSlope i ≠ 0`,
  `evalLinearConst i ≠ 0`, and `evalCoeff i 2 ≠ 0` directly inside `vSet K`
  (`dense_open_nonvanishing_vSet`) and `vSet ℝ` (`dense_open_nonvanishing_vSet_real`), together with
  reusable coordinate nonvanishing helpers (`nonvanishCoordPred`, `nonvanishCoordPoly`,
  `isOpen_euclidean_of_isOpen_affineZariski`, `exFullPoint`).
* **Planar Cayley--Menger polynomial non-divisibility (`lines 852--864`)**: multivariate polynomial
  `planarCayleyMengerPoly`, vanishing on `z = 1` canvas configurations
  (`aeval_planarCayleyMengerPoly_eq_zero_of_isOnCanvas`), and proof that none of
  `linearElimSlope ℝ i`, `linearElimConst ℝ i`, or `coeffPoly i j` is divisible by
  `planarCayleyMengerPoly ℝ` (`not_dvd_planarCayleyMengerPoly`).
* **Generic nonvanishing directly on `perspectiveCoordSet` and `perspectiveCanvasCoordSet`**:
  Zariski and Euclidean open-dense nonvanishing of `nonvanishCoordPred` directly inside
  `perspectiveCoordSet` (`generic_nonvanishing_perspectiveCoordSet`) and inside the front-of-camera
  canvas locus `perspectiveCanvasCoordSet` (`generic_nonvanishing_perspectiveCanvasCoordSet`),
  together with simultaneous firing of `algorithm_recovers_depths`
  and `prp_var_eqs_canvas` on every nonvanishing point
  (`perspectiveCanvasCoordSet_nonvanish_recovers_depths_and_variety`).
* **`SO(2)` optical-axis stabilizer and 3D rigid slice**:
  exact characterization of the orientation-preserving optical-axis stabilizer as
  `Set.range rotOpticalAxis` (`so2_eq_range_rotOpticalAxis`,
  `specialOrthogonalGroup_opticalAxis_eq_range_rotOpticalAxis`) and existence of an
  orientation-preserving 3D rigid slice sending `P 0 ↦ 0`, `P 1 ↦ ‖P 1 - P 0‖ • opticalAxis`, and
  `P 2` into the half-plane `y = 0, x ≥ 0` (`exists_rigid_slice_3D`).

## Main declarations

* `Papers.arxiv_2501_13058.coordSpaceEquiv`, `Papers.arxiv_2501_13058.fullSpaceEquiv`,
  `Papers.arxiv_2501_13058.wSet_eq_graph`
* `Papers.arxiv_2501_13058.isOpen_euclidean_of_isOpen_affineZariski`,
  `Papers.arxiv_2501_13058.nonvanishCoordPred`, `Papers.arxiv_2501_13058.nonvanishCoordPoly`,
  `Papers.arxiv_2501_13058.aeval_nonvanishCoordPoly_ne_zero`,
  `Papers.arxiv_2501_13058.isOpen_affineZariski_nonvanishCoordPred`,
  `Papers.arxiv_2501_13058.isOpen_euclidean_nonvanishCoordPred`
* `Papers.arxiv_2501_13058.exFullPoint`, `Papers.arxiv_2501_13058.exFullPoint_mem_wSet`,
  `Papers.arxiv_2501_13058.exCoordPoint_mem_nonvanish`
* `Papers.arxiv_2501_13058.dense_open_finite_fibers_wSet`,
  `Papers.arxiv_2501_13058.dense_open_finite_fibers_wSet_real`,
  `Papers.arxiv_2501_13058.dense_open_nonvanishing_vSet`,
  `Papers.arxiv_2501_13058.dense_open_nonvanishing_vSet_real`
* `Papers.arxiv_2501_13058.planarCayleyMengerPoly`,
  `Papers.arxiv_2501_13058.aeval_planarCayleyMengerPoly_eq_zero_of_isOnCanvas`,
  `Papers.arxiv_2501_13058.not_dvd_planarCayleyMengerPoly`
* `Papers.arxiv_2501_13058.exPerspCoord_mem`,
  `Papers.arxiv_2501_13058.generic_nonvanishing_perspectiveCoordSet`,
  `Papers.arxiv_2501_13058.perspectiveCanvasCoordSet`,
  `Papers.arxiv_2501_13058.perspectiveCanvasCoordSet_def`,
  `Papers.arxiv_2501_13058.mem_perspectiveCanvasCoordSet_iff`,
  `Papers.arxiv_2501_13058.perspectiveCanvasCoordSet_subset_perspectiveCoordSet`,
  `Papers.arxiv_2501_13058.perspectiveCanvasCoordSet_subset_vSet`,
  `Papers.arxiv_2501_13058.exPerspCanvasCoord_mem`,
  `Papers.arxiv_2501_13058.generic_nonvanishing_perspectiveCanvasCoordSet`,
  `Papers.arxiv_2501_13058.perspectiveCanvasCoordSet_nonvanish_recovers_depths_and_variety`
* `Papers.arxiv_2501_13058.so2_eq_range_rotOpticalAxis`,
  `Papers.arxiv_2501_13058.specialOrthogonalGroup_opticalAxis_eq_range_rotOpticalAxis`,
  `Papers.arxiv_2501_13058.exists_rigid_slice_3D`
-/

public section

namespace Papers.arxiv_2501_13058

open scoped RealInnerProductSpace LinearAlgebra.Projectivization Matrix
open MvPolynomial AlgebraicGeometry

/-! ### 1. Explicit coordinate identifications and graph realization of `W` (`lines 821--835`) -/

/-- Explicit identification of the 12-dimensional coordinate space `CoordVar → K` with
`K⁶ × K⁶ = ((Fin 3 → K) × (Fin 3 → K)) × ((Fin 3 → K) × (Fin 3 → K))`, separating the 3D
squared-distance invariants `(a, c)` from the 2D projective invariants `(b, d)`. -/
@[expose] def coordSpaceEquiv (K : Type*) :
    (CoordVar → K) ≃ ((Fin 3 → K) × (Fin 3 → K)) × ((Fin 3 → K) × (Fin 3 → K)) where
  toFun y := ((fun m ↦ y (.a m), fun m ↦ y (.c m)), (fun m ↦ y (.b m), fun m ↦ y (.d m)))
  invFun p := coordVal p.1.1 p.1.2 p.2.1 p.2.2
  left_inv y := funext fun v ↦ by cases v <;> rfl
  right_inv p := by
    rcases p with ⟨⟨a, c⟩, ⟨b, d⟩⟩
    rfl

/-- Evaluation of `coordSpaceEquiv K`. -/
@[simp, grind =]
theorem coordSpaceEquiv_apply (K : Type*) (y : CoordVar → K) :
    coordSpaceEquiv K y =
      ((fun m ↦ y (.a m), fun m ↦ y (.c m)), (fun m ↦ y (.b m), fun m ↦ y (.d m))) := rfl

/-- Evaluation of `(coordSpaceEquiv K).symm`. -/
@[simp, grind =]
theorem coordSpaceEquiv_symm_apply (K : Type*)
    (p : ((Fin 3 → K) × (Fin 3 → K)) × ((Fin 3 → K) × (Fin 3 → K))) :
    (coordSpaceEquiv K).symm p = coordVal p.1.1 p.1.2 p.2.1 p.2.2 := rfl

/-- Explicit identification of the 16-dimensional ambient space `FullVar → K` with
`K⁶ × K⁶ × K⁴ = ((Fin 3 → K) × (Fin 3 → K)) × ((Fin 3 → K) × (Fin 3 → K)) × (Fin 4 → K)`,
separating `(a, c)`, `(b, d)`, and the depth variables `z`. -/
@[expose] def fullSpaceEquiv (K : Type*) :
    (FullVar → K) ≃
      ((Fin 3 → K) × (Fin 3 → K)) × ((Fin 3 → K) × (Fin 3 → K)) × (Fin 4 → K) where
  toFun x :=
    (((fun m ↦ x (.coord (.a m)), fun m ↦ x (.coord (.c m))),
      (fun m ↦ x (.coord (.b m)), fun m ↦ x (.coord (.d m))),
      fun i ↦ x (.z i)))
  invFun p := fullVal p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2
  left_inv x := funext fun v ↦ by
    cases v with
    | coord w => cases w <;> rfl
    | z i => rfl
  right_inv p := by
    rcases p with ⟨⟨a, c⟩, ⟨b, d⟩, z⟩
    rfl

/-- Evaluation of `fullSpaceEquiv K`. -/
@[simp, grind =]
theorem fullSpaceEquiv_apply (K : Type*) (x : FullVar → K) :
    fullSpaceEquiv K x =
      (((fun m ↦ x (.coord (.a m)), fun m ↦ x (.coord (.c m))),
        (fun m ↦ x (.coord (.b m)), fun m ↦ x (.coord (.d m))),
        fun i ↦ x (.z i))) := rfl

/-- Evaluation of `(fullSpaceEquiv K).symm`. -/
@[simp, grind =]
theorem fullSpaceEquiv_symm_apply (K : Type*)
    (p : ((Fin 3 → K) × (Fin 3 → K)) × ((Fin 3 → K) × (Fin 3 → K)) × (Fin 4 → K)) :
    (fullSpaceEquiv K).symm p = fullVal p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2 := rfl

/-- Graph realization of `wSet K` (`lines 831--835`): `W` is the graph of the polynomial map
`(b, d, z) ↦ (a(b, d, z), c(b, d, z))` from `K¹⁰` to `K⁶`. -/
theorem wSet_eq_graph (K : Type*) [Field K] :
    wSet K = {x : FullVar → K |
      (fun m ↦ x (.coord (.a m)), fun m ↦ x (.coord (.c m))) =
        (fun m ↦ x (.coord (.b (cyclicNext m))) * x (.z (cyclicNext m).castSucc) ^ 2 +
            x (.coord (.b (cyclicPrev m))) * x (.z (cyclicPrev m).castSucc) ^ 2 -
            2 * x (.coord (.d m)) * x (.z (cyclicNext m).castSucc) * x (.z (cyclicPrev m).castSucc),
          fun m ↦ x (.z 3) ^ 2 + x (.coord (.b m)) * x (.z m.castSucc) ^ 2 -
            2 * x (.z m.castSucc) * x (.z 3))} := by
  ext x
  simp only [Set.mem_ofPred_eq, mem_wSet_iff, Prod.mk.injEq, funext_iff]

/-! ### 2. Shared nonvanishing helpers and dense open finite-fibers locus on `W` -/

/-- Every Zariski-open subset of `σ → ℝ` is Euclidean open. -/
theorem isOpen_euclidean_of_isOpen_affineZariski {σ : Type*}
    {U : Set (σ → ℝ)} (hU : @IsOpen (σ → ℝ) (affineZariskiTopology ℝ σ) U) : IsOpen U := by
  obtain ⟨I, hI⟩ := isOpen_affineZariski_iff.mp hU
  have hclosed : IsClosed Uᶜ := by
    have hzero : MvPolynomial.zeroLocus ℝ I =
        ⋂ p ∈ I, {x : σ → ℝ | MvPolynomial.aeval x p = 0} := by
      ext x
      simp [MvPolynomial.mem_zeroLocus_iff]
    rw [← hI, hzero]
    exact isClosed_biInter fun p _ ↦
      isClosed_eq (continuous_aeval p) continuous_const
  exact isClosed_compl_iff.mp hclosed

private noncomputable def nonvanishSlopeFullPoly (K : Type*) [Field K] :
    MvPolynomial FullVar K :=
  ∏ i : Fin 4, coordToFullAlgHom K (linearElimSlope K i)

private lemma aeval_nonvanishSlopeFullPoly_ne_zero {K : Type*} [Field K] (x : FullVar → K) :
    MvPolynomial.aeval x (nonvanishSlopeFullPoly K) ≠ 0 ↔
      ∀ i : Fin 4,
        evalLinearSlope i (fun m ↦ x (.coord (.a m))) (fun m ↦ x (.coord (.c m)))
          (fun m ↦ x (.coord (.b m))) (fun m ↦ x (.coord (.d m))) ≠ 0 := by
  rw [nonvanishSlopeFullPoly, map_prod, Finset.prod_ne_zero_iff]
  have hx_eq : coordVal (fun m ↦ x (.coord (.a m))) (fun m ↦ x (.coord (.c m)))
      (fun m ↦ x (.coord (.b m))) (fun m ↦ x (.coord (.d m))) = x ∘ FullVar.coord :=
    funext fun v ↦ by cases v <;> rfl
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := h i (Finset.mem_univ i)
    rwa [coordToFullAlgHom_def, MvPolynomial.aeval_rename, ← hx_eq, MvPolynomial.aeval_eq_eval,
      eval_linearElimSlope] at hi
  · rw [coordToFullAlgHom_def, MvPolynomial.aeval_rename, ← hx_eq, MvPolynomial.aeval_eq_eval,
      eval_linearElimSlope]
    exact h i

/-- Coordinate nonvanishing predicate asserting `dₘ ≠ 0`, `evalLinearSlope i ≠ 0`,
`evalLinearConst i ≠ 0`, and `evalCoeff i 2 ≠ 0` on `y : CoordVar → K`. -/
def nonvanishCoordPred {K : Type*} [Field K] (y : CoordVar → K) : Prop :=
  (∀ m : Fin 3, y (.d m) ≠ 0) ∧
    (∀ i : Fin 4,
      evalLinearSlope i (fun m ↦ y (.a m)) (fun m ↦ y (.c m))
        (fun m ↦ y (.b m)) (fun m ↦ y (.d m)) ≠ 0) ∧
    (∀ i : Fin 4,
      evalLinearConst i (fun m ↦ y (.a m)) (fun m ↦ y (.c m))
        (fun m ↦ y (.b m)) (fun m ↦ y (.d m)) ≠ 0) ∧
    (∀ i : Fin 4,
      evalCoeff i 2 (fun m ↦ y (.a m)) (fun m ↦ y (.c m))
        (fun m ↦ y (.b m)) (fun m ↦ y (.d m)) ≠ 0)

/-- Definitional unfolding of `nonvanishCoordPred`. -/
theorem nonvanishCoordPred_def {K : Type*} [Field K] (y : CoordVar → K) :
    nonvanishCoordPred y ↔
      (∀ m : Fin 3, y (.d m) ≠ 0) ∧
        (∀ i : Fin 4,
          evalLinearSlope i (fun m ↦ y (.a m)) (fun m ↦ y (.c m))
            (fun m ↦ y (.b m)) (fun m ↦ y (.d m)) ≠ 0) ∧
        (∀ i : Fin 4,
          evalLinearConst i (fun m ↦ y (.a m)) (fun m ↦ y (.c m))
            (fun m ↦ y (.b m)) (fun m ↦ y (.d m)) ≠ 0) ∧
        (∀ i : Fin 4,
          evalCoeff i 2 (fun m ↦ y (.a m)) (fun m ↦ y (.c m))
            (fun m ↦ y (.b m)) (fun m ↦ y (.d m)) ≠ 0) :=
  Iff.rfl

/-- Multivariate coordinate polynomial whose nonvanishing locus equals `nonvanishCoordPred`. -/
noncomputable def nonvanishCoordPoly (K : Type*) [Field K] :
    MvPolynomial CoordVar K :=
  (∏ m : Fin 3, MvPolynomial.X (.d m)) *
    (∏ i : Fin 4, linearElimSlope K i) *
    (∏ i : Fin 4, linearElimConst K i) *
    (∏ i : Fin 4, MvPolynomial.map (Int.castRingHom K) (coeffPoly i 2))

/-- Definitional unfolding of `nonvanishCoordPoly`. -/
theorem nonvanishCoordPoly_def (K : Type*) [Field K] :
    nonvanishCoordPoly K =
      (∏ m : Fin 3, MvPolynomial.X (.d m)) *
        (∏ i : Fin 4, linearElimSlope K i) *
        (∏ i : Fin 4, linearElimConst K i) *
        (∏ i : Fin 4, MvPolynomial.map (Int.castRingHom K) (coeffPoly i 2)) := by
  rfl

/-- Nonvanishing of `nonvanishCoordPoly K` at `y` is equivalent to `nonvanishCoordPred y`. -/
theorem aeval_nonvanishCoordPoly_ne_zero {K : Type*} [Field K] (y : CoordVar → K) :
    MvPolynomial.aeval y (nonvanishCoordPoly K) ≠ 0 ↔ nonvanishCoordPred y := by
  rw [nonvanishCoordPred_def, nonvanishCoordPoly_def, map_mul, map_mul, map_mul, map_prod,
    map_prod, map_prod, map_prod, mul_ne_zero_iff, mul_ne_zero_iff, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.prod_ne_zero_iff,
    Finset.prod_ne_zero_iff]
  have hy_eq : coordVal (fun m ↦ y (.a m)) (fun m ↦ y (.c m)) (fun m ↦ y (.b m))
      (fun m ↦ y (.d m)) = y := funext fun v ↦ by cases v <;> rfl
  have hcoeff : ∀ i : Fin 4,
      MvPolynomial.aeval y (MvPolynomial.map (Int.castRingHom K) (coeffPoly i 2)) =
        evalCoeff i 2 (fun m ↦ y (.a m)) (fun m ↦ y (.c m))
          (fun m ↦ y (.b m)) (fun m ↦ y (.d m)) := fun i ↦ by
    rw [← hy_eq, MvPolynomial.aeval_eq_eval, MvPolynomial.eval_map]
    exact aeval_coeffPoly i 2 _ _ _ _
  refine ⟨fun ⟨⟨⟨hd, hsl⟩, hco⟩, hc2⟩ ↦ ⟨fun m ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩,
    fun ⟨hd, hsl, hco, hc2⟩ ↦ ⟨⟨⟨fun m _ ↦ ?_, fun i _ ↦ ?_⟩, fun i _ ↦ ?_⟩, fun i _ ↦ ?_⟩⟩
  · have h := hd m (Finset.mem_univ m); rwa [MvPolynomial.aeval_X] at h
  · have h := hsl i (Finset.mem_univ i)
    rwa [← hy_eq, MvPolynomial.aeval_eq_eval, eval_linearElimSlope] at h
  · have h := hco i (Finset.mem_univ i)
    rwa [← hy_eq, MvPolynomial.aeval_eq_eval, eval_linearElimConst] at h
  · have h := hc2 i (Finset.mem_univ i)
    rwa [hcoeff i] at h
  · rw [MvPolynomial.aeval_X]; exact hd m
  · rw [← hy_eq, MvPolynomial.aeval_eq_eval, eval_linearElimSlope]; exact hsl i
  · rw [← hy_eq, MvPolynomial.aeval_eq_eval, eval_linearElimConst]; exact hco i
  · rw [hcoeff i]; exact hc2 i

/-- The coordinate nonvanishing locus `{y : CoordVar → K | nonvanishCoordPred y}` is Zariski
open. -/
theorem isOpen_affineZariski_nonvanishCoordPred (K : Type*) [Field K] :
    @IsOpen (CoordVar → K) (affineZariskiTopology K CoordVar) {y | nonvanishCoordPred y} := by
  have hU_eq : {y : CoordVar → K | nonvanishCoordPred y} =
      {y : CoordVar → K | MvPolynomial.aeval y (nonvanishCoordPoly K) ≠ 0} := by
    ext y
    simp only [Set.mem_ofPred_eq, aeval_nonvanishCoordPoly_ne_zero]
  rw [hU_eq]
  exact isOpen_affineZariski_basicOpen (nonvanishCoordPoly K)

/-- The coordinate nonvanishing locus `{y : CoordVar → ℝ | nonvanishCoordPred y}` is Euclidean
open. -/
theorem isOpen_euclidean_nonvanishCoordPred :
    IsOpen {y : CoordVar → ℝ | nonvanishCoordPred y} := by
  exact isOpen_euclidean_of_isOpen_affineZariski (isOpen_affineZariski_nonvanishCoordPred ℝ)

/-- Explicit point in `FullVar → K` realizing Example 5.3 over any field `K`. -/
noncomputable def exFullPoint (K : Type*) [Field K] : FullVar → K :=
  fullVal (fun m ↦ (exA m : K)) (fun m ↦ (exC m : K))
    (fun m ↦ (exB m : K)) (fun m ↦ (exD m : K))
    (fun i ↦ ((![1, 5 / 3, 4 / 3, 3] : Fin 4 → ℚ) i : K))

/-- Definitional unfolding of `exFullPoint`. -/
theorem exFullPoint_def (K : Type*) [Field K] :
    exFullPoint K =
      fullVal (fun m ↦ (exA m : K)) (fun m ↦ (exC m : K))
        (fun m ↦ (exB m : K)) (fun m ↦ (exD m : K))
        (fun i ↦ ((![1, 5 / 3, 4 / 3, 3] : Fin 4 → ℚ) i : K)) := by
  rfl

/-- Over any characteristic-`0` field `K`, `exFullPoint K` belongs to `wSet K`. -/
theorem exFullPoint_mem_wSet (K : Type*) [Field K] [CharZero K] :
    exFullPoint K ∈ wSet K := by
  rw [exFullPoint_def, mem_wSet_iff]
  simp only [fullVal_coord, coordVal_a, coordVal_c, coordVal_b, coordVal_d, fullVal_z]
  refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩ <;>
    fin_cases m <;> norm_num [exA_def, exB_def, exC_def, exD_def]

/-- Over any characteristic-`0` field `K`, `projToCoord (exFullPoint K)` avoids the vanishing locus
of `nonvanishCoordPoly K`. -/
theorem exCoordPoint_mem_nonvanish (K : Type*) [Field K] [CharZero K] :
    MvPolynomial.aeval (projToCoord (exFullPoint K)) (nonvanishCoordPoly K) ≠ 0 := by
  rw [aeval_nonvanishCoordPoly_ne_zero, nonvanishCoordPred_def]
  simp only [projToCoord_def, exFullPoint_def, fullVal_coord, coordVal_a, coordVal_c, coordVal_b,
    coordVal_d]
  refine ⟨fun m ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [exD_def]; fin_cases m <;> norm_num
  · change evalLinearSlope i (Rat.castHom K ∘ exA) (Rat.castHom K ∘ exC)
        (Rat.castHom K ∘ exB) (Rat.castHom K ∘ exD) ≠ 0
    rw [← map_evalLinearSlope]
    exact (Rat.cast_ne_zero (α := K)).mpr (evalLinearSlope_ex_ne_zero i)
  · change evalLinearConst i (Rat.castHom K ∘ exA) (Rat.castHom K ∘ exC)
        (Rat.castHom K ∘ exB) (Rat.castHom K ∘ exD) ≠ 0
    rw [← map_evalLinearConst]
    exact (Rat.cast_ne_zero (α := K)).mpr (evalLinearConst_ex_ne_zero i)
  · change evalCoeff i 2 (Rat.castHom K ∘ exA) (Rat.castHom K ∘ exC)
        (Rat.castHom K ∘ exB) (Rat.castHom K ∘ exD) ≠ 0
    rw [← map_evalCoeff]
    exact (Rat.cast_ne_zero (α := K)).mpr (evalCoeff_two_ex_ne_zero i)

private lemma fiber_finite_of_aeval_slope_ne_zero {K : Type*} [Field K]
    {x : FullVar → K} (hx : MvPolynomial.aeval x (nonvanishSlopeFullPoly K) ≠ 0) :
    {x' ∈ wSet K | projToCoord x' = projToCoord x}.Finite ∧
      Nat.card {x' ∈ wSet K | projToCoord x' = projToCoord x} ≤ 16 := by
  have hsl := (aeval_nonvanishSlopeFullPoly_ne_zero x).mp hx
  have hproj : projToCoord x = coordVal (fun m ↦ x (.coord (.a m)))
      (fun m ↦ x (.coord (.c m))) (fun m ↦ x (.coord (.b m))) (fun m ↦ x (.coord (.d m))) := by
    funext v; rw [projToCoord_def]; cases v <;> rfl
  rw [hproj]
  exact fiber_vSet_finite_of_linearSlope_ne_zero hsl

/-- Zariski open and Zariski dense finite-fibers locus on `wSet K` (`lines 839--841`): over any
field `K` of characteristic `0`, there exists a Zariski open subset `U` whose trace on `wSet K` is
Zariski open and Zariski dense in `wSet K`, and above every `x ∈ U ∩ wSet K` the fiber of
`projToCoord : wSet K → vSet K` is finite of cardinality at most `16`. -/
theorem dense_open_finite_fibers_wSet (K : Type*) [Field K] [CharZero K] :
    ∃ U : Set (FullVar → K),
      @IsOpen {x // x ∈ wSet K}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K FullVar))
        {x : {x // x ∈ wSet K} | x.1 ∈ U} ∧
      @Dense {x // x ∈ wSet K}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K FullVar))
        {x : {x // x ∈ wSet K} | x.1 ∈ U} ∧
      ∀ x ∈ U ∩ wSet K,
        {x' ∈ wSet K | projToCoord x' = projToCoord x}.Finite ∧
          Nat.card {x' ∈ wSet K | projToCoord x' = projToCoord x} ≤ 16 := by
  let _ : TopologicalSpace (FullVar → K) := affineZariskiTopology K FullVar
  let U : Set (FullVar → K) :=
    {x : FullVar → K | MvPolynomial.aeval x (nonvanishSlopeFullPoly K) ≠ 0}
  have hU_open : IsOpen U := isOpen_affineZariski_basicOpen (nonvanishSlopeFullPoly K)
  have hU_sub_open : IsOpen {x : {x // x ∈ wSet K} | x.1 ∈ U} :=
    hU_open.preimage continuous_subtype_val
  have hex_mem : exFullPoint K ∈ U := by
    rw [Set.mem_ofPred_eq, aeval_nonvanishSlopeFullPoly_ne_zero]
    have h21 := ((aeval_nonvanishCoordPoly_ne_zero (projToCoord (exFullPoint K))).mp
      (exCoordPoint_mem_nonvanish K)).2.1
    simpa only [projToCoord_def] using h21
  have hpre : PreirreducibleSpace {x // x ∈ wSet K} :=
    Subtype.preirreducibleSpace (isIrreducible_affineZariski_wSet K).isPreirreducible
  exact ⟨U, hU_sub_open, hU_sub_open.dense ⟨⟨exFullPoint K, exFullPoint_mem_wSet K⟩, hex_mem⟩,
    fun x ⟨hxU, _⟩ ↦ fiber_finite_of_aeval_slope_ne_zero hxU⟩

/-- Euclidean open and Euclidean dense finite-fibers locus on `{x : FullVar → ℝ // x ∈ wSet ℝ}`
(`lines 839--841`). -/
theorem dense_open_finite_fibers_wSet_real :
    ∃ U : Set (FullVar → ℝ),
      IsOpen {x : {x // x ∈ wSet ℝ} | x.1 ∈ U} ∧
      Dense {x : {x // x ∈ wSet ℝ} | x.1 ∈ U} ∧
      ∀ x ∈ U ∩ wSet ℝ,
        {x' ∈ wSet ℝ | projToCoord x' = projToCoord x}.Finite ∧
          Nat.card {x' ∈ wSet ℝ | projToCoord x' = projToCoord x} ≤ 16 := by
  let U : Set (FullVar → ℝ) :=
    {x : FullVar → ℝ | MvPolynomial.aeval x (nonvanishSlopeFullPoly ℝ) ≠ 0}
  have hU_sub_open : IsOpen {x : {x // x ∈ wSet ℝ} | x.1 ∈ U} :=
    (isOpen_euclidean_of_isOpen_affineZariski
      (isOpen_affineZariski_basicOpen (nonvanishSlopeFullPoly ℝ))).preimage
      continuous_subtype_val
  let bP : Fin 3 → MvPolynomial (Fin 10) ℝ := fun m ↦ MvPolynomial.X ⟨m.val, by omega⟩
  let dP : Fin 3 → MvPolynomial (Fin 10) ℝ := fun m ↦ MvPolynomial.X ⟨m.val + 3, by omega⟩
  let zP : Fin 4 → MvPolynomial (Fin 10) ℝ := fun i ↦ MvPolynomial.X ⟨i.val + 6, by omega⟩
  let φ : FullVar → MvPolynomial (Fin 10) ℝ := fun
    | .coord (.b m) => bP m
    | .coord (.d m) => dP m
    | .z i => zP i
    | .coord (.a m) =>
        bP (cyclicNext m) * zP (cyclicNext m).castSucc ^ 2 +
          bP (cyclicPrev m) * zP (cyclicPrev m).castSucc ^ 2 -
          2 * dP m * zP (cyclicNext m).castSucc * zP (cyclicPrev m).castSucc
    | .coord (.c m) => zP 3 ^ 2 + bP m * zP m.castSucc ^ 2 - 2 * zP m.castSucc * zP 3
  let g : (Fin 10 → ℝ) → {x : FullVar → ℝ // x ∈ wSet ℝ} := fun u ↦
    ⟨fun v ↦ MvPolynomial.aeval u (φ v), by
      rw [mem_wSet_iff]
      refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩ <;>
        simp only [φ, bP, dP, zP, map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_X,
          map_ofNat, Fin.val_castSucc]⟩
  have hg_cont : Continuous g :=
    Continuous.subtype_mk (continuous_pi fun v ↦ continuous_aeval (φ v)) _
  have hg_surj : Function.Surjective g := by
    rintro ⟨x, hx⟩
    obtain ⟨ha, hc⟩ := (mem_wSet_iff x).mp hx
    let u : Fin 10 → ℝ := fun k ↦
      if h0 : k.val < 3 then x (.coord (.b ⟨k.val, h0⟩))
      else if h1 : k.val < 6 then x (.coord (.d ⟨k.val - 3, by omega⟩))
      else x (.z ⟨k.val - 6, by omega⟩)
    refine ⟨u, Subtype.ext (funext fun v ↦ ?_)⟩
    cases v with
    | z i => fin_cases i <;> simp [g, φ, zP, u]
    | coord w =>
        cases w with
        | b m => fin_cases m <;> simp [g, φ, bP, u]
        | d m => fin_cases m <;> simp [g, φ, dP, u]
        | a m =>
            change MvPolynomial.aeval u (φ (.coord (.a m))) = x (.coord (.a m))
            rw [ha m]; fin_cases m <;>
              simp [φ, bP, dP, zP, u, cyclicNext_zero, cyclicNext_one, cyclicNext_two,
                cyclicPrev_zero, cyclicPrev_one, cyclicPrev_two]
        | c m =>
            change MvPolynomial.aeval u (φ (.coord (.c m))) = x (.coord (.c m))
            rw [hc m]; fin_cases m <;> simp [φ, bP, zP, u]
  let P10 : MvPolynomial (Fin 10) ℝ := MvPolynomial.aeval φ (nonvanishSlopeFullPoly ℝ)
  have hpre_eq : g ⁻¹' {x : {x // x ∈ wSet ℝ} | x.1 ∈ U} =
      {u : Fin 10 → ℝ | MvPolynomial.aeval u P10 ≠ 0} := by
    ext u
    have hae : MvPolynomial.aeval (MvPolynomial.aeval u ∘ φ) (nonvanishSlopeFullPoly ℝ) =
        MvPolynomial.aeval u P10 :=
      (DFunLike.congr_fun
        (MvPolynomial.comp_aeval (R := ℝ) φ (MvPolynomial.aeval u))
        (nonvanishSlopeFullPoly ℝ)).symm
    exact iff_of_eq (congrArg (· ≠ 0) hae)
  obtain ⟨u₀, hu₀⟩ := hg_surj ⟨exFullPoint ℝ, exFullPoint_mem_wSet ℝ⟩
  have hP10_ne : P10 ≠ 0 := by
    intro h0
    have hex : u₀ ∈ g ⁻¹' {x : {x // x ∈ wSet ℝ} | x.1 ∈ U} := by
      rw [Set.mem_preimage, hu₀, Set.mem_ofPred_eq]
      dsimp only [U, Set.mem_ofPred_eq]
      rw [aeval_nonvanishSlopeFullPoly_ne_zero]
      have h21 := ((aeval_nonvanishCoordPoly_ne_zero (projToCoord (exFullPoint ℝ))).mp
        (exCoordPoint_mem_nonvanish ℝ)).2.1
      simpa only [projToCoord_def] using h21
    rw [hpre_eq, h0, Set.mem_ofPred_eq, map_zero] at hex
    exact hex rfl
  have hU_sub_dense : Dense {x : {x // x ∈ wSet ℝ} | x.1 ∈ U} := by
    rw [← Set.image_preimage_eq {x : {x // x ∈ wSet ℝ} | x.1 ∈ U} hg_surj, hpre_eq]
    exact hg_surj.denseRange.dense_image hg_cont (open_dense_aeval_ne_zero hP10_ne).2.1
  exact ⟨U, hU_sub_open, hU_sub_dense, fun x ⟨hxU, _⟩ ↦ fiber_finite_of_aeval_slope_ne_zero hxU⟩

/-! ### 3. Zariski and Euclidean open-dense nonvanishing directly on `vSet` -/

/-- Zariski open and Zariski dense nonvanishing directly on `{y : CoordVar → K // y ∈ vSet K}`
(`lines 596--597, 756--760`). -/
theorem dense_open_nonvanishing_vSet (K : Type*) [Field K] [CharZero K] :
    let V0 := {y : {y // y ∈ vSet K} |
      let a m := y.1 (.a m)
      let c m := y.1 (.c m)
      let b m := y.1 (.b m)
      let d m := y.1 (.d m)
      (∀ m, d m ≠ 0) ∧ (∀ i, evalLinearSlope i a c b d ≠ 0) ∧
        (∀ i, evalLinearConst i a c b d ≠ 0) ∧ (∀ i, evalCoeff i 2 a c b d ≠ 0)}
    @IsOpen {y // y ∈ vSet K}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K CoordVar)) V0 ∧
      @Dense {y // y ∈ vSet K}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K CoordVar)) V0 := by
  intro V0
  let _ : TopologicalSpace (CoordVar → K) := affineZariskiTopology K CoordVar
  let U : Set (CoordVar → K) := {y : CoordVar → K | nonvanishCoordPred y}
  have hV0_eq : V0 = Subtype.val ⁻¹' U := rfl
  have hV0_open : IsOpen V0 := by
    rw [hV0_eq]
    exact (isOpen_affineZariski_nonvanishCoordPred K).preimage continuous_subtype_val
  have hyEx_mem : projToCoord (exFullPoint K) ∈ vSet K := by
    rw [vSet_def]; exact ⟨exFullPoint K, exFullPoint_mem_wSet K, rfl⟩
  have hpre : PreirreducibleSpace {y // y ∈ vSet K} :=
    Subtype.preirreducibleSpace (isIrreducible_affineZariski_vSet K).isPreirreducible
  have hV0_dense : Dense V0 := by
    refine hV0_open.dense ⟨⟨projToCoord (exFullPoint K), hyEx_mem⟩, ?_⟩
    rw [hV0_eq, Set.mem_preimage, Set.mem_ofPred_eq, ← aeval_nonvanishCoordPoly_ne_zero]
    exact exCoordPoint_mem_nonvanish K
  exact ⟨hV0_open, hV0_dense⟩

/-- Euclidean open and Euclidean dense nonvanishing directly on `{y : CoordVar → ℝ // y ∈ vSet ℝ}`
(`lines 596--597, 756--760`). -/
theorem dense_open_nonvanishing_vSet_real :
    let V0 := {y : {y // y ∈ vSet ℝ} |
      let a m := y.1 (.a m)
      let c m := y.1 (.c m)
      let b m := y.1 (.b m)
      let d m := y.1 (.d m)
      (∀ m, d m ≠ 0) ∧ (∀ i, evalLinearSlope i a c b d ≠ 0) ∧
        (∀ i, evalLinearConst i a c b d ≠ 0) ∧ (∀ i, evalCoeff i 2 a c b d ≠ 0)}
    IsOpen V0 ∧ Dense V0 := by
  intro V0
  let U : Set (CoordVar → ℝ) := {y : CoordVar → ℝ | nonvanishCoordPred y}
  have hV0_eq : V0 = Subtype.val ⁻¹' U := rfl
  have hV0_open : IsOpen V0 := by
    rw [hV0_eq]
    exact isOpen_euclidean_nonvanishCoordPred.preimage continuous_subtype_val
  let g : (Fin 10 → ℝ) → {y : CoordVar → ℝ // y ∈ vSet ℝ} := fun u ↦
    ⟨fun j ↦ MvPolynomial.aeval u (coordFromParamPoly ℝ j), by
      rw [← range_coordFromParamPoly_eq_vSet ℝ]; exact ⟨u, rfl⟩⟩
  have hg_cont : Continuous g :=
    Continuous.subtype_mk (continuous_pi fun j ↦ continuous_aeval (coordFromParamPoly ℝ j)) _
  have hg_surj : Function.Surjective g := by
    rintro ⟨y, hy⟩
    rw [← range_coordFromParamPoly_eq_vSet ℝ] at hy
    rcases hy with ⟨u, rfl⟩
    exact ⟨u, rfl⟩
  let Q10 : MvPolynomial (Fin 10) ℝ :=
    MvPolynomial.aeval (coordFromParamPoly ℝ) (nonvanishCoordPoly ℝ)
  have hpre_eq : g ⁻¹' V0 = {u : Fin 10 → ℝ | MvPolynomial.aeval u Q10 ≠ 0} := by
    ext u
    rw [Set.mem_preimage, hV0_eq, Set.mem_preimage, Set.mem_ofPred_eq,
      ← aeval_nonvanishCoordPoly_ne_zero, Set.mem_ofPred_eq]
    have hcomp : MvPolynomial.aeval (MvPolynomial.aeval u ∘ coordFromParamPoly ℝ)
        (nonvanishCoordPoly ℝ) = MvPolynomial.aeval u Q10 :=
      (DFunLike.congr_fun
        (MvPolynomial.comp_aeval (R := ℝ) (coordFromParamPoly ℝ) (MvPolynomial.aeval u))
        (nonvanishCoordPoly ℝ)).symm
    exact iff_of_eq (congrArg (· ≠ 0) hcomp)
  have hyEx_mem : projToCoord (exFullPoint ℝ) ∈ vSet ℝ := by
    rw [vSet_def]; exact ⟨exFullPoint ℝ, exFullPoint_mem_wSet ℝ, rfl⟩
  obtain ⟨u₀, hu₀⟩ := hg_surj ⟨projToCoord (exFullPoint ℝ), hyEx_mem⟩
  have hQ10_ne : Q10 ≠ 0 := by
    intro h0
    have hex : u₀ ∈ g ⁻¹' V0 := by
      rw [Set.mem_preimage, hu₀, hV0_eq, Set.mem_preimage, Set.mem_ofPred_eq,
        ← aeval_nonvanishCoordPoly_ne_zero]
      exact exCoordPoint_mem_nonvanish ℝ
    rw [hpre_eq, h0, Set.mem_ofPred_eq, map_zero] at hex
    exact hex rfl
  have hV0_dense : Dense V0 := by
    rw [← Set.image_preimage_eq V0 hg_surj, hpre_eq]
    exact hg_surj.denseRange.dense_image hg_cont (open_dense_aeval_ne_zero hQ10_ne).2.1
  exact ⟨hV0_open, hV0_dense⟩

/-! ### 4. Planar Cayley--Menger polynomial and non-divisibility (`lines 852--864`) -/

/-- Multivariate polynomial `planarCayleyMengerPoly R : MvPolynomial CoordVar R` given by the
determinant of the `5 × 5` planar Cayley--Menger matrix in `(b₀, b₁, b₂, d₀, d₁, d₂)`. -/
noncomputable def planarCayleyMengerPoly (R : Type*) [CommRing R] : MvPolynomial CoordVar R :=
  (Matrix.of (α := MvPolynomial CoordVar R) fun i j : Fin 5 ↦
    match i.val, j.val with
    | 0, 1 | 1, 0 => X (.b 0) + X (.b 1) - 2 * X (.d 2)
    | 0, 2 | 2, 0 => X (.b 0) + X (.b 2) - 2 * X (.d 1)
    | 1, 2 | 2, 1 => X (.b 1) + X (.b 2) - 2 * X (.d 0)
    | 0, 3 | 3, 0 => X (.b 0) - 1
    | 1, 3 | 3, 1 => X (.b 1) - 1
    | 2, 3 | 3, 2 => X (.b 2) - 1
    | 4, 4 => 0
    | 4, _ | _, 4 => 1
    | _, _ => 0).det

/-- Definitional unfolding of `planarCayleyMengerPoly`. -/
theorem planarCayleyMengerPoly_def (R : Type*) [CommRing R] :
    planarCayleyMengerPoly R =
      (Matrix.of (α := MvPolynomial CoordVar R) fun i j : Fin 5 ↦
        match i.val, j.val with
        | 0, 1 | 1, 0 => X (.b 0) + X (.b 1) - 2 * X (.d 2)
        | 0, 2 | 2, 0 => X (.b 0) + X (.b 2) - 2 * X (.d 1)
        | 1, 2 | 2, 1 => X (.b 1) + X (.b 2) - 2 * X (.d 0)
        | 0, 3 | 3, 0 => X (.b 0) - 1
        | 1, 3 | 3, 1 => X (.b 1) - 1
        | 2, 3 | 3, 2 => X (.b 2) - 1
        | 4, 4 => 0
        | 4, _ | _, 4 => 1
        | _, _ => 0).det := by
  unfold planarCayleyMengerPoly
  rfl

/-- Evaluating `planarCayleyMengerPoly ℝ` at `coordVal a c b d` yields
`(planarCayleyMengerMatrix b d).det`. -/
theorem aeval_planarCayleyMengerPoly (a c b d : Fin 3 → ℝ) :
    MvPolynomial.aeval (coordVal a c b d) (planarCayleyMengerPoly ℝ) =
      (planarCayleyMengerMatrix b d).det := by
  rw [planarCayleyMengerPoly_def, AlgHom.map_det]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.of_apply, planarCayleyMengerMatrix_def, coordVal_b, coordVal_d]

/-- Vanishing of `planarCayleyMengerPoly ℝ` on every `z = 1` canvas configuration
(`lines 856--858`). -/
theorem aeval_planarCayleyMengerPoly_eq_zero_of_isOnCanvas (P pOrig : Fin 4 → Euc3)
    (hpOrig : ∀ i : Fin 4, IsOnCanvas (pOrig i))
    (hno : ∀ i : Fin 4, ⟪pOrig i, pOrig 3⟫ ≠ 0) :
    MvPolynomial.aeval (coordVal (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig))
      (planarCayleyMengerPoly ℝ) = 0 := by
  rw [aeval_planarCayleyMengerPoly]
  let L : Fin 4 → ℙ ℝ Euc3 := fun i ↦ Projectivization.mk ℝ (pOrig i) (hpOrig i).ne_zero
  have hnoL : IsNonOrthogonalLines L := fun i ↦
    (nonOrthogonalLine_mk_iff (hpOrig i).ne_zero (hpOrig 3).ne_zero).mpr (hno i)
  have hb : canvasB pOrig = linesB L :=
    funext fun m ↦ canvasB_eq_linesB pOrig (fun k ↦ (hpOrig k).ne_zero) m
  have hd : canvasD pOrig = linesD L :=
    funext fun m ↦ canvasD_eq_linesD pOrig (fun k ↦ (hpOrig k).ne_zero) m
  rw [hb, hd]
  exact planarCayleyMengerDet_eq_zero L hnoL

/-- Remark (`lines 852--864`): none of the linear elimination slopes `linearElimSlope ℝ i`,
linear elimination constants `linearElimConst ℝ i`, or quadratic elimination coefficients
`MvPolynomial.map (Int.castRingHom ℝ) (coeffPoly i j)` is divisible by `planarCayleyMengerPoly ℝ`
in `MvPolynomial CoordVar ℝ`. -/
theorem not_dvd_planarCayleyMengerPoly (i : Fin 4) (j : Fin 3) :
    ¬ (planarCayleyMengerPoly ℝ ∣ linearElimSlope ℝ i) ∧
    ¬ (planarCayleyMengerPoly ℝ ∣ linearElimConst ℝ i) ∧
    ¬ (planarCayleyMengerPoly ℝ ∣
      MvPolynomial.map (Int.castRingHom ℝ) (coeffPoly i j)) := by
  let yEx : CoordVar → ℝ := coordVal (ptsA exampleP3D) (ptsC exampleP3D)
    (canvasB examplePCanvas) (canvasD examplePCanvas)
  have hcm0 : MvPolynomial.aeval yEx (planarCayleyMengerPoly ℝ) = 0 :=
    aeval_planarCayleyMengerPoly_eq_zero_of_isOnCanvas exampleP3D examplePCanvas
      examplePCanvas_isOnCanvas examplePCanvas_inner_three_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨Q, hQ⟩
    have hev := congrArg (MvPolynomial.aeval yEx) hQ
    rw [map_mul, hcm0, zero_mul, MvPolynomial.aeval_eq_eval, eval_linearElimSlope] at hev
    exact example_satisfiesVarietyConstraints.2.1 i hev
  · rintro ⟨Q, hQ⟩
    have hev := congrArg (MvPolynomial.aeval yEx) hQ
    rw [map_mul, hcm0, zero_mul, MvPolynomial.aeval_eq_eval, eval_linearElimConst] at hev
    exact example_satisfiesVarietyConstraints.2.2.1 i hev
  · rintro ⟨Q, hQ⟩
    have hev := congrArg (MvPolynomial.aeval yEx) hQ
    rw [map_mul, hcm0, zero_mul] at hev
    have hyEx_rat : ∀ v : CoordVar, yEx v = ((coordVal exA exC exB exD v : ℚ) : ℝ) := fun v ↦ by
      cases v <;>
        simp [yEx, ptsA_exampleP3D, ptsC_exampleP3D, canvasB_examplePCanvas, canvasD_examplePCanvas]
    have hev_rat :
        MvPolynomial.aeval yEx (MvPolynomial.map (Int.castRingHom ℝ) (coeffPoly i j)) =
          ((MvPolynomial.aeval (coordVal exA exC exB exD) (coeffPoly i j) : ℚ) : ℝ) := by
      induction (coeffPoly i j) using MvPolynomial.induction_on with
      | C n => simp
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p v hp => simp [map_mul, MvPolynomial.map_X, hp, hyEx_rat v]
    rw [hev_rat, aeval_coeffPoly, evalCoeff_ex i j] at hev
    fin_cases i <;> fin_cases j <;> norm_num at hev

/-! ### 5. Generic nonvanishing on `perspectiveCoordSet` and `perspectiveCanvasCoordSet` -/

private lemma dense_affineZariski_subtype_of_dense {σ : Type*}
    {S A : Set (σ → ℝ)} (hDense : Dense {x : {x : σ → ℝ // x ∈ S} | x.1 ∈ A}) :
    @Dense {x : σ → ℝ // x ∈ S}
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℝ σ))
      {x : {x : σ → ℝ // x ∈ S} | x.1 ∈ A} := by
  rw [@dense_iff_inter_open _ (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℝ σ))]
  intro U hU hUne
  rcases (isOpen_induced_iff (t := affineZariskiTopology ℝ σ) (f := Subtype.val)).mp hU with
    ⟨V, hV_zar, rfl⟩
  exact hDense.inter_open_nonempty _
    ((isOpen_euclidean_of_isOpen_affineZariski hV_zar).preimage continuous_subtype_val) hUne

/-- The worked example coordinate tuple `projToCoord (exFullPoint ℝ)` lies in
`perspectiveCoordSet`. -/
theorem exPerspCoord_mem : projToCoord (exFullPoint ℝ) ∈ perspectiveCoordSet := by
  obtain ⟨T, hT, hfront⟩ := example_exists_rigid_transform
  refine ⟨exampleP3D, exampleLines, T, exampleLines_isNonOrthogonalLines, ?_, ?_, ?_⟩
  · intro i h0; have hpos := hfront i; simp [h0] at hpos
  · intro i
    rw [exampleLines_eq_mk_canvas i, Projectivization.submodule_mk,
      Submodule.mem_span_singleton]
    exact ⟨exampleZOrig i, (hT i).symm⟩
  · ext v
    rw [projToCoord_def, exFullPoint_def, fullVal_coord]
    cases v with
    | a _ => simp [ptsA_exampleP3D] | c _ => simp [ptsC_exampleP3D]
    | b _ => simp [linesB_exampleLines] | d _ => simp [linesD_exampleLines]

private noncomputable def perspCanvasFromTen (u : Fin 10 → ℝ) : Fin 4 → Euc3
  | 0 => WithLp.toLp 2 ![u 0, u 1, 1]
  | 1 => WithLp.toLp 2 ![u 2, u 3, 1]
  | 2 => WithLp.toLp 2 ![u 4, u 5, 1]
  | 3 => opticalAxis

private lemma perspCanvasFromTen_isOnCanvas (u : Fin 10 → ℝ) (i : Fin 4) :
    IsOnCanvas (perspCanvasFromTen u i) := by fin_cases i <;> rfl

private noncomputable def perspParamPoly : CoordVar → MvPolynomial (Fin 10) ℝ
  | .b m =>
      MvPolynomial.X ⟨2 * m.val, by omega⟩ ^ 2 +
        MvPolynomial.X ⟨2 * m.val + 1, by omega⟩ ^ 2 + 1
  | .d m =>
      MvPolynomial.X ⟨2 * (cyclicNext m).val, by omega⟩ *
          MvPolynomial.X ⟨2 * (cyclicPrev m).val, by omega⟩ +
        MvPolynomial.X ⟨2 * (cyclicNext m).val + 1, by omega⟩ *
          MvPolynomial.X ⟨2 * (cyclicPrev m).val + 1, by omega⟩ + 1
  | .a m =>
      let bJ := MvPolynomial.X (R := ℝ) ⟨2 * (cyclicNext m).val, by omega⟩ ^ 2 +
        MvPolynomial.X ⟨2 * (cyclicNext m).val + 1, by omega⟩ ^ 2 + 1
      let bK := MvPolynomial.X (R := ℝ) ⟨2 * (cyclicPrev m).val, by omega⟩ ^ 2 +
        MvPolynomial.X ⟨2 * (cyclicPrev m).val + 1, by omega⟩ ^ 2 + 1
      let dI := MvPolynomial.X (R := ℝ) ⟨2 * (cyclicNext m).val, by omega⟩ *
          MvPolynomial.X ⟨2 * (cyclicPrev m).val, by omega⟩ +
        MvPolynomial.X ⟨2 * (cyclicNext m).val + 1, by omega⟩ *
          MvPolynomial.X ⟨2 * (cyclicPrev m).val + 1, by omega⟩ + 1
      let zJ : MvPolynomial (Fin 10) ℝ := MvPolynomial.X ⟨(cyclicNext m).val + 6, by omega⟩
      let zK : MvPolynomial (Fin 10) ℝ := MvPolynomial.X ⟨(cyclicPrev m).val + 6, by omega⟩
      bJ * zJ ^ 2 + bK * zK ^ 2 - 2 * dI * zJ * zK
  | .c m =>
      let bI := MvPolynomial.X (R := ℝ) ⟨2 * m.val, by omega⟩ ^ 2 +
        MvPolynomial.X ⟨2 * m.val + 1, by omega⟩ ^ 2 + 1
      let zI : MvPolynomial (Fin 10) ℝ := MvPolynomial.X ⟨m.val + 6, by omega⟩
      let z3 : MvPolynomial (Fin 10) ℝ := MvPolynomial.X 9
      z3 ^ 2 + bI * zI ^ 2 - 2 * zI * z3

private lemma aeval_perspParamPoly_b (u : Fin 10 → ℝ) (m : Fin 3) :
    MvPolynomial.aeval u (perspParamPoly (.b m)) =
      ⟪perspCanvasFromTen u m.castSucc, perspCanvasFromTen u m.castSucc⟫ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  fin_cases m <;> simp [perspParamPoly, perspCanvasFromTen]

private lemma aeval_perspParamPoly_d (u : Fin 10 → ℝ) (m : Fin 3) :
    MvPolynomial.aeval u (perspParamPoly (.d m)) =
      ⟪perspCanvasFromTen u (cyclicNext m).castSucc,
        perspCanvasFromTen u (cyclicPrev m).castSucc⟫ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  fin_cases m <;>
    simp [perspParamPoly, perspCanvasFromTen, cyclicNext_zero, cyclicNext_one, cyclicNext_two,
      cyclicPrev_zero, cyclicPrev_one, cyclicPrev_two] <;> ring

private lemma aeval_perspParamPoly_eq_coordVal (u : Fin 10 → ℝ) :
    let p := perspCanvasFromTen u
    let z : Fin 4 → ℝ := fun i ↦ u ⟨i.val + 6, by omega⟩
    let P : Fin 4 → Euc3 := fun i ↦ z i • p i
    let L : Fin 4 → ℙ ℝ Euc3 :=
      fun i ↦ Projectivization.mk ℝ (p i) (perspCanvasFromTen_isOnCanvas u i).ne_zero
    (fun v ↦ MvPolynomial.aeval u (perspParamPoly v)) =
      coordVal (ptsA P) (ptsC P) (linesB L) (linesD L) := by
  intro p z P L
  have hp : ∀ k : Fin 4, IsOnCanvas (p k) := perspCanvasFromTen_isOnCanvas u
  have hp3 : p 3 = opticalAxis := rfl
  have hb : ∀ m : Fin 3, MvPolynomial.aeval u (perspParamPoly (.b m)) = linesB L m := fun m ↦ by
    rw [aeval_perspParamPoly_b, linesB_of_canvas_normalized p hp hp3 m]
  have hd : ∀ m : Fin 3, MvPolynomial.aeval u (perspParamPoly (.d m)) = linesD L m := fun m ↦ by
    rw [aeval_perspParamPoly_d, linesD_of_canvas_normalized p hp hp3 m]
  have hinc : SatisfiesIncidence (ptsA P) (ptsC P) (linesB L) (linesD L) z :=
    (satisfiesIncidence_iff_dist_sq_eq P p hp hp3 z).mpr (fun _ _ ↦ rfl)
  ext v
  cases v with
  | b m => simp [hb m]
  | d m => simp [hd m]
  | a m =>
      rw [coordVal_a, hinc.1 m, ← hb (cyclicNext m), ← hb (cyclicPrev m), ← hd m]
      simp [perspParamPoly, z, Fin.val_castSucc]
  | c m =>
      rw [coordVal_c, hinc.2 m, ← hb m]
      simp [perspParamPoly, z, Fin.val_castSucc, show (9 : Fin 10) = ⟨3 + 6, by omega⟩ from rfl]

/-- Zariski and Euclidean open-dense nonvanishing of `nonvanishCoordPred` directly inside
`perspectiveCoordSet` (`lines 596--597, 756--760`). -/
theorem generic_nonvanishing_perspectiveCoordSet :
    let P0 : Set {y : CoordVar → ℝ // y ∈ perspectiveCoordSet} :=
      {y : {y : CoordVar → ℝ // y ∈ perspectiveCoordSet} | nonvanishCoordPred y.1}
    ⟨projToCoord (exFullPoint ℝ), exPerspCoord_mem⟩ ∈ P0 ∧
      IsOpen P0 ∧ Dense P0 ∧
      @IsOpen {y : CoordVar → ℝ // y ∈ perspectiveCoordSet}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℝ CoordVar)) P0 ∧
      @Dense {y : CoordVar → ℝ // y ∈ perspectiveCoordSet}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℝ CoordVar)) P0 := by
  intro P0
  have hex_mem : ⟨projToCoord (exFullPoint ℝ), exPerspCoord_mem⟩ ∈ P0 := by
    rw [Set.mem_ofPred_eq, ← aeval_nonvanishCoordPoly_ne_zero]; exact exCoordPoint_mem_nonvanish ℝ
  have hP0_euc_open : IsOpen P0 :=
    isOpen_euclidean_nonvanishCoordPred.preimage continuous_subtype_val
  have hP0_zar_open :
      @IsOpen {y : CoordVar → ℝ // y ∈ perspectiveCoordSet}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℝ CoordVar)) P0 := by
    let _ : TopologicalSpace (CoordVar → ℝ) := affineZariskiTopology ℝ CoordVar
    exact (isOpen_affineZariski_nonvanishCoordPred ℝ).preimage continuous_subtype_val
  let D10 : Set (Fin 10 → ℝ) := {u : Fin 10 → ℝ | ∀ i : Fin 4, u ⟨i.val + 6, by omega⟩ ≠ 0}
  have hD10_open : IsOpen D10 := by
    have hset : D10 = ⋂ i : Fin 4, {u : Fin 10 → ℝ | u ⟨i.val + 6, by omega⟩ ≠ 0} := by
      ext u; simp [D10]
    rw [hset]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_ne_fun (continuous_apply (⟨i.val + 6, by omega⟩ : Fin 10)) continuous_const
  let Φ : {u : Fin 10 → ℝ // u ∈ D10} → {y : CoordVar → ℝ // y ∈ perspectiveCoordSet} :=
    fun u ↦
      ⟨fun v ↦ MvPolynomial.aeval u.1 (perspParamPoly v), by
        rw [aeval_perspParamPoly_eq_coordVal u.1]
        let p := perspCanvasFromTen u.1
        let z : Fin 4 → ℝ := fun i ↦ u.1 ⟨i.val + 6, by omega⟩
        refine ⟨fun i ↦ z i • p i,
          fun i ↦ Projectivization.mk ℝ (p i) (perspCanvasFromTen_isOnCanvas u.1 i).ne_zero,
          AffineIsometryEquiv.refl ℝ Euc3, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, rfl⟩
        · rw [nonOrthogonalLine_mk_iff, show p 3 = opticalAxis from rfl,
            (perspCanvasFromTen_isOnCanvas u.1 i).inner_opticalAxis]
          exact one_ne_zero
        · exact smul_ne_zero (u.2 i) (perspCanvasFromTen_isOnCanvas u.1 i).ne_zero
        · change z i • p i ∈ (Projectivization.mk ℝ (p i) _).submodule
          rw [Projectivization.submodule_mk, Submodule.mem_span_singleton]; exact ⟨z i, rfl⟩⟩
  have hΦ_cont : Continuous Φ := Continuous.subtype_mk
    ((continuous_pi fun v ↦ continuous_aeval (perspParamPoly v)).comp continuous_subtype_val) _
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨y, ⟨P, L, T, hno, hTne, hTmem, rfl⟩⟩
    obtain ⟨R, hR3⟩ := exists_linearIsometryEquiv_mapLine_eq_opticalAxis (L 3)
    have hrot := rotated_depths_satisfiesIncidence P L hno T hTne hTmem R hR3
    let p : Fin 4 → Euc3 := fun i ↦ rotatedCanvasPoint R (L i)
    let z : Fin 4 → ℝ := fun i ↦ (R (T (P i))) 2
    have hp_on : ∀ i : Fin 4, IsOnCanvas (p i) := fun i ↦ (rotatedCanvasPoint_spec hR3 (hno i)).1
    have hp_mk : ∀ i : Fin 4, Projectivization.mk ℝ (p i) (hp_on i).ne_zero = mapLine R (L i) :=
      fun i ↦ (rotatedCanvasPoint_spec hR3 (hno i)).2
    have hp3 : p 3 = opticalAxis := rotatedCanvasPoint_opticalAxis hR3
    let u : Fin 10 → ℝ := fun k ↦
      if h0 : k.val < 6 then p ⟨k.val / 2, by omega⟩ ⟨k.val % 2, by omega⟩
      else z ⟨k.val - 6, by omega⟩
    have hu_mem : u ∈ D10 := fun i ↦ by
      have hi : ¬ (i.val + 6 < 6) := by omega
      change u ⟨i.val + 6, by omega⟩ ≠ 0; simpa [u, hi] using hrot.1 i
    refine ⟨⟨u, hu_mem⟩, Subtype.ext ?_⟩
    have hp_eq : perspCanvasFromTen u = p := funext fun i ↦ by
      fin_cases i
      · ext k; fin_cases k <;> first | exact (hp_on 0).symm | simp [perspCanvasFromTen, u]
      · ext k; fin_cases k <;> first | exact (hp_on 1).symm | simp [perspCanvasFromTen, u]
      · ext k; fin_cases k <;> first | exact (hp_on 2).symm | simp [perspCanvasFromTen, u]
      · exact hp3.symm
    have hz_eq : (fun i : Fin 4 ↦ u ⟨i.val + 6, by omega⟩) = z := funext fun i ↦ by
      fin_cases i <;> rfl
    dsimp only [Φ]
    rw [aeval_perspParamPoly_eq_coordVal u]
    have hL_eq : (fun i ↦ Projectivization.mk ℝ (perspCanvasFromTen u i)
        (perspCanvasFromTen_isOnCanvas u i).ne_zero) = fun i ↦ mapLine R (L i) := by
      simp only [hp_eq]; exact funext hp_mk
    have hZP : (fun i ↦ u ⟨i.val + 6, by omega⟩ • perspCanvasFromTen u i) =
        fun i ↦ z i • p i := funext fun i ↦ by rw [congrFun hp_eq i, congrFun hz_eq i]
    have hb : linesB (fun i ↦ Projectivization.mk ℝ (perspCanvasFromTen u i)
        (perspCanvasFromTen_isOnCanvas u i).ne_zero) = linesB L := by
      rw [hL_eq]; exact funext fun m ↦ linesB_mapLine R L m
    have hd : linesD (fun i ↦ Projectivization.mk ℝ (perspCanvasFromTen u i)
        (perspCanvasFromTen_isOnCanvas u i).ne_zero) = linesD L := by
      rw [hL_eq]; exact funext fun m ↦ linesD_mapLine R L m
    have hinc' : SatisfiesIncidence (ptsA P) (ptsC P)
        (linesB (fun i ↦ Projectivization.mk ℝ (p i) (hp_on i).ne_zero))
        (linesD (fun i ↦ Projectivization.mk ℝ (p i) (hp_on i).ne_zero)) z := by
      have hL_p : (fun i ↦ Projectivization.mk ℝ (p i) (hp_on i).ne_zero) =
          fun i ↦ mapLine R (L i) := funext hp_mk
      rw [hL_p, show linesB (fun i ↦ mapLine R (L i)) = linesB L from
          funext fun m ↦ linesB_mapLine R L m,
        show linesD (fun i ↦ mapLine R (L i)) = linesD L from
          funext fun m ↦ linesD_mapLine R L m]
      exact hrot.2.2
    have hdist := (satisfiesIncidence_iff_dist_sq_eq P p hp_on hp3 z).mp hinc'
    have ha : ptsA (fun i ↦ u ⟨i.val + 6, by omega⟩ • perspCanvasFromTen u i) = ptsA P := by
      rw [hZP]; exact funext fun m ↦ by
        rw [ptsA_def, ptsA_def]; exact (hdist (cyclicNext m).castSucc (cyclicPrev m).castSucc).symm
    have hc : ptsC (fun i ↦ u ⟨i.val + 6, by omega⟩ • perspCanvasFromTen u i) = ptsC P := by
      rw [hZP]; exact funext fun m ↦ by
        rw [ptsC_def, ptsC_def]; exact (hdist m.castSucc 3).symm
    rw [ha, hc, hb, hd]
  let Q10 : MvPolynomial (Fin 10) ℝ := MvPolynomial.aeval perspParamPoly (nonvanishCoordPoly ℝ)
  have hpre_eq : Φ ⁻¹' P0 = {u : {u : Fin 10 → ℝ // u ∈ D10} | MvPolynomial.aeval u.1 Q10 ≠ 0} :=
    by
      ext u
      rw [Set.mem_preimage, Set.mem_ofPred_eq, ← aeval_nonvanishCoordPoly_ne_zero,
        Set.mem_ofPred_eq]
      have hcomp : MvPolynomial.aeval (fun v ↦ MvPolynomial.aeval u.1 (perspParamPoly v))
          (nonvanishCoordPoly ℝ) = MvPolynomial.aeval u.1 Q10 :=
        (DFunLike.congr_fun
          (MvPolynomial.comp_aeval (R := ℝ) perspParamPoly (MvPolynomial.aeval u.1))
          (nonvanishCoordPoly ℝ)).symm
      exact iff_of_eq (congrArg (· ≠ 0) hcomp)
  obtain ⟨u₀, hu₀⟩ := hΦ_surj ⟨projToCoord (exFullPoint ℝ), exPerspCoord_mem⟩
  have hQ10_ne : Q10 ≠ 0 := fun h0 ↦ by
    have hex : u₀ ∈ Φ ⁻¹' P0 := by rw [Set.mem_preimage, hu₀]; exact hex_mem
    rw [hpre_eq, h0, Set.mem_ofPred_eq, map_zero] at hex; exact hex rfl
  obtain ⟨_, _, hQ10_inter, _, _⟩ := open_dense_aeval_ne_zero hQ10_ne
  have hpre_dense : Dense (Φ ⁻¹' P0) := by
    rw [hpre_eq, dense_iff_inter_open]
    intro O hO hOne
    rw [isOpen_induced_iff] at hO; rcases hO with ⟨W, hW_open, rfl⟩
    rcases hOne with ⟨⟨u, huD⟩, huW⟩
    obtain ⟨v, ⟨hvW, hvD⟩, hvQ⟩ := hQ10_inter (W ∩ D10) (hW_open.inter hD10_open) ⟨u, huW, huD⟩
    exact ⟨⟨v, hvD⟩, hvW, hvQ⟩
  have hP0_euc_dense : Dense P0 := by
    rw [← Set.image_preimage_eq P0 hΦ_surj]
    exact hΦ_surj.denseRange.dense_image hΦ_cont hpre_dense
  exact ⟨hex_mem, hP0_euc_open, hP0_euc_dense, hP0_zar_open,
    dense_affineZariski_subtype_of_dense (A := {y | nonvanishCoordPred y}) hP0_euc_dense⟩

/-- The front-of-camera `z = 1` canvas coordinate locus `perspectiveCanvasCoordSet` of tuples
`coordVal (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig)` arising from configurations
`(P, pOrig, T)` with `IsOnCanvas (pOrig i)`, `⟪pOrig i, pOrig 3⟫ ≠ 0`, `T (P i) = lam • pOrig i`,
and `0 < (T (P i)) 2`. -/
@[expose] def perspectiveCanvasCoordSet : Set (CoordVar → ℝ) :=
  {y : CoordVar → ℝ |
    ∃ (P pOrig : Fin 4 → Euc3) (T : Euc3 ≃ᵃⁱ[ℝ] Euc3),
      (∀ i : Fin 4, IsOnCanvas (pOrig i)) ∧ (∀ i : Fin 4, ⟪pOrig i, pOrig 3⟫ ≠ 0) ∧
      (∀ i : Fin 4, ∃ lam : ℝ, T (P i) = lam • pOrig i) ∧
      (∀ i : Fin 4, 0 < (T (P i)) 2) ∧
      y = coordVal (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig)}

/-- Definitional unfolding of `perspectiveCanvasCoordSet`. -/
theorem perspectiveCanvasCoordSet_def :
    perspectiveCanvasCoordSet =
      {y : CoordVar → ℝ |
        ∃ (P pOrig : Fin 4 → Euc3) (T : Euc3 ≃ᵃⁱ[ℝ] Euc3),
          (∀ i : Fin 4, IsOnCanvas (pOrig i)) ∧ (∀ i : Fin 4, ⟪pOrig i, pOrig 3⟫ ≠ 0) ∧
          (∀ i : Fin 4, ∃ lam : ℝ, T (P i) = lam • pOrig i) ∧
          (∀ i : Fin 4, 0 < (T (P i)) 2) ∧
          y = coordVal (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig)} := rfl

/-- Membership characterization for `perspectiveCanvasCoordSet`. -/
theorem mem_perspectiveCanvasCoordSet_iff (y : CoordVar → ℝ) :
    y ∈ perspectiveCanvasCoordSet ↔
      ∃ (P pOrig : Fin 4 → Euc3) (T : Euc3 ≃ᵃⁱ[ℝ] Euc3),
        (∀ i : Fin 4, IsOnCanvas (pOrig i)) ∧ (∀ i : Fin 4, ⟪pOrig i, pOrig 3⟫ ≠ 0) ∧
        (∀ i : Fin 4, ∃ lam : ℝ, T (P i) = lam • pOrig i) ∧
        (∀ i : Fin 4, 0 < (T (P i)) 2) ∧
        y = coordVal (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig) := Iff.rfl

/-- Every front-of-camera canvas coordinate tuple lies in `perspectiveCoordSet`. -/
theorem perspectiveCanvasCoordSet_subset_perspectiveCoordSet :
    perspectiveCanvasCoordSet ⊆ perspectiveCoordSet := by
  rintro y ⟨P, pOrig, T, hpOrig, hno, hTmem, hfront, rfl⟩
  let L : Fin 4 → ℙ ℝ Euc3 := fun i ↦ Projectivization.mk ℝ (pOrig i) (hpOrig i).ne_zero
  refine ⟨P, L, T, fun i ↦ ?_, fun i h0 ↦ ?_, fun i ↦ ?_, ?_⟩
  · exact (nonOrthogonalLine_mk_iff (hpOrig i).ne_zero (hpOrig 3).ne_zero).mpr (hno i)
  · have hpos := hfront i; simp [h0] at hpos
  · rcases hTmem i with ⟨lam, hlam⟩
    rw [Projectivization.submodule_mk, Submodule.mem_span_singleton]; exact ⟨lam, hlam.symm⟩
  · have hb : linesB L = canvasB pOrig :=
      funext fun m ↦ (canvasB_eq_linesB pOrig (fun k ↦ (hpOrig k).ne_zero) m).symm
    have hd : linesD L = canvasD pOrig :=
      funext fun m ↦ (canvasD_eq_linesD pOrig (fun k ↦ (hpOrig k).ne_zero) m).symm
    rw [hb, hd]

/-- Every front-of-camera canvas coordinate tuple lies in `vSet ℝ`. -/
theorem perspectiveCanvasCoordSet_subset_vSet : perspectiveCanvasCoordSet ⊆ vSet ℝ :=
  perspectiveCanvasCoordSet_subset_perspectiveCoordSet.trans perspectiveCoordSet_subset_vSet

/-- The worked example coordinate tuple `projToCoord (exFullPoint ℝ)` lies in
`perspectiveCanvasCoordSet`. -/
theorem exPerspCanvasCoord_mem : projToCoord (exFullPoint ℝ) ∈ perspectiveCanvasCoordSet := by
  obtain ⟨T, hT, hfront⟩ := example_exists_rigid_transform
  refine ⟨exampleP3D, examplePCanvas, T, examplePCanvas_isOnCanvas,
    examplePCanvas_inner_three_ne_zero, fun i ↦ ⟨exampleZOrig i, hT i⟩, hfront, ?_⟩
  ext v
  rw [projToCoord_def, exFullPoint_def, fullVal_coord]
  cases v with
  | a _ => simp [ptsA_exampleP3D] | c _ => simp [ptsC_exampleP3D]
  | b _ => simp [canvasB_examplePCanvas] | d _ => simp [canvasD_examplePCanvas]

private noncomputable def canvas12 (w : Fin 12 → ℝ) (i : Fin 4) : Euc3 :=
  WithLp.toLp 2 ![w ⟨2 * i.val, by omega⟩, w ⟨2 * i.val + 1, by omega⟩, 1]

private def depths12 (w : Fin 12 → ℝ) (i : Fin 4) : ℝ := w ⟨8 + i.val, by omega⟩

private noncomputable def base12 (w : Fin 12 → ℝ) (i : Fin 4) : Euc3 := depths12 w i • canvas12 w i

private lemma canvas12_isOnCanvas (w : Fin 12 → ℝ) (i : Fin 4) : IsOnCanvas (canvas12 w i) := by
  fin_cases i <;> rfl

private lemma canvas12_inner (w : Fin 12 → ℝ) (i j : Fin 4) :
    ⟪canvas12 w i, canvas12 w j⟫ =
      w ⟨2 * i.val, by omega⟩ * w ⟨2 * j.val, by omega⟩ +
        w ⟨2 * i.val + 1, by omega⟩ * w ⟨2 * j.val + 1, by omega⟩ + 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [canvas12]; ring

private lemma continuous_canvas12 (i : Fin 4) :
    Continuous (fun w : Fin 12 → ℝ ↦ canvas12 w i) := by
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun k ↦ ?_)
  fin_cases k
  · simpa [canvas12] using continuous_apply (⟨2 * i.val, by omega⟩ : Fin 12)
  · simpa [canvas12] using continuous_apply (⟨2 * i.val + 1, by omega⟩ : Fin 12)
  · simpa [canvas12] using (continuous_const : Continuous (fun _ : Fin 12 → ℝ ↦ (1 : ℝ)))

private lemma continuous_base12 (i : Fin 4) : Continuous (fun w : Fin 12 → ℝ ↦ base12 w i) :=
  (continuous_apply (⟨8 + i.val, by omega⟩ : Fin 12)).smul (continuous_canvas12 i)

private noncomputable def dot3Poly12 (i : Fin 4) : MvPolynomial (Fin 12) ℝ :=
  MvPolynomial.X ⟨2 * i.val, by omega⟩ * MvPolynomial.X 6 +
    MvPolynomial.X ⟨2 * i.val + 1, by omega⟩ * MvPolynomial.X 7 + 1

private noncomputable def selfDotPoly12 (i : Fin 4) : MvPolynomial (Fin 12) ℝ :=
  MvPolynomial.X ⟨2 * i.val, by omega⟩ ^ 2 + MvPolynomial.X ⟨2 * i.val + 1, by omega⟩ ^ 2 + 1

private noncomputable def pairDotPoly12 (i j : Fin 4) : MvPolynomial (Fin 12) ℝ :=
  MvPolynomial.X ⟨2 * i.val, by omega⟩ * MvPolynomial.X ⟨2 * j.val, by omega⟩ +
    MvPolynomial.X ⟨2 * i.val + 1, by omega⟩ * MvPolynomial.X ⟨2 * j.val + 1, by omega⟩ + 1

private noncomputable def denPoly12 : MvPolynomial (Fin 12) ℝ :=
  (dot3Poly12 0 * dot3Poly12 1 * dot3Poly12 2) ^ 2

private noncomputable def bNumPoly12 (m : Fin 3) : MvPolynomial (Fin 12) ℝ :=
  match m.val with
  | 0 => selfDotPoly12 0 * selfDotPoly12 3 * (dot3Poly12 1 * dot3Poly12 2) ^ 2
  | 1 => selfDotPoly12 1 * selfDotPoly12 3 * (dot3Poly12 0 * dot3Poly12 2) ^ 2
  | _ => selfDotPoly12 2 * selfDotPoly12 3 * (dot3Poly12 0 * dot3Poly12 1) ^ 2

private noncomputable def dNumPoly12 (m : Fin 3) : MvPolynomial (Fin 12) ℝ :=
  match m.val with
  | 0 => pairDotPoly12 1 2 * selfDotPoly12 3 * dot3Poly12 0 ^ 2 * dot3Poly12 1 * dot3Poly12 2
  | 1 => pairDotPoly12 2 0 * selfDotPoly12 3 * dot3Poly12 1 ^ 2 * dot3Poly12 2 * dot3Poly12 0
  | _ => pairDotPoly12 0 1 * selfDotPoly12 3 * dot3Poly12 2 ^ 2 * dot3Poly12 0 * dot3Poly12 1

private lemma aeval_denPoly12_ne_zero_iff (w : Fin 12 → ℝ) :
    MvPolynomial.aeval w denPoly12 ≠ 0 ↔ ∀ i : Fin 4, ⟪canvas12 w i, canvas12 w 3⟫ ≠ 0 := by
  have hdot : ∀ i : Fin 4, MvPolynomial.aeval w (dot3Poly12 i) = ⟪canvas12 w i, canvas12 w 3⟫ :=
    fun i ↦ by simp [dot3Poly12, canvas12_inner]
  rw [denPoly12, map_pow, map_mul, map_mul, hdot 0, hdot 1, hdot 2,
    pow_ne_zero_iff two_ne_zero, mul_ne_zero_iff, mul_ne_zero_iff]
  have h3 : ⟪canvas12 w 3, canvas12 w 3⟫ ≠ 0 := by
    rw [canvas12_inner]; simp only [← sq]; positivity
  refine ⟨fun ⟨⟨h0, h1⟩, h2⟩ i ↦ ?_, fun h ↦ ⟨⟨h 0, h 1⟩, h 2⟩⟩
  fin_cases i <;> assumption

private lemma aeval_BD12_eq {w : Fin 12 → ℝ} (hD : MvPolynomial.aeval w denPoly12 ≠ 0) :
    (∀ m : Fin 3, MvPolynomial.aeval w (bNumPoly12 m) / MvPolynomial.aeval w denPoly12 =
      canvasB (canvas12 w) m) ∧
    (∀ m : Fin 3, MvPolynomial.aeval w (dNumPoly12 m) / MvPolynomial.aeval w denPoly12 =
      canvasD (canvas12 w) m) := by
  have hno := (aeval_denPoly12_ne_zero_iff w).mp hD
  have hdot : ∀ i : Fin 4, MvPolynomial.aeval w (dot3Poly12 i) = ⟪canvas12 w i, canvas12 w 3⟫ :=
    fun i ↦ by simp [dot3Poly12, canvas12_inner]
  have hself : ∀ i : Fin 4, MvPolynomial.aeval w (selfDotPoly12 i) = ⟪canvas12 w i, canvas12 w i⟫ :=
    fun i ↦ by simp only [selfDotPoly12, map_add, map_pow, map_one, MvPolynomial.aeval_X,
      canvas12_inner]; ring
  have hpair : ∀ i j : Fin 4,
      MvPolynomial.aeval w (pairDotPoly12 i j) = ⟪canvas12 w i, canvas12 w j⟫ :=
    fun i j ↦ by simp [pairDotPoly12, canvas12_inner]
  have hD' : ((⟪canvas12 w 0, canvas12 w 3⟫ * ⟪canvas12 w 1, canvas12 w 3⟫ *
      ⟪canvas12 w 2, canvas12 w 3⟫) ^ 2) ≠ 0 := by
    simpa only [denPoly12, map_pow, map_mul, hdot] using hD
  have hc0 : (0 : Fin 3).castSucc = 0 := rfl
  have hc1 : (1 : Fin 3).castSucc = 1 := rfl
  have hc2 : (2 : Fin 3).castSucc = 2 := rfl
  have hfin3 : ∀ (P : Fin 3 → Prop), P 0 → P 1 → P 2 → ∀ m, P m := fun _ _ _ _ m ↦ by
    fin_cases m <;> assumption
  refine ⟨hfin3 _ ?_ ?_ ?_, hfin3 _ ?_ ?_ ?_⟩
  · simp only [denPoly12, canvasB_def, lineRatioB_def, hc0, bNumPoly12, Fin.val_zero,
      map_mul, map_pow, hdot, hself]
    field_simp [hno 0, hno 1, hno 2, hD']
  · simp only [denPoly12, canvasB_def, lineRatioB_def, hc1, bNumPoly12, Fin.val_one,
      map_mul, map_pow, hdot, hself]
    field_simp [hno 0, hno 1, hno 2, hD']
  · simp only [denPoly12, canvasB_def, lineRatioB_def, hc2, bNumPoly12, Fin.val_two,
      map_mul, map_pow, hdot, hself]
    field_simp [hno 0, hno 1, hno 2, hD']
  · simp only [denPoly12, canvasD_def, lineRatioD_def, cyclicNext_zero, cyclicPrev_zero,
      hc1, hc2, dNumPoly12, Fin.val_zero, map_mul, map_pow, hdot, hself, hpair]
    field_simp [hno 0, hno 1, hno 2, hD']
  · simp only [denPoly12, canvasD_def, lineRatioD_def, cyclicNext_one, cyclicPrev_one,
      hc2, hc0, dNumPoly12, Fin.val_one, map_mul, map_pow, hdot, hself, hpair]
    field_simp [hno 0, hno 1, hno 2, hD']
  · simp only [denPoly12, canvasD_def, lineRatioD_def, cyclicNext_two, cyclicPrev_two,
      hc0, hc1, dNumPoly12, Fin.val_two, map_mul, map_pow, hdot, hself, hpair]
    field_simp [hno 0, hno 1, hno 2, hD']

/-- Zariski and Euclidean open-dense nonvanishing of `nonvanishCoordPred` directly inside
`perspectiveCanvasCoordSet`. -/
theorem generic_nonvanishing_perspectiveCanvasCoordSet :
    let C0 : Set {y : CoordVar → ℝ // y ∈ perspectiveCanvasCoordSet} :=
      {y : {y : CoordVar → ℝ // y ∈ perspectiveCanvasCoordSet} | nonvanishCoordPred y.1}
    ⟨projToCoord (exFullPoint ℝ), exPerspCanvasCoord_mem⟩ ∈ C0 ∧
      IsOpen C0 ∧ Dense C0 ∧
      @IsOpen {y : CoordVar → ℝ // y ∈ perspectiveCanvasCoordSet}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℝ CoordVar)) C0 ∧
      @Dense {y : CoordVar → ℝ // y ∈ perspectiveCanvasCoordSet}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℝ CoordVar)) C0 := by
  intro C0
  have hex_mem : ⟨projToCoord (exFullPoint ℝ), exPerspCanvasCoord_mem⟩ ∈ C0 := by
    rw [Set.mem_ofPred_eq, ← aeval_nonvanishCoordPoly_ne_zero]; exact exCoordPoint_mem_nonvanish ℝ
  have hC0_euc_open : IsOpen C0 :=
    isOpen_euclidean_nonvanishCoordPred.preimage continuous_subtype_val
  have hC0_zar_open :
      @IsOpen {y : CoordVar → ℝ // y ∈ perspectiveCanvasCoordSet}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℝ CoordVar)) C0 := by
    let _ : TopologicalSpace (CoordVar → ℝ) := affineZariskiTopology ℝ CoordVar
    exact (isOpen_affineZariski_nonvanishCoordPred ℝ).preimage continuous_subtype_val
  let S12 : Set (Fin 12 → ℝ) :=
    {w : Fin 12 → ℝ | (∀ i : Fin 4, 0 < depths12 w i) ∧
      (∀ i : Fin 4, ⟪canvas12 w i, canvas12 w 3⟫ ≠ 0)}
  have hS12_open : IsOpen S12 := by
    have h1 : IsOpen {w : Fin 12 → ℝ | ∀ i : Fin 4, 0 < depths12 w i} := by
      rw [show {w : Fin 12 → ℝ | ∀ i : Fin 4, 0 < depths12 w i} =
          ⋂ i : Fin 4, {w : Fin 12 → ℝ | 0 < depths12 w i} from by ext w; simp]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_lt continuous_const (continuous_apply (⟨8 + i.val, by omega⟩ : Fin 12))
    have h2 : IsOpen {w : Fin 12 → ℝ | ∀ i : Fin 4, ⟪canvas12 w i, canvas12 w 3⟫ ≠ 0} := by
      rw [show {w : Fin 12 → ℝ | ∀ i : Fin 4, ⟪canvas12 w i, canvas12 w 3⟫ ≠ 0} =
          ⋂ i : Fin 4, {w : Fin 12 → ℝ | ⟪canvas12 w i, canvas12 w 3⟫ ≠ 0} from by ext w; simp]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_ne_fun ((continuous_canvas12 i).inner (continuous_canvas12 3)) continuous_const
    exact h1.inter h2
  let ψ : {w : Fin 12 → ℝ // w ∈ S12} → {y : CoordVar → ℝ // y ∈ perspectiveCanvasCoordSet} :=
    fun w ↦
      ⟨coordVal (ptsA (base12 w.1)) (ptsC (base12 w.1))
          (canvasB (canvas12 w.1)) (canvasD (canvas12 w.1)),
        ⟨base12 w.1, canvas12 w.1, AffineIsometryEquiv.refl ℝ Euc3,
          canvas12_isOnCanvas w.1, w.2.2, fun i ↦ ⟨depths12 w.1 i, rfl⟩,
          fun i ↦ by
            change 0 < depths12 w.1 i * canvas12 w.1 i 2
            rw [(canvas12_isOnCanvas w.1 i : canvas12 w.1 i 2 = 1), mul_one]; exact w.2.1 i,
          rfl⟩⟩
  have hψ_cont : Continuous ψ := by
    have hc (i : Fin 4) : Continuous (fun w : {w : Fin 12 → ℝ // w ∈ S12} ↦ canvas12 w.1 i) :=
      (continuous_canvas12 i).comp continuous_subtype_val
    refine Continuous.subtype_mk (continuous_pi fun v ↦ ?_) _
    cases v with
    | a m =>
        simp only [coordVal_a, ptsA_def]
        exact ((((continuous_base12 _).sub (continuous_base12 _)).norm).pow 2).comp
          continuous_subtype_val
    | c m =>
        simp only [coordVal_c, ptsC_def]
        exact ((((continuous_base12 _).sub (continuous_base12 _)).norm).pow 2).comp
          continuous_subtype_val
    | b m =>
        simp only [coordVal_b, canvasB_def, lineRatioB_def]
        exact (((hc _).inner (hc _)).mul ((hc 3).inner (hc 3))).div
          (((hc _).inner (hc 3)).pow 2) fun w ↦ pow_ne_zero 2 (w.2.2 m.castSucc)
    | d m =>
        simp only [coordVal_d, canvasD_def, lineRatioD_def]
        exact (((hc _).inner (hc _)).mul ((hc 3).inner (hc 3))).div
          (((hc _).inner (hc 3)).mul ((hc _).inner (hc 3)))
          fun w ↦ mul_ne_zero (w.2.2 _) (w.2.2 _)
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨y, ⟨P, pOrig, T, hpOrig, hno, hTmem, hfront, rfl⟩⟩
    have hlam_pos : ∀ i : Fin 4, ∃ z : ℝ, 0 < z ∧ T (P i) = z • pOrig i := by
      intro i; rcases hTmem i with ⟨z, hz⟩
      have h2 := congrArg (fun v : Euc3 ↦ v 2) hz
      change (T (P i)) 2 = z * pOrig i 2 at h2
      rw [(hpOrig i : pOrig i 2 = 1), mul_one] at h2
      exact ⟨z, h2 ▸ hfront i, hz⟩
    choose z hz_pos hz_eq using hlam_pos
    let w : Fin 12 → ℝ := fun k ↦
      if h0 : k.val < 8 then pOrig ⟨k.val / 2, by omega⟩ ⟨k.val % 2, by omega⟩
      else z ⟨k.val - 8, by omega⟩
    have hw_canvas : canvas12 w = pOrig := funext fun i ↦ by
      fin_cases i <;> ext k <;> fin_cases k <;>
        first
        | exact (hpOrig _).symm
        | simp [canvas12, w]
    have hw_depths : depths12 w = z := funext fun i ↦ by fin_cases i <;> rfl
    have hw_base : base12 w = T ∘ P := funext fun i ↦ by
      rw [base12, hw_canvas, hw_depths, Function.comp_apply, hz_eq i]
    refine ⟨⟨w, fun i ↦ by rw [hw_depths]; exact hz_pos i,
      fun i ↦ by rw [hw_canvas]; exact hno i⟩, Subtype.ext ?_⟩
    dsimp only [ψ]
    rw [hw_canvas, hw_base]
    rw [show ptsA (T ∘ P) = ptsA P from funext fun m ↦ ptsA_map_affineIsometryEquiv T P m,
      show ptsC (T ∘ P) = ptsC P from funext fun m ↦ ptsC_map_affineIsometryEquiv T P m]
  let px : Fin 4 → MvPolynomial (Fin 12) ℝ := fun i ↦
    MvPolynomial.X ⟨8 + i.val, by omega⟩ * MvPolynomial.X ⟨2 * i.val, by omega⟩
  let py : Fin 4 → MvPolynomial (Fin 12) ℝ := fun i ↦
    MvPolynomial.X ⟨8 + i.val, by omega⟩ * MvPolynomial.X ⟨2 * i.val + 1, by omega⟩
  let pz : Fin 4 → MvPolynomial (Fin 12) ℝ := fun i ↦ MvPolynomial.X ⟨8 + i.val, by omega⟩
  let aPoly : Fin 3 → MvPolynomial (Fin 12) ℝ := fun m ↦
    let j := (cyclicNext m).castSucc; let k := (cyclicPrev m).castSucc
    (px j - px k) ^ 2 + (py j - py k) ^ 2 + (pz j - pz k) ^ 2
  let cPoly : Fin 3 → MvPolynomial (Fin 12) ℝ := fun m ↦
    (px m.castSucc - px 3) ^ 2 + (py m.castSucc - py 3) ^ 2 + (pz m.castSucc - pz 3) ^ 2
  let Q12 : MvPolynomial (Fin 12) ℝ :=
    denPoly12 * clearBD aPoly cPoly bNumPoly12 dNumPoly12 denPoly12 (nonvanishCoordPoly ℝ)
  have hQ12_iff : ∀ (w : Fin 12 → ℝ) (hwS : w ∈ S12),
      MvPolynomial.aeval w Q12 ≠ 0 ↔ ψ ⟨w, hwS⟩ ∈ C0 := by
    intro w hwS
    have hD : MvPolynomial.aeval w denPoly12 ≠ 0 := (aeval_denPoly12_ne_zero_iff w).mpr hwS.2
    have hP_eq : ∀ i : Fin 4, WithLp.toLp 2 ![MvPolynomial.aeval w (px i),
        MvPolynomial.aeval w (py i), MvPolynomial.aeval w (pz i)] = base12 w i := fun i ↦ by
      ext k; fin_cases k <;> simp [px, py, pz, base12, depths12, canvas12]
    have ha_eq : (fun m ↦ MvPolynomial.aeval w (aPoly m)) = ptsA (base12 w) := funext fun m ↦ by
      rw [ptsA_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [aPoly, ← hP_eq]
    have hc_eq : (fun m ↦ MvPolynomial.aeval w (cPoly m)) = ptsC (base12 w) := funext fun m ↦ by
      rw [ptsC_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [cPoly, ← hP_eq]
    rcases aeval_BD12_eq hD with ⟨hb_eq, hd_eq⟩
    rw [Set.mem_ofPred_eq, ← aeval_nonvanishCoordPoly_ne_zero]
    dsimp only [Q12, ψ]
    rw [map_mul, aeval_clearBD _ _ _ _ _ _ hD, ha_eq, hc_eq, funext hb_eq, funext hd_eq,
      mul_ne_zero_iff, mul_ne_zero_iff]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hD, pow_ne_zero _ hD, h⟩⟩
  obtain ⟨w₀, hw₀⟩ := hψ_surj ⟨projToCoord (exFullPoint ℝ), exPerspCanvasCoord_mem⟩
  have hQ12_ne : Q12 ≠ 0 := fun h0 ↦ by
    have hex : ψ w₀ ∈ C0 := by rw [hw₀]; exact hex_mem
    have hnz := (hQ12_iff w₀.1 w₀.2).mpr hex
    rw [h0, map_zero] at hnz; exact hnz rfl
  obtain ⟨_, _, hQ12_inter, _, _⟩ := open_dense_aeval_ne_zero hQ12_ne
  have hpre_dense : Dense (ψ ⁻¹' C0) := by
    rw [dense_iff_inter_open]
    intro O hO hOne
    rw [isOpen_induced_iff] at hO; rcases hO with ⟨W, hW_open, rfl⟩
    rcases hOne with ⟨⟨w, hwS⟩, hwW⟩
    obtain ⟨u, ⟨huW, huS⟩, huQ⟩ := hQ12_inter (W ∩ S12) (hW_open.inter hS12_open) ⟨w, hwW, hwS⟩
    exact ⟨⟨u, huS⟩, huW, (hQ12_iff u huS).mp huQ⟩
  have hC0_euc_dense : Dense C0 := by
    rw [← Set.image_preimage_eq C0 hψ_surj]
    exact hψ_surj.denseRange.dense_image hψ_cont hpre_dense
  exact ⟨hex_mem, hC0_euc_open, hC0_euc_dense, hC0_zar_open,
    dense_affineZariski_subtype_of_dense (A := {y | nonvanishCoordPred y}) hC0_euc_dense⟩

/-- Every `y ∈ perspectiveCanvasCoordSet` satisfying `nonvanishCoordPred y` simultaneously
fires Corollary `\label{cor:algorithm-works}` (`algorithm_recovers_depths`) and Proposition
`\label{prp:var-eqs}` (`prp_var_eqs_canvas`). -/
theorem perspectiveCanvasCoordSet_nonvanish_recovers_depths_and_variety {y : CoordVar → ℝ}
    (hyMem : y ∈ perspectiveCanvasCoordSet) (hyNonvanish : nonvanishCoordPred y) :
    ∃ (P pOrig : Fin 4 → Euc3) (T : Euc3 ≃ᵃⁱ[ℝ] Euc3),
      (∀ i : Fin 4, IsOnCanvas (pOrig i)) ∧ (∀ i : Fin 4, ⟪pOrig i, pOrig 3⟫ ≠ 0) ∧
      (∀ i : Fin 4, ∃ lam : ℝ, T (P i) = lam • pOrig i) ∧ (∀ i : Fin 4, 0 < (T (P i)) 2) ∧
      y = coordVal (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig) ∧
      (let a := ptsA P; let c := ptsC P; let b := canvasB pOrig; let d := canvasD pOrig
       let cand := candidateDepthTuplesFinset P pOrig
       cand.card ≤ 16 ∧
         (∃ zbar ∈ cand,
           incidenceError a c b d zbar = 0 ∧
           (∀ w ∈ cand, w ≠ zbar → 0 < incidenceError a c b d w) ∧
           (∀ i : Fin 4, 0 < originalCanvasDepth pOrig zbar i) ∧
           (∀ i : Fin 4, T (P i) = originalCanvasDepth pOrig zbar i • pOrig i) ∧
           (∀ (i : Fin 4) (lam : ℝ),
             T (P i) = lam • pOrig i → lam = originalCanvasDepth pOrig zbar i)) ∧
         SatisfiesVarietyConstraints a c b d ∧
         (∃ (T' : Euc3 ≃ᵃⁱ[ℝ] Euc3) (zOrig : Fin 4 → ℝ),
           (∀ i : Fin 4, T' (P i) = zOrig i • pOrig i) ∧
           (∀ i : Fin 4, zOrig i ≠ 0 ∧ T' (P i) ≠ 0))) := by
  rcases (mem_perspectiveCanvasCoordSet_iff y).mp hyMem with
    ⟨P, pOrig, T, hpOrig, hno, hTmem, hfront, rfl⟩
  rw [nonvanishCoordPred_def] at hyNonvanish
  simp only [coordVal_a, coordVal_c, coordVal_b, coordVal_d] at hyNonvanish
  rcases hyNonvanish with ⟨hd, hsl, hco, _⟩
  have halg := algorithm_recovers_depths P pOrig hpOrig hno T hTmem hfront hsl
  have hvar := prp_var_eqs_canvas P pOrig hpOrig hno
  have hlam_ne : ∀ i : Fin 4, ∃ z : ℝ, z ≠ 0 ∧ T (P i) = z • pOrig i := by
    intro i; rcases hTmem i with ⟨z, hz⟩
    have h2 := congrArg (fun v : Euc3 ↦ v 2) hz
    change (T (P i)) 2 = z * pOrig i 2 at h2
    rw [(hpOrig i : pOrig i 2 = 1), mul_one] at h2
    exact ⟨z, (h2 ▸ hfront i).ne', hz⟩
  choose zOrig hzOrig_ne hzOrig_eq using hlam_ne
  have hsvc : SatisfiesVarietyConstraints (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig) :=
    hvar.1 ⟨T, zOrig, hzOrig_ne, hzOrig_eq⟩
  obtain ⟨T', zOrig', hT', hnz'⟩ := hvar.2 hd hsl hsvc
  exact ⟨P, pOrig, T, hpOrig, hno, hTmem, hfront, rfl, halg.1, halg.2, hsvc, T', zOrig',
    hT', hnz' hco⟩

/-! ### 6. Exact `SO(2)` characterization and 3D rigid slice -/

private lemma det_rotOpticalAxis (θ : ℝ) :
    LinearMap.det (rotOpticalAxis θ : Euc3 →ₗ[ℝ] Euc3) = 1 := by
  let ob := EuclideanSpace.basisFun (Fin 3) ℝ
  let b := ob.toBasis
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![Real.cos θ, -Real.sin θ, 0], ![Real.sin θ, Real.cos θ, 0], ![0, 0, 1]]
  have hM : LinearMap.toMatrix b b (rotOpticalAxis θ : Euc3 →ₗ[ℝ] Euc3) = M := by
    ext i j
    simp only [b, ob, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis]
    fin_cases i <;> fin_cases j <;> simp [M, EuclideanSpace.basisFun_apply, rotOpticalAxis_apply]
  rw [← LinearMap.det_toMatrix b, hM, Matrix.det_fin_three]
  simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num
  linear_combination Real.cos_sq_add_sin_sq θ

/-- Remark: the subgroup of orientation-preserving orthogonal
transformations of `ℝ³` fixing the optical axis `opticalAxis = (0, 0, 1)` is precisely the
one-parameter family `Set.range rotOpticalAxis` (`SO(2)`). -/
theorem so2_eq_range_rotOpticalAxis :
    {R : Euc3 ≃ₗᵢ[ℝ] Euc3 |
      LinearMap.det (R : Euc3 →ₗ[ℝ] Euc3) = 1 ∧ R opticalAxis = opticalAxis} =
      Set.range rotOpticalAxis := by
  ext R
  constructor
  · rintro ⟨hdet, hax⟩
    let ob := EuclideanSpace.basisFun (Fin 3) ℝ
    let b := ob.toBasis
    let u0 : Euc3 := R (ob 0)
    let u1 : Euc3 := R (ob 1)
    have hob0 : ob 0 = EuclideanSpace.single 0 1 := by
      ext k; fin_cases k <;> simp [ob, EuclideanSpace.basisFun_apply]
    have hob1 : ob 1 = EuclideanSpace.single 1 1 := by
      ext k; fin_cases k <;> simp [ob, EuclideanSpace.basisFun_apply]
    have hob2 : ob 2 = opticalAxis := by
      ext k; fin_cases k <;> simp [ob, EuclideanSpace.basisFun_apply]
    have hu02 : u0 2 = 0 := by
      rw [← inner_opticalAxis_right u0, ← hax, ← hob2]
      change ⟪R (ob 0), R (ob 2)⟫ = 0; rw [R.inner_map_map]; simp [ob, PiLp.inner_apply]
    have hu12 : u1 2 = 0 := by
      rw [← inner_opticalAxis_right u1, ← hax, ← hob2]
      change ⟪R (ob 1), R (ob 2)⟫ = 0; rw [R.inner_map_map]; simp [ob, PiLp.inner_apply]
    have hu0_sq : u0 0 ^ 2 + u0 1 ^ 2 = 1 := by
      have h1 : ⟪u0, u0⟫ = 1 := by
        change ⟪R (ob 0), R (ob 0)⟫ = 1
        rw [R.inner_map_map, real_inner_self_eq_norm_sq, ob.norm_eq_one, one_pow]
      rw [PiLp.inner_apply, Fin.sum_univ_three] at h1
      simp only [RCLike.inner_apply, conj_trivial, hu02, mul_zero, add_zero] at h1
      linarith [sq (u0 0), sq (u0 1)]
    have hu01 : u0 0 * u1 0 + u0 1 * u1 1 = 0 := by
      have h0 : ⟪u0, u1⟫ = 0 := by
        change ⟪R (ob 0), R (ob 1)⟫ = 0; rw [R.inner_map_map]; simp [ob, PiLp.inner_apply]
      rw [PiLp.inner_apply, Fin.sum_univ_three] at h0
      simp only [RCLike.inner_apply, conj_trivial, hu02, hu12, mul_zero, add_zero] at h0; linarith
    have hdet_mat : u0 0 * u1 1 - u1 0 * u0 1 = 1 := by
      rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three] at hdet
      have hM : ∀ m k : Fin 3,
          LinearMap.toMatrix b b (R : Euc3 →ₗ[ℝ] Euc3) m k = (R (ob k)) m := fun m k ↦ by
        simp [b, ob, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
          EuclideanSpace.basisFun_repr]
      have h20 : (R (ob 2)) 0 = 0 := by rw [hob2, hax]; simp
      have h21 : (R (ob 2)) 1 = 0 := by rw [hob2, hax]; simp
      have h22 : (R (ob 2)) 2 = 1 := by rw [hob2, hax]; simp
      simp only [hM, show R (ob 0) = u0 from rfl, show R (ob 1) = u1 from rfl,
        hu02, hu12, h20, h21, h22] at hdet
      linarith
    have hu11_eq : u1 1 = u0 0 := by
      linear_combination -u1 1 * hu0_sq + u0 0 * hdet_mat + u0 1 * hu01
    have hu10_eq : u1 0 = -u0 1 := by
      linear_combination -u1 0 * hu0_sq - u0 1 * hdet_mat + u0 0 * hu01
    let z : ℂ := ⟨u0 0, u0 1⟩
    have hz_norm : ‖z‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
      change u0 0 * u0 0 + u0 1 * u0 1 = 1 ^ 2; linear_combination hu0_sq
    have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz_norm; norm_num at hz_norm
    let θ : ℝ := Complex.arg z
    have hcos : Real.cos θ = u0 0 := by rw [Complex.cos_arg hz_ne, hz_norm, div_one]
    have hsin : Real.sin θ = u0 1 := by rw [Complex.sin_arg z, hz_norm, div_one]
    refine ⟨θ, LinearIsometryEquiv.ext fun v ↦ ?_⟩
    have hv : v = v 0 • ob 0 + v 1 • ob 1 + v 2 • ob 2 := by
      ext k; fin_cases k <;> simp [ob, EuclideanSpace.basisFun_apply]
    have hrot_eq : ∀ k : Fin 3, rotOpticalAxis θ (ob k) = R (ob k) := fun k ↦ by
      fin_cases k
      · ext m; change rotOpticalAxis θ (ob 0) m = u0 m; rw [hob0]
        fin_cases m <;> simp [rotOpticalAxis_apply, hcos, hsin, hu02]
      · ext m; change rotOpticalAxis θ (ob 1) m = u1 m; rw [hob1]
        fin_cases m <;> simp [rotOpticalAxis_apply, hcos, hsin, hu10_eq, hu11_eq, hu12]
      · change rotOpticalAxis θ (ob 2) = R (ob 2); rw [hob2, rotOpticalAxis_opticalAxis, hax]
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    simp only [map_add, map_smul, hrot_eq]
  · rintro ⟨θ, rfl⟩
    exact ⟨det_rotOpticalAxis θ, rotOpticalAxis_opticalAxis θ⟩

/-- Equivalent `TauCeti.specialOrthogonalGroup Euc3` characterization of the optical-axis
stabilizer `SO(2)` as the image of `Set.range rotOpticalAxis`. -/
theorem specialOrthogonalGroup_opticalAxis_eq_range_rotOpticalAxis :
    {R : unitary (Euc3 →L[ℝ] Euc3) |
        R ∈ TauCeti.specialOrthogonalGroup Euc3 ∧
          (R : Euc3 →L[ℝ] Euc3) opticalAxis = opticalAxis} =
      Set.range (fun θ : ℝ ↦ Unitary.linearIsometryEquiv.symm (rotOpticalAxis θ)) := by
  ext R
  rw [Set.mem_ofPred_eq, Set.mem_range, TauCeti.mem_specialOrthogonalGroup_iff]
  change (LinearMap.det ((Unitary.linearIsometryEquiv R : Euc3 ≃ₗᵢ[ℝ] Euc3) : Euc3 →ₗ[ℝ] Euc3) =
      1 ∧ (Unitary.linearIsometryEquiv R) opticalAxis = opticalAxis) ↔
    ∃ θ : ℝ, Unitary.linearIsometryEquiv.symm (rotOpticalAxis θ) = R
  have hmem : Unitary.linearIsometryEquiv R ∈
      {S : Euc3 ≃ₗᵢ[ℝ] Euc3 |
        LinearMap.det (S : Euc3 →ₗ[ℝ] Euc3) = 1 ∧ S opticalAxis = opticalAxis} ↔
      ∃ θ : ℝ, rotOpticalAxis θ = Unitary.linearIsometryEquiv R := by
    rw [so2_eq_range_rotOpticalAxis, Set.mem_range]
  simp only [Set.mem_ofPred_eq] at hmem
  rw [hmem]
  exact exists_congr fun θ ↦ (MulEquiv.symm_apply_eq Unitary.linearIsometryEquiv).symm

private noncomputable def rotXPi : Euc3 ≃ₗᵢ[ℝ] Euc3 where
  toFun v := WithLp.toLp 2 ![v 0, -v 1, -v 2]
  map_add' u v := by ext k; fin_cases k <;> simp <;> ring
  map_smul' c u := by ext k; fin_cases k <;> simp [mul_neg]
  invFun v := WithLp.toLp 2 ![v 0, -v 1, -v 2]
  left_inv v := by ext k; fin_cases k <;> simp
  right_inv v := by ext k; fin_cases k <;> simp
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    change v 0 ^ 2 + (-v 1) ^ 2 + (-v 2) ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2; ring

private lemma det_rotXPi : LinearMap.det (rotXPi : Euc3 →ₗ[ℝ] Euc3) = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  simp [b, rotXPi, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]

private lemma rotXPi_opticalAxis : rotXPi opticalAxis = -opticalAxis := by
  ext k; fin_cases k <;> simp [rotXPi, opticalAxis_apply]

private lemma exists_so3_map_eq_norm_smul_opticalAxis (v : Euc3) :
    ∃ R : Euc3 ≃ₗᵢ[ℝ] Euc3,
      LinearMap.det (R : Euc3 →ₗ[ℝ] Euc3) = 1 ∧ R v = ‖v‖ • opticalAxis := by
  by_cases hv : v = 0
  · refine ⟨LinearIsometryEquiv.refl ℝ Euc3, ?_, by simp [hv]⟩
    change LinearMap.det (LinearMap.id : Euc3 →ₗ[ℝ] Euc3) = 1
    exact LinearMap.det_id
  · obtain ⟨R0, hdet0, hmap0⟩ :=
      exists_rotation_mapLine_eq_opticalAxis (Projectivization.mk ℝ v hv)
    rw [mapLine_mk, Projectivization.mk_eq_mk_iff] at hmap0
    rcases hmap0 with ⟨a, ha⟩
    have hR0v : R0 v = (a : ℝ) • opticalAxis := ha.symm
    have habs : |(a : ℝ)| = ‖v‖ := by
      have h1 := congrArg (fun u : Euc3 ↦ ‖u‖) hR0v
      rw [R0.norm_map, norm_smul, Real.norm_eq_abs, norm_opticalAxis, mul_one] at h1
      exact h1.symm
    rcases lt_trichotomy (0 : ℝ) (a : ℝ) with hpos | hzero | hneg
    · exact ⟨R0, hdet0, by rw [hR0v, ← habs, abs_of_pos hpos]⟩
    · exact absurd hzero.symm a.ne_zero
    · refine ⟨R0.trans rotXPi, ?_, ?_⟩
      · have hcomp : ((R0.trans rotXPi : Euc3 ≃ₗᵢ[ℝ] Euc3) : Euc3 →ₗ[ℝ] Euc3) =
            (rotXPi : Euc3 →ₗ[ℝ] Euc3).comp (R0 : Euc3 →ₗ[ℝ] Euc3) := rfl
        rw [hcomp, LinearMap.det_comp, det_rotXPi, hdet0, one_mul]
      · rw [LinearIsometryEquiv.trans_apply, hR0v, map_smul, rotXPi_opticalAxis, smul_neg,
          ← neg_smul, ← habs, abs_of_neg hneg]

/-- Remark (`\label{rmr:algebraic_comments}`, lines 882--886): for any four points `P : Fin 4 → ℝ³`,
there exists an orientation-preserving rigid transformation `T : ℝ³ ≃ᵃⁱ[ℝ] ℝ³` (`det T.linear = 1`)
sending `P 0` to `0`, `P 1` to the positive optical axis `‖P 1 - P 0‖ • opticalAxis`, and `P 2`
into the half-plane `y = 0, x ≥ 0`. -/
theorem exists_rigid_slice_3D (P : Fin 4 → Euc3) :
    ∃ T : Euc3 ≃ᵃⁱ[ℝ] Euc3,
      LinearMap.det (T.linear : Euc3 →ₗ[ℝ] Euc3) = 1 ∧
      T (P 0) = 0 ∧
      T (P 1) = ‖P 1 - P 0‖ • opticalAxis ∧
      (T (P 2)) 1 = 0 ∧ 0 ≤ (T (P 2)) 0 := by
  obtain ⟨R1, hdet1, hR1⟩ := exists_so3_map_eq_norm_smul_opticalAxis (P 1 - P 0)
  let q : Euc3 := R1 (P 2 - P 0)
  have hθ : ∃ θ : ℝ, (rotOpticalAxis θ q) 1 = 0 ∧ 0 ≤ (rotOpticalAxis θ q) 0 := by
    by_cases hq : q 0 = 0 ∧ q 1 = 0
    · refine ⟨0, ?_, ?_⟩ <;> simp [rotOpticalAxis_apply, hq.1, hq.2]
    · let z : ℂ := ⟨q 0, -q 1⟩
      have hz_ne : z ≠ 0 := fun hz0 ↦ hq
        ⟨congrArg Complex.re hz0, neg_eq_zero.mp (congrArg Complex.im hz0)⟩
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
      let θ : ℝ := Complex.arg z
      have hcos : Real.cos θ = q 0 / ‖z‖ := Complex.cos_arg hz_ne
      have hsin : Real.sin θ = -q 1 / ‖z‖ := Complex.sin_arg z
      refine ⟨θ, ?_, ?_⟩
      · rw [rotOpticalAxis_apply]; change Real.sin θ * q 0 + Real.cos θ * q 1 = 0
        rw [hsin, hcos]; field_simp [hz_pos.ne']; ring
      · rw [rotOpticalAxis_apply]; change 0 ≤ Real.cos θ * q 0 - Real.sin θ * q 1
        rw [hcos, hsin]
        have hval : q 0 / ‖z‖ * q 0 - -q 1 / ‖z‖ * q 1 = (q 0 ^ 2 + q 1 ^ 2) / ‖z‖ := by ring
        rw [hval]; positivity
  rcases hθ with ⟨θ, hq1, hq0⟩
  let τ : Euc3 ≃ᵃⁱ[ℝ] Euc3 := AffineIsometryEquiv.vaddConst ℝ (-P 0)
  let R : Euc3 ≃ₗᵢ[ℝ] Euc3 := R1.trans (rotOpticalAxis θ)
  let T : Euc3 ≃ᵃⁱ[ℝ] Euc3 := τ.trans R.toAffineIsometryEquiv
  have hT_apply : ∀ v : Euc3, T v = rotOpticalAxis θ (R1 (v - P 0)) := fun v ↦ by
    change rotOpticalAxis θ (R1 (v + -P 0)) = rotOpticalAxis θ (R1 (v - P 0))
    rw [sub_eq_add_neg]
  have hdetT : LinearMap.det (T.linear : Euc3 →ₗ[ℝ] Euc3) = 1 := by
    have hlin : (T.linear : Euc3 →ₗ[ℝ] Euc3) =
        (rotOpticalAxis θ : Euc3 →ₗ[ℝ] Euc3).comp (R1 : Euc3 →ₗ[ℝ] Euc3) := rfl
    rw [hlin, LinearMap.det_comp, det_rotOpticalAxis, hdet1, mul_one]
  refine ⟨T, hdetT, ?_, ?_, ?_, ?_⟩
  · rw [hT_apply, sub_self, map_zero, map_zero]
  · rw [hT_apply, hR1, map_smul, rotOpticalAxis_opticalAxis]
  · rw [hT_apply]; exact hq1
  · rw [hT_apply]; exact hq0

end Papers.arxiv_2501_13058

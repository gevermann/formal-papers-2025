module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamie M. Taylor, David Pardo, "Stochastic
   Quadrature Rules for Solving PDEs using Neural Networks", arXiv:2504.11976,
   https://arxiv.org/abs/2504.11976v3. Original paper copyright (c) 2026 Jamie M. Taylor, David
   Pardo, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Quadrature.MonteCarlo
public import PaperLib.NumericalAnalysis.Quadrature.StochasticMesh

import Papers.arxiv_2504_11976.LiteratureRules
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Triangular Stochastic Quadrature in 2D: Reference Triangle and $P_1^{\mathrm{tri}}$

Formalizes Parts 1–2 of the two-dimensional triangular stochastic quadrature construction from
Section 6.2.1 of Jamie M. Taylor and David Pardo, *Stochastic Quadrature Rules for Solving PDEs
using Neural Networks* (`arXiv:2504.11976`), proved under standard Lean axioms (Parts 3–4—the
order-2 rule $P_2^{\mathrm{tri}}$, polar rejection sampler, Proposition A.1 in 2D, and $2 m^2$
triangular mesh variance bounds—are formalized in `TriangleP2Rules`):

1. **Reference equilateral triangle, $2\pi/3$ rotation symmetry, and exact moments**:
   `triVertex0`, `triVertex1`, `triVertex2`, `refTriangle`, `stdTriangle`, `triAffineElem`,
   `triRot`, `diam_refTriangle`, and exact Lebesgue moments on `refTriangle` up to order 2
   ($|T| = 3\sqrt{3}/4$, $\int_T x_i = 0$, $\int_T x_0^2 = \int_T x_1^2 = 3\sqrt{3}/32$,
   $\int_T x_0 x_1 = 0$, $\int_T \|x\|^2 = 3\sqrt{3}/16$).
2. **Order-1 three-point rule $P_1^{\mathrm{tri}}$ and Devroye barycentric sampler**:
   `p1TriRule`, `p1TriMeasure`, deterministic order-1 exactness (`isExactOrder_p1TriRule_one`),
   stochastic order 1 (`isStochasticOrder_p1TriMeasure`), unbiasedness
   (`isUnbiasedRule_p1TriMeasure`), master $C^2$ error bound (`p1Tri_master_error_bound` via
   `prop_appendixB1_master_error_bound`), `unitSquare2`, and uniform pushforward identity for
   `triBarycentricSample` (`map_triBarycentricSample_cond_unitSquare2`).

## Source correspondence

`UnbiasedLossV9.tex`:
* Reference triangle $T$, rotation $R$, and moments: `refTriangle`, `triRot`,
  `volume_refTriangle_toReal`, `setIntegral_coord_refTriangle`,
  `setIntegral_sq_coord_refTriangle`, `setIntegral_mul_coord_refTriangle`,
  `setIntegral_norm_sq_refTriangle`.
* Three-point order-1 rule $P_1^{\mathrm{tri}}$ and uniform $C^2$ bound: `p1TriRule`,
  `isExactOrder_p1TriRule_one`, `p1TriMeasure`, `isStochasticOrder_p1TriMeasure`,
  `isUnbiasedRule_p1TriMeasure`, `p1Tri_master_error_bound`.
* Devroye 2D barycentric uniform sampler: `unitSquare2`, `triBarycentricSample`,
  `triBarycentricSample_mem_refTriangle`, `map_triBarycentricSample_cond_unitSquare2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_11976

noncomputable section

open Set Function Filter MeasureTheory
open scoped Topology ContDiff ENNReal ProbabilityTheory

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Reference Equilateral Triangle, Rotation Symmetry, and Exact Moments -/

/-- Top vertex $(0, 1)$ of the reference equilateral triangle $T$. -/
def triVertex0 : E2 := WithLp.toLp 2 ![0, 1]
theorem triVertex0_def : triVertex0 = WithLp.toLp 2 ![0, 1] := by rfl
@[simp, grind =] theorem triVertex0_zero : triVertex0 0 = 0 := by rfl
@[simp, grind =] theorem triVertex0_one : triVertex0 1 = 1 := by rfl
/-- Bottom-left vertex $(-\sqrt{3}/2, -1/2)$ of the reference equilateral triangle $T$. -/
def triVertex1 : E2 := WithLp.toLp 2 ![-Real.sqrt 3 / 2, -1 / 2]
theorem triVertex1_def : triVertex1 = WithLp.toLp 2 ![-Real.sqrt 3 / 2, -1 / 2] := by rfl
@[simp, grind =] theorem triVertex1_zero : triVertex1 0 = -Real.sqrt 3 / 2 := by rfl
@[simp, grind =] theorem triVertex1_one : triVertex1 1 = -1 / 2 := by rfl
/-- Bottom-right vertex $(\sqrt{3}/2, -1/2)$ of the reference equilateral triangle $T$. -/
def triVertex2 : E2 := WithLp.toLp 2 ![Real.sqrt 3 / 2, -1 / 2]
theorem triVertex2_def : triVertex2 = WithLp.toLp 2 ![Real.sqrt 3 / 2, -1 / 2] := by rfl
@[simp, grind =] theorem triVertex2_zero : triVertex2 0 = Real.sqrt 3 / 2 := by rfl
@[simp, grind =] theorem triVertex2_one : triVertex2 1 = -1 / 2 := by rfl
/-- Reference equilateral triangle $T \subset \mathbb{R}^2$. -/
def refTriangle : Set E2 := convexHull ℝ {triVertex0, triVertex1, triVertex2}
theorem refTriangle_def :
    refTriangle = convexHull ℝ {triVertex0, triVertex1, triVertex2} := by rfl
/-- Standard closed 2-simplex $\{u \in \mathbb{R}^2 : u_0, u_1 \ge 0,\; u_0 + u_1 \le 1\}$. -/
def stdTriangle : Set E2 := {u | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 0 + u 1 ≤ 1}
theorem stdTriangle_def : stdTriangle = {u | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 0 + u 1 ≤ 1} := by rfl
@[simp, grind =] theorem mem_stdTriangle_iff {u : E2} :
    u ∈ stdTriangle ↔ 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 0 + u 1 ≤ 1 := by rfl
private lemma norm_sq_eq (x : E2) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
private lemma ext_e2 {x y : E2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption
private def mkCLM2 (a b c d : ℝ) : E2 →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![a * x 0 + b * x 1, c * x 0 + d * x 1]
      map_add' := fun _ _ ↦ ext_e2 (by simp; ring) (by simp; ring)
      map_smul' := fun _ _ ↦ ext_e2 (by simp; ring) (by simp; ring) }
@[simp] private lemma mkCLM2_zero (a b c d : ℝ) (x : E2) :
    mkCLM2 a b c d x 0 = a * x 0 + b * x 1 := by rfl
@[simp] private lemma mkCLM2_one (a b c d : ℝ) (x : E2) :
    mkCLM2 a b c d x 1 = c * x 0 + d * x 1 := by rfl
private lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
private lemma sqrt3_pow3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ', sqrt3_sq]; ring
private lemma sqrt3_pow4 : Real.sqrt 3 ^ 4 = 9 := by
  rw [(show 4 = 2 * 2 by rfl), pow_mul, sqrt3_sq]; norm_num
private lemma det_mkCLM2 (a b c d : ℝ) :
    LinearMap.det (mkCLM2 a b c d).toLinearMap = a * d - b * c := by
  let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hM : LinearMap.toMatrix b2 b2 (mkCLM2 a b c d).toLinearMap = !![a, b; c, d] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [b2, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  rw [← LinearMap.det_toMatrix b2, hM, Matrix.det_fin_two_of]
private def triAffineCLE : E2 ≃L[ℝ] E2 :=
  ContinuousLinearEquiv.equivOfInverse
    (mkCLM2 (-Real.sqrt 3 / 2) (Real.sqrt 3 / 2) (-3 / 2) (-3 / 2))
    (mkCLM2 (-1 / Real.sqrt 3) (-1 / 3) (1 / Real.sqrt 3) (-1 / 3))
    (fun _ ↦ by
      have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
      refine ext_e2 ?_ ?_ <;>
        { simp only [mkCLM2_zero, mkCLM2_one]; field_simp [hs3]; ring })
    (fun _ ↦ by
      have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
      refine ext_e2 ?_ ?_ <;>
        { simp only [mkCLM2_zero, mkCLM2_one]; field_simp [hs3]; ring })
@[simp] private lemma triAffineCLE_symm_apply (x : E2) :
    triAffineCLE.symm x =
      mkCLM2 (-1 / Real.sqrt 3) (-1 / 3) (1 / Real.sqrt 3) (-1 / 3) x := by rfl
/-- Orientation-preserving affine map sending `stdTriangle` onto `refTriangle` via
$u \mapsto (1 - u_0 - u_1) v_0 + u_0 v_1 + u_1 v_2$, with Jacobian determinant $3\sqrt{3}/2$. -/
def triAffineElem : Quadrature.AffineElement 2 where
  linear := triAffineCLE
  shift := triVertex0
  det_pos := by
    change 0 < LinearMap.det
      (mkCLM2 (-Real.sqrt 3 / 2) (Real.sqrt 3 / 2) (-3 / 2) (-3 / 2)).toLinearMap
    rw [det_mkCLM2]; linarith [Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 3)]
theorem triAffineElem_toMap_zero (u : E2) :
    triAffineElem.toMap u 0 = (Real.sqrt 3 / 2) * (u 1 - u 0) := by
  simp only [Quadrature.AffineElement.toMap_apply, triAffineElem, triAffineCLE,
    PiLp.add_apply, triVertex0_zero, ContinuousLinearEquiv.equivOfInverse_apply, mkCLM2_zero]; ring
theorem triAffineElem_toMap_one (u : E2) :
    triAffineElem.toMap u 1 = 1 - (3 / 2) * (u 0 + u 1) := by
  simp only [Quadrature.AffineElement.toMap_apply, triAffineElem, triAffineCLE,
    PiLp.add_apply, triVertex0_one, ContinuousLinearEquiv.equivOfInverse_apply, mkCLM2_one]; ring
/-- The Jacobian determinant of `triAffineElem` equals $3\sqrt{3}/2$. -/
@[simp] theorem det_triAffineElem : triAffineElem.det = 3 * Real.sqrt 3 / 2 := by
  rw [Quadrature.AffineElement.det_def]
  change LinearMap.det
    (mkCLM2 (-Real.sqrt 3 / 2) (Real.sqrt 3 / 2) (-3 / 2) (-3 / 2)).toLinearMap = _
  rw [det_mkCLM2]; ring
/-- `triAffineElem.toMap u` equals $(1 - u_0 - u_1) v_0 + u_0 v_1 + u_1 v_2$. -/
theorem triAffineElem_toMap_eq_barycentric (u : E2) :
    triAffineElem.toMap u =
      (1 - u 0 - u 1) • triVertex0 + u 0 • triVertex1 + u 1 • triVertex2 :=
  ext_e2
    (by rw [triAffineElem_toMap_zero]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      triVertex0_zero, triVertex1_zero, triVertex2_zero]; ring)
    (by rw [triAffineElem_toMap_one]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      triVertex0_one, triVertex1_one, triVertex2_one]; ring)
theorem convex_stdTriangle : Convex ℝ stdTriangle := fun _ hu _ hv _ _ ha hb hab ↦ by
  simp only [mem_stdTriangle_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
  exact ⟨add_nonneg (mul_nonneg ha hu.1) (mul_nonneg hb hv.1),
    add_nonneg (mul_nonneg ha hu.2.1) (mul_nonneg hb hv.2.1), by nlinarith⟩
theorem isClosed_stdTriangle : IsClosed stdTriangle :=
  (isClosed_le continuous_const (EuclideanSpace.proj 0).continuous).inter
    ((isClosed_le continuous_const (EuclideanSpace.proj 1).continuous).inter
      (isClosed_le ((EuclideanSpace.proj 0).continuous.add (EuclideanSpace.proj 1).continuous)
        continuous_const))
theorem measurableSet_stdTriangle : MeasurableSet stdTriangle :=
  isClosed_stdTriangle.measurableSet
/-- `triAffineElem` maps `stdTriangle` onto `refTriangle`. -/
theorem region_stdTriangle_eq_refTriangle :
    triAffineElem.region stdTriangle = refTriangle := by
  apply Subset.antisymm
  · rintro _ ⟨u, ⟨hu0, hu1, hu12⟩, rfl⟩
    rw [triAffineElem_toMap_eq_barycentric, refTriangle_def]
    simpa [Fin.sum_univ_three, add_assoc] using Convex.sum_mem
      (convex_convexHull ℝ {triVertex0, triVertex1, triVertex2})
      (t := Finset.univ) (w := ![1 - u 0 - u 1, u 0, u 1])
      (z := ![triVertex0, triVertex1, triVertex2])
      (fun i _ ↦ by fin_cases i <;> dsimp <;> linarith) (by rw [Fin.sum_univ_three]; dsimp; ring)
      (fun i _ ↦ by fin_cases i <;> exact subset_convexHull ℝ _ (by simp))
  · rw [refTriangle_def]
    refine convexHull_min ?_ (triAffineElem.convex_image_toMap convex_stdTriangle)
    rintro x (rfl | rfl | rfl)
    · exact ⟨WithLp.toLp 2 ![0, 0], by simp [stdTriangle],
        by rw [triAffineElem_toMap_eq_barycentric]; simp⟩
    · exact ⟨WithLp.toLp 2 ![1, 0], by simp [stdTriangle],
        by rw [triAffineElem_toMap_eq_barycentric]; simp⟩
    · exact ⟨WithLp.toLp 2 ![0, 1], by simp [stdTriangle],
        by rw [triAffineElem_toMap_eq_barycentric]; simp⟩
/-- Explicit half-plane characterization of `refTriangle`. -/
theorem mem_refTriangle_iff {x : E2} :
    x ∈ refTriangle ↔
      -1 / 2 ≤ x 1 ∧ Real.sqrt 3 * x 0 + x 1 ≤ 1 ∧ -Real.sqrt 3 * x 0 + x 1 ≤ 1 := by
  have himg : x ∈ refTriangle ↔ triAffineElem.toHomeomorph.symm x ∈ stdTriangle := by
    rw [← region_stdTriangle_eq_refTriangle, Quadrature.AffineElement.region_def]
    exact ⟨fun ⟨_, hu, hux⟩ ↦ by simpa [← hux] using hu,
      fun h ↦ ⟨_, h, triAffineElem.toHomeomorph.apply_symm_apply x⟩⟩
  have hu0 : (triAffineElem.toHomeomorph.symm x) 0 = (1 - x 1) / 3 - x 0 / Real.sqrt 3 := by
    simp only [Quadrature.AffineElement.toHomeomorph_symm_apply, triAffineElem,
      triAffineCLE_symm_apply, mkCLM2_zero, PiLp.sub_apply, triVertex0_zero, triVertex0_one]; ring
  have hu1 : (triAffineElem.toHomeomorph.symm x) 1 = (1 - x 1) / 3 + x 0 / Real.sqrt 3 := by
    simp only [Quadrature.AffineElement.toHomeomorph_symm_apply, triAffineElem,
      triAffineCLE_symm_apply, mkCLM2_one, PiLp.sub_apply, triVertex0_zero, triVertex0_one]; ring
  have hdiv : x 0 / Real.sqrt 3 = Real.sqrt 3 * x 0 / 3 := by
    rw [div_eq_div_iff (Real.sqrt_ne_zero'.mpr (by positivity)) (by norm_num : (3 : ℝ) ≠ 0)]
    ring_nf; rw [sqrt3_sq]
  rw [himg, mem_stdTriangle_iff, hu0, hu1, hdiv]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
theorem convex_refTriangle : Convex ℝ refTriangle := convex_convexHull ℝ _
theorem isCompact_refTriangle : IsCompact refTriangle :=
  Set.Finite.isCompact_convexHull ℝ (Set.toFinite {triVertex0, triVertex1, triVertex2})
theorem isClosed_refTriangle : IsClosed refTriangle := isCompact_refTriangle.isClosed
theorem measurableSet_refTriangle : MeasurableSet refTriangle :=
  isClosed_refTriangle.measurableSet
@[simp] theorem closure_refTriangle : closure refTriangle = refTriangle :=
  isClosed_refTriangle.closure_eq
theorem isBounded_refTriangle : Bornology.IsBounded refTriangle :=
  isCompact_refTriangle.isBounded
/-- Exact diameter $\mathrm{diam}(T) = \sqrt{3}$ of `refTriangle`. -/
@[simp] theorem diam_refTriangle : Metric.diam refTriangle = Real.sqrt 3 := by
  have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hv_mem : triVertex0 ∈ refTriangle ∧ triVertex1 ∈ refTriangle ∧
      triVertex2 ∈ refTriangle := by
    rw [refTriangle_def]
    exact ⟨subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (by simp),
      subset_convexHull ℝ _ (by simp)⟩
  have hdist_le : ∀ x ∈ refTriangle, ∀ y ∈ refTriangle, dist x y ≤ Real.sqrt 3 := by
    have hvert : ∀ v ∈ ({triVertex0, triVertex1, triVertex2} : Set E2),
        refTriangle ⊆ Metric.closedBall v (Real.sqrt 3) := by
      intro v hv
      rw [refTriangle_def]
      refine convexHull_min ?_ (convex_closedBall v (Real.sqrt 3))
      rintro w hw; rw [Metric.mem_closedBall, dist_eq_norm]
      have hsq : ‖w - v‖ ^ 2 ≤ 3 := by
        rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
          rw [norm_sq_eq] <;> simp [PiLp.sub_apply] <;> ring_nf <;>
            rw [sqrt3_sq] <;> norm_num
      exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hsq
    intro x hx y hy
    have hsub_y : refTriangle ⊆ Metric.closedBall y (Real.sqrt 3) := by
      rw [refTriangle_def]
      refine convexHull_min ?_ (convex_closedBall y (Real.sqrt 3))
      rintro v hv; rw [Metric.mem_closedBall, dist_comm]
      exact Metric.mem_closedBall.mp (hvert v hv hy)
    exact Metric.mem_closedBall.mp (hsub_y hx)
  have hle : Metric.diam refTriangle ≤ Real.sqrt 3 :=
    Metric.diam_le_of_forall_dist_le hs3 hdist_le
  have hge : Real.sqrt 3 ≤ Metric.diam refTriangle := by
    have hd12 : dist triVertex1 triVertex2 = Real.sqrt 3 := by
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sq_eq]
      simp [PiLp.sub_apply]; ring_nf; rw [sqrt3_sq]
    exact hd12 ▸ Metric.dist_le_diam_of_mem isBounded_refTriangle hv_mem.2.1 hv_mem.2.2
  exact le_antisymm hle hge
/-- The origin $0 \in \mathbb{R}^2$ lies in the interior of `refTriangle`. -/
theorem zero_mem_interior_refTriangle : (0 : E2) ∈ interior refTriangle := by
  let U : Set E2 := {x | -1 / 2 < x 1 ∧ Real.sqrt 3 * x 0 + x 1 < 1 ∧
    -Real.sqrt 3 * x 0 + x 1 < 1}
  have h0 : Continuous fun x : E2 ↦ x 0 := (EuclideanSpace.proj 0).continuous
  have h1 : Continuous fun x : E2 ↦ x 1 := (EuclideanSpace.proj 1).continuous
  have hopen : IsOpen U := (isOpen_lt continuous_const h1).inter
    ((isOpen_lt ((continuous_const.mul h0).add h1) continuous_const).inter
      (isOpen_lt ((continuous_const.mul h0).add h1) continuous_const))
  refine mem_interior.mpr ⟨U, fun _ hx ↦ mem_refTriangle_iff.mpr
    ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩, hopen, ?_⟩
  simp only [U, Set.mem_ofPred_eq, PiLp.zero_apply, mul_zero, add_zero]; norm_num
theorem interior_refTriangle_nonempty : (interior refTriangle).Nonempty :=
  ⟨0, zero_mem_interior_refTriangle⟩
/-- Every point of `refTriangle` lies in the closed unit disk $\|x\| \le 1$. -/
theorem refTriangle_subset_closedBall : refTriangle ⊆ Metric.closedBall (0 : E2) 1 := by
  rw [refTriangle_def]; refine convexHull_min ?_ (convex_closedBall (0 : E2) 1)
  rintro x (rfl | rfl | rfl) <;> rw [Metric.mem_closedBall, dist_zero_right]
  · nlinarith [norm_nonneg triVertex0, show ‖triVertex0‖ ^ 2 = 1 by rw [norm_sq_eq]; simp]
  · nlinarith [norm_nonneg triVertex1, show ‖triVertex1‖ ^ 2 = 1 by
      rw [norm_sq_eq, triVertex1_zero, triVertex1_one]; ring_nf; rw [sqrt3_sq]; ring]
  · nlinarith [norm_nonneg triVertex2, show ‖triVertex2‖ ^ 2 = 1 by
      rw [norm_sq_eq, triVertex2_zero, triVertex2_one]; ring_nf; rw [sqrt3_sq]; ring]
theorem norm_le_one_of_mem_refTriangle {x : E2} (hx : x ∈ refTriangle) : ‖x‖ ≤ 1 := by
  simpa [Metric.mem_closedBall, dist_zero_right] using refTriangle_subset_closedBall hx
/-- Counterclockwise rotation $R : \mathbb{R}^2 \simeq_{\ell_2} \mathbb{R}^2$ by $2\pi / 3$. -/
def triRot : E2 ≃ₗᵢ[ℝ] E2 :=
  { toLinearMap := (mkCLM2 (-1 / 2) (-Real.sqrt 3 / 2) (Real.sqrt 3 / 2) (-1 / 2)).toLinearMap
    invFun := mkCLM2 (-1 / 2) (Real.sqrt 3 / 2) (-Real.sqrt 3 / 2) (-1 / 2)
    left_inv := fun _ ↦ ext_e2 (by dsimp [mkCLM2]; ring_nf; rw [sqrt3_sq]; ring)
      (by dsimp [mkCLM2]; ring_nf; rw [sqrt3_sq]; ring)
    right_inv := fun _ ↦ ext_e2 (by dsimp [mkCLM2]; ring_nf; rw [sqrt3_sq]; ring)
      (by dsimp [mkCLM2]; ring_nf; rw [sqrt3_sq]; ring)
    norm_map' := fun x ↦ by
      change ‖mkCLM2 (-1 / 2) (-Real.sqrt 3 / 2) (Real.sqrt 3 / 2) (-1 / 2) x‖ = ‖x‖
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq]
      simp only [mkCLM2_zero, mkCLM2_one]; ring_nf; rw [sqrt3_sq]; ring }
@[simp, grind =] theorem triRot_zero (x : E2) :
    triRot x 0 = (-1 / 2) * x 0 + (-Real.sqrt 3 / 2) * x 1 := by rfl
@[simp, grind =] theorem triRot_one (x : E2) :
    triRot x 1 = (Real.sqrt 3 / 2) * x 0 + (-1 / 2) * x 1 := by rfl
/-- Proper rotation property $\det(R) = 1$. -/
@[simp] theorem det_triRot : LinearMap.det triRot.toLinearEquiv.toLinearMap = 1 := by
  change LinearMap.det
    (mkCLM2 (-1 / 2) (-Real.sqrt 3 / 2) (Real.sqrt 3 / 2) (-1 / 2)).toLinearMap = 1
  rw [det_mkCLM2]; ring_nf; rw [sqrt3_sq]; ring
/-- Order-3 identity $R^3 x = x$. -/
@[simp, grind =] theorem triRot_cubed (x : E2) : triRot (triRot (triRot x)) = x := by
  refine ext_e2 ?_ ?_ <;>
    { simp only [triRot_zero, triRot_one]; ring_nf; rw [sqrt3_pow3, sqrt3_sq]; ring }
/-- Zero-sum orbit identity $(I + R + R^2) x = 0$. -/
@[simp] theorem sum_triRot_orbit (x : E2) : x + triRot x + triRot (triRot x) = 0 := by
  refine ext_e2 ?_ ?_ <;>
    { simp only [PiLp.add_apply, PiLp.zero_apply, triRot_zero, triRot_one]
      ring_nf; rw [sqrt3_sq]; ring }
@[simp] theorem triRot_triVertex0 : triRot triVertex0 = triVertex1 := ext_e2 (by simp) (by simp)
@[simp] theorem triRot_triVertex1 : triRot triVertex1 = triVertex2 :=
  ext_e2 (by simp only [triRot_zero, triVertex1_zero, triVertex1_one, triVertex2_zero]; ring)
    (by simp only [triRot_one, triVertex1_zero, triVertex1_one, triVertex2_one]
        ring_nf; rw [sqrt3_sq]; ring)
@[simp] theorem triRot_triVertex2 : triRot triVertex2 = triVertex0 :=
  ext_e2 (by simp only [triRot_zero, triVertex2_zero, triVertex2_one, triVertex0_zero]; ring)
    (by simp only [triRot_one, triVertex2_zero, triVertex2_one, triVertex0_one]
        ring_nf; rw [sqrt3_sq]; ring)
theorem triRot_mem_refTriangle_iff {x : E2} :
    triRot x ∈ refTriangle ↔ x ∈ refTriangle := by
  have hfwd : ∀ y ∈ refTriangle, triRot y ∈ refTriangle := fun y hy ↦ by
    rw [mem_refTriangle_iff] at hy ⊢; rcases hy with ⟨h1, h2, h3⟩
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by positivity)
    simp only [triRot_zero, triRot_one]; exact ⟨by linarith, by nlinarith, by nlinarith⟩
  exact ⟨fun hx ↦ by simpa using hfwd _ (hfwd _ hx), hfwd x⟩
/-- Rotational invariance $R(T) = T$ of the reference equilateral triangle. -/
@[simp] theorem image_triRot_refTriangle : triRot '' refTriangle = refTriangle :=
  Set.ext fun y ↦ ⟨fun ⟨_, hx, hxy⟩ ↦ hxy ▸ triRot_mem_refTriangle_iff.mpr hx, fun hy ↦
    ⟨triRot (triRot y), triRot_mem_refTriangle_iff.mpr (triRot_mem_refTriangle_iff.mpr hy),
      triRot_cubed y⟩⟩
/-- `triRot` preserves Lebesgue measure restricted to `refTriangle`. -/
theorem measurePreserving_triRot_refTriangle :
    MeasurePreserving triRot (volume.restrict refTriangle) (volume.restrict refTriangle) := by
  have hpre : triRot ⁻¹' refTriangle = refTriangle := Set.ext fun _ ↦ triRot_mem_refTriangle_iff
  simpa [hpre] using triRot.measurePreserving.restrict_preimage_emb
    triRot.toHomeomorph.toMeasurableEquiv.measurableEmbedding refTriangle
private def prodEquivE2 : E2 ≃ᵐ ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.finTwoArrow (α := ℝ))
private lemma measurePreserving_prodEquivE2 : MeasurePreserving prodEquivE2 volume volume := by
  change MeasurePreserving (MeasurableEquiv.finTwoArrow ∘ WithLp.ofLp) volume volume
  exact (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
private lemma volume_hyperplane_eq_zero (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    volume {x : E2 | a * x 0 + b * x 1 = c} = 0 := by
  let S : Set E2 := {x | a * x 0 + b * x 1 = c}
  change volume S = 0
  rcases S.eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · simp [hemp]
  let Lc : E2 →L[ℝ] ℝ := a • EuclideanSpace.proj 0 + b • EuclideanSpace.proj 1
  have hker_ne : LinearMap.ker Lc.toLinearMap ≠ ⊤ := fun htop ↦ by
    have h0 : WithLp.toLp 2 ![1, 0] ∈ LinearMap.ker Lc.toLinearMap := htop ▸ trivial
    have h1 : WithLp.toLp 2 ![0, 1] ∈ LinearMap.ker Lc.toLinearMap := htop ▸ trivial
    change a * 1 + b * 0 = 0 at h0; change a * 0 + b * 1 = 0 at h1
    exact hab.elim (fun h ↦ h (by linarith)) (fun h ↦ h (by linarith))
  have hker_meas : MeasurableSet (LinearMap.ker Lc.toLinearMap : Set E2) :=
    (isClosed_singleton.preimage Lc.continuous).measurableSet
  refine measure_mono_null
    (t := (fun x : E2 ↦ x - x₀) ⁻¹' (LinearMap.ker Lc.toLinearMap : Set E2)) (fun x hx ↦ ?_) ?_
  · have hx' : a * x 0 + b * x 1 = c := hx; have hx0' : a * x₀ 0 + b * x₀ 1 = c := hx₀
    change a * (x - x₀) 0 + b * (x - x₀) 1 = 0; simp only [PiLp.sub_apply]; linarith
  · rw [← Measure.map_apply (measurable_sub_const x₀) hker_meas, map_sub_right_eq_self volume x₀]
    exact Measure.addHaar_submodule volume (LinearMap.ker Lc.toLinearMap) hker_ne
private lemma setIntegral_stdTriangle_eq_iterated {g : E2 → ℝ} (hg : Continuous g) :
    ∫ u in stdTriangle, g u =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - s), g (WithLp.toLp 2 ![s, t]) := by
  let S2 : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
  have hS2_closed : IsClosed S2 := (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  have hS2_compact : IsCompact S2 := Metric.isCompact_of_isClosed_isBounded hS2_closed
    (isBounded_iff_forall_norm_le.mpr ⟨1, fun p ⟨h1, h2, h3⟩ ↦ by
      rw [Prod.norm_def]; exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
        (abs_le.mpr ⟨by linarith, by linarith⟩)⟩)
  let G : ℝ × ℝ → ℝ := fun p ↦ g (WithLp.toLp 2 ![p.1, p.2])
  have hG_cont : Continuous G := hg.comp ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]))
  have hstep1 : ∫ u in stdTriangle, g u = ∫ p in S2, G p := by
    have heq := measurePreserving_prodEquivE2.setIntegral_preimage_emb
      prodEquivE2.measurableEmbedding G S2
    rw [(show prodEquivE2 ⁻¹' S2 = stdTriangle from Set.ext fun _ ↦ Iff.rfl)] at heq
    rw [← heq]
    exact setIntegral_congr_fun measurableSet_stdTriangle fun _ _ ↦ congrArg g (ext_e2 rfl rfl)
  rw [hstep1, ← integral_indicator hS2_closed.measurableSet]
  have hintG : Integrable (S2.indicator G) (volume.prod volume) :=
    (integrable_indicator_iff hS2_closed.measurableSet).mpr
      (hG_cont.continuousOn.integrableOn_compact hS2_compact)
  change ∫ p, S2.indicator G p ∂(volume.prod volume) = _
  rw [MeasureTheory.integral_prod _ hintG]
  have hslice : ∀ s : ℝ, (∫ t : ℝ, S2.indicator G (s, t)) =
      (Set.Icc (0 : ℝ) 1).indicator (fun s ↦ ∫ t in (0 : ℝ)..(1 - s), G (s, t)) s := fun s ↦ by
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hs]
      have h_ind : (fun t : ℝ ↦ S2.indicator G (s, t)) =
          (Set.Icc (0 : ℝ) (1 - s)).indicator (fun t ↦ G (s, t)) := by
        ext t; by_cases ht : t ∈ Set.Icc (0 : ℝ) (1 - s)
        · rw [Set.indicator_of_mem ht,
            Set.indicator_of_mem (show (s, t) ∈ S2 from ⟨hs.1, ht.1, by linarith [ht.2]⟩)]
        · rw [Set.indicator_of_notMem ht,
            Set.indicator_of_notMem (fun (h : (s, t) ∈ S2) ↦ ht ⟨h.2.1, by linarith [h.2.2]⟩)]
      rw [h_ind, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (sub_nonneg.mpr hs.2)]
    · rw [Set.indicator_of_notMem hs]
      have h_zero : (fun t : ℝ ↦ S2.indicator G (s, t)) = fun _ ↦ (0 : ℝ) := by
        ext t
        exact Set.indicator_of_notMem (f := G)
          (fun (h : (s, t) ∈ S2) ↦ hs ⟨h.1, by linarith [h.2.1, h.2.2]⟩)
      simp [h_zero]
  simp_rw [hslice]
  rw [integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
private lemma volume_stdTriangle_toReal : (volume stdTriangle).toReal = 1 / 2 := by
  have h1 : ∫ _u in stdTriangle, (1 : ℝ) = 1 / 2 := by
    rw [setIntegral_stdTriangle_eq_iterated continuous_const]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    have hd : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) (1 - s) s := fun s ↦
      ((hasDerivAt_id' s).sub ((hasDerivAt_pow 2 s).div_const 2)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      ((by fun_prop : Continuous fun s : ℝ ↦ 1 - s).intervalIntegrable 0 1)]; norm_num
  simpa [setIntegral_const, Measure.real] using h1
/-- Exact area $|T| = 3\sqrt{3}/4$ of `refTriangle`. -/
@[simp] theorem volume_refTriangle_toReal :
    (volume refTriangle).toReal = 3 * Real.sqrt 3 / 4 := by
  rw [← region_stdTriangle_eq_refTriangle, triAffineElem.volume_region_toReal,
    det_triAffineElem, volume_stdTriangle_toReal]; ring
theorem volume_refTriangle :
    volume refTriangle = ENNReal.ofReal (3 * Real.sqrt 3 / 4) := by
  rw [← volume_refTriangle_toReal,
    ENNReal.ofReal_toReal isCompact_refTriangle.isBounded.measure_lt_top.ne]
private lemma intOn_refTriangle (f : E2 → ℝ) (hf : Continuous f) :
    IntegrableOn f refTriangle volume :=
  hf.continuousOn.integrableOn_compact isCompact_refTriangle
/-- First coordinate moments vanish on `refTriangle`: $\int_T x_i\,\mathrm{d}x = 0$. -/
@[simp] theorem setIntegral_coord_refTriangle (i : Fin 2) :
    ∫ x in refTriangle, x i = 0 := by
  have hmp := measurePreserving_triRot_refTriangle
  have hemb := triRot.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hc0 : Continuous fun x : E2 ↦ x i := (EuclideanSpace.proj i).continuous
  have hf0 := intOn_refTriangle (fun x ↦ x i) hc0
  have hf1 := intOn_refTriangle (fun x ↦ (triRot x) i) (hc0.comp triRot.continuous)
  have hf2 := intOn_refTriangle (fun x ↦ (triRot (triRot x)) i)
    (hc0.comp (triRot.continuous.comp triRot.continuous))
  have hR1 : (∫ x in refTriangle, (triRot x) i) = ∫ x in refTriangle, x i :=
    hmp.integral_comp hemb (fun x : E2 ↦ x i)
  have hR2 : (∫ x in refTriangle, (triRot (triRot x)) i) = ∫ x in refTriangle, x i :=
    (hmp.integral_comp hemb (fun x : E2 ↦ (triRot x) i)).trans hR1
  have hf01 : IntegrableOn (fun x ↦ x i + (triRot x) i) refTriangle volume := hf0.add hf1
  have hsum : ((∫ x in refTriangle, x i) + ∫ x in refTriangle, (triRot x) i) +
      ∫ x in refTriangle, (triRot (triRot x)) i = 0 := by
    rw [← integral_add hf0 hf1, ← integral_add hf01 hf2]
    refine integral_eq_zero_of_ae (ae_restrict_of_forall_mem measurableSet_refTriangle fun x _ ↦ ?_)
    have horb := congrArg (fun z : E2 ↦ z i) (sum_triRot_orbit x)
    rw [PiLp.add_apply, PiLp.add_apply, PiLp.zero_apply] at horb
    exact horb
  linarith

private def triReflect : E2 ≃ₗᵢ[ℝ] E2 :=
  { toLinearMap := (mkCLM2 (-1) 0 0 1).toLinearMap
    invFun := mkCLM2 (-1) 0 0 1
    left_inv := fun _ ↦ ext_e2 (by simp) (by simp)
    right_inv := fun _ ↦ ext_e2 (by simp) (by simp)
    norm_map' := fun x ↦ by
      change ‖mkCLM2 (-1) 0 0 1 x‖ = ‖x‖
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq]
      simp only [mkCLM2_zero, mkCLM2_one]; ring }

@[simp] private lemma triReflect_zero (x : E2) : triReflect x 0 = -x 0 := by
  change (-1 : ℝ) * x 0 + 0 * x 1 = -x 0; ring

@[simp] private lemma triReflect_one (x : E2) : triReflect x 1 = x 1 := by
  change (0 : ℝ) * x 0 + 1 * x 1 = x 1; ring

private lemma measurePreserving_triReflect_refTriangle :
    MeasurePreserving triReflect (volume.restrict refTriangle) (volume.restrict refTriangle) := by
  have hpre : triReflect ⁻¹' refTriangle = refTriangle := by
    ext x; simp only [Set.mem_preimage, mem_refTriangle_iff, triReflect_zero, triReflect_one]
    exact ⟨fun ⟨a, b, c⟩ ↦ ⟨a, by linarith, by linarith⟩,
      fun ⟨a, b, c⟩ ↦ ⟨a, by linarith, by linarith⟩⟩
  simpa [hpre] using triReflect.measurePreserving.restrict_preimage_emb
    triReflect.toHomeomorph.toMeasurableEquiv.measurableEmbedding refTriangle

/-- Mixed second moment vanishes on `refTriangle`: $\int_T x_0 x_1\,\mathrm{d}x = 0$. -/
@[simp] theorem setIntegral_mul_coord_refTriangle :
    ∫ x in refTriangle, x 0 * x 1 = 0 := by
  have heq := measurePreserving_triReflect_refTriangle.integral_comp
    triReflect.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun x : E2 ↦ x 0 * x 1)
  have hneg : (fun x : E2 ↦ triReflect x 0 * triReflect x 1) = fun x ↦ -(x 0 * x 1) := by
    ext x; simp
  rw [hneg, integral_neg] at heq; linarith

/-- Second coordinate moments on `refTriangle`: $\int_T x_i^2\,\mathrm{d}x = 3\sqrt{3}/32$. -/
@[simp] theorem setIntegral_sq_coord_refTriangle (i : Fin 2) :
    ∫ x in refTriangle, (x i) ^ 2 = 3 * Real.sqrt 3 / 32 := by
  have h0 : ∫ x in refTriangle, (x 0) ^ 2 = 3 * Real.sqrt 3 / 32 := by
    rw [← region_stdTriangle_eq_refTriangle, triAffineElem.setIntegral_region, det_triAffineElem]
    have hcont : Continuous fun u : E2 ↦ (triAffineElem.toMap u 0) ^ 2 :=
      ((EuclideanSpace.proj 0).continuous.comp triAffineElem.continuous_toMap).pow 2
    rw [setIntegral_stdTriangle_eq_iterated hcont]
    have hfn : ∀ s t : ℝ, (triAffineElem.toMap (WithLp.toLp 2 ![s, t]) 0) ^ 2 =
        (3 / 4 : ℝ) * (t - s) ^ 2 := fun s t ↦ by
      rw [triAffineElem_toMap_zero]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring_nf; rw [sqrt3_sq]; ring
    simp_rw [hfn, intervalIntegral.integral_const_mul]
    have hinner : ∀ s : ℝ, ∫ t in (0 : ℝ)..(1 - s), (t - s) ^ 2 =
        ((1 - 2 * s) ^ 3 + s ^ 3) / 3 := fun s ↦ by
      have hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ (x - s) ^ 3 / 3) ((t - s) ^ 2) t := fun t ↦
        ((((hasDerivAt_id' t).sub_const s).pow 3).div_const 3).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
        ((by fun_prop : Continuous fun t : ℝ ↦ (t - s) ^ 2).intervalIntegrable 0 (1 - s))]
      ring
    simp_rw [hinner]
    have houter : ∫ s in (0 : ℝ)..1, ((1 - 2 * s) ^ 3 + s ^ 3) / 3 = 1 / 12 := by
      have hd : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ -(1 - 2 * x) ^ 4 / 24 + x ^ 4 / 12)
          (((1 - 2 * s) ^ 3 + s ^ 3) / 3) s := fun s ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ -(1 - 2 * x) ^ 4 / 24) ((1 - 2 * s) ^ 3 / 3) s := by
          have hb : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x) (-(2 * 1)) s :=
            ((hasDerivAt_id' s).const_mul 2).const_sub 1
          exact (((hb.pow 4).neg).div_const 24).congr_deriv (by ring)
        have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 4 / 12) (s ^ 3 / 3) s :=
          ((hasDerivAt_pow 4 s).div_const 12).congr_deriv (by ring)
        exact (h1.add h2).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
        ((by fun_prop : Continuous fun s : ℝ ↦ ((1 - 2 * s) ^ 3 + s ^ 3) / 3).intervalIntegrable
          0 1)]
      norm_num
    rw [houter]; ring
  have h1 : ∫ x in refTriangle, (x 1) ^ 2 = 3 * Real.sqrt 3 / 32 := by
    have heq := measurePreserving_triRot_refTriangle.integral_comp
      triRot.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun x : E2 ↦ (x 0) ^ 2)
    have hrot : (fun x : E2 ↦ (triRot x 0) ^ 2) = fun x ↦
        (1 / 4 : ℝ) * (x 0) ^ 2 + (Real.sqrt 3 / 2) * (x 0 * x 1) + (3 / 4) * (x 1) ^ 2 := by
      ext x; rw [triRot_zero]; ring_nf; rw [sqrt3_sq]; ring
    have hc0 : Continuous fun x : E2 ↦ x 0 := (EuclideanSpace.proj 0).continuous
    have hc1 : Continuous fun x : E2 ↦ x 1 := (EuclideanSpace.proj 1).continuous
    have hi0 : IntegrableOn (fun x : E2 ↦ (1 / 4 : ℝ) * (x 0) ^ 2) refTriangle volume :=
      intOn_refTriangle _ (by fun_prop)
    have hi01 : IntegrableOn (fun x : E2 ↦ (Real.sqrt 3 / 2) * (x 0 * x 1))
        refTriangle volume := intOn_refTriangle _ (by fun_prop)
    have hi01s : IntegrableOn (fun x : E2 ↦
        (1 / 4 : ℝ) * (x 0) ^ 2 + (Real.sqrt 3 / 2) * (x 0 * x 1)) refTriangle volume :=
      hi0.add hi01
    have hi1 : IntegrableOn (fun x : E2 ↦ (3 / 4 : ℝ) * (x 1) ^ 2) refTriangle volume :=
      intOn_refTriangle _ (by fun_prop)
    rw [hrot, integral_add hi01s hi1, integral_add hi0 hi01,
      integral_const_mul, integral_const_mul, integral_const_mul,
      setIntegral_mul_coord_refTriangle, mul_zero, add_zero] at heq
    linarith
  fin_cases i <;> [exact h0; exact h1]

/-- Second radial moment on `refTriangle`: $\int_T \|x\|^2\,\mathrm{d}x = 3\sqrt{3}/16$. -/
@[simp] theorem setIntegral_norm_sq_refTriangle :
    ∫ x in refTriangle, ‖x‖ ^ 2 = 3 * Real.sqrt 3 / 16 := by
  have hc0 : Continuous fun x : E2 ↦ x 0 := (EuclideanSpace.proj 0).continuous
  have hc1 : Continuous fun x : E2 ↦ x 1 := (EuclideanSpace.proj 1).continuous
  simp_rw [norm_sq_eq]
  rw [integral_add (intOn_refTriangle _ (by fun_prop)) (intOn_refTriangle _ (by fun_prop)),
    setIntegral_sq_coord_refTriangle 0, setIntegral_sq_coord_refTriangle 1]
  ring

/-! ### 2. Order-1 Three-Point Rule $P_1^{\mathrm{tri}}$ and Devroye Barycentric Sampler -/

/-- Three-point order-1 quadrature rule $P_1^{\mathrm{tri}}$ on `refTriangle`: nodes $x, R x,
R^2 x$ with constant weights $\sqrt{3} / 4$. -/
def p1TriRule (x : E2) : Quadrature.QuadratureRule 2 3 :=
  ⟨![x, triRot x, triRot (triRot x)], fun _ ↦ Real.sqrt 3 / 4⟩

theorem p1TriRule_def (x : E2) :
    p1TriRule x = ⟨![x, triRot x, triRot (triRot x)], fun _ ↦ Real.sqrt 3 / 4⟩ := by rfl

@[simp, grind =] theorem p1TriRule_nodes (x : E2) :
    (p1TriRule x).nodes = ![x, triRot x, triRot (triRot x)] := by rfl

@[simp, grind =] theorem p1TriRule_weights (x : E2) (j : Fin 3) :
    (p1TriRule x).weights j = Real.sqrt 3 / 4 := by rfl

@[simp, grind =] theorem p1TriRule_eval (x : E2) (f : E2 → ℝ) :
    (p1TriRule x).eval f = (Real.sqrt 3 / 4) * (f x + f (triRot x) + f (triRot (triRot x))) := by
  rw [Quadrature.QuadratureRule.eval_def, Fin.sum_univ_three]
  simp [p1TriRule_nodes, p1TriRule_weights]; ring

@[fun_prop] theorem continuous_p1TriRule : Continuous p1TriRule := by
  refine Quadrature.QuadratureRule.continuous_mk (continuous_pi fun j ↦ ?_) continuous_const
  fin_cases j <;> dsimp [p1TriRule] <;> fun_prop

@[fun_prop] theorem measurable_p1TriRule : Measurable p1TriRule :=
  continuous_p1TriRule.measurable

/-- `p1TriRule x` has nonnegative weights $\sqrt{3} / 4 \ge 0$. -/
theorem hasNonnegWeights_p1TriRule (x : E2) : (p1TriRule x).HasNonnegWeights :=
  fun _ ↦ by simp only [p1TriRule_weights]; positivity

/-- For $x \in T$, all three nodes of `p1TriRule x` lie in `refTriangle`. -/
theorem supportedIn_p1TriRule {x : E2} (hx : x ∈ refTriangle) :
    (p1TriRule x).SupportedIn refTriangle := by
  have h1 : triRot x ∈ refTriangle := triRot_mem_refTriangle_iff.mpr hx
  have h2 : triRot (triRot x) ∈ refTriangle := triRot_mem_refTriangle_iff.mpr h1
  intro j; fin_cases j <;> simpa [p1TriRule_nodes]

private lemma isExactOrder_of_monomials {p J : ℕ} {ξ : Quadrature.QuadratureRule 2 J}
    (hm : ∀ e₀ e₁ : ℕ, e₀ + e₁ ≤ p →
      ξ.eval (fun y ↦ y 0 ^ e₀ * y 1 ^ e₁) = ∫ y in refTriangle, y 0 ^ e₀ * y 1 ^ e₁) :
    ξ.IsExactOrder refTriangle p := by
  intro P hP
  have hfun : Quadrature.evalMvPoly P = fun y ↦
      ∑ s ∈ P.support, Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s)) y := by
    ext y; conv_lhs => rw [P.as_sum]
    simp_rw [Quadrature.evalMvPoly_def]
    exact map_sum (MvPolynomial.eval (WithLp.ofLp y)) _ P.support
  have hmono_int : ∀ s ∈ P.support,
      IntegrableOn (Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s)))
        refTriangle volume :=
    fun _ _ ↦ (Quadrature.continuous_evalMvPoly _).continuousOn.integrableOn_compact
      isCompact_refTriangle
  have heval_sum : ξ.eval (Quadrature.evalMvPoly P) =
      ∑ s ∈ P.support, ξ.eval (Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s))) := by
    rw [hfun, Quadrature.QuadratureRule.eval_def]
    simp_rw [Finset.mul_sum, Quadrature.QuadratureRule.eval_def]; exact Finset.sum_comm
  rw [heval_sum, hfun, integral_finsetSum P.support hmono_int]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_le : s 0 + s 1 ≤ p := by
    have h1 : (s.sum fun _ e ↦ e) ≤ p := (Finset.le_sup hs).trans hP
    have h2 : (s.sum fun _ e ↦ e) = s 0 + s 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    omega
  have hmono_fn : Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s)) =
      fun y ↦ P.coeff s * (y 0 ^ s 0 * y 1 ^ s 1) := by
    ext y
    rw [Quadrature.evalMvPoly_def, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
  rw [hmono_fn, ξ.eval_const_mul, integral_const_mul, hm (s 0) (s 1) hs_le]

/-- Deterministic order-1 exactness of `p1TriRule x` on `refTriangle` for all
$x \in \mathbb{R}^2$. -/
theorem isExactOrder_p1TriRule_one (x : E2) : (p1TriRule x).IsExactOrder refTriangle 1 := by
  refine isExactOrder_of_monomials fun e₀ e₁ hdeg ↦ ?_
  have hcases : (e₀ = 0 ∧ e₁ = 0) ∨ (e₀ = 1 ∧ e₁ = 0) ∨ (e₀ = 0 ∧ e₁ = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [pow_zero, mul_one, p1TriRule_eval, setIntegral_const, Measure.real,
      volume_refTriangle_toReal, smul_eq_mul]
    ring
  · simp only [pow_one, pow_zero, mul_one, p1TriRule_eval, setIntegral_coord_refTriangle 0]
    have horb := congrArg (fun z : E2 ↦ z 0) (sum_triRot_orbit x)
    simp only [PiLp.add_apply, PiLp.zero_apply] at horb
    rw [horb, mul_zero]
  · simp only [pow_zero, one_mul, pow_one, p1TriRule_eval, setIntegral_coord_refTriangle 1]
    have horb := congrArg (fun z : E2 ↦ z 1) (sum_triRot_orbit x)
    simp only [PiLp.add_apply, PiLp.zero_apply] at horb
    rw [horb, mul_zero]

/-- Probability distribution on 3-point 2D quadrature rules induced by pushing forward the uniform
measure on `refTriangle` along `p1TriRule`. -/
def p1TriMeasure : Measure (Quadrature.QuadratureRule 2 3) :=
  (ProbabilityTheory.cond volume refTriangle).map p1TriRule

theorem p1TriMeasure_def :
    p1TriMeasure = (ProbabilityTheory.cond volume refTriangle).map p1TriRule := by rfl

instance instIsProbabilityMeasureP1TriMeasure : IsProbabilityMeasure p1TriMeasure := by
  have hvol0 : volume refTriangle ≠ 0 := by
    rw [volume_refTriangle]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hvol_top : volume refTriangle ≠ ⊤ := by
    rw [volume_refTriangle]; exact ENNReal.ofReal_ne_top
  have : IsProbabilityMeasure (ProbabilityTheory.cond volume refTriangle) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hvol0 hvol_top
  exact ⟨by
    rw [p1TriMeasure_def, Measure.map_apply measurable_p1TriRule MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

private lemma isClosedEmbedding_p1TriRule : Topology.IsClosedEmbedding p1TriRule :=
  (show Function.LeftInverse (fun ξ : Quadrature.QuadratureRule 2 3 ↦ ξ.nodes 0) p1TriRule
    from fun _ ↦ rfl).isClosedEmbedding
    ((continuous_apply 0).comp Quadrature.QuadratureRule.continuous_nodes) continuous_p1TriRule

/-- Stochastic order-1 exactness of `p1TriMeasure` on `refTriangle`. -/
theorem isStochasticOrder_p1TriMeasure :
    Quadrature.IsStochasticOrder p1TriMeasure refTriangle 1 := by
  rw [Quadrature.isStochasticOrder_iff]
  have hmeas := isClosedEmbedding_p1TriRule.isClosed_range.measurableSet
  have hae : ∀ᵐ ξ ∂p1TriMeasure, ξ ∈ Set.range p1TriRule := by
    rw [ae_iff, p1TriMeasure_def]
    change (Measure.map p1TriRule (ProbabilityTheory.cond volume refTriangle))
      (Set.range p1TriRule)ᶜ = 0
    rw [Measure.map_apply measurable_p1TriRule hmeas.compl]
    simp [show p1TriRule ⁻¹' (Set.range p1TriRule)ᶜ = ∅ by ext; simp]
  filter_upwards [hae] with ξ hξ
  rcases hξ with ⟨x, rfl⟩
  exact isExactOrder_p1TriRule_one x

/-- Unbiasedness of $P_1^{\mathrm{tri}}$ under uniform sampling on `refTriangle`. -/
theorem isUnbiasedRule_p1TriMeasure : Quadrature.IsUnbiasedRule p1TriMeasure refTriangle := by
  intro f hf
  have hemb := isClosedEmbedding_p1TriRule.measurableEmbedding
  have hembR := triRot.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hmp1 := measurePreserving_triRot_refTriangle
  have hmp2 := hmp1.comp hmp1
  have hemb2 := hembR.comp hembR
  have hf1 : IntegrableOn (fun x ↦ f (triRot x)) refTriangle volume :=
    (hmp1.integrable_comp_emb hembR).mpr hf
  have hf01 : IntegrableOn (fun x ↦ f x + f (triRot x)) refTriangle volume := hf.add hf1
  have hf2 : IntegrableOn (fun x ↦ f (triRot (triRot x))) refTriangle volume :=
    (hmp2.integrable_comp_emb hemb2).mpr hf
  have hc_top : (volume refTriangle)⁻¹ ≠ ⊤ := by
    rw [volume_refTriangle, ENNReal.inv_ne_top]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hc_zero : (volume refTriangle)⁻¹ ≠ 0 := by
    rw [volume_refTriangle, ENNReal.inv_ne_zero]; exact ENNReal.ofReal_ne_top
  have hcomp : ((fun ξ : Quadrature.QuadratureRule 2 3 ↦ ξ.eval f) ∘ p1TriRule) =
      fun x ↦ (Real.sqrt 3 / 4) * (f x + f (triRot x) + f (triRot (triRot x))) :=
    funext fun x ↦ p1TriRule_eval x f
  refine ⟨?_, ?_⟩
  · rw [p1TriMeasure_def, hemb.integrable_map_iff, hcomp, ProbabilityTheory.cond]
    exact (integrable_smul_measure hc_zero hc_top).mpr ((hf01.add hf2).const_mul _)
  · rw [p1TriMeasure_def, hemb.integral_map]
    simp_rw [p1TriRule_eval]
    have hI2 : (∫ x in refTriangle, f (triRot (triRot x))) = ∫ y in refTriangle, f y :=
      hmp2.integral_comp hemb2 f
    rw [ProbabilityTheory.cond, integral_smul_measure, volume_refTriangle, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul, integral_const_mul,
      integral_add hf01 hf2, integral_add hf hf1, hmp1.integral_comp hembR f, hI2]
    have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    field_simp [hs3]; ring

/-- Uniform $C^2$ master-element quadrature error bound for `p1TriRule` on `refTriangle`,
obtained via Proposition B.1 (`prop_appendixB1_master_error_bound`). -/
theorem p1Tri_master_error_bound {x : E2} (hx : x ∈ refTriangle) {f : E2 → ℝ}
    (hf : ContDiffOn ℝ 2 f refTriangle) :
    |(p1TriRule x).eval f - ∫ y in refTriangle, f y| ≤
      (9 * Real.sqrt 3 / 4) * Quadrature.derivSupNormOn refTriangle 2 f := by
  have hsupp : (p1TriRule x).SupportedIn (closure refTriangle) := by
    rw [closure_refTriangle]; exact supportedIn_p1TriRule hx
  have hf' : ContDiffOn ℝ (1 + 1) f (closure refTriangle) := by
    rw [closure_refTriangle]; exact hf
  have h := prop_appendixB1_master_error_bound convex_refTriangle isBounded_refTriangle
    interior_refTriangle_nonempty measurableSet_refTriangle hsupp
    (hasNonnegWeights_p1TriRule x) (isExactOrder_p1TriRule_one x) hf'
  rw [closure_refTriangle, volume_refTriangle_toReal, diam_refTriangle] at h
  have hconst : 2 * (3 * Real.sqrt 3 / 4) * Real.sqrt 3 ^ (1 + 1) / ((1 + 1).factorial : ℝ) =
      9 * Real.sqrt 3 / 4 := by
    norm_num [Nat.factorial]; ring_nf
  exact h.trans_eq (congrArg (· * Quadrature.derivSupNormOn refTriangle 2 f) hconst)

/-- The closed two-dimensional unit square $[0, 1]^2 \subset \mathbb{R}^2$. -/
def unitSquare2 : Set E2 := {x | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1}

theorem unitSquare2_def :
    unitSquare2 = {x : E2 | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1} := by rfl

@[simp, grind =] theorem mem_unitSquare2_iff {x : E2} :
    x ∈ unitSquare2 ↔ ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1 := by rfl

private lemma unitSquare2_eq_preimage_pi : unitSquare2 =
    (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) :=
  Set.ext fun _ ↦ ⟨fun hx i _ ↦ hx i, fun hx i ↦ hx i (Set.mem_univ i)⟩

/-- `unitSquare2` is closed. -/
theorem isClosed_unitSquare2 : IsClosed unitSquare2 := by
  rw [unitSquare2_def, Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous

/-- `unitSquare2` is Borel measurable. -/
theorem measurableSet_unitSquare2 : MeasurableSet unitSquare2 :=
  isClosed_unitSquare2.measurableSet

/-- Lebesgue area of `unitSquare2` equals $1$. -/
@[simp] theorem volume_unitSquare2 : volume unitSquare2 = 1 := by
  rw [unitSquare2_eq_preimage_pi, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Icc]

/-- Real Lebesgue area of `unitSquare2` equals $1$. -/
theorem volume_unitSquare2_toReal : (volume unitSquare2).toReal = 1 := by
  rw [volume_unitSquare2, ENNReal.toReal_one]

/-- Devroye 2D barycentric uniform sampler mapping $a \in [0, 1]^2$ to `refTriangle` by sorting
$(a_0, a_1)$ into $\min(a_0, a_1) \le \max(a_0, a_1)$ and forming
$\min(a_0, a_1) v_0 + (\max(a_0, a_1) - \min(a_0, a_1)) v_1 + (1 - \max(a_0, a_1)) v_2$. -/
def triBarycentricSample (a : E2) : E2 :=
  min (a 0) (a 1) • triVertex0 + (max (a 0) (a 1) - min (a 0) (a 1)) • triVertex1 +
    (1 - max (a 0) (a 1)) • triVertex2

theorem triBarycentricSample_def (a : E2) :
    triBarycentricSample a =
      min (a 0) (a 1) • triVertex0 + (max (a 0) (a 1) - min (a 0) (a 1)) • triVertex1 +
        (1 - max (a 0) (a 1)) • triVertex2 := by rfl

@[fun_prop] theorem continuous_triBarycentricSample : Continuous triBarycentricSample := by
  have hc : ∀ i : Fin 2, Continuous (fun a : E2 ↦ a i) := fun i ↦ (EuclideanSpace.proj i).continuous
  change Continuous fun a : E2 ↦
    min (a 0) (a 1) • triVertex0 + (max (a 0) (a 1) - min (a 0) (a 1)) • triVertex1 +
      (1 - max (a 0) (a 1)) • triVertex2
  fun_prop

@[fun_prop] theorem measurable_triBarycentricSample : Measurable triBarycentricSample :=
  continuous_triBarycentricSample.measurable

/-- `triBarycentricSample` maps `[0, 1]^2` into `refTriangle`. -/
theorem triBarycentricSample_mem_refTriangle {a : E2} (ha : a ∈ unitSquare2) :
    triBarycentricSample a ∈ refTriangle := by
  have h0 := ha 0; have h1 := ha 1
  rw [Set.mem_Icc] at h0 h1
  rw [triBarycentricSample_def, refTriangle_def]
  simpa [Fin.sum_univ_three, add_assoc] using Convex.sum_mem
    (convex_convexHull ℝ {triVertex0, triVertex1, triVertex2})
    (t := Finset.univ)
    (w := ![min (a 0) (a 1), max (a 0) (a 1) - min (a 0) (a 1), 1 - max (a 0) (a 1)])
    (z := ![triVertex0, triVertex1, triVertex2])
    (fun i _ ↦ by
      fin_cases i <;> dsimp
      · exact le_min h0.1 h1.1
      · exact sub_nonneg.mpr min_le_max
      · exact sub_nonneg.mpr (max_le h0.2 h1.2))
    (by rw [Fin.sum_univ_three]; dsimp; ring)
    (fun i _ ↦ by fin_cases i <;> exact subset_convexHull ℝ _ (by simp))

private def swapE2 : E2 ≃ₗᵢ[ℝ] E2 :=
  { toLinearMap := (mkCLM2 0 1 1 0).toLinearMap
    invFun := mkCLM2 0 1 1 0
    left_inv := fun _ ↦ ext_e2 (by simp) (by simp)
    right_inv := fun _ ↦ ext_e2 (by simp) (by simp)
    norm_map' := fun x ↦ by
      change ‖mkCLM2 0 1 1 0 x‖ = ‖x‖
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq]
      simp only [mkCLM2_zero, mkCLM2_one]; ring }

@[simp] private lemma swapE2_zero (a : E2) : swapE2 a 0 = a 1 := by
  change (0 : ℝ) * a 0 + 1 * a 1 = a 1; ring

@[simp] private lemma swapE2_one (a : E2) : swapE2 a 1 = a 0 := by
  change (1 : ℝ) * a 0 + 0 * a 1 = a 0; ring

private lemma triBarycentricSample_swapE2 (a : E2) :
    triBarycentricSample (swapE2 a) = triBarycentricSample a := by
  simp only [triBarycentricSample_def, swapE2_zero, swapE2_one, min_comm, max_comm]

private def bary2CLE : E2 ≃L[ℝ] E2 :=
  ContinuousLinearEquiv.equivOfInverse
    (mkCLM2 (Real.sqrt 3 / 2) (-Real.sqrt 3) (3 / 2) 0)
    (mkCLM2 0 (2 / 3) (-1 / Real.sqrt 3) (1 / 3))
    (fun _ ↦ by
      have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
      refine ext_e2 ?_ ?_ <;> { simp only [mkCLM2_zero, mkCLM2_one]; field_simp [hs3]; ring })
    (fun _ ↦ by
      have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
      refine ext_e2 ?_ ?_ <;> { simp only [mkCLM2_zero, mkCLM2_one]; field_simp [hs3]; ring })

private def bary2Elem : Quadrature.AffineElement 2 where
  linear := bary2CLE
  shift := triVertex2
  det_pos := by
    change 0 < LinearMap.det (mkCLM2 (Real.sqrt 3 / 2) (-Real.sqrt 3) (3 / 2) 0).toLinearMap
    rw [det_mkCLM2]; linarith [Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 3)]

private lemma det_bary2Elem : bary2Elem.det = 3 * Real.sqrt 3 / 2 := by
  rw [Quadrature.AffineElement.det_def]
  change LinearMap.det (mkCLM2 (Real.sqrt 3 / 2) (-Real.sqrt 3) (3 / 2) 0).toLinearMap = _
  rw [det_mkCLM2]; ring

private lemma bary2Elem_toMap_zero (a : E2) :
    bary2Elem.toMap a 0 = (Real.sqrt 3 / 2) * (1 + a 0 - 2 * a 1) := by
  simp only [Quadrature.AffineElement.toMap_apply, bary2Elem, bary2CLE, PiLp.add_apply,
    triVertex2_zero, ContinuousLinearEquiv.equivOfInverse_apply, mkCLM2_zero]; ring

private lemma bary2Elem_toMap_one (a : E2) :
    bary2Elem.toMap a 1 = -1 / 2 + (3 / 2) * a 0 := by
  simp only [Quadrature.AffineElement.toMap_apply, bary2Elem, bary2CLE, PiLp.add_apply,
    triVertex2_one, ContinuousLinearEquiv.equivOfInverse_apply, mkCLM2_one]; ring

private lemma triBarycentricSample_eq_bary2_of_le {a : E2} (h01 : a 0 ≤ a 1) :
    triBarycentricSample a = bary2Elem.toMap a := by
  rw [triBarycentricSample_def, min_eq_left h01, max_eq_right h01]
  refine ext_e2 ?_ ?_
  · rw [bary2Elem_toMap_zero]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, triVertex0_zero, triVertex1_zero,
      triVertex2_zero]; ring
  · rw [bary2Elem_toMap_one]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, triVertex0_one, triVertex1_one,
      triVertex2_one]; ring

/-- **Uniformity of the Devroye 2D barycentric sampler**: pushing
forward the uniform distribution on `[0, 1]^2` along `triBarycentricSample` yields the uniform
distribution `ProbabilityTheory.cond volume refTriangle` on `refTriangle`. -/
theorem map_triBarycentricSample_cond_unitSquare2 :
    (ProbabilityTheory.cond volume unitSquare2).map triBarycentricSample =
      ProbabilityTheory.cond volume refTriangle := by
  let ordSimplex : Set E2 := {s | 0 < s 0} ∩ {s | s 0 < s 1} ∩ {s | s 1 < 1}
  let chamber0 : Set E2 := ordSimplex
  let chamber1 : Set E2 := swapE2 ⁻¹' ordSimplex
  let openTri : Set E2 :=
    {x | -1 / 2 < x 1} ∩ {x | Real.sqrt 3 * x 0 + x 1 < 1} ∩
      {x | -Real.sqrt 3 * x 0 + x 1 < 1}
  have hc : ∀ i : Fin 2, Continuous (fun x : E2 ↦ x i) := fun i ↦ (EuclideanSpace.proj i).continuous
  have hord_open : IsOpen ordSimplex :=
    ((isOpen_lt continuous_const (hc 0)).inter (isOpen_lt (hc 0) (hc 1))).inter
      (isOpen_lt (hc 1) continuous_const)
  have hpre_openTri : bary2Elem.toMap ⁻¹' openTri = ordSimplex := by
    ext s
    have hx0 : Real.sqrt 3 * bary2Elem.toMap s 0 + bary2Elem.toMap s 1 =
        1 + 3 * s 0 - 3 * s 1 := by
      rw [bary2Elem_toMap_zero, bary2Elem_toMap_one]; ring_nf; rw [sqrt3_sq]; ring
    have hx1 : -Real.sqrt 3 * bary2Elem.toMap s 0 + bary2Elem.toMap s 1 = -2 + 3 * s 1 := by
      rw [bary2Elem_toMap_zero, bary2Elem_toMap_one]; ring_nf; rw [sqrt3_sq]; ring
    simp only [Set.mem_preimage, openTri, ordSimplex, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [hx0, hx1, bary2Elem_toMap_one]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, by linarith⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, by linarith⟩⟩
  have hdisj_ch : Disjoint chamber0 chamber1 := Set.disjoint_left.mpr fun a ha0 ha1 ↦ by
    simp only [chamber0, chamber1, ordSimplex, Set.mem_preimage, Set.mem_inter_iff,
      Set.mem_ofPred_eq, swapE2_zero, swapE2_one] at ha0 ha1
    exact lt_asymm ha0.1.2 ha1.1.2
  have hch_sub : chamber0 ∪ chamber1 ⊆ unitSquare2 := by
    rintro a (ha | ha)
    · simp only [chamber0, ordSimplex, Set.mem_inter_iff, Set.mem_ofPred_eq] at ha
      intro i; fin_cases i <;> dsimp <;> exact ⟨by linarith, by linarith⟩
    · simp only [chamber1, ordSimplex, Set.mem_preimage, Set.mem_inter_iff,
        Set.mem_ofPred_eq, swapE2_zero, swapE2_one] at ha
      intro i; fin_cases i <;> dsimp <;> exact ⟨by linarith, by linarith⟩
  have hdiff_sq_null : volume (unitSquare2 \ (chamber0 ∪ chamber1)) = 0 := by
    let H : Set E2 :=
      {a | 1 * a 0 + 0 * a 1 = 0} ∪ {a | 0 * a 0 + 1 * a 1 = 0} ∪
        {a | 1 * a 0 + 0 * a 1 = 1} ∪ {a | 0 * a 0 + 1 * a 1 = 1} ∪
        {a | 1 * a 0 + -1 * a 1 = 0}
    have hH_null : volume H = 0 :=
      measure_union_null (measure_union_null (measure_union_null (measure_union_null
        (volume_hyperplane_eq_zero 1 0 0 (by norm_num))
        (volume_hyperplane_eq_zero 0 1 0 (by norm_num)))
        (volume_hyperplane_eq_zero 1 0 1 (by norm_num)))
        (volume_hyperplane_eq_zero 0 1 1 (by norm_num)))
        (volume_hyperplane_eq_zero 1 (-1) 0 (by norm_num))
    refine measure_mono_null (fun a ⟨ha_sq, ha_not⟩ ↦ ?_) hH_null
    by_contra ha_H
    simp only [H, Set.mem_union, Set.mem_ofPred_eq, not_or] at ha_H
    rcases ha_H with ⟨⟨⟨⟨h00, h10⟩, h01'⟩, h11'⟩, hd01⟩
    have hc0 := ha_sq 0; have hc1 := ha_sq 1
    rw [Set.mem_Icc] at hc0 hc1
    have hp0 : 0 < a 0 := lt_of_le_of_ne hc0.1 (fun h ↦ h00 (by linarith))
    have hp1 : 0 < a 1 := lt_of_le_of_ne hc1.1 (fun h ↦ h10 (by linarith))
    have hq0 : a 0 < 1 := lt_of_le_of_ne hc0.2 (fun h ↦ h01' (by linarith))
    have hq1 : a 1 < 1 := lt_of_le_of_ne hc1.2 (fun h ↦ h11' (by linarith))
    apply ha_not
    rcases lt_or_gt_of_ne (fun h : a 0 = a 1 ↦ hd01 (by linarith)) with hlt | hgt
    · exact Or.inl ⟨⟨hp0, hlt⟩, hq1⟩
    · exact Or.inr (by
        simp only [chamber1, ordSimplex, Set.mem_preimage, Set.mem_inter_iff,
          Set.mem_ofPred_eq, swapE2_zero, swapE2_one]
        exact ⟨⟨hp1, hgt⟩, hq0⟩)
  have hdiff_tri_null : volume (refTriangle \ openTri) = 0 := by
    let P : Set E2 :=
      {x | 0 * x 0 + 1 * x 1 = -1 / 2} ∪ {x | Real.sqrt 3 * x 0 + 1 * x 1 = 1} ∪
        {x | -Real.sqrt 3 * x 0 + 1 * x 1 = 1}
    have hP_null : volume P = 0 :=
      measure_union_null (measure_union_null
        (volume_hyperplane_eq_zero 0 1 (-1 / 2) (by norm_num))
        (volume_hyperplane_eq_zero (Real.sqrt 3) 1 1 (by norm_num)))
        (volume_hyperplane_eq_zero (-Real.sqrt 3) 1 1 (by norm_num))
    refine measure_mono_null (fun x ⟨hx, hnot⟩ ↦ ?_) hP_null
    rw [mem_refTriangle_iff] at hx
    simp only [openTri, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and_or, not_lt] at hnot
    simp only [P, Set.mem_union, Set.mem_ofPred_eq]
    rcases hnot with (h | h) | h
    · exact Or.inl (Or.inl (by linarith))
    · exact Or.inl (Or.inr (by linarith))
    · exact Or.inr (by linarith)
  have hopenTri_sub : openTri ⊆ refTriangle := fun x hx ↦
    mem_refTriangle_iff.mpr ⟨hx.1.1.le, hx.1.2.le, hx.2.le⟩
  have hrest_sq : volume.restrict unitSquare2 = volume.restrict (chamber0 ∪ chamber1) :=
    Measure.restrict_congr_set (measure_symmDiff_eq_zero_iff.mp (by
      rw [symmDiff_of_ge hch_sub]; exact hdiff_sq_null))
  have hrest_tri : volume.restrict openTri = volume.restrict refTriangle :=
    Measure.restrict_congr_set (measure_symmDiff_eq_zero_iff.mp (by
      rw [symmDiff_comm, symmDiff_of_ge hopenTri_sub]; exact hdiff_tri_null))
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.map_apply measurable_triBarycentricSample hE, ProbabilityTheory.cond,
    volume_unitSquare2, inv_one, one_smul, hrest_sq,
    Measure.restrict_apply (measurable_triBarycentricSample hE), Set.inter_union_distrib_left,
    measure_union (hdisj_ch.mono inf_le_right inf_le_right)
      ((measurable_triBarycentricSample hE).inter
        (hord_open.preimage swapE2.continuous).measurableSet)]
  have hch0_eq : volume (triBarycentricSample ⁻¹' E ∩ chamber0) =
      ENNReal.ofReal (2 / (3 * Real.sqrt 3)) * volume (E ∩ openTri) := by
    have hord_eq : triBarycentricSample ⁻¹' E ∩ chamber0 = bary2Elem.toMap ⁻¹' (E ∩ openTri) := by
      ext s; constructor
      · rintro ⟨hsE, hsO⟩
        have hsort := triBarycentricSample_eq_bary2_of_le hsO.1.2.le
        have hsO' : bary2Elem.toMap s ∈ openTri := by
          change s ∈ bary2Elem.toMap ⁻¹' openTri; rw [hpre_openTri]; exact hsO
        exact ⟨by rwa [← hsort], hsO'⟩
      · rintro ⟨hsE, hsO⟩
        have hsO' : s ∈ ordSimplex := by rw [← hpre_openTri]; exact hsO
        have hsort := triBarycentricSample_eq_bary2_of_le hsO'.1.2.le
        exact ⟨by change triBarycentricSample s ∈ E; rwa [hsort], hsO'⟩
    have hreg : bary2Elem.region (bary2Elem.toMap ⁻¹' (E ∩ openTri)) = E ∩ openTri :=
      bary2Elem.toHomeomorph.toEquiv.image_preimage (E ∩ openTri)
    have hvol := bary2Elem.volume_region (bary2Elem.toMap ⁻¹' (E ∩ openTri))
    rw [hreg, det_bary2Elem] at hvol
    rw [hord_eq, hvol, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      (show (2 / (3 * Real.sqrt 3)) * (3 * Real.sqrt 3 / 2) = 1 by
        have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
        field_simp [hs3]),
      ENNReal.ofReal_one, one_mul]
  have hch1_eq : volume (triBarycentricSample ⁻¹' E ∩ chamber1) =
      volume (triBarycentricSample ⁻¹' E ∩ chamber0) := by
    have hpre_swap : triBarycentricSample ⁻¹' E ∩ chamber1 =
        swapE2 ⁻¹' (triBarycentricSample ⁻¹' E ∩ chamber0) := by
      ext a; simp only [chamber0, chamber1, Set.mem_inter_iff, Set.mem_preimage,
        triBarycentricSample_swapE2]
    rw [hpre_swap, swapE2.measurePreserving.measure_preimage
      ((measurable_triBarycentricSample hE).inter hord_open.measurableSet).nullMeasurableSet]
  have hvol_tri : volume (E ∩ openTri) = (volume.restrict refTriangle) E := by
    rw [← Measure.restrict_apply hE, hrest_tri]
  rw [hch1_eq, hch0_eq, ← two_mul, hvol_tri, ProbabilityTheory.cond, volume_refTriangle,
    smul_apply, smul_eq_mul, ← mul_assoc]
  congr 1
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  field_simp [hs3]; ring

end

end Papers.arxiv_2504_11976
